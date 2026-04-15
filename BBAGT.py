import re
import warnings
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

from pacti.contracts import PolyhedralIoContract


# Regular Expression Parsing
IDENTIFIER_RE = re.compile(r"^[A-Za-z_]\w*$")
INTERNAL_ALIAS_RE = re.compile(r"^[pqhvs]\d+$")

# Matches things like:
#   active(MyContract)
#   holds(MyContract)
#   viol(MyContract)
#   guarantee(MyContract)
#   sat(MyContract)
WRAPPER_CALL_RE = re.compile(
    r"\b(active|holds|viol|guarantee|sat)\s*\(\s*([A-Za-z_]\w*)\s*\)"
)

# Matches any function-like call such as:
#   something(name)
CALL_LIKE_RE = re.compile(r"\b([A-Za-z_]\w*)\s*\(\s*([A-Za-z_]\w*)\s*\)")

# Reject unsupported past-time operators and future-time operators used without intervals
PAST_UNARY_RE = re.compile(r"(?<![A-Za-z0-9_])(?:H|O)(?![A-Za-z0-9_])(?=\s*(?:\[|!|\(|[A-Za-z_]))")
PAST_BINARY_RE = re.compile(r"(?<![A-Za-z0-9_])(?:S|T)(?![A-Za-z0-9_])(?=\s*(?:\[|!|\(|[A-Za-z_]))")
UNBOUNDED_UNARY_RE = re.compile(r"\b(?:G|F)\b(?!\s*\[)")
UNBOUNDED_BINARY_RE = re.compile(r"\b(?:U|R)\b(?!\s*\[)")

# Matches intervals like [0,2], [1, 5], etc.
INTERVAL_RE = re.compile(r"\[\s*(-?\d+)\s*,\s*(-?\d+)\s*\]")


SAFE_WRAPPERS = {"active", "holds", "viol"}
EXPERT_WRAPPERS = {"guarantee", "sat"}
ALL_WRAPPERS = SAFE_WRAPPERS | EXPERT_WRAPPERS

SANITY_TOL = 1e-9


class ContractSymbols:
    def __init__(
        self,
        Name: str,
        Inputs: Tuple[str, ...],
        Outputs: Tuple[str, ...],
        Assumptions: Tuple[str, ...],
        Guarantees: Tuple[str, ...],
        ActiveSymbol: str,
        GuaranteeSymbol: str,
        HoldsSymbol: str,
        ViolSymbol: str,
        SatSymbol: str,
        HoldsFeasible: bool,
        GuaranteesImplied: bool,
        HasEffectiveGuarantees: bool,
    ):
        self.Name = Name
        self.Inputs = Inputs
        self.Outputs = Outputs
        self.Assumptions = Assumptions
        self.Guarantees = Guarantees

        self.ActiveSymbol = ActiveSymbol
        self.GuaranteeSymbol = GuaranteeSymbol
        self.HoldsSymbol = HoldsSymbol
        self.ViolSymbol = ViolSymbol
        self.SatSymbol = SatSymbol

        self.HoldsFeasible = HoldsFeasible
        self.GuaranteesImplied = GuaranteesImplied
        self.HasEffectiveGuarantees = HasEffectiveGuarantees

    def GetActiveExpression(self) -> str:
        return JoinTerms(self.Assumptions)

    def GetGuaranteeExpression(self) -> str:
        return JoinTerms(self.Guarantees)

    def GetWrapperToAliasMap(self) -> Dict[str, str]:
        return {
            "active": self.ActiveSymbol,
            "holds": self.HoldsSymbol,
            "viol": self.ViolSymbol,
            "guarantee": self.GuaranteeSymbol,
            "sat": self.SatSymbol,
        }

    def GetDefineLines(self) -> List[Tuple[str, str, Tuple[str, ...]]]:
        ActiveExpression = self.GetActiveExpression()
        GuaranteeExpression = self.GetGuaranteeExpression()

        return [
            (self.ActiveSymbol, ActiveExpression, ()),
            (self.GuaranteeSymbol, GuaranteeExpression, ()),
            (
                self.HoldsSymbol,
                f"{self.ActiveSymbol} && {self.GuaranteeSymbol}",
                (self.ActiveSymbol, self.GuaranteeSymbol),
            ),
            (
                self.ViolSymbol,
                f"{self.ActiveSymbol} && !{self.GuaranteeSymbol}",
                (self.ActiveSymbol, self.GuaranteeSymbol),
            ),
            (
                self.SatSymbol,
                f"{self.ActiveSymbol} -> {self.GuaranteeSymbol}",
                (self.ActiveSymbol, self.GuaranteeSymbol),
            ),
        ]


def JoinTerms(Terms: Sequence[str]) -> str:
    if Terms:
        return " && ".join(Terms)
    return "true"


def ParseableTermString(Term) -> str:
    TermString = str(Term)
    while " + -" in TermString or " - -" in TermString:
        TermString = TermString.replace(" + -", " - ")
        TermString = TermString.replace(" - -", " + ")
    return TermString


def OptimizationString(Term) -> str:
    Pieces = []

    SortedVariables = sorted(Term.variables.items(), key=lambda Item: str(Item[0]))
    for Variable, Coefficient in SortedVariables:
        Pieces.append(f"{float(Coefficient)}*{Variable}")

    if Pieces:
        return " + ".join(Pieces)
    return "0"


def ContractIsFeasible(Contract: PolyhedralIoContract) -> bool:
    if not Contract.a.terms and not Contract.g.terms:
        return True

    try:
        Contract.optimize("0")
        return True
    except ValueError:
        return False


def PredicateCheckContract(
    InputVars: Sequence[str],
    OutputVars: Sequence[str],
    Terms: Sequence[str],
) -> PolyhedralIoContract:
    AllVars = list(InputVars) + list(OutputVars)
    return PolyhedralIoContract.from_strings(
        input_vars=AllVars,
        output_vars=[],
        assumptions=list(Terms),
        guarantees=[],
    )


def GImpliedByA(
    AssumptionsContract: PolyhedralIoContract,
    GuaranteeTerm,
) -> bool:
    if not AssumptionsContract.a.terms and not AssumptionsContract.g.terms:
        return False

    Objective = OptimizationString(GuaranteeTerm)
    Optimum = AssumptionsContract.optimize(Objective, maximize=True)

    if Optimum is None:
        return False

    GuaranteeLimit = float(GuaranteeTerm.constant)
    return float(Optimum) <= GuaranteeLimit + SANITY_TOL


def PastTimeOperatorsCheck(Formula: str) -> None:
    if PAST_UNARY_RE.search(Formula) or PAST_BINARY_RE.search(Formula):
        raise ValueError(
            "BBAGT currently supports only bounded future-time operators "
            "G, F, U, and R. Past-time operators H, O, S, and T are rejected."
        )


def UnboundedOperatorsCheck(Formula: str) -> None:
    if UNBOUNDED_UNARY_RE.search(Formula):
        raise ValueError(
            "Temporal operators G/F must include an explicit interval, "
            "for example G[0,2] p or F[1,5] q."
        )

    if UNBOUNDED_BINARY_RE.search(Formula):
        raise ValueError(
            "Temporal operators U/R must include an explicit interval, "
            "for example p U[0,2] q."
        )


def InvalidIntervalsCheck(Formula: str) -> None:
    for Match in INTERVAL_RE.finditer(Formula):
        LowerBound = int(Match.group(1))
        UpperBound = int(Match.group(2))

        if LowerBound < 0 or UpperBound < 0:
            raise ValueError(
                f"Temporal interval [{LowerBound},{UpperBound}] is invalid. "
                "BBAGT expects non-negative bounds."
            )

        if LowerBound > UpperBound:
            raise ValueError(
                f"Temporal interval [{LowerBound},{UpperBound}] is invalid. "
                "The lower bound must be less than or equal to the upper bound."
            )


def GetWrapperSanityMessage(Wrapper: str, Symbols: ContractSymbols) -> Optional[str]:
    if not Symbols.HasEffectiveGuarantees:
        if Wrapper == "holds":
            return (
                f"{Wrapper}({Symbols.Name}) collapses to active({Symbols.Name}) because "
                f"{Symbols.Name} has no non-redundant guarantees after canonicalization."
            )
        if Wrapper == "viol":
            return (
                f"{Wrapper}({Symbols.Name}) can never be true because "
                f"{Symbols.Name} has no non-redundant guarantees after canonicalization."
            )
        if Wrapper == "sat":
            return (
                f"{Wrapper}({Symbols.Name}) is tautological under activation because "
                f"{Symbols.Name} has no non-redundant guarantees after canonicalization."
            )
        if Wrapper == "guarantee":
            return (
                f"{Wrapper}({Symbols.Name}) is just true because "
                f"{Symbols.Name} has no non-redundant guarantees after canonicalization."
            )

    if not Symbols.HoldsFeasible:
        if Wrapper == "holds":
            return (
                f"{Wrapper}({Symbols.Name}) can never be true because the assumptions and "
                f"guarantees of {Symbols.Name} are jointly infeasible."
            )
        if Wrapper == "viol":
            return (
                f"{Wrapper}({Symbols.Name}) collapses to active({Symbols.Name}) because "
                f"the guarantees of {Symbols.Name} can never hold under its assumptions."
            )
        if Wrapper == "sat":
            return (
                f"{Wrapper}({Symbols.Name}) is false whenever active({Symbols.Name}) is true "
                f"because the guarantees of {Symbols.Name} can never hold under its assumptions."
            )

    if Symbols.GuaranteesImplied:
        if Wrapper == "holds":
            return (
                f"{Wrapper}({Symbols.Name}) collapses to active({Symbols.Name}) because "
                f"the guarantees of {Symbols.Name} are already implied by its assumptions."
            )
        if Wrapper == "viol":
            return (
                f"{Wrapper}({Symbols.Name}) can never be true because "
                f"the guarantees of {Symbols.Name} are already implied by its assumptions."
            )
        if Wrapper == "sat":
            return (
                f"{Wrapper}({Symbols.Name}) is tautological under activation because "
                f"the guarantees of {Symbols.Name} are already implied by its assumptions."
            )

    return None


def RunContractChecks(
    Name: str,
    Inputs: Sequence[str],
    Outputs: Sequence[str],
    AssumptionStrings: Sequence[str],
    GuaranteeStrings: Sequence[str],
    GuaranteeTerms: Sequence,
) -> Tuple[bool, bool, bool]:
    AssumptionsContract = PredicateCheckContract(Inputs, Outputs, AssumptionStrings)

    if not ContractIsFeasible(AssumptionsContract):
        raise ValueError(
            f"{Name!r} has infeasible assumptions, so active({Name}) can never be true."
        )

    if not GuaranteeStrings:
        return True, True, False

    HoldsContract = PredicateCheckContract(
        Inputs,
        Outputs,
        tuple(AssumptionStrings) + tuple(GuaranteeStrings),
    )
    HoldsFeasible = ContractIsFeasible(HoldsContract)
    GuaranteesImplied = all(
        GImpliedByA(AssumptionsContract, Term)
        for Term in GuaranteeTerms
    )

    return HoldsFeasible, GuaranteesImplied, True


def RunFormulaChecks(Formula: str, SymbolTable: Mapping[str, ContractSymbols]) -> None:
    PastTimeOperatorsCheck(Formula)
    UnboundedOperatorsCheck(Formula)
    InvalidIntervalsCheck(Formula)

    for Match in CALL_LIKE_RE.finditer(Formula):
        Wrapper = Match.group(1)
        ContractName = Match.group(2)

        if ContractName in SymbolTable and Wrapper not in ALL_WRAPPERS:
            raise ValueError(
                f"Unsupported wrapper {Wrapper}({ContractName}). "
                "Use active(), holds(), viol(), and only use guarantee()/sat() in expert mode."
            )

    for ContractName in SymbolTable:
        RawNamePattern = rf"\b{re.escape(ContractName)}\b"
        if re.search(RawNamePattern, Formula):
            raise ValueError(
                f"Raw contract {ContractName!r} cannot appear inside temporal formulas. "
                f"Use active({ContractName}), holds({ContractName}), viol({ContractName}), "
                f"or expert-only guarantee({ContractName})/sat({ContractName})."
            )


def PactiDecompose(Contracts: List[PolyhedralIoContract], Verbose: bool = False):
    if not isinstance(Contracts, list):
        Contracts = [Contracts]

    if len(Contracts) < 1:
        raise ValueError("PactiDecompose() expects a non-empty list of contracts")

    AllInputs: List[str] = []
    AllOutputs: List[str] = []
    AllAssumptions = []
    AllGuarantees = []

    SeenInputs = set()
    SeenOutputs = set()

    for Index, Contract in enumerate(Contracts):
        if not isinstance(Contract, PolyhedralIoContract):
            raise TypeError(
                f"Expected PolyhedralIoContract at index {Index}, got {type(Contract)}"
            )

        for Variable in Contract.inputvars:
            VariableName = str(Variable)
            if VariableName not in SeenInputs:
                SeenInputs.add(VariableName)
                AllInputs.append(VariableName)

        for Variable in Contract.outputvars:
            VariableName = str(Variable)
            if VariableName not in SeenOutputs:
                SeenOutputs.add(VariableName)
                AllOutputs.append(VariableName)

        for Term in Contract.a.terms:
            AllAssumptions.append(Term)

        for Term in Contract.g.terms:
            AllGuarantees.append(Term)

    if Verbose:
        print("i =", AllInputs)
        print("o =", AllOutputs)
        print("A =", AllAssumptions)
        print("G =", AllGuarantees)

    return AllInputs, AllOutputs, AllAssumptions, AllGuarantees


def BuildSymbolTable(
    Contracts: Mapping[str, PolyhedralIoContract]
    | Sequence[Tuple[str, PolyhedralIoContract]]
) -> Tuple[Dict[str, ContractSymbols], List[str]]:
    if isinstance(Contracts, Mapping):
        Items = list(Contracts.items())
    elif isinstance(Contracts, Sequence) and not isinstance(Contracts, (str, bytes)):
        Items = list(Contracts)
    else:
        raise TypeError(
            "Contracts must be provided as a dict[str, PolyhedralIoContract] "
            "or a list of (name, contract) pairs"
        )

    if not Items:
        raise ValueError("At least one named contract is required")

    SymbolTable: Dict[str, ContractSymbols] = {}
    AllSignals = set()

    for Index, Item in enumerate(Items, start=1):
        if not isinstance(Item, tuple) or len(Item) != 2:
            raise TypeError(
                "Contracts must be provided as a dict[str, PolyhedralIoContract] "
                "or a list of (name, contract) pairs"
            )

        Name, Contract = Item

        if not isinstance(Name, str) or not IDENTIFIER_RE.match(Name):
            raise ValueError(
                f"Contract name at position {Index - 1} must be a valid identifier, got {Name!r}"
            )

        if Name in SymbolTable:
            raise ValueError(f"Duplicate contract name {Name!r}")

        if Name in ALL_WRAPPERS or Name in {"true", "false"} or INTERNAL_ALIAS_RE.match(Name):
            raise ValueError(
                f"Contract name {Name!r} is reserved; choose a descriptive user name instead"
            )

        if not isinstance(Contract, PolyhedralIoContract):
            raise TypeError(
                f"Expected PolyhedralIoContract for {Name!r}, got {type(Contract)}"
            )

        Inputs, Outputs, Assumptions, Guarantees = PactiDecompose(Contract)
        AllSignals.update(Inputs)
        AllSignals.update(Outputs)

        AssumptionStrings = tuple(ParseableTermString(Term) for Term in Assumptions)
        GuaranteeStrings = tuple(ParseableTermString(Term) for Term in Guarantees)

        HoldsFeasible, GuaranteesImplied, HasEffectiveGuarantees = RunContractChecks(
            Name,
            Inputs,
            Outputs,
            AssumptionStrings,
            GuaranteeStrings,
            Guarantees,
        )

        SymbolTable[Name] = ContractSymbols(
            Name=Name,
            Inputs=tuple(Inputs),
            Outputs=tuple(Outputs),
            Assumptions=AssumptionStrings,
            Guarantees=GuaranteeStrings,
            ActiveSymbol=f"p{Index}",
            GuaranteeSymbol=f"q{Index}",
            HoldsSymbol=f"h{Index}",
            ViolSymbol=f"v{Index}",
            SatSymbol=f"s{Index}",
            HoldsFeasible=HoldsFeasible,
            GuaranteesImplied=GuaranteesImplied,
            HasEffectiveGuarantees=HasEffectiveGuarantees,
        )

    return SymbolTable, sorted(AllSignals)


def RewriteFormulas(
    Formulas: Optional[str | Sequence[str]],
    SymbolTable: Mapping[str, ContractSymbols],
    ExpertMode: bool = False,
) -> Tuple[List[str], set[str]]:
    if Formulas is None:
        FormulaList: List[str] = []
    elif isinstance(Formulas, str):
        FormulaList = [Formulas]
    elif isinstance(Formulas, Sequence) and not isinstance(Formulas, (str, bytes)):
        if not all(isinstance(Formula, str) for Formula in Formulas):
            raise TypeError("Each formula must be a string")
        FormulaList = list(Formulas)
    else:
        raise TypeError(
            f"Expected formulas to be a string, a list of strings, or None, got {type(Formulas)}"
        )

    AliasDependencies: Dict[str, Tuple[str, ...]] = {}
    for Symbols in SymbolTable.values():
        for AliasName, _, Dependencies in Symbols.GetDefineLines():
            AliasDependencies[AliasName] = Dependencies

    RewrittenFormulas: List[str] = []
    UsedAliases: set[str] = set()
    EmittedWarnings: set[Tuple[str, str]] = set()

    for OriginalFormula in FormulaList:
        RewrittenFormula = OriginalFormula.strip()
        if not RewrittenFormula:
            continue

        if RewrittenFormula.endswith(";"):
            RewrittenFormula = RewrittenFormula[:-1].rstrip()

        def ReplaceWrapperCall(Match: re.Match[str]) -> str:
            Wrapper = Match.group(1)
            ContractName = Match.group(2)

            if ContractName not in SymbolTable:
                raise ValueError(
                    f"Unknown contract {ContractName!r} in formula {OriginalFormula!r}"
                )

            if Wrapper in EXPERT_WRAPPERS and not ExpertMode:
                raise ValueError(
                    f"{Wrapper}({ContractName}) requires expert_mode=True because it can hide vacuity"
                )

            Symbols = SymbolTable[ContractName]
            WarningKey = (Wrapper, ContractName)
            WarningMessage = GetWrapperSanityMessage(Wrapper, Symbols)
            if WarningMessage and WarningKey not in EmittedWarnings:
                warnings.warn(WarningMessage, stacklevel=2)
                EmittedWarnings.add(WarningKey)

            AliasName = Symbols.GetWrapperToAliasMap()[Wrapper]
            UsedAliases.add(AliasName)
            return AliasName

        RewrittenFormula = WRAPPER_CALL_RE.sub(ReplaceWrapperCall, RewrittenFormula)
        RunFormulaChecks(RewrittenFormula, SymbolTable)
        RewrittenFormulas.append(RewrittenFormula)

    Queue = list(UsedAliases)
    while Queue:
        AliasName = Queue.pop()
        for Dependency in AliasDependencies.get(AliasName, ()):
            if Dependency not in UsedAliases:
                UsedAliases.add(Dependency)
                Queue.append(Dependency)

    return RewrittenFormulas, UsedAliases


def FormulaDecompose(
    Formula: str,
    Contracts: Optional[
        Mapping[str, PolyhedralIoContract] | Sequence[Tuple[str, PolyhedralIoContract]]
    ] = None,
    ExpertMode: bool = False,
):
    if Contracts is None:
        return Formula.strip()

    SymbolTable, _ = BuildSymbolTable(Contracts)
    RewrittenFormulas, _ = RewriteFormulas(
        [Formula],
        SymbolTable,
        ExpertMode=ExpertMode,
    )

    if RewrittenFormulas:
        return RewrittenFormulas[0]
    return ""


def GenerateC2PO(Contracts, Formulas=None, ExpertMode: bool = False):
    SymbolTable, AllSignals = BuildSymbolTable(Contracts)
    RewrittenFormulas, UsedAliases = RewriteFormulas(
        Formulas,
        SymbolTable,
        ExpertMode=ExpertMode,
    )

    InputLines = ["INPUT"]
    for Signal in AllSignals:
        InputLines.append(f"    {Signal}: float;")

    DefineLines = ["DEFINE"]
    EmittedDefine = False
    EmitDefaultContracts = not RewrittenFormulas

    if EmitDefaultContracts:
        for Symbols in SymbolTable.values():
            UsedAliases.add(Symbols.ActiveSymbol)
            UsedAliases.add(Symbols.GuaranteeSymbol)

    for Symbols in SymbolTable.values():
        for AliasName, Expression, _ in Symbols.GetDefineLines():
            if AliasName in UsedAliases:
                DefineLines.append(f"    {AliasName} := {Expression};")
                EmittedDefine = True

    FTLines = ["FTSPEC"]
    if EmitDefaultContracts:
        for Symbols in SymbolTable.values():
            FTLines.append(
                f"    {Symbols.Name}: {Symbols.ActiveSymbol} => {Symbols.GuaranteeSymbol};"
            )
    else:
        for Formula in RewrittenFormulas:
            FTLines.append(f"    {Formula};")

    Sections = ["\n".join(InputLines)]
    if EmittedDefine:
        Sections.append("\n".join(DefineLines))
    Sections.append("\n".join(FTLines))
    return "\n\n".join(Sections)
