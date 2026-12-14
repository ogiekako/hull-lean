#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
conn="$PWD/.deps/conn-lean"
pin=$(cat conn-revision)
if [[ ! -d "$conn/.git" ]]; then
  mkdir -p .deps
  git clone --no-checkout https://github.com/ogiekako/conn-lean.git "$conn"
  git -C "$conn" checkout --detach "$pin"
fi
test "$(git -C "$conn" rev-parse HEAD)" = "$pin"
git -C "$conn" diff --quiet HEAD --
cmp lean-toolchain "$conn/lean-toolchain"
stage=${HULL_STAGE:-all}
if [[ "$stage" == all || "$stage" == deps || "$stage" == prepare ]]; then
  (cd "$conn" && lake exe cache get)
  if [[ "$stage" == prepare ]]; then exit 0; fi
fi
# --replay: after compiling, replay every constant behind the listed modules through the kernel
# (leanchecker --fresh). This also covers conn-lean, schoenflies-lean and Mathlib. The default run does it.
replay=0
if [[ ${1-} == --replay ]]; then
  replay=1
  shift
fi
if ! (( $# )); then
  replay=1
  if [[ "$stage" == all || "$stage" == deps || "$stage" == conn ]]; then
    (cd "$conn" && lake build ConnLean.Section6TM ConnLean.Section6Convex)
    if [[ "$stage" == deps || "$stage" == conn ]]; then exit 0; fi
  fi
  set -- Hull Budget Classification Area Perimeter Container Edges Faces Support Triangle Fan \
    Sweep Certificate Indexed Algebra Coordinates EdgeFormula MotionFormula Formula Prepare \
    SparseTM ContextTM TermTM LogicTM PointTM InputTM AddressTM EdgeTM SeparationTM Upper Pockets Projection Rigidity CutArea FreeCut FixedCut CutPockets CutAssembly \
    Tiling Match Scalene LimitBody Persistence MotionCompact TwoCuts FrameSpace Layout FrameLayouts SquareArea LayoutInput \
    Quad RationalFrames SquareInput SquareTM \
    Width ProjectedBudget SideMeasure WidthUpper Walk Slice Strip TraceBoundary WalkLength WalkExact \
    SymmetricPair Hexagon HexLock HexBody Octagon HexPockets \
    Blocker CapLayout HexLayout PerimeterReduction \
    Alignment Balance Calibrate Tensor SpanStability TensorMap RationalCircle AuxSpan \
    Chart Phase GateError Scale Layer Synthesis CircuitPhase Schedule Readout Batch ComplexRows BatchRows \
    Grid AffineSpan Groups Chain PrefixSpan Expansion LinearGroup Calibrated GaussianRows CircuitSystem CircuitBits \
    IntegerSystem PackSystem SystemLength AnswerSystem ParseSLP ScaleTM GateTM \
    LocalLine Relay Template Routing Stitch ProgramRows MatrixEntry ProgramSystem \
    LookupTM EntryTM MatrixTM ProgramTM MatrixCode \
    RightTM EmitTM Enumerate Identifiers IdentifierTM Compiler \
    Trace MixCode Macro ScaleCode WireCode LayerCode Evaluate QueryCode BatchCode \
    MacroTM AddressCodeTM EvaluateTM BatchReduction Guess CircuitLower \
    WalkBox Anchor Difference DifferenceWalk DifferenceSide LengthFormula RowTM DifferenceTM CutTM LengthTM \
    GramBound Hoffman Penalty HoffmanInh Charges AffineGraph LinearPrice PairedGraph IntegerGraph LinearCBP \
    FinitePoints PointColumns IntegerCut CutBound Conjunction ChooseRows ChoiceTM \
    HeightTM MultiplierTM PointKey PointEntry GaussianTM PointEntryTM PointMatrixTM JoinedReduction \
    GuessClosure GuessOracle PerimeterGuess MainTheorem \
    CoeffMass RootGap LimitRoot Eliminate BoxForm BoxDerivative BoxStationary MonomialSpan BoxGap GapBits \
    FormOps InputBound Residual ResidualDegree CBPGap PrecisionTM Smooth SmoothMin Approximate \
    Pivot PivotStep Perpendicular BlockTaylor BlockCompare Curvature Gradient NewtonStep NewtonIteration NewtonChain WeightError RootIteration RestrictedSolve WeightedSolve Factor LiftedBlock CBPModel CBPGradient CBPWeights \
    CBPNorm CBPLocal CBPSeed CBPChain CBPStart CBPFinish CBPWitness InitialBits IterationBits WitnessDepth \
    WireCost WireShare WireBits WireSolve WireComplex WireRows WireRun WireInput WireWitness \
    WirePolynomial SLPRel SLPBlocks SLPDefect WireSLP CBPQuery CBPVerify SLPWitness SLPTM QueryTM CBPOracle \
    NPComplete.Meta.ApiLayer NPComplete.CookLevin.Machines.TM1to0.Package \
    NPComplete.CookLevin.Machines.TM2to1.Package NPComplete.CookLevin.Machines.TM2to1 \
    NPComplete.CookLevin.Machines.TM1to0 NPComplete.CookLevin.TM0 \
    NPComplete.CookLevin.Machines.TM2to1.PackSim NPComplete.CookLevin.Recode \
    NPComplete.CookLevin.Recode.Enc NPComplete.CookLevin.Recode.EncRun \
    NPComplete.CookLevin.Recode.Dec NPComplete.CookLevin.Recode.DecRun \
    NPComplete.CookLevin.Recode.DecList.Foundation NPComplete.CookLevin.Recode.DecList.BlockEncoding \
    NPComplete.CookLevin.Recode.DecList.RawPreprocess NPComplete.CookLevin.Recode.DecList.Run \
    NPComplete.CookLevin.Recode.DecList.Output NPComplete.CookLevin.Recode.DecList.Blocks \
    NPComplete.CookLevin.Recode.DecList.Iteration NPComplete.CookLevin.Recode.DecList.RawComputable \
    NPComplete.CookLevin.Recode.DecList.Computable NPComplete.CookLevin.Recode.DecList \
    NPComplete.CookLevin.Recode.Sim.Foundation NPComplete.CookLevin.Recode.Sim.Machine \
    NPComplete.CookLevin.Recode.Sim.CleanMachine NPComplete.CookLevin.Recode.Sim.Support \
    NPComplete.CookLevin.Recode.Sim.Time NPComplete.CookLevin.Recode.Sim.BlockEncoding \
    NPComplete.CookLevin.Recode.Sim.TapeRelations NPComplete.CookLevin.Recode.Sim.CleanMicrosteps \
    NPComplete.CookLevin.Recode.Sim.CleanPhases NPComplete.CookLevin.Recode.Sim.CleanBoundary \
    NPComplete.CookLevin.Recode.Sim.CleanPartialMacros NPComplete.CookLevin.Recode.Sim.CleanMoves \
    NPComplete.CookLevin.Recode.Sim.CleanStatement NPComplete.CookLevin.Recode.Sim.CleanContent \
    NPComplete.CookLevin.Recode.Sim.CleanOccupied NPComplete.CookLevin.Recode.Sim.Reachability \
    NPComplete.CookLevin.Recode.Sim.InputEncoding NPComplete.CookLevin.Recode.Sim.Certificate \
    NPComplete.CookLevin.Recode.Sim.Initial NPComplete.CookLevin.Recode.Sim.Computable \
    NPComplete.CookLevin.Recode.Sim NPComplete.CookLevin.Machines.DropSupport \
    NPComplete.CookLevin.Machines.DropTrailingFalse NPComplete.CookLevin.Machines.PackedOutputDecode \
    NPComplete.CookLevin.Machines.TM2to0 NPComplete.SAT.ThreeSAT NPComplete.CookLevin.SAT \
    NPComplete.CookLevin.Tableau.VarNumbering NPComplete.CookLevin.Tableau.Layout \
    NPComplete.CookLevin.Tableau.Alphabet NPComplete.CookLevin.Tableau.ClauseBuilders \
    NPComplete.CookLevin.Tableau.InitialSnapshot NPComplete.CookLevin.Tableau.ClauseFamilies \
    NPComplete.CookLevin.Tableau.FreeSuffix NPComplete.CookLevin.Tableau.SATImplication \
    NPComplete.CookLevin.Tableau.RunSnapshot NPComplete.CookLevin.Tableau.RunCorrectness \
    NPComplete.CookLevin.Tableau.RunBounds NPComplete.CookLevin.Tableau.CellEvolution \
    NPComplete.CookLevin.Tableau.NextIndex NPComplete.CookLevin.Tableau.TransOneWitness \
    NPComplete.CookLevin.Tableau.RunAdvance NPComplete.CookLevin.Tableau.Persistence \
    NPComplete.CookLevin.Tableau.SATRun NPComplete.CookLevin.Tableau.StepsToBridge \
    NPComplete.CookLevin.Tableau.TapeEquality NPComplete.CookLevin.Tableau.Forward \
    TableauBridge ALS Core CoreCone CoreGen CoreNF CoreNFYes CoreALS CoreALSSound CoreALSComplete CoreLemmaA CoreExp CoreExpEq CoreExpHof TableauTM CookLevin FixedCBP ALSLower GuessALS GuessALSTM ALSClassification EtrInv \
    Core.Alg Core.Narrow Core.Balance Core.Problem Core.Spec Core.Template Core.TemplateCore Core.CoreErr \
    ArtGallery.Spec ArtGallery.ETR.Gate ArtGallery.ETR.Ball.Norm ArtGallery.ETR.Ball.Poly ArtGallery.ETR.Ball.Bound \
    ArtGallery.ETR.Ball.NormalForm ArtGallery.ETR.Ball.Analysis ArtGallery.ETR.Ball.Charpoly ArtGallery.ETR.Ball \
    ArtGallery.ETR.Chain ArtGallery.ETR.ChainGadget ArtGallery.ETR.ChainInv ArtGallery.ETR.Circuit \
    ArtGallery.ETR.CircuitSem ArtGallery.ETR.Reduction EtrCircuit EtrInvTM \
    Cham.Atom Cham.Vertex Cham.Geom Cham.LockCnf Cham.Lock Cham.Tile Cham.GridRigid Cham.Seams Cham.Glue Cham.Frame Cham.TileEq Cham.Tmpl Cham.TmplTile Cham.TmplPieces Cham.TmplZero Cham.TmplFrame Cham.TmplPost Cham.TmplGlue Cham.TmplGrid Cham.Bridge Cham.Slab Cham.Contact Cham.Poly Cham.Signals Cham.Layout Cham.Concrete Cham.ConcreteOK Cham.SysWF Cham.Shape Cham.Cell Cham.Cells Cham.CellT Cham.VList Cham.Pieces Cham.TriContact Cham.Inst Cham.Close Cham.CloseCells Cham.Den Cham.LockIn Cham.Balls Cham.PlaneBridge Cham.LockApp Cham.EdgeContact Cham.CellSides Cham.Contacts Cham.ContactsF Cham.ContactsA Cham.ContactsT Cham.SlabW Cham.Outline Cham.Ineqs Cham.Read Cham.Paths Cham.PathVals Cham.ChainAlg Cham.Chain Cham.Tight Cham.ChainHull Cham.Sound Cham.Exact Cham.Conc Cham.Place Cham.AreaUp Cham.Const Cham.Yes Cham.TMBase Cham.TMSys Cham.TMLay Cham.TMGrid Cham.TMGridM Cham.TMCell Cham.TMCellM Cham.TMOut Cham.TMBud Cham.TMOutM Cham.AreaTM Core.AreaCore Per.Cal Per.Strip Per.Scan Per.Frame Per.Shrink Per.FrameFix Per.Grid Per.PT Per.PTCover Per.Mult Per.Chord Per.RigBase Per.RigFace Per.RigTag Per.RigScan Per.RigGrid Per.RigHyp Per.Shift Per.RigErr Per.RigTri Per.RigAnc Per.RigJun Per.RigNotch Per.RigGlue Per.RigId Per.RigBnd Per.RigNum Per.RigRun Per.RigPlug Per.GridMk Per.Pocket Per.Lock Per.Roof Per.PLay Per.PCell Per.PLayOK Per.POutP Per.POut Per.PIneqs Per.PCont Per.PContF Per.PFloor Per.Lay Per.LayLam Per.LayCut Per.LaySys Per.LayOK Per.LayPath Per.LayRoof Per.Exact Per.LayOut Per.PathVal Per.CutVal Per.Tiling Per.Acct Per.AcctB Per.RoofAng Per.SysRes Per.ExactB Per.BudMk Per.CutSupp Per.OutIn Per.Place Per.Nom Per.TopVal Per.SoundA Per.SoundD Per.SoundW Per.SoundG Per.Sound Per.TmplFact Per.WalkUp Per.CSig Per.CPath Per.CPathS Per.CCell Per.CData Per.CPlace Per.CSpec Per.CLen Per.CDisj Per.CEnv Per.CYes Per.Param Per.CoreSize Per.TMCore Per.TMPCtxDef Per.TMPCtx Per.TMGrid Per.TMOutBase Per.PerTM
fi
deps=$(cd "$conn" && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/.build:$deps"
mkdir -p .build
case "$stage" in
  audit) replay=0 ;;
  all|1|2|3|4|5|6|replay) ;;
  *) echo "Invalid stage: $stage" >&2; exit 1 ;;
esac
index=0
for module in "$@"; do
  index=$((index+1))
  if [[ "$stage" != all && "$stage" != "$((1+(index-1)/100))" ]]; then continue; fi
  echo "Lean  $module"
  # Vendored modules such as NPComplete.CookLevin.TM0 live in NPComplete/CookLevin/TM0.lean.
  path=${module//.//}
  mkdir -p ".build/$(dirname "$path")"
  lean -DwarningAsError=true -o ".build/$path.olean" "$path.lean" | tee ".build/$path.log"
  if grep 'depends on axioms:' ".build/$path.log" | grep -vF '[propext, Classical.choice, Quot.sound]'; then
    exit 1
  fi
done
if [[ "$stage" != all && "$stage" != replay && "$stage" != audit ]]; then exit 0; fi
if (( replay )); then
  main_mods=()
  core_mods=()
  for module in "$@"; do
    case "$module" in
      Core.*) core_mods+=("$module") ;;
      *) main_mods+=("$module") ;;
    esac
  done
  if (( ${#main_mods[@]} )); then
    echo "Replay  ${#main_mods[@]} modules (leanchecker --fresh CheckAll)"
    printf 'import %s\n' "${main_mods[@]}" >.build/CheckAll.lean
    lean --root=.build -o .build/CheckAll.olean .build/CheckAll.lean
    leanchecker --fresh CheckAll
  fi
  if (( ${#core_mods[@]} )); then
    echo "Replay  ${#core_mods[@]} Core/* modules (leanchecker --fresh CheckCore)"
    printf 'import %s\n' "${core_mods[@]}" >.build/CheckCore.lean
    lean --root=.build -o .build/CheckCore.olean .build/CheckCore.lean
    leanchecker --fresh CheckCore
  fi
  echo "Replay  ok"
fi

if [[ "$stage" == replay || "$stage" == audit || -f .build/Per/PerTM.olean ]]; then
  printf 'import Per.PerTM\n#check Hull.classification\n#print axioms Hull.classification\n' >.build/Audit.lean
  lean .build/Audit.lean | tee .build/audit.log
  grep -F "Hull.classification' depends on axioms: [propext, Classical.choice, Quot.sound]" .build/audit.log
fi
