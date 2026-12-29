import Theory.Basic
import Theory.ProofComplexity.Resolution
import Theory.ProofComplexity.PHP
import Theory.ProofComplexity.CriticalAssignments
import Theory.ProofComplexity.ClauseComplexity
import Theory.ProofComplexity.MonotoneWidth
import Theory.ProofComplexity.MatchingRestriction
import Theory.ProofComplexity.MonotoneCalculus
import Theory.ProofComplexity.Width
import Theory.ProofComplexity.SizeWidth
import Theory.ProofComplexity.FinGraph
import Theory.ProofComplexity.MGG
import Theory.ProofComplexity.MGG.Factor2Inv4
import Theory.ProofComplexity.Tseitin
import Theory.ProofComplexity.CSExpansion
import Theory.ProofComplexity.CuttingPlanes
import Theory.ProofComplexity.CuttingPlanesInterp
import Theory.ProofComplexity.Sunflower
import Theory.ProofComplexity.MonotoneClique
import Theory.ProofComplexity.CliqueBound
import Theory.ProofComplexity.CliqueArith
import Theory.ProofComplexity.CliqueFinal
import Theory.ProofComplexity.RealToBool
import Theory.ProofComplexity.CuttingPlanesStar
import Theory.ProofComplexity.CuttingPlanesFinal
import Theory.ProofComplexity.AC0pFrege
import Theory.ProofComplexity.Smolensky
import Theory.ProofComplexity.SmolenskyParity
import Theory.ProofComplexity.Smolensky2
import Theory.ProofComplexity.Switching
import Theory.ProofComplexity.Matching
import Theory.ProofComplexity.MatchingSwitch
import Theory.ProofComplexity.KEval
import Theory.ProofComplexity.PHPKEval
import Theory.ProofComplexity.KEvalBuild
import Theory.ProofComplexity.PHPFrege
import Theory.ProofComplexity.PolyCalc
import Theory.ProofComplexity.TseitinPC
import Theory.ProofComplexity.TseitinBool
import Theory.ProofComplexity.PCSizeDegree
import Theory.ProofComplexity.TseitinSize
import Theory.ProofComplexity.ResLin
import Theory.ProofComplexity.ResLinDag
import Theory.ProofComplexity.ResLinBPHP
import Theory.ProofComplexity.Rado
import Theory.ProofComplexity.ResLinGame
import Theory.ProofComplexity.ResLinF
import Theory.ProofComplexity.ResLinFPC
import Theory.ProofComplexity.ResLinFNorm
import Theory.ProofComplexity.ResLinFRst
import Theory.ProofComplexity.ResLinFImg
import Theory.ProofComplexity.ResLinFLift
import Theory.ProofComplexity.ResLinFWidth
import Theory.ProofComplexity.ResLinFSize
import Theory.ProofComplexity.ResLinTseitin
import Theory.ProofComplexity.ResDag
import Theory.ProofComplexity.ResLinFDag
import Theory.ProofComplexity.ResLinFAtom
import Theory.ProofComplexity.ResLinFBack
import Theory.ProofComplexity.ResLinDagSize
import Theory.ProofComplexity.ExpanderMixing
import Theory.ProofComplexity.ExpanderMGG
import Theory.ProofComplexity.ExpanderParams
import Theory.ProofComplexity.ARBound
import Theory.ProofComplexity.TseitinEdgeCNF
import Theory.ProofComplexity.GreenBinom
import Theory.ProofComplexity.GreenImmunity
import Theory.ProofComplexity.GreenTseitin
import Theory.ProofComplexity.ResLinTseitinEdge
import Theory.ProofComplexity.Closure
import Theory.ProofComplexity.ClosurePivot
import Theory.ProofComplexity.Lift
import Theory.ProofComplexity.LiftDup
import Theory.ProofComplexity.LiftPHP
import Theory.ProofComplexity.BraunDag
import Theory.ProofComplexity.BraunAssembly
import Theory.ProofComplexity.QPart
import Theory.ProofComplexity.Designs
import Theory.ProofComplexity.CountMass
import Theory.ProofComplexity.QSwitch
import Theory.ProofComplexity.QTree
import Theory.ProofComplexity.QKEval
import Theory.ProofComplexity.QLevel
import Theory.ProofComplexity.CountQ
import Theory.ProofComplexity.Bridge.Encoding
import Theory.ProofComplexity.Bridge.Complexity
import Theory.ProofComplexity.Bridge.FormulaEncoding
import Theory.ProofComplexity.Bridge.ProofSystem
import Theory.ProofComplexity.Bridge.CookReckhow
import Theory.ProofComplexity.Bridge.CookLevin
import Theory.ProofComplexity.Bridge.StackProg
import Theory.ProofComplexity.Bridge.Tableau
import Theory.ProofComplexity.Bridge.FProg
import Theory.ProofComplexity.Bridge.Generator
import Theory.ProofComplexity.Bridge.GeneratorCost
import Theory.ProofComplexity.Bridge.GeneratorOk
import Theory.ProofComplexity.Bridge.GeneratorBound
import Theory.ProofComplexity.Bridge.TM2CM
import Theory.ProofComplexity.Bridge.Reduction
import Theory.ProofComplexity.Bridge.Hard
import Theory.ProofComplexity.C1Rank
import Theory.ProofComplexity.C1Sim
import Theory.ProofComplexity.C1DegSize
import Theory.ProofComplexity.C1Params
import Theory.ProofComplexity.C1Tseitin
import Theory.ProofComplexity.C1Real
import Theory.ProofComplexity.C1Final
import Theory.ProofComplexity.TseitinExplicit
import Theory.ProofComplexity.TseitinSat
import Theory.ProofComplexity.PangComplete
import Theory.ProofComplexity.TseitinNonvacuity
import Theory.ProofComplexity.TseitinIndexed
import Theory.ProofComplexity.EmbedStd
import Theory.ProofComplexity.EmbedTree
import Theory.ProofComplexity.EmbedUsual
import Theory.ProofComplexity.EmbedPangLin
import Theory.ProofComplexity.EmbedPang
import Theory.ProofComplexity.EmbedPangBack
import Theory.ProofComplexity.EmbedXorLin
import Theory.ProofComplexity.FregeRankBridge
import Theory.ProofComplexity.FregeDepth1Frontier
import Theory.ProofComplexity.PolyIndCalc
import Theory.ProofComplexity.FregeDegBridge
import Theory.ProofComplexity.FregeDegFrontier
import Theory.ProofComplexity.FregeWideAnd
import Theory.ProofComplexity.PICTree
import Theory.ProofComplexity.FregeTree
import Theory.ProofComplexity.EmbedPangR
import Theory.ProofComplexity.EmbedXorBack
import Theory.ProofComplexity.FregeModArith
import Theory.ProofComplexity.FregeModElim
import Theory.ProofComplexity.FregeModRepair
import Theory.ProofComplexity.FregeModLib
import Theory.ProofComplexity.FregeModPang
import Theory.ProofComplexity.FregeModTseitin
import Theory.ProofComplexity.BKZHyp
import Theory.ProofComplexity.BKZHypFrontier
import Theory.ProofComplexity.BKZRetract
import Theory.ProofComplexity.BKZRetractFrontier
import Theory.ProofComplexity.FregeModSep
import Theory.ProofComplexity.ReviewFollowups
import Theory.ProofComplexity.ReviewNonvacuity
import Theory.ProofComplexity.ReviewPadding
import Theory.ProofComplexity.PadExact
import Theory.ProofComplexity.C1Exact
import Theory.ProofComplexity.ConnerydCriterion
import Theory.ProofComplexity.ConnerydSim
import Theory.ProofComplexity.ConnerydParams
import Theory.ProofComplexity.ConnerydMain
import Theory.ProofComplexity.ConnerydFrontier
import Theory.ProofComplexity.GaussHermStd
import Theory.ProofComplexity.GaussHermModel
import Theory.ProofComplexity.GaussHermTridiag
import Theory.ProofComplexity.GaussHermHouseholder
import Theory.ProofComplexity.GaussHermTails
import Theory.ProofComplexity.GaussHermTopEig
import Theory.ProofComplexity.GaussHermSecondDiff
import Theory.ProofComplexity.GaussHermTridiagMat
import Theory.ProofComplexity.GaussHermWeyl
import Theory.ProofComplexity.GaussHermSpectrum
import Theory.ProofComplexity.GaussHermCharPoly
import Theory.ProofComplexity.GaussHermBulk
import Theory.ProofComplexity.GaussHermGap
import Theory.ProofComplexity.GaussHermGapLimit
import Theory.ProofComplexity.GaussHermInterface

/-!
# SATurday Theory Library

Main entry point for the SATurday formal verification library.

Reboot (2026-08-03): the library now targets the proof complexity ladder.
The old circuit, sunflower, and sheaf modules were archived to archive/theory
after the program audit; see docs/postmortems/ for the reasons.

## Modules
- `Theory.Basic`: fundamental smoke lemmas verifying the Lean setup
- `Theory.ProofComplexity.*`: the active ladder (resolution first)
- `Theory.ProofComplexity.CuttingPlanes`: R3 cutting planes and clique coloring
- `Theory.ProofComplexity.Bridge.*`: R5 Cook Reckhow bridge (P NP coNP)

Acceptance bar for anything imported here: compiles, zero sorries, and
axioms limited to propext, Classical.choice, Quot.sound
(enforced by scripts/check_axioms.sh).

LOG: Theory library root module for the proof complexity ladder
-/
