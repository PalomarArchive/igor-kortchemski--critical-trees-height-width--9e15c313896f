module

public import CriticalTrees.Cauchy.TailKaramata

public import CriticalTrees.Cauchy.LocalCauchy
public import CriticalTrees.Cauchy.ScaleLimits
public import CriticalTrees.Probability.SlowVariationUniformity
public import CriticalTrees.Probability.SlowVariationPotter

public import CriticalTrees.Cauchy.LocalSurvival
public import CriticalTrees.Cauchy.SurvivalScaleLimit
public import CriticalTrees.Cauchy.InverseRealLogLimit

public import CriticalTrees.Cauchy.InverseBounds
public import CriticalTrees.Cauchy.InverseLogLimit
public import CriticalTrees.Cauchy.SurvivalLimit

public import CriticalTrees.Cauchy.SurvivalEstimate
public import CriticalTrees.Cauchy.SurvivalHeight

public import CriticalTrees.Optimality.Main

public import CriticalTrees.Tree.Geometry
public import CriticalTrees.Tree.BreadthFirst
public import CriticalTrees.Tree.BreadthFirstDecode
public import CriticalTrees.Tree.BreadthFirstWeight
public import CriticalTrees.Tree.Finite
public import CriticalTrees.LocallyFinite.Neveu
public import CriticalTrees.LocallyFinite.BridgeLaw
public import CriticalTrees.LocallyFinite.ExcursionLaw
public import CriticalTrees.LocallyFinite.BreadthFirstLaw
public import CriticalTrees.Walk.Vervaat
public import CriticalTrees.LocallyFinite.GenerationProcess
public import CriticalTrees.LocallyFinite.Normalization
public import CriticalTrees.Law.Admissible
public import CriticalTrees.Law.CriticalSupport
public import CriticalTrees.Law.DegreeMultiset
public import CriticalTrees.Probability.ForestMax
public import CriticalTrees.Probability.ConditioningBounds
public import CriticalTrees.Walk.SourceGWRW
public import CriticalTrees.Walk.Bounds
public import CriticalTrees.Law.Exploration
public import CriticalTrees.Law.CriticalTruncation
public import CriticalTrees.Law.FiniteSpan
public import CriticalTrees.Universal.FiniteVarianceBridge
public import CriticalTrees.Universal.BridgeDomination
public import CriticalTrees.Universal.Subexponential
public import CriticalTrees.Universal.HighDegrees
public import CriticalTrees.Universal.Width
public import CriticalTrees.Universal.Main
public import CriticalTrees.Optimality.MaxDegreeRatio
public import CriticalTrees.Optimality.UniformLocalLimit
public import CriticalTrees.Probability.GaussianTail
public import CriticalTrees.Universal.TreeSize
public import CriticalTrees.Tree.VertexParent
public import CriticalTrees.Tree.Labeled
public import CriticalTrees.Probability.BernoulliBlocks
public import CriticalTrees.Tree.LabeledPlane
public import CriticalTrees.Tree.ChildOrder
public import CriticalTrees.Tree.PlaneFiber
public import CriticalTrees.Tree.Compression
public import CriticalTrees.Tree.VertexWeight
public import CriticalTrees.Law.LabelingLaw
public import CriticalTrees.Law.LabelingHeight
public import CriticalTrees.Law.LabelingDegree
public import CriticalTrees.Law.CompressionCoupling
public import CriticalTrees.Tree.FoataFuchs.DecodeProperties
public import CriticalTrees.Tree.FoataFuchs.Height
public import CriticalTrees.Tree.FoataFuchs.EncodeRepeats
public import CriticalTrees.Tree.FoataFuchs.EncodeStepTarget
public import CriticalTrees.Tree.FoataFuchs.EncodeBijection
public import CriticalTrees.Tree.FoataFuchs.PathEdges
public import CriticalTrees.Tree.FoataFuchs.GoodEstimate
public import CriticalTrees.Tree.FoataFuchs.SamplingCoupling
public import CriticalTrees.Tree.FoataFuchs.HeightAsymptotic
public import CriticalTrees.Law.Compression
public import CriticalTrees.Tree.FoataFuchs.Compression
public import CriticalTrees.Probability.UniformTransport
public import CriticalTrees.Probability.LogarithmicBlocks
public import CriticalTrees.Probability.UniformFiber
public import CriticalTrees.Examples.SourceCorrections
public import CriticalTrees.Optimality.UnaryTiltEstimates
public import CriticalTrees.Optimality.UnaryTiltExistence
public import CriticalTrees.Optimality.UniformNearMean
public import CriticalTrees.Optimality.UniformNearMeanRatio
public import CriticalTrees.Optimality.LocalDeviation
public import CriticalTrees.Optimality.LargeDegree
public import CriticalTrees.Probability.FiniteExponentialRate
public import CriticalTrees.Probability.FiniteExponentialAtoms
public import CriticalTrees.Optimality.UnaryTiltUniform
public import CriticalTrees.Probability.ScaledMassRatio
public import CriticalTrees.Probability.ExponentialMassRatio

public import CriticalTrees.Cauchy.TailMeanSlowVariation

public import CriticalTrees.Cauchy.ScaleRegularity
public import CriticalTrees.Cauchy.KeyScaleStatements
public import CriticalTrees.Cauchy.KeyMainStatements
public import CriticalTrees.Cauchy.KeyExplorationStatements
public import CriticalTrees.Optimality.KeyStochasticOrder
public import CriticalTrees.Probability.LongestRun
public import CriticalTrees.Tree.FoataFuchs.WordCount
public import CriticalTrees.Cauchy.Condensation
public import CriticalTrees.Cauchy.Examples
public import CriticalTrees.Cauchy.ScalarLimitProof
public import CriticalTrees.Cauchy.Example3
public import CriticalTrees.Cauchy.ExampleProducts
public import CriticalTrees.Optimality.OpenQuestionEquivalence
public import CriticalTrees.Optimality.PrintedRouteHubTrees
public import CriticalTrees.Optimality.PrintedRouteAssembly
public import CriticalTrees.Cauchy.DerivativeRoute
public import CriticalTrees.MainResults

/-!
# Critical trees are neither too short nor too fat

Development for arXiv:2311.06163v2 (`cauchy_revision.tex`). The entry point includes
all integrated geometry, constructed-law, and ordinary probability helpers.
Precise source coverage, independent reviews and remaining main-result obligations
are recorded in `FORMALIZATION_REPORT.md`.
-/
