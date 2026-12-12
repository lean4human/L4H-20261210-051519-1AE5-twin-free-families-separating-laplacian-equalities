-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.SpectralGraph.TwinFreeThetaSeparation

open D5.S3.Combinatorics.SpectralGraph

theorem wishpool_solution : wishpool_target_prop := by
  classical
  first
  | exact TwinFreeThetaSeparation.result
  | simpa only [wishpool_target_prop, TwinFreeThetaSeparation.claim,
      AKS2610.TwinFree, TwinFreeThetaStructure.TwinFree,
      AKS2610.metricDimension, TwinFreeThetaStructure.metricDimension,
      AKS2610.Resolves, Function.Injective,
      AKS2610.mmL, TwinFreeThetaStructure.mmL, AKS2610.mmQ, TwinFreeThetaStructure.mmQ,
      AKS2610.signlessLaplacian, TwinFreeThetaStructure.signlessLaplacian,
      AKS2610.maximumMultiplicity, TwinFreeThetaStructure.maximumMultiplicity,
      AKS2610.eigenspace, Module.End.hasEigenvalue_iff, Module.End.eigenspace,
      TwinFreeThetaStructure.multiplicity, Nat.add_zero, and_comm, eq_comm]
      using TwinFreeThetaSeparation.result
