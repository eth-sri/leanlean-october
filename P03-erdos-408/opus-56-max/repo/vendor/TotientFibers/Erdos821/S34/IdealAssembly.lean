module

public import Erdos821.S34.ComparisonKernel
public import Erdos821.S34.ProbeTasks

public section

namespace Erdos821.S34Core

theorem comparisonEstimate_proof : Blueprint.ComparisonEstimate :=
  @Blueprint.Analytic.comparison_kernel_proof
