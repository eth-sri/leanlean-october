module

public import Erdos821.P4Probe.Family
public import Erdos821.P4Probe.ProjectionTasks

@[expose] public section

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

section
variable (P : PrimeGroups)

def analyticGroups : Blueprint.Analytic.PrimeGroups where
  size := P.count
  primes := P.primes
  small := P.smallGroups
  prime := P.prime
  disjoint := P.disjoint

/-- Uniform finite comparison hypothesis. No limiting or admissibility
assumption enters the finite cancellation lemma. -/
def LocalComparison (m Q) (h ξ ζ ε : ℝ)  :=
  let G := analyticGroups P
  ∀ a b, Blueprint.Analytic.bigSlots G a m → Blueprint.Analytic.bigSlots G b m →
    ∀ α f
      g,
      ‖Blueprint.Analytic.comparisonError G a b Q h ξ α ζ f g‖ ≤
        ε * Blueprint.Analytic.tupleNorm G b f * Blueprint.Analytic.tupleNorm G a g

end

/-- Pure finite all-pattern cancellation, conditional on the independent
symmetric projection task. Use asymmetric freed coordinates, condition on
all shared labels, and apply LocalComparison with α=θ*C. Sum the two full
exceptions before norms; their costs are sqrt(theta^block-size), with no
subset count. At most 3^(m*#big-groups) triples pay the comparison error.
The target is the literal Graph idealKernel, including both permutation
averages; all unselected auxiliary labels integrate to one. -/
def FiniteProbeCancellationTask  :=
  SymmetricFullComponentTask →
  ∀ F P J m hj
    block Q h ξ θ ζ ε,
    (∀ g, 0 < P.V g) → 1 ≤ m →
    (m + F.ell) * (m + F.ell - 1) ≤ J + F.ell →
    0 ≤ ε → LocalComparison P m Q h ξ ζ ε →
    let beta := 2 * F.ell ^ F.ell / (m : ℝ) ^ F.ell
    let b₁ := (Finset.univ.filter (fun g => block g = false)).card
    let b₂ := (Finset.univ.filter (fun g => block g = true)).card
    NormBound (P.idealMass (M := J + F.ell))
      (((probeFamily F P J m hj block Q h ξ).model 1 ζ).idealKernel θ)
      (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
        3 ^ (m * Fintype.card P.BigGroup) * ε)
