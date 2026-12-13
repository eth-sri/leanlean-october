module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.FinalAutonomous
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.FinalEvolution
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic

/-!
# Localised kinetic Aleksandrov estimate for autonomous coefficients

Companion paper, Corollary 1.3 (localised form of Theorem 1.2). The Hörmander
hypoellipticity theorem is supplied by the `hormander` package and classical Dirichlet
solvability (Lieberman, Theorem 5.14) is proved in this library, so the statement carries
no extra hypotheses.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Autonomous
open HypoellipticAleksandrov MeasureTheory Set
open scoped ENNReal

/-- Localized autonomous scalar Aleksandrov estimate (companion paper, Corollary 1.3). -/
theorem kinetic_aleksandrov_autonomous_localised
    (lam Lam p : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp : 1 + bellmanAdjointExponent (Lam / lam)
      ((le_div_iff₀ hlam).2 (by simpa only [one_mul] using hLam)) < p) :
    ∃ C, 0 ≤ C ∧
      ∀ P₀ R, 0 < R →
      ∀ a,
        Measurable (Function.uncurry a) →
        (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (f u : KineticPoint 1 → ℝ),
        Measurable (fun P : backwardCylinder P₀ R => f P) →
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        Parabolic.IsKineticC112On u (backwardCylinder P₀ R) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          autonomousScalarOperator a u P ≤ f P) →
        MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder P₀ R)) →
        ∀ P ∈ closure (backwardCylinder P₀ R),
          u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
            C * R ^ (2 - 6 / p) *
              (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal p)
                (volume.restrict (backwardCylinder P₀ R))).toReal :=
                  kinetic_aleksandrov_autonomous_localised_relative_of_below_four_density
                    (below_four_density_of_frontier autonomousRemainingFrontier_holds ) lam Lam p hlam hLam hp

end HypoellipticAleksandrov.KineticAleksandrov
