module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import PDEFoundation.Ambient.Basis

/-!
# Finite-vector `L^p` convergence

This file turns coordinatewise `L^p` convergence of native vector fields into
`L^p` convergence of their explicit Euclidean magnitudes.  The finite
coordinate sum is used only as a convergence majorant; the resulting norm is
the exact Euclidean norm and carries no comparison constant.
-/

@[expose] public noncomputable section

namespace PDE

open scoped ENNReal
open MeasureTheory

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Coordinatewise `L^p` convergence of native vector fields implies
`L^p` convergence of their explicit Euclidean difference. -/
theorem tendsto_eLpNorm_vecEuclideanNorm_sub_zero_of_coordinate
    {d} {p}
    {F : ℕ → α → Vec d} {G : α → Vec d}
    (hp : 1 ≤ p)
    (hMeas :
      ∀ n i,
        AEStronglyMeasurable
          (fun x => F n x i - G x i) μ)
    (hCoordinate :
      ∀ i,
        Filter.Tendsto
          (fun n =>
            eLpNorm (fun x => F n x i - G x i) p μ)
          Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n =>
        eLpNorm
          (fun x => vecEuclideanNorm (F n x - G x))
          p μ)
      Filter.atTop (nhds 0) := by
  have hCoordinateAbs :
      ∀ i,
        Filter.Tendsto
          (fun n =>
            eLpNorm (fun x => |F n x i - G x i|) p μ)
          Filter.atTop (nhds 0) := by
    intro i
    have hFunctions := by
      funext n
      simpa only [Real.norm_eq_abs] using!
        eLpNorm_norm (fun x => F n x i - G x i) (p := p) (hMeas n i)
    rw [hFunctions]
    exact hCoordinate i
  refine     tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_
      (fun _ => zero_le) (by
        intro n
        calc
          eLpNorm
              (fun x => vecEuclideanNorm (F n x - G x))
              p μ ≤
            eLpNorm
              (fun x =>
                ∑ i : Fin d, |F n x i - G x i|)
              p μ := by
            apply eLpNorm_mono_ae
              (by
                have hsquare i := ((hMeas n) i).pow 2
                have hsum : AEStronglyMeasurable (fun x => ∑ i : Fin d, (fun x => F n x - G x) x i ^ 2) μ := by
                  convert Finset.aestronglyMeasurable_sum Finset.univ
                    (fun i _ => hsquare i) using 1
                  ext x
                  simp
                exact Real.continuous_sqrt.comp_aestronglyMeasurable (by
                  simpa [vecEuclideanNorm, vecNormSq_eq_sum_sq] using hsum))
            filter_upwards with x
            simpa [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _),
              abs_of_nonneg (Finset.sum_nonneg fun i _hi =>
                abs_nonneg (F n x i - G x i)),
              Pi.sub_apply] using
                vecEuclideanNorm_le_sum_abs (F n x - G x)
          _ ≤
              ∑ i : Fin d,
                eLpNorm
                  (fun x => |F n x i - G x i|)
                  p μ := by
            rw [← Finset.sum_fn]
            exact
              eLpNorm_sum_le
                hp)
  simpa using
    tendsto_finsetSum Finset.univ
      (fun i _hi => hCoordinateAbs i)

end

end PDE
