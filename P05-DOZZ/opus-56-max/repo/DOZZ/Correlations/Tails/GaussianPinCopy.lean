module

public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import Mathlib.Probability.Independence.Basic
import DOZZ.GFFStructure.OffCenterDecomposition
import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound

public section

open MeasureTheory ProbabilityTheory

namespace DOZZ.Proofs

/-- The regressed Gaussian family can be restored with an independent copy of the pin.
The equality concerns the whole product sigma algebra, not only scalar marginals. -/
theorem gaussian_pin_copy_law {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Option I → Ω → ℝ} (hZ : IsGaussianProcess Z P) (hZm : Measurable  fun ω j => Z j ω ) {v : ℝ} (hv : v ≠ 0) (hvar : covariance (Z none) (Z none) P = v) :
    P.map (fun ω j => Z j ω) =
      (P.prod P).map  fun q j => j.elim (Z none q.2)  fun i =>
        Z (some i) q.1 +  covariance (Z (some i)) (Z none) P / v  *
          (Z none q.2 - Z none q.1)   := by
  let  := hZ.isProbabilityMeasure
  let a (i : I) := covariance (Z (some i)) (Z none) P / v
  let R : Ω → I → ℝ := fun ω i => Z (some i) ω - a i * Z none ω
  have hN : Measurable (Z none) := (measurable_pi_apply none).comp hZm
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((measurable_pi_apply _).comp hZm).sub (hN.const_mul _)
  have hRc : Measurable (fun q : Ω × Ω => R q.1) := hR.comp measurable_fst
  have hNc : Measurable (fun q : Ω × Ω => Z none q.2) := hN.comp measurable_snd
  have hcopy := (indepFun_prod (μ := P) (ν := P) hR hN).symm.map_prod_eq_prod_map_map
    hNc.aemeasurable hRc.aemeasurable
  rw [show (P.prod P).map _ = P.map (Z none) by
      simp [← Function.comp_def, ← Measure.map_map hN measurable_snd], show (P.prod P).map _ = P.map R by
      simp [← Function.comp_def, ← Measure.map_map hR measurable_fst], ← (show IndepFun _ _ P by
      let  := hZ.isProbabilityMeasure
      let a i := covariance (Z (some i)) (Z none) P / v
      have hG : IsGaussianProcess (fun j : Option I => fun ω => j.elim (Z none ω) fun i => Z (some i) ω - a i * Z none ω) P := by
          classical
          apply hZ.of_isGaussianProcess
          intro j
          let S : Finset (Option I) := {j, none}
          let p : S := ⟨j, by simp [S]⟩
          let q : S := ⟨none, by simp [S]⟩
          let L : (S → ℝ) →L[ℝ] ℝ :=
            match j with
            | none => ContinuousLinearMap.proj q
            | some i => ContinuousLinearMap.proj p - a i • ContinuousLinearMap.proj q
          refine ⟨S, L, fun ω => ?_⟩
          cases j <;> simp [L, p, q, Finset.restrict_def]
      have h := (show IsGaussianProcess
          (Sum.elim (fun _ : Unit => Z none)
            fun i ω => Z .. - a i * Z ..) P by
          convert hG.comp_right (Sum.elim (fun _ : Unit => (none : Option I)) some) using 1
          funext j ω
          cases j <;> rfl).indepFun_of_covariance_eq_zero
        (fun _ => hZ.aemeasurable none) (fun i => hG.aemeasurable (some i))
        fun _ i => ?_
      · exact h.comp (measurable_pi_apply ()) measurable_id
      · have hN := (hZ.hasGaussianLaw_eval none).memLp_two
        rw [covariance_comm, covariance_fun_sub_left (hZ.hasGaussianLaw_eval _).memLp_two (hN.const_mul _) hN,
          covariance_const_mul_left, hvar]
        simp [a, div_mul_cancel₀ _ hv]).map_prod_eq_prod_map_map hN.aemeasurable hR.aemeasurable] at hcopy
  let restore : ℝ × (I → ℝ) → Option I → ℝ := fun q j =>
    j.elim q.1 fun i => q.2 i + a i * q.1
  have hr : Measurable restore := by
    apply measurable_pi_iff.mpr
    intro j
    cases j with
    | none => exact measurable_fst
    | some i =>
      measurability
  have he := congrArg (fun μ => μ.map restore) hcopy
  rw [Measure.map_map hr (hNc.prodMk hRc),
    Measure.map_map hr (hN.prodMk hR)] at he
  have hsource : (restore ∘ fun ω => (Z none ω, R ω)) = fun ω j => Z j ω := by
    funext ω j
    cases j <;> simp only [restore, Function.comp_def, Option.elim_none,
      Option.elim_some, R]
    simp
  have htarget : (restore ∘ fun q : Ω × Ω => (Z none q.2, R q.1)) =
      fun q j => j.elim (Z none q.2) (fun i =>
        Z (some i) q.1 + (covariance (Z (some i)) (Z none) P / v) *
          (Z none q.2 - Z none q.1)) := by
    grind
  grind

end DOZZ.Proofs
