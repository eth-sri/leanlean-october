module

public import DOZZ.Hypergeom.Planar.RadialCriteria
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.MetricSpace.ProperSpace

public section

open MeasureTheory Set Metric
open scoped Topology

namespace DOZZ.Proofs

variable {s : Set ℂ} {z : ℂ}

theorem continuousOn_norm_comp_rpow {f : ℂ → ℂ} (hf : Continuous f) (hs : ∀ u ∈ s, f u ≠ 0) (p : ℝ) :
    ContinuousOn (fun u => ‖f u‖ ^ p) s := (continuous_norm.comp hf).continuousOn.rpow_const fun u hu =>
                                       Or.inl (norm_ne_zero_iff.mpr (hs u hu))

theorem integrableOn_mul_factor_iff (hs : MeasurableSet s) {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g) (hnf : ∀ x, 0 ≤ f x) {c C : ℝ} (hc : 0 < c) (hlower : ∀ x ∈ s, c ≤ g x) (hupper : ∀ x ∈ s, g x ≤ C) :
    IntegrableOn (fun x => f x * g x) s volume ↔ IntegrableOn f s volume := by
  constructor
  · intro hfg
    apply (hfg.const_mul c⁻¹).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hnf x)]
    have hprod : c * f x ≤ f x * g x := by
      nlinarith [mul_le_mul_of_nonneg_left (hlower x hx) (hnf x)]
    exact Eq.trans_le (by field_simp) (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hc.le))
  · intro hf
    apply (hf.const_mul C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hs] with x hx
    change |_ * _| ≤ C * _
    grind [abs_of_nonneg, mul_nonneg, le_trans, mul_le_mul_of_nonneg_left]

theorem exists_rpow_interval_bounds {A B s : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∃ c C , 0 < c ∧ 0 < C ∧ ∀ x, A ≤ x → x ≤ B → c ≤ x ^ s ∧ x ^ s ≤ C := by
  by_cases hs : 0 ≤ s
  · refine ⟨A ^ s, B ^ s, by positivity,
      Real.rpow_pos_of_pos (by linarith) s, ?_⟩
    grind [Real.rpow_le_rpow]
  · refine ⟨B ^ s, A ^ s, Real.rpow_pos_of_pos (by linarith) s,
      by positivity, ?_⟩
    grind [Real.rpow_le_rpow_of_nonpos]

theorem norm_sub_bounds_on_ball_zero {R : ℝ} {u : ℂ} (hu : u ∈ ball 0 R) :
    ‖z‖ - R ≤ ‖u - z‖ ∧ ‖u - z‖ ≤ ‖z‖ + R := by
  have huR : ‖u‖ < R := by simp_all
  have htriangle := norm_add_le (z - u) u
  rw [show  z - u  + u = z by abel] at htriangle
  have heq : ‖z - u‖ = ‖u - z‖ := by rw [← norm_neg, neg_sub]
  constructor
  · linarith
  · calc
      _ = ‖u + (-z)‖ := by rfl
      _ ≤ ‖u‖ + ‖z‖ := by simpa using norm_add_le u (-z)
      _ ≤ _ := by nlinarith

theorem integrableOn_two_point_rpow_iff (a b : ℝ) (hz : z ≠ 0) :
    Integrable (fun u  => ‖u‖ ^ a * ‖u - z‖ ^ b) volume ↔
      -2 < a ∧ -2 < b ∧ a + b < -2 := by
  have hzpos  := norm_pos_iff.mpr hz
  let δ := ‖z‖ / 3
  let R := 2 * ‖z‖
  let s₀ := ball (0 : ℂ) δ
  let sz := ball z δ
  let sm := Metric.closedBall (0 : ℂ) R ∩ (s₀ ∪ sz)ᶜ
  let st := (ball (0 : ℂ) R)ᶜ
  have hδ : 0 < δ := by positivity
  have hδz : δ < ‖z‖ := by grind
  have h0 : IntegrableOn (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b) (ball 0 δ) volume ↔ -2 < a := by
      have hAB : ‖z‖ - δ ≤ ‖z‖ + δ := by linarith
      obtain ⟨c, C, hc, hC, hbounds⟩ :=
        exists_rpow_interval_bounds  (sub_pos.mpr hδz) hAB
      have hfactorBounds : ∀ u ∈ ball (0 : ℂ) δ,
          c ≤ ‖u - z‖ ^ b ∧ ‖u - z‖ ^ b ≤ C := by
        intro u hu
        rcases norm_sub_bounds_on_ball_zero hu with ⟨hlo, hhi⟩
        exact hbounds _ hlo hhi
      rw [integrableOn_mul_factor_iff (Metric.isOpen_ball.measurableSet)
    (measurable_norm_rpow a) (by fun_prop)
    (fun u => Real.rpow_nonneg (norm_nonneg u) a) hc
    (fun u hu => (hfactorBounds u hu).1) fun u hu => (hfactorBounds u hu).2, integrableOn_norm_rpow_ball_iff a δ hδ]
  have hzLocal : IntegrableOn (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b) (ball z δ) volume ↔ -2 < b := by
      have hAB : ‖z‖ - δ ≤ ‖z‖ + δ := by linarith
      obtain ⟨c, C, hc, hC, hbounds⟩ :=
        exists_rpow_interval_bounds (s := a) (sub_pos.mpr hδz) hAB
      have hfactorBounds : ∀ u ∈ ball z δ, c ≤ ‖u‖ ^ a ∧ ‖u‖ ^ a ≤ C := by
        intro u hu
        rcases (show ‖z‖ - δ ≤ ‖u‖ ∧ ‖u‖ ≤ ‖z‖ + δ by
            have huR : ‖u - z‖ < δ := by simpa [dist_eq_norm] using hu
            have hsum : u = z + (u - z) := by abel
            have hzrep : u - (u - z) = z := by abel
            have htriangle' : ‖u - (u - z)‖ ≤ ‖u‖ + ‖u - z‖ := by
              grind [sub_eq_add_neg, norm_neg, norm_add_le] 
            rw [hzrep] at htriangle'
            constructor
            · linarith
            · exact (congrArg norm hsum).trans_le ((norm_add_le _ _).trans (by linarith))) with ⟨hlo, hhi⟩
        grind
      rw [show (fun u  => ‖u‖ ^ a * ‖u - z‖ ^ b) =
          fun u => ‖u - z‖ ^ b * ‖u‖ ^ a by grind]
      exact (integrableOn_mul_factor_iff (Metric.isOpen_ball.measurableSet)
    (by fun_prop) (measurable_norm_rpow a)
    (fun u => Real.rpow_nonneg (norm_nonneg _) b) hc
    (fun u hu => (hfactorBounds u hu).1) fun u hu => (hfactorBounds u hu).2).trans (by
          let τ (v : ℂ) := v + z
          exact (show IntegrableOn _ _ volume ↔
              IntegrableOn _ _ volume by
              rw [← show τ '' ball (0 : ℂ) δ = ball z δ by aesop]
              simpa [τ, Function.comp_def] using
                (MeasureTheory.measurePreserving_add_right volume z).integrableOn_image
                  (Homeomorph.addRight z).measurableEmbedding (s := ball 0 δ)
                  (f := fun u : ℂ => ‖u - z‖ ^ b)).trans (integrableOn_norm_rpow_ball_iff b δ hδ))
  have htail : IntegrableOn (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b) (ball 0 (2 * ‖z‖))ᶜ volume ↔ a + b < -2 := by
      let R := 2 * ‖z‖
      let q (u : ℂ) := ‖u - z‖ / ‖u‖
      have hqnonneg u : 0 ≤ q u := div_nonneg (norm_nonneg _) (norm_nonneg _)
      obtain ⟨c, C, hc, hC, hbounds⟩ :=
        exists_rpow_interval_bounds (A := (1 / 2 : ℝ)) (B := (3 / 2 : ℝ)) (s := b)
          (by norm_num) (by norm_num)
      have hfactorBounds : ∀ u ∈ (ball (0 : ℂ) R)ᶜ,
          c ≤ q u ^ b ∧ q u ^ b ≤ C := by
        intro u hu
        rcases (show (1 / 2 : ℝ) ≤ ‖u - z‖ / ‖u‖ ∧ ‖u - z‖ / ‖u‖ ≤ 3 / 2 by
            have hnorm : R ≤ ‖u‖ := by
              simp_all
            have huPos  := lt_of_lt_of_le (norm_pos_iff.mpr hz) (by nlinarith)
            have hsub : ‖u‖ - ‖z‖ ≤ ‖u - z‖ := by
              have hsum :  u - z  + z = u := by abel
              grind [norm_add_le]
            have hadd : ‖u - z‖ ≤ ‖u‖ + ‖z‖ := by
              bound
            constructor
            · apply (le_div_iff₀ huPos).2
              linarith
            · apply (div_le_iff₀ huPos).2
              linarith) with ⟨hlo, hhi⟩
        grind
      have hEqOn : EqOn
          (fun u  => ‖u‖ ^ a * ‖u - z‖ ^ b)
          (fun u => ‖u‖ ^ (a + b) * q u ^ b) (ball 0 R)ᶜ := by
        intro u hu
        have hnorm : R ≤ ‖u‖ := by
          simp_all
        change _ * _ = _ * _
        rw [show ‖u - z‖ ^ b = ‖u‖ ^ b * q u ^ b by
            have hmul : ‖u‖ * q u = ‖u - z‖ := by
              grind
            grind [Real.mul_rpow]]
        grind [Real.rpow_add]
      rw [integrableOn_congr_fun (μ := volume) hEqOn
    (MeasurableSet.compl Metric.isOpen_ball.measurableSet), integrableOn_mul_factor_iff
      (MeasurableSet.compl Metric.isOpen_ball.measurableSet)
      (measurable_norm_rpow _) (by fun_prop)
      (fun u => Real.rpow_nonneg (norm_nonneg u) _) hc
      (fun u hu => (hfactorBounds u hu).1) fun u hu => (hfactorBounds u hu).2, integrableOn_norm_rpow_ball_compl_iff _ R (by positivity)]
  have hsm_avoid_z : ∀ u ∈ sm, u - z ≠ 0 := by
    intro u hu huz
    have hcenter : z ∈ sz := by
      dsimp [sz]
      simp_all
    grind
  have hmiddle : IntegrableOn (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b) sm volume :=
    ((continuousOn_norm_comp_rpow continuous_id (by
      intro u hu huz
      have hzero : (0 : ℂ) ∈ s₀ := by
        dsimp [s₀]
        simp_all
      grind) a).mul (continuousOn_norm_comp_rpow (continuous_id.sub continuous_const) hsm_avoid_z b)).integrableOn_compact ((isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (Metric.isClosed_closedBall.inter <| isClosed_compl_iff.mpr
                                                                                                          (Metric.isOpen_ball.union Metric.isOpen_ball)) (by
                                                           grind))
  rw [← integrableOn_univ, show univ = s₀ ∪ (sz ∪ (sm ∪ st)) by
      ext u
      simp
      by_cases htail' : u ∈ st
      · grind
      · have huBall : u ∈ ball (0 : ℂ) R := by
          grind
        by_cases hu₀ : u ∈ s₀
        · grind
        · by_cases huz' : u ∈ sz
          · grind
          · apply Or.inr (Or.inr (Or.inl ?_))
            refine ⟨?_, ?_⟩
            · simpa using le_of_lt
                (by simp_all)
            grind, integrableOn_union, integrableOn_union,
    integrableOn_union]
  grind

end DOZZ.Proofs
