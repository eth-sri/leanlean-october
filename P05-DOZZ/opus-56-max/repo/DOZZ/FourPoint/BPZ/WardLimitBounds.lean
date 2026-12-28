module

public import DOZZ.FourPoint.BPZ.WardLimitKernel
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.WardPsiKernel
public import DOZZ.FourPoint.BPZ.WardPsiPath
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.FourPoint.BPZ.WeakConv
public import DOZZ.FourPoint.BPZ.WeakConvGrid

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The antisymmetrized kernel `(φ(x)ρ(y) − φ(y)ρ(x)) k(x) k(y) L(x − y) / 2`. -/
def bpzSymKer (φ ρ k L : ℂ → ℝ) (x y : ℂ) : ℝ :=
  (φ x * ρ y - φ y * ρ x) * (k x * k y) * L (x - y) / 2

/-- The far-region test function `x ↦ ∫ (1 − ρ(y)) k₂(y) φ(x) k(x) L(x − y) dm(y)`. -/
def bpzMixTest (φ ρ k k₂ L : ℂ → ℝ) (m : Measure ℂ) (x : ℂ) : ℝ :=
  ∫ y, (1 - ρ y) * k₂ y * (φ x * k x * L (x - y)) ∂m

theorem measurable_bpzSymKer {φ ρ k L : ℂ → ℝ} (hφ : Measurable φ) (hρ : Measurable ρ)
    (hk : Measurable k) (hL : Measurable L) : Measurable (Function.uncurry (bpzSymKer φ ρ k L)) := by
  unfold bpzSymKer
  fun_prop

variable {m : Measure ℂ} {F : ℂ → ℂ → ℝ}

/-- Antisymmetrization of a double integral. -/
theorem bpz_integral_integral_symm [SFinite m] (hF : Integrable (Function.uncurry F) (m.prod m)) :
    ∫ x, ∫ y, F x y ∂m ∂m = ∫ x, ∫ y, (F x y + F y x) / 2 ∂m ∂m := by
  have hF' : Integrable (fun p : ℂ × ℂ => F p.1 p.2) _ := hF
  have hFs : Integrable (fun p : ℂ × ℂ => F p.2 p.1) _ := hF.swap
  rw [← integral_prod _ hF',
    ← integral_prod (fun p  => (F p.1 p.2 + F p.2 p.1) / 2) ((hF'.add hFs).div_const 2),
    integral_div, integral_add hF' hFs]
  grind [integral_prod_swap]

theorem bpz_integrable_prod_of_bdd [IsFiniteMeasure m] (hF : Measurable (Function.uncurry F)) {C : ℝ} (hC : ∀ x y, |F x y| ≤ C) :
    Integrable (Function.uncurry F) (m.prod m) :=
  Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]; grind)

/-- **Pathwise symmetrization of the right side of the cutoff Ward identity.** -/
theorem bpz_cutoff_sym_identity {γ r : ℝ} {φ ρ k₁ k₂ : ℂ → ℝ} {m₁ m₂ : Measure ℂ}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] (hφ : Measurable φ) (hρ : Measurable ρ) (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) {C₁ C₂ : ℝ} (hφk : ∀ x, |φ x * k₁ x| ≤ C₁)
    (hρk : ∀ y, |ρ y * k₁ y| ≤ C₂) (h₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂) (v : ℂ) :
    ∫ x, φ x * k₁ x * bpzMixedDerivReal γ r ρ k₁ k₂ x v m₁ m₂ ∂m₁ =
      γ ^ 2 * (∫ x, ∫ y, bpzSymKer φ ρ k₁ (fun w => bpzLamDeriv r w v) x y ∂m₁ ∂m₁ +
        ∫ x, bpzMixTest φ ρ k₁ k₂ (fun w => bpzTruncLogDeriv r w v) m₂ x ∂m₁) := by
  set L : ℂ → ℝ := fun w => bpzLamDeriv r w v with hLdef
  set T : ℂ → ℝ := fun w => bpzTruncLogDeriv r w v with hTdef
  have hLm : Measurable L :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv r)
  have hLb : ∀ w, |L w| ≤ _ * ‖v‖ := fun w => by
    rw [← Real.norm_eq_abs]
    exact ((bpzLamDeriv r w).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_bpzLamDeriv_le_exp (w := w) r) (norm_nonneg v))
  have hTb : ∀ w, |T w| ≤ _ * ‖v‖ := fun w => by
    rw [← Real.norm_eq_abs]
    exact ((bpzTruncLogDeriv ..).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_bpzTruncLogDeriv_le ..).1 (norm_nonneg v))
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hφk 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hρk 0)
  set Cb : ℝ := C₁ * C₂ * (Real.exp r * ‖v‖)
  have hFb : ∀ x y, |_ * k₁ x * (ρ y * k₁ y) * L (x - y)| ≤ Cb := fun x y => by
    rw [abs_mul, abs_mul]
    bound
  simp_rw [show ∀ x, φ x * k₁ x * bpzMixedDerivReal γ r ρ k₁ k₂ x v m₁ m₂ =
      γ ^ 2 * ( ∫ y, φ x * k₁ x * (ρ y * k₁ y) * L (x - y) ∂m₁  +
        bpzMixTest φ ρ k₁ k₂ T m₂ x) by
      intro x
      unfold bpzMixedDerivReal bpzMixTest
      rw [mul_add, mul_add, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul]
      grind]
  rw [integral_const_mul, integral_add (bpz_integrable_inner ((((hφ.comp measurable_fst).mul (hk₁.comp measurable_fst)).mul
                                                                (by fun_prop)).mul
                                                                (by fun_prop)) hFb) (by
      refine integrable_of_bdd_finite ((((measurable_const.sub (hρ.comp measurable_snd)).mul (hk₂.comp measurable_snd)).mul
                                           (((hφ.comp measurable_fst).mul (hk₁.comp measurable_fst)).mul
                                             (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzTruncLogDeriv r)).comp (measurable_fst.sub measurable_snd)))).stronglyMeasurable.integral_prod_right' ).measurable (C := C₁ * (Real.exp r * ‖v‖) *
        ∫ y, |(1 - ρ y) * k₂ y| ∂m₂) fun x => ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
        (h₂.abs.const_mul _) (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul _, abs_mul (φ x * k₁ x)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hφk x) (hTb _) (abs_nonneg _) hC₁) (abs_nonneg _)).trans_eq (by ring)),
    show ∫ x, ∫ y, φ x * k₁ x * (ρ y * k₁ y) * L _ ∂m₁ ∂m₁ = ∫ x, ∫ y, bpzSymKer φ ρ k₁ L x y ∂m₁ ∂m₁ by
      have hodd w : L (-w) = -L w := by simp [hLdef, bpzLamDeriv_neg]
      rw [bpz_integral_integral_symm (bpz_integrable_prod_of_bdd ((((hφ.comp measurable_fst).mul (hk₁.comp measurable_fst)).mul
                                                                    (by fun_prop)).mul
                                                                    (by fun_prop)) hFb)]
      congr 1
      funext x
      congr 1
      funext y
      unfold bpzSymKer
      rw [show y - x = -(x - y) by ring, hodd]
      ring]

end DOZZ.Proofs

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- A continuous compactly supported real function is uniformly continuous. -/
theorem bpz_unifCont_of_compact {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∀ ε , 0 < ε → ∃ δ , 0 < δ ∧ ∀ x x', ‖x - x'‖ ≤ δ → |f x - f x'| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hf)
    ε hε
  refine ⟨δ / 2, by positivity, fun x x' hxx' => ?_⟩
  have := h (show dist .. < δ by rw [dist_eq_norm]; linarith)
  grind [Real.dist_eq]

namespace BPZLimitData

variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}

theorem phi_cont (hd : BPZLimitData γ q δ ρ kt k₂ φ D) : Continuous φ := by
  obtain ⟨L, hL⟩ := hd.φ_lip
  exact hL.continuous

theorem phi_bdd (hd : BPZLimitData γ q δ ρ kt k₂ φ D) : ∃ B , 0 ≤ B ∧ ∀ x, |φ x| ≤ B := by
  obtain ⟨B, hB⟩ := hd.phi_cont.bounded_above_of_compact_support hd.φ_compact
  exact ⟨max B 0, by positivity, fun x => by
    bound⟩

theorem abs_phi_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (x : ℂ) : |φ x| ≤ B * ρ x := by
  by_cases hx : φ x = 0
  · rw [hx, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hB x)) (hd.ρ_nonneg x)
  · rw [hd.rho_eq_one (subset_tsupport φ hx), mul_one]
    grind

/-- The antisymmetrized kernel is bounded by `ρ|k| ⊗ ρ|k|`, uniformly in the kernel `L`. -/
theorem abs_symKer_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    {Lφ : ℝ≥0} (hLφ : LipschitzWith Lφ φ) {c : ℝ} (hc : 0 ≤ c) (v : ℂ) {k L : ℂ → ℝ}
    (hL : ∀ w, |L w| ≤ c * ‖v‖ / ‖w‖) (x y : ℂ) :
    |bpzSymKer φ ρ k L x y| ≤
      c * ‖v‖ * (Lφ + B / δ) * ( ρ x * |k x|  * (ρ y * |k y|)) := by
  have hδ := hd.δ_pos
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hρx := hd.ρ_nonneg x
  have hρy := hd.ρ_nonneg y
  have hP : 0 ≤  ρ x * |k x|  * (ρ y * |k y|) := by positivity
  unfold bpzSymKer
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, zero_mul, zero_div, abs_zero]
    positivity
  have hxy' : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [abs_div, abs_two, abs_mul, abs_mul, abs_mul]
  by_cases hnear : ‖x - y‖ < 2 * δ
  · rw [hd.near_diag hnear]
    by_cases hφe : φ x = φ y
    · rw [hφe, sub_self, abs_zero, zero_mul, zero_mul, zero_div]
      positivity
    have hρ1 : ρ x = 1 ∧ ρ y = 1 := by
      have hor : φ x ≠ 0 ∨ φ y ≠ 0 := by
        grind
      rcases hor with h | h
      · have hxt := subset_tsupport φ h
        refine ⟨hd.rho_eq_one hxt, ?_⟩
        by_contra hne
        have := hd.sep x hxt y (lt_of_le_of_ne (hd.ρ_le_one y) hne)
        linarith
      · have hyt := subset_tsupport φ h
        refine ⟨?_, hd.rho_eq_one hyt⟩
        by_contra hne
        have := hd.sep y hyt x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
        grind [norm_sub_rev]
    rw [hρ1.1, hρ1.2]
    have hlip : |φ x - φ y| ≤ Lφ * ‖x - y‖ := by
      rw [← Real.dist_eq, ← dist_eq_norm]; exact hLφ.dist_le_mul ..
    have hLb := hL (x - y)
    calc _
        ≤  Lφ * ‖x - y‖  * (|k x| * |k y|) * (c * ‖v‖ / ‖x - y‖) / 2 := by gcongr
      _ = c * ‖v‖ * Lφ / 2 * (|k x| * |k y|) := by field_simp
      _ ≤ _ := by
          rw [one_mul, one_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : Lφ / 2 ≤ Lφ + B / δ := by
            have := Lφ.coe_nonneg; have : 0 ≤ B / δ := by positivity
            linarith
          exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left this (by positivity))
  · push Not at hnear
    have h1 : |φ x * ρ y - φ y * ρ x| ≤ 2 * B * (ρ x * ρ y) := by
      have ha := hd.abs_phi_le hB x
      have hb := hd.abs_phi_le hB y
      calc _ ≤ |φ x| * ρ y + |φ y| * ρ x := by
            refine (abs_sub ..).trans ?_
            simp [abs_of_nonneg hρy, abs_of_nonneg hρx]
        _ ≤ B * ρ x * ρ y + B * ρ y * ρ x := by
            gcongr
        _ = _ := by ring
    have hLb  :=
      (hL _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hnear)
    calc _
        ≤ 2 * B * (ρ x * ρ y) * (|k x| * |k y|) * (c * ‖v‖ / (2 * δ)) / 2 := by gcongr
      _ = c * ‖v‖ * (B / δ) / 2 * ( ρ x * |k x|  * (ρ y * |k y|)) := by field_simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hP
          have : B / δ / 2 ≤ Lφ + B / δ := by
            have := Lφ.coe_nonneg; have : 0 ≤ B / δ := by positivity
            linarith
          exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left this (by positivity))

/-- The far-region test function is bounded by `ρ|k|` times the far mass. -/
theorem abs_mixTest_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    {c : ℝ} (hc : 0 ≤ c) (v : ℂ) {k L : ℂ → ℝ} (hL : ∀ w, |L w| ≤ c * ‖v‖ / ‖w‖)
    {m : Measure ℂ} (hint : Integrable (fun y => (1 - ρ y) * k₂ y) m) (x : ℂ) :
    |bpzMixTest φ ρ k k₂ L m x| ≤
      c * ‖v‖ / (2 * δ) * B * (ρ x * |k x|) * ∫ y, (1 - ρ y) * k₂ y ∂m := by
  have hδ := hd.δ_pos
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold bpzMixTest
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun y => ?_)
  have hw : 0 ≤ (1 - ρ y) * _ := mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
  rw [Real.norm_eq_abs, abs_mul _, abs_of_nonneg hw]
  have hR0 : 0 ≤ c * ‖v‖ / (2 * δ) * B * (ρ x * |k x|) * ((1 - ρ y) * k₂ y) := by
    have := hd.ρ_nonneg x
    positivity
  by_cases hφx : φ x = 0
  · simp_all
  by_cases hρy : ρ y = 1
  · rw [hρy]
    simp
  have hLb : |L _| ≤ _ / _ :=
    (hL _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (hd.sep x (subset_tsupport φ hφx) y (lt_of_le_of_ne (hd.ρ_le_one y) hρy)))
  have hφ'  := hd.abs_phi_le hB x
  have hBρ : 0 ≤ B * _ * |k x| := mul_nonneg (mul_nonneg hB0 (hd.ρ_nonneg x)) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  calc _
      ≤ (1 - ρ y) * k₂ y * (B * ρ x * |k x| * (c * ‖v‖ / (2 * δ))) := by gcongr
    _ = _ := by ring

end BPZLimitData

end DOZZ.Proofs

end
