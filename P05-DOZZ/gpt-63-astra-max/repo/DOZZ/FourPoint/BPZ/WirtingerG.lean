/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.SoftMomentDeriv
public import DOZZ.FourPoint.BPZ.WardLimitConvC

@[expose] public noncomputable section

section

/-! # The Ward identity in the limit

Along integer cutoffs both sides of the symmetrized cutoff Ward identity converge in probability,
and they are dominated uniformly by a multiple of `(c M(D))^{1-q}`, which is integrable. The
expectations of the limits therefore agree:

  `E[I^{-q} ∫ ∂_v(φ k̃) |x|₊^{4+γ²q} dM]
     = q E[I^{-q-1} γ² (∬ (φ(x)ρ(y) − φ(y)ρ(x)) k k K_v / 2 dM dM + ∫ x, ∫ (1−ρ) k φ k K_v dM dM)]`

with `I = ∫ ρ k dM + ∫ (1 − ρ) k dM`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

namespace BPZLimitData

theorem measurable_mixTest_joint (hd : BPZLimitData γ q δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) {k L : ℂ → ℝ} (hk : Measurable k)
    (hL : Measurable L) :
    Measurable (fun p : Ω × ℂ => bpzMixTest φ ρ k k₂ L (M p.1) p.2) := by
  exact measurable_integral_finite_family M hp.hMm hp.hM.1
    (fun x y => (1 - ρ y) * k₂ y * (φ x * k x * L (x - y)))
    (((measurable_const.sub (hd.ρ_meas.comp measurable_snd)).mul
      (hd.k₂_meas.comp measurable_snd)).mul
      (((hd.phi_cont.measurable.comp measurable_fst).mul (hk.comp measurable_fst)).mul
        (hL.comp (measurable_fst.sub measurable_snd))))

/-- **The Ward identity in the limit.** -/
theorem ward_limit (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    ∫ ω, (∫ y, ρ y * k₂ y ∂M ω + ∫ y, (1 - ρ y) * k₂ y ∂M ω) ^ (-q) *
        ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 + γ ^ 2 * q) ∂M ω ∂P =
      ∫ ω, q * ((∫ y, ρ y * k₂ y ∂M ω + ∫ y, (1 - ρ y) * k₂ y ∂M ω) ^ (-q - 1) *
        (γ ^ 2 * ((∫ x, ∫ y, bpzSymKer φ ρ k₂ (bpzKern v) x y ∂M ω ∂M ω) +
          ∫ x, bpzMixTest φ ρ k₂ k₂ (bpzKern v) (M ω) x ∂M ω))) ∂P := by
  have : IsProbabilityMeasure P := hp.hX.1
  have hμ := bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc
  have hq0 := le_trans zero_le_one hd.q_ge
  set μ : ℕ → Ω → Measure ℂ := fun n => bpzCutChaos P Xc γ n with hμdef
  set k₁ : ℕ → ℂ → ℝ := (bpzWardCutWeight γ q · kt) with hk₁
  -- the random variables
  set A : ℕ → Ω → ℝ := fun n ω => ∫ y, ρ y * k₁ n y ∂μ n ω with hA
  set I₂ : Ω → ℝ := fun ω => ∫ y, (1 - ρ y) * k₂ y ∂M ω with hI₂
  set Lw : ℕ → Ω → ℝ := fun n ω => ∫ x, bpzWardLeftWeight γ q n kt φ v x ∂μ n ω with hLw
  set S : ℕ → Ω → ℝ := fun n ω => ∫ x, ∫ y, bpzSymKer φ ρ (k₁ n) (bpzLamDeriv n · v) x y
    ∂μ n ω ∂μ n ω with hS
  set Mx : ℕ → Ω → ℝ := fun n ω => ∫ x, bpzMixTest φ ρ (k₁ n) k₂
    (bpzTruncLogDeriv n · v) (M ω) x ∂μ n ω with hMx
  -- measurability
  have hAm : ∀ n, Measurable (A n) := fun n =>
    (measurable_integral_measure (hd.ρ_meas.mul (hd.measurable_cutWeight n))).comp (hμ.meas n)
  have hI₂m : Measurable I₂ :=
    (measurable_integral_measure ((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas)).comp hp.hMm
  have hLwm : ∀ n, Measurable (Lw n) := by
    intro n
    refine (measurable_integral_measure ?_).comp (hμ.meas n)
    exact ((hd.continuous_fderiv_apply v).measurable.mul (bpz_measurable_normPlus.pow_const _)).mul
      (Real.measurable_exp.comp ((continuous_bpzPin _).measurable.const_mul _))
  have hSm : ∀ n, Measurable (S n) := fun n =>
    bpz_measurable_double_integral (hμ.meas n) (hμ.fin n) (hμ.meas n) (hμ.fin n) _
      (measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas (hd.measurable_cutWeight n) ((fun n =>
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv n)) n))
  have hMxm : ∀ n, Measurable (Mx n) := fun n =>
    BPZWeakConv.measurable_integral_random (hμ.meas n) (hμ.fin n)
      (hd.measurable_mixTest_joint hp (hd.measurable_cutWeight n) ((fun n =>
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzTruncLogDeriv n)) n))
  -- convergences
  have hIconv :=
    bpz_tendstoInMeasure_add (fun n => (hAm n).aestronglyMeasurable)
      (fun _ => hI₂m.aestronglyMeasurable) (hd.conv_cut hp)
      (tendstoInMeasure_of_tendsto_ae (fun _ => hI₂m.aestronglyMeasurable)
        (Eventually.of_forall fun _ => tendsto_const_nhds))
  -- positivity of the limit mass
  obtain ⟨c, hc, hlow⟩ := hd.far_mass_lower hp
  have hDpos := bpzWard_far_mass_pos hp hd.D_meas
  have hA0 : ∀ n ω, 0 ≤ A n ω := fun n ω => integral_nonneg fun y =>
    mul_nonneg (hd.ρ_nonneg y) (hd.cutWeight_nonneg n y)
  have hρk0 : ∀ ω, 0 ≤ ∫ y, ρ y * k₂ y ∂M ω := fun ω => integral_nonneg fun y =>
    mul_nonneg (hd.ρ_nonneg y) (hd.k₂_nonneg y)
  have hpos₀ : ∀ᵐ ω ∂P, 0 < ∫ y, ρ y * k₂ y ∂M ω + I₂ ω := by
    filter_upwards [hlow, hDpos] with ω h1 h2
    have := hρk0 ω
    nlinarith [mul_pos hc h2]
  -- the integrands
  have hZconv := bpz_tendstoInMeasure_map₂ (fun n => ((hAm n).add hI₂m).aestronglyMeasurable)
    (fun n => (hLwm n).aestronglyMeasurable) hIconv (hd.conv_left hp v) (fun a b => a ^ (-q) * b)
    ((measurable_fst.pow_const _).mul measurable_snd)
    (hpos₀.mono fun ω h => (continuousAt_fst.rpow_const (Or.inl h.ne')).mul continuousAt_snd)
  have hWconv := bpz_tendstoInMeasure_map₂ (fun n => ((hAm n).add hI₂m).aestronglyMeasurable)
    (fun n => ((hSm n).add (hMxm n)).aestronglyMeasurable) hIconv (bpz_tendstoInMeasure_add (fun n => (hSm n).aestronglyMeasurable)
      (fun n => (hMxm n).aestronglyMeasurable) (hd.conv_sym hp v) (hd.conv_mix hp v))
    (fun a b => q * (a ^ (-q - 1) * (γ ^ 2 * b)))
    (measurable_const.mul ((measurable_fst.pow_const _).mul (measurable_const.mul measurable_snd)))
    (hpos₀.mono fun ω h => by
      show ContinuousAt (fun p : ℝ × ℝ => q * (p.1 ^ (-q - 1) * (γ ^ 2 * p.2))) _
      exact continuousAt_const.mul ((continuousAt_fst.rpow_const (Or.inl h.ne')).mul
        (continuousAt_const.mul continuousAt_snd)))
  -- domination
  obtain ⟨CL, hCL0, hCL⟩ := hd.abs_leftInt_le v
  obtain ⟨CS, hCS0, hCS⟩ := hd.abs_symInt_le v
  obtain ⟨CM, hCM0, hCM⟩ := hd.abs_mixInt_le v
  set Cd : ℝ := CL + q * γ ^ 2 * (CS + CM) with hCd
  set Bd : Ω → ℝ := fun ω => Cd * (c * (M ω D).toReal) ^ (-(q - 1)) with hBd
  have hgood : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < c * (M ω D).toReal ∧
      c * (M ω D).toReal ≤ A n ω + I₂ ω ∧ Integrable (fun y => (1 - ρ y) * k₂ y) (M ω) := by
    filter_upwards [hlow, hDpos, hp.k₂_int] with ω h1 h2 h3 n
    exact ⟨mul_pos hc h2, by linarith [hA0 n ω], h3⟩
  have hpow : ∀ {I Y : ℝ}, 0 < Y → Y ≤ I → I ^ (1 - q) ≤ Y ^ (-(q - 1)) := by
    intro I Y hY hYI
    simpa using Real.rpow_le_rpow_of_nonpos hY hYI (by linarith [hd.q_ge])
  have hZb : ∀ n : ℕ, ∀ᵐ ω ∂P, |(A n ω + I₂ ω) ^ (-q) * Lw n ω| ≤ Bd ω := by
    intro n
    filter_upwards [hgood] with ω hω
    obtain ⟨hY, hYI, -⟩ := hω n
    have hI := lt_of_lt_of_le hY hYI
    have := hμ.fin n ω
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hI.le _)]
    have h1 : A n ω ≤ A n ω + I₂ ω := by
      have : 0 ≤ I₂ ω := integral_nonneg fun y =>
        mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left (hCL n _) (Real.rpow_nonneg hI.le _)) ?_
    trans CL * (A n ω + I₂ ω) ^ (1 - q)
    · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (bpz_rpow_neg_mul_le hI h1) hCL0)
      ring
    refine le_trans (mul_le_mul_of_nonneg_left (hpow hY hYI) hCL0) ?_
    bound
  have hWb : ∀ n : ℕ, ∀ᵐ ω ∂P,
      |q * ((A n ω + I₂ ω) ^ (-q - 1) * (γ ^ 2 * (S n ω + Mx n ω)))| ≤ Bd ω := by
    intro n
    filter_upwards [hgood] with ω hω
    obtain ⟨hY, hYI, hint⟩ := hω n
    have hI := lt_of_lt_of_le hY hYI
    have := hμ.fin n ω
    have hI₂0 : 0 ≤ I₂ ω := integral_nonneg fun y =>
      mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
    have h1 : A n ω ≤ A n ω + I₂ ω := by linarith
    have hSM :=
      (abs_add_le _ _).trans (add_le_add (hCS n (μ n ω)) (hCM n (μ n ω) (M ω) hint))
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (Real.rpow_nonneg hI.le _),
      abs_of_nonneg (sq_nonneg γ)]
    trans q * ((A n ω + I₂ ω) ^ (-q - 1) * (γ ^ 2 * (CS * (A n ω * A n ω) +
      CM * (A n ω * I₂ ω))))
    · gcongr
    refine le_of_eq_of_le (b := q * γ ^ 2 * (CS * ((A n ω + I₂ ω) ^ (-q - 1) * (A n ω * A n ω)) +
      CM * ((A n ω + I₂ ω) ^ (-q - 1) * (A n ω * I₂ ω)))) ?_ ?_
    · ring
    trans q * γ ^ 2 * (CS * (A n ω + I₂ ω) ^ (1 - q) + CM * (A n ω + I₂ ω) ^ (1 - q))
    · gcongr
      · exact bpz_rpow_neg_sub_one_mul_le hI h1 (hA0 n ω) h1
      · exact bpz_rpow_neg_sub_one_mul_le hI h1 hI₂0 (by linarith [hA0 n ω])
    trans q * γ ^ 2 * (CS + CM) * (c * (M ω D).toReal) ^ (-(q - 1))
    · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hpow hY hYI) (by positivity))
      ring
    bound
  -- equal expectations along the sequence
  exact bpz_integral_eq_of_tendstoInMeasure
    (fun n => (((hAm n).add hI₂m).pow_const _ |>.mul (hLwm n)).aestronglyMeasurable)
    (fun n => (measurable_const.mul ((((hAm n).add hI₂m).pow_const _).mul
      (measurable_const.mul ((hSm n).add (hMxm n))))).aestronglyMeasurable)
    hZconv hWconv ((bpzWard_integrable_rpow_neg hp hd.D_meas (((Measure.measurable_coe hd.D_meas).comp hp.hMm).ennreal_toReal.const_mul c).aestronglyMeasurable hc
      (Eventually.of_forall fun _ => le_rfl) (p := q - 1) (by linarith [hd.q_ge])).const_mul Cd) hZb hWb (by
      filter_upwards [hd.eventually_wardData] with n hn
      exact hd.cutoff_identity_sym hp v hn)

end BPZLimitData

end DOZZ.Proofs

end

section

/-! # The Ward identity without the auxiliary cutoff

In the limit both the cutoff region and the far region are integrated against the limit chaos, so
the far-region term can be antisymmetrized as well. Adding the two antisymmetrized kernels removes
the cutoff function `ρ`:

  `E[I^{-q} ∫ ∂_v(φ k̃) |x|₊^{4+γ²q} dM] = q E[I^{-q-1} γ² ∬ (φ(x) − φ(y)) k(x) k(y) K_v(x − y)/2 dM dM]`

with `I = ∫ k dM`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

namespace BPZLimitData

/-- The difference-quotient kernel is bounded by `Lip(φ)|v|/2` times the weights. -/
theorem abs_diffKer_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {Lφ : ℝ≥0} (hLφ : LipschitzWith Lφ φ)
    (v x y : ℂ) :
    |(φ x - φ y) * (k₂ x * k₂ y) * bpzKern v (x - y) / 2| ≤
      Lφ * ‖v‖ / 2 * (k₂ x * k₂ y) := by
  have hk := mul_nonneg (hd.k₂_nonneg x) (hd.k₂_nonneg y)
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, zero_mul, zero_div, abs_zero]; positivity
  have hxy' := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hlip : |φ x - φ y| ≤ Lφ * ‖x - y‖ := by
    rw [← Real.dist_eq, ← dist_eq_norm]; exact hLφ.dist_le_mul x y
  rw [abs_div, abs_two, abs_mul, abs_mul, abs_of_nonneg hk]
  refine le_of_le_of_eq (b := (Lφ * ‖x - y‖) * (k₂ x * k₂ y) * (‖v‖ / ‖x - y‖) / 2) ?_ ?_
  · gcongr
    exact abs_bpzKern_le v _
  field_simp

/-- Pathwise: the two antisymmetrized limit terms combine into the difference-quotient kernel. -/
theorem sym_add_mix_eq (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) {m : Measure ℂ}
    [IsFiniteMeasure m] (hk₂ : Integrable k₂ m) :
    (∫ x, ∫ y, bpzSymKer φ ρ k₂ (bpzKern v) x y ∂m ∂m) +
        ∫ x, bpzMixTest φ ρ k₂ k₂ (bpzKern v) m x ∂m =
      ∫ x, ∫ y, (φ x - φ y) * (k₂ x * k₂ y) * bpzKern v (x - y) / 2 ∂m ∂m := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  obtain ⟨Lφ, hLφ⟩ := hd.φ_lip
  have hδ := hd.δ_pos
  have hk₂m := hd.k₂_meas
  have hφm := hd.phi_cont.measurable
  have hKm := measurable_bpzKern v
  have hρk : ∀ x, ρ x * |k₂ x| ≤ K := fun x => (hd.rho_abs_cutWeight_le hK hK0 0 x).2
  -- the three kernels as functions on the product
  set S : ℂ → ℂ → ℝ := bpzSymKer φ ρ k₂ (bpzKern v) with hSdef
  set F : ℂ → ℂ → ℝ := fun x y => (1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y)) with hF
  set G : ℂ → ℂ → ℝ := fun x y => (φ x - φ y) * (k₂ x * k₂ y) * bpzKern v (x - y) / 2 with hG
  have hSm : Measurable (Function.uncurry S) :=
    measurable_bpzSymKer hφm hd.ρ_meas hk₂m hKm
  have hFm : Measurable (Function.uncurry F) :=
    ((measurable_const.sub (hd.ρ_meas.comp measurable_snd)).mul (hk₂m.comp measurable_snd)).mul
      (((hφm.comp measurable_fst).mul (hk₂m.comp measurable_fst)).mul
        (hKm.comp (measurable_fst.sub measurable_snd)))
  have hGm : Measurable (Function.uncurry G) :=
    ((((hφm.comp measurable_fst).sub (hφm.comp measurable_snd)).mul
      ((hk₂m.comp measurable_fst).mul (hk₂m.comp measurable_snd))).mul
        (hKm.comp (measurable_fst.sub measurable_snd))).div_const _
  have hprod : Integrable (fun p => k₂ p.1 * k₂ p.2) (m.prod m) := hk₂.mul_prod hk₂
  -- integrability on the product
  have hSi : Integrable (fun p => S p.1 p.2) (m.prod m) := by
    have hb : ∀ x y, |S x y| ≤ 2 * ‖v‖ * (Lφ + B / δ) * (K * K) := by
      intro x y
      refine (hd.abs_symKer_le hB hLφ zero_le_two v (fun w => (abs_bpzKern_le v w).trans
        (div_le_div_of_nonneg_right (by linarith [norm_nonneg v]) (norm_nonneg w))) x y).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hρk x) (hρk y)
        (mul_nonneg (hd.ρ_nonneg y) (abs_nonneg _)) hK0) (by positivity)
    exact bpz_integrable_prod_of_bdd hSm hb
  have hFi : Integrable (fun p => F p.1 p.2) (m.prod m) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hk₂).const_mul (1 * ‖v‖ / (2 * δ) * B * K)
      |>.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have h := hd.abs_mixIntegrand_le hB zero_le_one v (L := bpzKern v)
      (fun w => by simpa using abs_bpzKern_le v w) hρk p.1 p.2
    refine h.trans ?_
    have hw : (1 - ρ p.2) * k₂ p.2 ≤ k₂ p.2 := by
      have := hd.ρ_nonneg p.2; have := hd.k₂_nonneg p.2; nlinarith
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hw (by positivity)) ?_
    ring
  have hGi : Integrable (fun p => G p.1 p.2) (m.prod m) :=
    (hprod.const_mul (Lφ * ‖v‖ / 2)).mono' hGm.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        exact hd.abs_diffKer_le hLφ v _ _)
  -- the mixed term as a double integral and its antisymmetrization
  have hmix : ∫ x, bpzMixTest φ ρ k₂ k₂ (bpzKern v) m x ∂m = ∫ x, ∫ y, F x y ∂m ∂m := rfl
  rw [hmix, bpz_integral_integral_symm (F := F) hFi]
  have hFs : Integrable (fun p => (F p.1 p.2 + F p.2 p.1) / 2) (m.prod m) :=
    (hFi.add hFi.swap).div_const 2
  rw [← integral_prod _ hSi,
    ← integral_prod _ hFs,
    ← integral_prod _ hGi, ← integral_add hSi hFs]
  congr 1
  funext p
  simp only [hSdef, hF, hG, bpzSymKer, show p.2 - p.1 = -(p.1 - p.2) by ring, bpzKern_neg]
  ring

/-- **The Ward identity in the limit, without the auxiliary cutoff.** -/
theorem ward_limit_clean (hd : BPZLimitData γ q δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ ω, (∫ x, k₂ x ∂M ω) ^ (-q) *
        ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 + γ ^ 2 * q) ∂M ω ∂P =
      ∫ ω, q * ((∫ x, k₂ x ∂M ω) ^ (-q - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (φ x - φ y) * (k₂ x * k₂ y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω))
        ∂P := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  have hρk2 : ∀ y, |ρ y * k₂ y| ≤ K := fun y => by
    rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg y)]
    exact (hd.rho_abs_cutWeight_le hK hK0 0 y).2
  -- almost surely the weight is integrable and the masses add up
  have hgood : ∀ᵐ ω ∂P, Integrable k₂ (M ω) ∧
      ∫ y, ρ y * k₂ y ∂M ω + ∫ y, (1 - ρ y) * k₂ y ∂M ω = ∫ x, k₂ x ∂M ω := by
    filter_upwards [hp.k₂_int] with ω hω
    have := hp.hM.1 ω
    have h1 : Integrable (fun y => ρ y * k₂ y) (M ω) :=
      integrable_of_bdd_finite (hd.ρ_meas.mul hd.k₂_meas) hρk2
    have hsum : Integrable (fun y => ρ y * k₂ y + (1 - ρ y) * k₂ y) (M ω) := h1.add hω
    have heq : (fun y => ρ y * k₂ y + (1 - ρ y) * k₂ y) = k₂ := by funext y; ring
    rw [heq] at hsum
    refine ⟨hsum, ?_⟩
    rw [← integral_add h1 hω]
    congr 1
  trans ∫ ω, (∫ y, ρ y * k₂ y ∂M ω + ∫ y, (1 - ρ y) * k₂ y ∂M ω) ^ (-q) *
    ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 + γ ^ 2 * q) ∂M ω ∂P
  · refine integral_congr_ae ?_
    filter_upwards [hgood] with ω hω
    rw [hω.2]
  refine Eq.trans (hd.ward_limit hp v) ?_
  refine integral_congr_ae ?_
  filter_upwards [hgood] with ω hω
  have := hp.hM.1 ω
  rw [hω.2, hd.sym_add_mix_eq v hω.1]

end BPZLimitData

end DOZZ.Proofs

end

section

/-! # The Ward identity for the degenerate four-point weight

For a `C¹` real test function `φ` supported away from the insertions `0`, `1` and `z`, the limit
Ward identity holds for the degenerate four-point weight `k = |x − z|^{γχ} |x|^{−γα₁} |x − 1|^{−γα₂}
|x|₊^{γ(α₁+α₂+α₃−χ)}` with `q = s + 1`:

  `E[I^{-q} ∫ ∂_v(φ k̃) |x|₊^{4+γ²q} dM] = q E[I^{-q-1} γ² ∬ (φ(x) − φ(y)) k(x) k(y) K_v(x − y)/2 dM dM]`.

The auxiliary cutoff is built from the distance to the support of `φ`, and the far set is a small
disk far away. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- The open region where the degenerate four-point weight is smooth and positive. -/
def bpzRegular (z : ℂ) : Set ℂ := {x | x ≠ 0 ∧ x ≠ 1 ∧ x ≠ z}

theorem bpz_contDiffAt_norm_sub_rpow {c x : ℂ} (hx : x ≠ c) (p : ℝ) :
    ContDiffAt ℝ 1 (‖· - c‖ ^ p) x := by
  exact ((contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

variable {γ χ α₁ α₂ α₃ : ℝ}

theorem bpzTildeWeight_contDiffAt {z x : ℂ} (hx : x ∈ bpzRegular z) :
    ContDiffAt ℝ 1 (bpzTildeWeight γ χ α₁ α₂ z) x := by
  obtain ⟨h0, h1, hz⟩ := hx
  exact ((bpz_contDiffAt_norm_sub_rpow hz _).mul (by
    simpa using bpz_contDiffAt_norm_sub_rpow h0 _)).mul (bpz_contDiffAt_norm_sub_rpow h1 _)

theorem bpzTildeWeight_pos {z x : ℂ} (hx : x ∈ bpzRegular z) :
    0 < bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨h0, h1, hz⟩ := hx
  unfold bpzTildeWeight
  have a := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (γ * χ)
  have b := Real.rpow_pos_of_pos (norm_pos_iff.mpr h0) (-(γ * α₁))
  have c := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) (-(γ * α₂))
  positivity

theorem bpzTildeWeight_nonneg (z x : ℂ) : 0 ≤ bpzTildeWeight γ χ α₁ α₂ z x := by
  unfold bpzTildeWeight
  positivity

theorem measurable_bpzTildeWeight (z : ℂ) : Measurable (bpzTildeWeight γ χ α₁ α₂ z) := by
  unfold bpzTildeWeight
  fun_prop

theorem bpzSoftWeight_zero_eq (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x =
      bpzTildeWeight γ χ α₁ α₂ z x * normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) := by
  unfold bpzSoftWeight bpzBaseWeight bpzTildeWeight
  conv_lhs => lhs; equals ‖x - z‖ ^ (γ * χ) =>
    conv_lhs => arg 1; arg 2; equals 0 => norm_num
    rw [add_zero, Complex.normSq_eq_norm_sq, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  ring

theorem bpz_exponent_identity (hγ : 0 < γ) :
    4 + γ ^ 2 * (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) = γ * (α₁ + α₂ + α₃ - χ) := by
  unfold fourPointSExp Q
  field_simp
  ring

/-- The auxiliary cutoff: `1` within `2δ` of `K`, `0` beyond `3δ`, linear in between. -/
def bpzRhoCut (K : Set ℂ) (δ : ℝ) (y : ℂ) : ℝ :=
  max 0 (min 1 ((3 * δ - Metric.infDist y K) / δ))

theorem continuous_bpzRhoCut (K : Set ℂ) (δ : ℝ) : Continuous (bpzRhoCut K δ) := by
  unfold bpzRhoCut
  fun_prop

theorem bpzRhoCut_nonneg (K : Set ℂ) (δ : ℝ) (y : ℂ) : 0 ≤ bpzRhoCut K δ y := le_max_left _ _

theorem bpzRhoCut_le_one (K : Set ℂ) (δ : ℝ) (y : ℂ) : bpzRhoCut K δ y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem bpzRhoCut_mem_of_ne_zero {K : Set ℂ} (hK : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) {y : ℂ}
    (hy : bpzRhoCut K δ y ≠ 0) : y ∈ Metric.cthickening (3 * δ) K := by
  have hlt : Metric.infDist y K < 3 * δ := by
    by_contra h
    push Not at h
    apply hy
    unfold bpzRhoCut
    have : (3 * δ - Metric.infDist y K) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [max_eq_left (le_trans (min_le_right _ _) this)]
  obtain ⟨x, hxK, hxy⟩ := (Metric.infDist_lt_iff hK).mp hlt
  exact Metric.mem_cthickening_of_dist_le y x _ K hxK hxy.le

theorem bpzRhoCut_sep {K : Set ℂ} {δ : ℝ} (hδ : 0 < δ) {x y : ℂ} (hx : x ∈ K)
    (hy : bpzRhoCut K δ y < 1) : 2 * δ ≤ ‖x - y‖ := by
  have h : 2 * δ < Metric.infDist y K := by
    by_contra h
    push Not at h
    conv at hy => lhs; equals 1 =>
      unfold bpzRhoCut
      have : 1 ≤ (3 * δ - Metric.infDist y K) / δ := by
        rw [le_div_iff₀ hδ]; linarith
      grind
    exact lt_irrefl _ hy
  have := Metric.infDist_le_dist_of_mem (x := y) hx
  rw [dist_eq_norm, norm_sub_rev] at this
  linarith

/-- The limit data for the degenerate four-point weight and a test function supported in the
regular region. -/
theorem bpz_fourPoint_limitData (hγ : 0 < γ) {q : ℝ} (hq1 : 1 ≤ q)
    (hq : 4 + γ ^ 2 * q = γ * (α₁ + α₂ + α₃ - χ)) {z : ℂ} {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ bpzRegular z) :
    ∃ (δ : ℝ) (ρ : ℂ → ℝ) (R : ℝ), 0 ≤ R ∧ ‖z‖ ≤ R ∧
      BPZLimitData γ q δ ρ (bpzTildeWeight γ χ α₁ α₂ z) (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) φ
        (bpzFarBall R) := by
  set U := bpzRegular z with hU
  set kt := bpzTildeWeight γ χ α₁ α₂ z with hkt
  set p₀ : ℂ := ((‖z‖ + 2 : ℝ) : ℂ) with hp₀
  have hp₀n : ‖p₀‖ = ‖z‖ + 2 := by
    rw [hp₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hp₀U : p₀ ∈ U := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congrArg norm h; rw [hp₀n, norm_zero] at this; linarith [norm_nonneg z]
    · have := congrArg norm h; rw [hp₀n, norm_one] at this; linarith [norm_nonneg z]
    · have := congrArg norm h; linarith
  set K : Set ℂ := tsupport φ ∪ {p₀} with hK
  have hKc : IsCompact K := hφc.isCompact.union isCompact_singleton
  have hKU := Set.union_subset hφU (Set.singleton_subset_iff.mpr hp₀U)
  have hKne : K.Nonempty := ⟨p₀, Or.inr rfl⟩
  obtain ⟨δ₀, hδ₀, hsub⟩ := hKc.exists_cthickening_subset_open (by exact isOpen_ne.inter (isOpen_ne.inter isOpen_ne)) hKU
  set δ : ℝ := δ₀ / 3 with hδdef
  have hδ : 0 < δ := by positivity
  set ρ : ℂ → ℝ := bpzRhoCut K δ with hρ
  set L : Set ℂ := Metric.cthickening (3 * δ) K with hL
  have hLc : IsCompact L := hKc.cthickening
  have hLU : L ⊆ U := by rw [hL, show 3 * δ = δ₀ by ring]; exact hsub
  have hρL : ∀ y, ρ y ≠ 0 → y ∈ L := fun y => bpzRhoCut_mem_of_ne_zero hKne hδ
  obtain ⟨RL, hRL⟩ := hLc.isBounded.exists_norm_le
  set R : ℝ := max (max RL ‖z‖) 0 + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hRL' : RL < R := by
    have := le_max_left RL ‖z‖; have := le_max_left (max RL ‖z‖) 0; linarith
  have hzR : ‖z‖ ≤ R := by
    have := le_max_right RL ‖z‖; have := le_max_left (max RL ‖z‖) 0; linarith
  have hktc : ContinuousOn kt U := fun x hx =>
    (bpzTildeWeight_contDiffAt hx).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hktc.mono hLU)
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hKc.exists_isMinOn hKne (hktc.mono hKU)
  obtain ⟨c, hc, hck⟩ := bpzSoftWeight_ge_on_farBall (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) R hR0
  refine ⟨δ, ρ, R, hR0, hzR, ?_⟩
  exact {
    γ_pos := hγ
    q_ge := hq1
    δ_pos := hδ
    ρ_meas := (continuous_bpzRhoCut K δ).measurable
    ρ_nonneg := bpzRhoCut_nonneg K δ
    ρ_le_one := bpzRhoCut_le_one K δ
    ρ_bdd := ⟨RL, fun y hy => by
      grind⟩
    kt_meas := measurable_bpzTildeWeight z
    kt_nonneg := bpzTildeWeight_nonneg z
    kt_bdd := ⟨B, fun y hy => by
      have := hB y (hρL y hy)
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this⟩
    ρkt_cont := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · exact (continuous_bpzRhoCut K δ).continuousAt.mul
          (bpzTildeWeight_contDiffAt hx).continuousAt
      · have hev : (fun y => ρ y * kt y) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds (fun h => hx (hLU h))] with y hy
          have : ρ y = 0 := by by_contra h; exact hy (hρL y h)
          rw [this, zero_mul]
        exact continuousAt_const.congr hev.symm
    k₂_eq := fun y => by rw [bpzSoftWeight_zero_eq, hq]
    f_C1 := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ U
      · exact hφ.contDiffAt.mul (bpzTildeWeight_contDiffAt hx)
      · have hxt : x ∉ tsupport φ := fun h => hx (hφU h)
        apply contDiffAt_const.congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    φ_compact := hφc
    φ_lip := by
      obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero
      exact ⟨C, hC⟩
    kt_pos := ⟨kt x₀, bpzTildeWeight_pos (hKU hx₀K), fun x hx => hx₀min (Or.inl hx)⟩
    sep := fun x hx y => bpzRhoCut_sep hδ (Or.inl hx)
    D_meas := bpzFarBall_measurableSet R
    D_rho := fun y hy => by
      by_contra h
      have h1 := hRL y (hρL y h)
      have h2 : R + 3 ≤ ‖y‖ := by
        unfold bpzFarBall at hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have h1 := norm_sub_norm_le (((R + 4 : ℝ)) : ℂ) y
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
        linarith
      linarith
    D_low := ⟨c, hc, (hck z hzR 0 le_rfl zero_le_one)⟩
    D_bdd := by
      obtain ⟨Rd, hRd⟩ := (bpzFarBall_bounded R).exists_norm_le
      exact ⟨Rd, hRd⟩ }

/-- The degenerate four-point weight is almost surely integrable against the chaos. -/
theorem bpz_fourPoint_integrable_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, Integrable (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) (M ω) := by
  filter_upwards [bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ 0 z hz0 hz1] with ω hω
  refine ⟨(measurable_bpzSoftWeight 0 z).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => bpzSoftWeight_nonneg 0 z x)]
  exact hω

/-- The probabilistic data of the cutoff Ward identity for the degenerate four-point weight. -/
theorem bpz_fourPoint_wardProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ)
    (hα₃ : α₃ < Q γ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {ρ : ℂ → ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1) (R : ℝ) :
    BPZWardProb P X γ M Xc ρ (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) (bpzFarBall R) where
  hX := hX
  γ2 := hγ2
  hM := hM
  hMm := hMm
  hXc := hXc
  k₂_int := by
    filter_upwards [bpz_fourPoint_integrable_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ hz0 hz1]
      with ω hω
    refine hω.mono' (((measurable_const.sub hρm).mul
      (measurable_bpzSoftWeight 0 z)).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    have hk := bpzSoftWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hρ1 y]) hk)]
    have := hρ0 y
    nlinarith
  D_neg := fun p hp => bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R p hp

/-- **The Ward identity for the degenerate four-point weight.** -/
theorem bpz_fourPoint_ward {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 0 ≤ fourPointSExp γ (-χ) α₁ α₂ α₃)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ bpzRegular z) (v : ℂ) :
    ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1)) *
        ∫ x, fderiv ℝ (fun x => φ x * bpzTildeWeight γ χ α₁ α₂ z x) x v *
          normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) ∂M ω ∂P =
      ∫ ω, (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) *
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^
          (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (φ x - φ y) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
          bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P := by
  set q : ℝ := fourPointSExp γ (-χ) α₁ α₂ α₃ + 1 with hqdef
  have hq := bpz_exponent_identity (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) hγ
  rw [← hqdef] at hq
  obtain ⟨Xc, hXc, -⟩ := hM.2
  obtain ⟨δ, ρ, R, hR0, hzR, hd⟩ := bpz_fourPoint_limitData hγ (by linarith) hq hφ hφc hφU
  have h := hd.ward_limit_clean (bpz_fourPoint_wardProb P X hX hγ hγ2 M hM hMm Xc hXc hχ hα₁ hα₂ hα₃ hz0 hz1
    hd.ρ_meas hd.ρ_nonneg hd.ρ_le_one R) v
  rw [hq] at h
  exact h

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open MeasureTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! # Wirtinger derivatives of the Ward-identity weights

Deterministic derivative computations in the plane, used for the Ward identity with the rational
function `g(x) = x (x - 1) / (z - x)`:

* the real derivative of `x ↦ ‖x − c‖ ^ p` and its Wirtinger combination
  `(p/2) ‖x − c‖^p / (x − c)`;
* the derivative of the degenerate four-point weight `k̃`, its Wirtinger form and its norm bound;
* the complex derivative of `g`, and the Wirtinger derivative of the products `Re g · k̃`,
  `Im g · k̃`, together with the partial-fraction form of its coefficient;
* the complex combination of the limit kernels `K_1`, `K_I`, and the difference quotient of `g`.
-/

/-- The rational function of the Ward identity (same as in GCutoff, defined here independently). -/
def bpzGfun (z x : ℂ) : ℂ := x * (x - 1) / (z - x)

/-- Real derivative of `x ↦ ‖x − c‖ ^ p` away from `c`. -/
theorem bpz_hasFDerivAt_norm_sub_rpow (c : ℂ) (p : ℝ) {x : ℂ} (hx : x ≠ c) :
    HasFDerivAt (‖· - c‖ ^ p)
      ((p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)) x := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h2 : HasFDerivAt (‖· - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x := by
    have := ((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const c)
    rwa [ContinuousLinearMap.comp_id] at this
  conv => arg 1; equals fun y => (‖y - c‖ ^ 2) ^ (p / 2) =>
    funext y
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  refine (h2.rpow_const (Or.inl (pow_ne_zero 2 hn.ne'))).congr_fderiv ?_
  conv_lhs => arg 1; arg 2; equals ‖x - c‖ ^ (p - 2) =>
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    congr 1
    push_cast
    ring
  ext h
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

/-- `(Re u − i Im u) · u = ‖u‖²`, i.e. `conj u · u = ‖u‖²`. -/
theorem bpz_conj_mul_self (u : ℂ) :
    (u.re - Complex.I * u.im) * u = (‖u‖ ^ 2 : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext
  · simp
  · simp
    ring

/-- The Wirtinger combination of the derivative of `x ↦ ‖x − c‖ ^ p` is
`(p / 2) ‖x − c‖ ^ p / (x − c)`. -/
theorem bpz_wirtinger_norm_sub_rpow (c : ℂ) (p : ℝ) {x : ℂ} (hx : x ≠ c) :
    (((p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)) 1 - Complex.I *
      ((p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)) Complex.I) / 2 =
      ((p / 2 * ‖x - c‖ ^ p : ℝ) : ℂ) / (x - c) := by
  have hu := sub_ne_zero.mpr hx
  simp only [smul_apply, smul_eq_mul, bpzSoft_innerSL_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  conv_rhs => arg 1; arg 1; arg 2; equals ‖x - c‖ ^ (p - 2) * ‖x - c‖ ^ 2 =>
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hu)]
    congr 1
    push_cast
    ring
  rw [eq_div_iff hu]
  have key := bpz_conj_mul_self (x - c)
  push_cast at key ⊢
  linear_combination ((p : ℂ) * ((‖x - c‖ ^ (p - 2) : ℝ) : ℂ) / 2) * key

/-- The Wirtinger combination `(L 1 − i L i) / 2` of a real-linear functional on `ℂ`. -/
def bpzWirt (L : ℂ →L[ℝ] ℝ) : ℂ := ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2

/-- The Wirtinger combination is additive. -/
theorem bpzWirt_add (L M : ℂ →L[ℝ] ℝ) : bpzWirt (L + M) = bpzWirt L + bpzWirt M := by
  unfold bpzWirt
  simp only [add_apply]
  push_cast
  ring

/-- The Wirtinger combination is homogeneous for real scalars. -/
theorem bpzWirt_smul (a : ℝ) (L : ℂ →L[ℝ] ℝ) : bpzWirt (a • L) = a * bpzWirt L := by
  unfold bpzWirt
  simp only [smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The operator norm of the derivative of `y ↦ ‖y − c‖ ^ p`. -/
theorem bpz_norm_normSubRpowDeriv (c : ℂ) (p : ℝ) {x : ℂ} (hx : x ≠ c) :
    ‖(p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)‖ = |p| * ‖x - c‖ ^ p / ‖x - c‖ := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hn _), Real.rpow_sub hn, Real.rpow_two]
  field_simp

/-- The Wirtinger combination of the derivative of a product of three factors. -/
theorem bpzWirt_triple (a b c : ℝ) (D₁ D₂ D₃ : ℂ →L[ℝ] ℝ) :
    bpzWirt ((a * b) • D₃ + c • (a • D₂ + b • D₁)) =
      ((a * b : ℝ) : ℂ) * bpzWirt D₃ + c * (a * bpzWirt D₂ + b * bpzWirt D₁) := by
  rw [bpzWirt_add, bpzWirt_smul, bpzWirt_smul, bpzWirt_add, bpzWirt_smul, bpzWirt_smul]

/-- The norm of the derivative of a product of three factors. -/
theorem bpz_norm_triple {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (D₁ D₂ D₃ : ℂ →L[ℝ] ℝ) :
    ‖(a * b) • D₃ + c • (a • D₂ + b • D₁)‖ ≤ a * b * ‖D₃‖ + c * (a * ‖D₂‖ + b * ‖D₁‖) := by
  have e2 : ‖a • D₂ + b • D₁‖ ≤ a * ‖D₂‖ + b * ‖D₁‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  refine (norm_add_le _ _).trans ?_
  conv_lhs => lhs; rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ha hb)]
  rw [norm_smul, Real.norm_of_nonneg hc]
  gcongr

/-- The derivative of `k̃`, its Wirtinger form and a bound. -/
theorem bpz_tildeWeight_hasFDerivAt {γ χ α₁ α₂ : ℝ} {z x : ℂ} (hx : x ∈ bpzRegular z) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (bpzTildeWeight γ χ α₁ α₂ z) L x ∧
      ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2 =
        (bpzTildeWeight γ χ α₁ α₂ z x : ℂ) *
          ((γ * χ / 2 : ℝ) / (x - z) - (γ * α₁ / 2 : ℝ) / x - (γ * α₂ / 2 : ℝ) / (x - 1)) ∧
      ‖L‖ ≤ bpzTildeWeight γ χ α₁ α₂ z x *
        (|γ * χ| / ‖x - z‖ + |γ * α₁| / ‖x‖ + |γ * α₂| / ‖x - 1‖) := by
  obtain ⟨h0, h1, hz⟩ := hx
  have hB := bpz_hasFDerivAt_norm_sub_rpow 0 (-(γ * α₁)) h0
  simp only [sub_zero] at hB
  have wA := bpz_wirtinger_norm_sub_rpow z (γ * χ) hz
  have wB := bpz_wirtinger_norm_sub_rpow 0 (-(γ * α₁)) h0
  have wC := bpz_wirtinger_norm_sub_rpow 1 (-(γ * α₂)) h1
  simp only [sub_zero] at wB
  have nB := bpz_norm_normSubRpowDeriv 0 (-(γ * α₁)) h0
  have nC := bpz_norm_normSubRpowDeriv 1 (-(γ * α₂)) h1
  simp only [sub_zero, abs_neg] at nB
  simp only [abs_neg] at nC
  refine ⟨(‖x - z‖ ^ (γ * χ) * ‖x‖ ^ (-(γ * α₁))) •
      ((-(γ * α₂) * ‖x - 1‖ ^ (-(γ * α₂) - 2)) • innerSL ℝ (x - 1)) +
    ‖x - 1‖ ^ (-(γ * α₂)) • (‖x - z‖ ^ (γ * χ) •
      ((-(γ * α₁) * ‖x‖ ^ (-(γ * α₁) - 2)) • innerSL ℝ x) +
      ‖x‖ ^ (-(γ * α₁)) • ((γ * χ * ‖x - z‖ ^ (γ * χ - 2)) • innerSL ℝ (x - z))), ?_, ?_, ?_⟩
  · exact ((bpz_hasFDerivAt_norm_sub_rpow z _ hz).mul hB).mul (bpz_hasFDerivAt_norm_sub_rpow 1 _ h1)
  · show bpzWirt _ = _
    rw [bpzWirt_triple]
    change bpzWirt _ = _ at wA wB wC
    rw [wA, wB, wC]
    unfold bpzTildeWeight
    push_cast
    ring
  · refine (bpz_norm_triple (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) _).le (Real.rpow_pos_of_pos (norm_pos_iff.mpr h0) _).le (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) _).le _ _ _).trans ?_
    rw [bpz_norm_normSubRpowDeriv z _ hz, nB, nC]
    unfold bpzTildeWeight
    apply le_of_eq
    ring

/-- Complex derivative of `g` and its algebraic form. -/
theorem bpz_hasDerivAt_bpzGfun {z x : ℂ} (hx : x ≠ z) :
    HasDerivAt (bpzGfun z) (-1 + z * (z - 1) / (z - x) ^ 2) x := by
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hN : HasDerivAt (fun y => y * (y - 1)) (1 * (x - 1) + x * 1) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)
  have hD : HasDerivAt (z - ·) (-1) x := (hasDerivAt_id x).const_sub z
  unfold bpzGfun
  convert hN.div hD hzx using 1
  field_simp
  ring

/-- The four directional derivatives of `Re g · k̃` and `Im g · k̃` combine, by the product rule,
into `k̃ g' + g (L 1 − i L i) / 2`. -/
theorem bpz_wirt_product_alg (d g : ℂ) (t L1 LI : ℝ) :
    (((g.re * L1 + t * (1 * d).re : ℝ) : ℂ) + Complex.I * ((g.im * L1 + t * (1 * d).im : ℝ) : ℂ) -
      Complex.I * ((g.re * LI + t * (Complex.I * d).re : ℝ) : ℂ) +
      ((g.im * LI + t * (Complex.I * d).im : ℝ) : ℂ)) / 2 =
    t * d + g * ((L1 - Complex.I * LI) / 2) := by
  apply Complex.ext <;> simp <;> ring

/-- The four real directional derivatives of `Re g · k̃`, `Im g · k̃` combine into the Wirtinger
derivative of `g k̃`. -/
theorem bpz_wirtinger_g_tildeWeight {γ χ α₁ α₂ : ℝ} {z x : ℂ} (hx : x ∈ bpzRegular z) :
    (fderiv ℝ (fun y => (bpzGfun z y).re * bpzTildeWeight γ χ α₁ α₂ z y) x 1 +
        Complex.I * fderiv ℝ (fun y => (bpzGfun z y).im * bpzTildeWeight γ χ α₁ α₂ z y) x 1 -
        Complex.I * fderiv ℝ (fun y => (bpzGfun z y).re * bpzTildeWeight γ χ α₁ α₂ z y) x
          Complex.I +
        fderiv ℝ (fun y => (bpzGfun z y).im * bpzTildeWeight γ χ α₁ α₂ z y) x Complex.I) / 2 =
      (bpzTildeWeight γ χ α₁ α₂ z x : ℂ) *
        ((-1 + z * (z - 1) / (z - x) ^ 2) + bpzGfun z x *
          ((γ * χ / 2 : ℝ) / (x - z) - (γ * α₁ / 2 : ℝ) / x - (γ * α₂ / 2 : ℝ) / (x - 1))) := by
  obtain ⟨L, hL, hW, -⟩ := bpz_tildeWeight_hasFDerivAt (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hx
  have hg := bpz_hasDerivAt_bpzGfun hx.2.2
  have hg' := hg.hasFDerivAt.restrictScalars ℝ
  have hre : HasFDerivAt (fun y => (bpzGfun z y).re)
      (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (-1 + z * (z - 1) / (z - x) ^ 2)))) x :=
    Complex.reCLM.hasFDerivAt.comp x hg'
  have him :=
    Complex.imCLM.hasFDerivAt.comp x hg'
  have hF : HasFDerivAt (fun y => (bpzGfun z y).re * bpzTildeWeight γ χ α₁ α₂ z y)
      ((bpzGfun z x).re • L + bpzTildeWeight γ χ α₁ α₂ z x •
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (-1 + z * (z - 1) / (z - x) ^ 2)))) x :=
    hre.mul hL
  have hG : HasFDerivAt (fun y => (bpzGfun z y).im * bpzTildeWeight γ χ α₁ α₂ z y)
      ((bpzGfun z x).im • L + bpzTildeWeight γ χ α₁ α₂ z x •
        Complex.imCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (-1 + z * (z - 1) / (z - x) ^ 2)))) x :=
    him.mul hL
  rw [hF.fderiv, hG.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  rw [bpz_wirt_product_alg, hW]
  ring

/-- The coefficient identity, for abstract complex coefficients `a b c`. -/
theorem bpz_g_coefficients_alg (x z a b c : ℂ) (h0 : x ≠ 0) (h1 : x - 1 ≠ 0) (hz : x - z ≠ 0)
    (hzx : z - x ≠ 0) :
    (-1 + z * (z - 1) / (z - x) ^ 2) + x * (x - 1) / (z - x) *
        (a / (x - z) - b / x - c / (x - 1)) =
      (-1 - a + b + c) + (a * (2 * z - 1) - b * (z - 1) - c * z) / (z - x) +
        (1 - a) * (z * (z - 1)) / (z - x) ^ 2 := by
  field_simp
  ring

/-- The complex combination of the limit kernels. -/
theorem bpz_kern_wirtinger {w : ℂ} (hw : w ≠ 0) :
    (bpzKern 1 w - Complex.I * bpzKern Complex.I w) / 2 = -1 / (2 * w) := by
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  have key := bpz_conj_mul_self w
  unfold bpzKern
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  push_cast at key ⊢
  grind

/-- The combination of the four real products `Re D · k₁`, `Im D · k₁`, `Re D · k₂`, `Im D · k₂`
is `D (k₁ − i k₂) / 2`. -/
theorem bpz_wirt_kern_alg (D : ℂ) (k₁ k₂ : ℝ) :
    (((D.re * k₁ : ℝ) : ℂ) + Complex.I * ((D.im * k₁ : ℝ) : ℂ) -
        Complex.I * ((D.re * k₂ : ℝ) : ℂ) + ((D.im * k₂ : ℝ) : ℂ)) / 2 =
      D * (((k₁ : ℂ) - Complex.I * (k₂ : ℂ)) / 2) := by
  apply Complex.ext <;> simp <;> ring

/-- The difference quotient of `g`. -/
theorem bpz_g_diff_quot {z x y : ℂ} (hxy : x ≠ y) (hx : x ≠ z) (hy : y ≠ z) :
    (bpzGfun z x - bpzGfun z y) / (x - y) = -1 + z * (z - 1) / ((z - x) * (z - y)) := by
  unfold bpzGfun
  field_simp
  ring

/-! # Bounds uniform in the softening and in the root

This file collects the deterministic and measure-theoretic bounds that are uniform in the
softening `ε` and in the position `z` of the degenerate root.

* Pointwise bounds on the derivatives of the softened distance factor `(|x − z|² + ε²)^a` for
  `0 < a ≤ 1`: uniformly in `ε` by the unsoftened powers `|x − z|^{2a−1}` and `|x − z|^{2a−2}`,
  and away from the root by multiples of the softened weight itself. The softened weight is
  monotone in the softening.
* The planar integral `∫_{B(c,R)} |x − c|^p = 2π R^{p+2}/(p+2)` of a power with an integrable
  singularity (`p > −2`), computed in polar coordinates.
* The near-root rooted estimate: for every nonnegative measurable `f`, uniformly in `‖z‖ ≤ R`
  and `0 ≤ ε ≤ 1`, the quantity `E[I_ε(z)^{-q} ∫ f dM]` is bounded by a constant times the
  Lebesgue integral `∫ f dx`. It combines the rooted bound, the uniform negative moments of the
  mass, and `σ ≤ Leb` for the reference measure `σ`. -/

/-! ### Uniform pointwise bounds -/

/-- The softened base `|x − z|² + ε²` dominates `‖x − z‖²`. -/
theorem bpzSoft_norm_sq_le_base (ε : ℝ) (x z : ℂ) :
    ‖x - z‖ ^ 2 ≤ Complex.normSq (x - z) + ε ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  bound

/-- For `a ≤ 1` and `x ≠ z` the power `N^{a-1}` of the softened base is bounded, uniformly in the
softening, by the unsoftened power `‖x − z‖^{2a−2}`. -/
theorem bpzSoft_rpow_pred_le_norm_rpow {a ε : ℝ} (ha1 : a ≤ 1) {x z : ℂ} (hxz : x ≠ z) :
    (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) ≤ ‖x - z‖ ^ (2 * a - 2) := by
  have hu := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have h1 : (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) ≤ (‖x - z‖ ^ 2) ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (bpzSoft_norm_sq_le_base ε x z) (by linarith)
  have h2 : (‖x - z‖ ^ 2) ^ (a - 1) = ‖x - z‖ ^ (2 * a - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1
    push_cast
    ring
  linarith

/-- The first derivative of the softened factor is bounded, uniformly in the softening, by
`2a ‖x − z‖^{2a−1}`. -/
theorem norm_bpzSoftDeriv_le_uniform {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {x z : ℂ}
    (hxz : x ≠ z) :
    ‖bpzSoftDeriv a ε x z‖ ≤ 2 * a * ‖x - z‖ ^ (2 * a - 1) := by
  refine (norm_bpzSoftDeriv_le a ε x z).trans ?_
  rw [abs_of_pos ha]
  have h := bpzSoft_rpow_pred_le_norm_rpow (ε := ε) ha1 hxz
  conv_rhs => rhs; equals ‖x - z‖ ^ (2 * a - 2) * ‖x - z‖ =>
    symm
    rw [← Real.rpow_add_one (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)).ne']
    congr 1
    ring
  rw [← mul_assoc]
  gcongr

/-- The second derivative of the softened factor is bounded, uniformly in the softening, by
`(4a(1−a) + 2a) ‖x − z‖^{2a−2}`. -/
theorem norm_bpzSoftDeriv2_le_uniform {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {x z : ℂ}
    (hxz : x ≠ z) :
    ‖bpzSoftDeriv2 a ε x z‖ ≤ (4 * a * (1 - a) + 2 * a) * ‖x - z‖ ^ (2 * a - 2) := by
  have hu := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  refine (norm_bpzSoftDeriv2_le a ε x z (lt_of_lt_of_le (by positivity) (bpzSoft_norm_sq_le_base ε x z))).trans ?_
  conv_lhs => lhs; lhs; rhs; equals a * (1 - a) =>
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))]
    ring
  rw [abs_of_pos ha]
  have h := bpzSoft_rpow_pred_le_norm_rpow (ε := ε) ha1 hxz
  have hc : 0 ≤ 4 * (a * (1 - a)) + 2 * a := by
    have : 0 ≤ a * (1 - a) := mul_nonneg ha.le (by linarith)
    positivity
  nlinarith

/-- Away from the root the first derivative is bounded by the softened weight itself. -/
theorem norm_bpzSoftDeriv_le_far {a ε r : ℝ} (ha : 0 < a) (hr : 0 < r) {x z : ℂ}
    (hxz : r ≤ ‖x - z‖) :
    ‖bpzSoftDeriv a ε x z‖ ≤ 2 * a / r * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  have hu0 := lt_of_lt_of_le hr hxz
  have hNu := bpzSoft_norm_sq_le_base ε x z
  have hN0 : 0 < Complex.normSq (x - z) + ε ^ 2 := lt_of_lt_of_le (by positivity) hNu
  refine (norm_bpzSoftDeriv_le a ε x z).trans ?_
  rw [abs_of_pos ha, Real.rpow_sub_one hN0.ne']
  have hNa : 0 ≤ (Complex.normSq (x - z) + ε ^ 2) ^ a := Real.rpow_nonneg hN0.le a
  have key : ‖x - z‖ / (Complex.normSq (x - z) + ε ^ 2) ≤ 1 / r := by
    rw [div_le_div_iff₀ hN0 hr]
    nlinarith [mul_le_mul_of_nonneg_left hxz hu0.le]
  refine le_of_eq_of_le (b := 2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ a *
    (‖x - z‖ / (Complex.normSq (x - z) + ε ^ 2))) ?_ ?_
  · ring
  refine le_of_le_of_eq (b := 2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ a * (1 / r)) ?_ ?_
  · gcongr
  ring

/-- Away from the root the second derivative is bounded by the softened weight itself. -/
theorem norm_bpzSoftDeriv2_le_far {a ε r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hr : 0 < r) {x z : ℂ}
    (hxz : r ≤ ‖x - z‖) :
    ‖bpzSoftDeriv2 a ε x z‖ ≤
      (4 * a * (1 - a) + 2 * a) / r ^ 2 * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  have hu0 := lt_of_lt_of_le hr hxz
  have hNu := bpzSoft_norm_sq_le_base ε x z
  have hN0 := lt_of_lt_of_le (by positivity) hNu
  refine (norm_bpzSoftDeriv2_le a ε x z hN0).trans ?_
  conv_lhs => lhs; lhs; rhs; equals a * (1 - a) =>
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))]
    ring
  rw [abs_of_pos ha, Real.rpow_sub_one hN0.ne']
  have hr2 :=
    le_trans (pow_le_pow_left₀ hr.le hxz 2) hNu
  refine le_of_eq_of_le (b := (4 * (a * (1 - a)) + 2 * a) * (Complex.normSq (x - z) + ε ^ 2) ^ a *
    (1 / (Complex.normSq (x - z) + ε ^ 2))) ?_ ?_
  · ring
  refine le_of_le_of_eq (b := (4 * (a * (1 - a)) + 2 * a) * (Complex.normSq (x - z) + ε ^ 2) ^ a * (1 / r ^ 2)) ?_ ?_
  · gcongr
  ring

/-! ### The planar integral of a power near its singularity -/

/-- The radial integral `∫₀^R r^{p+1} dr = R^{p+2}/(p+2)` for `p > −2`, as a lower integral. -/
theorem bpz_lintegral_Ioo_rpow {p R : ℝ} (hp : -2 < p) (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (p + 1)) = ENNReal.ofReal (R ^ (p + 2) / (p + 2)) := by
  have hp1 : -1 < p + 1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hp1)).mono_set Ioo_subset_Ioc_self) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => Real.rpow_nonneg hr.1.le _)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl hp1), show p + 1 + 1 = p + 2 by ring,
    Real.zero_rpow (by linarith : p + 2 ≠ 0), sub_zero]

/-- For `p > −2`, the planar integral of `‖x − c‖^p` over the disk `B(c, R)` is
`2π R^{p+2}/(p+2)`. -/
theorem bpz_lintegral_ball_rpow_eq {p R : ℝ} (hp : -2 < p) (hR : 0 < R) (c : ℂ) :
    ∫⁻ x in Metric.ball c R, ENNReal.ofReal (‖x - c‖ ^ p) =
      ENNReal.ofReal (2 * Real.pi * R ^ (p + 2) / (p + 2)) := by
  set F : ℂ → ℝ≥0∞ := (Metric.ball 0 R).indicator (fun y => ENNReal.ofReal (‖y‖ ^ p))
    with hF
  conv_lhs => equals ∫⁻ x, F (x - c) =>
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Metric.ball c R
    · rw [indicator_of_mem hx, hF, indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm] using hx)]
    · rw [indicator_of_notMem hx, hF, indicator_of_notMem (by
        simpa [Metric.mem_ball, dist_eq_norm] using hx)]
  rw [lintegral_sub_right_eq_self F c]
  /- The planar integral of `‖x‖^p` over the disk `B(0,R)`, computed in polar coordinates. -/
  set F : ℂ → ℝ≥0∞ := (Metric.ball 0 R).indicator (fun y => ENNReal.ofReal (‖y‖ ^ p))
    with hF
  set g : ℝ → ℝ≥0∞ := (Ioo 0 R).indicator (fun r => ENNReal.ofReal (r ^ (p + 1))) with hg
  have hgm : Measurable g :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioo
  have hpt : ∀ q ∈ Complex.polarCoord.target,
      ENNReal.ofReal q.1 • F (Complex.polarCoord.symm q) = g q.1 := by
    intro q hq
    have hq1 := hq.1
    have hnorm : ‖Complex.polarCoord.symm q‖ = q.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hq1]
    by_cases hqR : q.1 < R
    · have hmem := hqR
      rw [← hnorm, ← mem_ball_zero_iff] at hmem
      have hmemI : q.1 ∈ Ioo 0 R := ⟨hq1, hqR⟩
      rw [hF, indicator_of_mem hmem, hg, indicator_of_mem hmemI, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hq1.le, mul_comm, ← Real.rpow_add_one hq1.ne']
    · have hmem := hqR
      rw [← hnorm, ← mem_ball_zero_iff] at hmem
      simp_all
  calc ∫⁻ x, F x
      = ∫⁻ q in Complex.polarCoord.target, ENNReal.ofReal q.1 • F (Complex.polarCoord.symm q) :=
        (Complex.lintegral_comp_polarCoord_symm F).symm
    _ = ∫⁻ q in Complex.polarCoord.target, g q.1 :=
        setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hpt
    _ = ∫⁻ q, g q.1 ∂(volume.restrict (Ioi 0)).prod
          (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
        rw [Complex.polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
    _ = ∫⁻ r in Ioi 0, ∫⁻ _θ in Ioo (-Real.pi) Real.pi, g r :=
        lintegral_prod _ (hgm.comp measurable_fst).aemeasurable
    _ = (∫⁻ r in Ioi 0, g r) * ENNReal.ofReal (2 * Real.pi) := by
        simp_rw [setLIntegral_const, Real.volume_Ioo]
        rw [lintegral_mul_const _ hgm]
        congr 2
        ring
    _ = ENNReal.ofReal (2 * Real.pi * R ^ (p + 2) / (p + 2)) := by
        conv_lhs => arg 1; equals ENNReal.ofReal (R ^ (p + 2) / (p + 2)) =>
          rw [setLIntegral_eq_of_support_subset, hg, lintegral_indicator measurableSet_Ioo,
            bpz_lintegral_Ioo_rpow hp hR]
          intro r hr
          by_contra hri
          exact hr (indicator_of_notMem (hri ·.1) _)
        rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hR.le _) (by linarith))]
        congr 1
        ring

/-- For `p > −2`, `∫⁻_{B(c, R)} ‖x − c‖^p ≤ 2π R^{p+2}/(p+2)` (Lebesgue measure on `ℂ`). -/
theorem bpz_lintegral_ball_rpow_le {p R : ℝ} (hp : -2 < p) (hR : 0 < R) (c : ℂ) :
    ∫⁻ x in Metric.ball c R, ENNReal.ofReal (‖x - c‖ ^ p) ≤
      ENNReal.ofReal (2 * Real.pi * R ^ (p + 2) / (p + 2)) :=
  (bpz_lintegral_ball_rpow_eq hp hR c).le

/-! ### The near-root rooted estimate -/

/-- The reference measure `σ(dx) = |x|₊^{-4} d²x` is dominated by Lebesgue measure. -/
theorem bpz_gmcReferenceMeasure_le_volume : gmcReferenceMeasure ≤ volume := by
  have h : gmcReferenceMeasure ≤ volume.withDensity 1 := by
    refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
    exact le_of_le_of_eq (ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by norm_num))) ENNReal.ofReal_one
  rwa [withDensity_one] at h

/-- The near-root rooted estimate, uniform in the root `‖z‖ ≤ R` and the softening
`0 ≤ ε ≤ 1`: for every nonnegative measurable `f`, `E[I_ε(z)^{-q} ∫ f dM]` is bounded by a
constant times the Lebesgue integral of `f`. -/
theorem bpz_near_root_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) {γ χ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) {R q : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ∀ f : ℂ → ℝ≥0∞, Measurable f →
        ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-q) * ∫⁻ x, f x ∂M ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ x, f x ∂volume := by
  obtain ⟨B, hB, hBz⟩ := bpzMass_negMoment_uniform (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    P X hX hγ hγ2 M hM R hR q hq
  refine ⟨2 ^ (γ ^ 2 * q) * B.toReal, by positivity, ?_⟩
  intro z hz ε hε0 hε1 f hf
  have h1 := bpz_rooted_bound (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM ε q
    hq z f hf
  have h2 : ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-q) ∂P ≤ B := hBz z hz ε hε0 hε1
  have h3 : ∫⁻ x, f x ∂gmcReferenceMeasure ≤ ∫⁻ x, f x ∂volume :=
    lintegral_mono' bpz_gmcReferenceMeasure_le_volume le_rfl
  refine le_trans h1 ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB.ne]
  gcongr

end DOZZ.Proofs
