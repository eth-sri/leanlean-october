/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Tails.LocalizationData
public import DOZZ.ShiftEquations.Reflection.EndpointContinuity
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Small-power estimates for the retained mass in the lastone limit. -/

/-- A positive moment bounds a small power with an error proportional to its order. -/
theorem lastone_rpow_le_one_add (x p u : ℝ)
    (hx : 0 ≤ x) (hp : 0 < p) (hpu : p ≤ u) :
    x ^ p ≤ 1 + (p / u) * x ^ u := by
  have hu := hp.trans_le hpu
  have h := rpow_one_add_le_one_add_mul_self
    (s := x ^ u - 1) (by linarith [Real.rpow_nonneg hx u])
    (div_pos hp hu).le ((div_le_one hu).mpr hpu)
  rw [add_sub_cancel, ← Real.rpow_mul hx, mul_div_cancel₀ _ hu.ne'] at h
  have hpu0 := (div_pos hp hu).le
  linarith

/-- An inverse moment bounds the deficit of a small positive power. -/
theorem lastone_one_le_rpow_add (x p v : ℝ)
    (hx : 0 < x) (hp : 0 ≤ p) (hv : 0 < v) :
    1 ≤ x ^ p + (p / v) * x ^ (-v) := by
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-v))
  rw [Real.log_rpow hx] at hlog
  have hexp := Real.add_one_le_exp (Real.log x * p)
  rw [← Real.rpow_def_of_pos hx] at hexp
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hp hv.le)
  conv at hmul => lhs; equals -(Real.log x * p) => field_simp
  have hcoef := div_nonneg hp hv.le
  linarith

/-- Positive and inverse moments of fixed order dominate the complementary-mass error
with a coefficient proportional to the vanishing exponent. -/
theorem lastone_rpow_add_increment_le_moments (a b p q : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    (a + b) ^ p - a ^ p ≤ (p / q) * (1 + 2 * b ^ (2 * q) + a ^ (-2 * q)) := by
  /- A fixed subunit moment controls the increment at a smaller exponent, with a coefficient
that vanishes with that exponent. This controls the complementary-mass error term in the proof of
[KRV, Lemma 10.6]. -/
  have lastone_rpow_add_increment_le : (a + b) ^ p - a ^ p ≤ (p / q) * b ^ q * a ^ (p - q) := by
    have hq := hp.trans_le hpq
    have hpow : (a + b) ^ p ≤ (a ^ q + b ^ q) ^ (p / q) := by
      refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity)
        (Real.rpow_add_le_add_rpow ha.le hb hq.le hq1) (div_pos hp hq).le)
      rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hq.ne']
    have hinc := real_rpow_add_increment_le_subunit _ _ _
      (Real.rpow_pos_of_pos ha q) (Real.rpow_nonneg hb q) (div_pos hp hq)
      ((div_le_one hq).mpr hpq)
    conv at hinc => rhs; rhs; equals a ^ (p - q) =>
      rw [← Real.rpow_mul ha.le]
      congr 1
      field_simp
    rw [← Real.rpow_mul ha.le, mul_div_cancel₀ _ hq.ne'] at hinc
    bound
  have hweight : a ^ (p - q) ≤ 1 + a ^ (-q) := by
    by_cases ha1 : 1 ≤ a
    · exact (Real.rpow_le_one_of_one_le_of_nonpos ha1 (sub_nonpos.mpr hpq)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ha.le _))
    · exact (Real.rpow_le_rpow_of_exponent_ge ha (le_of_not_ge ha1)
        (by linarith)).trans
        (le_add_of_nonneg_left (by norm_num))
  have hdom : b ^ q * a ^ (p - q) ≤ 1 + 2 * b ^ (2 * q) + a ^ (-2 * q) := by
    have hmul := mul_le_mul_of_nonneg_left hweight (Real.rpow_nonneg hb q)
    have hs1 := sq_nonneg (b ^ q - 1)
    rw [← show (b ^ q) ^ 2 = b ^ (2 * q) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
      congr 1
      ring]
    conv_rhs => rhs; equals (a ^ (-q)) ^ 2 =>
      symm
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      congr 1
      ring
    nlinarith
  exact (lastone_rpow_add_increment_le).trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdom (div_pos hp (hp.trans_le hpq)).le)

/-- Uniform positive and inverse moments force every varying small positive moment to tend
to one. No convergence of the underlying random variables is required. -/
theorem lastone_smallPower_moment_tendsto_one
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ι → Ω → ℝ≥0∞) (l : Filter ι) (e : ι → ℝ)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (Cu Cv : ℝ≥0∞) (hCu : Cu < ⊤) (hCv : Cv < ⊤)
    (he : Tendsto e l (𝓝 0)) (hepos : ∀ᶠ i in l, 0 < e i)
    (hf : ∀ᶠ i in l, AEMeasurable (f i) P)
    (hfin : ∀ᶠ i in l, ∀ᵐ ω ∂P, 0 < f i ω ∧ f i ω < ⊤)
    (huBound : ∀ᶠ i in l, ∫⁻ ω, f i ω ^ u ∂P ≤ Cu)
    (hvBound : ∀ᶠ i in l, ∫⁻ ω, f i ω ^ (-v) ∂P ≤ Cv) :
    Tendsto (fun i => (∫⁻ ω, f i ω ^ e i ∂P).toReal) l (𝓝 1) := by
  have hbounds : ∀ᶠ i in l,
      1 - e i / v * Cv.toReal ≤ (∫⁻ ω, f i ω ^ e i ∂P).toReal ∧
      (∫⁻ ω, f i ω ^ e i ∂P).toReal ≤ 1 + e i / u * Cu.toReal := by
    filter_upwards [hepos, (he.eventually (eventually_le_nhds hu)), hf, hfin, huBound, hvBound]
      with i hpi hpu hfi hfinite hUi hVi
    have hpow (p : ℝ) : AEMeasurable (f i · ^ p) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hfi
    have hpoint (ω : Ω) (hω : 0 < f i ω ∧ f i ω < ⊤) :
        f i ω ^ e i ≤ 1 + ENNReal.ofReal (e i / u) * f i ω ^ u ∧
        1 ≤ f i ω ^ e i + ENNReal.ofReal (e i / v) * f i ω ^ (-v) := by
      have hx := ENNReal.toReal_pos hω.1.ne' hω.2.ne
      have hrep (p : ℝ) : ENNReal.ofReal ((f i ω).toReal ^ p) = f i ω ^ p := by
        rw [← ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_toReal hω.2.ne]
      constructor
      · have h := ENNReal.ofReal_le_ofReal (lastone_rpow_le_one_add
          _ _ u hx.le hpi hpu)
        rw [hrep, ENNReal.ofReal_add (by norm_num) (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), hrep] at h
        exact h
      · have h := ENNReal.ofReal_le_ofReal (lastone_one_le_rpow_add
          _ _ v hx hpi.le hv)
        rw [ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), hrep, hrep] at h
        exact h
    have hupper : (∫⁻ ω, f i ω ^ e i ∂P) ≤ 1 + ENNReal.ofReal (e i / u) * Cu := by
      refine le_trans (lintegral_mono_ae (hfinite.mono fun ω hω => (hpoint ω hω).1)) ?_
      rw [lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one, lintegral_const_mul'' _ (hpow u)]
      exact add_le_add le_rfl (mul_le_mul' le_rfl hUi)
    have htop : 1 + ENNReal.ofReal (e i / u) * Cu ≠ ⊤ := by
      finiteness
    have hItop := ne_top_of_le_ne_top htop hupper
    have hlower : 1 ≤ (∫⁻ ω, f i ω ^ e i ∂P) + ENNReal.ofReal (e i / v) * Cv := by
      refine le_of_eq_of_le (b := ∫⁻ _ : Ω, 1 ∂P) ?_ ?_
      · simp
      refine le_trans (lintegral_mono_ae (hfinite.mono fun ω hω => (hpoint ω hω).2)) ?_
      refine le_of_eq_of_le ?_ (add_le_add le_rfl (mul_le_mul' le_rfl hVi))
      rw [lintegral_add_left' (hpow _), lintegral_const_mul'' _ (hpow (-v))]
    have hupperR := ENNReal.toReal_mono htop hupper
    have hlowerR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hItop,
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCv).ne⟩) hlower
    rw [ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCu).ne,
      ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg hpi.le hu.le)] at hupperR
    rw [ENNReal.toReal_one, ENNReal.toReal_add hItop
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCv).ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg hpi.le hv.le)] at hlowerR
    exact ⟨by linarith, hupperR⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := (1 - e · / v * Cv.toReal))
    (h := (1 + e · / u * Cu.toReal))
  · simpa using tendsto_const_nhds.sub ((he.div_const v).mul_const Cv.toReal)
  · simpa using tendsto_const_nhds.add ((he.div_const u).mul_const Cu.toReal)
  · exact hbounds.mono fun i hi => hi.1
  · exact hbounds.mono fun i hi => hi.2

/-! A vanishing small-power error for adding a subcritical mass. -/

/-- Extended-real version of the fixed-order positive/inverse moment error bound. -/
theorem lastone_ennreal_add_rpow_le (a b : ℝ≥0∞) (p q : ℝ)
    (ha0 : a ≠ 0) (haT : a ≠ ⊤) (hbT : b ≠ ⊤)
    (hp : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    (a + b) ^ p ≤ a ^ p + ENNReal.ofReal (p / q) *
      (1 + 2 * b ^ (2 * q) + a ^ (-2 * q)) := by
  have hq : 0 < q := hp.trans_le hpq
  have hAp : a ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le haT
  have hBp : b ^ (2 * q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hbT
  have hAi : a ^ (-2 * q) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero ha0 haT
  have h2B : 2 * b ^ (2 * q) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hBp
  have hK : 1 + 2 * b ^ (2 * q) + a ^ (-2 * q) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h2B⟩, hAi⟩
  have hE : ENNReal.ofReal (p / q) * (1 + 2 * b ^ (2 * q) + a ^ (-2 * q)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK
  apply (ENNReal.toReal_le_toReal (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.add_ne_top.mpr ⟨haT, hbT⟩))
    (ENNReal.add_ne_top.mpr ⟨hAp, hE⟩)).mp
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_add haT hbT,
    ENNReal.toReal_add hAp hE, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_pos hp hq).le,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h2B⟩) hAi,
    ENNReal.toReal_add ENNReal.one_ne_top h2B]
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ← ENNReal.toReal_rpow]
  have h := lastone_rpow_add_increment_le_moments a.toReal b.toReal p q
    (ENNReal.toReal_pos ha0 haT) ENNReal.toReal_nonneg hp hpq hq1
  linarith

/-- Adding a mass with a fixed positive moment preserves a critical small-power limit when
the retained mass has a fixed inverse moment. The error is `O(e)`, rather than order one. -/
theorem lastone_addition_smallPower_limit
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : ι → Ω → ℝ≥0∞) (l : Filter ι) (e : ι → ℝ)
    (q L : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (Ca Cb : ℝ≥0∞) (hCa : Ca < ⊤) (hCb : Cb < ⊤)
    (he : Tendsto e l (𝓝 0)) (hepos : ∀ᶠ i in l, 0 < e i)
    (hA : ∀ᶠ i in l, AEMeasurable (A i) P)
    (hB : ∀ᶠ i in l, AEMeasurable (B i) P)
    (hfinite : ∀ᶠ i in l, ∀ᵐ ω ∂P, A i ω ≠ 0 ∧ A i ω ≠ ⊤ ∧ B i ω ≠ ⊤)
    (hAmoment : ∀ᶠ i in l, (∫⁻ ω, A i ω ^ e i ∂P) < ⊤)
    (haBound : ∀ᶠ i in l, ∫⁻ ω, A i ω ^ (-2 * q) ∂P ≤ Ca)
    (hbBound : ∀ᶠ i in l, ∫⁻ ω, B i ω ^ (2 * q) ∂P ≤ Cb)
    (hlim : Tendsto (fun i => (∫⁻ ω, A i ω ^ e i ∂P).toReal) l (𝓝 L)) :
    Tendsto (fun i => (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P).toReal) l (𝓝 L) := by
  let K : ℝ≥0∞ := 1 + 2 * Cb + Ca
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (by norm_num) hCb.ne⟩, hCa.ne⟩
  have hsmall := he.eventually (eventually_le_nhds hq)
  have hbounds : ∀ᶠ i in l,
      (∫⁻ ω, A i ω ^ e i ∂P).toReal ≤ (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P).toReal ∧
      (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P).toReal ≤
        (∫⁻ ω, A i ω ^ e i ∂P).toReal + e i / q * K.toReal := by
    filter_upwards [hepos, hsmall, hA, hB, hfinite, hAmoment, haBound, hbBound]
      with i hpi hpq hAi hBi hfi hmi hai hbi
    have hpowA (p : ℝ) : AEMeasurable (A i · ^ p) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hAi
    have hpowB (p : ℝ) : AEMeasurable (B i · ^ p) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hBi
    have hcombined : AEMeasurable (1 + 2 * B i · ^ (2 * q)) P :=
      aemeasurable_const.add ((hpowB (2 * q)).const_mul 2)
    have hupp : (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P) ≤
        (∫⁻ ω, A i ω ^ e i ∂P) + ENNReal.ofReal (e i / q) * K := by
      refine le_trans (lintegral_mono_ae (hfi.mono fun ω hω => lastone_ennreal_add_rpow_le _ _ _ _
        hω.1 hω.2.1 hω.2.2 hpi hpq hq1)) ?_
      rw [lintegral_add_left' (hpowA (e i)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left' hcombined,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul'' _ (hpowB (2 * q))]
      exact add_le_add le_rfl (mul_le_mul' le_rfl
        (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hbi)) hai))
    have hEt : ENNReal.ofReal (e i / q) * K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK
    have hRt := ENNReal.add_ne_top.mpr ⟨hmi.ne, hEt⟩
    have hSt := ne_top_of_le_ne_top hRt hupp
    have huppR := ENNReal.toReal_mono hRt hupp
    rw [ENNReal.toReal_add hmi.ne hEt, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_pos hpi hq).le] at huppR
    exact ⟨ENNReal.toReal_mono hSt (lintegral_mono fun ω =>
      ENNReal.rpow_le_rpow (le_add_right le_rfl) hpi.le), huppR⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim
    (h := fun i => (∫⁻ ω, A i ω ^ e i ∂P).toReal + e i / q * K.toReal)
  · simpa using hlim.add ((he.div_const q).mul_const K.toReal)
  · exact hbounds.mono fun i hi => hi.1
  · exact hbounds.mono fun i hi => hi.2

/-! The critical exponential moment of the Williams maximum law. -/

/-- The rate-`2ν` maximum has critical exponential moment exactly `2`. -/
theorem lastone_maximum_exp_moment (ν : ℝ) (hν : 0 < ν) :
    (∫⁻ m, ENNReal.ofReal (Real.exp (ν * m)) ∂brownianMaximumReferenceLaw ν) = 2 := by
  let d : ℝ → ℝ≥0∞ := fun m => ENNReal.ofReal
    (if 0 < m then 2 * ν * Real.exp (-2 * ν * m) else 0)
  let d' : ℝ → ℝ≥0∞ := fun m => ENNReal.ofReal
    (if 0 < m then 2 * (ν / 2) * Real.exp (-2 * (ν / 2) * m) else 0)
  have hd : Measurable d := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
    · fun_prop
    · exact measurable_const
  have heq : ∀ m : ℝ, d m * ENNReal.ofReal (Real.exp (ν * m)) = 2 * d' m := by
    intro m
    by_cases hm : 0 < m
    · dsimp [d, d']
      rw [ite_eq_left hm, ite_eq_left hm, ← ENNReal.ofReal_mul (by positivity),
        show 2 = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      ring
    · simp [d, d', ite_eq_right hm, ENNReal.ofReal_zero, zero_mul, mul_zero]
  have hprob : IsProbabilityMeasure (brownianMaximumReferenceLaw (ν / 2)) :=
    isProbabilityMeasure_brownianMaximumReferenceLaw (div_pos hν (by norm_num))
  have hnorm : (∫⁻ m, d' m ∂volume) = 1 := by
    have h := hprob.measure_univ
    rw [brownianMaximumReferenceLaw, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h
  rw [brownianMaximumReferenceLaw,
    lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop)]
  change (∫⁻ m, d m * ENNReal.ofReal (Real.exp (ν * m)) ∂volume) = _
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ (by norm_num), hnorm, mul_one]

/-! Narrow-strip representatives with whole-plane codiscrete shift equations. Real translations
preserve both the strip and its exterior. -/

/-- Restricting exceptions to a set whose closure stays in the original open domain makes
them globally codiscrete. The closure condition also covers the new boundary. -/
theorem codiscreteWithin_restrict_closure
    {S T : Set ℂ} (hS : IsOpen S) (hTS : closure T ⊆ S)
    {p : ℂ → Prop} (hp : ∀ᶠ z in codiscreteWithin S, p z) :
    ∀ᶠ z in codiscrete ℂ, z ∈ T → p z := by
  apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
  intro z
  by_cases hz : z ∈ closure T
  · have hzS := hTS hz
    filter_upwards [(eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hp z hzS), ((show ∀ᶠ w in 𝓝 z, w ∈ S from hS.mem_nhds hzS).filter_mono nhdsWithin_le_nhds)] with w hw hSw _
    exact hw hSw
  · filter_upwards [((show ∀ᶠ w in 𝓝 z, w ∉ closure T from
      isClosed_closure.isOpen_compl.mem_nhds hz).filter_mono nhdsWithin_le_nhds)] with w hw hwT
    exact (hw (subset_closure hwT)).elim

/-! The Gamma-pole normalization in the lastone structure-constant limit. -/

/-- The zero-mode exponent on the lastone charge line. -/
theorem lastone_sExp (γ ε δ : ℝ) :
    sExp γ ε (Q γ - δ) (Q γ - ε) = -δ / γ := by
  unfold sExp
  congr 1
  ring

/-- The zero-mode factor contributes `-2`; the critical Coulomb moment must contribute `2`. -/
theorem lastone_zeroMode_limit (γ μ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) :
    Tendsto (fun δ => δ * (2 * μ ^ (δ / γ) / γ * Real.Gamma (-δ / γ)))
      (𝓝[>] 0) (𝓝 (-2)) := by
  have hd := ((tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0)).div_const γ).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hμpow : Tendsto (fun δ => μ ^ (δ / γ)) (𝓝[>] 0) (𝓝 1) := by
    simp_rw [Real.rpow_def_of_pos hμ]
    simpa [Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (hd.const_mul (Real.log μ))
  have hΓcont : ContinuousAt Real.Gamma 1 := by
    apply (Real.differentiableAt_Gamma _).continuousAt
    intro n
    linarith
  have hlim : Tendsto (fun δ => -2 * μ ^ (δ / γ) * Real.Gamma (-δ / γ + 1))
      (𝓝[>] 0) (𝓝 (-2)) := by
    simpa using (hμpow.const_mul (-2)).mul (hΓcont.tendsto.comp (by
      simpa [neg_zero, zero_add, neg_div] using hd.neg.add_const 1))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr (div_pos hδ hγ).ne')
  grind

/-- Exact reduction of the lastone structure-constant limit to its critical small-power
Coulomb moment. The arbitrary supplied probability space is preserved. -/
theorem lastone_structureConstant_limit_of_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (γ μ ε : ℝ) (hγ : 0 < γ) (hμ : 0 < μ)
    (hmoment : Tendsto (fun δ =>
      (∫⁻ ω, rho γ (M ω) ε (Q γ - δ) (Q γ - ε) ^ (δ / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 2)) :
    Tendsto (fun δ : ℝ => δ * structureConstant P M γ μ ε (Q γ - δ) (Q γ - ε))
      (𝓝[>] 0) (𝓝 (-4)) := by
  convert (lastone_zeroMode_limit γ μ hγ hμ).mul hmoment using 1
  · ext δ
    simp only [structureConstant, lastone_sExp, neg_div, neg_neg]
    ring
  · norm_num

/-! The lower Williams bound at the critical endpoint. -/

/-- The positive unit block is retained in the full reflection mass. -/
theorem lastone_initialUnitBlockMass_le
    {Ω : Type*} (γ : ℝ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (ω : Ω) :
    initialUnitBlockMass γ (B ω).1 (Z ω) ≤ twoSidedReflectionMass γ B Z ω := (initialUnitBlockMass_le_cutMass γ 0 B Z ω).trans
    (twoSidedReflectionCutMass_le_mass γ 0 B Z ω)

/-- The initial conditioned unit block has small-power expectation tending to one, uniformly
through the zero-drift endpoint. This is the lower bound used after Williams disintegration. -/
theorem lastone_positiveDrift_uniform_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₀ : ℝ) (hγ : 0 < γ)
    (Z : Ω → Measure ℝ) (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (hZ : IsLateralGMCOf P γ Z)
    (hInd : ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → IndepFun (B ν) Z P) :
    (∃ u : ℝ, 0 < u ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
      ∫⁻ ω, twoSidedReflectionMass γ (B ν) Z ω ^ u ∂P ≤ C) ∧
    ∀ v : ℝ, 0 < v → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
      ∫⁻ ω, initialUnitBlockMass γ (B ν ω).1 (Z ω) ^ (-v) ∂P ≤ C := by
  obtain ⟨C, hC, hCb⟩ := twoSidedReflectionMass_rpow_lintegral_le_zeroDrift P γ ν₀ (1 / 2)
    hγ (by norm_num) (by norm_num) Z hZ.2.2.2.1 hZ.2.2.2.2.1
    (lateralGMC_singleton_ae P γ Z hZ 0) _
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (lateralGMC_Icc_unit_moment_le_intensity P γ _ Z hZ (by norm_num) (by norm_num))
  refine ⟨⟨1 / 2, by norm_num, C, hC, fun ν hν hν₀' =>
    hCb ν hν₀' (B ν) (hB ν hν hν₀') (hInd ν hν hν₀')⟩, ?_⟩
  intro v hv
  obtain ⟨Cv, hCv, hCvb⟩ := initialUnitBlockMass_inverse_moment_le P γ ν₀ v hγ hv Z
    hZ.2.2.2.1 hZ.2.2.2.2.1
  refine ⟨Cv * ∫⁻ ω, Z ω _ ^ (-v) ∂P,
    ENNReal.mul_lt_top hCv (lateralGMC_unit_inverse_moment_lt_top P γ Z hZ v hv), ?_⟩
  intro ν hν hν₀'
  exact hCvb ν hν₀' _ (hB ν hν hν₀').1
    ((hInd ν hν hν₀').comp measurable_fst measurable_id)

/-- The initial unit-block critical moment requires only the positive-drift family, so it
applies directly to the supplied-space source witness. -/
theorem lastone_initialUnitBlock_smallPower_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ ν₀ : ℝ) (hγ : 0 < γ) (hν₀ : 0 < ν₀)
    (Z : Ω → Measure ℝ) (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (hZ : IsLateralGMCOf P γ Z)
    (hInd : ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → IndepFun (B ν) Z P)
    (e : ℝ → ℝ) (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hepos : ∀ ν : ℝ, 0 < ν → 0 < e ν) :
    Tendsto (fun ν => (∫⁻ ω,
      initialUnitBlockMass γ (B ν ω).1 (Z ω) ^ e ν ∂P).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  let : IsProbabilityMeasure P := hZ.2.2.1
  have hmom := lastone_positiveDrift_uniform_moments P γ ν₀ hγ Z B hB hZ hInd
  obtain ⟨u, hu, Cu, hCu, hUb⟩ := hmom.1
  obtain ⟨Cv, hCv, hVb⟩ := hmom.2 1 one_pos
  let J : ℝ → Ω → ℝ≥0∞ := fun ν ω => initialUnitBlockMass γ (B ν ω).1 (Z ω)
  have hJm (ν : ℝ) (hν : 0 < ν) (hν₀' : ν ≤ ν₀) :=
    initialUnitBlockMass_aemeasurable P γ (fun ω => (B ν ω).1) Z
      (hB ν hν hν₀').1.1 hZ.2.2.2.1 hZ.2.2.2.2.1
  have hJU (ν : ℝ) (hν : 0 < ν) (hν₀' : ν ≤ ν₀) := (lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (lastone_initialUnitBlockMass_le γ _ Z ω) hu.le).trans (hUb ν hν hν₀')
  have hJV (ν : ℝ) (hν : 0 < ν) (hν₀' : ν ≤ ν₀) := hVb ν hν hν₀'
  have hIoo : ∀ᶠ ν in 𝓝[>] 0, ν ∈ Ioo 0 ν₀ := Ioo_mem_nhdsGT hν₀
  apply lastone_smallPower_moment_tendsto_one P J _ e u 1 hu one_pos
    Cu Cv hCu hCv he
  · exact hIoo.mono fun ν hν => hepos ν hν.1
  · exact hIoo.mono fun ν hν => hJm ν hν.1 hν.2.le
  · filter_upwards [hIoo] with ν hν
    have hm := hJm ν hν.1 hν.2.le
    have hinvpow := ae_lt_top'
      (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hm)
      (lt_of_le_of_lt (hJV ν hν.1 hν.2.le) hCv).ne
    filter_upwards [(ae_lt_top'
      (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hm)
      (lt_of_le_of_lt (hJU ν hν.1 hν.2.le) hCu).ne), hinvpow] with ω hU hV
    change J ν ω ^ u < ⊤ at hU
    change J ν ω ^ (-1) < ⊤ at hV
    constructor
    · apply pos_iff_ne_zero.mpr
      intro h0
      rw [h0, ENNReal.zero_rpow_of_neg (by norm_num)] at hV
      exact lt_irrefl _ hV
    · apply lt_top_iff_ne_top.mpr
      intro ht
      rw [ht, ENNReal.top_rpow_of_pos hu] at hU
      exact lt_irrefl _ hU
  · exact hIoo.mono fun ν hν => hJU ν hν.1 hν.2.le
  · exact hIoo.mono fun ν hν => hJV ν hν.1 hν.2.le

/-! Expectation bounds on the independent Williams maximum/conditioned-path model. -/

/-- On an independent maximum/mass carrier the critical small-power moment factors exactly. -/
theorem lastone_height_product_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (γ ν : ℝ) (hγ : 0 < γ) (hν : 0 < ν)
    (f : Ω → ℝ≥0∞) (hf : AEMeasurable f P) :
    (∫⁻ z : ℝ × Ω,
      (ENNReal.ofReal (Real.exp (γ * z.1)) * f z.2) ^ (ν / γ)
        ∂(brownianMaximumReferenceLaw ν).prod P) =
      2 * ∫⁻ ω, f ω ^ (ν / γ) ∂P := by
  let : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) :=
    isProbabilityMeasure_brownianMaximumReferenceLaw hν
  have heq (m : ℝ) (ω : Ω) :
      (ENNReal.ofReal (Real.exp (γ * m)) * f ω) ^ (ν / γ) =
      ENNReal.ofReal (Real.exp (ν * m)) * f ω ^ (ν / γ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hν hγ).le, ennreal_exp_rpow]
    congr 2
    field_simp
  calc
    _ = ∫⁻ z : ℝ × Ω,
        ENNReal.ofReal (Real.exp (ν * z.1)) * f z.2 ^ (ν / γ)
          ∂(brownianMaximumReferenceLaw ν).prod P := lintegral_congr fun z => heq _ _
    _ = (∫⁻ m, ENNReal.ofReal (Real.exp (ν * m)) ∂brownianMaximumReferenceLaw ν) *
        ∫⁻ ω, f ω ^ (ν / γ) ∂P := lintegral_prod_mul (by fun_prop : Measurable
          (fun m : ℝ => ENNReal.ofReal (Real.exp (ν * m)))).aemeasurable
          (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf)
  rw [lastone_maximum_exp_moment ν hν]

/-- On the Williams model, the critical moment is between twice the initial-block moment
and twice the full reflection-mass moment. The cutoff may depend on the maximum. -/
theorem lastone_williamsModel_moment_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ ν : ℝ) (hγ : 0 < γ) (hν : 0 < ν)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hBm : AEMeasurable B P) (hZm : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) :
    2 * (∫⁻ ω, initialUnitBlockMass γ (B ω).1 (Z ω) ^ (ν / γ) ∂P) ≤
      (∫⁻ z : ℝ × Ω,
        williamsMassFunctional γ
          (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2)
            ^ (ν / γ) ∂(brownianMaximumReferenceLaw ν).prod P) ∧
      (∫⁻ z : ℝ × Ω,
        williamsMassFunctional γ
          (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2)
            ^ (ν / γ) ∂(brownianMaximumReferenceLaw ν).prod P) ≤
        2 * (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ (ν / γ) ∂P) := by
  let : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) :=
    isProbabilityMeasure_brownianMaximumReferenceLaw hν
  have hJm := initialUnitBlockMass_aemeasurable P γ
    (fun ω => (B ω).1) Z hBm.fst hZm hfin
  have hpair := hBm.prodMk hZm
  have hIm : AEMeasurable (twoSidedReflectionMass γ B Z) P :=
    (aemeasurable_reflectionMassInput_map_of_locallyFinite P γ
      (fun ω => (B ω, Z ω)) hpair (by
        filter_upwards [hfin] with ω hω n
        exact hω _ n)).comp_aemeasurable hpair
  have hsnd := (measurePreserving_snd (μ := brownianMaximumReferenceLaw ν) (ν := P)).quasiMeasurePreserving
  have heq : ∀ᵐ z : ℝ × Ω ∂(brownianMaximumReferenceLaw ν).prod P,
      williamsMassFunctional γ
        (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2) =
        ENNReal.ofReal (Real.exp (γ * z.1)) * twoSidedReflectionCutMass γ z.1 B Z z.2 := by
    filter_upwards [hsnd.ae hfin] with z hz
    exact williamsMassFunctional_lastExit γ _ _ _ _ hz
  constructor
  · rw [← lastone_height_product_moment P γ ν hγ hν _ hJm]
    apply lintegral_mono_ae
    filter_upwards [heq] with z hz
    exact hz ▸ ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (initialUnitBlockMass_le_cutMass γ _ B Z _)) (div_pos hν hγ).le
  · rw [← lastone_height_product_moment P γ ν hγ hν _ hIm]
    apply lintegral_mono_ae
    filter_upwards [heq] with z hz
    exact hz ▸ ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (twoSidedReflectionCutMass_le_mass γ _ B Z _)) (div_pos hν hγ).le

/-! The critical small-power limit of the exponential-maximum last-cut model. -/

/-- Williams' independent maximum/conditioned-copy model has critical moment tending to `2`. The
lower bound uses the retained unit block and the upper bound the full-mass small-power theorem
`lastone_brownian_smallPower_limit`. -/
theorem lastone_williamsModel_smallPower_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (Z : Ω → Measure ℝ) (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν : ℝ, 0 < ν → IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (hZ : IsLateralGMCOf P γ Z)
    (hInd : ∀ ν : ℝ, 0 < ν → IndepFun (B ν) Z P) :
    Tendsto (fun ν => (∫⁻ z : ℝ × Ω,
      williamsMassFunctional γ
        (((z.1, negativeConditionedLastExitSegment z.1 (B ν z.2).2),
          (B ν z.2).1), Z z.2) ^ (ν / γ)
            ∂(brownianMaximumReferenceLaw ν).prod P).toReal)
      (𝓝[>] 0) (𝓝 2) := by
  let : IsProbabilityMeasure P := hZ.2.2.1
  let I : ℝ → ℝ≥0∞ := fun ν => ∫⁻ ω, twoSidedReflectionMass γ (B ν) Z ω ^ (ν / γ) ∂P
  let J : ℝ → ℝ≥0∞ := fun ν => ∫⁻ ω, initialUnitBlockMass γ (B ν ω).1 (Z ω) ^ (ν / γ) ∂P
  let W : ℝ → ℝ≥0∞ := fun ν => ∫⁻ z : ℝ × Ω,
    williamsMassFunctional γ
      (((z.1, negativeConditionedLastExitSegment z.1 (B ν z.2).2),
        (B ν z.2).1), Z z.2) ^ (ν / γ)
          ∂(brownianMaximumReferenceLaw ν).prod P
  have he : Tendsto (· / γ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.div_const γ :
      Tendsto (· / γ) (𝓝 0) (𝓝 (0 / γ))).mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu, C, hC, hCbound⟩ := (lastone_positiveDrift_uniform_moments P γ 1 hγ
    Z B (fun ν hν _ => hB ν hν) hZ (fun ν hν _ => hInd ν hν)).1
  have hsmall : ∀ᶠ ν in 𝓝[>] 0, 0 < ν ∧ ν < 1 ∧ ν / γ ≤ u := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 by norm_num),
      he.eventually (eventually_le_nhds hu)] with ν hν heν
    exact ⟨hν.1, hν.2, heν⟩
  have hbounds : ∀ᶠ ν in 𝓝[>] 0,
      2 * (J ν).toReal ≤ (W ν).toReal ∧ (W ν).toReal ≤ 2 * (I ν).toReal := by
    filter_upwards [hsmall] with ν hν
    have hIfin : I ν < ⊤ := by
      have hb : I ν ≤ 1 + C := by
        refine le_trans (lintegral_mono fun ω => ennreal_rpow_le_one_add_rpow _
          (div_pos hν.1 hγ).le hν.2.2) ?_
        refine le_of_eq_of_le ?_ (add_le_add le_rfl (hCbound ν hν.1 hν.2.1.le))
        simp
      exact lt_of_le_of_lt hb (ENNReal.add_lt_top.mpr ⟨by norm_num, hC⟩)
    have h2Ifin : 2 * I ν ≠ ⊤ :=
      (ENNReal.mul_lt_top (by norm_num) hIfin).ne
    have hb := lastone_williamsModel_moment_bounds P γ ν hγ hν.1 (B ν) Z
      (aemeasurable_of_twoSidedConditioned (hB ν hν.1)) hZ.2.2.2.1 hZ.2.2.2.2.1
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using And.intro (ENNReal.toReal_mono (ne_top_of_le_ne_top h2Ifin hb.2) hb.1) (ENNReal.toReal_mono h2Ifin hb.2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun ν => 2 * (J ν).toReal) (h := fun ν => 2 * (I ν).toReal)
  · simpa using (lastone_initialUnitBlock_smallPower_limit P γ 1 hγ one_pos Z B
    (fun ν hν _ => hB ν hν) hZ (fun ν hν _ => hInd ν hν)
    (fun ν => ν / γ) he (fun ν hν => div_pos hν hγ)).const_mul 2
  · simpa using (DOZZ.lastone_brownian_smallPower_limit P γ hγ hγ2 Z B
    hB hZ hInd).const_mul 2
  · exact hbounds.mono fun ν hν => hν.1
  · exact hbounds.mono fun ν hν => hν.2

/-! Product-law identification for the Williams model. -/

/-- Reassociate the maximum, two independent conditioned copies, and auxiliary measure law
into the lifetime-marked Williams carrier. The two equal-law path copies are interchanged. -/
theorem lastone_williamsInput_model_map
    (μ : Measure ℝ) (Q : Measure BrownianPath) (L : Measure (Measure ℝ))
    [SFinite μ] [SFinite Q] [SFinite L] :
    (μ.prod ((Q.prod Q).prod L)).map
      (fun z =>
        (((z.1, negativeConditionedLastExitSegment z.1 z.2.1.2), z.2.1.1), z.2.2)) =
      (((μ.prod Q).map (fun z =>
        (z.1, negativeConditionedLastExitSegment z.1 z.2))).prod Q).prod L := by
  let T : ℝ × BrownianPath → ℝ × StoppedBrownianPath := fun z =>
    (z.1, negativeConditionedLastExitSegment z.1 z.2)
  have hT : Measurable T := measurable_fst.prodMk measurable_lastExitSegment_joint
  have hswap := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := Q) (ν := Q)).prod (MeasurePreserving.id L))
  have houter := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μ (Q.prod Q) L)
  have hinner := (MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μ Q Q)).prod (MeasurePreserving.id L)
  let R : ℝ × ((BrownianPath × BrownianPath) × Measure ℝ) →
      ((ℝ × BrownianPath) × BrownianPath) × Measure ℝ := fun z =>
    (((z.1, z.2.1.2), z.2.1.1), z.2.2)
  have hR : MeasurePreserving R (μ.prod ((Q.prod Q).prod L)) (((μ.prod Q).prod Q).prod L) := by
    exact hinner.comp (houter.comp hswap)
  let F : ((ℝ × BrownianPath) × BrownianPath) × Measure ℝ →
      ((ℝ × StoppedBrownianPath) × BrownianPath) × Measure ℝ :=
    Prod.map (Prod.map T id) id
  have hF : Measurable F := (hT.prodMap measurable_id).prodMap measurable_id
  change (μ.prod ((Q.prod Q).prod L)).map (F ∘ R) = _
  rw [← Measure.map_map hF hR.measurable, hR.map_eq]
  have h1 := Measure.map_prod_map (μ.prod Q) Q hT measurable_id
  have h2 := Measure.map_prod_map ((μ.prod Q).prod Q) L
    (hT.prodMap measurable_id) measurable_id
  simp only [Measure.map_id] at h1 h2
  exact h2.symm.trans (congrArg (·.prod L) h1.symm)

/-- A conditioned pair independent of the supplied lateral measure realizes exactly the
Williams model input law, on the product with the independent maximum carrier. -/
theorem lastone_williamsInput_law_on_given_space
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [SFinite μ] (ν : ℝ) (Q : Measure BrownianPath)
    (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν)
    (hZm : AEMeasurable Z P) (hInd : IndepFun B Z P) :
    (μ.prod P).map (fun z =>
      (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2)) =
      ((((μ.prod Q).map (fun z =>
        (z.1, negativeConditionedLastExitSegment z.1 z.2))).prod Q).prod (P.map Z)) := by
  let : IsProbabilityMeasure Q := hQ.2.1
  let : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZm).2 inferInstance
  have hBm := aemeasurable_of_twoSidedConditioned hB
  let pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ := fun ω => (B ω, Z ω)
  have hp := hBm.prodMk hZm
  have hBlaw : P.map B = Q.prod Q := by
    simpa only [Prod.eta, isNegativeConditionedBrownianLaw_eq ν hB.1.2 hQ, isNegativeConditionedBrownianLaw_eq ν hB.2.1.2 hQ] using (indepFun_iff_map_prod_eq_prod_map_map hB.1.1 hB.2.1.1).mp hB.2.2
  let g : ℝ × Ω → ℝ × ((BrownianPath × BrownianPath) × Measure ℝ) :=
    fun z => (z.1, pair z.2)
  have hg : AEMeasurable g (μ.prod P) := measurable_fst.aemeasurable.prodMk
    (hp.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)))
  have hglaw : (μ.prod P).map g = μ.prod (P.map pair) := by
    have heq : g =ᵐ[μ.prod P] Prod.map id (hp.mk pair) := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae hp.ae_eq_mk]
        with z hz
      exact congrArg _ hz
    rw [Measure.map_congr heq]
    have hmap := Measure.map_prod_map μ P measurable_id hp.measurable_mk
    simp only [Measure.map_id] at hmap
    rw [← hmap, ← Measure.map_congr hp.ae_eq_mk]
  let T : ℝ × ((BrownianPath × BrownianPath) × Measure ℝ) →
      ((ℝ × StoppedBrownianPath) × BrownianPath) × Measure ℝ := fun z =>
    (((z.1, negativeConditionedLastExitSegment z.1 z.2.1.2), z.2.1.1), z.2.2)
  have hT : Measurable T := ((measurable_fst.prodMk
    (measurable_lastExitSegment_joint.comp
      (measurable_fst.prodMk measurable_snd.fst.snd))).prodMk
        measurable_snd.fst.fst).prodMk measurable_snd.snd
  change (μ.prod P).map (T ∘ g) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hg, hglaw, show P.map pair = (Q.prod Q).prod (P.map Z) by
    simpa only [pair, hBlaw] using (indepFun_iff_map_prod_eq_prod_map_map hBm hZm).mp hInd]
  exact lastone_williamsInput_model_map μ Q _

/-! The critical small-power limit for the genuine equator singular mass at the origin. -/

/-- The origin singular mass has the Williams-model law on the original conditioned-copy
carrier, with only an independent exponential maximum added. -/
theorem lastone_origin_williams_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ ν : ℝ) (hν : 0 < ν) (M : Ω → Measure ℂ) (A : Ω → TwoSidedPath)
    (hA : AEMeasurable A P) (hBp : IsBrownianReal (fun t ω => A ω t) P)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (hAZ : IndepFun A Z P)
    (hZeq : ∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω))
    (hM0 : ∀ᵐ ω ∂P, M ω {0} = 0)
    (B : Ω → BrownianPath × BrownianPath)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν) (hInd : IndepFun B Z P) :
    P.map (localSingularMass M (fun _ => 1) 0 γ (Q γ - ν)) =
      ((brownianMaximumReferenceLaw ν).prod P).map (fun z =>
        williamsMassFunctional γ
          (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2)) := by
  let : IsProbabilityMeasure P := hZ.2.2.1
  let : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) :=
    isProbabilityMeasure_brownianMaximumReferenceLaw hν
  let D : Ω → BrownianPath := fun ω => radialPositiveHalf (A ω)
  have hmass : localSingularMass M (fun _ => 1) 0 γ (Q γ - ν) =ᵐ[P]
      (fun ω => ∫⁻ t, (if 0 < t then ENNReal.ofReal
        (Real.exp (γ * (D ω (Real.toNNReal t) - ν * t))) else 0) ∂Z ω) := by
    filter_upwards [hZeq, hM0] with ω hZω hMω
    erw [origin_singular_mass_polar γ _ _ _ hMω, ← hZω]
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · rw [ite_eq_left ht, ite_eq_left ht]
      rw [show D ω (Real.toNNReal t) = A ω t by
        change A ω (Real.toNNReal t : ℝ) = _
        rw [Real.coe_toNNReal t ht.le]]
      congr 3
      ring
    · rw [ite_eq_right ht, ite_eq_right ht]
  let Qν := P.map (fun ω => (B ω).1)
  have hQν := hB.1.2
  have hsnd := (measurePreserving_snd (μ := brownianMaximumReferenceLaw ν) (ν := P)).quasiMeasurePreserving
  have hBm := (aemeasurable_of_twoSidedConditioned hB).comp_quasiMeasurePreserving hsnd
  rw [Measure.map_congr hmass, williams_polar_mass_law P D (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA) (radialPositiveHalf_map_isBrownian P A hA hBp) γ Z hZ (hAZ.comp continuous_radialPositiveHalf.measurable measurable_id) ν hν Qν hQν, ← lastone_williamsInput_law_on_given_space P
    (brownianMaximumReferenceLaw ν) ν Qν hQν B Z hB hZ.2.2.2.1 hInd]
  exact AEMeasurable.map_map_of_aemeasurable
    (measurable_williamsMassFunctional γ).aemeasurable (((measurable_fst.aemeasurable.prodMk (measurable_lastExitSegment_joint.comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk hBm.snd))).prodMk hBm.fst).prodMk (hZ.2.2.2.1.comp_quasiMeasurePreserving hsnd))

/-- The genuine local equator GMC singular mass has critical small-power expectation `2`.
The source lateral projection and conditioned family are realized on the supplied space. -/
theorem lastone_origin_smallPower_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    Tendsto (fun ν : ℝ =>
      (∫⁻ ω, localSingularMass M (fun _ => 1) 0 γ (Q γ - ν) ω ^ (ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 2) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨A, hc, hA, hA0, hBp, hBn, hhalves, hZm, hAZ, hZ⟩ :=
    DOZZ.equatorGFF_lateral_GMC_decomposition P X M γ hγ hγ2 hX hM
  let Z : Ω → Measure ℝ := fun ω => lateralProjectedGMC γ (A ω) (M ω)
  have hsource : IsSourceLateralProjection P X γ M Z :=
    ⟨hX, hM, A, hc, hA, hA0, hBp, hBn, hhalves, hZm, hAZ, ae_of_all P (fun _ => rfl)⟩
  obtain ⟨Bc, hBc⟩ := exists_reflectionData_family P X γ M Z hsource hZ
  let B : ℝ → Ω → BrownianPath × BrownianPath := fun ν => Bc (Q γ - ν)
  have hB (ν : ℝ) (hν : 0 < ν) : IsTwoSidedConditionedBrownianProcess P (B ν) ν := by
    simpa using (hBc (Q γ - ν) (by linarith)).1
  have hInd (ν : ℝ) (hν : 0 < ν) :=
    (hBc (Q γ - ν) (by linarith)).2.2
  apply (lastone_williamsModel_smallPower_limit P γ hγ hγ2 Z B hB hZ hInd).congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hνpos := hν
  have hBm := (aemeasurable_of_twoSidedConditioned (hB ν hνpos)).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := brownianMaximumReferenceLaw ν) (ν := P))
  have hWm := (measurable_williamsMassFunctional γ).comp_aemeasurable
    (((measurable_fst.aemeasurable.prodMk (measurable_lastExitSegment_joint.comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk hBm.snd))).prodMk hBm.fst).prodMk (hZ.2.2.2.1.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := brownianMaximumReferenceLaw ν) (ν := P))))
  change AEMeasurable (fun z => williamsMassFunctional γ
    (((z.1, negativeConditionedLastExitSegment z.1 (B ν z.2).2), (B ν z.2).1), Z z.2))
      ((brownianMaximumReferenceLaw ν).prod P) at hWm
  have hp : Measurable (fun x : ℝ≥0∞ => x ^ (ν / γ)) :=
    ENNReal.continuous_rpow_const.measurable
  congr 1
  rw [← lintegral_map' hp.aemeasurable hWm, ← lastone_origin_williams_law P γ ν hνpos M A hA hBp Z hZ hAZ
    (ae_of_all P fun _ => rfl) (equatorGFF_GMC_origin_null_ae P X hX γ hγ hγ2 M hM)
    _ (hB ν hνpos) (hInd ν hνpos), lintegral_map' hp.aemeasurable (localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM
    (fun _ => 1) measurable_const 0 (Q γ - ν))]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped Classical _root_.ENNReal _root_.NNReal

/-! Deterministic comparison of the critical Coulomb mass and the origin singular mass. -/

/-- The normalized root factor on the unit disk is the singular radial weight. -/
theorem lastone_root_factor_unit (γ a : ℝ) (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 0‖)) (γ * a) =
      ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * a) := by
  simp only [ENNReal.rpow_eq_pow]
  rw [normPlus, max_eq_left hx.le, sub_zero,
    ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hx0), ENNReal.ofReal_one, one_div,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  congr 1
  ring

/-- The Coulomb mass lies between a multiple of the origin mass and that mass plus a
fixed one-root subcritical mass. Only the origin's zero atom is required. -/
theorem lastone_coulombMass_bounds (γ a b c : ℝ) (hγa : 0 < γ * a)
    (hγb : 0 ≤ γ * b) (haQ : γ * a ≤ γ * Q γ) (M : Measure ℂ) (hM0 : M {0} = 0) :
    ENNReal.ofReal (1 / 2) ^ (γ * b) *
        localSingularMass (fun _ => M) (fun _ => 1) 0 γ a () ≤
      coulombMass γ M ![a, b] ![0, 1] c ∧
      coulombMass γ M ![a, b] ![0, 1] c ≤
        2 ^ (γ * b) * localSingularMass (fun _ => M) (fun _ => 1) 0 γ a () +
        2 ^ (γ * Q γ) * coulombMass γ M ![b] ![1] c := by
  rw [show localSingularMass (fun _ => M) (fun _ => 1) 0 γ a () =
    ∫⁻ x, (if ‖x‖ < 1 then ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * a) else 0) ∂M by
    simp [localSingularMass, Metric.mem_ball, dist_zero_right, sub_zero, ENNReal.ofReal_one, one_mul],
    coulombMass_eq_lintegral_coulombWeight]
  constructor
  · rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hγb ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    have hne : ∀ᵐ x ∂M, x ≠ 0 := by simpa [ae_iff, not_not, ofPred_eq_eq_singleton] using hM0
    filter_upwards [hne] with x hx0
    by_cases hx : ‖x‖ < 1
    · have lastone_coulombWeight_lower :
          ENNReal.ofReal (1 / 2) ^ (γ * b) *
            ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * a) ≤
              coulombWeight γ ![a, b] ![0, 1] c x := by
        have hnp : normPlus x = 1 := max_eq_left hx.le
        have hx1 : x ≠ 1 := by intro he; simp [he] at hx
        have hs := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
        have hs2 : ‖x - 1‖ ≤ 2 := by
          have h := norm_sub_le x 1
          norm_num at h
          linarith
        have hratio : (1 / 2) ≤ normPlus x / ‖x - 1‖ := by
          rw [hnp, le_div_iff₀ hs]
          linarith
        have hfac := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) hγb
        unfold coulombWeight
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          lastone_root_factor_unit γ a x hx hx0]
        simp only [hnp, ENNReal.rpow_eq_pow, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
        simpa only [hnp, ENNReal.rpow_eq_pow, mul_comm] using mul_le_mul_left hfac
          _
      exact ite_eq_left hx ▸ lastone_coulombWeight_lower
    · simp only [ite_eq_right hx, mul_zero]
      exact zero_le
  · rw [coulombMass_eq_lintegral_coulombWeight,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hγb (by norm_num)), ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)),
      ← lintegral_add_left (by
        apply measurable_const.mul
        apply Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        · exact ENNReal.continuous_rpow_const.measurable.comp
            (ENNReal.measurable_ofReal.comp continuous_norm.measurable)
        · exact measurable_const)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : ‖x‖ < 1 / 2
    · have lastone_coulombWeight_local_upper :
          coulombWeight γ ![a, b] ![0, 1] c x ≤
            2 ^ (γ * b) * ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * a) := by
        by_cases hx0 : x = 0
        · subst x
          simp [coulombWeight, normPlus, hγa]
        have hxunit : ‖x‖ < 1 := by linarith
        have hnp : normPlus x = 1 := max_eq_left hxunit.le
        have hs : 1 / 2 ≤ ‖x - 1‖ := by
          have h := norm_sub_le x (x - 1)
          rw [sub_sub_cancel] at h
          norm_num at h
          linarith
        have hratio : normPlus x / ‖x - 1‖ ≤ 2 := by
          rw [hnp, div_le_iff₀ (by linarith)]
          linarith
        have hfac := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) hγb
        unfold coulombWeight
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          lastone_root_factor_unit γ a x hxunit hx0]
        simp only [hnp, ENNReal.rpow_eq_pow, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
        norm_num only [ENNReal.ofReal_ofNat] at hfac
        simpa only [hnp, ENNReal.rpow_eq_pow, mul_comm] using mul_le_mul_left hfac
          _
      rw [ite_eq_left (by linarith)]
      exact (lastone_coulombWeight_local_upper).trans (le_add_right le_rfl)
    · have lastone_coulombWeight_exterior_upper :
          coulombWeight γ ![a, b] ![0, 1] c x ≤
            2 ^ (γ * Q γ) * coulombWeight γ ![b] ![1] c x := by
        have hr0 : 0 < ‖x‖ := by linarith
        have hratio : normPlus x / ‖x‖ ≤ 2 := by
          rw [div_le_iff₀ hr0]
          exact max_le (by linarith) (by linarith)
        have hfac := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) hγa.le
        norm_num only [ENNReal.ofReal_ofNat] at hfac
        have hfac' : ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 0‖)) (γ * a) ≤
            2 ^ (γ * Q γ) := by
          simpa using hfac.trans (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) haQ)
        rw [residue_coulombWeight_two_split]
        gcongr
      exact (lastone_coulombWeight_exterior_upper).trans
        (le_add_left le_rfl)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Moment control for the critical origin mass, including uniform inverse moments. -/

/-- The constant-weight singular mass is the weighted GMC ball mass. -/
theorem lastone_origin_weighted {Ω : Type*} (M : Ω → Measure ℂ) (γ a : ℝ) (ω : Ω) :
    localSingularMass M (fun _ => 1) 0 γ a ω = weightedGmcBallMass γ (M ω) a 0 1 := by
  simp only [localSingularMass, ENNReal.ofReal_one, one_mul, weightedGmcBallMass,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet, Set.indicator]

/-- A nonnegative insertion increases the unit ball mass. -/
theorem lastone_origin_ball_le {Ω : Type*} (M : Ω → Measure ℂ) (γ a : ℝ)
    (hγ : 0 ≤ γ) (ha : 0 ≤ a) (ω : Ω) :
    M ω (Metric.ball 0 1) ≤ localSingularMass M (fun _ => 1) 0 γ a ω := by
  rw [lastone_origin_weighted]
  simpa [weightedGmcBallMass, mul_zero, ENNReal.rpow_eq_pow, ENNReal.rpow_zero, lintegral_one, Measure.restrict_apply_univ] using weightedGmcBallMass_mono_charge _ hγ 0 le_rfl ha

/-- The moment at the varying critical order is finite for all sufficiently small positive drifts. -/
theorem lastone_origin_moment_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∫⁻ ω, localSingularMass M (fun _ => 1) 0 γ (Q γ - ν) ω ^ (ν / γ) ∂P < ⊤ := by
  have hbulk : 0 < 4 / γ ^ 2 := by positivity
  have he : Tendsto (· / γ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun ν : ℝ => ν) (𝓝 0) (𝓝 0)).div_const γ).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, he.eventually (eventually_lt_nhds hbulk)] with ν hν hb
  have hν0 := hν
  simpa [weightedGmcBallMoment, lastone_origin_weighted, ENNReal.rpow_eq_pow] using weightedGmcBallMoment_lt_top_of_sharp_range P X hX γ hγ hγ2 M hM
    (Q γ - ν) 0 1 (by norm_num) (ν / γ) (div_pos hν0 hγ) (lt_min hb (by
      rw [sub_sub_cancel]
      have : 0 < ν / γ := div_pos hν0 hγ
      grind))

/-- Multiplying by a fixed positive finite mass factor leaves a small-power limit unchanged. -/
theorem lastone_scale_smallPower_limit
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ι → Ω → ℝ≥0∞)
    (hA : ∀ i, AEMeasurable (A i) P) (l : Filter ι) (e : ι → ℝ) (he : Tendsto e l (𝓝 0))
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcT : c ≠ ⊤) (L : ℝ)
    (hlim : Tendsto (fun i => (∫⁻ ω, A i ω ^ e i ∂P).toReal) l (𝓝 L)) :
    Tendsto (fun i => (∫⁻ ω, (c * A i ω) ^ e i ∂P).toReal) l (𝓝 L) := by
  have hc : Tendsto (fun i => (c ^ e i).toReal) l (𝓝 1) := by
    simp_rw [← ENNReal.toReal_rpow]
    simp_rw [Real.rpow_def_of_pos (ENNReal.toReal_pos hc0 hcT)]
    simpa [Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (he.const_mul (Real.log c.toReal))
  have h := hc.mul hlim
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [] with i
  conv_rhs => arg 1; equals c ^ e i * ∫⁻ ω, A i ω ^ e i ∂P =>
    exact Eq.trans (lintegral_congr fun ω => by
      simp [ENNReal.mul_rpow_eq_ite, hc0, hcT, false_and]) (lintegral_const_mul'' _ ((hA i).pow_const _))
  rw [ENNReal.toReal_mul]

/-! Integrating the critical-mass comparison with a subcritical remainder. -/

/-- A sum retains finite small moments when one summand has those moments and the other has
one fixed positive moment. -/
theorem lastone_addition_smallPower_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Ω → ℝ≥0∞) (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (p t : ℝ) (hp : 0 < p) (hpt : p ≤ t)
    (hAp : ∫⁻ ω, A ω ^ p ∂P < ⊤) (hBt : ∫⁻ ω, B ω ^ t ∂P < ⊤) :
    ∫⁻ ω, (A ω + B ω) ^ p ∂P < ⊤ := by
  calc
    _ ≤ ∫⁻ ω, ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹ * (A ω ^ p + B ω ^ p) ∂P :=
      lintegral_mono fun ω => ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ hp.le
    _ = ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹ *
        ((∫⁻ ω, A ω ^ p ∂P) + ∫⁻ ω, B ω ^ p ∂P) := by
      have hsum : AEMeasurable (fun ω => A ω ^ p + B ω ^ p) P :=
        (hA.pow_const p).add (hB.pow_const p)
      rw [lintegral_const_mul'' _ hsum,
        lintegral_add_left' (hA.pow_const p)]
  exact ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _)
    (ENNReal.add_lt_top.mpr ⟨hAp, (by
      calc
        _ ≤ ∫⁻ ω, (1 + B ω ^ t) ∂P :=
          lintegral_mono fun ω => weightedGrid_ennreal_rpow_le_one_add_rpow _ hp hpt
        _ = 1 + ∫⁻ ω, B ω ^ t ∂P := by simp
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by norm_num, hBt⟩)⟩)

/-- A mass squeezed between two constant multiples of a critical mass, up to a fixed
subcritical remainder, has the same critical small-power limit. -/
theorem lastone_mass_comparison_limit
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R C : ι → Ω → ℝ≥0∞) (U : Ω → ℝ≥0∞)
    (hR : ∀ i, AEMeasurable (R i) P) (hU : AEMeasurable U P)
    (l : Filter ι) (e : ι → ℝ) (he : Tendsto e l (𝓝 0))
    (hepos : ∀ᶠ i in l, 0 < e i)
    (k₁ k₂ k₃ : ℝ≥0∞) (hk₁0 : k₁ ≠ 0) (hk₁T : k₁ ≠ ⊤)
    (hk₂0 : k₂ ≠ 0) (hk₂T : k₂ ≠ ⊤) (hk₃T : k₃ ≠ ⊤)
    (q L : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (D : ℝ≥0∞) (hD : D < ⊤)
    (hRi : ∀ᶠ i in l, ∫⁻ ω, R i ω ^ (-2 * q) ∂P ≤ D)
    (hUp : ∫⁻ ω, U ω ^ (2 * q) ∂P < ⊤)
    (hRp : ∀ᶠ i in l, ∫⁻ ω, R i ω ^ e i ∂P < ⊤)
    (hbounds : ∀ᶠ i in l, ∀ᵐ ω ∂P,
      k₁ * R i ω ≤ C i ω ∧ C i ω ≤ k₂ * R i ω + k₃ * U ω)
    (hlim : Tendsto (fun i => (∫⁻ ω, R i ω ^ e i ∂P).toReal) l (𝓝 L)) :
    Tendsto (fun i => (∫⁻ ω, C i ω ^ e i ∂P).toReal) l (𝓝 L) := by
  let A : ι → Ω → ℝ≥0∞ := fun i ω => k₂ * R i ω
  let B : ι → Ω → ℝ≥0∞ := fun _ ω => k₃ * U ω
  have hA (i) : AEMeasurable (A i) P := aemeasurable_const.mul (hR i)
  have hB (i) : AEMeasurable (B i) P := aemeasurable_const.mul hU
  have hAi : ∀ᶠ i in l, ∫⁻ ω, A i ω ^ (-2 * q) ∂P ≤ k₂ ^ (-2 * q) * D := by
    filter_upwards [hRi] with i hi
    have hmul : ∀ ω, A i ω ^ (-2 * q) = k₂ ^ (-2 * q) * R i ω ^ (-2 * q) := by
      intro ω
      simp only [A, ENNReal.mul_rpow_eq_ite, hk₂0, hk₂T, false_and, false_or, ite_false]
    rw [lintegral_congr hmul, lintegral_const_mul'' _ ((hR i).pow_const _)]
    exact mul_le_mul' le_rfl hi
  have hAit : k₂ ^ (-2 * q) * D < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_ne_zero hk₂0 hk₂T).lt_top hD
  have hBp (i) : ∫⁻ ω, B i ω ^ (2 * q) ∂P < ⊤ :=
    lintegral_const_mul_rpow_lt_top hU hk₃T (by positivity) hUp
  have hAp : ∀ᶠ i in l, ∫⁻ ω, A i ω ^ e i ∂P < ⊤ := by
    filter_upwards [hRp, hepos] with i hi hp
    exact lintegral_const_mul_rpow_lt_top (hR i) hk₂T hp hi
  have hfinite : ∀ᶠ i in l, ∀ᵐ ω ∂P,
      A i ω ≠ 0 ∧ A i ω ≠ ⊤ ∧ B i ω ≠ ⊤ := by
    filter_upwards [hAi, hAp, hepos] with i hi hp hep
    filter_upwards [(ae_lt_top' ((hA i).pow_const _) (hi.trans_lt hAit).ne), (ae_lt_top' ((hA i).pow_const _) hp.ne), (ae_lt_top' ((hB i).pow_const _) (hBp i).ne)] with ω hωi hωp hωb
    refine ⟨?_, (ENNReal.rpow_lt_top_iff_of_pos hep).mp hωp |>.ne,
      (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp hωb |>.ne⟩
    intro h0
    rw [h0, ENNReal.zero_rpow_of_neg (by linarith)] at hωi
    exact lt_irrefl _ hωi
  have hsumlim := lastone_addition_smallPower_limit P A B l e q L hq hq1
    (k₂ ^ (-2 * q) * D) (∫⁻ ω, (k₃ * U ω) ^ (2 * q) ∂P)
    hAit (lintegral_const_mul_rpow_lt_top hU hk₃T (by positivity) hUp) he hepos (Eventually.of_forall hA) (Eventually.of_forall hB)
    hfinite hAp hAi (Eventually.of_forall fun _ => le_rfl) (lastone_scale_smallPower_limit P R hR l e he k₂ hk₂0 hk₂T L hlim)
  have hrealbounds : ∀ᶠ i in l,
      (∫⁻ ω, (k₁ * R i ω) ^ e i ∂P).toReal ≤ (∫⁻ ω, C i ω ^ e i ∂P).toReal ∧
      (∫⁻ ω, C i ω ^ e i ∂P).toReal ≤ (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P).toReal := by
    filter_upwards [hbounds, hAp, hepos, (he.eventually (eventually_le_nhds (by positivity : 0 < 2 * q)))] with i hi hp hep hpeq
    have hsumfin := lastone_addition_smallPower_finite P (A i) (B i) (hA i) (hB i)
      (e i) (2 * q) hep hpeq hp (hBp i)
    have hupper := lintegral_mono_ae (hi.mono fun ω hω => ENNReal.rpow_le_rpow hω.2 hep.le)
    exact ⟨ENNReal.toReal_mono (hupper.trans_lt hsumfin).ne (lintegral_mono_ae
      (hi.mono fun ω hω => ENNReal.rpow_le_rpow hω.1 hep.le)),
      ENNReal.toReal_mono hsumfin.ne hupper⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (lastone_scale_smallPower_limit P R hR l e he k₁ hk₁0 hk₁T L hlim) hsumlim
    (hrealbounds.mono fun _ hi => hi.1) (hrealbounds.mono fun _ hi => hi.2)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped Classical _root_.ENNReal _root_.NNReal

/-! The lastone Coulomb small-power limit on the supplied equator-GMC probability space. -/

/-- The critical two-root Coulomb moment tends to two. A fixed subcritical one-root mass
controls the error outside the critical half disk. -/
theorem lastone_coulomb_smallPower_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ ε : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hε : 0 < ε ∧ ε < Q γ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    Tendsto (fun ν =>
      (∫⁻ ω, coulombMass γ (M ω) ![Q γ - ν, ε] ![0, 1] (Q γ - ε) ^ (ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 2) := by
  /- Every inverse moment of the critical mass is bounded by a fixed ball inverse moment. -/
  have lastone_origin_inverse_bound (v : ℝ) (hv : 0 < v) :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a : ℝ, 0 ≤ a →
        ∫⁻ ω, localSingularMass M (fun _ => 1) 0 γ a ω ^ (-v) ∂P ≤ C := by
    refine ⟨gmcMassMoment P M (Metric.ball 0 (1 / 8)) (-v), gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM
      0 (1 / 8) (by norm_num) le_rfl (-v) (by
        have hbulk : 0 < 4 / γ ^ 2 := by positivity
        linarith), fun a ha => lintegral_mono fun ω => ?_⟩
    simp only [ENNReal.rpow_eq_pow, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
      ((measure_mono (Metric.ball_subset_ball (by norm_num))).trans (lastone_origin_ball_le M γ a hγ.le ha ω)) hv.le)
  let : IsProbabilityMeasure P := hX.1
  have hQ : 0 < Q γ := hε.1.trans hε.2
  have hb : 0 < Q γ - ε := sub_pos.mpr hε.2
  have hbulk : 0 < 4 / γ ^ 2 := by positivity
  have hins : 0 < 2 / γ * ε := mul_pos (by positivity) hε.1
  have hinf : 0 < 2 / γ * (Q γ - ε) := mul_pos (by positivity) hb
  let t : ℝ := min 1 (min (4 / γ ^ 2) (min (2 / γ * ε) (2 / γ * (Q γ - ε))))
  have ht : 0 < t := lt_min zero_lt_one (lt_min hbulk (lt_min hins hinf))
  obtain ⟨q, hq, hqt⟩ := exists_between ht
  -- A strict subcritical order leaves slack in every threshold.
  let q₀ := q / 2
  have hq₀ : 0 < q₀ := div_pos hq (by norm_num)
  have hq₀1 : q₀ ≤ 1 := by
    have ht1 : t ≤ 1 := min_le_left _ _
    dsimp [q₀]
    linarith
  have hUp : ∫⁻ ω, coulombMass γ (M ω) ![ε] ![1] (Q γ - ε) ^ (2 * q₀) ∂P < ⊤ := by
    have horder : 2 * q₀ < t := by dsimp [q₀]; linarith
    have htb : t ≤ 4 / γ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hti : t ≤ 2 / γ * ε :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have htinf : t ≤ 2 / γ * (Q γ - ε) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hf := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM
      (![1] : Fin 1 → ℂ) (fun _ _ _ => Subsingleton.elim _ _) ![ε] (Q γ - ε) (2 * q₀)
      (by positivity) (horder.trans_le htb) (fun k => by
        fin_cases k
        exact horder.trans_le htinf) (by
          bound)
    simpa only [ENNReal.rpow_eq_pow] using hf
  let R : ℝ → Ω → ℝ≥0∞ := fun ν => localSingularMass M (fun _ => 1) 0 γ (Q γ - ν)
  let C : ℝ → Ω → ℝ≥0∞ := fun ν ω => coulombMass γ (M ω) ![Q γ - ν, ε] ![0, 1] (Q γ - ε)
  let U : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![ε] ![1] (Q γ - ε)
  have hR (ν) : AEMeasurable (R ν) P :=
    localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM
      (fun _ => 1) measurable_const 0 (Q γ - ν)
  have hU : AEMeasurable U P := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _
  have he : Tendsto (· / γ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun ν : ℝ => ν) (𝓝 0) (𝓝 0)).div_const γ).mono_left nhdsWithin_le_nhds
  have hepos : ∀ᶠ ν : ℝ in 𝓝[>] 0, 0 < ν / γ := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact div_pos hν hγ
  have hsmall : ∀ᶠ ν : ℝ in 𝓝[>] 0, 0 < ν ∧ ν < Q γ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hQ).filter_mono nhdsWithin_le_nhds] with ν hν hνQ
    exact ⟨hν, hνQ⟩
  obtain ⟨D, hD, hDb⟩ := lastone_origin_inverse_bound
    (2 * q₀) (by positivity)
  let k₁ : ℝ≥0∞ := ENNReal.ofReal (1 / 2) ^ (γ * ε)
  let k₂ : ℝ≥0∞ := 2 ^ (γ * ε)
  let k₃ : ℝ≥0∞ := 2 ^ (γ * Q γ)
  have hk₁0 : k₁ ≠ 0 := by
    dsimp [k₁]
    norm_num
  have hk₁T : k₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero (by norm_num) ENNReal.ofReal_ne_top
  have hk₂0 : k₂ ≠ 0 := by
    dsimp [k₂]
    norm_num
  have hk₂T : k₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)
  have hk₃T : k₃ ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)
  refine lastone_mass_comparison_limit P R C U hR hU (𝓝[>] 0) (fun ν => ν / γ)
    he hepos k₁ k₂ k₃ hk₁0 hk₁T hk₂0 hk₂T hk₃T q₀ 2 hq₀ hq₀1 D hD (by
      filter_upwards [hsmall] with ν hν
      simpa only [neg_mul] using hDb _ (by linarith)) hUp
    (lastone_origin_moment_finite P X M γ hγ hγ2 hX hM) ?_
    (lastone_origin_smallPower_limit P X M γ hγ hγ2 hX hM)
  filter_upwards [hsmall] with ν hν
  filter_upwards [equatorGFF_GMC_origin_null_ae P X hX γ hγ hγ2 M hM] with ω hω
  exact lastone_coulombMass_bounds γ _ ε _
    (mul_pos hγ (by linarith)) (mul_nonneg hγ.le hε.1.le)
    (mul_le_mul_of_nonneg_left (by linarith) hγ.le) _ hω

/-- Swapping the finite roots transports the critical Coulomb limit to the rho frame. -/
theorem lastone_rho_smallPower_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ ε : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hε : 0 < ε ∧ ε < Q γ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    Tendsto (fun ν =>
      (∫⁻ ω, rho γ (M ω) ε (Q γ - ν) (Q γ - ε) ^ (ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 2) := by
  apply (lastone_coulomb_smallPower_limit P X M γ ε hγ hγ2 hε hX hM).congr
  intro ν
  have hswap := rho_moment_swap12 P X M γ ε (Q γ - ν) (Q γ - ε) hγ hγ2 hX hM
  simp only [lastone_sExp, neg_div, neg_neg] at hswap
  rw [hswap]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ2 M hM
    (Q γ - ν) ε (Q γ - ε)] with ω hω
  rw [hω]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! The `lastone` structure-constant limit ([KRV, Lemma 10.6]), assembled from the supplied-space
Williams mass limit, GMC moment comparison, root symmetry, and the Gamma pole normalization. -/

end DOZZ.Proofs
