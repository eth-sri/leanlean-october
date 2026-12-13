module

public import NearlyMinimax.Model
public import RoughRegime.LowerMeasure

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-!
# Deterministic stabilization and score-to-risk comparison

This module formalizes the clipping and denominator-stabilization step
(eq. U14-stab), the fundamental-calculus part of Lemma path-risk, and
its finite-outcome probability specialization.  The path theorem uses an
integrable derivative on the interval; it does not claim the paper's
full absolutely-continuous, almost-everywhere formulation.
-/

set_option backward.isDefEq.respectTransparency false

/-- Projection of a real-valued statistic to an interval. -/
def clip (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- Projection to the interval is `1`-Lipschitz. -/
theorem clip_lipschitz (lo hi : ℝ) : LipschitzWith 1 (clip lo hi) := by
  change LipschitzWith 1 (fun x => max lo (min hi x))
  simpa only [id_eq] using ((LipschitzWith.id.const_min hi).const_max lo)

section
variable {m m' scoreNorm : ℝ → ℝ} {δ r V₀ Vδ : ℝ} (hδ : 0 ≤ δ)
  (hderiv : ∀ t ∈ Icc 0 δ, HasDerivAt m (m' t) t) (hm' : IntervalIntegrable m' volume 0 δ)
  (hscore : IntervalIntegrable scoreNorm volume 0 δ)
  (hbound : ∀ t ∈ Icc 0 δ, |m' t| ≤ r * scoreNorm t) {lo hi V x : ℝ} (hlo : lo ≤ V)
  (hhi : V ≤ hi)

/-- The clipped statistic lies in the designated interval. -/
theorem clip_mem_Icc (hinterval : lo ≤ hi) :
    clip lo hi x ∈ Icc lo hi := ⟨le_max_left _ _, max_le hinterval (min_le_left _ _)⟩

include hlo hhi

/-- Clipping fixes any target in the clipping interval. -/
theorem clip_target :
    clip lo hi V = V := by
  simp [clip, min_eq_right hhi, max_eq_right hlo]

/-- Clipping cannot increase the absolute error at an admissible target. -/
theorem clip_error_le :
    |clip lo hi x - V| ≤ |x - V| := by
  by_cases hxlo : x ≤ lo
  · rw [clip, min_eq_right (hxlo.trans (hlo.trans hhi)), max_eq_left hxlo,
      abs_of_nonpos (sub_nonpos.mpr hlo), abs_of_nonpos (sub_nonpos.mpr (hxlo.trans hlo))]
    linarith
  · by_cases hxhi : x ≤ hi
    · simp [clip, min_eq_right hxhi, max_eq_right (le_of_lt (lt_of_not_ge hxlo))]
    · have hhix := le_of_lt (lt_of_not_ge hxhi)
      rw [clip, min_eq_left hhix, max_eq_right (hlo.trans hhi),
        abs_of_nonneg (sub_nonneg.mpr hhi),
        abs_of_nonneg (sub_nonneg.mpr (hhi.trans hhix))]
      linarith

omit hlo hhi

/-- The stabilized and clipped pair-ratio inequality (eq. U14-stab).
`ED` represents the expected denominator. -/
theorem stabilized_ratio_error {N D ED a : ℝ}
    (ha : 0 < a) (hlo : lo ≤ V) (hhi : V ≤ hi)
    (hV : 0 ≤ V) (hED : 2 * a ≤ ED) :
    |clip lo hi (N / max D a) - V| ≤
      a⁻¹ * (|N - V * D| + hi * |D - ED|) := by
  have href : a ≤ ED := by linarith
  have hhineg := hV.trans hhi
  have hf : |max D a - D| ≤ |D - ED| := by grind
  have hnum : |N - V * max D a| ≤ |N - V * D| + hi * |D - ED| := by
    calc
      _ = |(N - V * D) - V * (max D a - D)| := by ring
      _ ≤ _ := abs_sub _ _
      _ = |N - V * D| + V * |max D a - D| := by simp [*]
      _ ≤ _ := by
        gcongr
  have hmain : |N / max D a - V| ≤
      a⁻¹ * (|N - V * D| + hi * |D - ED|) := by
    have hid : N / max D a - V = (N - V * max D a) / max D a := by
      field_simp
    rw [hid, abs_div, abs_of_pos (ha.trans_le (le_max_right D a))]
    have htotal : 0 ≤ |N - V * D| + hi * |D - ED| := by positivity
    refine le_trans ?_ <| LE.le.trans_eq (div_le_div_of_nonneg_left htotal ha (le_max_right D a)) ?_
    · gcongr
    · ring
  exact (clip_error_le hlo hhi).trans hmain

include hδ hderiv hm' hscore hbound

/-- Two endpoint errors and the integrated derivative bound imply the
linear score-to-risk bound of Lemma path-risk. -/
theorem path_separation_le
    (hfirst : |m 0 - V₀| ≤ r) (hlast : |m δ - Vδ| ≤ r) :
    |Vδ - V₀| ≤ (2 + ∫ t in (0 : ℝ)..δ, scoreNorm t) * r := by
  have hchange : |m δ - m 0| ≤ r * ∫ t in (0 : ℝ)..δ, scoreNorm t := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa [uIcc_of_le hδ] using hderiv) hm', ← intervalIntegral.integral_const_mul]
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le (f := m') hδ
      (Filter.Eventually.of_forall (fun t ht => by
        simpa [Real.norm_eq_abs] using hbound t ⟨le_of_lt ht.1, ht.2⟩))
      (hscore.const_mul r)
  grind

end

/-- Squaring the comparison and subtracting the exceptional-state
contribution yields the risk lower bound in eq. path-risk. -/
theorem path_risk_lower_bound {Δ B r risk D ε : ℝ}
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ)
    (hsep : Δ ≤ (2 + B) * r)
    (hrisk : r ^ 2 = risk + D ^ 2 * ε) :
    Δ ^ 2 / (2 + B) ^ 2 - D ^ 2 * ε ≤ risk := by
  have hsq : Δ ^ 2 ≤ ((2 + B) * r) ^ 2 := by
    gcongr
  have hdiv : Δ ^ 2 / (2 + B) ^ 2 ≤ r ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
    linarith
  linarith

/-- Integral Cauchy–Schwarz on an arbitrary measure space, stated with
ordinary real second moments. -/
theorem integral_cauchy_schwarz {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hholder : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq hholder
    (by simpa using hf) (by simpa using hg)
  calc
    _ ≤ ∫ x, |f x * g x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x * g x)
    _ = ∫ x, |f x| * |g x| ∂μ := by simp
    _ ≤ _ := by
      simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using hcs

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {T R : α → ℝ} {V r : ℝ} (hT : MemLp T 2 μ) (hR : MemLp R 2 μ) (hr : 0 ≤ r)
  (hcenter : (∫ x, R x ∂μ) = 0) (hrisk : (∫ x, (T x - V) ^ 2 ∂μ) ≤ r ^ 2)
include hT hr hrisk

/-- Mean-square risk controls bias for arbitrary probability laws. -/
theorem probability_mean_error_le :
    |(∫ x, T x ∂μ) - V| ≤ r := by
  have hcs := integral_cauchy_schwarz (f := fun x => T x - V) (hT.sub (memLp_const V)) (memLp_const 1)
  simp only [mul_one, one_pow] at hcs
  rw [integral_sub (hT.integrable (by norm_num)) (integrable_const V)] at hcs
  simp only [integral_const, probReal_univ, one_smul, Real.sqrt_one, mul_one] at hcs
  exact hcs.trans ((Real.sqrt_le_iff).mpr ⟨hr, hrisk⟩)

include hR hcenter

/-- Centering and integral Cauchy–Schwarz prove the score derivative
bound on arbitrary probability spaces. -/
theorem probability_score_bound :
    |∫ x, T x * R x ∂μ| ≤ r * Real.sqrt (∫ x, (R x) ^ 2 ∂μ) := by
  have hTRInt : Integrable (fun x => T x * R x) μ := hT.integrable_mul hR
  have hid : (∫ x, (T x - V) * R x ∂μ) = ∫ x, T x * R x ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub hTRInt ((hR.const_mul V).integrable (by norm_num)), integral_const_mul, hcenter, mul_zero, sub_zero]
  have hcs := integral_cauchy_schwarz (f := fun x => T x - V)
    (hT.sub (memLp_const V)) hR
  rw [hid] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_iff).mpr ⟨hr, hrisk⟩) (Real.sqrt_nonneg _))
end

/-! Score-to-risk comparison on arbitrary measurable observation spaces.
The density path and its observable derivative are input data; no risk lower
bound is assumed.  This proves the comparison for pointwise differentiable
means.  The manuscript's weaker absolutely-continuous, almost-everywhere
formulation remains a separate obligation.
-/

/-- Exceptional latent states cost at most the squared clipping diameter
times their probability, on an arbitrary probability space. -/
theorem probability_mixture_exceptional_risk_bound {Α : Type*} [MeasurableSpace Α]
    {μ : Measure Α} [IsProbabilityMeasure μ] {e : Α → ℝ}
    {bad : Set Α} (hbadmeas : MeasurableSet bad) {risk D ε : ℝ}
    (he : Integrable e μ) (hrisk : 0 ≤ risk)
    (hgood : ∀ᵐ x ∂μ, x ∉ bad → e x ≤ risk)
    (hbad : ∀ᵐ x ∂μ, x ∈ bad → e x ≤ D ^ 2)
    (hmass : μ.real bad ≤ ε) :
    (∫ x, e x ∂μ) ≤ risk + D ^ 2 * ε := by
  have hI : Integrable (bad.indicator (fun _ : Α => D ^ 2)) μ :=
    (integrable_const _).indicator hbadmeas
  have hp : e ≤ᵐ[μ] fun x => risk + bad.indicator (fun _ : Α => D ^ 2) x := by
    filter_upwards [hgood, hbad] with x hxgood hxbad
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx]
      linarith [hxbad hx]
    simp [*]
  trans ∫ x, risk + bad.indicator (fun _ : Α => D ^ 2) x ∂μ
  · exact integral_mono_ae he ((integrable_const _).add hI) hp
  trans risk + D ^ 2 * μ.real bad
  · rw [integral_add (integrable_const _) hI, integral_indicator hbadmeas,
      integral_const, integral_const]
    simp [Measure.real, mul_comm]
  gcongr

section
/-! Score-to-risk comparison with the manuscript's absolutely continuous
observable means and almost-everywhere score identity. -/

set_option backward.isDefEq.respectTransparency false

section
variable {m score : ℝ → ℝ} {δ r V₀ Vδ : ℝ} (hδ : 0 ≤ δ)
  (hAC : AbsolutelyContinuousOnInterval m 0 δ)
  (hscore : IntervalIntegrable score volume 0 δ)
  (hbound : ∀ᵐ t ∂volume, t ∈ Icc 0 δ → |deriv m t| ≤ r * score t)
include hδ hAC hscore hbound

theorem absolutelyContinuous_path_separation_le
    (hfirst : |m 0 - V₀| ≤ r) (hlast : |m δ - Vδ| ≤ r) :
    |Vδ - V₀| ≤ (2 + ∫ t in (0 : ℝ)..δ, score t) * r := by
  have hchange : |m δ - m 0| ≤ r * ∫ t in (0 : ℝ)..δ, score t := by
    rw [← hAC.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul]
    apply (show ‖∫ t in (0 : ℝ)..δ, deriv m t‖ ≤ _ from
      intervalIntegral.norm_integral_le_of_norm_le hδ ?_ (hscore.const_mul r))
    filter_upwards [hbound] with t ht hmem
    exact ht ⟨hmem.1.le, hmem.2⟩
  grind

end

variable {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {T : Ω → ℝ} {R : ℝ → Ω → ℝ}
  {V : ℝ → ℝ} {δ r risk D ε : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r)
  (hprob : ∀ t ∈ Icc 0 δ, IsProbabilityMeasure (P t))
  (hT : ∀ t ∈ Icc 0 δ, MemLp T 2 (P t))
  (hR : ∀ᵐ t ∂volume, t ∈ Icc 0 δ → MemLp (R t) 2 (P t))
  (hcenter : ∀ᵐ t ∂volume, t ∈ Icc 0 δ → (∫ x, R t x ∂P t) = 0)
  (hAC : AbsolutelyContinuousOnInterval (fun t => ∫ x, T x ∂P t) 0 δ)
  (hderiv : ∀ᵐ t ∂volume, t ∈ Icc 0 δ →
      HasDerivAt (fun u => ∫ x, T x ∂P u) (∫ x, T x * R t x ∂P t) t)
  (hrisk : ∀ t ∈ Icc 0 δ, (∫ x, (T x - V t) ^ 2 ∂P t) ≤ r ^ 2)
  (hscoreInt : IntervalIntegrable
      (fun t => Real.sqrt (∫ x, (R t x) ^ 2 ∂P t)) volume 0 δ)
include hδ hr hprob hT hR hcenter hAC hderiv hrisk hscoreInt

/-- The score and derivative are only required almost everywhere in time. -/
theorem probability_absolutelyContinuous_score_path_separation_le :
    |V δ - V 0| ≤
      (2 + ∫ t in (0 : ℝ)..δ, Real.sqrt (∫ x, (R t x) ^ 2 ∂P t)) * r := by
  apply absolutelyContinuous_path_separation_le hδ hAC hscoreInt
  · filter_upwards [hR, hcenter, hderiv] with t hRt hct hdt ht
    let _ := hprob t ht
    rw [(hdt ht).deriv]
    exact probability_score_bound
      (hT t ht) (hRt ht) hr (hct ht) (hrisk t ht)
  · let _ := hprob 0 ⟨le_rfl, hδ⟩
    exact probability_mean_error_le
      (hT 0 ⟨le_rfl, hδ⟩) hr (hrisk 0 ⟨le_rfl, hδ⟩)
  · let _ := hprob δ ⟨hδ, le_rfl⟩
    exact probability_mean_error_le
      (hT δ ⟨hδ, le_rfl⟩) hr (hrisk δ ⟨hδ, le_rfl⟩)

end

section
/-! Three disjoint blocks of the original sample law, with exact product law. -/

set_option backward.isDefEq.respectTransparency false

section
variable (d a b c : ℕ)

def sampleBlockIndexEquiv :
    ((Fin a ⊕ Fin b) ⊕ Fin c) ≃ Fin (a + b + c) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c))).trans finSumFinEquiv

def sampleBlockSplitEquiv :
    (Fin (a + b + c) → Observation d) ≃ᵐ
      (((Fin a → Observation d) × (Fin b → Observation d)) × (Fin c → Observation d)) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : (Fin a ⊕ Fin b) ⊕ Fin c => Observation d)
    (sampleBlockIndexEquiv a b c).symm).trans
  ((MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Fin a ⊕ Fin b) ⊕ Fin c => Observation d)).trans
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Observation d))
    (MeasurableEquiv.refl (Fin c → Observation d))))

end

theorem sampleBlockSplit_measurePreserving {d : ℕ} {C : ModelConstants d}
    {θ : RegressionParameter d} (hθ : Admissible C θ) (a b c : ℕ) :
    MeasurePreserving (sampleBlockSplitEquiv d a b c) (sampleLaw θ (a + b + c))
      (((sampleLaw θ a).prod (sampleLaw θ b)).prod (sampleLaw θ c)) := by
  let := observationLaw_isProbability C θ hθ
  let := sampleLaw_isProbability C θ hθ c
  exact ((measurePreserving_sumPiEquivProdPi
    (fun _ : Fin a ⊕ Fin b => observationLaw θ)).prod (MeasurePreserving.id (sampleLaw θ c))).comp ((measurePreserving_sumPiEquivProdPi
      (fun _ : (Fin a ⊕ Fin b) ⊕ Fin c => observationLaw θ)).comp
    (measurePreserving_piCongrLeft
      (fun _ : (Fin a ⊕ Fin b) ⊕ Fin c => observationLaw θ) (sampleBlockIndexEquiv a b c).symm))
end

section
/-! Exact sample-law splitting while discarding unused observations. -/

set_option backward.isDefEq.respectTransparency false

section
variable (d m r : ℕ)

def initialSampleSplitEquiv :
    (Fin (m + r) → Observation d) ≃ᵐ ((Fin m → Observation d) × (Fin r → Observation d)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin r => Observation d)
    (finSumFinEquiv : (Fin m ⊕ Fin r) ≃ Fin (m + r)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin r => Observation d))

def initialSampleBlock (z : Fin (m + r) → Observation d) : Fin m → Observation d :=
  (initialSampleSplitEquiv d m r z).1

end

section
variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
  (a b c m r : ℕ)
include hθ in
theorem initialSampleBlock_measurePreserving :
    MeasurePreserving (initialSampleBlock d m r) (sampleLaw θ (m + r)) (sampleLaw θ m) := by
  let := observationLaw_isProbability C θ hθ
  let := sampleLaw_isProbability C θ hθ r
  have hf : MeasurePreserving
      (Prod.fst : ((Fin m → Observation d) × (Fin r → Observation d)) → (Fin m → Observation d))
      ((sampleLaw θ m).prod (sampleLaw θ r)) (sampleLaw θ m) := measurePreserving_fst
  exact hf.comp ((measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin r => observationLaw θ)).comp
    (measurePreserving_piCongrLeft
      (fun _ : Fin m ⊕ Fin r => observationLaw θ)
      (finSumFinEquiv : (Fin m ⊕ Fin r) ≃ Fin (m + r)).symm))

def sampleBlocksWithRemainder (d a b c r : ℕ)
    (z : Fin (a + b + c + r) → Observation d) :
      ((Fin a → Observation d) × (Fin b → Observation d)) × (Fin c → Observation d) :=
  sampleBlockSplitEquiv d a b c (initialSampleBlock d (a + b + c) r z)

include hθ

theorem sampleBlocksWithRemainder_measurePreserving :
    MeasurePreserving (sampleBlocksWithRemainder d a b c r) (sampleLaw θ (a + b + c + r))
      (((sampleLaw θ a).prod (sampleLaw θ b)).prod (sampleLaw θ c)) :=
  (sampleBlockSplit_measurePreserving hθ a b c).comp
    (initialSampleBlock_measurePreserving hθ (a + b + c) r)

end

variable {d a b c r : ℕ} (C : ModelConstants d) (θ : RegressionParameter d)
  (hθ : Admissible C θ)
  {T : (((Fin a → Observation d) × (Fin b → Observation d)) × (Fin c → Observation d)) → ℝ}
  (hmT : Measurable T)

def blockEstimatorWithRemainder : Estimator d (a + b + c + r) :=
  ⟨fun z => T (sampleBlocksWithRemainder d a b c r z),
    hmT.comp ((sampleBlockSplitEquiv d a b c).measurable.comp
      (measurable_fst.comp (initialSampleSplitEquiv d (a + b + c) r).measurable))⟩

include hθ

end

section
/-! Two pilots and one evaluation block from arbitrary original sample sizes. -/

set_option backward.isDefEq.respectTransparency false

section
variable (n : ℕ)

def threeBlockSize : ℕ := n / 3

def threeBlockRemainder : ℕ := n - (threeBlockSize n + threeBlockSize n + threeBlockSize n)

theorem threeBlockTotal :
    n = threeBlockSize n + threeBlockSize n + threeBlockSize n + threeBlockRemainder n := by
  simp only [threeBlockSize, threeBlockRemainder]
  omega

end

section
variable {d n m : ℕ} (h : n = m) (T : Estimator d m) (hn : 6 ≤ n)
include hn

theorem threeBlockSize_two_le : 2 ≤ threeBlockSize n := by
  unfold threeBlockSize
  omega

theorem threeBlockSize_fraction :
    (1 / 4 : ℝ) * n ≤ threeBlockSize n := by
  have hR : (n : ℝ) ≤ 4 * (threeBlockSize n : ℝ) := by exact_mod_cast by unfold threeBlockSize; omega
  linarith

def castEstimator : Estimator d n := h.symm ▸ T

omit hn

theorem castEstimator_risk_eq
    (θ : RegressionParameter d) : meanSquaredRisk (castEstimator h T) θ = meanSquaredRisk T θ := by
  subst m
  rfl

end

variable {d n : ℕ} {C : ModelConstants d} {θ : RegressionParameter d}
  (hθ : Admissible C θ)
  {T : (((Fin (threeBlockSize n) → Observation d) × (Fin (threeBlockSize n) → Observation d)) ×
      (Fin (threeBlockSize n) → Observation d)) → ℝ} (hmT : Measurable T)

def threeBlockEstimator : Estimator d n :=
  castEstimator (threeBlockTotal n)
    (blockEstimatorWithRemainder (r := threeBlockRemainder n) hmT)

include hθ

theorem threeBlockEstimator_risk_eq :
    meanSquaredRisk (threeBlockEstimator hmT) θ =
      ∫⁻ z, ENNReal.ofReal ((T z - θ.variance) ^ 2)
        ∂((sampleLaw θ (threeBlockSize n)).prod (sampleLaw θ (threeBlockSize n))).prod
          (sampleLaw θ (threeBlockSize n)) := by
  rw [threeBlockEstimator, castEstimator_risk_eq]
  unfold meanSquaredRisk blockEstimatorWithRemainder
  exact (sampleBlocksWithRemainder_measurePreserving hθ (threeBlockSize n) (threeBlockSize n) (threeBlockSize n)
    (threeBlockRemainder n)).lintegral_comp
    (((hmT.sub measurable_const).pow_const 2).ennreal_ofReal)
end

section
/-! Integrated risk of the actual floored and clipped ratio statistic.
The denominator mean is used only through its proved scalar lower bound. -/

set_option backward.isDefEq.respectTransparency false

section
variable {Ω : Type*}

def stabilizedRatio (lo hi a : ℝ) (N D : Ω → ℝ) (x : Ω) : ℝ :=
  clip lo hi (N x / max (D x) a)

theorem stabilizedRatio_measurable [MeasurableSpace Ω]
    (lo hi a : ℝ) {N D : Ω → ℝ} (hN : Measurable N) (hD : Measurable D) :
    Measurable (stabilizedRatio lo hi a N D) :=
  (clip_lipschitz lo hi).continuous.measurable.comp
    (hN.div (hD.max measurable_const))

theorem stabilizedRatio_error_memLp [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {lo hi a V : ℝ} {N D : Ω → ℝ}
    (hN : Measurable N) (hD : Measurable D) (hlo : lo ≤ V) (hhi : V ≤ hi) :
    MemLp (fun x => stabilizedRatio lo hi a N D x - V) 2 μ := by
  have hm : Measurable (fun x => stabilizedRatio lo hi a N D x - V) :=
    (stabilizedRatio_measurable lo hi a hN hD).sub measurable_const
  apply MemLp.of_bound hm.aestronglyMeasurable (hi - lo)
  filter_upwards [] with x
  let x' := N x / max (D x) a
  simpa only [Real.norm_eq_abs, stabilizedRatio] using by
      have hc := clip_mem_Icc (x := x') (hlo.trans hhi)
      grind

end

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {lo hi a V ED : ℝ} {N D : Ω → ℝ} (hN : Measurable N) (hD : Measurable D)
  (hS : MemLp (fun x => N x - V * D x) 2 μ) (hD2 : MemLp D 2 μ) (ha : 0 < a)
  (hlo : lo ≤ V) (hhi : V ≤ hi) (hV : 0 ≤ V) (hED : 2 * a ≤ ED)
include hN hD hS hD2 ha hlo hhi hV hED

/-- The reusable Bochner MSE inequality for the actual stabilized ratio. -/
theorem stabilized_ratio_mse_le :
    (∫ x, (stabilizedRatio lo hi a N D x - V) ^ 2 ∂μ) ≤
      (2 / a ^ 2) * ((∫ x, (N x - V * D x) ^ 2 ∂μ) +
        hi ^ 2 * (∫ x, (D x - ED) ^ 2 ∂μ)) := by
  have hDc := hD2.sub (memLp_const ED)
  have hiR : Integrable (fun x => (2 / a ^ 2) *
      ((N x - V * D x) ^ 2 + hi ^ 2 * (D x - ED) ^ 2)) μ :=
    (hS.integrable_sq.add (hDc.integrable_sq.const_mul _)).const_mul _
  have hb := integral_mono (stabilizedRatio_error_memLp μ (a := a) hN hD hlo hhi).integrable_sq hiR
    (fun x => by
      let D := D x
      have hs := pow_le_pow_left₀ (abs_nonneg _)
        (stabilized_ratio_error ha hlo hhi hV hED (N := N x) (D := D)) 2
      rw [sq_abs] at hs
      calc
        _ ≤ _ := hs
        _ = (a⁻¹) ^ 2 * (|N x - V * D| + hi * |D - ED|) ^ 2 := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)
        _ = _ := by grind)
  rw [integral_const_mul,
    integral_add (f := fun x => (N x - V * D x) ^ 2)
      (g := fun x => hi ^ 2 * (D x - ED) ^ 2)
      hS.integrable_sq (hDc.integrable_sq.const_mul _), integral_const_mul] at hb
  order

/-- The same inequality in extended-valued risk, without replacing a
nonintegrable loss by the default Bochner integral. -/
theorem stabilized_ratio_lintegral_mse_le :
    (∫⁻ x, ENNReal.ofReal ((stabilizedRatio lo hi a N D x - V) ^ 2) ∂μ) ≤
      ENNReal.ofReal ((2 / a ^ 2) * ((∫ x, (N x - V * D x) ^ 2 ∂μ) +
        hi ^ 2 * (∫ x, (D x - ED) ^ 2 ∂μ))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (stabilizedRatio_error_memLp μ (a := a) hN hD hlo hhi).integrable_sq
    (Eventually.of_forall (fun x => sq_nonneg _))]
  exact ENNReal.ofReal_mono (stabilized_ratio_mse_le hN hD hS hD2 ha hlo hhi hV hED)
end

section
/-! Risk averaging for independent pilots and evaluation observations.
The loss remains an extended-real integral throughout. -/

set_option backward.isDefEq.respectTransparency false

end

/-! Extended-valued RMS risk agrees with the infimum of supremum L2 errors.
These identities do not assume second-moment finiteness of the estimator.
-/

variable {d : ℕ} (C : ModelConstants d) (n : ℕ)

theorem minimaxRMS_eq_inf_sup_rms :
    minimaxRMS C n = ⨅ T : Estimator d n,
      ⨆ θ : {θ : RegressionParameter d // Admissible C θ},
        meanSquaredRisk T θ.val ^ (1 / 2 : ℝ) := by
  let φ := ENNReal.orderIsoRpow (1 / 2 : ℝ) (by norm_num)
  change φ (⨅ T : Estimator d n, ⨆ θ : {θ // Admissible C θ}, meanSquaredRisk T θ.val) = _
  rw [φ.map_iInf]
  simp_rw [φ.map_iSup]
  rfl

theorem minimaxRMS_eq_inf_sup_eLpNorm :
    minimaxRMS C n = ⨅ T : Estimator d n,
      ⨆ θ : {θ : RegressionParameter d // Admissible C θ},
        eLpNorm (fun z => T.val z - θ.val.variance) 2 (sampleLaw θ.val n) := by
  rw [minimaxRMS_eq_inf_sup_rms]
  have meanSquaredRisk_rpow_eq_eLpNorm (T : Estimator d n) (θ : RegressionParameter d) :
      meanSquaredRisk T θ ^ (1 / 2 : ℝ) =
        eLpNorm (fun z => T.val z - θ.variance) 2 (sampleLaw θ n) := by
    symm
    exact RoughRegime.Applications.eLpNorm_two_eq_squaredIntegral (T.property.sub measurable_const)
  simp_rw [meanSquaredRisk_rpow_eq_eLpNorm]

end NearlyMinimax
