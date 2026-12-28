module

public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Order.Compact
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Topology.DiscreteSubset
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.DOZZAlgebra.FormulaShiftB
public import DOZZ.Brownian.ReflectionExponentBounds
public import Mathlib.Analysis.Meromorphic.Basic
public import DOZZ.Statements.FourPoint.FourPointSExp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Brownian.Reflection.PositiveFinite
import DOZZ.Complex.Basic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.Roots.ChargeGeometry
import DOZZ.GMC.Assembly.AdmissibleGMC
import Mathlib.Topology.MetricSpace.Basic
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Real points lie in every horizontal strip of positive height. -/
theorem ofReal_mem_horizontalStrip {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (x : ℂ) ∈ horizontalStrip h := by
  simp [horizontalStrip, hh]

variable {Ω : Type*} {h γ : ℝ} [MeasurableSpace Ω] {P : Measure Ω} {f : ℂ → ℂ} {μ : ℝ} {g : ℂ → ℂ}
  (hf : MeromorphicOn f (horizontalStrip h)) {γ₀ : ℝ} {R : ℂ → ℂ} (hγ : 0 < γ) (x t : ℝ) {z : ℂ}
  {a α T : ℝ} (hγ₀ : 0 < γ₀) {b : ℝ} (hγ2 : γ < 2) (hz : z ∈ horizontalStrip h) (hμ : 0 < μ)
  (hγ₀2 : γ₀ < 2) {c : ℂ} (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α)

include hz in
/-- Horizontal strips are invariant under real translations. -/
theorem add_ofReal_mem_horizontalStrip :
    z + t ∈ horizontalStrip h := by
  simpa using hz

/-- The real embedding maps punctured neighborhoods into punctured neighborhoods. -/
theorem tendsto_ofReal_nhdsNE :
    Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] x) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp_all

/-- Real translations map punctured neighborhoods into punctured neighborhoods. -/
theorem tendsto_add_const_nhdsNE (t : ℂ) :
    Tendsto (fun w  => w + t) (𝓝[≠] z) (𝓝[≠] (z + t)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    grind

include hz hf

/-- A punctured-germ translation identity transfers to the normal form on the strip. -/
theorem toMeromorphicNFOn_add_eq (hc : c ≠ 0) (hper : f =ᶠ[𝓝[≠] z] fun w => c * f (w + T)) :
    toMeromorphicNFOn f (horizontalStrip h) z =
      c * toMeromorphicNFOn f (horizontalStrip h) (z + T) := by
  set S := horizontalStrip h
  set g := toMeromorphicNFOn f S
  have hzT  := add_ofReal_mem_horizontalStrip T hz
  have hNF  := meromorphicNFOn_toMeromorphicNFOn f S
  have hgerm : g =ᶠ[𝓝[≠] z] fun w => c * g (w + T) := by
    filter_upwards [ hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz , hper,  (tendsto_add_const_nhdsNE  T).eventually (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hzT) ] with w h1 h2 h3
    grind
  exact (((hNF hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds ((meromorphicNFAt_const_smul_iff_meromorphicNFAt hc).2 (meromorphicNFAt_fun_comp_add_const_iff_meromorphicNFAt.2 (hNF hzT)))).1 hgerm).eq_of_nhds

omit hf in
/-- Integer iterates of a pointwise period on the strip. -/
theorem eq_add_int_mul_of_periodic (hg : ∀ z ∈ horizontalStrip h, g z = g (z + T)) (n : ℤ) : g (z + (n : ℂ) * T) = g z := by
  have hnat : ∀ (m : ℕ) (w : ℂ), w ∈ horizontalStrip h → g (w + m * T) = g w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro w hw
      have hmem : w + m * T ∈ horizontalStrip h := by
        simpa using add_ofReal_mem_horizontalStrip (m * T) hw
      rw [← ih w hw, hg _ hmem]
      congr 1
      grind
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hnat m z hz
  · have h1 := hnat m _ (by exact add_ofReal_mem_horizontalStrip (-(m * T)) hz)
    push_cast at h1 ⊢
    rw [neg_add_cancel_right] at h1
    rw [neg_mul, h1]

omit hz

/-- A quasi-period multiplier of a periodic meromorphic function on a strip that is continuous
and positive on a real interval longer than the period equals one. -/
theorem quasiPeriod_multiplier_eq_one (hh : 0 < h) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) {κ : ℂ} (hp₁ : ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] fun w => f (w + T₁)) (hq : ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] fun w => κ * f (w + T₂)) (hab : a + T₁ < b) {E : ℝ → ℝ} (hE : ContinuousOn E (Ioo a b)) (hEpos : ∀ x ∈ Ioo a b, 0 < E x) (hfE : ∀ x ∈ Ioo a b, ∀ᶠ y : ℝ in 𝓝[≠] x, f y =  E y ) :
    κ = 1 := by
  set S := horizontalStrip h with hSdef
  set g := toMeromorphicNFOn f S with hgdef
  have hNF : MeromorphicNFOn g S := meromorphicNFOn_toMeromorphicNFOn f S
  have hmemR : ∀ x : ℝ, (x : ℂ) ∈ S := ofReal_mem_horizontalStrip hh
  -- the normal form is analytic and equal to `E` on the interval
  have hgE : ∀ x ∈ Ioo a b, g (x : ℂ) = (E x : ℂ) := by
    intro x hx
    have hcont : ContinuousAt E x := hE.continuousAt (Ioo_mem_nhds hx.1 hx.2)
    have hgf : ∀ᶠ y : ℝ in 𝓝[≠] x, g (y : ℂ) = f (y : ℂ) :=
      (tendsto_ofReal_nhdsNE x).eventually (hf.toMeromorphicNFOn_eq_self_on_nhdsNE (hmemR x))
    have hgE' : ∀ᶠ y : ℝ in 𝓝[≠] x, g (y : ℂ) = (E y : ℂ) := by
      filter_upwards [hgf, hfE x hx] with y h1 h2
      grind
    exact (show AnalyticAt ℂ g (x : ℂ) ∧ g (x : ℂ) = (E x : ℂ) by
        have hEt  := (((Complex.continuous_ofReal.tendsto _).comp hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' (hgE'.mono fun y hy => hy.symm)
        have han : AnalyticAt ℂ g (x : ℂ) := (hNF (hmemR x)).meromorphicOrderAt_nonneg_iff_analyticAt.1 (by
            by_contra hneg
            have hreal := (tendsto_cobounded_of_meromorphicOrderAt_neg (lt_of_not_ge hneg)).comp (tendsto_ofReal_nhdsNE x)
            rw [← tendsto_norm_atTop_iff_cobounded] at hreal
            exact not_tendsto_atTop_of_tendsto_nhds hEt.norm hreal)
        exact ⟨han, tendsto_nhds_unique (han.continuousAt.tendsto.comp ((tendsto_ofReal_nhdsNE x).mono_right nhdsWithin_le_nhds)) hEt⟩).2
  -- the multiplier is nonzero, since `E` is positive
  have hκ : κ ≠ 0 := by
    intro hκ0
    set x₀ : ℝ := (a + b) / 2
    have hx₀ : x₀ ∈ Ioo a b := ⟨by grind, by grind⟩
    have hzero : ∀ᶠ y : ℝ in 𝓝[≠] x₀, f (y : ℂ) = 0 := by
      filter_upwards [(tendsto_ofReal_nhdsNE x₀).eventually (hq _ (hmemR x₀))] with y hy
      grind
    have hin : ∀ᶠ y : ℝ in 𝓝[≠] x₀, y ∈ Ioo a b :=
      eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)
    obtain ⟨y, hy⟩ := (hzero.and ((hfE x₀ hx₀).and hin)).exists
    obtain ⟨hy1, hy2, hy3⟩ := hy
    have := hEpos y hy3
    rw [hy1] at hy2
    have hE0 : E y = 0 := by exact_mod_cast hy2.symm
    linarith
  -- periodicity and quasi-periodicity of the normal form
  have hper : ∀ z ∈ S, g z = g (z + T₁) := fun z hz => by
    have := toMeromorphicNFOn_add_eq (T := T₁) hf hz one_ne_zero (by grind)
    grind
  have hquasi : ∀ z ∈ S, g z = κ * g (z + T₂) := fun z hz =>
    toMeromorphicNFOn_add_eq hf hz hκ (hq z hz)
  -- every real value of the normal form is a value of `E` on one fundamental interval
  set c₀ : ℝ := (a + b - T₁) / 2 with hc₀def
  have hK : Icc c₀ (c₀ + T₁) ⊆ Ioo a b := fun y hy =>
    ⟨by grind,
     by grind⟩
  have hreal : ∀ x : ℝ, ∃ y ∈ Icc c₀ (c₀ + T₁), g (x : ℂ) = (E y : ℂ) := by
    intro x
    set n : ℤ := ⌊(x - c₀) / T₁⌋ with hndef
    set y : ℝ := x - n * T₁ with hydef
    have hfl := Int.floor_le ((x - c₀) / T₁)
    have hfl' := Int.lt_floor_add_one ((x - c₀) / T₁)
    have hy : y ∈ Icc c₀ (c₀ + T₁) := by
      constructor
      · have : (n : ℝ) * T₁ ≤ x - c₀ := by
          have := mul_le_mul_of_nonneg_right hfl hT₁.le
          rwa [div_mul_cancel₀ _ hT₁.ne'] at this
        simp only [hydef]; linarith
      · have : x - c₀ < ((n : ℝ) + 1) * T₁ := by
          have := mul_lt_mul_of_pos_right hfl' hT₁
          rwa [div_mul_cancel₀ _ hT₁.ne'] at this
        simp only [hydef]; nlinarith
    refine ⟨y, hy, ?_⟩
    have hit := eq_add_int_mul_of_periodic (hmemR y) hper n
    have hxy : (y : ℂ) + (n : ℂ) * T₁ = (x : ℂ) := by simp only [hydef]; push_cast; ring
    grind
  -- bounds of `E` on the fundamental interval
  have hKc : IsCompact (Icc c₀ (c₀ + T₁)) := isCompact_Icc
  have hKne : (Icc c₀ (c₀ + T₁)).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨ymin, hymin, hmin⟩ := hKc.exists_isMinOn hKne (hE.mono hK)
  obtain ⟨ymax, hymax, hmax⟩ := hKc.exists_isMaxOn hKne (hE.mono hK)
  set m := E ymin
  set M := E ymax
  have hm : 0 < m := hEpos ymin (hK hymin)
  have hbounds : ∀ x : ℝ, ∃ e : ℝ, m ≤ e ∧ e ≤ M ∧ g (x : ℂ) = (e : ℂ) := by
    intro x
    obtain ⟨y, hy, he⟩ := hreal x
    exact ⟨E y, hmin hy, hmax hy, he⟩
  have hMpos : 0 < M := lt_of_lt_of_le hm (hmax hymin)
  -- iterate the quasi-period along the real axis
  obtain ⟨e₀, he₀m, he₀M, he₀⟩ := hbounds c₀
  have hiter : ∀ n : ℕ, g (c₀ : ℂ) = κ ^ n * g ((c₀ + n * T₂ : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hq' := hquasi _ (hmemR (c₀ + n * T₂))
      have hpt : ((c₀ + (n : ℝ) * T₂ : ℝ) : ℂ) + (T₂ : ℂ) =
          ((c₀ + ((n + 1 : ℕ) : ℝ) * T₂ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [ih, hq', hpt, pow_succ, mul_assoc]
  obtain ⟨e₁, he₁m, he₁M, he₁⟩ := hbounds (c₀ + ((1 : ℕ) : ℝ) * T₂)
  have hκreal : κ = ((e₀ / e₁ : ℝ) : ℂ) := by
    have h1 := hiter 1
    rw [pow_one, he₀, he₁] at h1
    have he₁0 : (e₁ : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hm he₁m).ne'
    push_cast
    rw [eq_div_iff he₁0, h1]
  set r : ℝ := e₀ / e₁ with hrdef
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hpow : ∀ n : ℕ, m / M ≤ r ^ n ∧ r ^ n ≤ M / m := by
    intro n
    obtain ⟨eₙ, heₙm, heₙM, heₙ⟩ := hbounds (c₀ + n * T₂)
    have h := hiter n
    rw [he₀, heₙ, hκreal, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h
    have h' : e₀ = r ^ n * eₙ := by exact_mod_cast h
    have heₙpos : 0 < eₙ := lt_of_lt_of_le hm heₙm
    have hrn : r ^ n = e₀ / eₙ := by rw [h']; field_simp
    rw [hrn]
    constructor
    · rw [div_le_div_iff₀ hMpos heₙpos]; nlinarith
    · rw [div_le_div_iff₀ heₙpos hm]; nlinarith
  have hr1 : r = 1 := by
    rcases lt_trichotomy r 1 with hlt | heq | hgt
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hlt
      have hev :=  ht.eventually (gt_mem_nhds (div_pos hm hMpos)) 
      obtain ⟨n, hn⟩ := hev.exists
      exact absurd (hpow n).1 (not_le.mpr hn)
    · exact heq
    · have ht := tendsto_pow_atTop_atTop_of_one_lt hgt
      obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop (M / m))).exists
      exact absurd (hpow n).2 (not_le.mpr hn)
  simp [hκreal, hr1]

omit hf

/-- A codiscrete property holds on a punctured neighborhood of every point. -/
theorem eventually_nhdsNE_of_eventually_codiscrete {P : ℂ → Prop} (h : ∀ᶠ w in Filter.codiscrete ℂ, P w) : ∀ᶠ w in 𝓝[≠] z, P w :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.1 h z

/-- Codiscrete properties are invariant under translation. -/
theorem eventually_codiscrete_comp_add {P : ℂ → Prop}
    (h : ∀ᶠ w in Filter.codiscrete ℂ, P w) (T : ℂ) :
    ∀ᶠ w in Filter.codiscrete ℂ, P (w + T) :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.2 fun x =>
    (tendsto_add_const_nhdsNE  T).eventually (eventually_nhdsNE_of_eventually_codiscrete  h)

/-- Identity principle on a preconnected set: a punctured-germ equality of two meromorphic
functions at one point propagates to every point. -/
theorem eventuallyEq_nhdsNE_of_isPreconnected {U : Set ℂ} (hU : IsPreconnected U) (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) {x₀ : ℂ} (hx₀ : x₀ ∈ U) (h : f =ᶠ[𝓝[≠] x₀] g) : ∀ z ∈ U, f =ᶠ[𝓝[≠] z] g := by
  intro z hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 ((hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU hx₀ hz (by
                                                     rw [meromorphicOrderAt_eq_top_iff]
                                                     filter_upwards [h] with w hw
                                                     simp [hw]))] with w hw
  simpa [sub_eq_zero] using hw

/-- Meromorphic functions agreeing at every point of a real interval are germ-equal at each of
its points. -/
theorem eventuallyEq_nhdsNE_of_eq_on_Ioo (hx : x ∈ Set.Ioo a b) (hf : MeromorphicAt f x) (hg : MeromorphicAt g x) (h : ∀ y ∈ Set.Ioo a b, f y = g y) : f =ᶠ[𝓝[≠] (x : ℂ)] g := by
  rw [← hf.frequently_eq_iff_eventuallyEq hg]
  exact (Filter.frequently_map.2 (by
      refine Eventually.frequently ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hy using h y hy)).filter_mono (tendsto_ofReal_nhdsNE x)

/-- The quotient of two functions obeying dual shift laws with multipliers `c₁`, `c₂` is
quasi-periodic with multiplier `c₁ / c₂`. -/
theorem div_eq_mul_div_comp_add_of_shift {RD D : ℂ → ℂ} {c₁ c₂ T : ℂ} (hc₂ : c₂ ≠ 0) (hR : ∀ᶠ w in Filter.codiscrete ℂ, R w = -c₁ * R (w + T) / D w) (hRD : ∀ᶠ w in Filter.codiscrete ℂ, RD w = -c₂ * RD (w + T) / D w) (hD : ∀ᶠ w in Filter.codiscrete ℂ, D w ≠ 0) :
    ∀ᶠ w in Filter.codiscrete ℂ, R w / RD w = c₁ / c₂ * (R (w + T) / RD (w + T)) := by
  filter_upwards [hR, hRD, hD] with w h1 h2 h3
  grind

/-- `lFun` does not vanish off the integers. -/
theorem lFun_ne_zero_of_forall_ne_int {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : lFun x ≠ 0 := div_ne_zero (by
                                                                                  refine Complex.Gamma_ne_zero fun m h => hx (-m) ?_
                                                                                  simpa using h) (by
                                                                                  refine Complex.Gamma_ne_zero fun m h => hx (1 + m) ?_
                                                                                  push_cast
                                                                                  grind)

/-- The complex Gamma function is meromorphic at every point. -/
theorem meromorphicAt_complexGamma : MeromorphicAt Complex.Gamma z := by
  simpa [Pi.inv_def] using (Complex.differentiable_one_div_Gamma.analyticAt z).meromorphicAt.inv

include hγ hγ2 hμ in
/-- The DOZZ reflection coefficient is meromorphic on the whole plane. -/
theorem meromorphicOn_reflectionDOZZ :
    MeromorphicOn (reflectionDOZZ γ μ) Set.univ := by
  intro z _
  have hG : ∀ w : _, AnalyticAt ℂ w z → MeromorphicAt (fun α => Complex.Gamma _) z :=
    fun w => (meromorphicAt_complexGamma ).comp_analyticAt
  exact (((analyticAt_const.cpow (by fun_prop) (Complex.ofReal_mem_slitPlane.2 (dozzBase_pos hγ hγ2 hμ))).meromorphicAt.fun_neg).fun_mul ((hG _ (by fun_prop)).fun_div (hG _ (by fun_prop)))).fun_mul
    ((hG _ (by fun_prop)).fun_div (hG _ (by fun_prop)))

/-- The explicit ratio `R(α)/R^DOZZ(α)`, with the unit-volume moment `Rbar`. -/
def reflectionDOZZRatio (γ μ α Rbar : ℝ) : ℝ :=
  -(μ ^ reflectionExponent γ α) * reflectionExponent γ α * Rbar *
      Real.Gamma (reflectionExponent γ α) * Real.Gamma (γ * (Q γ - α) / 2) /
    (dozzBase γ μ ^ reflectionExponent γ α * Real.Gamma (-(γ * (Q γ - α) / 2)))

include hγ hγ2 hμ in
/-- At real charges the DOZZ coefficient is the real number given by real Gamma values. -/
theorem reflectionDOZZ_ofReal :
    reflectionDOZZ γ μ α =
      (- dozzBase γ μ ^ reflectionExponent γ α  *
        (Real.Gamma (-(γ * (Q γ - α) / 2)) / Real.Gamma (γ * (Q γ - α) / 2)) *
        (Real.Gamma (-reflectionExponent γ α) / Real.Gamma (reflectionExponent γ α)) : ℝ) := by
  unfold reflectionDOZZ
  rw [show  2 * ((Q γ : ℝ) - α) / γ  =
      ((reflectionExponent γ α : ℝ) : ℂ) by simp [reflectionExponent], show  γ * ((Q γ : ℝ) - α) / 2  = ((γ * (Q γ - α) / 2 : ℝ) : ℂ) by simp, ← Complex.ofReal_neg, ← Complex.ofReal_neg, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_cpow (dozzBase_pos hγ hγ2 hμ).le]
  simp

include hγ hα in
/-- On the physical charge interval the Gamma argument `γ (Q - α) / 2` lies in `(0, 1)`. -/
theorem reflectionGammaArg_mem_Ioo :
    0 < γ * (Q γ - α) / 2 ∧ γ * (Q γ - α) / 2 < 1 := by
  have hν  := sub_pos.mpr hα.2
  have hsub : Q γ - α < 2 / γ := by
    dsimp [Q]
    linarith
  refine ⟨by positivity, ?_⟩
  have hmul  := mul_lt_mul_of_pos_left hsub hγ
  grind

/-- `Γ(-t) < 0` for `0 < t < 1`, from the recursion `Γ(1 - t) = (-t) Γ(-t)`. -/
theorem realGamma_neg_neg_of_pos_lt_one (h0 : 0 < t) (h1 : t < 1) :
    Real.Gamma (-t) < 0 := by
  have hrec  :=
    Real.Gamma_add_one (neg_ne_zero.mpr h0.ne')
  have hpos : 0 < Real.Gamma (-t + 1) := Real.Gamma_pos_of_pos (by linarith)
  nlinarith

include hPole in
/-- Off the Gamma poles, `Γ(-p_α)` does not vanish for the positive reflection exponent. -/
theorem realGamma_neg_reflectionExponent_ne_zero (hp : 0 < reflectionExponent γ α) :
    Real.Gamma (-reflectionExponent γ α) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro m hm
  rcases m with _ | n
  · grind
  · apply hPole <;> linarith

/-- `Real.Gamma` composed with a map that is continuous on a set avoiding the Gamma poles is
continuous on that set. -/
theorem continuousOn_realGamma_comp {S : Set ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g S)
    (hpole : ∀ α ∈ S, ∀ m : ℕ, g α ≠ -m) :
    ContinuousOn (fun α => Real.Gamma (g α)) S := fun α hα =>
  (Real.differentiableAt_Gamma (hpole α hα)).continuousAt.comp_continuousWithinAt (hg α hα)

include hγ

include hγ2 hμ in
/-- The explicit ratio is continuous along a continuous moment on the physical interval. -/
theorem continuousOn_reflectionDOZZRatio {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioo (γ / 2) (Q γ))) :
    ContinuousOn (fun α => reflectionDOZZRatio γ μ α (f α)) (Set.Ioo (γ / 2) (Q γ)) := by
  have hb := dozzBase_pos hγ hγ2 hμ
  have hp : Continuous (reflectionExponent γ) := by
    unfold reflectionExponent
    fun_prop
  have ht : Continuous (fun α  => γ * (Q γ - α) / 2) := by fun_prop
  have hrpow : ∀ c : ℝ, 0 < c → Continuous _ :=
    fun c hc => continuous_const.rpow hp fun _ => Or.inl hc.ne'
  have hmem : ∀ α ∈ Set.Ioo _ _,
      _ :=
    fun α => reflectionGammaArg_mem_Ioo hγ
  have hGp : ContinuousOn (fun α  => Real.Gamma (reflectionExponent γ α))
      (Set.Ioo (γ / 2) (Q γ)) := by
    refine continuousOn_realGamma_comp hp.continuousOn fun α hα m => ?_
    have hpos := (reflectionExponent_in_subcritical_range hγ hα).2.1
    grind
  have hGt : ContinuousOn (fun α  => Real.Gamma (γ * (Q γ - α) / 2))
      (Set.Ioo (γ / 2) (Q γ)) := by
    refine continuousOn_realGamma_comp ht.continuousOn fun α hα m => ?_
    grind
  have hGn : ContinuousOn (fun α  => Real.Gamma (-(γ * (Q γ - α) / 2)))
      (Set.Ioo (γ / 2) (Q γ)) := by
    refine continuousOn_realGamma_comp ht.neg.continuousOn fun α hα m hm => ?_
    have hzero := Real.Gamma_neg_nat_eq_zero m
    rw [← hm] at hzero
    exact (realGamma_neg_neg_of_pos_lt_one _ (hmem α hα).1 (hmem α hα).2).ne hzero
  refine ContinuousOn.div ?_ (((hrpow _ hb).continuousOn).mul hGn) ?_
  · fun_prop
  · intro α hα
    exact mul_ne_zero (by positivity)
      (realGamma_neg_neg_of_pos_lt_one _ (hmem α hα).1 (hmem α hα).2).ne

/-- Every real punctured neighborhood of a charge is free of reflection poles. -/
theorem reflectionPoleFree_eventually_nhdsNE :
    ∀ᶠ y  in 𝓝[≠] x, ReflectionPoleFree γ y := by
  have hnear : ∀ᶠ y  in 𝓝[≠] x,
      |reflectionExponent γ y - reflectionExponent γ x| < 1 / 2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h := ((show Continuous (reflectionExponent γ) by
        unfold reflectionExponent
        fun_prop).tendsto x).eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
    assumption
  by_cases hbad : ∃ y₀ , y₀ ≠ x ∧
      |reflectionExponent γ y₀ - reflectionExponent γ x| < 1 / 2 ∧ ¬ ReflectionPoleFree γ y₀
  · obtain ⟨y₀, hy₀x, hy₀near, hy₀pole⟩ := hbad
    filter_upwards [hnear,  eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hy₀x.symm) ] with y hy hyy₀
    intro n hn
    unfold ReflectionPoleFree at hy₀pole
    push Not at hy₀pole
    obtain ⟨n₀, hn₀⟩ := hy₀pole
    have hclose : |((n + 1 : ℕ) : ℝ) - ((n₀ + 1 : ℕ) : ℝ)| < 1 := by
      grind
    have hnn : n = n₀ := by
      have h' : |((n : ℤ) : ℝ) - ((n₀ : ℤ) : ℝ)| < 1 := by
        simp_all
      have h'' : |n - (n₀ : ℤ)| < 1 := by exact_mod_cast h'
      grind
    subst hnn
    exact hyy₀ ((show Function.Injective _ by
        intro x y h
        simp only [reflectionExponent] at h
        grind) (hn.trans hn₀.symm))
  · push Not at hbad
    filter_upwards [hnear, self_mem_nhdsWithin] with y hy hyx
    grind

include hγ2

include hμ hα hPole in
/-- Off the poles, the DOZZ coefficient is continuous along real charges. -/
theorem continuousAt_reflectionDOZZ_ofReal :
    ContinuousAt (fun y : ℝ => reflectionDOZZ γ μ y) α := by
  rw [funext fun y => reflectionDOZZ_ofReal (α := y) hγ hγ2 hμ]
  apply Complex.continuous_ofReal.continuousAt.comp
  have hp : ContinuousAt (reflectionExponent γ) α := by
    unfold reflectionExponent
    fun_prop
  have ht : ContinuousAt (fun y  => γ * (Q γ - y) / 2) α := by fun_prop
  have hpos := (reflectionExponent_in_subcritical_range hγ hα).2.1
  have htα := reflectionGammaArg_mem_Ioo hγ hα
  have hbase  := dozzBase_pos hγ hγ2 hμ
  have hG1 : ContinuousAt (fun y  => Real.Gamma (-(γ * (Q γ - y) / 2))) α := by
    have hs (m : ℕ) : -(γ * (Q γ - α) / 2) ≠ -m := by
      intro hm
      have hm' : γ * (Q γ - α) / 2 = m := by linarith
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · simp_all
      simp_all
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt (by fun_prop)
  have hG2 : ContinuousAt (fun y  => Real.Gamma (γ * (Q γ - y) / 2)) α := by
    have hs : ∀ m : ℕ, γ * (Q γ - α) / 2 ≠ -m := by
      grind
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt ht
  have hG3 : ContinuousAt (fun y  => Real.Gamma (-reflectionExponent γ y)) α := by
    have hs (m : ℕ) : -(reflectionExponent γ α) ≠ -m := by
      intro hm
      have hpm : reflectionExponent γ α = m := by linarith
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · simp_all
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm0
        apply hPole <;> assumption
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt (by fun_prop)
  have hG4 : ContinuousAt (fun y  => Real.Gamma (reflectionExponent γ y)) α := by
    have hs : ∀ m : ℕ, reflectionExponent γ α ≠ -m := by
      grind
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt hp
  have hpowb  :=
    (Real.continuousAt_const_rpow hbase.ne').comp hp
  have hne2  := (Real.Gamma_pos_of_pos htα.1).ne'
  have hne4  := (Real.Gamma_pos_of_pos hpos).ne'
  fun_prop

/-- The physical reflection interval is longer than the first period: `γ/2 + γ/2 < Q γ`. -/
theorem half_add_half_lt_Q : γ / 2 + γ / 2 < Q γ := by
  unfold Q
  gcongr

omit hγ hγ2

/-- The first-shift denominator, in the form of the DOZZ shift. -/
def reflectionFirstShiftDenom (γ : ℝ) (w : ℂ) : ℂ :=
  lFun (-(γ ^ 2 / 4)) * lFun (γ * w / 2 - γ ^ 2 / 4) * lFun (2 + γ ^ 2 / 2 - γ * w / 2)

/-- The dual-shift denominator, in the form of the DOZZ dual shift. -/
def reflectionDualShiftDenom (γ : ℝ) (w : ℂ) : ℂ :=
  lFun (-((4 / γ ^ 2 : ℝ) : ℂ)) * lFun (2 * w / γ) * lFun (2 + (4 / γ ^ 2 : ℝ) - 2 * w / γ)

/-- The multiplier of the DOZZ dual shift. -/
def reflectionDOZZDualConst (γ μ : ℝ) : ℂ :=
  ((dozzBase γ μ : ℝ) : ℂ) ^ ((4 / γ ^ 2 : ℝ) : ℂ) / lFun ((4 / γ ^ 2 : ℝ) : ℂ)

include hγ

/-- The dual-shift denominator vanishes only on a codiscrete exceptional set, when `4/γ²` is not
an integer. -/
theorem reflectionDualShiftDenom_ne_zero (hγk : ∀ n : ℤ, 4 / γ ^ 2 ≠ n) :
    ∀ᶠ w in Filter.codiscrete ℂ, reflectionDualShiftDenom γ w ≠ 0 := by
  have h0 : lFun (-((4 / γ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    refine lFun_ne_zero_of_forall_ne_int fun n hn => hγk (-n) ?_
    have hn' : -(4 / γ ^ 2) = (n : ℝ) := by exact_mod_cast hn
    grind
  filter_upwards [ eventually_affine_lFun_ne_zero (c := 2 / (γ : ℂ)) (d := 0)
          (div_ne_zero two_ne_zero (by exact_mod_cast hγ.ne')) ,  eventually_affine_lFun_ne_zero (c := -(2 / (γ : ℂ)))
              (d := 2 + ((4 / γ ^ 2 : ℝ) : ℂ)) (neg_ne_zero.mpr (div_ne_zero two_ne_zero (by exact_mod_cast hγ.ne'))) ] with w hw1 hw2
  unfold reflectionDualShiftDenom
  grind

include hγ2 hμ

/-- The DOZZ dual multiplier is nonzero when `4/γ²` is not an integer. -/
theorem reflectionDOZZDualConst_ne_zero (hγk : ∀ n : ℤ, 4 / γ ^ 2 ≠ n) : reflectionDOZZDualConst γ μ ≠ 0 := by
  have hbase :  dozzBase γ μ  ≠ 0 := by
    exact_mod_cast (dozzBase_pos hγ hγ2 hμ).ne'
  refine div_ne_zero ?_ (lFun_ne_zero_of_forall_ne_int fun n hn => hγk n (by exact_mod_cast hn))
  simp_all

omit hγ hγ2 hμ in
/-- Irrationality of `γ²` excludes integer values of `4/γ²`. -/
theorem four_div_sq_ne_int_of_irrational {γ : ℝ} (hγirr : Irrational (γ ^ 2)) (n : ℤ) :
    4 / γ ^ 2 ≠ n := by
  intro h
  have hγ1 : γ ≠ 0 := fun h0 => hγirr.ne_zero (by grind)
  have hmul : γ ^ 2 * n = 4 := by
    grind
  have hn0 : (n : ℝ) ≠ 0 := by
    grind
  simp_all

/-- The quotient by the DOZZ coefficient of a solution of the first shift equation is
`γ/2`-periodic as a germ at every point. -/
theorem reflectionQuotient_period (hshift : ∀ᶠ z in codiscrete ℂ,
      R (z - γ / 2) =
        -(μ * Real.pi) * R z /
          (lFun (- γ ^ 2  / 4) *
            lFun (γ * z / 2 - γ ^ 2 / 4) *
            lFun (2 + γ ^ 2 / 2 - γ * z / 2))) :
    (fun w => R (w + (γ / 2 : ℝ)) / reflectionDOZZ γ μ (w + (γ / 2 : ℝ))) =ᶠ[𝓝[≠] z]
      fun w => R w / reflectionDOZZ γ μ w := by
  have hR : ∀ᶠ w in Filter.codiscrete ℂ,
      R (w - γ / 2) = -(μ * Real.pi) * R w / reflectionFirstShiftDenom γ w := by
    filter_upwards [hshift] with w hw
    simp_all [reflectionFirstShiftDenom, neg_div]
  have hRD : ∀ᶠ w in Filter.codiscrete ℂ,
      reflectionDOZZ γ μ (w - γ / 2) =
        -(μ * Real.pi) * reflectionDOZZ γ μ w / reflectionFirstShiftDenom γ w := by
    filter_upwards [ show ∀ᶠ α in codiscrete ℂ, reflectionDOZZ γ μ (α - γ / 2) = -(μ * Real.pi) * reflectionDOZZ γ μ α / (lFun (-(γ ^ 2 / 4)) * lFun (γ * α / 2 - γ ^ 2 / 4) * lFun (2 + γ ^ 2 / 2 - γ * α / 2)) by
        have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
        have hqRpos : 0 < γ ^ 2 / 4 := by positivity
        have hqRlt : γ ^ 2 / 4 < 1 := by
          linarith only [pow_lt_pow_left₀ hγ2 hγ.le two_ne_zero]
        let qR  := γ ^ 2 / 4
        let q  := (γ : ℂ) ^ 2 / 4
        let b  := (γ : ℂ) / 2
        let c  := 2 / (γ : ℂ)
        let Qc  := (Q γ : ℂ)
        have hqCast : (qR : ℂ) = q := by
          simp [q, qR]
        have hΓ1q : Complex.Gamma (1 + q) ≠ 0 := by
          apply Complex.Gamma_ne_zero_of_re_pos
          rw [Complex.add_re, Complex.one_re, ← hqCast]
          positivity
        have hΓnegq : Complex.Gamma (-q) ≠ 0 := by
          rw [← hqCast, show (qR : ℂ) = (γ : ℂ) ^ 2 / 4 by assumption]
          apply Complex.Gamma_ne_zero
          intro n hn
          have hq : γ ^ 2 / 4 = n := by
            have hreal : - (γ ^ 2 / 4) = -n := by exact_mod_cast hn
            grind
          simp_all
        have hqne : q ≠ 0 := by
          grind
        have hLneg : lFun (-q) ≠ 0 := by
          unfold lFun
          grind
        have hLprod := lFun_mul_neg hqne (by
            rw [← hqCast, Complex.Gamma_ofReal]
            exact_mod_cast (Real.Gamma_pos_of_pos (by assumption)).ne') hΓnegq
        have hLreal := lFun_gammaSq_real (γ := γ)
        have hLpos : 0 < (lFun q).re := by
          rw [hLreal, Complex.ofReal_re]
          positivity
        have hbase : 0 < dozzBase γ μ := by
          rw [dozzBase]
          positivity
        let B : ℂ := (dozzBase γ μ : ℝ)
        let C : ℂ := (μ * Real.pi : ℝ)
        have hbaseEq : B = C * lFun q := by
          change ((Real.pi * μ * (lFun q).re : ℝ) : ℂ) = _
          rw [hLreal]
          simp only [Complex.ofReal_re]
          change ((Real.pi * μ *
            (Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4)) : ℝ) : ℂ) =
            ((μ * Real.pi : ℝ) : ℂ) *
              ((Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) : ℂ)
          push_cast
          ring
        have hcoeff : B * q ^ 2 = -C / lFun (-q) := by
          grind
        have hb : b ≠ 0 := by
          grind
        have hc : c ≠ 0 := by
          grind
        have hT := eventually_Gamma_Qsub_affine (Q := Qc) (c := b) (d := 0) hb
        have hNegT := eventually_Gamma_Qsub_affine (Q := Qc) (c := -b) (d := 0)
          (neg_ne_zero.mpr hb)
        have hTq := eventually_Gamma_Qsub_affine (Q := Qc) (c := b) (d := q) hb
        have hNegTq := eventually_Gamma_Qsub_affine (Q := Qc) (c := -b) (d := -q)
          (neg_ne_zero.mpr hb)
        have hP := eventually_Gamma_Qsub_affine (Q := Qc) (c := c) (d := 0) hc
        have hP1 := eventually_Gamma_Qsub_affine (Q := Qc) (c := c) (d := 1) hc
        have hNegP1 := eventually_Gamma_Qsub_affine (Q := Qc) (c := -c) (d := -1)
          (neg_ne_zero.mpr hc)
        have hOneSubT := eventually_Gamma_Qsub_affine (Q := Qc) (c := -b) (d := 1)
          (neg_ne_zero.mpr hb)
        have hOnePlusTq := eventually_Gamma_Qsub_affine (Q := Qc) (c := b) (d := 1 + q) hb
        filter_upwards [hT, hNegT, hTq, hNegTq, hP, hP1, hNegP1, hOneSubT, hOnePlusTq]
            with α hT hNegT hTq hNegTq hP hP1 hNegP1 hOneSubT hOnePlusTq
        let A  := Qc - α
        let t  := b * A
        let p  := c * A
        have hΓtq : Complex.Gamma (t + q) ≠ 0 := by assumption
        have hΓp1 : Complex.Gamma (p + 1) ≠ 0 := by assumption
        have hΓnegP1 : Complex.Gamma (-p - 1) ≠ 0 := by
          grind
        have hΓ1subT : Complex.Gamma (1 - t) ≠ 0 := by
          grind
        have hΓ1plusTq : Complex.Gamma (1 + t + q) ≠ 0 := by
          grind
        have hL1 : lFun (1 - t) ≠ 0 := by
          unfold lFun
          grind
        have hL2 : lFun (1 + t + q) ≠ 0 := by
          unfold lFun
          grind
        have hExp : 2 * A / γ = p := by
          ring
        have hTarg : γ * A / 2 = t := by
          ring
        have hExpShift : 2 * (Qc - (α - b)) / γ = p + 1 := by
          grind
        have hTargShift : γ * (Qc - (α - b)) / 2 = t + q := by
          ring
        have htFormula : t = 1 + q - γ * α / 2 := by
          dsimp [t, b, A, Qc, q]
          rw [show (Q γ : ℂ) = 2 / (γ : ℂ) + (γ : ℂ) / 2 by simp [Q]]
          grind
        let Gshift  := Complex.Gamma (-t - q) / Complex.Gamma (t + q) *
          (Complex.Gamma (-p - 1) / Complex.Gamma (p + 1))
        let Gold  := Complex.Gamma (-t) / Complex.Gamma t *
          (Complex.Gamma (-p) / Complex.Gamma p)
        have hratio := gamma_ratio_shift_b (by grind) (by grind) (by grind) hΓtq (by grind) (by grind) hΓp1 hΓnegP1
        have hfinal :
            reflectionDOZZ γ μ (α - γ / 2) =
              -C * reflectionDOZZ γ μ α /
                (lFun (-q) * lFun (1 - t) * lFun (1 + t + q)) := by
          apply (eq_div_iff (by positivity)).2
          rw [show reflectionDOZZ γ μ (α - γ / 2) = -B ^ (p + 1) * Gshift by
              simp only [reflectionDOZZ, show 2 * ( Q γ  - (α - γ / 2)) / γ = p + 1 by assumption, show γ * ( Q γ  - (α - γ / 2)) / 2 = t + q by assumption, show -(t + q) = -t - q by ring, show -(p + 1) = -p - 1 by ring, Gshift, B]
              ring, show reflectionDOZZ γ μ α = -B ^ p * Gold by
              simp only [reflectionDOZZ, show 2 * ( Q γ  - α) / γ = p by assumption, show γ * ( Q γ  - α) / 2 = t by assumption, Gold, B]
              ring, show B ^ (p + 1) = B * B ^ p by
              rw [Complex.cpow_add p 1 (by
                  dsimp [B]
                  exact_mod_cast hbase.ne')]
              simp only [Complex.cpow_one]
              ring]
          grind
        simpa [q, C, show γ * α / 2 - q = 1 - t by grind, show 2 + γ ^ 2 / 2 - γ * α / 2 = 1 + t + q by grind, Complex.ofReal_mul] using hfinal ] with w hw
    assumption
  have hcast :  (γ / 2 : ℝ)  = (γ : ℂ) / 2 := by simp
  filter_upwards [eventually_nhdsNE_of_eventually_codiscrete (z := z) (eventually_codiscrete_comp_add (show ∀ᶠ w in Filter.codiscrete ℂ, R (w -  ↑γ / 2 ) / (reflectionDOZZ γ μ) (w -  ↑γ / 2 ) = R w / (reflectionDOZZ γ μ) w by
      have hK := (neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hμ.ne') (by simp)) : -(μ * Real.pi : ℂ) ≠ 0)
      have hD :=  show ∀ᶠ w in Filter.codiscrete ℂ, reflectionFirstShiftDenom γ w ≠ 0 by
          have hq : 0 < γ ^ 2 / 4 := by positivity
          have hq1 : γ ^ 2 / 4 < 1 := by nlinarith
          have h0 : lFun (-((γ : ℂ) ^ 2 / 4)) ≠ 0 := by
            refine lFun_ne_zero_of_forall_ne_int fun n hn => ?_
            have hn' : -(γ ^ 2 / 4) = (n : ℝ) := by exact_mod_cast hn
            rcases lt_trichotomy n 0 with hlt | heq | hgt
            · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              grind
            · simp_all
            · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
              grind
          filter_upwards [ eventually_affine_lFun_ne_zero (c := (γ : ℂ) / 2) (d := -((γ : ℂ) ^ 2 / 4))
                  (div_ne_zero (by exact_mod_cast hγ.ne') two_ne_zero) ,  eventually_affine_lFun_ne_zero (c := -((γ : ℂ) / 2)) (d := 2 + (γ : ℂ) ^ 2 / 2)
                      (neg_ne_zero.mpr (div_ne_zero (by exact_mod_cast hγ.ne') two_ne_zero)) ] with w hw1 hw2
          unfold reflectionFirstShiftDenom
          grind 
      filter_upwards [hR, hRD, hD] with w h1 h2 h3
      grind) (γ / 2))] with w hw
  grind

include hα hPole in
/-- **`R = R^DOZZ` at irrational `γ²`**, from the two reflection shift equations
(`DOZZ.reflectionR_first_shift_meromorphic`, `DOZZ.reflectionR_dual_shift_unknown_constant`) for
interpolants of the probabilistic coefficient along one witness family, continuity of `R̄` along
that family, and the endpoint limit `R → -1`. -/
theorem reflectionR_eq_reflectionDOZZ_of_shifts (hγirr : Irrational (γ ^ 2)) {B : ℝ → Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hData : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {R₁ R₂ : ℂ → ℂ} (hR₁ : MeromorphicOn R₁ {z | |z.im| < h₁}) (hR₂ : MeromorphicOn R₂ {z | |z.im| < h₂}) (hR₁α : ∀ α , γ / 2 < α → α < Q γ → R₁ α = (reflectionR P γ μ α (B α) Z)) (hR₂α : ∀ α , γ / 2 < α → α < Q γ → R₂ α = (reflectionR P γ μ α (B α) Z)) (hshift₁ : ∀ᶠ z in codiscrete ℂ,
      R₁ (z - γ / 2) =
        -(μ * Real.pi) * R₁ z /
          (lFun (-(γ ^ 2) / 4) *
            lFun (γ * z / 2 - γ ^ 2 / 4) *
            lFun (2 + γ ^ 2 / 2 - γ * z / 2))) (hshift₂ : ∀ᶠ z in codiscrete ℂ,
      R₂ z = -c * R₂ (z + 2 / γ) /
        (lFun (-4 / γ ^ 2) * lFun (2 * z / γ) *
          lFun (2 + 4 / γ ^ 2 - 2 * z / γ))) (hBar : ContinuousOn (fun α => reflectionBarR P γ α (B α) Z) (Ioo (γ / 2) (Q γ))) (hEnd : Tendsto (fun α => reflectionR P γ μ α (B α) Z) (𝓝[<] (Q γ)) (𝓝 (-1))) :
    (reflectionR P γ μ α (B α) Z) = reflectionDOZZ γ μ α := by
  have hQ : γ / 2 < Q γ := by grind
  have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
  have hsub₁ : horizontalStrip (min h₁ h₂) ⊆ {z : ℂ | |z.im| < h₁} := fun z hz => by
    simp_all [horizontalStrip]
  set RD := reflectionDOZZ γ μ with hRD_def
  set F : ℂ → ℂ := fun w => R₁ w / RD w with hF_def
  have hFm : MeromorphicOn F (horizontalStrip (min h₁ h₂)) :=
    (hR₁.mono_set hsub₁).div ((meromorphicOn_reflectionDOZZ hγ hγ2 hμ).mono_set
      (subset_univ _))
  -- the two interpolants share their punctured germs on the common strip
  have hR₁₂ : ∀ z ∈ horizontalStrip (min h₁ h₂), R₁ =ᶠ[𝓝[≠] z] R₂ :=
    by
      have hsub₁ : horizontalStrip (min h₁ h₂) ⊆ horizontalStrip h₁ := fun z hz => by
        simp only [horizontalStrip, mem_ofPred_eq] at hz ⊢
        grind
      have hsub₂ : horizontalStrip (min h₁ h₂) ⊆ horizontalStrip h₂ := fun z hz => by
        simp only [horizontalStrip, mem_ofPred_eq] at hz ⊢
        grind
      have hmem : ((((γ / 2) + (Q γ)) / 2 : ℝ) : ℂ) ∈ horizontalStrip (min h₁ h₂) :=
        ofReal_mem_horizontalStrip (by positivity) _
      exact eventuallyEq_nhdsNE_of_isPreconnected (convex_horizontalStrip _).isPreconnected
        (hR₁.mono_set hsub₁) (hR₂.mono_set hsub₂) hmem (eventuallyEq_nhdsNE_of_eq_on_Ioo _ ⟨by linarith, by linarith⟩ (hR₁ _ (hsub₁ hmem)) (hR₂ _ (hsub₂ hmem)) (fun y hy => (hR₁α y hy.1 hy.2).trans (hR₂α y hy.1 hy.2).symm))
  -- first period `γ/2`
  have hp₁ : ∀ z ∈ horizontalStrip (min h₁ h₂),
      (fun w => F (w + ((γ / 2 : ℝ) : ℂ))) =ᶠ[𝓝[≠] z] F :=
    fun z _ => reflectionQuotient_period hγ hγ2 hμ hshift₁
  -- dual quasi-period `2/γ`
  have hdual : ∀ᶠ w in codiscrete ℂ, R₂ w / reflectionDOZZ γ μ w = c / reflectionDOZZDualConst γ μ * (R₂ (w + 2 / γ) / reflectionDOZZ γ μ (w + 2 / γ)) := by
      have hγk := four_div_sq_ne_int_of_irrational hγirr
      have hden : ∀ w : ℂ, lFun (-4 / γ ^ 2) * lFun (2 * w / γ) *
          lFun (2 + 4 / γ ^ 2 - 2 * w / γ) = reflectionDualShiftDenom γ w := by
        intro w
        unfold reflectionDualShiftDenom
        have e1 : (-4 / (γ : ℂ) ^ 2) = -((4 / γ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        grind
      exact div_eq_mul_div_comp_add_of_shift (reflectionDOZZDualConst_ne_zero hγ hγ2 hμ hγk) (by grind) (by
          filter_upwards [reflectionDOZZ_shift_binv hγ hγ2 (fun k hk => hγk k (by assumption)) hμ] with w hw
          assumption)
        (reflectionDualShiftDenom_ne_zero hγ hγk)
  set κ := c / reflectionDOZZDualConst γ μ with hκ_def
  have hT₂ : ((2 / γ : ℝ) : ℂ) = 2 / (γ : ℂ) := by push_cast; ring
  have hq : ∀ z ∈ horizontalStrip (min h₁ h₂),
      F =ᶠ[𝓝[≠] z] fun w => κ * F (w + ((2 / γ : ℝ) : ℂ)) := by
    intro z hz
    have hzT : z + ((2 / γ : ℝ) : ℂ) ∈ horizontalStrip (min h₁ h₂) :=
      add_ofReal_mem_horizontalStrip _ hz
    have h1 : F =ᶠ[𝓝[≠] z] fun w => R₂ w / RD w :=
      (hR₁₂ z hz).mono fun w hw => by
        show R₁ w / RD w = R₂ w / RD w
        rw [hw]
    have h2 : ∀ᶠ w in 𝓝[≠] z, R₁ (w + ((2 / γ : ℝ) : ℂ)) = R₂ (w + ((2 / γ : ℝ) : ℂ)) :=
      (tendsto_add_const_nhdsNE (z := z) _).eventually (hR₁₂ _ hzT)
    filter_upwards [h1, h2, eventually_nhdsNE_of_eventually_codiscrete (z := z) hdual] with w hw1 hw2 hw3
    rw [hw1, hw3]
    show κ * (R₂ (w + 2 / (γ : ℂ)) / RD (w + 2 / (γ : ℂ))) =
      κ * (R₁ (w + ((2 / γ : ℝ) : ℂ)) / RD (w + ((2 / γ : ℝ) : ℂ)))
    rw [hw2, hT₂]
  -- positivity and continuity on the physical interval force the multiplier to be one
  have hE : ContinuousOn (fun x => reflectionDOZZRatio γ μ x (reflectionBarR P γ x (B x) Z))
      (Ioo (γ / 2) (Q γ)) :=
    continuousOn_reflectionDOZZRatio hγ hγ2 hμ hBar
  have hEpos : ∀ x ∈ Ioo (γ / 2) (Q γ),
      0 < reflectionDOZZRatio γ μ x (reflectionBarR P γ x (B x) Z) :=
    fun x hx => (by
      have hα : γ / 2 < x ∧ x < Q γ := ⟨hx.1, hx.2⟩
      have hR : 0 < (reflectionBarR P γ x (B x) Z) := (reflectionBarR_positive_finite hγ hγ2 ⟨hx.1, hx.2⟩ (hData x hx.1 hx.2)).1
      obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range hγ hα
      obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ hα
      exact div_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hμ _)) hp) hR) (Real.Gamma_pos_of_pos hp)) (Real.Gamma_pos_of_pos ht0))
        (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) _) (realGamma_neg_neg_of_pos_lt_one _ ht0 ht1)))
  have hfE : ∀ x ∈ Ioo (γ / 2) (Q γ), ∀ᶠ y : ℝ in 𝓝[≠] x,
      F (y : ℂ) = (reflectionDOZZRatio γ μ y (reflectionBarR P γ y (B y) Z) : ℂ) :=
    fun x hx => (show ∀ᶠ y : ℝ in 𝓝[≠] x, R₁ (y : ℂ) / reflectionDOZZ γ μ (y : ℂ) = (reflectionDOZZRatio γ μ y (reflectionBarR P γ y (B y) Z) : ℂ) by
      filter_upwards [reflectionPoleFree_eventually_nhdsNE hγ x,
        nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hpole hy
      rw [hR₁α y hy.1 hy.2]
      have hα : γ / 2 < y ∧ y < Q γ := ⟨hy.1, hy.2⟩
      obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range hγ hα
      obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ hα
      have hbp : dozzBase γ μ ^ reflectionExponent γ y ≠ 0 :=
        (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) _).ne'
      have hGt := (Real.Gamma_pos_of_pos ht0).ne'
      have hGn := (realGamma_neg_neg_of_pos_lt_one _ ht0 ht1).ne
      have hGp := (Real.Gamma_pos_of_pos hp).ne'
      have hGnp := realGamma_neg_reflectionExponent_ne_zero hpole hp
      rw [reflectionDOZZ_ofReal (α := y) hγ hγ2 hμ, ← Complex.ofReal_div]
      congr 1
      unfold reflectionR reflectionDOZZRatio
      field_simp)
  have hκ : κ = 1 :=
    quasiPeriod_multiplier_eq_one hFm hh (by positivity : (0 : ℝ) < γ / 2) (fun z hz => (hp₁ z hz).symm) hq (half_add_half_lt_Q hγ hγ2) hE hEpos hfE
  -- the two periods are rationally independent, so the quotient is constant
  have hirr : ∀ q : ℚ, (γ / 2) / (2 / γ) ≠ (q : ℝ) := by
    intro q hq'
    have hsq : γ ^ 2 = ((4 * q : ℚ) : ℝ) := by
      push_cast
      rw [← hq']
      field_simp
      norm_num
    exact hγirr ⟨4 * q, hsq.symm⟩
  have hp₂ : ∀ z ∈ horizontalStrip (min h₁ h₂),
      (fun w => F (w + ((2 / γ : ℝ) : ℂ))) =ᶠ[𝓝[≠] z] F := by
    intro z hz
    filter_upwards [hq z hz] with w hw
    rw [hw, hκ, one_mul]
  obtain ⟨c₀, hc₀, -⟩ := meromorphicOn_strip_constant_of_dense_periods (min h₁ h₂) hh hFm (by positivity) (by positivity) hirr hp₁ hp₂
  -- the endpoint normalizations identify the constant
  have hleft : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[<] (Q γ)) (𝓝[≠] ((Q γ : ℝ) : ℂ)) :=
    (tendsto_ofReal_nhdsNE (Q γ)).mono_left (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  have hconst : ∀ᶠ y : ℝ in 𝓝[<] (Q γ), F (y : ℂ) = c₀ :=
    hleft.eventually (hc₀ _ (ofReal_mem_horizontalStrip hh _))
  have hnum : Tendsto (fun y : ℝ => (reflectionR P γ μ y (B y) Z : ℂ)) (𝓝[<] (Q γ))
      (𝓝 (-1)) := by
    have h := (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp hEnd
    rw [Complex.ofReal_neg, Complex.ofReal_one] at h
    exact h
  have hden : Tendsto (fun y : ℝ => RD (y : ℂ)) (𝓝[<] (Q γ)) (𝓝 (-1)) :=
    (reflectionDOZZ_tendsto_Q hγ hγ2 hμ).comp hleft
  have hratio : Tendsto (fun y : ℝ => F (y : ℂ)) (𝓝[<] (Q γ)) (𝓝 1) := by
    have h := hnum.div hden (by norm_num)
    rw [show ((-1 : ℂ) / -1) = 1 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hQ] with y hy
    show (reflectionR P γ μ y (B y) Z : ℂ) / RD y = R₁ y / RD y
    rw [hR₁α y hy.1 hy.2]
  have hc₁ : c₀ = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun y hy => hy.symm)) hratio
  -- equality off the poles, by continuity of both coefficients
  have hone : ∀ᶠ y : ℝ in 𝓝[≠] α, F (y : ℂ) = 1 := by
    have h := (tendsto_ofReal_nhdsNE α).eventually (hc₀ _ (ofReal_mem_horizontalStrip hh α))
    simpa only [hc₁] using h
  have heq : ∀ᶠ y : ℝ in 𝓝[≠] α, (reflectionR P γ μ y (B y) Z : ℂ) = RD (y : ℂ) := by
    filter_upwards [hone, reflectionPoleFree_eventually_nhdsNE hγ α,
      nhdsWithin_le_nhds (Ioo_mem_nhds hα.1 hα.2)] with y hy hpole hyI
    have hne : reflectionDOZZ γ μ (y : ℂ) ≠ 0 := by
        have hα : γ / 2 < y ∧ y < Q γ := ⟨hyI.1, hyI.2⟩
        obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range hγ hα
        obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ hα
        rw [reflectionDOZZ_ofReal (α := y) hγ hγ2 hμ, Complex.ofReal_ne_zero]
        exact mul_ne_zero
          (mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) _).ne')
            (div_ne_zero (realGamma_neg_neg_of_pos_lt_one _ ht0 ht1).ne
              (Real.Gamma_pos_of_pos ht0).ne'))
          (div_ne_zero (realGamma_neg_reflectionExponent_ne_zero hpole hp)
            (Real.Gamma_pos_of_pos hp).ne')
    rw [← hR₁α y hyI.1 hyI.2]
    exact (div_eq_one_iff_eq hne).mp hy
  have hcont₁ : ContinuousAt (fun y : ℝ => (reflectionR P γ μ y (B y) Z : ℂ)) α :=
    Complex.continuous_ofReal.continuousAt.comp (show ContinuousAt (fun y : ℝ => μ ^ (reflectionExponent γ y) * Real.Gamma (-(reflectionExponent γ y)) * reflectionExponent γ y * (fun y => reflectionBarR P γ y (B y) Z) y) α by
      have hrb := (hBar.continuousAt (Ioo_mem_nhds hα.1 hα.2))
      have hp : ContinuousAt (reflectionExponent γ) α := by
        unfold reflectionExponent
        fun_prop
      have hpos := (reflectionExponent_in_subcritical_range hγ hα).2.1
      have hGamma : ContinuousAt (fun y  => Real.Gamma (-(reflectionExponent γ y))) α := ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma (by
                                                                                       intro m hm
                                                                                       have hpm : reflectionExponent γ α = m := by linarith
                                                                                       rcases Nat.eq_zero_or_pos m with h0 | hm0
                                                                                       · simp_all
                                                                                       · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm0
                                                                                         exact hPole k (by grind))).continuousAt hp.neg
      have hpow  :=
        (Real.continuousAt_const_rpow hμ.ne').comp hp
      fun_prop)
  have hcont₂ := continuousAt_reflectionDOZZ_ofReal hγ hγ2 hμ hα hPole
  exact tendsto_nhds_unique ((hcont₁.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    (hcont₂.tendsto.mono_left nhdsWithin_le_nhds)

omit hγ hγ2 hμ

/-- The positive integers form a closed subset of the reals. -/
theorem isClosed_range_natCast_succ : IsClosed (Set.range fun n  => ((n + 1 : ℕ) : ℝ)) := by
  have h := Nat.isClosedEmbedding_coe_real.isClosedMap (Set.range fun n  => n + 1)
    (isClosed_discrete _)
  rwa [← Set.range_comp] at h

include hγ₀

/-- The reflection exponent is continuous in the coupling constant at a fixed charge. -/
theorem continuousAt_reflectionExponent_gamma :
    ContinuousAt (fun γ  => reflectionExponent γ α) γ₀ := (continuousAt_const.mul (((continuousAt_const.div continuousAt_id hγ₀.ne').add
                                                         (continuousAt_id.div_const 2)).sub continuousAt_const)).div continuousAt_id hγ₀.ne'

include hμ hγ₀2

/-- Off the Gamma poles, the DOZZ coefficient at a fixed real charge is continuous in the
coupling constant. -/
theorem continuousAt_reflectionDOZZ_gamma (hα : γ₀ / 2 < α ∧ α < Q γ₀) (hPole : ReflectionPoleFree γ₀ α) :
    ContinuousAt (fun γ  => reflectionDOZZ γ μ α) γ₀ := by
  have hev : (fun γ : ℝ =>
      ((-(dozzBase γ μ ^ reflectionExponent γ α) *
        (Real.Gamma (-(γ * (Q γ - α) / 2)) / Real.Gamma (γ * (Q γ - α) / 2)) *
        (Real.Gamma (-reflectionExponent γ α) / Real.Gamma (reflectionExponent γ α)) : ℝ) : ℂ))
      =ᶠ[𝓝 γ₀] fun γ : ℝ => reflectionDOZZ γ μ (α : ℂ) := by
    filter_upwards [Ioo_mem_nhds hγ₀ hγ₀2] with γ hγ
    exact (reflectionDOZZ_ofReal (α := α) hγ.1 hγ.2 hμ).symm
  refine ContinuousAt.congr ?_ hev
  apply Complex.continuous_ofReal.continuousAt.comp
  have hp := continuousAt_reflectionExponent_gamma (α := α) hγ₀
  have ht : ContinuousAt (fun γ  => γ * (Q γ - α) / 2) γ₀ := (continuousAt_id.mul (((continuousAt_const.div continuousAt_id hγ₀.ne').add
                                                         (continuousAt_id.div_const 2)).sub continuousAt_const)).div_const 2
  have hpos := (reflectionExponent_in_subcritical_range hγ₀ hα).2.1
  have htα := reflectionGammaArg_mem_Ioo hγ₀ hα
  have hbase  := dozzBase_pos hγ₀ hγ₀2 hμ
  have hG1 : ContinuousAt (fun γ  => Real.Gamma (-(γ * (Q γ - α) / 2))) γ₀ := by
    have hs (m : ℕ) : -(γ₀ * (Q γ₀ - α) / 2) ≠ -m := by
      intro hm
      have hm' : γ₀ * (Q γ₀ - α) / 2 = m := by grind
      aesop
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt ht.neg
  have hG2 : ContinuousAt (fun γ  => Real.Gamma (γ * (Q γ - α) / 2)) γ₀ := by
    have hs : ∀ m : ℕ, γ₀ * (Q γ₀ - α) / 2 ≠ -m := by
      grind
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt ht
  have hG3 : ContinuousAt (fun γ  => Real.Gamma (-reflectionExponent γ α)) γ₀ := by
    have hs (m : ℕ) : -(reflectionExponent γ₀ α) ≠ -m := by
      intro hm
      have hpm : reflectionExponent γ₀ α = m := by grind
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · simp_all
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm0
        aesop
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt hp.neg
  have hG4 : ContinuousAt (fun γ  => Real.Gamma (reflectionExponent γ α)) γ₀ := by
    have hs : ∀ m : ℕ, reflectionExponent γ₀ α ≠ -m := by
      grind
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt hp
  have hpowb  :=
    (show ContinuousAt (fun γ : ℝ => dozzBase γ μ) γ₀ by
      rw [show (fun γ  => dozzBase ..) = fun γ  =>
          Real.pi * μ * (Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4)) by
          simp [dozzBase, lFun_gammaSq_real]]
      have hq : 0 < γ₀ ^ 2 / 4 := by positivity
      have hq1 : 0 < 1 - γ₀ ^ 2 / 4 := by
        nlinarith
      exact continuousAt_const.mul ((ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma (by grind)).continuousAt
                                 (by fun_prop)).div (ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma fun m hm => by
                                                                      grind).continuousAt
                                         (by fun_prop)) (by positivity))).rpow hp (Or.inl hbase.ne')
  have hne2  := (Real.Gamma_pos_of_pos htα.1).ne'
  have hne4  := (Real.Gamma_pos_of_pos hpos).ne'
  fun_prop

/-- **Continuity extension in `γ`.** If the probabilistic coefficient along a witness family is
continuous on compact pole-free physical sets of `(γ, α)`
(`DOZZ.reflection_endpoint_and_gamma_continuity`), and equals the DOZZ coefficient whenever `γ²`
is irrational, then it equals the DOZZ coefficient at every pole-free physical pair. -/
theorem reflectionR_eq_reflectionDOZZ_of_irrational_of_continuousOn {B : ℝ → ℝ → Ω → BrownianPath × BrownianPath} {Z : ℝ → Ω → Measure ℝ} (hirr : ∀ γ , 0 < γ → γ < 2 → Irrational (γ ^ 2) → ∀ α , γ / 2 < α → α < Q γ →
      ReflectionPoleFree γ α →
        (reflectionR P γ μ α (B γ α) (Z γ)) = reflectionDOZZ γ μ α) (hcont : ∀ K : Set (ℝ × ℝ), IsCompact K →
      (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) →
        (∀ q ∈ K, ReflectionPoleFree q.1 q.2) →
          ContinuousOn (fun q => reflectionR P q.1 μ q.2 (B q.1 q.2) (Z q.1)) K) {α₀ : ℝ} (hα₀ : γ₀ / 2 < α₀ ∧ α₀ < Q γ₀) (hPole : ReflectionPoleFree γ₀ α₀) :
    (reflectionR P γ₀ μ α₀ (B γ₀ α₀) (Z γ₀)) = reflectionDOZZ γ₀ μ α₀ := by
  have hgood : ∀ᶠ γ in _,
      _ ∧ ReflectionPoleFree γ α₀ :=
    (show ∀ᶠ γ in 𝓝 γ₀, 0 < γ ∧ γ < 2 ∧ γ / 2 < α₀ ∧ α₀ < Q γ by
      filter_upwards [lt_mem_nhds hγ₀, gt_mem_nhds hγ₀2,
        (continuousAt_id.div_const 2).eventually_lt continuousAt_const hα₀.1,
        continuousAt_const.eventually_lt (by exact (continuousAt_const.div continuousAt_id hγ₀.ne').add (continuousAt_id.div_const 2)) hα₀.2] with γ h1 h2 h3 h4
      grind).and (by
      filter_upwards [(continuousAt_reflectionExponent_gamma (α := α₀) hγ₀).preimage_mem_nhds
        (isClosed_range_natCast_succ.isOpen_compl.mem_nhds (by
          rintro ⟨n, hn⟩
          exact hPole n hn.symm))] with γ hγ n hn
      grind)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  have hKgood : ∀ q ∈ Icc (γ₀ - δ / 2) (γ₀ + δ / 2) ×ˢ  {α₀} ,
      (0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) ∧ ReflectionPoleFree q.1 q.2 := by
    grind [Real.dist_eq]
  have hne : NeBot (𝓝[_] (γ₀ ^ 2)) :=
    mem_closure_iff_nhdsWithin_neBot.1 (dense_irrational _)
  have hsqrt : Tendsto Real.sqrt (𝓝[{x  | Irrational x}] (γ₀ ^ 2)) (𝓝 γ₀) := by
      have h := (Real.continuous_sqrt.tendsto (γ₀ ^ 2)).mono_left
        (nhdsWithin_le_nhds (s := {x  | Irrational x}))
      grind [Real.sqrt_sq]
  exact tendsto_nhds_unique (((Complex.continuous_ofReal.continuousAt.comp (((hcont _ (isCompact_Icc.prod isCompact_singleton) (fun q hq => (hKgood q hq).1)
                                                                       fun q hq => (hKgood q hq).2).comp (Continuous.prodMk_left α₀).continuousOn fun γ hγ => ⟨hγ, rfl⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith)))).tendsto.comp hsqrt).congr' (by
      filter_upwards [hsqrt.eventually hgood, self_mem_nhdsWithin,  nhdsWithin_le_nhds (lt_mem_nhds (by positivity)) ] with x hx hirrx hx0
      grind)) ((continuousAt_reflectionDOZZ_gamma hγ₀ hμ hγ₀2 hα₀ hPole).tendsto.comp hsqrt)

end DOZZ.Proofs
