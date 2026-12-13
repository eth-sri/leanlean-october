/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Complex.HorizontalStrip
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Order.Compact
public import DOZZ.Statements.Defs.LFun
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Topology.DiscreteSubset
public import DOZZ.Statements.Brownian.ReflectionPoleFree
public import DOZZ.DOZZAlgebra.GenericLocus
public import DOZZ.Brownian.ReflectionExponentBounds
public import Mathlib.Analysis.Meromorphic.Basic
public import DOZZ.Statements.Brownian.ReflectionR
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Analytic inputs for the identification `R = R^DOZZ` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

/-- Real points lie in every horizontal strip of positive height. -/
theorem ofReal_mem_horizontalStrip {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (x : ℂ) ∈ horizontalStrip h := by simp [horizontalStrip, hh]

/-- Horizontal strips are invariant under real translations. -/
theorem add_ofReal_mem_horizontalStrip {h : ℝ} {z : ℂ} (hz : z ∈ horizontalStrip h) (t : ℝ) :
    z + (t : ℂ) ∈ horizontalStrip h := by simpa [horizontalStrip] using hz

/-- The real embedding maps punctured neighborhoods into punctured neighborhoods. -/
theorem tendsto_ofReal_nhdsNE (x : ℝ) :
    Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hy h => hy (Complex.ofReal_injective h))

/-- Real translations map punctured neighborhoods into punctured neighborhoods. -/
theorem tendsto_add_const_nhdsNE (z : ℂ) (t : ℂ) :
    Tendsto (fun w : ℂ => w + t) (𝓝[≠] z) (𝓝[≠] (z + t)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hw h => hw (add_right_cancel h))

/-- A quasi-period multiplier of a periodic meromorphic function on a strip that is continuous
and positive on a real interval longer than the period equals one. -/
theorem quasiPeriod_multiplier_eq_one {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ}
    (hf : MeromorphicOn f (horizontalStrip h)) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    {κ : ℂ}
    (hp₁ : ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] fun w => f (w + T₁))
    (hq : ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] fun w => κ * f (w + T₂))
    {a b : ℝ} (hab : a + T₁ < b) {E : ℝ → ℝ} (hE : ContinuousOn E (Ioo a b))
    (hEpos : ∀ x ∈ Ioo a b, 0 < E x)
    (hfE : ∀ x ∈ Ioo a b, ∀ᶠ y : ℝ in 𝓝[≠] x, f (y : ℂ) = (E y : ℂ)) :
    κ = 1 := by
  set S := horizontalStrip h
  set g := toMeromorphicNFOn f S
  have hNF : MeromorphicNFOn g S := meromorphicNFOn_toMeromorphicNFOn f S
  have hmemR : ∀ x : ℝ, (x : ℂ) ∈ S := ofReal_mem_horizontalStrip hh
  have hNFadd (z : ℂ) (hz : z ∈ S) (T : ℝ) (c : ℂ) (hc : c ≠ 0)
      (hper : f =ᶠ[𝓝[≠] z] fun w => c * f (w + T)) : g z = c * g (z + T) := by
    have hzT : z + (T : ℂ) ∈ S := add_ofReal_mem_horizontalStrip hz T
    have hgerm : g =ᶠ[𝓝[≠] z] fun w => c * g (w + T) := by
      filter_upwards [hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hper,
        (tendsto_add_const_nhdsNE z T).eventually (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hzT)] with w h1 h2 h3
      dsimp only [g]; rw [h1, h2, h3]
    have hNFshift : MeromorphicNFAt (fun w => c * g (w + T)) z :=
      (meromorphicNFAt_const_smul_iff_meromorphicNFAt hc).2
        (meromorphicNFAt_fun_comp_add_const_iff_meromorphicNFAt.2 (hNF hzT))
    exact (((hNF hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hNFshift).1 hgerm).eq_of_nhds
  have hgE : ∀ x ∈ Ioo a b, g (x : ℂ) = (E x : ℂ) := fun x hx => by
    have hEt : Tendsto (fun y : ℝ => g (y : ℂ)) (𝓝[≠] x) (𝓝 (E x : ℂ)) :=
      (((Complex.continuous_ofReal.tendsto _).comp (hE.continuousAt (Ioo_mem_nhds hx.1 hx.2)).tendsto).mono_left
        nhdsWithin_le_nhds).congr' <| by
        filter_upwards [(tendsto_ofReal_nhdsNE x).eventually (hf.toMeromorphicNFOn_eq_self_on_nhdsNE (hmemR x)),
          hfE x hx] with y h1 h2; dsimp only [g, Function.comp_def]; rw [h1, h2]
    have horder : 0 ≤ meromorphicOrderAt g (x : ℂ) := by
      by_contra hneg
      have hreal := (tendsto_cobounded_of_meromorphicOrderAt_neg (lt_of_not_ge hneg)).comp (tendsto_ofReal_nhdsNE x)
      rw [← tendsto_norm_atTop_iff_cobounded] at hreal
      exact not_tendsto_atTop_of_tendsto_nhds hEt.norm hreal
    have han := (hNF (hmemR x)).meromorphicOrderAt_nonneg_iff_analyticAt.1 horder
    exact tendsto_nhds_unique (han.continuousAt.tendsto.comp ((tendsto_ofReal_nhdsNE x).mono_right nhdsWithin_le_nhds)) hEt
  have hκ : κ ≠ 0 := fun hκ0 => by
    set x₀ : ℝ := (a + b) / 2
    have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    have hzero : ∀ᶠ y : ℝ in 𝓝[≠] x₀, f (y : ℂ) = 0 :=
      ((tendsto_ofReal_nhdsNE x₀).eventually (hq _ (hmemR x₀))).mono fun y hy => by
        dsimp only at hy ⊢; rw [hy, hκ0, zero_mul]
    obtain ⟨y, hy1, hy2, hy3⟩ := (hzero.and ((hfE x₀ hx₀).and
      (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)))).exists
    rw [hy1] at hy2
    linarith [hEpos y hy3, (show E y = 0 by exact_mod_cast hy2.symm)]
  have hper : ∀ z ∈ S, g z = g (z + T₁) := fun z hz => by
    simpa using hNFadd z hz T₁ 1 one_ne_zero (by simpa using hp₁ z hz)
  have hquasi : ∀ z ∈ S, g z = κ * g (z + T₂) := fun z hz => hNFadd z hz T₂ κ hκ (hq z hz)
  have hperZ : ∀ (z : ℂ), z ∈ S → ∀ n : ℤ, g (z + (n : ℂ) * T₁) = g z := fun z hz n => by
    have hnat : ∀ (m : ℕ) (w : ℂ), w ∈ S → g (w + (m : ℂ) * T₁) = g w := fun m => by
      induction m with
      | zero => intro w _; simp
      | succ m ih =>
        intro w hw
        rw [show w + ((m + 1 : ℕ) : ℂ) * T₁ = (w + (m : ℂ) * T₁) + T₁ by push_cast; ring,
          ← hper _ (by simpa using add_ofReal_mem_horizontalStrip hw ((m : ℝ) * T₁)), ih w hw]
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · simpa using hnat m z hz
    · have hmem : z + ((-(m : ℤ) : ℤ) : ℂ) * T₁ ∈ S := by
        convert add_ofReal_mem_horizontalStrip hz (-((m : ℝ) * T₁)) using 1; push_cast; ring
      have h1 := hnat m _ hmem
      rw [show z + ((-(m : ℤ) : ℤ) : ℂ) * T₁ + (m : ℂ) * T₁ = z by push_cast; ring] at h1
      exact h1.symm
  set c₀ : ℝ := (a + b - T₁) / 2
  have hK : Icc c₀ (c₀ + T₁) ⊆ Ioo a b := fun y hy =>
    ⟨by linarith [hy.1, show c₀ = (a + b - T₁) / 2 from rfl],
     by linarith [hy.2, show c₀ = (a + b - T₁) / 2 from rfl]⟩
  obtain ⟨ymin, hymin, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) (hE.mono hK)
  obtain ⟨ymax, hymax, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith)) (hE.mono hK)
  set m := E ymin; set M := E ymax
  have hm : 0 < m := hEpos ymin (hK hymin)
  have hMpos : 0 < M := hm.trans_le (hmax hymin)
  have hbounds (x : ℝ) : ∃ e : ℝ, m ≤ e ∧ e ≤ M ∧ g (x : ℂ) = (e : ℂ) := by
    set n : ℤ := ⌊(x - c₀) / T₁⌋
    set y : ℝ := x - n * T₁
    have hy : y ∈ Icc c₀ (c₀ + T₁) := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((x - c₀) / T₁)) hT₁.le
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((x - c₀) / T₁)) hT₁
      rw [div_mul_cancel₀ _ hT₁.ne'] at h1 h2
      exact ⟨by dsimp [y]; linarith, by dsimp [y]; nlinarith⟩
    refine ⟨E y, hmin hy, hmax hy, ?_⟩
    have hit := hperZ (y : ℂ) (hmemR y) n
    rw [show (y : ℂ) + (n : ℂ) * T₁ = (x : ℂ) by dsimp [y]; push_cast; ring] at hit
    exact hit.trans (hgE y (hK hy))
  obtain ⟨e₀, he₀m, he₀M, he₀⟩ := hbounds c₀
  have hiter (n : ℕ) : g (c₀ : ℂ) = κ ^ n * g ((c₀ + n * T₂ : ℝ) : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hquasi _ (hmemR (c₀ + n * T₂)),
        show ((c₀ + (n : ℝ) * T₂ : ℝ) : ℂ) + (T₂ : ℂ) = ((c₀ + ((n + 1 : ℕ) : ℝ) * T₂ : ℝ) : ℂ) by push_cast; ring,
        pow_succ, mul_assoc]
  obtain ⟨e₁, he₁m, _, he₁⟩ := hbounds (c₀ + ((1 : ℕ) : ℝ) * T₂)
  have hκreal : κ = ((e₀ / e₁ : ℝ) : ℂ) := by
    have h1 := hiter 1; rw [pow_one, he₀, he₁] at h1
    push_cast; rw [eq_div_iff (by exact_mod_cast (hm.trans_le he₁m).ne'), h1]
  set r : ℝ := e₀ / e₁
  have hr : 0 < r := div_pos (hm.trans_le he₀m) (hm.trans_le he₁m)
  have hpow (n : ℕ) : m / M ≤ r ^ n ∧ r ^ n ≤ M / m := by
    obtain ⟨eₙ, heₙm, heₙM, heₙ⟩ := hbounds (c₀ + n * T₂)
    have h := hiter n
    rw [he₀, heₙ, hκreal, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h
    have h' : e₀ = r ^ n * eₙ := by exact_mod_cast h
    have heₙpos : 0 < eₙ := hm.trans_le heₙm
    rw [show r ^ n = e₀ / eₙ by rw [h']; field_simp]
    exact ⟨(div_le_div_iff₀ hMpos heₙpos).2 (by nlinarith), (div_le_div_iff₀ heₙpos hm).2 (by nlinarith)⟩
  have hr1 : r = 1 := by
    rcases lt_trichotomy r 1 with hlt | heq | hgt
    · obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hlt).eventually
        (gt_mem_nhds (div_pos hm hMpos))).exists
      exact absurd (hpow n).1 (not_le.2 hn)
    · exact heq
    · obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually (eventually_gt_atTop (M / m))).exists
      exact absurd (hpow n).2 (not_le.2 hn)
  rw [hκreal, hr1, Complex.ofReal_one]

/-- A codiscrete property holds on a punctured neighborhood of every point. -/
theorem eventually_nhdsNE_of_eventually_codiscrete {P : ℂ → Prop}
    (h : ∀ᶠ w in Filter.codiscrete ℂ, P w) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, P w :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.1 h z

/-- Codiscrete properties are invariant under translation. -/
theorem eventually_codiscrete_comp_add {P : ℂ → Prop}
    (h : ∀ᶠ w in Filter.codiscrete ℂ, P w) (T : ℂ) :
    ∀ᶠ w in Filter.codiscrete ℂ, P (w + T) :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.2 fun x =>
    (tendsto_add_const_nhdsNE x T).eventually (eventually_nhdsNE_of_eventually_codiscrete h (x + T))

/-- Identity principle on a preconnected set: a punctured-germ equality of two meromorphic
functions at one point propagates to every point. -/
theorem eventuallyEq_nhdsNE_of_isPreconnected {U : Set ℂ} (hU : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    (h : f =ᶠ[𝓝[≠] x₀] g) : ∀ z ∈ U, f =ᶠ[𝓝[≠] z] g := fun z hz => by
  have h0 : meromorphicOrderAt (f - g) x₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (h.mono fun w hw => by simp [hw])
  exact (meromorphicOrderAt_eq_top_iff.1 ((hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU hx₀ hz h0)).mono
    fun w hw => by simpa [sub_eq_zero] using hw

/-- Meromorphic functions agreeing at every point of a real interval are germ-equal at each of
its points. -/
theorem eventuallyEq_nhdsNE_of_eq_on_Ioo {f g : ℂ → ℂ} {a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hf : MeromorphicAt f (x : ℂ)) (hg : MeromorphicAt g (x : ℂ))
    (h : ∀ y ∈ Set.Ioo a b, f (y : ℂ) = g (y : ℂ)) : f =ᶠ[𝓝[≠] (x : ℂ)] g := by
  rw [← hf.frequently_eq_iff_eventuallyEq hg]
  have hmap : ∃ᶠ z in Filter.map (fun y : ℝ => (y : ℂ)) (𝓝[≠] x), f z = g z :=
    Filter.frequently_map.2 (Eventually.frequently <|
      Filter.Eventually.mono (nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)) fun y hy => h y hy)
  exact hmap.filter_mono (tendsto_ofReal_nhdsNE x)

/-- The quotient of two functions obeying the same codiscrete first shift law is periodic. -/
theorem div_comp_sub_eq_of_shift {R RD D : ℂ → ℂ} {K T : ℂ} (hK : K ≠ 0)
    (hR : ∀ᶠ w in Filter.codiscrete ℂ, R (w - T) = K * R w / D w)
    (hRD : ∀ᶠ w in Filter.codiscrete ℂ, RD (w - T) = K * RD w / D w)
    (hD : ∀ᶠ w in Filter.codiscrete ℂ, D w ≠ 0) :
    ∀ᶠ w in Filter.codiscrete ℂ, R (w - T) / RD (w - T) = R w / RD w := by
  filter_upwards [hR, hRD, hD] with w h1 h2 h3
  rw [h1, h2]; by_cases h4 : RD w = 0 <;> [simp [h4]; field_simp]

/-- The quotient of two functions obeying dual shift laws with multipliers `c₁`, `c₂` is
quasi-periodic with multiplier `c₁ / c₂`. -/
theorem div_eq_mul_div_comp_add_of_shift {R RD D : ℂ → ℂ} {c₁ c₂ T : ℂ} (hc₂ : c₂ ≠ 0)
    (hR : ∀ᶠ w in Filter.codiscrete ℂ, R w = -c₁ * R (w + T) / D w)
    (hRD : ∀ᶠ w in Filter.codiscrete ℂ, RD w = -c₂ * RD (w + T) / D w)
    (hD : ∀ᶠ w in Filter.codiscrete ℂ, D w ≠ 0) :
    ∀ᶠ w in Filter.codiscrete ℂ, R w / RD w = c₁ / c₂ * (R (w + T) / RD (w + T)) := by
  filter_upwards [hR, hRD, hD] with w h1 h2 h3
  rw [h1, h2]; by_cases h4 : RD (w + T) = 0 <;> [simp [h4]; field_simp]

/-- `lFun` does not vanish off the integers. -/
theorem lFun_ne_zero_of_forall_ne_int {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : lFun x ≠ 0 :=
  div_ne_zero (Complex.Gamma_ne_zero fun m h => hx (-(m : ℤ)) (by simpa using h))
    (Complex.Gamma_ne_zero fun m h => hx (1 + (m : ℤ)) (by push_cast; linear_combination -h))

/-- The complex Gamma function is meromorphic at every point. -/
theorem meromorphicAt_complexGamma (z : ℂ) : MeromorphicAt Complex.Gamma z := by
  simpa [Pi.inv_def] using ((Complex.differentiable_one_div_Gamma.analyticAt z).meromorphicAt).inv

/-- The DOZZ reflection coefficient is meromorphic on the whole plane. -/
theorem meromorphicOn_reflectionDOZZ (γ μ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) :
    MeromorphicOn (reflectionDOZZ γ μ) Set.univ := fun z _ => by
  have hb := Complex.ofReal_mem_slitPlane.2 (dozzBase_pos hγ hγ2 hμ)
  have h1 : AnalyticAt ℂ (fun α : ℂ => (γ : ℂ) * ((Q γ : ℂ) - α) / 2) z := by fun_prop
  have h2 : AnalyticAt ℂ (fun α : ℂ => 2 * ((Q γ : ℂ) - α) / (γ : ℂ)) z := by fun_prop
  have hG (w : ℂ → ℂ) (hw : AnalyticAt ℂ w z) : MeromorphicAt (fun α => Complex.Gamma (w α)) z :=
    (meromorphicAt_complexGamma (w z)).comp_analyticAt hw
  unfold reflectionDOZZ
  exact (((analyticAt_const.cpow h2 hb).meromorphicAt.fun_neg).fun_mul
    ((hG _ h1.neg).fun_div (hG _ h1))).fun_mul ((hG _ h2.neg).fun_div (hG _ h2))

/-- The explicit ratio `R(α)/R^DOZZ(α)`, with the unit-volume moment `Rbar`. -/
noncomputable def reflectionDOZZRatio (γ μ α Rbar : ℝ) : ℝ :=
  -(μ ^ reflectionExponent γ α) * reflectionExponent γ α * Rbar *
      Real.Gamma (reflectionExponent γ α) * Real.Gamma (γ * (Q γ - α) / 2) /
    (dozzBase γ μ ^ reflectionExponent γ α * Real.Gamma (-(γ * (Q γ - α) / 2)))

/-- At real charges the DOZZ coefficient is the real number given by real Gamma values. -/
theorem reflectionDOZZ_ofReal (γ μ α : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) :
    reflectionDOZZ γ μ (α : ℂ) =
      ((-(dozzBase γ μ ^ reflectionExponent γ α) *
        (Real.Gamma (-(γ * (Q γ - α) / 2)) / Real.Gamma (γ * (Q γ - α) / 2)) *
        (Real.Gamma (-reflectionExponent γ α) / Real.Gamma (reflectionExponent γ α)) : ℝ) : ℂ) := by
  have hp : (2 * (((Q γ : ℝ) : ℂ) - (α : ℂ)) / (γ : ℂ)) = ((reflectionExponent γ α : ℝ) : ℂ) := by
    simp [reflectionExponent]
  have ht : ((γ : ℂ) * (((Q γ : ℝ) : ℂ) - (α : ℂ)) / 2) = ((γ * (Q γ - α) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  unfold reflectionDOZZ
  rw [hp, ht, ← Complex.ofReal_neg, ← Complex.ofReal_neg, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_cpow (dozzBase_pos hγ hγ2 hμ).le]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]

/-- On the physical charge interval the Gamma argument `γ (Q - α) / 2` lies in `(0, 1)`. -/
theorem reflectionGammaArg_mem_Ioo {γ α : ℝ} (hγ : 0 < γ) (hα : γ / 2 < α ∧ α < Q γ) :
    0 < γ * (Q γ - α) / 2 ∧ γ * (Q γ - α) / 2 < 1 := by
  have hν : 0 < Q γ - α := sub_pos.2 hα.2
  have hmul := mul_lt_mul_of_pos_left (by dsimp [Q]; linarith [hα.1] : Q γ - α < 2 / γ) hγ
  rw [mul_div_cancel₀ _ hγ.ne'] at hmul
  exact ⟨by positivity, by linarith⟩

private lemma realGamma_neg_neg {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : Real.Gamma (-t) < 0 := by
  have hpos : 0 < -t * Real.Gamma (-t) := by
    rw [← Real.Gamma_add_one (neg_ne_zero.2 h0.ne')]; exact Real.Gamma_pos_of_pos (by linarith)
  exact neg_of_mul_pos_right hpos (neg_nonpos.2 h0.le)

private lemma neg_reflectionExponent_ne_neg_nat {γ α : ℝ}
    (hp : 0 < reflectionExponent γ α) (hPole : ReflectionPoleFree γ α) (m : ℕ) :
    -(reflectionExponent γ α) ≠ -(m : ℝ) := fun hm => by
  rcases m with _ | n
  · simp only [Nat.cast_zero, neg_zero, neg_eq_zero] at hm; linarith
  · exact hPole n (by linarith)

/-- On the physical interval off the Gamma poles the DOZZ coefficient does not vanish. -/
theorem reflectionDOZZ_ofReal_ne_zero (γ μ α : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α) :
    reflectionDOZZ γ μ (α : ℂ) ≠ 0 := by
  obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range γ α hγ hα
  obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ hα
  rw [reflectionDOZZ_ofReal γ μ α hγ hγ2 hμ, Complex.ofReal_ne_zero]
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.2 (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) _).ne')
      (div_ne_zero (realGamma_neg_neg ht0 ht1).ne (Real.Gamma_pos_of_pos ht0).ne'))
    (div_ne_zero (Real.Gamma_ne_zero (neg_reflectionExponent_ne_neg_nat hp hPole))
      (Real.Gamma_pos_of_pos hp).ne')

/-- On the physical interval off the Gamma poles, the probabilistic coefficient divided by the
DOZZ coefficient is the explicit ratio. -/
theorem reflectionR_div_reflectionDOZZ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ μ α : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hα : γ / 2 < α ∧ α < Q γ)
    (hPole : ReflectionPoleFree γ α) :
    (reflectionR P γ μ α B Z : ℂ) / reflectionDOZZ γ μ (α : ℂ) =
      (reflectionDOZZRatio γ μ α (reflectionBarR P γ α B Z) : ℂ) := by
  obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range γ α hγ hα
  obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ hα
  have hbp := (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) (reflectionExponent γ α)).ne'
  have hGt := (Real.Gamma_pos_of_pos ht0).ne'
  have hGn := (realGamma_neg_neg ht0 ht1).ne
  have hGp := (Real.Gamma_pos_of_pos hp).ne'
  have hGnp := Real.Gamma_ne_zero (neg_reflectionExponent_ne_neg_nat hp hPole)
  rw [reflectionDOZZ_ofReal γ μ α hγ hγ2 hμ, ← Complex.ofReal_div]
  congr 1; unfold reflectionR reflectionDOZZRatio; field_simp

/-- The explicit ratio is positive when the unit-volume moment is. -/
theorem reflectionDOZZRatio_pos (γ μ α Rbar : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : γ / 2 < α ∧ α < Q γ) (hR : 0 < Rbar) :
    0 < reflectionDOZZRatio γ μ α Rbar := by
  obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range γ α hγ hα
  obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ hα
  unfold reflectionDOZZRatio
  exact div_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hμ _)) hp) hR)
      (Real.Gamma_pos_of_pos hp)) (Real.Gamma_pos_of_pos ht0))
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) _) (realGamma_neg_neg ht0 ht1))

/-- The explicit ratio is continuous along a continuous moment on the physical interval. -/
theorem continuousOn_reflectionDOZZRatio (γ μ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioo (γ / 2) (Q γ))) :
    ContinuousOn (fun α => reflectionDOZZRatio γ μ α (f α)) (Set.Ioo (γ / 2) (Q γ)) := by
  have hb := dozzBase_pos hγ hγ2 hμ
  have hp : Continuous (fun α : ℝ => reflectionExponent γ α) := by unfold reflectionExponent; fun_prop
  have ht : Continuous (fun α : ℝ => γ * (Q γ - α) / 2) := by fun_prop
  have hmem (α : ℝ) (hα : α ∈ Set.Ioo (γ / 2) (Q γ)) := reflectionGammaArg_mem_Ioo hγ hα
  have hGc (g : ℝ → ℝ) (hg : Continuous g) (hng : ∀ α ∈ Set.Ioo (γ / 2) (Q γ), ∀ m : ℕ, g α ≠ -m) :
      ContinuousOn (fun α => Real.Gamma (g α)) (Set.Ioo (γ / 2) (Q γ)) := fun α hα =>
    (Real.differentiableAt_Gamma (hng α hα)).continuousAt.comp_continuousWithinAt (hg.continuousOn α hα)
  unfold reflectionDOZZRatio
  refine ContinuousOn.div
    ((((((continuous_const.rpow hp fun _ => Or.inl hμ.ne').neg.continuousOn.mul hp.continuousOn).mul hf).mul
      (hGc _ hp fun α hα m => by linarith [(reflectionExponent_in_subcritical_range γ α hγ hα).2.1, Nat.cast_nonneg (α := ℝ) m])).mul
      (hGc _ ht fun α hα m => by linarith [(hmem α hα).1, Nat.cast_nonneg (α := ℝ) m])))
    ((continuous_const.rpow hp fun _ => Or.inl hb.ne').continuousOn.mul
      (hGc _ ht.neg fun α hα m hm =>
        (realGamma_neg_neg (hmem α hα).1 (hmem α hα).2).ne (by rw [hm, Real.Gamma_neg_nat_eq_zero])))
    fun α hα => mul_ne_zero (Real.rpow_pos_of_pos hb _).ne' (realGamma_neg_neg (hmem α hα).1 (hmem α hα).2).ne

/-- Every real punctured neighborhood of a charge is free of reflection poles. -/
theorem reflectionPoleFree_eventually_nhdsNE {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ∀ᶠ y : ℝ in 𝓝[≠] x, ReflectionPoleFree γ y := by
  have hcont : Continuous (fun α : ℝ => reflectionExponent γ α) := by unfold reflectionExponent; fun_prop
  have hnear : ∀ᶠ y : ℝ in 𝓝[≠] x, |reflectionExponent γ y - reflectionExponent γ x| < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds <|
      ((hcont.tendsto x).eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun _ hy => by simpa [Real.dist_eq] using hy
  by_cases hbad : ∃ y₀ : ℝ, y₀ ≠ x ∧
      |reflectionExponent γ y₀ - reflectionExponent γ x| < 1 / 2 ∧ ¬ ReflectionPoleFree γ y₀
  · obtain ⟨y₀, hy₀x, hy₀near, hy₀pole⟩ := hbad
    unfold ReflectionPoleFree at hy₀pole; push Not at hy₀pole
    obtain ⟨n₀, hn₀⟩ := hy₀pole
    filter_upwards [hnear, eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hy₀x.symm)] with y hy hyy₀ n hn
    have hclose : |((n : ℤ) : ℝ) - ((n₀ : ℤ) : ℝ)| < 1 := by
      have h1 : |reflectionExponent γ y - reflectionExponent γ y₀| < 1 := by
        have := abs_sub_le (reflectionExponent γ y) (reflectionExponent γ x) (reflectionExponent γ y₀)
        rw [abs_sub_comm (reflectionExponent γ x)] at this; linarith
      rw [hn, hn₀] at h1; push_cast at h1 ⊢; simpa using h1
    have hnn : n = n₀ := by
      have h'' : |(n : ℤ) - n₀| < 1 := by exact_mod_cast hclose
      rw [abs_lt] at h''; exact_mod_cast (by omega : (n : ℤ) = n₀)
    subst hnn
    have hinj := hn.trans hn₀.symm
    simp only [reflectionExponent] at hinj; field_simp at hinj; exact hyy₀ (by linarith)
  · push Not at hbad
    exact (hnear.and eventually_mem_nhdsWithin).mono fun y ⟨hy, hyx⟩ => hbad y hyx hy

/-- Off the poles, the probabilistic coefficient formula is continuous wherever the unit-volume
moment is. -/
theorem continuousAt_reflectionR_formula {γ μ α : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α) {rb : ℝ → ℝ}
    (hrb : ContinuousAt rb α) :
    ContinuousAt (fun y : ℝ => μ ^ (reflectionExponent γ y) *
      Real.Gamma (-(reflectionExponent γ y)) * reflectionExponent γ y * rb y) α := by
  have hp : ContinuousAt (fun y : ℝ => reflectionExponent γ y) α := by unfold reflectionExponent; fun_prop
  have hpos := (reflectionExponent_in_subcritical_range γ α hγ hα).2.1
  exact ((((Real.continuousAt_const_rpow hμ.ne').comp hp).mul
    (ContinuousAt.comp (g := Real.Gamma)
      (Real.differentiableAt_Gamma (neg_reflectionExponent_ne_neg_nat hpos hPole)).continuousAt hp.neg)).mul
    hp).mul hrb

/-- Off the poles, the DOZZ coefficient is continuous along real charges. -/
theorem continuousAt_reflectionDOZZ_ofReal {γ μ α : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hμ : 0 < μ) (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α) :
    ContinuousAt (fun y : ℝ => reflectionDOZZ γ μ (y : ℂ)) α := by
  rw [show (fun y : ℝ => reflectionDOZZ γ μ (y : ℂ)) = fun y =>
      ((-(dozzBase γ μ ^ reflectionExponent γ y) *
        (Real.Gamma (-(γ * (Q γ - y) / 2)) / Real.Gamma (γ * (Q γ - y) / 2)) *
        (Real.Gamma (-reflectionExponent γ y) / Real.Gamma (reflectionExponent γ y)) : ℝ) : ℂ) from
    funext fun y => reflectionDOZZ_ofReal γ μ y hγ hγ2 hμ]
  refine Complex.continuous_ofReal.continuousAt.comp ?_
  have hp : ContinuousAt (fun y : ℝ => reflectionExponent γ y) α := by unfold reflectionExponent; fun_prop
  have ht : ContinuousAt (fun y : ℝ => γ * (Q γ - y) / 2) α := by fun_prop
  have hpos := (reflectionExponent_in_subcritical_range γ α hγ hα).2.1
  have htα := reflectionGammaArg_mem_Ioo hγ hα
  have hG1 : ContinuousAt (fun y : ℝ => Real.Gamma (-(γ * (Q γ - y) / 2))) α :=
    ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma fun m hm =>
      (realGamma_neg_neg htα.1 htα.2).ne (by rw [hm, Real.Gamma_neg_nat_eq_zero])).continuousAt ht.neg
  have hG2 : ContinuousAt (fun y : ℝ => Real.Gamma (γ * (Q γ - y) / 2)) α :=
    ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma fun m => by
      linarith [htα.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt ht
  have hG3 : ContinuousAt (fun y : ℝ => Real.Gamma (-reflectionExponent γ y)) α :=
    ContinuousAt.comp (g := Real.Gamma)
      (Real.differentiableAt_Gamma (neg_reflectionExponent_ne_neg_nat hpos hPole)).continuousAt hp.neg
  have hG4 : ContinuousAt (fun y : ℝ => Real.Gamma (reflectionExponent γ y)) α :=
    ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma fun m => by
      linarith [hpos, Nat.cast_nonneg (α := ℝ) m]).continuousAt hp
  exact (((Real.continuousAt_const_rpow (dozzBase_pos hγ hγ2 hμ).ne').comp hp).neg.mul
    (hG1.div hG2 (Real.Gamma_pos_of_pos htα.1).ne')).mul
    (hG3.div hG4 (Real.Gamma_pos_of_pos hpos).ne')

end DOZZ.Proofs
