/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Gluing.BandNear

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-!
# Continuation of identities along real segments

The dual shift of the reflection coefficient is obtained by continuing identities between products
of meromorphic factors (structure constants, reflection coefficients, `l`-functions) along real
segments of convex domains of charges. This file collects the general tools:

* `eq_at_one_of_segment`: two functions meromorphic on an open set containing the real segment
  `[0, 1]` which agree just to the right of `0` agree at `1`, where both are analytic;
* convexity of the extended Seiberg domain along segments;
* analyticity of `Γ`, `l` and `1/l` at real points off their poles, and of compositions;
* genericity: a meromorphic function is analytic at all real points near a given point, except
  possibly the point itself.
-/

/-! ### The segment identity theorem -/

/-- **Segment continuation.** Two functions meromorphic on a set containing the real
segment `[0, 1]`, which agree at the real points just to the right of `0`, agree at `1` when both
are analytic there. -/
theorem eq_at_one_of_segment {F G : ℂ → ℂ} {U : Set ℂ}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U)
    (hF : MeromorphicOn F U) (hG : MeromorphicOn G U)
    (hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t)
    (hF1 : AnalyticAt ℂ F 1) (hG1 : AnalyticAt ℂ G 1) : F 1 = G 1 := by
  have h0U : 0 ∈ U := hseg 0 le_rfl zero_le_one
  have hWU : connectedComponentIn U 0 ⊆ U := connectedComponentIn_subset U _
  have h1W : 1 ∈ connectedComponentIn U 0 := by
    have h :=
      (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (image_subset_iff.mpr fun s hs => hseg s hs.1 hs.2) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rwa [Complex.ofReal_one] at h
  have hev := ShiftGluing.meromorphicOn_eventuallyEq_of_frequently (hF.mono_set hWU) (hG.mono_set hWU)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn h0U) h1W (by
      exact (tendsto_ofReal_nhdsNE_slice 0).frequently (hstart.frequently.filter_mono (nhdsWithin_mono _ fun x hx => hx.ne')))
  exact eq_of_eventuallyEq_nhdsNE_of_continuousAt hev hF1.continuousAt hG1.continuousAt

/-- Points of a real segment, as complex affine functions of the parameter. -/
def segC (a b : ℝ) (t : ℂ) : ℂ := (a : ℂ) + t * ((b : ℂ) - a)

theorem segC_ofReal (a b t : ℝ) : segC a b t = (a + t * (b - a) : ℝ) := by
  unfold segC
  push_cast
  ring

theorem segC_one (a b : ℝ) : segC a b 1 = b := by
  unfold segC
  ring

theorem differentiable_segC (a b : ℝ) : Differentiable ℂ (segC a b) := by
  unfold segC
  fun_prop

theorem analyticAt_segC (a b : ℝ) (t : ℂ) : AnalyticAt ℂ (segC a b) t :=
  (differentiable_segC a b).analyticAt t

/-- Real points of a segment near its start. -/
theorem eventually_segC_mem {a b : ℝ} {N : Set ℝ} (hN : IsOpen N) (ha : a ∈ N) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t * (b - a) ∈ N := by
  refine nhdsWithin_le_nhds ((Continuous.continuousAt ?_) |>.preimage_mem_nhds (by simpa using hN.mem_nhds ha))
  fun_prop

/-! ### Convexity of the extended Seiberg domain -/

theorem add_mul_sub_lt_of_lt {x y c t : ℝ} (hx : x < c) (hy : y < c) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : x + t * (y - x) < c := by
  have h1 : (1 - t) * x ≤ (1 - t) * c := mul_le_mul_of_nonneg_left hx.le (by linarith)
  have hrw : x + t * (y - x) = (1 - t) * x + t * y := by ring
  rcases eq_or_lt_of_le ht0 with h | h
  · grind
  · have h2 : t * y < t * c := mul_lt_mul_of_pos_left hy h
    linarith

/-- The linear conditions behind the extended Seiberg bounds. -/
theorem extendedSeiberg3_linear {γ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ)
    (h : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    α₁ < Q γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧ 2 * Q γ - (α₁ + α₂ + α₃) < 4 / γ ∧
      2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₁) ∧
      2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₂) ∧
      2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₃) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  conv at h₄ => lhs; equals (2 * Q γ - (α₁ + α₂ + α₃)) / γ =>
    unfold sExp
    ring
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at h₄
  obtain ⟨k₀, k₁, k₂, k₃⟩ := h₄
  refine ⟨h₁, h₂, h₃, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hγ] at k₀
    rwa [show 4 / γ ^ 2 * γ = 4 / γ by field_simp] at k₀
  · rw [div_lt_iff₀ hγ] at k₁
    rwa [show 2 / γ * (Q γ - α₁) * γ = 2 * (Q γ - α₁) by field_simp] at k₁
  · rw [div_lt_iff₀ hγ] at k₂
    rwa [show 2 / γ * (Q γ - α₂) * γ = 2 * (Q γ - α₂) by field_simp] at k₂
  · rw [div_lt_iff₀ hγ] at k₃
    rwa [show 2 / γ * (Q γ - α₃) * γ = 2 * (Q γ - α₃) by field_simp] at k₃

/-- **The extended Seiberg domain is convex.** -/
theorem extendedSeiberg3_segment {γ a₁ a₂ a₃ b₁ b₂ b₃ t : ℝ} (hγ : 0 < γ)
    (ha : ExtendedSeiberg3 γ a₁ a₂ a₃) (hb : ExtendedSeiberg3 γ b₁ b₂ b₃) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ExtendedSeiberg3 γ (a₁ + t * (b₁ - a₁)) (a₂ + t * (b₂ - a₂)) (a₃ + t * (b₃ - a₃)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := extendedSeiberg3_linear hγ ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := extendedSeiberg3_linear hγ hb
  refine extendedSeiberg3_of_lt hγ (add_mul_sub_lt_of_lt a1 b1 ht0 ht1)
    (add_mul_sub_lt_of_lt a2 b2 ht0 ht1) (add_mul_sub_lt_of_lt a3 b3 ht0 ht1) ?_ ?_ ?_ ?_
  · have h := add_mul_sub_lt_of_lt (sub_neg.mpr a4) (sub_neg.mpr b4) ht0 ht1
    have e : 2 * Q γ - (a₁ + t * (b₁ - a₁) + (a₂ + t * (b₂ - a₂)) + (a₃ + t * (b₃ - a₃))) -
        4 / γ = 2 * Q γ - (a₁ + a₂ + a₃) - 4 / γ + t * (2 * Q γ - (b₁ + b₂ + b₃) - 4 / γ -
          (2 * Q γ - (a₁ + a₂ + a₃) - 4 / γ)) := by ring
    linarith
  · have h := add_mul_sub_lt_of_lt (sub_neg.mpr a5) (sub_neg.mpr b5) ht0 ht1
    have e : 2 * Q γ - (a₁ + t * (b₁ - a₁) + (a₂ + t * (b₂ - a₂)) + (a₃ + t * (b₃ - a₃))) -
        2 * (Q γ - (a₁ + t * (b₁ - a₁))) = 2 * Q γ - (a₁ + a₂ + a₃) - 2 * (Q γ - a₁) +
          t * (2 * Q γ - (b₁ + b₂ + b₃) - 2 * (Q γ - b₁) -
            (2 * Q γ - (a₁ + a₂ + a₃) - 2 * (Q γ - a₁))) := by ring
    linarith
  · have h := add_mul_sub_lt_of_lt (sub_neg.mpr a6) (sub_neg.mpr b6) ht0 ht1
    linarith
  · have h := add_mul_sub_lt_of_lt (sub_neg.mpr a7) (sub_neg.mpr b7) ht0 ht1
    linarith

/-! ### Analyticity of `Γ`, `l` and `1/l` -/

/-- `Γ` is analytic off the non-positive integers. -/
theorem analyticAt_Gamma_of_ne {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    AnalyticAt ℂ Complex.Gamma s := by
  have h2 := (Complex.differentiable_one_div_Gamma.analyticAt _).inv (inv_ne_zero (Complex.Gamma_ne_zero hs))
  have hfun : (fun u => (Complex.Gamma u)⁻¹)⁻¹ = Complex.Gamma := by
    funext u
    simp
  rwa [hfun] at h2

/-- `Γ` is analytic at positive reals. -/
theorem analyticAt_Gamma_ofReal_pos {r : ℝ} (hr : 0 < r) : AnalyticAt ℂ Complex.Gamma r := by
  refine analyticAt_Gamma_of_ne fun n hn => ?_
  have h : r = -n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- `Γ` is analytic on `(-1, 0)`. -/
theorem analyticAt_Gamma_ofReal_neg_one_lt {r : ℝ} (h1 : -1 < r) (h2 : r < 0) :
    AnalyticAt ℂ Complex.Gamma r := by
  refine analyticAt_Gamma_of_ne fun n hn => ?_
  have h : r = -n := by exact_mod_cast hn
  rcases Nat.lt_or_ge n 1 with hn1 | hn1
  · interval_cases n
    simp only [Nat.cast_zero, neg_zero] at h
    linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith

/-- `l ∘ f` is analytic where `f` is and `Γ` is analytic at the value. -/
theorem analyticAt_lFun_comp {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t)
    (hΓ : AnalyticAt ℂ Complex.Gamma (f t)) : AnalyticAt ℂ (fun s => lFun (f s)) t := by
  have h1 :=
    AnalyticAt.comp_of_eq (g := Complex.Gamma) (f := f) hΓ hf rfl
  have h2 :=
    AnalyticAt.comp_of_eq (g := fun u => (Complex.Gamma u)⁻¹) (f := fun s => 1 - f s)
      (Complex.differentiable_one_div_Gamma.analyticAt _) (analyticAt_const.sub hf) rfl
  conv => arg 2; ext s; unfold lFun; rw [div_eq_mul_inv]
  fun_prop

/-- `1/(l ∘ f)` is analytic where `f` is and `Γ` is analytic at `1 - f`. -/
theorem analyticAt_inv_lFun_comp {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t)
    (hΓ : AnalyticAt ℂ Complex.Gamma (1 - f t)) :
    AnalyticAt ℂ (fun s => (lFun (f s))⁻¹) t := by
  have h1 :=
    AnalyticAt.comp_of_eq hΓ
      (analyticAt_const.sub hf) rfl
  have h2 :=
    AnalyticAt.comp_of_eq
      (Complex.differentiable_one_div_Gamma.analyticAt _) hf rfl
  conv => arg 2; ext s; unfold lFun; rw [inv_div, div_eq_mul_inv]
  fun_prop

/-- `l ∘ f` is meromorphic where `f` is analytic. -/
theorem meromorphicAt_lFun_comp' {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t) :
    MeromorphicAt (fun s => lFun (f s)) t := by
  exact ((Meromorphic.Gamma _).comp_analyticAt hf).fun_div ((Meromorphic.Gamma _).comp_analyticAt (analyticAt_const.sub hf))

/-! ### The continued structure constant along lines, with the `Γ` condition in analytic form -/

/-- **The continued structure constant is analytic** along analytic charge curves at points
where `Γ` is analytic at `s`. -/
theorem analyticAt_structureConstantH_comp' {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)}
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) {γ μ : ℝ} (hμ : 0 < μ)
    {ℓ : ℂ → Fin 3 → ℂ} (hℓ : Differentiable ℂ ℓ) {t : ℂ} (ht : ℓ t ∈ V)
    (hs : AnalyticAt ℂ Complex.Gamma (sExpC γ (ℓ t))) :
    AnalyticAt ℂ (fun t => structureConstantH f γ μ (ℓ t)) t := by
  have hfa := (hf.comp hℓ.differentiableOn fun _ hx => hx).analyticAt ((hV.preimage hℓ.continuous).mem_nhds ht)
  have hsa : AnalyticAt ℂ (fun t => sExpC γ (ℓ t)) t := ((((((differentiable_pi.mp hℓ) 0).analyticAt t).add (((differentiable_pi.mp hℓ) 1).analyticAt t)).add (((differentiable_pi.mp hℓ) 2).analyticAt t)).sub analyticAt_const).div_const
  exact ((analyticAt_const.cpow hsa.neg (Complex.ofReal_mem_slitPlane.mpr hμ)).mul (AnalyticAt.comp_of_eq hs hsa rfl)).mul hfa

/-! ### Genericity -/

/-- **Genericity along a real direction.** A function meromorphic at `z₀` is analytic at
`z₀ + u a` for all real `u ≠ 0` near `0`, when `a ≠ 0`. -/
theorem eventually_analyticAt_affine {φ : ℂ → ℂ} {z₀ a : ℂ} (hφ : MeromorphicAt φ z₀)
    (ha : a ≠ 0) : ∀ᶠ u : ℝ in 𝓝[≠] 0, AnalyticAt ℂ φ (z₀ + u * a) := by
  refine Tendsto.eventually ?_ hφ.eventually_analyticAt
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous fun u : ℝ => z₀ + u * a := by fun_prop
    have h0 := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, mul_eq_zero,
      Complex.ofReal_eq_zero, not_or]
    exact ⟨hu, ha⟩

/-! ### Openness along curves -/

/-- An analyticity condition at a continuous function of a real parameter persists nearby. -/
theorem eventually_analyticAt_comp {g : ℂ → ℂ} {φ : ℝ → ℂ} {t₀ : ℝ} (hφ : ContinuousAt φ t₀)
    (h : AnalyticAt ℂ g (φ t₀)) : ∀ᶠ t in 𝓝 t₀, AnalyticAt ℂ g (φ t) :=
  hφ.preimage_mem_nhds h.eventually_analyticAt

/-- The extended Seiberg bounds persist along continuous curves. -/
theorem eventually_extendedSeiberg3 {γ : ℝ} {f₁ f₂ f₃ : ℝ → ℝ} {t₀ : ℝ}
    (h₁ : ContinuousAt f₁ t₀) (h₂ : ContinuousAt f₂ t₀) (h₃ : ContinuousAt f₃ t₀)
    (h : ExtendedSeiberg3 γ (f₁ t₀) (f₂ t₀) (f₃ t₀)) :
    ∀ᶠ t in 𝓝 t₀, ExtendedSeiberg3 γ (f₁ t) (f₂ t) (f₃ t) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := h
  filter_upwards [h₁.eventually_lt continuousAt_const k₁, h₂.eventually_lt continuousAt_const k₂,
    h₃.eventually_lt continuousAt_const k₃, ((((h₁.add h₂).add h₃).sub continuousAt_const).div_const _).neg.eventually_lt (continuousAt_const.min ((continuousAt_const.mul (continuousAt_const.sub h₁)).min
      ((continuousAt_const.mul (continuousAt_const.sub h₂)).min
        (continuousAt_const.mul (continuousAt_const.sub h₃))))) k₄] with t a₁ a₂ a₃ a₄
  exact ⟨a₁, a₂, a₃, a₄⟩

/-- Real affine parametrizations leave a point along the punctured filter. -/
theorem tendsto_affine_nhdsNE {z₀ a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun u : ℝ => z₀ + u * a) (𝓝[≠] 0) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous fun u : ℝ => z₀ + u * a := by fun_prop
    have h0 := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, mul_eq_zero,
      Complex.ofReal_eq_zero, not_or]
    exact ⟨hu, ha⟩

/-- A punctured-germ property at a real point pulls back along `u ↦ x₀ + s u`, `s ≠ 0`. -/
theorem eventually_ofReal_affine {p : ℂ → Prop} {x₀ s : ℝ} (hs : s ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] x₀, p z) : ∀ᶠ u : ℝ in 𝓝[≠] 0, p (x₀ + u * s : ℝ) := by
  filter_upwards [(tendsto_affine_nhdsNE (Complex.ofReal_ne_zero.mpr hs)).eventually h] with u hu
  simpa using hu

/-!
# Analyticity of the γ/2 shift coefficient

The total γ/2 shift coefficient `𝒜(z, b, c) = shiftCoeffA γ (γ/2) z b c` is a quotient of seven
`l`-factors. It is analytic along an analytic charge curve wherever `Γ` is analytic at the four
numerator arguments other than the constant `-γ²/4` and at `1 - y` for the three denominator
arguments `y` (`ShiftCoeffGood`). At real charges these are positivity conditions.
-/

/-- Analyticity conditions for the γ/2 shift coefficient `𝒜(z, b, c)`: `Γ` is analytic at the
non-constant numerator arguments and at one minus each denominator argument. -/
def ShiftCoeffGood (γ : ℝ) (z b c : ℂ) : Prop :=
  AnalyticAt ℂ Complex.Gamma ((γ : ℂ) / 2 * z) ∧
    AnalyticAt ℂ Complex.Gamma ((γ : ℂ) / 2 * z - ((γ : ℂ) / 2) ^ 2) ∧
    AnalyticAt ℂ Complex.Gamma ((γ : ℂ) / 2 / 2 * ((z + b + c) - 2 * z - (γ : ℂ) / 2)) ∧
    AnalyticAt ℂ Complex.Gamma (1 - (γ : ℂ) / 2 / 2 * ((z + b + c) - (γ : ℂ) / 2 - 2 * Q γ)) ∧
    AnalyticAt ℂ Complex.Gamma (1 - (γ : ℂ) / 2 / 2 * ((z + b + c) - 2 * c - (γ : ℂ) / 2)) ∧
    AnalyticAt ℂ Complex.Gamma (1 - (γ : ℂ) / 2 / 2 * ((z + b + c) - 2 * b - (γ : ℂ) / 2))

/-- **The γ/2 shift coefficient is analytic along analytic charge curves** where
`ShiftCoeffGood` holds. -/
theorem analyticAt_shiftCoeffA_comp {γ : ℝ} {f₁ f₂ f₃ : ℂ → ℂ} {t : ℂ}
    (h₁ : AnalyticAt ℂ f₁ t) (h₂ : AnalyticAt ℂ f₂ t) (h₃ : AnalyticAt ℂ f₃ t)
    (hg : ShiftCoeffGood γ (f₁ t) (f₂ t) (f₃ t)) :
    AnalyticAt ℂ (fun s => shiftCoeffA γ (γ / 2) (f₁ s) (f₂ s) (f₃ s)) t := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := hg
  have hfun : (fun s => shiftCoeffA γ (γ / 2) (f₁ s) (f₂ s) (f₃ s)) = fun s =>
      lFun (-(γ / 2) ^ 2) * lFun (γ / 2 * f₁ s) *
        lFun (γ / 2 * f₁ s - (γ / 2) ^ 2) *
        lFun (γ / 2 / 2 * ((f₁ s + f₂ s + f₃ s) - 2 * f₁ s - γ / 2)) *
        (lFun (γ / 2 / 2 * ((f₁ s + f₂ s + f₃ s) - γ / 2 - 2 * Q γ)))⁻¹ *
        (lFun (γ / 2 / 2 * ((f₁ s + f₂ s + f₃ s) - 2 * f₃ s - γ / 2)))⁻¹ *
        (lFun (γ / 2 / 2 * ((f₁ s + f₂ s + f₃ s) - 2 * f₂ s - γ / 2)))⁻¹ := by
    funext s
    unfold shiftCoeffA
    ring
  rw [hfun]
  have a₁ : AnalyticAt ℂ (fun s => lFun (γ / 2 * f₁ s)) t :=
    analyticAt_lFun_comp (analyticAt_const.mul h₁) g₁
  have a₂ : AnalyticAt ℂ (fun s => lFun (γ / 2 * f₁ s - (γ / 2) ^ 2)) t :=
    analyticAt_lFun_comp
      ((analyticAt_const.mul h₁).sub analyticAt_const) g₂
  have a₃ : AnalyticAt ℂ (fun s => lFun (γ / 2 / 2 *
      ((f₁ s + f₂ s + f₃ s) - 2 * f₁ s - γ / 2))) t :=
    analyticAt_lFun_comp
     
      (analyticAt_const.mul ((((h₁.add h₂).add h₃).sub (analyticAt_const.mul h₁)).sub
        analyticAt_const)) g₃
  have a₄ :=
    analyticAt_inv_lFun_comp
     
      (analyticAt_const.mul ((((h₁.add h₂).add h₃).sub analyticAt_const).sub
        analyticAt_const)) g₄
  have a₅ :=
    analyticAt_inv_lFun_comp
     
      (analyticAt_const.mul ((((h₁.add h₂).add h₃).sub (analyticAt_const.mul h₃)).sub
        analyticAt_const)) g₅
  have a₆ :=
    analyticAt_inv_lFun_comp
     
      (analyticAt_const.mul ((((h₁.add h₂).add h₃).sub (analyticAt_const.mul h₂)).sub
        analyticAt_const)) g₆
  fun_prop

/-- **The γ/2 shift coefficient is meromorphic along analytic charge curves.** -/
theorem meromorphicAt_shiftCoeffA_comp {γ : ℝ} {f₁ f₂ f₃ : ℂ → ℂ} {t : ℂ}
    (h₁ : AnalyticAt ℂ f₁ t) (h₂ : AnalyticAt ℂ f₂ t) (h₃ : AnalyticAt ℂ f₃ t) :
    MeromorphicAt (fun s => shiftCoeffA γ (γ / 2) (f₁ s) (f₂ s) (f₃ s)) t := by
  unfold shiftCoeffA
  refine (((((meromorphicAt_lFun_comp' analyticAt_const).fun_mul
    (meromorphicAt_lFun_comp' (analyticAt_const.mul h₁))).fun_mul
    (meromorphicAt_lFun_comp' ((analyticAt_const.mul h₁).sub analyticAt_const))).fun_mul
    (meromorphicAt_lFun_comp' (analyticAt_const.mul ((((h₁.add h₂).add h₃).sub
      (analyticAt_const.mul h₁)).sub analyticAt_const)))).fun_div
    (((meromorphicAt_lFun_comp' (analyticAt_const.mul ((((h₁.add h₂).add h₃).sub
      analyticAt_const).sub analyticAt_const))).fun_mul
    (meromorphicAt_lFun_comp' (analyticAt_const.mul ((((h₁.add h₂).add h₃).sub
      (analyticAt_const.mul h₃)).sub analyticAt_const)))).fun_mul
    (meromorphicAt_lFun_comp' (analyticAt_const.mul ((((h₁.add h₂).add h₃).sub
      (analyticAt_const.mul h₂)).sub analyticAt_const)))))

/-- **`ShiftCoeffGood` at real charges from positivity** of the six real arguments. -/
theorem shiftCoeffGood_ofReal {γ z b c : ℝ} (h₁ : 0 < γ / 2 * z)
    (h₂ : 0 < γ / 2 * z - (γ / 2) ^ 2)
    (h₃ : 0 < γ / 2 / 2 * ((z + b + c) - 2 * z - γ / 2))
    (h₄ : 0 < 1 - γ / 2 / 2 * ((z + b + c) - γ / 2 - 2 * Q γ))
    (h₅ : 0 < 1 - γ / 2 / 2 * ((z + b + c) - 2 * c - γ / 2))
    (h₆ : 0 < 1 - γ / 2 / 2 * ((z + b + c) - 2 * b - γ / 2)) :
    ShiftCoeffGood γ z b c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert analyticAt_Gamma_ofReal_pos h₁ using 1
    push_cast
    ring
  · convert analyticAt_Gamma_ofReal_pos h₂ using 1
    push_cast
    ring
  · convert analyticAt_Gamma_ofReal_pos h₃ using 1
    push_cast
    ring
  · convert analyticAt_Gamma_ofReal_pos h₄ using 1
    push_cast
    ring
  · convert analyticAt_Gamma_ofReal_pos h₅ using 1
    push_cast
    ring
  · convert analyticAt_Gamma_ofReal_pos h₆ using 1
    push_cast
    ring

/-- **`ShiftCoeffGood` at a real point `(x - γ/2, b, c)` from linear inequalities.** -/
theorem shiftCoeffGood_of_lt {γ x b c : ℝ} (hγ : 0 < γ) (h₂ : γ < x) (h₃ : x < b + c)
    (h₄ : x - γ + b + c - 2 * Q γ < 4 / γ) (h₅ : x - γ + b - c < 4 / γ)
    (h₆ : x - γ + c - b < 4 / γ) :
    ShiftCoeffGood γ (x - γ / 2) b c := by
  conv => arg 2; equals ((x - γ / 2 : ℝ) : ℂ) => push_cast; ring
  have hq : 0 < γ / 4 := by positivity
  have hone : γ / 4 * (4 / γ) = 1 := by field_simp
  refine shiftCoeffGood_ofReal ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- `ShiftCoeffGood` persists along continuous curves. -/
theorem eventually_shiftCoeffGood {γ : ℝ} {f₁ f₂ f₃ : ℝ → ℂ} {t₀ : ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    (h : ShiftCoeffGood γ (f₁ t₀) (f₂ t₀) (f₃ t₀)) :
    ∀ᶠ t in 𝓝 t₀, ShiftCoeffGood γ (f₁ t) (f₂ t) (f₃ t) := by
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := h
  filter_upwards [eventually_analyticAt_comp (φ := fun t => (γ : ℂ) / 2 * f₁ t)
      (by fun_prop) k₁,
    eventually_analyticAt_comp (φ := fun t => (γ : ℂ) / 2 * f₁ t - ((γ : ℂ) / 2) ^ 2)
      (by fun_prop) k₂,
    eventually_analyticAt_comp
      (φ := fun t => (γ : ℂ) / 2 / 2 * ((f₁ t + f₂ t + f₃ t) - 2 * f₁ t - (γ : ℂ) / 2))
      (by fun_prop) k₃,
    eventually_analyticAt_comp
      (φ := fun t => 1 - γ / 2 / 2 * ((f₁ t + f₂ t + f₃ t) - γ / 2 - 2 * Q γ))
      (by fun_prop) k₄,
    eventually_analyticAt_comp
      (φ := fun t => 1 - γ / 2 / 2 * ((f₁ t + f₂ t + f₃ t) - 2 * f₃ t - γ / 2))
      (by fun_prop) k₅,
    eventually_analyticAt_comp
      (φ := fun t => 1 - γ / 2 / 2 * ((f₁ t + f₂ t + f₃ t) - 2 * f₂ t - γ / 2))
      (by fun_prop) k₆] with t a₁ a₂ a₃ a₄ a₅ a₆
  exact ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩

/-!
# Factors along real segments of charges

Along a real segment of charge triples `t ↦ p + t (q - p)`, complexified in `t`:

* the continued structure constant `C_f` is meromorphic on the preimage of the holomorphy domain,
  equals the physical structure constant at real parameters in the extended Seiberg domain, and is
  analytic at `t = 1` when `Γ` is analytic at `s(q)`;
* a strip-meromorphic function composed with a real segment is meromorphic on the preimage of the
  strip, which contains every real parameter.
-/

/-- A complexified real segment of charge triples. -/
def segT (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (t : ℂ) : Fin 3 → ℂ :=
  ![segC a₀ a₁ t, segC b₀ b₁ t, segC c₀ c₁ t]

theorem differentiable_segT (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    Differentiable ℂ (segT a₀ a₁ b₀ b₁ c₀ c₁) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_segC a₀ a₁
  · exact differentiable_segC b₀ b₁
  · exact differentiable_segC c₀ c₁

theorem vec3_ofReal (a b c : ℝ) :
    (![a, b, c] : Fin 3 → ℂ) = complexifyNCharges ![a, b, c] := by
  funext i
  fin_cases i <;> simp [complexifyNCharges]

theorem segT_ofReal (a₀ a₁ b₀ b₁ c₀ c₁ t : ℝ) :
    segT a₀ a₁ b₀ b₁ c₀ c₁ t =
      complexifyNCharges ![a₀ + t * (a₁ - a₀), b₀ + t * (b₁ - b₀), c₀ + t * (c₁ - c₀)] := by
  simp only [segT, segC_ofReal, vec3_ofReal]

theorem segT_one (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    segT a₀ a₁ b₀ b₁ c₀ c₁ 1 = complexifyNCharges ![a₁, b₁, c₁] := by
  simp [segT, segC_one, vec3_ofReal]

/-- Real points of a segment between two extended Seiberg triples lie in any open set containing
the complexified extended Seiberg domain. -/
theorem segT_mem {γ : ℝ} (hγ : 0 < γ) {V : Set (Fin 3 → ℂ)}
    (hVmem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V)
    {a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} (h₀ : ExtendedSeiberg3 γ a₀ b₀ c₀)
    (h₁ : ExtendedSeiberg3 γ a₁ b₁ c₁) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segT a₀ a₁ b₀ b₁ c₀ c₁ t ∈ V := by
  rw [segT_ofReal]
  exact hVmem _ (extendedSeiberg3_segment hγ h₀ h₁ ht0 ht1)

/-- The continued structure constant at a real point of a segment. -/
theorem segH_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    {γ μ : ℝ} (hμ : 0 < μ) {f : (Fin 3 → ℂ) → ℂ}
    (hfeq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {a₀ a₁ b₀ b₁ c₀ c₁ t : ℝ}
    (h : ExtendedSeiberg3 γ (a₀ + t * (a₁ - a₀)) (b₀ + t * (b₁ - b₀)) (c₀ + t * (c₁ - c₀))) :
    structureConstantH f γ μ (segT a₀ a₁ b₀ b₁ c₀ c₁ (t : ℂ)) =
      (structureConstant P M γ μ (a₀ + t * (a₁ - a₀)) (b₀ + t * (b₁ - b₀))
        (c₀ + t * (c₁ - c₀)) : ℂ) := by
  rw [segT_ofReal]
  exact structureConstantH_complexify P M hμ _ (hfeq _ h)

/-- The continued structure constant at the end of a segment. -/
theorem segH_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    {γ μ : ℝ} (hμ : 0 < μ) {f : (Fin 3 → ℂ) → ℂ}
    (hfeq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} (h : ExtendedSeiberg3 γ a₁ b₁ c₁) :
    structureConstantH f γ μ (segT a₀ a₁ b₀ b₁ c₀ c₁ 1) =
      (structureConstant P M γ μ a₁ b₁ c₁ : ℂ) := by
  rw [segT_one]
  exact structureConstantH_complexify P M hμ _ (hfeq _ h)

/-- The continued structure constant is meromorphic along a segment, on the preimage of the
holomorphy domain. -/
theorem segH_meromorphicOn {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) {γ μ : ℝ} (hμ : 0 < μ) (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    MeromorphicOn (fun t => structureConstantH f γ μ (segT a₀ a₁ b₀ b₁ c₀ c₁ t))
      (segT a₀ a₁ b₀ b₁ c₀ c₁ ⁻¹' V) :=
  meromorphicOn_structureConstantH_comp hV hf hμ (differentiable_segT a₀ a₁ b₀ b₁ c₀ c₁)

/-- The continued structure constant is analytic at the end of a segment when `Γ` is analytic at
the `s`-parameter of the endpoint. -/
theorem segH_analyticAt_one {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) {γ μ : ℝ} (hμ : 0 < μ) {a₀ a₁ b₀ b₁ c₀ c₁ : ℝ}
    (hmem : complexifyNCharges ![a₁, b₁, c₁] ∈ V)
    (hs : AnalyticAt ℂ Complex.Gamma (sExp γ a₁ b₁ c₁)) :
    AnalyticAt ℂ (fun t => structureConstantH f γ μ (segT a₀ a₁ b₀ b₁ c₀ c₁ t)) 1 := by
  refine analyticAt_structureConstantH_comp' hV hf hμ (differentiable_segT a₀ a₁ b₀ b₁ c₀ c₁)
    (by rw [segT_one]; exact hmem) ?_
  rw [segT_one, sExpC_complexify]
  exact hs

/-- A strip-meromorphic function along a real segment. -/
theorem segR_meromorphicOn {R : ℂ → ℂ} {h : ℝ} (hR : MeromorphicOn R (horizontalStrip h))
    (a₀ a₁ : ℝ) :
    MeromorphicOn (fun t => R (segC a₀ a₁ t)) (segC a₀ a₁ ⁻¹' horizontalStrip h) :=
  fun t ht => (hR _ ht).comp_analyticAt (analyticAt_segC a₀ a₁ t)

/-- A function analytic at the endpoint is analytic along the segment at `t = 1`. -/
theorem segR_analyticAt_one {R : ℂ → ℂ} {a₀ a₁ : ℝ} (hR : AnalyticAt ℂ R a₁) :
    AnalyticAt ℂ (fun t => R (segC a₀ a₁ t)) 1 :=
  AnalyticAt.comp_of_eq hR (analyticAt_segC a₀ a₁ 1) (segC_one a₀ a₁)

/-- Real parameters of a segment map into a strip. -/
theorem segC_mem_horizontalStrip {h : ℝ} (hh : 0 < h) (a₀ a₁ t : ℝ) :
    segC a₀ a₁ t ∈ horizontalStrip h := by
  rw [segC_ofReal]
  exact ofReal_mem_horizontalStrip hh _

/-!
# The first γ/2 structure shift on the whole two-triple extended domain

For spectators near `Q` the first structure shift `C(x) = -𝒜(x - γ/2) C(x - γ)/(πμ)` holds at exact
real points (from `DOZZ.structureConstant_reflected_shift_and_gluing`, `firstShift_exact_of_strip`).
The set of real triples `(x, b, c)` with `(x, b, c)` and `(x - γ, b, c)` both in the extended
Seiberg domain is convex, and both sides are meromorphic along its segments
(`DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain`). Continuing from the near-`Q`
box along a segment gives the shift at every real point of that set where `Γ` is analytic at both
`s`-parameters and the shift coefficient is analytic (`ShiftCoeffGood`). This is the continuation in
the spectators of the gluing lemma ([KRV, Lemma 10.5], first half).
-/

/-- **Continuation of the first structure shift from a box.** If the first structure shift holds
at every real point of an open box containing a point `(x₀, b₀, c₀)` of the two-triple extended
domain, then it holds at every real point `(x, b, c)` of that domain where `Γ` is analytic at both
`s`-parameters and `ShiftCoeffGood` holds. -/
theorem firstShift_of_box {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {xl xu bl bu cl cu : ℝ}
    (hbox : ∀ y b' c' : ℝ, xl < y → y < xu → bl < b' → b' < bu → cl < c' → c' < cu →
      (structureConstant P M γ μ y b' c' : ℂ) = -(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) ((y : ℂ) - γ / 2) b' c' * (structureConstant P M γ μ (y - γ) b' c' : ℂ))
    {x₀ b₀ c₀ : ℝ} (hx₀ : x₀ ∈ Ioo xl xu) (hb₀ : b₀ ∈ Ioo bl bu) (hc₀ : c₀ ∈ Ioo cl cu)
    (hq₀₁ : ExtendedSeiberg3 γ x₀ b₀ c₀) (hq₀₂ : ExtendedSeiberg3 γ (x₀ - γ) b₀ c₀)
    {x b c : ℝ} (h₁ : ExtendedSeiberg3 γ x b c) (h₂ : ExtendedSeiberg3 γ (x - γ) b c)
    (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ x b c))
    (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (x - γ) b c))
    (hA : ShiftCoeffGood γ (x - γ / 2) b c) :
    (structureConstant P M γ μ x b c : ℂ) = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) ((x : ℂ) - γ / 2) b c * (structureConstant P M γ μ (x - γ) b c : ℂ) := by
  set U : Set ℂ := segT x₀ x b₀ b c₀ c ⁻¹' V₃ ∩ segT (x₀ - γ) (x - γ) b₀ b c₀ c ⁻¹' V₃ with hU
  set F : ℂ → ℂ := fun t => structureConstantH f₃ γ μ (segT x₀ x b₀ b c₀ c t) with hF
  set G : ℂ → ℂ := fun t => -(1 / (Real.pi * μ)) *
    shiftCoeffA γ (γ / 2) (segC x₀ x t - γ / 2) (segC b₀ b t) (segC c₀ c t) *
      structureConstantH f₃ γ μ (segT (x₀ - γ) (x - γ) b₀ b c₀ c t) with hG
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U := fun t h0 h1 =>
    ⟨segT_mem hγ hV₃mem hq₀₁ h₁ h0 h1, segT_mem hγ hV₃mem hq₀₂ h₂ h0 h1⟩
  have hFm : MeromorphicOn F U :=
    (segH_meromorphicOn hV₃ hf₃ hμ x₀ x b₀ b c₀ c).mono_set inter_subset_left
  have hGm : MeromorphicOn G U := fun t ht =>
    (MeromorphicAt.const _ t |>.fun_mul (meromorphicAt_shiftCoeffA_comp
      ((analyticAt_segC x₀ x t).sub analyticAt_const) (analyticAt_segC b₀ b t)
      (analyticAt_segC c₀ c t))).fun_mul
      (segH_meromorphicOn hV₃ hf₃ hμ (x₀ - γ) (x - γ) b₀ b c₀ c t ht.2)
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t := by
    filter_upwards [eventually_segC_mem isOpen_Ioo hx₀,
      eventually_segC_mem isOpen_Ioo hb₀, eventually_segC_mem isOpen_Ioo hc₀,
      Ioo_mem_nhdsGT (show 0 < 1 by norm_num)] with t hxt hbt hct ht
    simp only [hF, hG,
      segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₁ h₁ ht.1.le ht.2.le),
      segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₂ h₂ ht.1.le ht.2.le),
      segC_ofReal, show x₀ - γ + t * (x - γ - (x₀ - γ)) = x₀ + t * (x - x₀) - γ by ring]
    exact hbox _ _ _ hxt.1 hxt.2 hbt.1 hbt.2 hct.1 hct.2
  have hF1 : AnalyticAt ℂ F 1 := segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ h₁) hs₁
  have hG1 : AnalyticAt ℂ G 1 := by
    refine (analyticAt_const.mul (analyticAt_shiftCoeffA_comp
      (f₁ := fun t => segC x₀ x t - γ / 2)
      ((analyticAt_segC x₀ x 1).sub analyticAt_const) (analyticAt_segC b₀ b 1)
      (analyticAt_segC c₀ c 1) ?_)).mul
      (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![x - γ, b, c] h₂) hs₂)
    rw [segC_one, segC_one, segC_one]
    exact hA
  have key := eq_at_one_of_segment hseg hFm hGm hstart hF1 hG1
  simp only [hF, hG] at key
  rw [segH_one P M hμ hf₃eq h₁, segH_one P M hμ hf₃eq h₂, segC_one, segC_one, segC_one] at key
  exact key

/-- **The first structure shift near `Q` from `DOZZ.structureConstant_reflected_shift_and_gluing`**,
at every real point of the near-`Q` box. -/
theorem firstShift_nearQ_of_reflected_shift_and_gluing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) {η : ℝ} (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hShiftGluing : ∀ α₂ α₃ : ℝ, (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    (y b c : ℝ) (hy₁ : 2 * η + γ < y) (hy₂ : y < Q γ) (hb₁ : Q γ - η < b) (hb₂ : b < Q γ)
    (hc₁ : Q γ - η < c) (hc₂ : c < Q γ) :
    (structureConstant P M γ μ y b c : ℂ) = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) ((y : ℂ) - γ / 2) b c * (structureConstant P M γ μ (y - γ) b c : ℂ) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  obtain ⟨B, Z, -, -, h, hh, C, R, hCm, -, hCv, -, hglue, hrefl⟩ :=
    hShiftGluing b c ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have h2γ : 0 < 2 / γ := by positivity
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  exact firstShift_exact_of_strip P M hγ hγ2 hμ hη ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩ hV₃ hV₃mem hf₃ hf₃eq hh
    hCm hCv (by
      filter_upwards [eventually_codiscrete_comp_add hglue _, hrefl] with z h1 h2
      rw [h1]
      conv_lhs => rhs; rhs; equals 2 * Q γ - z - γ / 2 => ring
      rw [h2]) hy₁ hy₂ (analyticAt_shiftCoeffA_comp
      analyticAt_id analyticAt_const analyticAt_const (shiftCoeffGood_of_lt hγ (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)))

/-- **The first structure shift on the two-triple extended domain**, from
`DOZZ.structureConstant_reflected_shift_and_gluing`: at every real `(x, b, c)` with `(x, b, c)` and
`(x - γ, b, c)` in the extended Seiberg domain, `Γ` analytic at both `s`-parameters and the shift
coefficient analytic. -/
theorem firstShift_full {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hShiftGluing : ∀ η : ℝ, (0 < η ∧ Q γ - 2 * η > γ) → ∀ α₂ α₃ : ℝ,
      (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    {x b c : ℝ} (h₁ : ExtendedSeiberg3 γ x b c) (h₂ : ExtendedSeiberg3 γ (x - γ) b c)
    (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ x b c))
    (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (x - γ) b c))
    (hA : ShiftCoeffGood γ (x - γ / 2) b c) :
    (structureConstant P M γ μ x b c : ℂ) = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) ((x : ℂ) - γ / 2) b c * (structureConstant P M γ μ (x - γ) b c : ℂ) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have h2γ : 0 < 2 / γ := by positivity
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  set η₀ : ℝ := (Q γ - γ) / 4 with hη₀
  have hη : 0 < η₀ ∧ Q γ - 2 * η₀ > γ := ⟨by linarith, by linarith⟩
  set x₀ : ℝ := (2 * η₀ + γ + Q γ) / 2 with hx₀
  set b₀ : ℝ := Q γ - η₀ / 2 with hb₀
  have hx₀1 : 2 * η₀ + γ < x₀ := by linarith
  have hx₀2 : x₀ < Q γ := by linarith
  have hb₀1 : Q γ - η₀ < b₀ := by linarith
  have hb₀2 : b₀ < Q γ := by linarith
  exact firstShift_of_box P M hγ hμ hV₃ hV₃mem hf₃ hf₃eq
    (fun y b' c' hy₁ hy₂ hb₁ hb₂ hc₁ hc₂ => firstShift_nearQ_of_reflected_shift_and_gluing P X M hγ hγ2 hμ hX hM hη (hShiftGluing η₀ hη) y b' c' hy₁ hy₂ hb₁ hb₂ hc₁ hc₂)
    ⟨hx₀1, hx₀2⟩ ⟨hb₀1, hb₀2⟩ ⟨hb₀1, hb₀2⟩ (extendedSeiberg3_of_lt hγ hx₀2 hb₀2 hb₀2 (by linarith) (by linarith) (by linarith)
      (by linarith)) (extendedSeiberg3_of_lt hγ (by linarith) hb₀2 hb₀2 (by linarith) (by linarith) (by linarith)
      (by linarith)) h₁ h₂ hs₁ hs₂ hA

/-!
# The reflected γ/2 shift on the whole two-triple extended domain

For spectators near `Q` and `x ∈ (Q, Q + γ)` the reflected shift
`R(x) C(2Q - x) = -𝒜(x - γ/2) C(x - γ)/(πμ)` holds at exact real points where `R` is analytic
(`DOZZ.structureConstant_reflected_shift_and_gluing`, `reflectedShift_exact_of_strip`), for any
strip-meromorphic `R` with the physical reflection values. The real triples `(x, b, c)` with
`(2Q - x, b, c)` and `(x - γ, b, c)` in the extended Seiberg domain form a convex set along whose
segments all factors are meromorphic. Continuing from the near-`Q` box gives the reflected shift at
every real point of that set where `R`, `Γ` at both `s`-parameters and the shift coefficient are
analytic: the second half of the gluing lemma ([KRV, Lemma 10.5]).
-/

/-- **Continuation of the reflected shift from a box.** -/
theorem reflectedShift_of_box {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {h : ℝ} (hh : 0 < h) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip h))
    {xl xu bl bu cl cu : ℝ}
    (hbox : ∀ y b' c' : ℝ, xl < y → y < xu → bl < b' → b' < bu → cl < c' → c' < cu →
      AnalyticAt ℂ R (y : ℂ) →
      R y * (structureConstant P M γ μ (2 * Q γ - y) b' c' : ℂ) = -(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) ((y : ℂ) - γ / 2) b' c' * (structureConstant P M γ μ (y - γ) b' c' : ℂ))
    {x₀ b₀ c₀ : ℝ} (hx₀ : x₀ ∈ Ioo xl xu) (hb₀ : b₀ ∈ Ioo bl bu) (hc₀ : c₀ ∈ Ioo cl cu)
    (hR₀ : AnalyticAt ℂ R x₀)
    (hq₀₁ : ExtendedSeiberg3 γ (2 * Q γ - x₀) b₀ c₀) (hq₀₂ : ExtendedSeiberg3 γ (x₀ - γ) b₀ c₀)
    {x b c : ℝ} (h₁ : ExtendedSeiberg3 γ (2 * Q γ - x) b c)
    (h₂ : ExtendedSeiberg3 γ (x - γ) b c) (hR : AnalyticAt ℂ R x)
    (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - x) b c))
    (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (x - γ) b c))
    (hA : ShiftCoeffGood γ (x - γ / 2) b c) :
    R x * (structureConstant P M γ μ (2 * Q γ - x) b c : ℂ) = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) ((x : ℂ) - γ / 2) b c * (structureConstant P M γ μ (x - γ) b c : ℂ) := by
  set U : Set ℂ := segC x₀ x ⁻¹' horizontalStrip h ∩
    (segT (2 * Q γ - x₀) (2 * Q γ - x) b₀ b c₀ c ⁻¹' V₃ ∩
      segT (x₀ - γ) (x - γ) b₀ b c₀ c ⁻¹' V₃) with hU
  set F : ℂ → ℂ := fun t => R (segC x₀ x t) *
    structureConstantH f₃ γ μ (segT (2 * Q γ - x₀) (2 * Q γ - x) b₀ b c₀ c t) with hF
  set G : ℂ → ℂ := fun t => -(1 / (Real.pi * μ)) *
    shiftCoeffA γ (γ / 2) (segC x₀ x t - γ / 2) (segC b₀ b t) (segC c₀ c t) *
      structureConstantH f₃ γ μ (segT (x₀ - γ) (x - γ) b₀ b c₀ c t) with hG
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U := fun t h0 h1 =>
    ⟨segC_mem_horizontalStrip hh x₀ x t, segT_mem hγ hV₃mem hq₀₁ h₁ h0 h1,
      segT_mem hγ hV₃mem hq₀₂ h₂ h0 h1⟩
  have hFm : MeromorphicOn F U := fun t ht =>
    (segR_meromorphicOn hRm x₀ x t ht.1).fun_mul
      (segH_meromorphicOn hV₃ hf₃ hμ (2 * Q γ - x₀) (2 * Q γ - x) b₀ b c₀ c t ht.2.1)
  have hGm : MeromorphicOn G U := fun t ht =>
    (MeromorphicAt.const _ t |>.fun_mul (meromorphicAt_shiftCoeffA_comp
      ((analyticAt_segC x₀ x t).sub analyticAt_const)
      (analyticAt_segC b₀ b t) (analyticAt_segC c₀ c t))).fun_mul
      (segH_meromorphicOn hV₃ hf₃ hμ (x₀ - γ) (x - γ) b₀ b c₀ c t ht.2.2)
  have hRev : ∀ᶠ t : ℝ in 𝓝[>] 0, AnalyticAt ℂ R (x₀ + t * (x - x₀) : ℝ) := by
    have hc : ContinuousAt (fun t => ((x₀ + t * (x - x₀) : ℝ) : ℂ)) 0 := by fun_prop
    have hev := hc.preimage_mem_nhds (by simp; exact hR₀.eventually_analyticAt)
    exact nhdsWithin_le_nhds hev
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t := by
    filter_upwards [eventually_segC_mem isOpen_Ioo hx₀,
      eventually_segC_mem isOpen_Ioo hb₀, eventually_segC_mem isOpen_Ioo hc₀,
      Ioo_mem_nhdsGT (show 0 < 1 by norm_num), hRev] with t hxt hbt hct ht hRt
    simp only [hF, hG]
    rw [segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₁ h₁ ht.1.le ht.2.le),
      segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₂ h₂ ht.1.le ht.2.le),
      segC_ofReal, segC_ofReal, segC_ofReal]
    conv_rhs => rhs; rhs; arg 5; equals x₀ + t * (x - x₀) - γ => ring
    conv_lhs => rhs; rhs; arg 5; equals 2 * Q γ - (x₀ + t * (x - x₀)) => ring
    exact hbox _ _ _ hxt.1 hxt.2 hbt.1 hbt.2 hct.1 hct.2 hRt
  have hG1 : AnalyticAt ℂ G 1 := by
    refine (analyticAt_const.mul (analyticAt_shiftCoeffA_comp
      (f₁ := fun t => segC x₀ x t - γ / 2)
      ((analyticAt_segC x₀ x 1).sub analyticAt_const) (analyticAt_segC b₀ b 1)
      (analyticAt_segC c₀ c 1) ?_)).mul
      (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![x - γ, b, c] h₂) hs₂)
    rw [segC_one, segC_one, segC_one]
    exact hA
  have key := eq_at_one_of_segment hseg hFm hGm hstart ((segR_analyticAt_one hR).mul
    (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ h₁) hs₁)) hG1
  simp only [hF, hG] at key
  rw [segH_one P M hμ hf₃eq h₁, segH_one P M hμ hf₃eq h₂, segC_one, segC_one, segC_one] at key
  exact key

/-- **The reflected shift near `Q` from `DOZZ.structureConstant_reflected_shift_and_gluing`**, for a
strip-meromorphic `R` with the physical reflection values, at every real point of the near-`Q` box
where `R` is analytic. -/
theorem reflectedShift_nearQ_of_reflected_shift_and_gluing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) {η : ℝ} (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hShiftGluing : ∀ α₂ α₃ : ℝ, (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
    (y b c : ℝ) (hy₁ : Q γ < y) (hy₂ : y < Q γ + γ) (hb₁ : Q γ - η < b) (hb₂ : b < Q γ)
    (hc₁ : Q γ - η < c) (hc₂ : c < Q γ) (hRy : AnalyticAt ℂ R y) :
    R y * (structureConstant P M γ μ (2 * Q γ - y) b c : ℂ) = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) ((y : ℂ) - γ / 2) b c * (structureConstant P M γ μ (y - γ) b c : ℂ) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  obtain ⟨B, Z, -, hBd, h, hh, C, Rs, hCm, hRsm, hCv, hRsv, -, hrefl⟩ :=
    hShiftGluing b c ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩
  set h' : ℝ := min h hR with hh'
  have hh'pos := lt_min hh hhR
  have hsub₁ : horizontalStrip h' ⊆ {z : ℂ | |z.im| < h} := fun z hz =>
    lt_of_lt_of_le (show |z.im| < h' from hz) (min_le_left _ _)
  have hsub₂ : horizontalStrip h' ⊆ horizontalStrip hR := fun z hz =>
    lt_of_lt_of_le (show |z.im| < h' from hz) (min_le_right _ _)
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have h2γ : 0 < 2 / γ := by positivity
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  exact reflectedShift_exact_of_strip P M hγ hγ2 hμ hη ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩ hV₃ hV₃mem hf₃
    hf₃eq hh'pos (hCm.mono_set hsub₁) (hRsm.mono_set hsub₁) (hRm.mono_set hsub₂) hCv (fun α h1 h2 => by
      rw [hRsv α h1 h2, hRv α h1 h2,
        reflectionR_eq_of_isReflectionData P P γ μ α (B α) Z (BR α) ZR (hBd α h1 h2) (hBR α h1 h2)]) hrefl
    hy₁ hy₂ hRy (analyticAt_shiftCoeffA_comp
      analyticAt_id analyticAt_const analyticAt_const (shiftCoeffGood_of_lt hγ (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)))

/-- **The reflected shift on the two-triple extended domain**, from
`DOZZ.structureConstant_reflected_shift_and_gluing`: for a strip-meromorphic `R` with the physical
reflection values, at every real `(x, b, c)` with `(2Q - x, b, c)` and `(x - γ, b, c)` in the
extended Seiberg domain, `R` analytic at `x`, `Γ` analytic at both `s`-parameters and the shift
coefficient analytic. -/
theorem reflectedShift_full {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hShiftGluing : ∀ η : ℝ, (0 < η ∧ Q γ - 2 * η > γ) → ∀ α₂ α₃ : ℝ,
      (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
    {x b c : ℝ} (h₁ : ExtendedSeiberg3 γ (2 * Q γ - x) b c)
    (h₂ : ExtendedSeiberg3 γ (x - γ) b c) (hRx : AnalyticAt ℂ R x)
    (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - x) b c))
    (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (x - γ) b c))
    (hA : ShiftCoeffGood γ (x - γ / 2) b c) :
    R x * (structureConstant P M γ μ (2 * Q γ - x) b c : ℂ) = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) ((x : ℂ) - γ / 2) b c * (structureConstant P M γ μ (x - γ) b c : ℂ) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have h2γ : 0 < 2 / γ := by positivity
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  set η₀ : ℝ := (Q γ - γ) / 4 with hη₀
  have hη : 0 < η₀ ∧ Q γ - 2 * η₀ > γ := ⟨by linarith, by linarith⟩
  have hbox := reflectedShift_nearQ_of_reflected_shift_and_gluing P X M hγ hγ2 hμ hX hM hη (hShiftGluing η₀ hη) hhR hRm hBR hRv
  -- a start point where `R` is analytic
  set x₁ : ℝ := Q γ + γ / 2 with hx₁
  obtain ⟨u, hu, hRu⟩ : ∃ u : ℝ, u ∈ Ioo (-(γ / 4)) (γ / 4) ∧
      AnalyticAt ℂ R (x₁ + u : ℝ) := by
    have hmer := hRm _ (ofReal_mem_horizontalStrip hhR x₁)
    have hI : Ioo (-(γ / 4)) (γ / 4) ∈ 𝓝 0 := Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨u, hu1, hu2⟩ := ((eventually_analyticAt_affine hmer one_ne_zero).and (nhdsWithin_le_nhds hI)).exists
    exact ⟨u, hu2, by simpa using hu1⟩
  set x₀ : ℝ := x₁ + u with hx₀
  set b₀ : ℝ := Q γ - η₀ / 2 with hb₀
  have hx₀1 : Q γ < x₀ := by linarith [hu.1]
  have hx₀2 : x₀ < Q γ + γ := by linarith [hu.2]
  have hb₀1 : Q γ - η₀ < b₀ := by linarith
  have hb₀2 : b₀ < Q γ := by linarith
  exact reflectedShift_of_box P M hγ hμ hV₃ hV₃mem hf₃ hf₃eq hhR hRm
    (fun y b' c' hy₁ hy₂ hb₁ hb₂ hc₁ hc₂ hRy => hbox y b' c' hy₁ hy₂ hb₁ hb₂ hc₁ hc₂ hRy)
    ⟨hx₀1, hx₀2⟩ ⟨hb₀1, hb₀2⟩ ⟨hb₀1, hb₀2⟩ hRu (extendedSeiberg3_of_lt hγ (by linarith) hb₀2 hb₀2 (by linarith) (by linarith) (by linarith)
      (by linarith)) (extendedSeiberg3_of_lt hγ (by linarith) hb₀2 hb₀2 (by linarith) (by linarith) (by linarith)
      (by linarith)) h₁ h₂ hRx hs₁ hs₂ hA

/-!
# The coefficient of the second dual crossing seed, in complex form

`dualCrossingL γ ε α α' = l(c - 1) l(c - a - b + 1) / (l(c - a) l(c - b))` with the Gauss parameters
of the dual (`χ = 2/γ`) degenerate insertion. Its complex form `dualLC` uses the affine arguments
`c - 1 = 2(ε - Q)/γ`, `c - a - b + 1 = 2 + 4/γ² - 2α/γ`, `c - a = 1 + 2/γ² + (ε - α - α')/γ` and
`c - b = -2/γ² + (ε - α + α')/γ`; it agrees with the real coefficient at real charges, is
meromorphic along analytic curves, and analytic where `Γ` is analytic at `c - 1`, `c - a - b + 1`,
`1 - (c - a)` and `1 - (c - b)`.
-/

/-- `c - 1` for the dual crossing coefficient. -/
def dualArg₁ (γ : ℝ) (ε : ℂ) : ℂ := 2 * (ε - Q γ) / γ

/-- `c - a - b + 1` for the dual crossing coefficient. -/
def dualArg₂ (γ : ℝ) (α : ℂ) : ℂ := 2 + 4 / (γ : ℂ) ^ 2 - 2 * α / γ

/-- `c - a` for the dual crossing coefficient. -/
def dualArg₃ (γ : ℝ) (ε α α' : ℂ) : ℂ := 1 + 2 / (γ : ℂ) ^ 2 + (ε - α - α') / γ

/-- `c - b` for the dual crossing coefficient. -/
def dualArg₄ (γ : ℝ) (ε α α' : ℂ) : ℂ := -2 / (γ : ℂ) ^ 2 + (ε - α + α') / γ

/-- The complex coefficient of the second dual crossing seed. -/
def dualLC (γ : ℝ) (ε α α' : ℂ) : ℂ :=
  lFun (dualArg₁ γ ε) * lFun (dualArg₂ γ α) /
    (lFun (dualArg₃ γ ε α α') * lFun (dualArg₄ γ ε α α'))

/-- **The complex coefficient at real charges is `dualCrossingL`.** -/
theorem dualLC_ofReal {γ : ℝ} (hγ : γ ≠ 0) (ε α α' : ℝ) :
    dualLC γ ε α α' = dualCrossingL γ ε α α' := by
  have hγc := Complex.ofReal_ne_zero.mpr hγ
  have h₃ : dualArg₃ γ ε α α' =
      (gaussParameterC γ (2 / γ) ε - gaussParameterA γ (2 / γ) α ε α' : ℝ) := by
    unfold dualArg₃ gaussParameterC gaussParameterA Q
    push_cast
    field_simp
    ring
  have h₄ : dualArg₄ γ ε α α' =
      (gaussParameterC γ (2 / γ) ε - gaussParameterB γ (2 / γ) α ε α' : ℝ) := by
    unfold dualArg₄ gaussParameterC gaussParameterB Q
    push_cast
    field_simp
    ring
  unfold dualLC dualCrossingL
  rw [show dualArg₁ γ ε = (gaussParameterC γ (2 / γ) ε - 1 : ℝ) by
    unfold dualArg₁ gaussParameterC
    push_cast
    field_simp
    ring, show dualArg₂ γ α = (gaussParameterC γ (2 / γ) ε - gaussParameterA γ (2 / γ) α ε α' -
      gaussParameterB γ (2 / γ) α ε α' + 1 : ℝ) by
    unfold dualArg₂ gaussParameterC gaussParameterA gaussParameterB
    push_cast
    field_simp
    ring,
    h₃, h₄, lFun_ofReal, lFun_ofReal, lFun_ofReal, lFun_ofReal]
  simp

theorem analyticAt_dualArg₁_comp {γ : ℝ} {f : ℂ → ℂ} {t : ℂ} (h : AnalyticAt ℂ f t) :
    AnalyticAt ℂ (fun s => dualArg₁ γ (f s)) t := by
  unfold dualArg₁
  fun_prop

theorem analyticAt_dualArg₂_comp {γ : ℝ} {f : ℂ → ℂ} {t : ℂ} (h : AnalyticAt ℂ f t) :
    AnalyticAt ℂ (fun s => dualArg₂ γ (f s)) t := by
  unfold dualArg₂
  fun_prop

theorem analyticAt_dualArg₃_comp {γ : ℝ} {f₁ f₂ f₃ : ℂ → ℂ} {t : ℂ} (h₁ : AnalyticAt ℂ f₁ t)
    (h₂ : AnalyticAt ℂ f₂ t) (h₃ : AnalyticAt ℂ f₃ t) :
    AnalyticAt ℂ (fun s => dualArg₃ γ (f₁ s) (f₂ s) (f₃ s)) t := by
  unfold dualArg₃
  fun_prop

theorem analyticAt_dualArg₄_comp {γ : ℝ} {f₁ f₂ f₃ : ℂ → ℂ} {t : ℂ} (h₁ : AnalyticAt ℂ f₁ t)
    (h₂ : AnalyticAt ℂ f₂ t) (h₃ : AnalyticAt ℂ f₃ t) :
    AnalyticAt ℂ (fun s => dualArg₄ γ (f₁ s) (f₂ s) (f₃ s)) t := by
  unfold dualArg₄
  fun_prop

/-- **The complex coefficient is meromorphic along analytic curves.** -/
theorem meromorphicAt_dualLC_comp {γ : ℝ} {f₁ f₂ f₃ : ℂ → ℂ} {t : ℂ}
    (h₁ : AnalyticAt ℂ f₁ t) (h₂ : AnalyticAt ℂ f₂ t) (h₃ : AnalyticAt ℂ f₃ t) :
    MeromorphicAt (fun s => dualLC γ (f₁ s) (f₂ s) (f₃ s)) t := by
  exact ((meromorphicAt_lFun_comp' (analyticAt_dualArg₁_comp h₁)).fun_mul
    (meromorphicAt_lFun_comp' (analyticAt_dualArg₂_comp h₂))).fun_div
    ((meromorphicAt_lFun_comp' (analyticAt_dualArg₃_comp h₁ h₂ h₃)).fun_mul
      (meromorphicAt_lFun_comp' (analyticAt_dualArg₄_comp h₁ h₂ h₃)))

/-- **The complex coefficient is analytic along analytic curves** where `Γ` is analytic at the two
numerator arguments and at one minus the two denominator arguments. -/
theorem analyticAt_dualLC_comp {γ : ℝ} {f₁ f₂ f₃ : ℂ → ℂ} {t : ℂ}
    (h₁ : AnalyticAt ℂ f₁ t) (h₂ : AnalyticAt ℂ f₂ t) (h₃ : AnalyticAt ℂ f₃ t)
    (g₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (f₁ t)))
    (g₂ : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ (f₂ t)))
    (g₃ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ (f₁ t) (f₂ t) (f₃ t)))
    (g₄ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ (f₁ t) (f₂ t) (f₃ t))) :
    AnalyticAt ℂ (fun s => dualLC γ (f₁ s) (f₂ s) (f₃ s)) t := by
  have hfun : (fun s => dualLC γ (f₁ s) (f₂ s) (f₃ s)) = fun s =>
      lFun (dualArg₁ γ (f₁ s)) * lFun (dualArg₂ γ (f₂ s)) *
        (lFun (dualArg₃ γ (f₁ s) (f₂ s) (f₃ s)))⁻¹ *
        (lFun (dualArg₄ γ (f₁ s) (f₂ s) (f₃ s)))⁻¹ := by
    funext s
    unfold dualLC
    ring
  exact hfun ▸ (((analyticAt_lFun_comp
    (analyticAt_dualArg₁_comp h₁) g₁).mul
    (analyticAt_lFun_comp (analyticAt_dualArg₂_comp h₂) g₂)).mul
    (analyticAt_inv_lFun_comp
      (analyticAt_dualArg₃_comp h₁ h₂ h₃) g₃)).mul
    (analyticAt_inv_lFun_comp
      (analyticAt_dualArg₄_comp h₁ h₂ h₃) g₄)

theorem dualArg₂_ofReal (γ α : ℝ) :
    dualArg₂ γ α = (2 + 4 / γ ^ 2 - 2 * α / γ : ℝ) := by
  unfold dualArg₂
  push_cast
  ring

theorem one_sub_dualArg₃_ofReal (γ ε α α' : ℝ) :
    1 - dualArg₃ γ ε α α' = ((-2 / γ ^ 2 - (ε - α - α') / γ : ℝ) : ℂ) := by
  unfold dualArg₃
  push_cast
  ring

theorem one_sub_dualArg₄_ofReal (γ ε α α' : ℝ) :
    1 - dualArg₄ γ ε α α' = ((1 + 2 / γ ^ 2 - (ε - α + α') / γ : ℝ) : ℂ) := by
  unfold dualArg₄
  push_cast
  ring

end DOZZ.Proofs
