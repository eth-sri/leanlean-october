module

public import DOZZ.ShiftEquations.Gluing.BandLine
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.ShiftEquations.Gluing.BandNear
import DOZZ.ShiftEquations.Shift.ShiftGluing
import DOZZ.ShiftEquations.Shift.Reflection
import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.FourPoint.BPZ.GammaAnalytic

@[expose] public noncomputable section

open Filter Topology Set

namespace DOZZ.Proofs

/-- **Segment continuation.** Two functions meromorphic on a set containing the real
segment `[0, 1]`, which agree at the real points just to the right of `0`, agree at `1` when both
are analytic there. -/
theorem eq_at_one_of_segment {F G : ℂ → ℂ} {U : Set ℂ}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U)
    (hF : MeromorphicOn F U) (hG : MeromorphicOn G U)
    (hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t)
    (hF1 : AnalyticAt ℂ F 1) (hG1 : AnalyticAt ℂ G 1) : F 1 = G 1 := by
  have hWU : connectedComponentIn U (0 : ℝ) ⊆ U := connectedComponentIn_subset ..
  exact eq_of_eventuallyEq_nhdsNE_of_continuousAt (ShiftGluing.meromorphicOn_eventuallyEq_of_frequently (hF.mono_set hWU) (hG.mono_set hWU)
                                         isPreconnected_connectedComponentIn (mem_connectedComponentIn (hseg 0 le_rfl zero_le_one)) ((isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
                                                                                                                                        (by simp) (image_subset_iff.mpr fun s hs => hseg s hs.1 hs.2) (by simp)) ((tendsto_ofReal_nhdsNE 0).frequently (hstart.frequently.filter_mono (nhdsWithin_mono _ fun x hx => hx.ne')))) hF1.continuousAt hG1.continuousAt

/-- Points of a real segment, as complex affine functions of the parameter. -/
def segC (a b : ℝ) (t : ℂ) : ℂ := (a : ℂ) + t * ((b : ℂ) - a)

variable {r : ℝ} {f : ℂ → ℂ} (a : ℝ) {γ : ℝ} (b : ℝ) {t₀ : ℝ} (t : ℂ) (hf : AnalyticAt ℂ f t)
  (hγ : 0 < γ)

theorem segC_ofReal (t : ℝ) : segC a b t = (a + t * (b - a) : ℝ) := by
  unfold segC
  simp

theorem segC_one : segC a b 1 = b := by
  unfold segC
  ring

theorem differentiable_segC : Differentiable ℂ (segC a b) := by
  unfold segC
  fun_prop

theorem analyticAt_segC : AnalyticAt ℂ (segC a b) t :=
  (differentiable_segC a b).analyticAt t

/-- Real points of a segment near its start. -/
theorem eventually_segC_mem {N : Set ℝ} (hN : IsOpen N) (ha : a ∈ N) :
    ∀ᶠ t  in 𝓝[>] 0, a + t * (b - a) ∈ N := nhdsWithin_le_nhds ((show Continuous _ by fun_prop).continuousAt  |>.preimage_mem_nhds (by simpa using hN.mem_nhds ha))

theorem add_mul_sub_lt_of_lt {x y c t : ℝ} (hx : x < c) (hy : y < c) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : x + t * (y - x) < c := by
  have hrw : x + t * (y - x) = (1 - t) * x + t * y := by ring
  rcases eq_or_lt_of_le ht0 with h | h
  · grind
  nlinarith

include hγ

/-- The linear conditions behind the extended Seiberg bounds. -/
theorem extendedSeiberg3_linear {α₁ α₂ α₃ : ℝ} (h : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    α₁ < Q γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧ 2 * Q γ - (α₁ + α₂ + α₃) < 4 / γ ∧
      2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₁) ∧
      2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₂) ∧
      2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₃) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [show -sExp .. = (2 * Q γ - (α₁ + α₂ + α₃)) / γ by
      unfold sExp
      ring, lt_min_iff, lt_min_iff, lt_min_iff] at h₄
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
theorem extendedSeiberg3_segment {a₁ a₂ a₃ b₁ b₂ b₃ t : ℝ} (ha : ExtendedSeiberg3 γ a₁ a₂ a₃) (hb : ExtendedSeiberg3 γ b₁ b₂ b₃) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ExtendedSeiberg3 γ (a₁ + t * (b₁ - a₁)) (a₂ + t * (b₂ - a₂)) (a₃ + t * (b₃ - a₃)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := extendedSeiberg3_linear hγ ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := extendedSeiberg3_linear hγ hb
  refine extendedSeiberg3_of_lt hγ (add_mul_sub_lt_of_lt a1 b1 ht0 ht1)
    (add_mul_sub_lt_of_lt a2 b2 ht0 ht1) (add_mul_sub_lt_of_lt a3 b3 ht0 ht1) ?_ ?_ ?_ ?_
  · have h := add_mul_sub_lt_of_lt (sub_neg.mpr a4) (sub_neg.mpr b4) ht0 ht1
    linarith
  · have h := add_mul_sub_lt_of_lt (sub_neg.mpr a5) (sub_neg.mpr b5) ht0 ht1
    linarith
  · have h := add_mul_sub_lt_of_lt (sub_neg.mpr a6) (sub_neg.mpr b6) ht0 ht1
    linarith
  · have h := add_mul_sub_lt_of_lt (sub_neg.mpr a7) (sub_neg.mpr b7) ht0 ht1
    linarith

omit hγ

/-- `Γ` is analytic at positive reals. -/
theorem analyticAt_Gamma_ofReal_pos (hr : 0 < r) : AnalyticAt ℂ Complex.Gamma r := by
  refine bpz_analyticAt_complex_Gamma fun n hn => ?_
  have h : r = -n := by exact_mod_cast hn
  grind

/-- `Γ` is analytic on `(-1, 0)`. -/
theorem analyticAt_Gamma_ofReal_neg_one_lt (h1 : -1 < r) (h2 : r < 0) :
    AnalyticAt ℂ Complex.Gamma r := by
  refine bpz_analyticAt_complex_Gamma fun n hn => ?_
  have h : r = -n := by exact_mod_cast hn
  simp_all

include hf

/-- `l ∘ f` is analytic where `f` is and `Γ` is analytic at the value. -/
theorem analyticAt_lFun_comp (hΓ : AnalyticAt ℂ Complex.Gamma (f t)) : AnalyticAt ℂ (fun s => lFun (f s)) t := by
  have h2 : AnalyticAt ℂ (fun s => (Complex.Gamma _)⁻¹) t :=
    AnalyticAt.comp_of_eq (g := fun u => (Complex.Gamma u)⁻¹) (f := fun s => 1 - f s)
      (Complex.differentiable_one_div_Gamma.analyticAt _) (analyticAt_const.sub hf) rfl
  rw [show (fun s => lFun _) = fun s => Complex.Gamma _ * (Complex.Gamma _)⁻¹ by rfl]
  fun_prop

/-- `1/(l ∘ f)` is analytic where `f` is and `Γ` is analytic at `1 - f`. -/
theorem analyticAt_inv_lFun_comp (hΓ : AnalyticAt ℂ Complex.Gamma (1 - f t)) :
    AnalyticAt ℂ (fun s => (lFun (f s))⁻¹) t := by
  have h2  :=
    AnalyticAt.comp_of_eq  
      (Complex.differentiable_one_div_Gamma.analyticAt _) hf rfl
  rw [show (fun s => (lFun _)⁻¹) =
      fun s => Complex.Gamma (1 - f s) * (Complex.Gamma _)⁻¹ by
      funext s
      unfold lFun
      field_simp]
  fun_prop

omit hf

/-- **The continued structure constant is analytic** along analytic charge curves at points
where `Γ` is analytic at `s`. -/
theorem analyticAt_structureConstantH_comp' {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)} (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) {μ : ℝ} (hμ : 0 < μ) {ℓ : ℂ → Fin 3 → ℂ} (hℓ : Differentiable ℂ ℓ) (ht : ℓ t ∈ V) (hs : AnalyticAt ℂ Complex.Gamma (sExpC γ (ℓ t))) :
    AnalyticAt ℂ (fun t => structureConstantH f γ μ (ℓ t)) t := by
  have hsa : AnalyticAt ℂ (fun t => sExpC γ (ℓ t)) t := by
    unfold sExpC
    have h0 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 0).analyticAt t
    have h1 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 1).analyticAt t
    have h2 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 2).analyticAt t
    fun_prop
  exact ((analyticAt_const.cpow hsa.neg (Complex.ofReal_mem_slitPlane.mpr hμ)).mul (by fun_prop)).mul ((hf.comp hℓ.differentiableOn fun _ hx => hx).analyticAt ((hV.preimage hℓ.continuous).mem_nhds ht))

/-- **Genericity along a real direction.** A function meromorphic at `z₀` is analytic at
`z₀ + u a` for all real `u ≠ 0` near `0`, when `a ≠ 0`. -/
theorem eventually_analyticAt_affine {φ : ℂ → ℂ} {z₀ a : ℂ} (hφ : MeromorphicAt φ z₀)
    (ha : a ≠ 0) : ∀ᶠ u : ℝ in 𝓝[≠] 0, AnalyticAt ℂ φ (z₀ + u * a) := (show Tendsto _ _ _ by
                                                                    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
                                                                    · have h0 := (show Continuous fun u : ℝ => z₀ + (u : ℂ) * a by fun_prop).tendsto 0
                                                                      simp at h0
                                                                      exact h0.mono_left nhdsWithin_le_nhds
                                                                    · refine eventually_nhdsWithin_of_forall fun u hu => ?_
                                                                      simp_all).eventually hφ.eventually_analyticAt

/-- An analyticity condition at a continuous function of a real parameter persists nearby. -/
theorem eventually_analyticAt_comp {g : ℂ → ℂ} {φ : ℝ → ℂ} (hφ : ContinuousAt φ t₀) (h : AnalyticAt ℂ g (φ t₀)) : ∀ᶠ t in 𝓝 t₀, AnalyticAt ℂ g (φ t) :=
  hφ.preimage_mem_nhds h.eventually_analyticAt

/-- The extended Seiberg bounds persist along continuous curves. -/
theorem eventually_extendedSeiberg3 {f₁ f₂ f₃ : ℝ → ℝ} (h₁ : ContinuousAt f₁ t₀) (h₂ : ContinuousAt f₂ t₀) (h₃ : ContinuousAt f₃ t₀) (h : ExtendedSeiberg3 γ (f₁ t₀) (f₂ t₀) (f₃ t₀)) :
    ∀ᶠ t in 𝓝 t₀, ExtendedSeiberg3 γ (f₁ t) (f₂ t) (f₃ t) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := h
  filter_upwards [h₁.eventually_lt continuousAt_const k₁, h₂.eventually_lt continuousAt_const k₂,
    h₃.eventually_lt continuousAt_const k₃, (show ContinuousAt (fun t => -sExp ..) t₀ by
      unfold sExp
      fun_prop).eventually_lt (continuousAt_const.min ((continuousAt_const.mul (continuousAt_const.sub h₁)).min
                                                                ((continuousAt_const.mul (continuousAt_const.sub h₂)).min
                                                                  (continuousAt_const.mul (continuousAt_const.sub h₃))))) k₄] with t a₁ a₂ a₃ a₄
  exact ⟨a₁, a₂, a₃, a₄⟩

/-- Real affine parametrizations leave a point along the punctured filter. -/
theorem tendsto_affine_nhdsNE {z₀ a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun u : ℝ => z₀ + u * a) (𝓝[≠] 0) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 := (show Continuous fun u : ℝ => z₀ + (u : ℂ) * a by fun_prop).tendsto 0
    simp at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp_all

/-- A punctured-germ property at a real point pulls back along `u ↦ x₀ + s u`, `s ≠ 0`. -/
theorem eventually_ofReal_affine {p : ℂ → Prop} {x₀ s : ℝ} (hs : s ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] x₀, p z) : ∀ᶠ u  in 𝓝[≠] 0, p (x₀ + u * s : ℝ) := by
  have ht := tendsto_affine_nhdsNE (z₀ := (x₀ : ℂ)) (a := (s : ℂ)) (Complex.ofReal_ne_zero.mpr hs)
  aesop

end DOZZ.Proofs
