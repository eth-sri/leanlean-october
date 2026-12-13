module

public import RequestProject.RiemannMappingCapArclength
public import RequestProject.JordanWinding
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import RequestProject.WindingJump
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology Real InnerProductSpace RealInnerProductSpace

local notation "D" => ball (0 : ℂ) 1
local notation "cA" => riemannCapCenterAngle
local notation "hAng" => riemannCapHalfAngle
local notation "capD" => riemannCapDerivative

private def joinCapArc (P A : ℝ → ℂ) (u : ℝ) : ℂ := if u ≤ 1 then P u else A (u - 1)

private theorem joinCapArc_lipschitz {P A : ℝ → ℂ} {KP KA : NNReal}
    (hP : LipschitzWith KP P) (hA : LipschitzWith KA A) (hjoin : A 0 = P 1) :
    LipschitzWith (max KP KA) (joinCapArc P A) := by
  have hPK : (KP : ℝ) ≤ (max KP KA : NNReal) := by exact_mod_cast le_max_left KP KA
  have hAK : (KA : ℝ) ≤ (max KP KA : NNReal) := by exact_mod_cast le_max_right KP KA
  have hord {x y : ℝ} (hxy : x ≤ y) : dist (joinCapArc P A x) (joinCapArc P A y) ≤ (max KP KA : NNReal) * dist x y := by
    by_cases hy1 : y ≤ 1
    · simp only [joinCapArc, ite_eq_left (hxy.trans hy1), ite_eq_left hy1]
      exact (hP.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hPK dist_nonneg)
    · by_cases hx1 : x ≤ 1
      · simp only [joinCapArc, ite_eq_left hx1, ite_eq_right hy1]
        have hPx := hP.dist_le_mul x 1
        have hAy := hA.dist_le_mul 0 (y - 1)
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx1), ← hjoin] at hPx
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < y - 1)] at hAy
        have ht := dist_triangle (P x) (P 1) (A (y - 1)); rw [← hjoin] at ht
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
        nlinarith [mul_le_mul_of_nonneg_right hPK (show 0 ≤ 1 - x by linarith),
          mul_le_mul_of_nonneg_right hAK (show 0 ≤ y - 1 by linarith)]
      · simp only [joinCapArc, ite_eq_right hx1, ite_eq_right hy1]
        have h := hA.dist_le_mul (x - 1) (y - 1)
        rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_right hAK dist_nonneg)
  exact LipschitzWith.of_dist_le_mul fun x y =>
    (le_total x y).elim hord fun h => by simpa only [dist_comm] using hord h

private theorem joinCapArc_injOn {P A : ℝ → ℂ} (hP : InjOn P (Icc 0 1)) (hA : InjOn A (Icc 0 1))
    (hjoin : A 0 = P 1) (hclose : A 1 = P 0) (hdisj : Disjoint (P '' Ioo 0 1) (A '' Icc 0 1)) :
    InjOn (joinCapArc P A) (Ico 0 2) := by
  have hcross : ∀ u ∈ Icc 0 1, ∀ v ∈ Ioo 1 2, P u ≠ A (v - 1) := by
    intro u hu v hv he
    have hv' : v - 1 ∈ Icc 0 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · linarith [hA (by norm_num : (1 : ℝ) ∈ Icc 0 1) hv' (hclose.trans he), hv.2]
    · rcases lt_or_eq_of_le hu.2 with hu1 | rfl
      · exact Set.disjoint_left.mp hdisj ⟨u, ⟨hu0, hu1⟩, rfl⟩ ⟨v - 1, hv', he.symm⟩
      · linarith [hA (by norm_num : (0 : ℝ) ∈ Icc 0 1) hv' (hjoin.trans he), hv.1]
  intro u hu v hv he
  by_cases hu1 : u ≤ 1 <;> by_cases hv1 : v ≤ 1 <;>
    simp only [joinCapArc, hu1, hv1, ite_true, ite_false] at he
  · exact hP ⟨hu.1, hu1⟩ ⟨hv.1, hv1⟩ he
  · exact (hcross u ⟨hu.1, hu1⟩ v ⟨lt_of_not_ge hv1, hv.2⟩ he).elim
  · exact (hcross v ⟨hv.1, hv1⟩ u ⟨lt_of_not_ge hu1, hu.2⟩ he.symm).elim
  · linarith [hA ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith, by linarith [hv.2]⟩ he]

private theorem joinCapArc_image {P A : ℝ → ℂ} (hjoin : A 0 = P 1) :
    joinCapArc P A '' Icc 0 2 = P '' Icc 0 1 ∪ A '' Icc 0 1 := by
  ext z; constructor
  · rintro ⟨u, hu, he⟩
    by_cases hu1 : u ≤ 1
    · exact Or.inl ⟨u, ⟨hu.1, hu1⟩, by simpa only [joinCapArc, ite_eq_left hu1] using he⟩
    · exact Or.inr ⟨u - 1, ⟨by linarith, by linarith [hu.2]⟩, by simpa only [joinCapArc, ite_eq_right hu1] using he⟩
  · rintro (⟨u, hu, he⟩ | ⟨v, hv, he⟩)
    · exact ⟨u, ⟨hu.1, hu.2.trans (by norm_num)⟩, by simpa only [joinCapArc, ite_eq_left hu.2] using he⟩
    · rcases eq_or_lt_of_le hv.1 with rfl | hv0
      · exact ⟨1, by norm_num, by simpa only [joinCapArc, ite_eq_left (le_refl (1 : ℝ)), ← hjoin] using he⟩
      · exact ⟨v + 1, ⟨by linarith, by linarith [hv.2]⟩, by simpa only [joinCapArc, ite_eq_right (by linarith : ¬v + 1 ≤ 1), add_sub_cancel_right] using he⟩

private theorem windingNumber_shift {β : ℝ → ℂ} (hper : Function.Periodic β (2 * π)) (t : ℝ) (w : ℂ) :
    windingNumber (fun θ => β (θ + t)) w = windingNumber β w := by
  have hp : Function.Periodic (fun θ => deriv β θ / (β θ - w)) (2 * π) := fun θ => by
    change deriv β (θ + 2 * π) / (β (θ + 2 * π) - w) = _; rw [deriv_periodic hper θ, hper θ]
  unfold windingNumber; congr 1
  rw [show deriv (fun θ => β (θ + t)) = fun θ => deriv β (θ + t) from funext (deriv_comp_add_const β t)]
  change (∫ θ in 0..2 * π, deriv β (θ + t) / (β (θ + t) - w)) = _
  rw [intervalIntegral.integral_comp_add_right (fun θ => deriv β θ / (β θ - w)) t]
  simpa only [zero_add, add_zero, add_comm] using hp.intervalIntegral_add_eq t 0

private theorem exists_graph_of_local_regular_arc {G V : ℝ → ℂ} (hGc : Continuous G) {a t b : ℝ}
    (ht : t ∈ Ioo a b) (hd : ∀ θ ∈ Ioo a b, HasDerivAt G (V θ) θ) (hVc : ContinuousAt V t)
    (hV : V t ≠ 0) (havoid : ∀ θ ∈ Icc a b, θ ≠ t → G θ ≠ G t) :
    ∃ d : ℝ, 0 < d ∧ ∃ f : ℝ → ℝ, ∀ θ ∈ Icc a b, ‖G θ - G t‖ < d →
      ((V t)⁻¹ * (G θ - G t)).im = f ((V t)⁻¹ * (G θ - G t)).re := by
  classical
  let c := (V t)⁻¹
  let x : ℝ → ℝ := fun θ => (c * (G θ - G t)).re
  let xd : ℝ → ℝ := fun θ => (c * V θ).re
  have hxd : ContinuousAt xd t := Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hVc)
  have hxd0 : xd t = 1 := by simp only [xd, c, inv_mul_cancel₀ hV, Complex.one_re]
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp
    ((hxd.tendsto.eventually (eventually_gt_nhds (by rw [hxd0]; exact one_pos))).and (isOpen_Ioo.mem_nhds ht))
  let η := ρ / 2
  have hη : 0 < η := half_pos hρ
  have hnear {θ : ℝ} (hθ : θ ∈ Icc (t - η) (t + η)) : 0 < xd θ ∧ θ ∈ Ioo a b :=
    hρsub (by rw [mem_ball, Real.dist_eq]; exact (show |θ - t| ≤ η from abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).trans_lt (by dsimp [η]; linarith))
  have hdx {θ : ℝ} (hθ : θ ∈ Ioo a b) : HasDerivAt x (xd θ) θ := by
    simpa only [x, xd, Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (((hd θ hθ).sub_const (G t)).const_mul c)
  have hxmono : StrictMonoOn x (Icc (t - η) (t + η)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun θ hθ => by
      have hn := hnear (interior_subset hθ); rw [(hdx hn.2).deriv]; exact hn.1
  let f : ℝ → ℝ := fun y => (c * (G (Function.invFunOn x (Icc (t - η) (t + η)) y) - G t)).im
  obtain ⟨d₁, hd₁, hfar₁⟩ := exists_pos_le_norm_sub hGc fun θ (hθ : θ ∈ Icc a (t - η)) =>
    havoid θ ⟨hθ.1, by linarith [hθ.2, ht.2]⟩ (by rintro rfl; linarith [hθ.2])
  obtain ⟨d₂, hd₂, hfar₂⟩ := exists_pos_le_norm_sub hGc fun θ (hθ : θ ∈ Icc (t + η) b) =>
    havoid θ ⟨by linarith [hθ.1, ht.1], hθ.2⟩ (by rintro rfl; linarith [hθ.1])
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, f, fun θ hθ hsmall => ?_⟩
  have hθm : θ ∈ Icc (t - η) (t + η) := ⟨by by_contra hn; exact not_lt_of_ge (hfar₁ θ ⟨hθ.1, le_of_not_ge hn⟩) (hsmall.trans_le (min_le_left _ _)),
    by by_contra hn; exact not_lt_of_ge (hfar₂ θ ⟨le_of_not_ge hn, hθ.2⟩) (hsmall.trans_le (min_le_right _ _))⟩
  have hp := Function.invFunOn_pos (⟨θ, hθm, rfl⟩ : x θ ∈ x '' Icc (t - η) (t + η))
  change _ = (c * (G (Function.invFunOn x (Icc (t - η) (t + η)) (x θ)) - G t)).im
  rw [hxmono.injOn hp.1 hθm hp.2]

private theorem windingNumber_jump_of_local_image_graph {β : ℝ → ℂ} {KB : NNReal}
    (hKB : LipschitzWith KB β) (hper : Function.Periodic β (2 * π)) (hinj : InjOn β (Ico 0 (2 * π)))
    {t : ℝ} {q T : ℂ} (ht : β t = q) (hT : T ≠ 0) {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hgraph : ∀ w ∈ β '' Icc 0 (2 * π), ‖w - q‖ < d → (T⁻¹ * (w - q)).im = f (T⁻¹ * (w - q)).re) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ Tendsto (fun s : ℝ =>
      windingNumber β (q + s • (Complex.I * T)) - windingNumber β (q - s • (Complex.I * T))) (𝓝[>] 0) (𝓝 σ) := by
  let ρ : ℝ → ℂ := fun θ => T⁻¹ * (β (θ + t) - q)
  have hρK : LipschitzWith (‖T⁻¹‖₊ * KB) ρ := LipschitzWith.of_dist_le_mul fun x y => by
    have hb : ‖β (x + t) - β (y + t)‖ ≤ (KB : ℝ) * dist x y := by
      simpa only [dist_eq_norm, Real.dist_eq, add_sub_add_right_eq_sub] using hKB.dist_le_mul (x + t) (y + t)
    rw [dist_eq_norm, show ρ x - ρ y = T⁻¹ * (β (x + t) - β (y + t)) by dsimp [ρ]; ring, norm_mul,
      NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have hρper : Function.Periodic ρ (2 * π) := fun θ => by
    dsimp [ρ]; rw [show (θ + 2 * π) + t = (θ + t) + 2 * π by ring, hper]
  have hρ0 : ρ 0 = 0 := by simp [ρ, ht]
  have hβc := hKB.continuous
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    ((show ContinuousAt (fun θ : ℝ => ‖β (θ + t) - q‖) 0 by fun_prop).tendsto.eventually
      (eventually_lt_nhds (by simpa [ht] using hd)))
  let η := min (δ / 2) (π / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos Real.pi_pos)
  have hηπ : η < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hg : ∀ θ ∈ Icc (-η) η, (ρ θ).im = f (ρ θ).re := fun θ hθ =>
    hgraph _ ⟨toIcoMod Real.two_pi_pos 0 (θ + t), Ico_subset_Icc_self (by simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 (θ + t)),
      by rw [toIcoMod, hper.sub_zsmul_eq]⟩
      (hδsub (by rw [mem_ball, Real.dist_eq, sub_zero]; exact (abs_le.mpr hθ).trans_lt ((min_le_left _ _).trans_lt (by linarith))))
  have hρinj : InjOn ρ (Icc (-η) η) := fun x hx y hy heq => by
    have heq' : β (x + t) = β (y + t) := by linear_combination mul_left_cancel₀ (inv_ne_zero hT) heq
    have habs : |(x + t) - (y + t)| < 2 * π := by
      rw [add_sub_add_right_eq_sub]
      exact (show |x - y| ≤ 2 * η from abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩).trans_lt (by linarith)
    linarith [jordanParam_eq_of_eq_of_abs_sub_lt hper hinj heq' habs]
  have hfar : ∀ θ ∈ Icc η (2 * π - η), ρ θ ≠ 0 := fun θ hθ heq => by
    have hh : β (θ + t) = q := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (inv_ne_zero hT))
    have habs : |(θ + t) - t| < 2 * π := by rw [add_sub_cancel_right, abs_of_pos (hη.trans_le hθ.1)]; linarith [hθ.2]
    linarith [jordanParam_eq_of_eq_of_abs_sub_lt hper hinj (hh.trans ht.symm) habs, hθ.1, hη]
  obtain ⟨σ, hσ, hlim⟩ := windingNumber_jump hρK hρper hη hηπ hρ0 hg hρinj hfar
  have hw (c : ℝ) : windingNumber ρ ((c : ℂ) * Complex.I) = windingNumber β (q + c • (Complex.I * T)) := by
    rw [windingNumber_affine _ (inv_ne_zero hT), windingNumber_shift hper, inv_inv]
    congr 1; simp only [Complex.real_smul]; ring
  refine ⟨σ, hσ, ?_⟩
  simpa only [hw, show ∀ s : ℝ, -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I by intro s; push_cast; ring,
    neg_smul, ← sub_eq_add_neg] using hlim

theorem riemannMapping_exists_unique_boundary_limit
    {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hsc : SimplyConnectedSpace Ω) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F D) (hinj : InjOn F D) (himage : F '' D = Ω)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃! p : ℂ, p ∈ frontier Ω ∧ Tendsto F (𝓝[D] ζ) (𝓝 p) := by
  have hζcl : ζ ∈ closure D := by rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, hζ]
  letI : NeBot (𝓝[D] ζ) := mem_closure_iff_nhdsWithin_neBot.mp hζcl
  have hopen : IsOpen Ω := himage ▸ RiemannInterior.isOpen_image_of_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF hinj Subset.rfl isOpen_ball
  obtain ⟨γ, ⟨K, hK⟩, hper, hγinj, hγimage⟩ := exists_jordanParam_of_isPreconnected_frontier hb hL (isPreconnected_frontier_of_simplyConnected hb hL hsc)
  obtain ⟨ρ, hρ, hball0⟩ := Metric.isOpen_iff.mp hopen (F 0) (himage ▸ ⟨0, by simp, rfl⟩)
  obtain ⟨J, hJ, hJm, hJF, hFJ⟩ := RiemannInterior.exists_holomorphic_inverse isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF hinj
  have hC : Cauchy (Filter.map F (𝓝[D] ζ)) := Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => by
    let R := min (ε / 2) ρ / 2
    have hR : 0 < R := half_pos (lt_min (half_pos hε) hρ)
    have hRε : R < ε / 2 := by have := min_le_left (ε / 2) ρ; dsimp [R]; linarith
    have hRρ : R ≤ ρ := by have := min_le_right (ε / 2) ρ; dsimp [R]; linarith
    obtain ⟨η, hη, hshort⟩ := jordanParam_exists_short_arc hK hper hγinj hR
    obtain ⟨r, G, τ, H, hr, _, hr1, hGc, _, hHlip, _, hLpos, hLξ, hGeq, hGa, hGb, hτm, hτr, _, hH, hH0, hHL, hHim, hHi⟩ :=
      riemannMapping_exists_small_lipschitz_cap F hF hinj (himage.symm ▸ hb) hζ zero_lt_one (lt_min (half_pos hη) hR)
    let a := cA ζ - hAng r; let b := cA ζ + hAng r; let L := riemannCapArcLength F ζ r a b
    obtain ⟨hab, hwidth, harc, _, _⟩ := riemannCap_geometry hζ hr hr1
    have hLp : R ≤ ‖G a - F 0‖ := hRρ.trans (by
      by_contra h; exact (hopen.frontier_eq ▸ himage ▸ hGa).2 (hball0 (by rw [mem_ball, dist_eq_norm]; linarith)))
    have hHsmall : ∀ u ∈ Icc 0 L, ‖H u - G a‖ < R := fun u hu => by
      have h := hHlip.dist_le_mul u 0
      rw [dist_eq_norm, hH0, Real.dist_eq, sub_zero, abs_of_nonneg hu.1, NNReal.coe_one, one_mul] at h
      exact (h.trans hu.2).trans_lt (hLξ.trans_le (min_le_right _ _))
    have hfinish {Γ : ℝ → ℂ} {T : ℝ} {C : NNReal} (hΓ : LipschitzWith C Γ) (hT : 0 < T) (hcl : Γ T = Γ 0)
        (hΓi : InjOn Γ (Ico 0 T)) (hcap : G '' Icc a b ⊆ Γ '' Icc 0 T) (hsub : Γ '' Icc 0 T ⊆ G '' Icc a b ∪ frontier Ω)
        (hsmall : ∀ u ∈ Icc 0 T, ‖Γ u - G a‖ < R) :
        ∃ (β : ℝ → ℂ) (KB : NNReal), LipschitzWith KB β ∧ Function.Periodic β (2 * π) ∧ InjOn β (Ico 0 (2 * π)) ∧
          G '' Icc a b ⊆ β '' Icc 0 (2 * π) ∧ β '' Icc 0 (2 * π) ⊆ G '' Icc a b ∪ frontier Ω ∧
          (∀ s ∈ Icc 0 (2 * π), ‖β s - G a‖ < R) ∧ windingNumber β (F 0) = 0 := by
      obtain ⟨β, ⟨KB, hKB⟩, hp, hii, him⟩ := exists_periodic_of_loop hΓ hT hcl hΓi
      have hβs : ∀ s ∈ Icc 0 (2 * π), ‖β s - G a‖ < R := fun s hs => by
        obtain ⟨u, hu, he⟩ := him ▸ mem_image_of_mem β hs; exact he ▸ hsmall u hu
      exact ⟨β, KB, hKB, hp, hii, him ▸ hcap, him ▸ hsub, hβs, windingNumber_eq_zero_of_image_ball hKB (by simpa using hp 0) hβs hLp⟩
    obtain ⟨β, KB, hKB, hβper, hβinj, hcap, hsub, hβball, hzero⟩ :
        ∃ (β : ℝ → ℂ) (KB : NNReal), LipschitzWith KB β ∧ Function.Periodic β (2 * π) ∧ InjOn β (Ico 0 (2 * π)) ∧
          G '' Icc a b ⊆ β '' Icc 0 (2 * π) ∧ β '' Icc 0 (2 * π) ⊆ G '' Icc a b ∪ frontier Ω ∧
          (∀ s ∈ Icc 0 (2 * π), ‖β s - G a‖ < R) ∧ windingNumber β (F 0) = 0 := by
      by_cases hend : G a = G b
      · exact hfinish hHlip hLpos (by rw [hHL, hH0]; exact hend.symm) hHi
          (by rw [hHim]) (by rw [hHim]; exact subset_union_left) hHsmall
      · have hnear : ‖G b - G a‖ < η := by
          have hd := hHlip.dist_le_mul L 0
          rw [dist_eq_norm, hHL, hH0, Real.dist_eq, sub_zero, abs_of_pos hLpos, NNReal.coe_one, one_mul] at hd
          linarith [min_le_left (η / 2) R]
        obtain ⟨A, KA, hA, hA0, hA1, hAm, hAd, hAi⟩ := hshort (G b) (hγimage.symm ▸ himage ▸ hGb) (G a) (hγimage.symm ▸ himage ▸ hGa) hnear
        have hAf : MapsTo A (Icc 0 1) (frontier Ω) := by simpa only [hγimage] using hAm
        have hGi := riemannMapping_cap_injOn_Icc F hF hinj hr.ne' (by linarith) harc hGeq hGa hGb hend
        have hHic : InjOn H (Icc 0 L) := fun u hu v hv he => by
          have hru := hτr u hu; rw [hGi (hτm u) (hτm v) ((hH u).symm.trans (he.trans (hH v)))] at hru; exact hru.symm.trans (hτr v hv)
        let P : ℝ → ℂ := fun u => H (L * u)
        have hPlip : LipschitzWith (Real.toNNReal L) P := LipschitzWith.of_dist_le_mul fun u v => by
          have h := hHlip.dist_le_mul (L * u) (L * v)
          rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (show 0 < L from hLpos)] at h
          rw [Real.coe_toNNReal _ (show 0 ≤ L from hLpos.le), Real.dist_eq]; exact h
        have hPim : P '' Icc 0 1 = H '' Icc 0 L := by
          ext z; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨L * u, ⟨mul_nonneg hLpos.le hu.1, mul_le_of_le_one_right hLpos.le hu.2⟩, rfl⟩
          · rintro ⟨u, hu, rfl⟩; exact ⟨u / L, ⟨div_nonneg hu.1 hLpos.le, (div_le_one hLpos).mpr hu.2⟩, by change H (L * (u / L)) = H u; rw [mul_div_cancel₀ _ hLpos.ne']⟩
        have hPic : InjOn P (Icc 0 1) := fun u hu v hv he =>
          mul_left_cancel₀ hLpos.ne' (hHic ⟨mul_nonneg hLpos.le hu.1, mul_le_of_le_one_right hLpos.le hu.2⟩
            ⟨mul_nonneg hLpos.le hv.1, mul_le_of_le_one_right hLpos.le hv.2⟩ he)
        have hdisj : Disjoint (P '' Ioo 0 1) (A '' Icc 0 1) := Set.disjoint_left.mpr fun z ⟨u, hu, hPu⟩ ⟨v, hv, hAv⟩ => by
          have hLu : L * u ∈ Ioo 0 L := ⟨mul_pos hLpos hu.1, mul_lt_of_lt_one_right hLpos hu.2⟩
          have hθm := hτm (L * u); have hθr := hτr (L * u) (Ioo_subset_Icc_self hLu)
          have hθi : τ (L * u) ∈ Ioo a b := ⟨lt_of_le_of_ne hθm.1 fun he => by
            rw [← he, riemannCapArcLength, intervalIntegral.integral_same] at hθr; linarith [hLu.1],
            lt_of_le_of_ne hθm.2 fun he => by rw [he] at hθr; linarith [hLu.2]⟩
          exact (hopen.frontier_eq ▸ hAv ▸ hAf hv).2 (himage ▸ ⟨circleMap ζ r (τ (L * u)), harc hθi, (hGeq hθi).symm.trans ((hH _).symm.trans hPu)⟩)
        have hjoin : A 0 = P 1 := hA0.trans (by simpa [P] using hHL.symm)
        have hclose : A 1 = P 0 := hA1.trans (by simpa [P] using hH0.symm)
        have hΓim : joinCapArc P A '' Icc 0 2 = G '' Icc a b ∪ A '' Icc 0 1 := by rw [joinCapArc_image hjoin, hPim, hHim]
        exact hfinish (joinCapArc_lipschitz hPlip hA hjoin) (by norm_num : (0 : ℝ) < 2)
          (by simp only [joinCapArc, ite_eq_right (by norm_num : ¬(2 : ℝ) ≤ 1), ite_eq_left (by norm_num : (0 : ℝ) ≤ 1),
            show (2 : ℝ) - 1 = 1 by norm_num, hclose])
          (joinCapArc_injOn hPic (hAi (Ne.symm hend)) hjoin hclose hdisj)
          (hΓim ▸ subset_union_left) (hΓim ▸ union_subset subset_union_left (by rintro _ ⟨u, hu, rfl⟩; exact Or.inr (hAf hu)))
          (fun u hu => by
            by_cases hu1 : u ≤ 1
            · simpa only [joinCapArc, ite_eq_left hu1, P] using hHsmall (L * u) ⟨mul_nonneg hLpos.le hu.1, mul_le_of_le_one_right hLpos.le hu1⟩
            · simpa only [joinCapArc, ite_eq_right hu1, ← hA1] using hAd (u - 1) ⟨by linarith, by linarith [hu.2]⟩ 1 (by norm_num))
    have hclosed : β (2 * π) = β 0 := by simpa only [zero_add] using hβper 0
    have hnotcap {z : ℂ} (hz : z ∈ D) (hne : ‖z - ζ‖ ≠ r) : F z ∉ G '' Icc a b := by
      rintro ⟨θ, hθ, he⟩
      rcases eq_or_lt_of_le hθ.1 with rfl | hθa
      · exact (hopen.frontier_eq ▸ himage ▸ hGa).2 (he ▸ himage ▸ ⟨z, hz, rfl⟩)
      · rcases lt_or_eq_of_le hθ.2 with hθb | rfl
        · exact hne ((hinj (harc ⟨hθa, hθb⟩) hz ((hGeq ⟨hθa, hθb⟩).symm.trans he)) ▸
            (by simpa only [mem_sphere, dist_eq_norm] using circleMap_mem_sphere ζ hr.le θ))
        · exact (hopen.frontier_eq ▸ himage ▸ hGb).2 (he ▸ himage ▸ ⟨z, hz, rfl⟩)
    -- Midpoint geometry and local graph + normal crossing
    let t := cA ζ; let z₀ : ℂ := (1 - r) • ζ; let q := F z₀; let T := capD F ζ r t; let N := Complex.I * T
    have hα : 0 < hAng r := Real.arccos_pos.mpr (by linarith)
    have ht : t ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hexp : Complex.exp ((t : ℂ) * Complex.I) = -ζ := by
      simpa only [t, riemannCapCenterAngle, norm_neg, hζ, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (-ζ)
    have hmid_eq : circleMap ζ r t = z₀ := by
      simp only [circleMap, hexp, z₀, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hz₀ : z₀ ∈ D := by rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hζ, mul_one]; linarith
    have hGq : G t = q := (hGeq ht).trans (congrArg F hmid_eq)
    have hT : T ≠ 0 := riemannCapDerivative_ne_zero_interior F hF hinj ζ hr t (harc ht)
    have hNeq : N = (r : ℂ) * deriv F z₀ * ζ := by
      dsimp only [N, T, riemannCapDerivative, riemannInteriorDerivative]
      rw [hmid_eq, indicator_of_mem hz₀]; simp only [circleMap, zero_add, hexp]
      calc Complex.I * (deriv F z₀ * ((r : ℂ) * -ζ * Complex.I)) = -(Complex.I * Complex.I) * ((r : ℂ) * deriv F z₀ * ζ) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    have hGinj := riemannMapping_cap_injOn_Ico F hF hinj hr.ne' (by linarith) harc hGeq hGa
    obtain ⟨d₁, hd₁, f, hgr⟩ := exists_graph_of_local_regular_arc hGc ht
      (fun θ hθ => (riemannCapDerivative_hasDerivAt F hF ζ r θ (harc hθ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ) fun _ hu => hGeq hu))
      (riemannCapDerivative_continuousAt_interior F hF ζ r t (harc ht)) hT
      (fun θ hθ hθt he => by
        rcases lt_or_eq_of_le hθ.2 with hθb | rfl
        · exact hθt (hGinj ⟨hθ.1, hθb⟩ ⟨ht.1.le, ht.2⟩ he)
        · exact (hopen.frontier_eq ▸ himage ▸ hGb).2 ((he.trans hGq) ▸ himage ▸ ⟨z₀, hz₀, rfl⟩))
    obtain ⟨d₂, hd₂, hqball⟩ := Metric.isOpen_iff.mp hopen q (himage ▸ ⟨z₀, hz₀, rfl⟩)
    obtain ⟨tβ, _, hβt⟩ := hcap ⟨t, Ioo_subset_Icc_self ht, hGq⟩
    obtain ⟨σ, hσ, hlim⟩ := windingNumber_jump_of_local_image_graph hKB hβper hβinj hβt hT (lt_min hd₁ hd₂) fun w hw hsm => by
      rcases hsub hw with ⟨θ, hθ, he⟩ | hwf
      · simpa only [hGq, he] using hgr θ hθ (by rw [hGq, he]; exact hsm.trans_le (min_le_left _ _))
      · exact ((hopen.frontier_eq ▸ hwf).2 (hqball (by rw [mem_ball, dist_eq_norm]; exact hsm.trans_le (min_le_right _ _)))).elim
    -- Inverse normal crossing
    have hqF : q ∈ F '' D := ⟨z₀, hz₀, rfl⟩
    have hDF := RiemannInterior.deriv_ne_zero_of_injOn isOpen_ball hF hinj hz₀
    have hJc : ContinuousAt J q := (hJ.differentiableAt ((himage ▸ hopen).mem_nhds hqF)).continuousAt
    have hdJ : HasDerivAt J (deriv F z₀)⁻¹ q :=
      (show HasDerivAt F (deriv F z₀) (J q) by rw [hJF z₀ hz₀]; exact (hF.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt).of_local_left_inverse
        hJc hDF (Filter.eventually_of_mem ((himage ▸ hopen).mem_nhds hqF) hFJ)
    have hdP : HasDerivAt (fun s : ℝ => q + s • N) N 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add q
    have hdJP : HasDerivAt (fun s : ℝ => J (q + s • N)) (r • ζ) 0 := by
      have hinvN : (deriv F z₀)⁻¹ * N = r • ζ := by rw [hNeq, Complex.real_smul]; field_simp [hDF]
      simpa only [Function.comp_def, hinvN] using hdJ.comp_of_eq 0 hdP (by simp)
    have hJP0 : J (q + (0 : ℝ) • N) = z₀ := by simpa using hJF z₀ hz₀
    have hzsub : z₀ - ζ = (-r) • ζ := by change (1 - r) • ζ - ζ = (-r) • ζ; rw [sub_smul, one_smul, neg_smul]; abel
    have hsqD : HasDerivAt (fun s : ℝ => ‖J (q + s • N) - ζ‖ ^ 2) (-2 * r ^ 2) 0 := by
      have h := (hdJP.sub_const ζ).norm_sq
      rw [hJP0, hzsub, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hζ] at h
      convert h using 1; ring
    have hsq0 : ‖J q - ζ‖ ^ 2 = r ^ 2 := by
      rw [hJF z₀ hz₀, hzsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr, hζ, mul_one]
    have hslope {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) (hdpos : 0 < d) : ∀ᶠ s in 𝓝[>] (0 : ℝ), g 0 < g s := by
      filter_upwards [hg.tendsto_slope_zero_right.eventually (eventually_gt_nhds hdpos), self_mem_nhdsWithin] with s hs hs0
      simp only [zero_add, smul_eq_mul] at hs
      exact sub_pos.mp ((mul_lt_mul_iff_right₀ (inv_pos.mpr hs0)).mp (by simpa only [mul_zero] using hs))
    have hplus : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖J (q + s • N) - ζ‖ ^ 2 < r ^ 2 := by
      filter_upwards [hslope hsqD.neg (by nlinarith [sq_pos_of_pos hr])] with s hs
      simp only [Pi.neg_apply, zero_smul, add_zero, hsq0] at hs; linarith
    have hminus : ∀ᶠ s in 𝓝[>] (0 : ℝ), r ^ 2 < ‖J (q - s • N) - ζ‖ ^ 2 := by
      have hsqMD : HasDerivAt (fun s : ℝ => ‖J (q - s • N) - ζ‖ ^ 2) (2 * r ^ 2) 0 := by
        convert hsqD.comp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp) using 1
        · funext s; simp only [Function.comp_def, neg_smul, sub_eq_add_neg]
        · ring
      simpa only [zero_smul, sub_zero, hsq0] using hslope hsqMD (by nlinarith [sq_pos_of_pos hr])
    have hdotE : ∀ᶠ s in 𝓝 (0 : ℝ), ‖J (q - s • N)‖ ^ 2 < ⟪J (q - s • N), ζ⟫_ℝ := by
      have hmC : ContinuousAt (fun s : ℝ => J (q - s • N)) 0 := hJc.comp_of_eq (by fun_prop) (by simp)
      have h0 : (0 : ℝ) < ⟪J (q - (0 : ℝ) • N), ζ⟫_ℝ - ‖J (q - (0 : ℝ) • N)‖ ^ 2 := by
        rw [zero_smul, sub_zero, hJF z₀ hz₀]
        simp only [z₀, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - r), hζ, mul_one,
          real_inner_smul_left, real_inner_self_eq_norm_sq]; nlinarith
      exact ((hmC.inner continuousAt_const).sub (hmC.norm.pow 2)).tendsto.eventually (eventually_gt_nhds h0) |>.mono fun _ => sub_pos.mp
    have hΩp : ∀ᶠ s in 𝓝 (0 : ℝ), q + s • N ∈ F '' D :=
      (by simpa using hdP.continuousAt.tendsto : Tendsto (fun s : ℝ => q + s • N) (𝓝 0) (𝓝 q)).eventually ((himage ▸ hopen).mem_nhds hqF)
    have hΩm : ∀ᶠ s in 𝓝 (0 : ℝ), q - s • N ∈ F '' D :=
      (by simpa using (show ContinuousAt (fun s : ℝ => q - s • N) 0 by fun_prop).tendsto : Tendsto (fun s : ℝ => q - s • N) (𝓝 0) (𝓝 q)).eventually ((himage ▸ hopen).mem_nhds hqF)
    have hcap_sub : F '' (D ∩ ball ζ r) ⊆ ball (G a) R := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_ball, dist_eq_norm]; by_contra hn
      have hwind0 := windingNumber_eq_zero_of_image_ball hKB hclosed hβball (by simpa only [norm_sub_rev] using le_of_not_gt hn)
      have hSc : IsPreconnected (F '' (D ∩ ball ζ r)) :=
        ((convex_ball (0 : ℂ) 1).inter (convex_ball ζ r)).isPreconnected.image F (hF.continuousOn.mono inter_subset_left)
      have hSdisj : Disjoint (F '' (D ∩ ball ζ r)) (β '' Icc 0 (2 * π)) := Set.disjoint_left.mpr fun v ⟨x, hx, hFx⟩ hvβ => by
        rcases hsub hvβ with hvc | hvf
        · exact hnotcap hx.1 (ne_of_lt (by simpa only [mem_ball, dist_eq_norm] using hx.2)) (hFx.symm ▸ hvc)
        · exact (hopen.frontier_eq ▸ hvf).2 (himage ▸ ⟨x, hx.1, hFx⟩)
      have heq : ∀ᶠ s in 𝓝[>] (0 : ℝ), windingNumber β (q + s • N) - windingNumber β (q - s • N) = windingNumber β (F z) := by
        filter_upwards [hplus, hminus, hdotE.filter_mono nhdsWithin_le_nhds,
          hΩp.filter_mono nhdsWithin_le_nhds, hΩm.filter_mono nhdsWithin_le_nhds] with s hsp hsm hsd hsOp hsOm
        have hw1 : windingNumber β (q + s • N) = windingNumber β (F z) := by
          rw [← hFJ _ hsOp]
          exact windingNumber_const_of_isPreconnected hKB hclosed hSc hSdisj
            ⟨_, ⟨hJm hsOp, by rw [mem_ball, dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hsp⟩, rfl⟩ ⟨z, hz, rfl⟩
        have hw2 : windingNumber β (q - s • N) = windingNumber β (F 0) := by
          let w := J (q - s • N)
          have hwD : w ∈ D := hJm hsOm
          have hmt : MapsTo (fun u : ℝ => u • w) (Icc 0 1) D := fun u hu => by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
            exact (mul_le_of_le_one_left (norm_nonneg w) hu.2).trans_lt (mem_ball_zero_iff.mp hwD)
          have hPdisj : Disjoint ((fun u : ℝ => F (u • w)) '' Icc 0 1) (β '' Icc 0 (2 * π)) :=
            Set.disjoint_left.mpr fun v ⟨u, hu, huv⟩ hvβ => by
              rcases hsub hvβ with hvc | hvf
              · have hrad : ‖w - ζ‖ ≤ ‖u • w - ζ‖ := by
                  have hident : ‖u • w - ζ‖ ^ 2 - ‖w - ζ‖ ^ 2 = (1 - u) * (2 * ⟪w, ζ⟫_ℝ - (1 + u) * ‖w‖ ^ 2) := by
                    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, real_inner_smul_left]; ring
                  have hdw : ‖w‖ ^ 2 ≤ ⟪w, ζ⟫_ℝ := hsd.le
                  have hnon : 0 ≤ 2 * ⟪w, ζ⟫_ℝ - (1 + u) * ‖w‖ ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg ‖w‖)]
                  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hnon])
                exact hnotcap (hmt hu) ((sq_lt_sq₀ hr.le (norm_nonneg _)).mp hsm |>.trans_le hrad).ne' (by simpa only [← huv] using hvc)
              · exact (hopen.frontier_eq ▸ hvf).2 (himage ▸ ⟨u • w, hmt hu, huv⟩)
          rw [← hFJ _ hsOm]
          exact windingNumber_const_of_isPreconnected hKB hclosed
            (isPreconnected_Icc.image _ (hF.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmt))
            hPdisj ⟨1, by norm_num, by simp⟩ ⟨0, by norm_num, by simp⟩
        rw [hw1, hw2, hzero, sub_zero]
      have hval := tendsto_nhds_unique (tendsto_const_nhds.congr' (heq.mono fun _ => Eq.symm)) hlim
      rw [hwind0] at hval; rcases hσ with rfl | rfl <;> norm_num at hval
    refine ⟨ball (G a) R, ?_, fun x hx y hy => by
      have h1 : dist x (G a) < R := mem_ball.mp hx; have h2 : dist (G a) y < R := by simpa only [dist_comm] using mem_ball.mp hy
      linarith [dist_triangle x (G a) y]⟩
    change F ⁻¹' ball (G a) R ∈ 𝓝[D] ζ
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds ζ hr)] with z hz hzc using hcap_sub ⟨z, ⟨hz, hzc⟩, rfl⟩⟩
  obtain ⟨p, hp⟩ := cauchy_map_iff_exists_tendsto.mp hC
  exact ⟨p, ⟨himage ▸ riemannMapping_limit_mem_frontier (l := 𝓝[D] ζ) (z := id) F hF hinj hζ self_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds) hp, hp⟩, fun q hq => tendsto_nhds_unique hq.2 hp⟩

end PolyaNeumann

end
