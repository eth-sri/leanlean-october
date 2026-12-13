module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import RequestProject.Unitarity

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

lemma norm_deriv_le_of_lipschitzWith {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (x : ℝ) : ‖deriv γ x‖ ≤ K :=
  norm_deriv_le_of_lipschitz hK

/-- Fundamental theorem of calculus for Lipschitz curves. -/
theorem integral_deriv_of_lipschitz {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (a b : ℝ) : ∫ x in a..b, deriv γ x = γ b - γ a :=
  lip_ftc hK.lipschitzOnWith (hK.ae_differentiableAt.mono fun _ hx _ => hx)

lemma deriv_periodic {γ : ℝ → ℂ} (hper : Function.Periodic γ (2 * π)) :
    Function.Periodic (deriv γ) (2 * π) := fun t => by
  have : (fun x => γ (x + 2 * π)) = γ := funext hper
  rw [← deriv_comp_add_const, this]

lemma mem_image_Icc_of_periodic {γ : ℝ → ℂ} (hper : Function.Periodic γ (2 * π)) (θ : ℝ) :
    γ θ ∈ γ '' Icc 0 (2 * π) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [← hper.sub_zsmul_eq (toIcoDiv h2pi 0 θ)]
  refine mem_image_of_mem γ ?_
  have := toIcoMod_mem_Ico h2pi 0 θ
  rw [zero_add] at this
  exact ⟨this.1, this.2.le⟩

lemma IsBoundaryParam.mem_frontier {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (t : ℝ) :
    γ t ∈ frontier Ω := hγ.image ▸ mem_image_Icc_of_periodic hγ.periodic t

local notation "L" => (2 * π)
variable {γ : ℝ → ℂ}

lemma same_mod (hp : Function.Periodic γ L) (hi : InjOn γ (Ico 0 L))
    {s t : ℝ} (h : γ s = γ t) : ∃ n : ℤ, t-s = n • L := by
  have hm (u) : toIcoMod Real.two_pi_pos 0 u ∈ Ico 0 L := by
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 u
  exact (toIcoMod_eq_toIcoMod Real.two_pi_pos).mp (hi (hm s) (hm t)
    (by rw [toIcoMod,toIcoMod,hp.sub_zsmul_eq,hp.sub_zsmul_eq,h]))

lemma local_inj (hp : Function.Periodic γ L) (hi : InjOn γ (Ico 0 L)) {s t : ℝ}
    (hst : |s-t| < L) (he : γ s = γ t) : s = t := by
  obtain ⟨n, hn⟩ := same_mod hp hi he
  rw [zsmul_eq_mul] at hn
  rw [abs_sub_comm, hn, abs_mul, abs_of_pos Real.two_pi_pos] at hst
  have h : |(n:ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h)
  simpa [hn0,sub_eq_zero,eq_comm] using hn

/-- Reverse an oriented loop if necessary. -/
theorem orient_loop {Ω : Set ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hp : Function.Periodic γ L) (hi : InjOn γ (Ico 0 L)) (him : γ '' Icc 0 L = frontier Ω)
    (hs : ∃ c : ℝ, 0 < c ∧ ∀ᵐ θ, c ≤ ‖deriv γ θ‖)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (hin : ∀ z ∈ Ω, windingNumber γ z = σ)
    (hout : ∀ z, z ∉ closure Ω → windingNumber γ z = 0) : ∃ g, IsBoundaryParam Ω g := by
  rcases hσ with rfl|rfl
  · exact ⟨γ,⟨_,hK⟩,hp,hi,him,hs,hin,hout⟩
  let g t := γ (L - t)
  have hw z : windingNumber g z = -windingNumber γ z := by
    simp only [windingNumber,g,deriv_comp_const_sub,neg_div,intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun t => deriv γ t / (γ t - z)),
      sub_self,sub_zero,mul_neg]
  refine ⟨g,⟨K, LipschitzWith.of_dist_le_mul fun s t => by simpa only [g, dist_sub_left] using hK.dist_le_mul (L-s) (L-t)⟩,
    fun t => by unfold g; rw [show L-(t+L) = (L-t)-L by ring, hp.sub_eq], ?_, ?_, ?_,
    fun z hz => by simp [hw, hin z hz], fun z hz => by simp [hw, hout z hz]⟩
  · intro s hs t ht h
    have he := (local_inj hp hi (s := L-s) (t := L-t) (by rw [abs_sub_lt_iff]; constructor <;>
      linarith [hs.1,hs.2,ht.1,ht.2]) h)
    linarith
  · rw [← him]
    ext z
    constructor <;> rintro ⟨t,⟨h1,h2⟩,rfl⟩ <;>
      exact ⟨L-t,⟨by linarith, by linarith⟩,by simp [g]⟩
  · obtain ⟨c,hc,h⟩ := hs
    refine ⟨c,hc,?_⟩
    have h' : ∀ᵐ θ, c ≤ ‖deriv γ (-θ)‖ :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
    filter_upwards [h'] with θ hθ
    rw [show g = (fun t => γ (-t)) by ext t; simp [g,sub_eq_add_neg,add_comm L,hp _],
      deriv_comp_neg,norm_neg]; exact hθ

end PolyaNeumann
end
