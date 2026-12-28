import GS.Geo
open Matrix NormedSpace Filter Topology
open scoped ContDiff
namespace GS
section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem uniq : ∀ᶠ p : R × R in 𝓝 (1, 1), ∀ D, D * p.1 + p.2 * D = 0 → D = 0 := by
  have h : ContinuousAt (fun p : R × R => ‖1 - p.1‖ + ‖1 - p.2‖) (1, 1) := by fun_prop
  filter_upwards [h.eventually_lt_const (u := 2) (by simp)] with p hp D hD
  have : (2:ℝ) • D = D * (1 - p.1) + (1 - p.2) * D := by
    rw [mul_sub, sub_mul, mul_one, one_mul, two_smul, sub_add_sub_comm, hD, sub_zero]
  have h1 := norm_add_le (D * (1 - p.1)) ((1 - p.2) * D)
  rw [← this, norm_smul, Real.norm_ofNat] at h1
  by_contra h
  nlinarith [norm_pos_iff.2 h, norm_mul_le D (1 - p.1), norm_mul_le (1 - p.2) D]

theorem de {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E →L[ℝ] R) (A : R) {L : E →L[ℝ] R}
    (hL : ∀ x, L x = u x * A + A * v x) : HasStrictFDerivAt (fun x => exp (u x) * A * exp (v x)) L 0 := by
  have h (u : E →L[ℝ] R) : HasStrictFDerivAt (fun x => exp (u x)) u 0 :=
    HasStrictFDerivAt.comp (g := exp) (g' := 1) 0 (by simpa using hasStrictFDerivAt_exp_zero) u.hasStrictFDerivAt
  exact (((h u).mul_const' A).mul' (h v)).congr_fderiv (by ext; simp [hL, add_comm])

/-- unitaries near 1 are products of exponentials along a splitting of the Lie algebra -/
theorem factor [StarRing R] [ContinuousStar R] [StarModule ℝ R] {𝒜 : StarSubalgebra ℝ R} {p θ : R →L[ℝ] R} (hp : ∀ x, p x = x ↔ x ∈ 𝒜 ∧ star x = -x) (hpp : ∀ x, p (p x) = p x)
    (hθ : ∀ x, p (θ x) = θ x) (he : ∀ x ∈ 𝒜, star x = -x → exp x ∈ 𝒜 ∧ exp x ∈ unitary R) {q : R → Prop} (hq : ∀ᶠ x in 𝓝 0, q x) :
    ∀ᶠ v in 𝓝 1, v ∈ 𝒜 → v ∈ unitary R → ∃ x, q x ∧ exp (θ x) * exp (p x - θ x) = v := by
  let G x := exp (θ x) * exp (p x - θ x)
  have h : HasStrictFDerivAt G p 0 := by simpa using de θ (p - θ) 1 (L := p) (by simp)
  have h1 : HasStrictFDerivAt (fun x => G x - star (G x) + (2:ℝ) • (x - p x)) ((ContinuousLinearEquiv.smulLeft (Units.mk0 (2:ℝ) two_ne_zero) : R ≃L[ℝ] R) : R →L[ℝ] R) 0 := by
    refine ((h.sub h.star).add (((hasStrictFDerivAt_id 0).sub p.hasStrictFDerivAt).const_smul (2:ℝ))).congr_fderiv ?_
    ext x
    simp [((hp _).1 (hpp x)).2]
    module
  have h0 : G 0 = 1 := by simp [G]
  have h2 := h1.eventually_right_inverse
  have h3 := h1.localInverse_tendsto
  simp only [h0, star_one, sub_self, map_zero, smul_zero, add_zero] at h2 h3
  have h4 : Tendsto (fun v : R => v - star v) (𝓝 1) (𝓝 0) := (by fun_prop : Continuous fun v : R => v - star v).tendsto' _ _ (by simp)
  have h5 := h3.comp h4
  have h6 := h.continuousAt.tendsto
  rw [h0] at h6
  filter_upwards [h5.eventually hq, h4.eventually h2, ((h6.comp h5).prodMk_nhds (continuous_star.tendsto' (1:R) 1 (star_one R))).eventually uniq] with v a1 a2 a3 a4 a5
  refine ⟨_, a1, sub_eq_zero.1 (a3 _ ?_)⟩
  dsimp only [Function.comp] at a2 ⊢
  generalize h1.localInverse _ _ _ (v - star v) = x at a2 ⊢
  have e1 := (hp _).1 (hθ x)
  have e2 := (hp _).1 (show p (p x - θ x) = _ by rw [map_sub, hpp, hθ])
  have g1 := he _ e1.1 e1.2
  have g2 := he _ e2.1 e2.2
  have g3 : G x ∈ 𝒜 := mul_mem g1.1 g2.1
  have g4 : G x ∈ unitary R := mul_mem g1.2 g2.2
  have sk {y : R} (h : y ∈ 𝒜) : p (y - star y) = y - star y := (hp _).2 ⟨sub_mem h (star_mem h), by simp⟩
  have a6 := congr(p $a2)
  rw [map_add, map_smul, map_sub p x, hpp, sub_self, smul_zero, add_zero, sk g3, sk a4] at a6
  change (G x - v) * G x + star v * (G x - v) = 0
  rw [mul_sub, (Unitary.mem_iff.1 a5).1, ← add_sub_assoc, ← add_mul, sub_add, ← a6, sub_sub_cancel, (Unitary.mem_iff.1 g4).1, sub_self]
end
end GS
