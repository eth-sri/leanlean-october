import GS.G3
import GS.LA
import GS.An
open Matrix NormedSpace Filter Topology Polynomial
open scoped ContDiff
namespace GS

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [ContinuousStar A] [StarModule ℝ A] {𝒜 : StarSubalgebra ℝ (A × A)}

theorem orbit_nhds (hc : IsCompact {u | u ∈ 𝒜 ∧ u ∈ unitary (A × A)}) (h𝒜 : IsClosed (𝒜 : Set (A × A))) {p θ : A × A →L[ℝ] A × A} (hp : ∀ x, p x = x ↔ x ∈ 𝒜 ∧ star x = -x) (hpp : ∀ x, p (p x) = p x)
    (hθ : ∀ x, p (θ x) = θ x) {P X : A} (hX : ∀ x, (p x - θ x).1 * X = X * (p x - θ x).2) {t : Set A} (ht : ∀ᶠ x in 𝓝 0, exp (θ x).1 * X * exp (-(θ x).2) ∈ t) :
    ∀ᶠ Y in 𝓝 X, (∃ u ∈ 𝒜, u ∈ unitary (A × A) ∧ u.1 * P * star u.2 = Y) → Y ∈ t := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  have C := factor hp hpp hθ (fun x h h' => ⟨NormedSpace.exp_mem h𝒜 h, NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h'⟩) ht
  have := isCompact_iff_compactSpace.1 hc
  have hf : Continuous fun u : {u | u ∈ 𝒜 ∧ u ∈ unitary (A × A)} => u.1.1 * P * star u.1.2 := by fun_prop
  refine (hf.isClosedMap.eventually_nhds_fiber (p := fun u => u.1.1 * P * star u.1.2 ∈ t) X fun u₀ h₀ => ?_).mono fun Y hY ⟨u, h1, h2, h⟩ => h ▸ hY ⟨u, h1, h2⟩ h
  have h3 : Tendsto (fun u : {u | u ∈ 𝒜 ∧ u ∈ unitary (A × A)} => u.1 * star u₀.1) (𝓝 u₀) (𝓝 1) := 
    (by fun_prop : Continuous fun u : {u | u ∈ 𝒜 ∧ u ∈ unitary (A × A)} => u.1 * star u₀.1).tendsto' _ _ (Unitary.mem_iff.1 u₀.2.2).2
  filter_upwards [h3.eventually C] with u hu
  obtain ⟨x, h4, h5⟩ := hu (mul_mem u.2.1 (star_mem u₀.2.1)) (mul_mem u.2.2 (Unitary.star_mem u₀.2.2))
  have h0 : u₀.1.1 * P * star u₀.1.2 = X := h₀
  have a1 := (Unitary.mem_iff.1 u₀.2.2).1
  have h6 : u.1.1 * P * star u.1.2 = (u.1 * star u₀.1).1 * X * star (u.1 * star u₀.1).2 := by
    have a2 : star u₀.1.1 * u₀.1.1 = 1 := congrArg Prod.fst a1
    have a3 : star u₀.1.2 * u₀.1.2 = 1 := congrArg Prod.snd a1
    simp only [← h0, Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star, star_mul, star_star, mul_assoc]
    rw [← mul_assoc _ u₀.1.1, a2, one_mul, ← mul_assoc (star u₀.1.2), a3, one_mul]
  rw [h6, ← h5]
  convert h4 using 1
  have b1 := congr(($(((hp _).1 (hθ x)).2)).2)
  have b2 := congr(($(((hp _).1 (show p (p x - θ x) = _ by rw [map_sub, hpp, hθ])).2)).2)
  have b3 := SemiconjBy.exp_neg_mul_mul_exp_eq_self (x := X) (a := -(p x - θ x).2) (b := -(p x - θ x).1) (by rw [SemiconjBy, mul_neg, neg_mul, hX])
  dsimp only [Prod.snd_star, Prod.snd_neg] at b1 b2
  rw [neg_neg] at b3
  refine .trans ?_ congr(exp (θ x).1 * $b3 * exp (-(θ x).2))
  simp only [Prod.fst_mul, Prod.snd_mul, star_mul, Prod.fst_exp, Prod.snd_exp, star_exp, b1, b2, mul_assoc]
end
end GS
