module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerAssigned

public section

namespace OAI

open IdealMobiusDivisorSum SevenEighths.InverseMoment SevenEighths.InverseInitialArithmetic SevenEighths.InverseInitialQuotientGeometry

open scoped Classical

namespace SevenEighths.InverseInitialEnergyCallerSupport

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

variable {J : ℕ} (hinj : Function.Injective (fun i => Ideal.span {p i})) (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) (S : Finset (Source (ι:=ι) J)) (u : Eisˣ) (hdiv : ∀ x ∈ S, x.divisor ⊆ x.common) (hsupport : ∀ x ∈ S, ∀i,x.assigned i∈x.common∪x.overlap) (labels : Finset (Ideal Eis)) (rows : Finset Eis) (hlabels : ∀ f ∈ labels, f ≠ 0) (hchild : ∀ x ∈ S, (initialChild (toTuple p (sectorSource u x))).2.1 ∈ labels ∧ (initialChild (toTuple p (sectorSource u x))).2.2 ∈ rows)
include hinj hpr hdiv hsupport hlabels hchild

include hp in

theorem actual_sector_energy
    (F : InitialChild → ℂ) :
    ∑ x ∈ S, ‖F (initialChild (toTuple p (sectorSource u x)))‖^2 ≤
      ∑ t ∈ quotientSet p S, ((idealDivisors t).card : ℝ)^J *
        ∑ f ∈ labels, ((idealDivisors f).card : ℝ)^(J+1) *
          ∑ k ∈ rows, ‖F (t,f,k)‖^2 := by
  let T := S.image (fun x => toTuple p (sectorSource u x))
  have he := initial_energy_projection T (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact sourceTuple_valid p hp hpr x.common x.divisor x.overlap
        (u^5*x.frequency) x.assigned (hdiv x hx) (hsupport x hx)) labels rows hlabels (by grind)
    (fun _ => 1) (fun _ _ => le_rfl) F
  simp only [one_mul] at he
  rw [show initialQuotientSet T = quotientSet p S from
    (by
        rw [initialQuotientSet, Finset.image_image]
        apply Finset.image_congr
        intro x hx
        exact source_quotient p hp x.common x.divisor (hdiv x hx))] at he
  have hs : ∑ y ∈ T, ‖F (initialChild y)‖^2 =
      ∑ x ∈ S, ‖F (initialChild (toTuple p (sectorSource u x)))‖^2 := Finset.sum_image (fun x _ y _ he => sectorSource_injective u (toTuple_injective p hinj he))
  linarith

include hp in

theorem actual_sector_signed_pair
    (c : Source (ι:=ι) J → ℂ) (A) (hA : 0 ≤ A)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ A) (F G : InitialChild → ℂ) :
    ‖∑ x ∈ S, c x * star (F (initialChild (toTuple p (sectorSource u x)))) *
        G (initialChild (toTuple p (sectorSource u x)))‖ ≤
      A * (Real.sqrt (∑ t ∈ quotientSet p S, ((idealDivisors t).card : ℝ)^J *
        ∑ f ∈ labels, ((idealDivisors f).card : ℝ)^(J+1) * ∑ k ∈ rows, ‖F (t,f,k)‖^2) *
        Real.sqrt (∑ t ∈ quotientSet p S, ((idealDivisors t).card : ℝ)^J *
        ∑ f ∈ labels, ((idealDivisors f).card : ℝ)^(J+1) * ∑ k ∈ rows, ‖G (t,f,k)‖^2)) := by
  let child := fun x : Source (ι:=ι) J => initialChild (toTuple p (sectorSource u x))
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ x ∈ S, A * (‖F (child x)‖ * ‖G (child x)‖) := by
      apply Finset.sum_le_sum
      intro x hx
      simp only [norm_mul, norm_star]
      nlinarith [mul_le_mul_of_nonneg_right (hc x hx)
        (mul_nonneg (norm_nonneg (F (child x))) (norm_nonneg (G (child x))))]
    _ = A * ∑ x ∈ S, ‖F (child x)‖ * ‖G (child x)‖ := by rw [Finset.mul_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt S _ _) hA
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt (actual_sector_energy p hp hinj hpr S u hdiv hsupport labels rows hlabels hchild F)) (Real.sqrt_le_sqrt (actual_sector_energy p hp hinj hpr S u hdiv hsupport labels rows hlabels hchild G))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hA
