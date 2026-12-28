module

public import OAI.NumberTheory.DirichletL.Descent.Completion

public section

namespace OAI.SevenEighths.InverseMoment

open CompletedGauss

open scoped Classical

local notation "O" => ActualEisensteinCubic.O

variable (Ψ : O →* ℂ) (W : ℝ → ℂ) (hW : HasCompactSupport W) (X : ℝ)
include hW

theorem marked_cube_inverse_finite_support (hX : 0 < X) (d : Ideal O → ℂ) :
    (Function.support (fun H : Ideal O =>
      (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ H *
        markedCompletedT Ψ W (X / (Ideal.absNorm H : ℝ) ^ 3) (fun A => d (H^3*A)))).Finite := by
  apply ((markedExpandedTerm_finite_support Ψ W hW X hX d).image (fun p => p.2.1)).subset
  intro H hH
  by_contra hn
  apply hH
  dsimp only
  rw [weighted_markedCompletedT_reopen]
  simp only [show ∀ I J, markedExpandedTerm Ψ W X d I H J = 0 by
      intro I J
      by_contra hz
      exact hn ⟨(I, H, J), hz, rfl⟩, tsum_zero]

variable (H₀ : ℝ) (hX : 0 < X) (d : Ideal O → ℂ)
include hX

theorem marked_large_cube_inner_reopen (I) :
    (∑' H : Ideal O,∑' J : Ideal O,
      if H₀ ≤ Ideal.absNorm H then markedExpandedTerm Ψ W X d I H J else 0) =
    ∑' B : Ideal O,largeCubeCoefficient H₀ B*summand Ψ W X I B*d (I*B^3) := by
  let f : Ideal O → ℂ := fun B =>
    columnWeight Ψ I/(Real.sqrt (Ideal.absNorm I : ℝ) : ℂ)*
      Vstar W ((Ideal.absNorm I : ℝ)*(Ideal.absNorm B : ℝ)^3/X)*d (I*B^3)
  have heq (H J : Ideal O) :
      (UniqueFactorizationMonoid.moebius H : ℂ)*cubeWeight Ψ (H*J)*f (H*J)=markedExpandedTerm Ψ W X d I H J := by
    simp only [f,markedExpandedTerm,expandedTerm,map_mul,Nat.cast_mul,mul_pow,mul_assoc]
  have hf := markedExpandedTerm_finite_support Ψ W hW X hX d
  have hp : (Function.support (fun p : Ideal O × Ideal O => markedExpandedTerm Ψ W X d I p.1 p.2)).Finite := by
    change ((fun p : Ideal O × Ideal O => (I,p)) ⁻¹'
      Function.support (fun p : Ideal O × Ideal O × Ideal O => markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2)).Finite
    exact Set.Finite.preimage (fun a _ b _ hab => (Prod.mk.inj hab).2) hf
  have hg := large_cube_convolution H₀ (cubeWeight Ψ) (cubeWeight_zero Ψ) f (by grind)
  rw [show (∑' H : Ideal O, ∑' J : Ideal O,
      if H₀ ≤ (Ideal.absNorm H : ℝ) then markedExpandedTerm Ψ W X d I H J else 0)=
      ∑' B : Ideal O,largeCubeCoefficient H₀ B*cubeWeight Ψ B*f B by simpa only [heq] using hg]
  apply tsum_congr
  intro B
  dsimp [f,summand]
  ring

theorem marked_large_cube_reopen :
    (∑' H : Ideal O, if H₀ ≤ Ideal.absNorm H then
      UniqueFactorizationMonoid.moebius H *cubeWeight Ψ H*
        markedCompletedT Ψ W (X/ Ideal.absNorm H ^3) (fun A => d (H^3*A)) else 0) =
    ∑' I : Ideal O,∑' B : Ideal O,largeCubeCoefficient H₀ B*summand Ψ W X I B*d (I*B^3) := by
  let F : Ideal O × Ideal O × Ideal O → ℂ := fun p =>
    if H₀ ≤ (Ideal.absNorm p.2.1 : ℝ) then markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2 else 0
  have hF : Summable F := summable_of_hasFiniteSupport
    ((markedExpandedTerm_finite_support Ψ W hW X hX d).subset (by
      intro p hp
      by_contra hn
      have he : markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2=0 := not_ne_iff.mp hn
      exact hp (by grind)))
  let e : Ideal O × Ideal O × Ideal O ≃ Ideal O × Ideal O × Ideal O := {
    toFun := fun p => (p.2.1,p.1,p.2.2)
    invFun := fun p => (p.2.1,p.1,p.2.2)
    left_inv := by grind
    right_inv := by grind }
  have hswap : Summable (fun p => F _) := e.summable_iff.mpr hF
  calc
    _ = ∑' H : Ideal O,∑' I : Ideal O,∑' J : Ideal O,
        if H₀ ≤ (Ideal.absNorm H : ℝ) then markedExpandedTerm Ψ W X d I H J else 0 := by
      apply tsum_congr
      intro H
      by_cases h : H₀ ≤ (Ideal.absNorm H : ℝ)
      · simp only [ite_eq_left h,weighted_markedCompletedT_reopen]
      · simp only [ite_eq_right h,tsum_zero]
    _ = ∑' p : Ideal O × Ideal O × Ideal O,F _ := by
      rw [hswap.tsum_prod]
      apply tsum_congr
      intro H
      exact (hswap.prod_factor H).tsum_prod.symm
    _ = _ := e.tsum_eq F
    _ = _ := by
      rw [hF.tsum_prod]
      apply tsum_congr
      intro I
      exact (hF.prod_factor I).tsum_prod
    _ = _ := tsum_congr (marked_large_cube_inner_reopen Ψ W hW X H₀ hX d)

theorem marked_completed_cube_inverse_split :
    (Real.sqrt X : ℂ)⁻¹* ∑' I : Ideal O,columnWeight Ψ I*d I*W (Ideal.absNorm I /X) =
    (∑' H : Ideal O, if Ideal.absNorm H <H₀ then
      UniqueFactorizationMonoid.moebius H *cubeWeight Ψ H*
        markedCompletedT Ψ W (X/ Ideal.absNorm H ^3) (fun A => d (H^3*A)) else 0) +
    ∑' I : Ideal O,∑' B : Ideal O,largeCubeCoefficient H₀ B*summand Ψ W X I B*d (I*B^3) := by
  let f := fun H : Ideal O => UniqueFactorizationMonoid.moebius H *cubeWeight Ψ H*
    markedCompletedT Ψ W (X/ Ideal.absNorm H ^3) (fun A => d (H^3*A))
  have hf := marked_cube_inverse_finite_support Ψ W hW X hX d
  rw [marked_cube_inverse Ψ W hW X hX d,←marked_large_cube_reopen Ψ W hW X H₀ hX d]
  rw [← (summable_of_hasFiniteSupport (hf.subset (by
        intro H hH
        by_contra hn
        have he : f H=0 := not_ne_iff.mp hn
        exact hH (by grind)))).tsum_add (summable_of_hasFiniteSupport (hf.subset (by
        intro H hH
        by_contra hn
        have he : f H=0 := not_ne_iff.mp hn
        exact hH (by grind))))]
  grind
