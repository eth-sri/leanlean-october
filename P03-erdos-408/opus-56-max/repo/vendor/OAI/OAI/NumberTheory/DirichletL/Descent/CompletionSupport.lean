module

public import OAI.NumberTheory.DirichletL.Descent.CompletionSplit

public section

namespace OAI.SevenEighths.InverseMoment

open CompletedGauss CanonicalRowCompletion ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

theorem marked_large_cube_sum_finite (S : Finset (Ideal O)) (D : ℕ)
    (hSp : ∀P∈S,Prime P) (Ψ) (m f z) (hm : ∀P∈S,m∈P)
    (W) (hWc : HasCompactSupport W) (b X H₀ : ℝ) (hX : 0<X)
    (hW : ∀t,W t≠0 → t≤b) (hD : b*X ≤ D) (d : Ideal O → ℂ) :
    ∑'I:Ideal O,∑'B:Ideal O,largeCubeCoefficient H₀ B*summand (rowTwist Ψ m f z) W X I B*d (I*B^3) =
      ∑B∈outsideIdealsUpTo S D,largeCubeCoefficient H₀ B*
        ∑'I:Ideal O,summand (rowTwist Ψ m f z) W X I B*d (I*B^3) := by
  rw [show ∑'I:Ideal O,∑'B:Ideal O,largeCubeCoefficient H₀ B*summand (OAI.CanonicalRowCompletion.rowTwist Ψ m f z) W X I B*d (I*B^3) = ∑'B:Ideal O,∑'I:Ideal O,largeCubeCoefficient H₀ B*summand (OAI.CanonicalRowCompletion.rowTwist Ψ m f z) W X I B*d (I*B^3) by
      let a : Ideal O×Ideal O → ℂ := fun p=>largeCubeCoefficient H₀ p.2*summand (OAI.CanonicalRowCompletion.rowTwist Ψ m f z) W X p.1 p.2*d (p.1*p.2^3)
      have hs : Summable a := summable_of_hasFiniteSupport ((completedT_finite_support (OAI.CanonicalRowCompletion.rowTwist Ψ m f z) W hWc X hX).subset (by
            intro p hp
            exact fun h=>hp (by grind)))
      let e := Equiv.prodComm (Ideal O) (Ideal O)
      calc
        _ = _ := hs.tsum_prod.symm
        _ = _ := (e.tsum_eq a).symm
        _ = _ := (e.summable_iff.mpr hs).tsum_prod]
  simp only [mul_assoc, tsum_mul_left]
  apply tsum_eq_sum
  intro B hB
  simp only [show ∀I:Ideal O,summand (rowTwist Ψ m f z) W X I B=0 by
      intro I
      by_contra hn
      exact hB (by
          have hB : B≠0 := fun h=>hn (by rw [h,summand_zero_right])
          have hb := (triple_scale_bounds (Ideal.absNorm I) (Ideal.absNorm B) 1
            (norm_at_least_one I (fun h=>hn (by rw [h,summand_zero_left]))) (norm_at_least_one B hB) (by norm_num)).2.1
          simp only [one_pow,mul_one] at hb
          apply mem_outsideIdealsUpTo.mpr
          refine ⟨Nat.one_le_iff_ne_zero.mpr (fun h=>hB (Ideal.absNorm_eq_zero_iff.mp h)),?_,?_⟩
          · exact_mod_cast (hb.trans ((div_le_iff₀ hX).mp (hW _ (fun h=>hn (by simp [summand, Vstar, h]))))).trans hD
          · intro P hP hPB
            exact hn (by simp only [summand,cubeWeight_zero_of_prime_mask Ψ m f z (hSp P hP) hPB (hm P hP),mul_zero,zero_mul])),tsum_zero,mul_zero,zero_mul]

theorem marked_inner_completed_sum (Ψ : O →* ℂ) (W) (X) (hX : 0<X)
    (B : Ideal O) (hB : B≠0) (d : Ideal O → ℂ) :
    ∑'I:Ideal O,summand Ψ W X I B*d (I*B^3) =
      cubeWeight Ψ B * (Real.sqrt (X/(Ideal.absNorm B:ℝ)^3):ℂ)⁻¹ *
        ∑'I:Ideal O,columnWeight Ψ I * W ((Ideal.absNorm I:ℝ)/(X/(Ideal.absNorm B:ℝ)^3))*d (I*B^3) := by
  have hN : 0 < (Ideal.absNorm B:ℝ) := lt_of_lt_of_le zero_lt_one (norm_at_least_one B hB)
  have ht (I:Ideal O) : summand Ψ W X I B =
      cubeWeight Ψ B * (Real.sqrt (X/ Ideal.absNorm B ^3):ℂ)⁻¹ *
        (columnWeight Ψ I * W (Ideal.absNorm I /(X/ Ideal.absNorm B ^3))) := by
    have harg : Ideal.absNorm I *(Ideal.absNorm B:ℝ)^3/X =
        Ideal.absNorm I /(X/(Ideal.absNorm B:ℝ)^3) := by
      grind
    have hn := vstar_source_normalization Ψ W (X/ Ideal.absNorm B ^3) (by positivity) I
    calc
      _ = cubeWeight Ψ B * (columnWeight Ψ I/ Real.sqrt (Ideal.absNorm I) *
          Vstar W (Ideal.absNorm I /(X/(Ideal.absNorm B:ℝ)^3))) := by
        rw [summand,harg]
        ring
      _ = _ := by grind
  simp_rw [ht]
  simp only [mul_assoc, tsum_mul_left]
