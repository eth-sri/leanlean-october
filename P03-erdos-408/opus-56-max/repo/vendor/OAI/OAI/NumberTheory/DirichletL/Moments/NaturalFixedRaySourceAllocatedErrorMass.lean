module

public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceAllocatedProfile
public import OAI.NumberTheory.DirichletL.Moments.OriginalReflectionErrorMass
public import OAI.NumberTheory.DirichletL.Moments.OriginalRadialComparison

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentNaturalFixedRaySource

open HeckeFamily ConcreteTraceCRT CenteredMomentCommonMaskExpansion CenteredMomentCounting CenteredMomentComparisonReflection CenteredMomentOriginalReflectionErrorMass

theorem naturalSlot_ideal_bound (χ) (pool)
    (β) (b M P) (hM : 0≤M) (hP : 0<P)
    (hβ : ∀I∈pool,‖β I‖≤M)
    (hs : ∀I∈pool,β I≠0 → (I.absNorm:ℝ)≤b*P) :
    ‖naturalSlot χ pool β P‖≤ 128*max 1 b*M *Real.sqrt P := by
  let f : Ideal O→ℂ:=fun I=>if I∈pool then idealCoeff χ I*β I else 0
  have hh:=norm_tsum_ideal_ball f (max 1 b*P) M (by positivity) hM (show f 0=0 by grind) (by
      intro I
      by_cases hi : I∈pool
      · simp only [f,ite_eq_left hi,norm_mul]
        exact (mul_le_mul (idealCoeff_norm_le_one χ I) (hβ I hi) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
      · simpa only [f,ite_eq_right hi,norm_zero] using hM) (by
      intro I hi
      exact (hs I (by grind) (by grind)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 b) hP.le))
  rw [show ∑'I:Ideal O,f I =∑I∈pool,idealCoeff χ I*β I by
      rw [tsum_eq_sum (s:=pool) (fun I hi=>by grind)]
      exact Finset.sum_congr rfl (fun I hi=>by grind)] at hh
  unfold naturalSlot
  rw [←inverse_half_power P hP.le]
  apply normalized_linear_bound P _ hP
  linarith

theorem radialEnergy_le_absolute_mass (R) (keep)
    (Φ) (K) (hPhi : ∀z:O,0≤(Φ (‖eisEmbedding z‖^2/K)).re)
    (hs : Summable (fun z:O=>‖Φ (‖eisEmbedding z‖^2/K)‖*‖R z‖^2)) :
    CenteredMomentOriginalRadialComparison.radialEnergy R keep Φ K≤
      ∑'z:O,‖Φ (‖eisEmbedding z‖^2/K)‖*‖R z‖^2 := by
  let f:=fun z:O=>if keep z then ‖R z‖^2*(Φ (‖eisEmbedding z‖^2/K)).re else 0
  have hn (z:O):0≤f z:=by dsimp only [f];split_ifs;exact mul_nonneg (sq_nonneg _) (hPhi z);exact le_rfl
  have hb (z:O):f z≤‖Φ (‖eisEmbedding z‖^2/K)‖*‖R z‖^2 := by
    dsimp only [f]
    split_ifs
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (Complex.re_le_norm (Φ _)) (sq_nonneg ‖R z‖)
    · positivity
  exact (Summable.of_nonneg_of_le hn hb hs).tsum_le_tsum hb hs
