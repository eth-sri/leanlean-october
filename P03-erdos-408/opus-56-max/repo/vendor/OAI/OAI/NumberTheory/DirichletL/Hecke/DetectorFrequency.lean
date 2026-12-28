module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFourierWitness
public import OAI.NumberTheory.DirichletL.Hecke.DetectorProfilesCutoffs
public import OAI.NumberTheory.DirichletL.Hecke.DetectorCoefficientBounds
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicSupport

public section

namespace OAI

open MeasureTheory

open scoped ContDiff FourierTransform

namespace SevenEighths.HeckeDetectorFrequency

open HeckeFamily HeckeDetectorProfiles HeckeDetectorFourier HeckeDetectorCoefficientBounds HeckeDetectorFinite HeckeDetectorDyadicBridge

theorem dyadic_frequency_bound (Ω : ℝ → ℂ)
    (hΩc : HasCompactSupport Ω) (hΩ : ContDiff ℝ ∞ Ω)
    (L) (hL : 0 ≤ L) (hwindow : tsupport Ω ⊆ Set.Icc (-L) L)
    (hΩone : ∀ x y, 0 ≤ x → 0 ≤ y →
      DyadicTransfer.annularCutoff cutoff x ≠ 0 →
      DyadicTransfer.annularCutoff cutoff y ≠ 0 → Ω (Real.log x+Real.log y)=1)
    (n) :
    ∃ C₀ Cn, 1 ≤ C₀ ∧ 0 ≤ Cn ∧ ∀ U Dstar F,
      1 ≤ U → 0 < Dstar → 0 < F → ∀ χ s, 0 ≤ s.re →
      ∀ j k, ∃ t, ‖t‖ ≤ F ∧
        ‖dyadicBlock χ cutoff cutoff Dstar (U^20) (U^21) s j k‖ ≤
          67108864*U^42 *Cn/F^n + C₀*
            ‖phasePolynomial (expandedSet U)
                (inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar (2 ^j) s)
                (fun I => Real.log (Ideal.absNorm I / 2 ^j)) t *
              phasePolynomial (expandedSet U)
                (plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) (2 ^k) s)
                (fun I => Real.log (Ideal.absNorm I / 2 ^k)) t‖ := by
  obtain ⟨C₀,hC₀,hb₀⟩ := uniform_fourier_moment Ω cutoff cutoff hΩc hΩ L hL hwindow 0
  obtain ⟨Cn,hCn,hbn⟩ := uniform_fourier_moment Ω cutoff cutoff hΩc hΩ L hL hwindow n
  refine ⟨1+C₀,Cn,by linarith,hCn,?_⟩
  intro U Dstar F hU hDstar hF χ s hs j k
  let D : ℝ := 2^j
  let N : ℝ := 2^k
  let a := inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar D s
  let b := plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) N s
  let x := fun I : Ideal O => Real.log ((Ideal.absNorm I : ℝ)/D)
  let y := fun I : Ideal O => Real.log ((Ideal.absNorm I : ℝ)/N)
  let g := logSource Ω cutoff cutoff hΩc hΩ (cutoff.smooth ⊤) (cutoff.smooth ⊤)
    (2*D*N/Dstar) (D*N/U^20) (D*N/U^21)
  obtain ⟨t,ht,hb⟩ := exists_bounded_frequency (expandedSet U) (expandedSet U) a b x y g F hF n
  refine ⟨t,ht,?_⟩
  rw [show dyadicBlock χ cutoff cutoff Dstar (U^20) (U^21) s j k = ∑ I ∈ expandedSet U, ∑ J ∈ expandedSet U, a I*b J*g _ by
      rw [show dyadicBlock χ cutoff cutoff Dstar (U^20) (U^21) s j k = ∑ J∈fourierSet (U^21), ∑ K∈fourierSet (U^21), OAI.SevenEighths.HeckeDetectorPartition.pairCoefficient χ cutoff cutoff Dstar (U^20) (U^21) s (J,K)* DyadicTransfer.annularCutoff cutoff ((J.absNorm : ℝ)/(2 : ℝ)^j)* DyadicTransfer.annularCutoff cutoff ((K.absNorm : ℝ)/(2 : ℝ)^k) by
          have hU : 0< U^21 := (by positivity)
          have hT := cutoff_zero
          unfold dyadicBlock
          calc
            _ = ∑ p∈fourierSet (U^21) ×ˢ fourierSet (U^21),
                OAI.SevenEighths.HeckeDetectorPartition.pairCoefficient χ cutoff cutoff Dstar (U^20) (U^21) s p *
                  DyadicTransfer.annularCutoff cutoff (p.1.absNorm/2^j) *
                  DyadicTransfer.annularCutoff cutoff (p.2.absNorm/2^k) := by
              apply Finset.sum_subset (by
                  intro p hp
                  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
                  have hb : ⌈2* U^21 ⌉₊ ≤ ⌈16* U^21 ⌉₊ := Nat.ceil_mono (by linarith)
                  exact Finset.mem_product.mpr
                    ⟨OAI.ConcretePrimeRowBridge.mem_idealsUpTo.mpr ⟨(OAI.ConcretePrimeRowBridge.mem_idealsUpTo.mp h1).1,(OAI.ConcretePrimeRowBridge.mem_idealsUpTo.mp h1).2.trans hb⟩,
                     OAI.ConcretePrimeRowBridge.mem_idealsUpTo.mpr ⟨(OAI.ConcretePrimeRowBridge.mem_idealsUpTo.mp h2).1,(OAI.ConcretePrimeRowBridge.mem_idealsUpTo.mp h2).2.trans hb⟩⟩)
              intro p hp hn
              rw [pairCoefficient_support χ cutoff cutoff Dstar (U^20) (U^21) hU hT s p hn, zero_mul, zero_mul]
            _ = _ := Finset.sum_product _ _ _]
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      intro J hJ
      exact show HeckeDetectorPartition.pairCoefficient χ cutoff cutoff Dstar (U^20) (U^21) s (I,J)* (DyadicTransfer.annularCutoff cutoff) ((Ideal.absNorm I : ℝ)/D)*(DyadicTransfer.annularCutoff cutoff) ((Ideal.absNorm J : ℝ)/N) = inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar D s I*plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) N s J* logSourceFun Ω cutoff cutoff (2*D*N/Dstar) (D*N/ U^20) (D*N/ U^21) (Real.log ((Ideal.absNorm I : ℝ)/D)+Real.log ((Ideal.absNorm J : ℝ)/N)) by
          have hD : 0 < D := (by positivity)
          have hN : 0 < N := (by positivity)
          have hI := (fourierSet_nonzero _ I hI)
          have hJ := (fourierSet_nonzero _ J hJ)
          have hΩ : (DyadicTransfer.annularCutoff cutoff) ((Ideal.absNorm I : ℝ)/D) ≠ 0 → (DyadicTransfer.annularCutoff cutoff) ((Ideal.absNorm J : ℝ)/N) ≠ 0 → Ω (Real.log ((Ideal.absNorm I : ℝ)/D)+Real.log ((Ideal.absNorm J : ℝ)/N)) = 1 := (hΩone _ _ (by positivity) (by positivity))
          by_cases hW₁ : (DyadicTransfer.annularCutoff cutoff) ((Ideal.absNorm I : ℝ)/D) = 0
          · simp [hW₁, inverseCoefficient]
          by_cases hW₂ : (DyadicTransfer.annularCutoff cutoff) ((Ideal.absNorm J : ℝ)/N) = 0
          · simp [hW₂, plainCoefficient]
          have hscale (R : ℝ) := show D*N/R *Real.exp (Real.log (↑(Ideal.absNorm I) /D)+Real.log (↑(Ideal.absNorm J) /N)) = ↑(Ideal.absNorm I) * ↑(Ideal.absNorm J) /R by
              rw [Real.exp_add, Real.exp_log (div_pos (show 0 < (Ideal.absNorm I : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)) hD), Real.exp_log (div_pos (show 0 < (Ideal.absNorm J : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)) hN)]
              field_simp
          unfold HeckeDetectorPartition.pairCoefficient inverseCoefficient plainCoefficient logSourceFun
          rw [hΩ hW₁ hW₂, one_mul, show 2*D*N/Dstar *Real.exp (Real.log (Ideal.absNorm I /D)+Real.log (Ideal.absNorm J /N)) = 2*(Ideal.absNorm I * Ideal.absNorm J)/Dstar by
              calc
                _ = 2*(D*N/Dstar *Real.exp
                  (Real.log ((Ideal.absNorm I : ℝ)/D)+Real.log (Ideal.absNorm J /N))) := by ring
                _ = _ := by rw [hscale]; ring, hscale (U^20), hscale (U^21), map_mul]
          simp only [map_mul, Nat.cast_mul, expNeg]
          push_cast
          ring_nf]
  have hmass := show (∑ I ∈ expandedSet U, ‖inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar D s I‖)* ∑ I ∈ expandedSet U, ‖plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) N s I‖ ≤ 67108864*U^42 by
      have hV := cutoff_norm_le
      have hi : ∑ I ∈ expandedSet U,
          ‖inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar D s I‖ ≤ 8192*U^21 := by
        have h := Finset.sum_le_sum (s := expandedSet U)
          (fun I hI => show ‖inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar D s I‖ ≤ 2 by
              simp only [inverseCoefficient,norm_mul]
              calc
                _ ≤ (1 : ℝ)*1*1*2 := by
                  gcongr
                  · exact CubicEisenstein.norm_ideal_moebius_le_one I
                  · exact OAI.SevenEighths.HeckeDetectorTail.weighted_norm_le_one χ s hs I
                  · exact hV _
                  · exact annular_norm_le_two cutoff hV _
                _ = _ := by norm_num)
        simp only [Finset.sum_const, nsmul_eq_mul] at h
        linarith [expandedSet_count U hU]
      have hh := mul_le_mul hi (show ∑ I ∈ expandedSet U, ‖plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) N s I‖ ≤ 8192*U^21 by
          have h := Finset.sum_le_sum (s := expandedSet U)
            (fun I hI => show ‖plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) N s I‖ ≤ 2 by
                simp only [plainCoefficient,norm_mul]
                calc
                  _ ≤ _ := mul_le_mul (OAI.SevenEighths.HeckeDetectorTail.weighted_norm_le_one χ s hs I)
                    (annular_norm_le_two cutoff hV _) (norm_nonneg _) (by norm_num)
                  _ = _ := by norm_num)
          simp only [Finset.sum_const,nsmul_eq_mul] at h
          linarith [expandedSet_count U hU])
        (Finset.sum_nonneg (fun I hI => norm_nonneg _)) (by positivity)
      apply hh.trans_eq
      ring
  apply hb.trans
  apply add_le_add
  · calc
      _ ≤ 67108864*U^42 /F^n *Cn := by
        apply mul_le_mul
        · gcongr
        · exact hbn _ _ _ (by positivity) (by positivity) (by positivity)
        · positivity
        · positivity
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_right ((show ∫ t : ℝ, ‖(𝓕 g) t‖ ≤ C₀ by
      simpa  using hb₀ _ _ _
        (by positivity) (by positivity) (by positivity)).trans (by linarith)) (norm_nonneg _)
