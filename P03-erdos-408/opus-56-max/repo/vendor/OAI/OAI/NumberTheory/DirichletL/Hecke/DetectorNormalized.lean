module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorCommonFrequency
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicCutoff

public section

namespace OAI

open Set

namespace SevenEighths.HeckeDetectorNormalized

open HeckeFamily HeckeDyadic HeckeDetectorFourier HeckeDetectorProfiles HeckeDetectorDyadicBridge HeckeDetectorDyadicProfiles HeckeDetectorFrequency

theorem exists_normalized_product (R θ τ : ℝ) (hR : 0≤R)
    (hθ : 0≤θ) (hθ' : θ<3/4) (hτ : 0<τ) :
    ∃ C U₀, 0<C ∧ ∀ U, U₀≤U →
      ∀ χ, χ.residue≠1 → ∀ Dstar, 2≤Dstar → Dstar≤U^(3/2 : ℝ) →
      χ.modulus.absNorm ≤R*U → ∀ ρ,
      51/100 ≤ρ.re → LFunction χ ρ=0 → |ρ.im|≤U^θ →
      ∃ j∈Finset.range (HeckeDetectorPartition.length (⌈2*U^21⌉₊)+1),
        ∃ k∈Finset.range (HeckeDetectorPartition.length (⌈2*U^21⌉₊)+1),
          ∃ t, ‖t‖≤U^τ ∧
            1≤C* Real.logb 2 U ^2*(2 ^j)^(1/2-ρ.re)*(2 ^k)^(1/2-ρ.re)*
              (‖polynomial χ true (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar (2 ^j))
                  (2 ^j) ρ.re (2*Real.pi*t-ρ.im)‖ *
               ‖polynomial χ false positiveAnnular (2 ^k) ρ.re (2*Real.pi*t-ρ.im)‖) ∧
            2 ^j<4*Dstar ∧ Dstar/8< 2 ^j* 2 ^k ∧
            2 ^j* 2 ^k<8*U^21 := by
  obtain ⟨C,U₀,hC,hbound⟩ := show ∃ C U₀ : ℝ, 0 < C ∧ ∀ U : ℝ, U₀ ≤ U → ∀ χ : Character, χ.residue ≠ 1 → ∀ D : ℝ, 2 ≤ D → D ≤ U^(3/2 : ℝ) → (χ.modulus.absNorm : ℝ) ≤ R*U → ∀ ρ : ℂ, (51/100 : ℝ) ≤ ρ.re → LFunction χ ρ = 0 → |ρ.im| ≤ U^θ → ∃ j ∈ Finset.range (OAI.SevenEighths.HeckeDetectorPartition.length (⌈2*U^21⌉₊ : ℝ)+1), ∃ k ∈ Finset.range (OAI.SevenEighths.HeckeDetectorPartition.length (⌈2*U^21⌉₊ : ℝ)+1), ∃ t : ℝ, ‖t‖ ≤ U^τ ∧ 1 ≤ C* Real.logb 2 U ^2*‖phaseProduct χ D U ρ j k t‖ ∧ (2 : ℝ)^j < 4*D ∧ D/8 < (2 : ℝ)^j*(2 : ℝ)^k ∧ (2 : ℝ)^j*(2 : ℝ)^k < 8*U^21 by
      obtain ⟨Ω,hΩc,hΩ,hwindow,hΩone⟩ := exists_product_log_cutoff
      obtain ⟨n,hn⟩ := exists_frequency_tail_order τ hτ
      obtain ⟨C₀,Cn,hC₀,hCn,hfreq⟩ := dyadic_frequency_bound Ω hΩc hΩ
        (2*Real.log 2+1) (by positivity) hwindow hΩone n
      obtain ⟨UF,hUF⟩ := hn Cn
      obtain ⟨UL,hUL⟩ := show ∃ U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U → ∀ (χ : Character), χ.residue ≠ 1 → ∀ (V T : ℝ → ℂ), (∀ x : ℝ, ‖V x‖ ≤ 1) → (∀ x : ℝ, ‖T x‖ ≤ 1) → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1) → (∀ x : ℝ, 2 ≤ x → V x = 0) → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x = 1) → (∀ x : ℝ, 2 ≤ x → T x = 0) → ∀ D : ℝ, 2 ≤ D → D ≤ U^(3/2 : ℝ) → (χ.modulus.absNorm : ℝ) ≤ R*U → ∀ ρ : ℂ, (51/100 : ℝ) ≤ ρ.re → LFunction χ ρ = 0 → |ρ.im| ≤ U^θ → ∃ j ∈ Finset.range (OAI.SevenEighths.HeckeDetectorPartition.length (⌈2*U^21⌉₊ : ℝ)+1), ∃ k ∈ Finset.range (OAI.SevenEighths.HeckeDetectorPartition.length (⌈2*U^21⌉₊ : ℝ)+1), (1/2 : ℝ) ≤ 625* Real.logb 2 U ^2*‖OAI.SevenEighths.HeckeDetectorFinite.dyadicBlock χ V T D (U^20) (U^21) ρ j k‖ ∧ (2 : ℝ)^j < 4*D ∧ D/8 < (2 : ℝ)^j*(2 : ℝ)^k ∧ (2 : ℝ)^j*(2 : ℝ)^k < 8*U^21 by
          obtain ⟨U₁,hU₁⟩ := show ∃ U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U → ∀ (χ : Character), χ.residue ≠ 1 → ∀ (V T : ℝ → ℂ), (∀ x : ℝ, ‖V x‖ ≤ 1) → (∀ x : ℝ, ‖T x‖ ≤ 1) → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1) → (∀ x : ℝ, 2 ≤ x → V x = 0) → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x = 1) → ∀ D : ℝ, 2 ≤ D → D ≤ U^(3/2 : ℝ) → (χ.modulus.absNorm : ℝ) ≤ R*U → ∀ ρ : ℂ, (51/100 : ℝ) ≤ ρ.re → LFunction χ ρ = 0 → |ρ.im| ≤ U^θ → (1/2 : ℝ) ≤ ‖∑' I : Ideal O, OAI.SevenEighths.HeckeDetectorTail.terminalTerm χ V T D (U^20) (U^21) ρ I‖ by
              obtain ⟨UG,hUG⟩ := OAI.SevenEighths.GammaZeroDetector.detector_uniform_small R θ (1/8) hR hθ hθ' (by norm_num)
              obtain ⟨UT,hUT⟩ := OAI.SevenEighths.HeckeDetectorTail.terminalRemainder_uniform_small 1 1 (1/8) (by norm_num) (by norm_num) (by norm_num)
              refine ⟨max 2 (max UG UT),?_⟩
              intro U hU χ hχ V T hVb hTb hVone hVzero hTone D hD hDU hQ ρ hρ hzero hheight
              have hU2 : 2 ≤ U := (le_max_left _ _).trans hU
              have hU1 : 1 ≤ U := by linarith
              have hi := OAI.SevenEighths.HeckeDetectorTail.terminal_sum_identity χ V T 1 1 D (U^20) (U^21) (by norm_num)
                hVb hTb hD (by positivity) hVone hVzero ρ (by linarith)
              rw [(show HasSum (HeckeDetectorWitnessArithmetic.exponentialTerm χ V D ρ (U ^ 20)) (OAI.SevenEighths.GammaZeroDetector.detectorIntegral χ V D (U ^ 20) ρ) by
                  have hD : 0 < D := (by linarith)
                  have h := (show HasSum (OAI.SevenEighths.GammaDetectorExpansion.pairExponential χ V D ρ (U ^ 20)) (OAI.SevenEighths.GammaZeroDetector.detectorIntegral χ V D (U ^ 20) ρ) by
                      unfold OAI.SevenEighths.GammaDetectorExpansion.pairExponential OAI.SevenEighths.GammaZeroDetector.detectorIntegral
                      simpa only [OAI.SevenEighths.GammaDetectorExpansion.pairGamma_tsum χ V hD hVzero (by linarith), OAI.SevenEighths.GammaDetectorExpansion.line] using OAI.SevenEighths.GammaDetectorExpansion.gamma_expansion (OAI.SevenEighths.GammaDetectorExpansion.pairCoefficient χ V D) OAI.SevenEighths.GammaDetectorExpansion.pairNorm
                            (fun p => by unfold OAI.SevenEighths.GammaDetectorExpansion.pairNorm; positivity) (OAI.SevenEighths.GammaDetectorExpansion.pairCoefficient_zero_norm χ V D)
                            ρ (by positivity) (by
                                apply (show Summable (fun p : Ideal O × Ideal O => ‖OAI.SevenEighths.GammaDetectorExpansion.pairCoefficient χ V D p * (OAI.SevenEighths.GammaDetectorExpansion.pairNorm p : ℂ)^(-(ρ+2))‖) by
                                    simpa only [OAI.SevenEighths.GammaDetectorExpansion.pairTerm_eq] using
                                      (OAI.SevenEighths.GammaDetectorExpansion.cutoffTerm_hasSum χ V hD hVzero (ρ+2)).summable.norm.mul_norm
                                        (IdealEuler.weighted_summable_norm _ (idealCoeff_norm_le_one χ) (ρ+2) (by norm_num; linarith))).congr
                                intro p
                                by_cases hp : OAI.SevenEighths.GammaDetectorExpansion.pairNorm p = 0
                                · simp [OAI.SevenEighths.GammaDetectorExpansion.pairCoefficient_zero_norm χ V D p hp]
                                · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_le_of_ne (by unfold OAI.SevenEighths.GammaDetectorExpansion.pairNorm; positivity) (Ne.symm hp))]
                                  simp)).tsum_fiberwise
                    (fun p : Ideal O × Ideal O => p.1*p.2)
                  change HasSum (fun J : Ideal O => ∑' p : CompletedGauss.MulFiber J,
                    OAI.SevenEighths.GammaDetectorExpansion.pairExponential χ V D ρ (U ^ 20) p.val) _ at h
                  simpa only [OAI.SevenEighths.GammaDetectorExpansion.pairExponential_fiber] using h).tsum_eq] at hi
              have hn := norm_sub_le
                (OAI.SevenEighths.GammaZeroDetector.detectorIntegral χ V D (U^20) ρ - ∑' I : Ideal O, OAI.SevenEighths.HeckeDetectorTail.terminalRemainder χ V T D (U^20) (U^21) ρ I)
                (∑' I : Ideal O, OAI.SevenEighths.HeckeDetectorTail.terminalTerm χ V T D (U^20) (U^21) ρ I)
              rw [←show Complex.exp (-1/(U^20 : ℝ)) = OAI.SevenEighths.GammaZeroDetector.detectorIntegral χ V D (U^20) ρ - ∑' I : Ideal O, OAI.SevenEighths.HeckeDetectorTail.terminalRemainder χ V T D (U^20) (U^21) ρ I - ∑' I : Ideal O, OAI.SevenEighths.HeckeDetectorTail.terminalTerm χ V T D (U^20) (U^21) ρ I by grind] at hn
              linarith [hUG U ((le_max_left UG UT).trans ((le_max_right 2 _).trans hU)) hU1 χ hχ V hVb D (by linarith) hDU hQ ρ hρ hzero hheight, hUT U ((le_max_right UG UT).trans ((le_max_right 2 _).trans hU)) hU1 χ V T hVb hTb hTone D ρ (by linarith), norm_sub_le (OAI.SevenEighths.GammaZeroDetector.detectorIntegral χ V D (U^20) ρ) (∑' I : Ideal O, OAI.SevenEighths.HeckeDetectorTail.terminalRemainder χ V T D (U^20) (U^21) ρ I), show (3/4 : ℝ) ≤ ‖Complex.exp (-1/((U^20 : ℝ) : ℂ))‖ by
                  have hUp : 0 < U := by linarith
                  have hp : 4 ≤ U^20 := by
                    calc
                      4 ≤ _ := by nlinarith
                      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ U) (by norm_num : 2 ≤ 20)
                  have hi : 1/ U^20 ≤ 1/4 := by
                    gcongr
                  rw [Complex.norm_exp, show (-1/((U^20 : ℝ) : ℂ)).re = -1/ U^20 by rw [show -1 = ((-1 : ℝ) : ℂ) by norm_num,←Complex.ofReal_div,Complex.ofReal_re]]
                  have hh := Real.add_one_le_exp (-1/ U^20)
                  grind]
          refine ⟨max 2 U₁,?_⟩
          intro U hU χ hχ V T hVb hTb hVone hVzero hTone hTzero D hD hDU hQ ρ hρ hzero hheight
          have hU2 : 2 ≤ U := (le_max_left _ _).trans hU
          have hUpos : 0 < U := by linarith
          obtain ⟨j,hj,k,hk,hb⟩ := OAI.SevenEighths.HeckeDetectorFinite.exists_dyadic_block χ V T D (U^20) (U^21)
            (by positivity) hTzero hVone hVzero ρ (1/2) (hU₁ U ((le_max_right _ _).trans hU) χ hχ V T hVb hTb hVone hVzero hTone D hD hDU hQ ρ hρ hzero hheight)
          refine ⟨j,hj,k,hk,?_,OAI.SevenEighths.HeckeDetectorFinite.nonzero_block_scale_bounds χ V T D (U^20) (U^21)
            (by linarith) (by positivity) hTzero hVone hVzero ρ j k (by
                intro hz
                rw [hz,norm_zero,mul_zero] at hb
                norm_num at hb)⟩
          exact hb.trans (mul_le_mul_of_nonneg_right
            (HeckeDetectorBudget.source_pair_count_bound U hU2) (norm_nonneg _))
      refine ⟨2500*C₀,max 2 (max UF UL),by positivity,?_⟩
      intro U hU χ hχ D hD hDU hQ ρ hρ hzero hheight
      have hU2 : 2 ≤ U := (le_max_left _ _).trans hU
      have hU1 : 1 ≤ U := by linarith
      obtain ⟨j,hj,k,hk,hblock,hsupport⟩ :=
        hUL U ((le_max_right UF UL).trans ((le_max_right 2 _).trans hU))
          χ hχ cutoff cutoff cutoff_norm_le cutoff_norm_le cutoff_one cutoff_zero cutoff_one cutoff_zero
          D hD hDU hQ ρ hρ hzero hheight
      obtain ⟨t,ht,hb⟩ := hfreq U D (U^τ) hU1 (by linarith) (by positivity) χ ρ (by linarith) j k
      have htail := hUF U ((le_max_left UF UL).trans ((le_max_right 2 _).trans hU)) hU1
      have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 625* Real.logb 2 U ^2 by positivity)
      refine ⟨j,hj,k,hk,t,ht,?_,hsupport⟩
      change 625* Real.logb 2 U ^2 *‖OAI.SevenEighths.HeckeDetectorFinite.dyadicBlock χ cutoff cutoff D (U^20) (U^21) ρ j k‖ ≤
        625* Real.logb 2 U ^2 *(67108864*U^42 *Cn/(U^τ)^n+C₀*‖phaseProduct χ D U ρ j k t‖) at hb'
      nlinarith
  refine ⟨C,U₀,hC,?_⟩
  intro U hU χ hχ Dstar hD hDU hQ ρ hρ hzero hheight
  obtain ⟨j,hj,k,hk,t,ht,hb,hd,hn,hprod⟩ := hbound U hU χ hχ Dstar hD hDU hQ ρ hρ hzero hheight
  refine ⟨j,hj,k,hk,t,ht,?_,hd,hn,hprod⟩
  rw [show ‖phaseProduct χ Dstar U ρ j k t‖ = ((2 : ℝ)^j)^(1/2-ρ.re)*((2 : ℝ)^k)^(1/2-ρ.re)* (‖polynomial χ true (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar ((2 : ℝ)^j)) ((2 : ℝ)^j) ρ.re (2*Real.pi*t-ρ.im)‖ * ‖polynomial χ false positiveAnnular ((2 : ℝ)^k) ρ.re (2*Real.pi*t-ρ.im)‖) by
      obtain ⟨hj,hk⟩ := scales_le_eight_terminal (U^21) j k hprod
      have hDj : 0<(2 : ℝ)^j := by positivity
      have hNk : 0<(2 : ℝ)^k := by positivity
      unfold phaseProduct
      rw [norm_mul, ← show inverseCoefficient χ cutoff positiveAnnular Dstar (2 ^ j) ρ= inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar (2 ^ j) ρ by
          funext J
          unfold inverseCoefficient
          rw [positiveAnnular_eq _ (div_nonneg (Nat.cast_nonneg _) hDj.le)],
        ← show plainCoefficient χ positiveAnnular (2 ^ k) ρ= plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) (2 ^ k) ρ by
            funext J
            unfold plainCoefficient
            rw [positiveAnnular_eq _ (div_nonneg (Nat.cast_nonneg _) hNk.le)]]
      exact pair_phase_norm χ cutoff positiveAnnular positiveAnnular Dstar (2^j) (2^k)
        hDj hNk ρ t (fourierSet (U^21)) (fourierSet (U^21))
        (fourierSet_nonzero (U^21)) (fourierSet_nonzero (U^21))
        (by
            intro J hJ hw
            apply annular_covered (U^21) (2^j) hDj hj positiveAnnular positiveAnnular_zero J hJ
            exact (mul_ne_zero_iff.mp hw).2)
        (annular_covered (U^21) (2^k) hNk hk positiveAnnular positiveAnnular_zero)] at hb
  grind
