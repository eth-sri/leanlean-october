module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicSupport
public import OAI.NumberTheory.DirichletL.Hecke.DetectorLower

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorFrequency

section
open scoped Classical ContDiff FourierTransform
open MeasureTheory HeckeFamily HeckeDetectorProfiles HeckeDetectorFourier
open HeckeDetectorCoefficientBounds HeckeDetectorFinite HeckeDetectorDyadicBridge

theorem dyadic_frequency_bound (Ω : ℝ → ℂ)
    (hΩc : HasCompactSupport Ω) (hΩ : ContDiff ℝ ∞ Ω)
    (L : ℝ) (hL : 0 ≤ L) (hwindow : tsupport Ω ⊆ Set.Icc (-L) L)
    (hΩone : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      DyadicTransfer.annularCutoff cutoff x ≠ 0 →
      DyadicTransfer.annularCutoff cutoff y ≠ 0 → Ω (Real.log x+Real.log y)=1)
    (n : ℕ) :
    ∃ C₀ Cn : ℝ, 1 ≤ C₀ ∧ 0 ≤ Cn ∧ ∀ (U Dstar F : ℝ),
      1 ≤ U → 0 < Dstar → 0 < F → ∀ (χ : Character) (s : ℂ), 0 ≤ s.re →
      ∀ j k : ℕ, ∃ t : ℝ, ‖t‖ ≤ F ∧
        ‖dyadicBlock χ cutoff cutoff Dstar (U^20) (U^21) s j k‖ ≤
          67108864*U^42*Cn/F^n + C₀*
            ‖phasePolynomial (expandedSet U)
                (inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar ((2 : ℝ)^j) s)
                (fun I => Real.log <| 𝒩 I/(2 : ℝ)^j) t *
              phasePolynomial (expandedSet U)
                (plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) ((2 : ℝ)^k) s)
                (fun I => Real.log <| 𝒩 I/(2 : ℝ)^k) t‖ := by
  obtain ⟨C₀,hC₀,hb₀⟩ := uniform_fourier_moment Ω cutoff cutoff hΩc hΩ L hL hwindow 0
  obtain ⟨Cn,hCn,hbn⟩ := uniform_fourier_moment Ω cutoff cutoff hΩc hΩ L hL hwindow n
  refine ⟨1+C₀,Cn,by linarith,hCn,?_⟩
  intro U Dstar F hU hDstar hF χ s hs j k
  let D := (2 : ℝ)^j
  let N := (2 : ℝ)^k
  let a := inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar D s
  let b := plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) N s
  let x := fun I : HeckeIdeal => Real.log <| 𝒩 I/D
  let y := fun I : HeckeIdeal => Real.log <| 𝒩 I/N
  let g := logSource Ω cutoff cutoff hΩc hΩ (cutoff.smooth ⊤) (cutoff.smooth ⊤)
    (2*D*N/Dstar) (D*N/U^20) <| D*N/U^21
  have hD : 0 < D := by dsimp [D]; positivity
  have heq : dyadicBlock χ cutoff cutoff Dstar (U^20) (U^21) s j k =
      ∑ I ∈ expandedSet U, ∑ J ∈ expandedSet U, a I*b J*g (x I+y J) := by
    rw [dyadicBlock_eq_fourier_rectangle χ cutoff cutoff Dstar (U^20) (U^21)
      (by positivity) cutoff_zero s j k]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    exact actual_pair_profile χ Ω cutoff cutoff (DyadicTransfer.annularCutoff cutoff)
      (DyadicTransfer.annularCutoff cutoff) Dstar D N (U^20) (U^21) hD (by dsimp [N]; positivity) s I J
      (fourierSet_nonzero _ I hI) (fourierSet_nonzero _ J hJ)
      <| hΩone _ _ (by positivity) <| by positivity
  obtain ⟨t,ht,hb⟩ := exists_bounded_frequency (expandedSet U) (expandedSet U) a b x y g F hF n
  refine ⟨t,ht,?_⟩
  rw [heq]
  have hg₀ : (∫ t : ℝ, ‖𝓕 g t‖) ≤ C₀ := by
    simpa only [pow_zero,one_mul] using hb₀ (2*D*N/Dstar) (D*N/U^20) (D*N/U^21)
      (by positivity) (by positivity) <| by positivity
  have hgn :=
    hbn (2*D*N/Dstar) (D*N/U^20) (D*N/U^21) (by positivity) (by positivity) <| by positivity
  have hmass := coefficient_mass χ cutoff cutoff_norm_le U Dstar D N hU s hs
  apply hb.trans
  apply add_le_add
  · calc
      _ ≤ 67108864*U^42/F^n*Cn := by
        gcongr
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_right (hg₀.trans <| by linarith) <| norm_nonneg _

end

section
open scoped Topology
open Filter

lemma logb_square_div_rpow_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun U : ℝ => Real.logb 2 U^2/U^a) atTop <| 𝓝 0 := by
  have h' := isLittleO_log_rpow_rpow_atTop (2 : ℝ) ha |>.tendsto_div_nhds_zero.const_mul (Real.log 2^2)⁻¹
  convert h' using 1
  · ext U
    rw [Real.rpow_two,Real.logb]
    ring
  · ring_nf

theorem exists_frequency_tail_order (τ : ℝ) (hτ : 0 < τ) :
    ∃ n : ℕ, ∀ C : ℝ, ∃ U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U → 1 ≤ U →
      625*Real.logb 2 U^2*(67108864*U^42*C/(U^τ)^n) ≤ 1/4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt <| 43/τ
  have he : 0 < τ*(n : ℝ)-42 := by
    have hh := div_lt_iff₀ hτ |>.mp hn
    nlinarith
  refine ⟨n,?_⟩
  intro C
  have ht' : Tendsto
      (fun U : ℝ => 625*Real.logb 2 U^2*(67108864*U^42*C/(U^τ)^n))
      atTop <| 𝓝 0 := by
    apply (show Tendsto (fun U => 625*67108864*C*
      (Real.logb 2 U^2/U^(τ*(n : ℝ)-42))) atTop (𝓝 0) by simpa using (logb_square_div_rpow_tendsto (τ*(n : ℝ)-42) he |>.const_mul <| 625*67108864*C)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    rw [Real.rpow_sub hU,Real.rpow_mul_natCast hU.le,
      show (42 : ℝ)=((42 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    field_simp
  obtain ⟨U₀,hU₀⟩ := Filter.eventually_atTop.mp <| tendsto_order.mp ht' |>.2 (1/4) <| by norm_num
  exact ⟨U₀,fun U hU hU1 => hU₀ U hU |>.le⟩

end
open scoped Classical ContDiff
open HeckeFamily HeckeDetectorProfiles HeckeDetectorFourier HeckeDetectorLower
open HeckeDetectorCoefficientBounds HeckeDetectorFinite HeckeDetectorPartition

def phaseProduct (χ : Character) (D U : ℝ) (s : ℂ) (j k : ℕ) (t : ℝ) : ℂ :=
  phasePolynomial (expandedSet U)
    (inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) D ((2 : ℝ)^j) s)
    (fun I => Real.log <| 𝒩 I/(2 : ℝ)^j) t *
  phasePolynomial (expandedSet U)
    (plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) ((2 : ℝ)^k) s)
    (fun I => Real.log <| 𝒩 I/(2 : ℝ)^k) t

theorem exists_common_frequency_witness (R θ τ : ℝ) (hR : 0 ≤ R)
    (hθ : 0 ≤ θ) (hθ' : θ < 3/4) (hτ : 0 < τ) :
    ∃ C U₀ : ℝ, 0 < C ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ χ : Character, χ.residue ≠ 1 → ∀ D : ℝ, 2 ≤ D → D ≤ U ^ᵣ (3/2) →
      (χ.modulus.absNorm : ℝ) ≤ R*U → ∀ ρ : ℂ,
      (51/100 : ℝ) ≤ ρ.re → LFunction χ ρ = 0 → |ρ.im| ≤ U^θ →
      ∃ j ∈ Finset.range <| length (⌈2*U^21⌉₊ : ℝ)+1,
        ∃ k ∈ Finset.range <| length (⌈2*U^21⌉₊ : ℝ)+1,
          ∃ t : ℝ, ‖t‖ ≤ U^τ ∧
            1 ≤ C*Real.logb 2 U^2*‖phaseProduct χ D U ρ j k t‖ ∧
            (2 : ℝ)^j < 4*D ∧ D/8 < (2 : ℝ)^j*(2 : ℝ)^k ∧
            (2 : ℝ)^j*(2 : ℝ)^k < 8*U^21 := by
  obtain ⟨Ω,hΩc,hΩ,hwindow,hΩone⟩ := exists_product_log_cutoff
  obtain ⟨n,hn⟩ := exists_frequency_tail_order τ hτ
  obtain ⟨C₀,Cn,hC₀,hCn,hfreq⟩ := dyadic_frequency_bound Ω hΩc hΩ
    (2*Real.log 2+1) (by
      have h := Real.log_nonneg <| show (1 : ℝ) ≤ 2 by norm_num
      linarith) hwindow hΩone n
  obtain ⟨UF,hUF⟩ := hn Cn
  obtain ⟨UL,hUL⟩ := exists_dyadic_zero_witness R θ hR hθ hθ'
  refine ⟨2500*C₀,max 2 <| max UF UL,by positivity,?_⟩
  intro U hU χ hχ D hD hDU hQ ρ hρ hzero hheight
  have hU2 := le_max_left _ _ |>.trans hU
  have hU1 : 1 ≤ U := by linarith
  obtain ⟨j,hj,k,hk,hblock,hsupport⟩ :=
    hUL U (le_max_right UF UL |>.trans <| le_max_right 2 _ |>.trans hU)
      χ hχ cutoff cutoff cutoff_norm_le cutoff_norm_le cutoff_one cutoff_zero cutoff_one cutoff_zero
      D hD hDU hQ ρ hρ hzero hheight
  obtain ⟨t,ht,hb⟩ := hfreq U D (U^τ) hU1 (by linarith) (by positivity) χ ρ (by linarith) j k
  have htail := hUF U (le_max_left UF UL |>.trans <| le_max_right 2 _ |>.trans hU) hU1
  have hb' := mul_le_mul_of_nonneg_left hb <| show 0 ≤ 625*Real.logb 2 U^2 by positivity
  refine ⟨j,hj,k,hk,t,ht,?_,hsupport⟩
  change ‖dyadicBlock χ cutoff cutoff D (U^20) (U^21) ρ j k‖ ≤
    67108864*U^42*Cn/(U^τ)^n+C₀*‖phaseProduct χ D U ρ j k t‖ at hb
  change 625*Real.logb 2 U^2*‖dyadicBlock χ cutoff cutoff D (U^20) (U^21) ρ j k‖ ≤
    625*Real.logb 2 U^2*(67108864*U^42*Cn/(U^τ)^n+C₀*‖phaseProduct χ D U ρ j k t‖) at hb'
  nlinarith

end OAI.SevenEighths.HeckeDetectorFrequency
