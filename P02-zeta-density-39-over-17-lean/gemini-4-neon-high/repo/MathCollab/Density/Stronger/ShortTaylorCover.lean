module
public import MathCollab.Density.Stronger.ShortFixedFamily

@[expose] public section

open Complex Set Filter
open scoped BigOperators Topology ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density.Stronger

abbrev smoothTaylorIndicesOf (Y T : ℝ) : Finset (ℤ × ℕ × ℕ) :=
  (smoothScaleIndices (Y*(Real.log T)^2)).product
    ((Finset.range 2).product (Finset.range (detectorTaylorCutoff T+1)))

abbrev smoothTaylorMemberOf (X Y : ℝ) (p : ℤ × ℕ × ℕ) (t : ℝ) : ℂ :=
  genericTaylorPolynomial (smoothShortCoefficient X Y ((2 : ℝ)^p.1))
    (smoothHalfScale p.1 p.2.1) p.2.2 t

def smoothTaylorIndices (σ T : ℝ) : Finset (ℤ × ℕ × ℕ) :=
  smoothTaylorIndicesOf (detectorY σ T) T

def smoothTaylorMember (σ δ T : ℝ) (p : ℤ × ℕ × ℕ) (t : ℝ) : ℂ :=
  smoothTaylorMemberOf (detectorX δ T) (detectorY σ T) p t

theorem smoothTaylorIndicesOf_card_le_log {Y T : ℝ}
    (hD : ((smoothScaleIndices (Y*(Real.log T)^2)).card : ℝ) ≤ 6*Real.log T)
    (hlog : 1 ≤ Real.log T) :
    ((smoothTaylorIndicesOf Y T).card : ℝ) ≤ 144*(Real.log T)^2 := by
  have hJ := detectorTaylorCutoff_le_log hlog
  have h0 : 0 ≤ Real.log T := by linarith
  calc
    _ = ((smoothScaleIndices (Y*(Real.log T)^2)).card : ℝ)*
        (2*(detectorTaylorCutoff T+1 : ℕ)) := by simp [smoothTaylorIndicesOf]
    _ ≤ (6*Real.log T)*(2*(12*Real.log T)) := by push_cast; gcongr
    _ = _ := by ring

theorem smoothTaylorIndices_card_le_log {σ T : ℝ}
    (hD : ((smoothScaleIndices (detectorY σ T*(Real.log T)^2)).card : ℝ) ≤ 6*Real.log T)
    (hlog : 1 ≤ Real.log T) :
    ((smoothTaylorIndices σ T).card : ℝ) ≤ 144*(Real.log T)^2 :=
  smoothTaylorIndicesOf_card_le_log hD hlog

theorem shortTaylor_cutoff_error_eventually :
    ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ 1 ≤ Real.log T ∧
      3*T^(-1 : ℝ) ≤ 1/(96*Real.log T) := by
  have ht := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  norm_num at ht
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/288 by norm_num))] with T hT hlog hh
  refine ⟨hT, hlog, ?_⟩
  have hTpos : 0 < T := by linarith
  have hlo : Real.log T < T/288 := (div_lt_iff₀ hTpos).mp hh |>.trans_eq (by ring)
  rw [Real.rpow_neg_one]
  apply (le_div_iff₀ (by positivity : 0 < 96*Real.log T)).mpr
  rw [show 3*T⁻¹*(96*Real.log T) = (288*Real.log T)/T by ring]
  exact (div_le_one hTpos).mpr (by linarith)

theorem smooth_short_Taylor_cover_of {σ δ c : ℝ} {Y : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hc : c < 1) (hY : ∀ T, 0 < T → 0 < Y T) :
    ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (j : ℤ),
      σ ≤ ρ.re → ρ.re ≤ 1 →
      j ∈ smoothScaleIndices (Y T*(Real.log T)^2) →
      detectorX δ T/2 < (2 : ℝ)^j →
      (2 : ℝ)^j ≤ T^(c/2) →
      (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (Y T) j‖ →
      ∃ p ∈ smoothTaylorIndicesOf (Y T) T, p.1 = j ∧
        detectorX δ T/4 ≤ (smoothHalfScale p.1 p.2.1 : ℝ) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ) ≤ T^(c/2) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ)^σ/(192*Real.log T) ≤
          ‖smoothTaylorMemberOf (detectorX δ T) (Y T) p ρ.im‖ := by
  filter_upwards [shortTaylor_cutoff_error_eventually] with T ⟨hT, hlog, hsmall⟩
  intro ρ j hβ hβ' hj hlo hhi hblock
  have hTpos : 0 < T := by linarith
  have hN : (2 : ℝ)^j ≤ T^2 := hhi.trans (by
    rw [← Real.rpow_natCast T 2]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num; linarith))
  have hs : 3*T^(-1 : ℝ) ≤ 1/(4*(24*Real.log T)) := by convert hsmall using 1; ring
  obtain ⟨hjpos, e, he, r, hr, hh⟩ := exists_smoothBlock_Taylor_member (hY T hTpos) hT (by positivity)
    (by linarith : 0 ≤ ρ.re) hβ' hN hs hblock
  have hscale := smoothHalfScale_bounds hjpos (Finset.mem_range.mp he)
  refine ⟨(j,e,r), Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨he, hr⟩⟩,
    rfl, by linarith, hscale.2.trans hhi, ?_⟩
  have hp : (smoothHalfScale j e : ℝ)^σ ≤ (smoothHalfScale j e : ℝ)^ρ.re :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast smoothHalfScale_pos j e) hβ
  have hb := div_le_div_of_nonneg_right hp (show 0 ≤ 192*Real.log T by positivity)
  exact hb.trans (by convert hh using 1; ring)

theorem smooth_short_Taylor_cover {σ δ : ℝ} (hσ : 3/4 < σ) :
    ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (j : ℤ),
      σ ≤ ρ.re → ρ.re ≤ 1 →
      j ∈ smoothScaleIndices (detectorY σ T*(Real.log T)^2) →
      detectorX δ T/2 < (2 : ℝ)^j →
      (2 : ℝ)^j ≤ T^(smoothingExponent σ/2) →
      (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (detectorY σ T) j‖ →
      ∃ p ∈ smoothTaylorIndices σ T, p.1 = j ∧
        detectorX δ T/4 ≤ (smoothHalfScale p.1 p.2.1 : ℝ) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ) ≤ T^(smoothingExponent σ/2) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ)^σ/(192*Real.log T) ≤
          ‖smoothTaylorMember σ δ T p ρ.im‖ :=
  smooth_short_Taylor_cover_of (by linarith) (smoothingExponent_lt_one hσ)
    (fun _ hT => Real.rpow_pos_of_pos hT _)

theorem smooth_long_or_short_Taylor_cover_of {σ δ c : ℝ} {Y : ℝ → ℝ}
    (hdet : ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      ∃ j ∈ smoothScaleIndices (Y T*(Real.log T)^2),
        detectorX δ T/2 < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (Y T) j‖)
    (hshort : ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (j : ℤ),
      σ ≤ ρ.re → ρ.re ≤ 1 →
      j ∈ smoothScaleIndices (Y T*(Real.log T)^2) →
      detectorX δ T/2 < (2 : ℝ)^j →
      (2 : ℝ)^j ≤ T^(c/2) →
      (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (Y T) j‖ →
      ∃ p ∈ smoothTaylorIndicesOf (Y T) T, p.1 = j ∧
        detectorX δ T/4 ≤ (smoothHalfScale p.1 p.2.1 : ℝ) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ) ≤ T^(c/2) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ)^σ/(192*Real.log T) ≤
          ‖smoothTaylorMemberOf (detectorX δ T) (Y T) p ρ.im‖) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      (∃ j ∈ smoothScaleIndices (Y T*(Real.log T)^2),
        T^(c/2) < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (Y T) j‖) ∨
      (∃ p ∈ smoothTaylorIndicesOf (Y T) T,
        detectorX δ T/4 ≤ (smoothHalfScale p.1 p.2.1 : ℝ) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ) ≤ T^(c/2) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ)^σ/(192*Real.log T) ≤
          ‖smoothTaylorMemberOf (detectorX δ T) (Y T) p ρ.im‖) := by
  filter_upwards [hdet, hshort] with T hdet hshort ρ hβ hβ' hγ hγ' hzero
  obtain ⟨j, hj, hlo, hh⟩ := hdet ρ hβ hβ' hγ hγ' hzero
  by_cases hs : (2 : ℝ)^j ≤ T^(c/2)
  · obtain ⟨p, hp, _, hp0, hp1, hp2⟩ := hshort ρ j hβ hβ'.le hj hlo hs hh
    exact Or.inr ⟨p, hp, hp0, hp1, hp2⟩
  · exact Or.inl ⟨j, hj, lt_of_not_ge hs, hh⟩

theorem smooth_long_or_short_Taylor_cover {σ δ : ℝ}
    (hσ : 3/4 < σ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      (∃ j ∈ smoothScaleIndices (detectorY σ T*(Real.log T)^2),
        T^(smoothingExponent σ/2) < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (detectorY σ T) j‖) ∨
      (∃ p ∈ smoothTaylorIndices σ T,
        detectorX δ T/4 ≤ (smoothHalfScale p.1 p.2.1 : ℝ) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ) ≤ T^(smoothingExponent σ/2) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ)^σ/(192*Real.log T) ≤
          ‖smoothTaylorMember σ δ T p ρ.im‖) :=
  smooth_long_or_short_Taylor_cover_of (smoothDetector_eventually_large hσ hδ hδ')
    (smooth_short_Taylor_cover (δ := δ) hσ)

end MathCollab.Density.Stronger
