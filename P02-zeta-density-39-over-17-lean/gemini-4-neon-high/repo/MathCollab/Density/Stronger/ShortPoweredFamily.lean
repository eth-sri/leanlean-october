module
public import MathCollab.Density.Stronger.ShortPoweredHeight

@[expose] public section

open Real Complex Set Filter
open scoped BigOperators Topology ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density.Stronger

abbrev smoothPowerBoundOf (a δ : ℝ) : ℕ := ⌈2*a/δ⌉₊

def smoothPowerBound (σ δ : ℝ) : ℕ := smoothPowerBoundOf (lowerExponent σ) δ

def smoothPoweredFamilyScale (q : (ℤ × ℕ × ℕ) × ℕ × ℕ) : ℕ :=
  2^q.2.2*(smoothHalfScale q.1.1 q.1.2.1)^q.2.1

abbrev smoothPoweredIndicesOf (a c Y δ T : ℝ) : Finset ((ℤ × ℕ × ℕ) × ℕ × ℕ) :=
  ((smoothTaylorIndicesOf Y T).product
    ((Finset.Icc 1 (smoothPowerBoundOf a δ)).product (Finset.range (smoothPowerBoundOf a δ)))).filter
    (fun q => q.2.2 < q.2.1 ∧
      T^a ≤ (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ∧
      (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ≤ T^c)

def smoothPoweredIndices (σ δ T : ℝ) : Finset ((ℤ × ℕ × ℕ) × ℕ × ℕ) :=
  smoothPoweredIndicesOf (lowerExponent σ) (smoothingExponent σ) (detectorY σ T) δ T

def smoothPoweredFamilyCoefficient (η σ δ T : ℝ) (q : (ℤ × ℕ × ℕ) × ℕ × ℕ) (n : ℕ) : ℂ :=
  normalizedSmoothPoweredCoefficient η T (detectorX δ T) (detectorY σ T)
    q.1.1 q.1.2.1 q.1.2.2 q.2.1 n

theorem smoothPoweredFamilyScale_pos (q : (ℤ × ℕ × ℕ) × ℕ × ℕ) :
    0 < smoothPoweredFamilyScale q := by
  unfold smoothPoweredFamilyScale
  exact mul_pos (by positivity) (pow_pos (smoothHalfScale_pos _ _) _)

theorem mem_smoothPoweredIndicesOf {a c Y δ T : ℝ} {q : (ℤ × ℕ × ℕ) × ℕ × ℕ} :
    q ∈ smoothPoweredIndicesOf a c Y δ T ↔
      q.1 ∈ smoothTaylorIndicesOf Y T ∧
      1 ≤ q.2.1 ∧ q.2.1 ≤ smoothPowerBoundOf a δ ∧ q.2.2 < q.2.1 ∧
      T^a ≤ (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ∧
      (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ≤ T^c := by
  constructor
  · intro hq
    obtain ⟨hbase, hlt, hlo, hhi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hkl⟩ := Finset.mem_product.mp hbase
    obtain ⟨hk, hl⟩ := Finset.mem_product.mp hkl
    have hk' := Finset.mem_Icc.mp hk
    exact ⟨hp, hk'.1, hk'.2, hlt, hlo, hhi⟩
  · rintro ⟨hp, hk0, hkK, hl, hlo, hhi⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ?_⟩, hl, hlo, hhi⟩
    exact ⟨Finset.mem_Icc.mpr ⟨hk0, hkK⟩, Finset.mem_range.mpr (lt_of_lt_of_le hl hkK)⟩

theorem mem_smoothPoweredIndices {σ δ T : ℝ} {q : (ℤ × ℕ × ℕ) × ℕ × ℕ} :
    q ∈ smoothPoweredIndices σ δ T ↔
      q.1 ∈ smoothTaylorIndices σ T ∧
      1 ≤ q.2.1 ∧ q.2.1 ≤ smoothPowerBound σ δ ∧ q.2.2 < q.2.1 ∧
      T^(lowerExponent σ) ≤ (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ∧
      (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ≤ T^(smoothingExponent σ) :=
  mem_smoothPoweredIndicesOf

theorem smoothTaylorIndicesOf_card_eventually {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ T : ℝ in atTop, ((smoothTaylorIndicesOf (T^c) T).card : ℝ) ≤ 144*(Real.log T)^2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    log_sq_eventually_le_height] with T hT hlog hsq
  have hYlo : 1 ≤ T^c := Real.one_le_rpow hT hc0.le
  have hYhi : T^c ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hc1.le
  exact smoothTaylorIndicesOf_card_le_log
    (smoothScaleIndices_card_le_log hT hlog (by nlinarith) (by nlinarith)) hlog

theorem smoothTaylorIndices_card_eventually {σ : ℝ} (hσ : 3/4 < σ) :
    ∀ᶠ T : ℝ in atTop, ((smoothTaylorIndices σ T).card : ℝ) ≤ 144*(Real.log T)^2 :=
  smoothTaylorIndicesOf_card_eventually (smoothingExponent_pos hσ) (smoothingExponent_lt_one hσ)

theorem smoothPoweredIndicesOf_card_eventually {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (δ : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      ((smoothPoweredIndicesOf a c (T^c) δ T).card : ℝ) ≤
        144*(smoothPowerBoundOf a δ : ℝ)^2*(Real.log T)^2 := by
  filter_upwards [smoothTaylorIndicesOf_card_eventually hc0 hc1] with T hcard
  have hh := Finset.card_filter_le
    ((smoothTaylorIndicesOf (T^c) T).product
      ((Finset.Icc 1 (smoothPowerBoundOf a δ)).product (Finset.range (smoothPowerBoundOf a δ))))
    (fun q => q.2.2 < q.2.1 ∧
      T^a ≤ (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ∧
      (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ≤ T^c)
  have hc : ((smoothPoweredIndicesOf a c (T^c) δ T).card : ℝ) ≤
      ((smoothTaylorIndicesOf (T^c) T).card : ℝ)*(smoothPowerBoundOf a δ : ℝ)^2 := by
    exact_mod_cast (by simpa [smoothPoweredIndicesOf, Nat.card_Icc, pow_two] using hh)
  calc
    _ ≤ ((smoothTaylorIndicesOf (T^c) T).card : ℝ)*(smoothPowerBoundOf a δ : ℝ)^2 := hc
    _ ≤ (144*(Real.log T)^2)*(smoothPowerBoundOf a δ : ℝ)^2 :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem smoothPoweredIndices_card_eventually {σ : ℝ} (hσ : 3/4 < σ) (δ : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      ((smoothPoweredIndices σ δ T).card : ℝ) ≤
        144*(smoothPowerBound σ δ : ℝ)^2*(Real.log T)^2 :=
  smoothPoweredIndicesOf_card_eventually (smoothingExponent_pos hσ) (smoothingExponent_lt_one hσ) δ

theorem smoothPoweredFamily_admissible_of {a c η : ℝ}
    (hc1 : c < 1) (hη : 0 < η) (δ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ smoothPoweredIndicesOf a c (T^c) δ T,
      T^a ≤ (smoothPoweredFamilyScale q : ℝ) ∧
      (smoothPoweredFamilyScale q : ℝ) ≤ (2 : ℝ)^(smoothPowerBoundOf a δ)*T^c ∧
      (smoothPoweredFamilyScale q : ℝ) ≤ T ∧
      ∀ n : ℕ, ‖normalizedSmoothPoweredCoefficient η T (detectorX δ T) (T^c)
        q.1.1 q.1.2.1 q.1.2.2 q.2.1 n‖ ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    fixed_scale_factor_eventually_below_height (C := (2 : ℝ)^(smoothPowerBoundOf a δ)) hc1,
    normalizedSmoothPoweredCoefficient_eventually hη (smoothPowerBoundOf a δ)] with T hT hupper hnorm
  intro q hq
  obtain ⟨_, _, hkK, hl, hlo, hhi⟩ := mem_smoothPoweredIndicesOf.mp hq
  have hs := bounded_power_piece_scales (Nat.cast_nonneg (smoothHalfScale q.1.1 q.1.2.1)) hkK hl hlo hhi
  have he : (smoothPoweredFamilyScale q : ℝ) =
      (2 : ℝ)^q.2.2*(smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 := by
    simp [smoothPoweredFamilyScale]
  refine ⟨by rw [he]; exact hs.1, by rw [he]; exact hs.2, by rw [he]; exact hs.2.trans hupper, ?_⟩
  have hsupp := bounded_power_support_scale
    (Nat.cast_nonneg (smoothHalfScale q.1.1 q.1.2.1)) hkK hhi
  exact hnorm (detectorX δ T) (T^c) q.1.1 q.1.2.1 q.1.2.2 q.2.1 (Real.rpow_pos_of_pos (by linarith) _) hkK
    (hsupp.trans (hupper.trans (by nlinarith)))

theorem smoothPoweredFamily_admissible {σ η : ℝ}
    (hσ : 3/4 < σ) (hη : 0 < η) (δ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ smoothPoweredIndices σ δ T,
      T^(lowerExponent σ) ≤ (smoothPoweredFamilyScale q : ℝ) ∧
      (smoothPoweredFamilyScale q : ℝ) ≤ (2 : ℝ)^(smoothPowerBound σ δ)*T^(smoothingExponent σ) ∧
      (smoothPoweredFamilyScale q : ℝ) ≤ T ∧
      ∀ n : ℕ, ‖smoothPoweredFamilyCoefficient η σ δ T q n‖ ≤ 1 :=
  smoothPoweredFamily_admissible_of (smoothingExponent_lt_one hσ) hη δ

theorem smooth_long_or_short_powered_cover_of {σ a c δ η : ℝ}
    (hc : c = 3*a/2) (ha : 0 < a) (hσ' : σ ≤ 1) (hδ : 0 < δ) (hη : 0 < η)
    (hcover : ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      (∃ j ∈ smoothScaleIndices (T^c*(Real.log T)^2),
        T^(c/2) < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (T^c) j‖) ∨
      (∃ p ∈ smoothTaylorIndicesOf (T^c) T,
        detectorX δ T/4 ≤ (smoothHalfScale p.1 p.2.1 : ℝ) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ) ≤ T^(c/2) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ)^σ/(192*Real.log T) ≤
          ‖smoothTaylorMemberOf (detectorX δ T) (T^c) p ρ.im‖)) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      (∃ j ∈ smoothScaleIndices (T^c*(Real.log T)^2),
        T^(c/2) < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (T^c) j‖) ∨
      (∃ q ∈ smoothPoweredIndicesOf a c (T^c) δ T,
        (smoothPoweredFamilyScale q : ℝ)^σ*T^(-2*η) ≤
          ‖detectingPolynomial (smoothPoweredFamilyScale q)
            (normalizedSmoothPoweredCoefficient η T (detectorX δ T) (T^c)
              q.1.1 q.1.2.1 q.1.2.2 q.2.1) ρ.im‖) := by
  filter_upwards [hcover, short_scale_bounded_power ha hδ,
    exists_normalizedSmoothPowered_height hη (smoothPowerBoundOf a δ)] with T hcover hpower hheight
  intro ρ hβ hβ' hγ hγ' hzero
  rcases hcover ρ hβ hβ' hγ hγ' hzero with hlong | ⟨p, hp, hlo, hhi, hdet⟩
  · exact Or.inl hlong
  · have hc2 : c/2 = 3*a/4 := by linarith
    obtain ⟨k, hk, hkK, hklo, hkhi⟩ := hpower (smoothHalfScale p.1 p.2.1)
      hlo (by rw [← hc2]; exact hhi)
    have hupper : (smoothHalfScale p.1 p.2.1 : ℝ)^k ≤ T^c := by simpa [hc] using hkhi
    obtain ⟨l, hl, hh⟩ := hheight σ (detectorX δ T) (T^c) ρ.im
      p.1 p.2.1 p.2.2 k hσ' (by omega) hkK hdet
    exact Or.inr ⟨(p,k,l), mem_smoothPoweredIndicesOf.mpr
      ⟨hp, hk, hkK, Finset.mem_range.mp hl, hklo, hupper⟩, hh⟩

theorem smooth_long_or_short_powered_cover {σ δ η : ℝ}
    (hσ : 3/4 < σ) (hσ' : σ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      (∃ j ∈ smoothScaleIndices (detectorY σ T*(Real.log T)^2),
        T^(smoothingExponent σ/2) < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (detectorY σ T) j‖) ∨
      (∃ q ∈ smoothPoweredIndices σ δ T,
        (smoothPoweredFamilyScale q : ℝ)^σ*T^(-2*η) ≤
          ‖detectingPolynomial (smoothPoweredFamilyScale q) (smoothPoweredFamilyCoefficient η σ δ T q) ρ.im‖) :=
  smooth_long_or_short_powered_cover_of (by rw [smoothingExponent_eq])
    (by unfold lowerExponent; positivity) hσ'.le hδ hη
    (smooth_long_or_short_Taylor_cover hσ hδ.le hδ')

end MathCollab.Density.Stronger
