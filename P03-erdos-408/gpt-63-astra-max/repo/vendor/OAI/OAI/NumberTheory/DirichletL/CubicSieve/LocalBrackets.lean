module

public import OAI.NumberTheory.DirichletL.CubicSieve.CrossFactorization

@[expose] public noncomputable section

namespace OAI
open MulChar AddChar Filter Asymptotics MeasureTheory
open scoped Topology
open Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open scoped ContDiff
open Set

namespace FirstPassCubeLabels
open MixedCrossSeparation (columnPrimeCoprime quadraticCrossPhase)
open FiniteGaussPhase (canonicalProductGauss)
open EisensteinSchwartzPoisson (paperRadialFourier)

variable {ι : Type*}

section
variable (p : ι → O) [MaximalSpans p] (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (S : Finset ι) (e : ι → ℕ) (u : O)

def blockRow : ℂ :=
  finiteSexticRow (fun i : S => ⟮p i.val⟯) (fun i => hg i.val) (fun i => e i.val) u

theorem blockRow_eq_product :
    blockRow p hg S e u = ∏ i ∈ S,
      (canonicalSextic ⟮p i⟯ (hg i) ^ e i) (Ideal.Quotient.mk ⟮p i⟯ u) :=
  Finset.prod_coe_sort S fun i =>
    (canonicalSextic ⟮p i⟯ (hg i) ^ e i) <| Ideal.Quotient.mk ⟮p i⟯ u

end

theorem blockRow_union [DecidableEq ι]
    (p : ι → O) [MaximalSpans p]
    (hg : ∀ i, lambda ∉ ⟮p i⟯) (S T : Finset ι) (hd : Disjoint S T)
    (e : ι → ℕ) (u : O) :
    blockRow p hg (S ∪ T) e u = blockRow p hg S e u * blockRow p hg T e u := by
  simp only [blockRow_eq_product, Finset.prod_union hd]

section
variable (p : ι → O) [MaximalSpans p] (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (S : Finset ι)

theorem blockRow_congr (e f : ι → ℕ)
    (hef : ∀ i ∈ S, e i = f i) (u : O) : blockRow p hg S e u = blockRow p hg S f u := by
  simp only [blockRow_eq_product]
  exact Finset.prod_congr rfl fun i hi => by rw [hef i hi]

theorem blockRow_one (u : O) :
    blockRow p hg S (fun _ => 1) u = finiteSquarefreeRow (spans p) hg S u := by
  simp only [blockRow_eq_product, pow_one, finiteSquarefreeRow]

theorem blockRow_five (u : O) :
    blockRow p hg S (fun _ => 5) u = star (finiteSquarefreeRow (spans p) hg S u) := by
  simp only [blockRow_eq_product, finiteSquarefreeRow, star_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [MulChar.pow_apply' _ (by decide : (5 : ℕ) ≠ 0), canonicalSextic_conj_as_row_label]
  ring

end

variable [DecidableEq ι] (p : ι → O)

theorem threeBlockRow_factor [MaximalSpans p]
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (N P B : Finset ι) (hNP : Disjoint N P) (hNB : Disjoint N B) (hPB : Disjoint P B)
    (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (u : O) :
    blockRow p hg (N ∪ P ∪ cubeActiveSupport B v ε₁ ε₂)
      (threeBlockExponent N P v ε₁ ε₂) u =
    star (finiteSquarefreeRow (spans p) hg N u) *
      finiteSquarefreeRow (spans p) hg P u *
      blockRow p hg (cubeActiveSupport B v ε₁ ε₂)
        (fun i => conductorExponent (parity <| v i) (ε₁ i) (ε₂ i) |>.val) u := by
  have hNC : Disjoint N <| cubeActiveSupport B v ε₁ ε₂ := hNB.mono_right <| Finset.filter_subset _ _
  have hPC : Disjoint P <| cubeActiveSupport B v ε₁ ε₂ := hPB.mono_right <| Finset.filter_subset _ _
  have hN : ∀ i ∈ N, threeBlockExponent N P v ε₁ ε₂ i = 5 := by
    intro i hi; simp [threeBlockExponent, hi]
  have hP : ∀ i ∈ P, threeBlockExponent N P v ε₁ ε₂ i = 1 := by
    intro i hi
    simp [threeBlockExponent, hi, show i ∉ N from fun hn => Finset.disjoint_left.mp hNP hn hi]
  have hC : ∀ i ∈ cubeActiveSupport B v ε₁ ε₂, threeBlockExponent N P v ε₁ ε₂ i =
      (conductorExponent (parity <| v i) (ε₁ i) <| ε₂ i).val := by
    intro i hi
    simp [threeBlockExponent,
      show i ∉ N from fun hn => Finset.disjoint_left.mp hNC hn hi,
      show i ∉ P from fun hp => Finset.disjoint_left.mp hPC hp hi]
  rw [blockRow_union p hg (N ∪ P) _ <| Finset.disjoint_union_left.mpr ⟨hNC, hPC⟩,
    blockRow_union p hg N P hNP, blockRow_congr p hg N _ _ hN,
    blockRow_congr p hg P _ _ hP, blockRow_congr p hg _ _ _ hC,
    blockRow_five, blockRow_one]

variable (hp : ∀ i, p i ≠ 0) [MaximalSpans p]

theorem masked_block_radial_poisson_product
    (hinj : Function.Injective <| spans p)
    (hcop : CoprimeSpans p)
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (M S : Finset ι) (e : ι → ℕ) (he : ∀ i ∈ S, e i ≠ 0) (he6 : ∀ i ∈ S, e i < 6)
    (W : 𝒮ℂ) (lengthScale : ℝ) (hL : 0 < lengthScale) :
    (∑' z : O, rowCoprimeMask (spans p) M z * blockRow p hg S e z *
      W (‖eisEmbedding z‖ ^ 2 / lengthScale)) =
    (lengthScale : ℂ) * canonicalProductGauss (fun i : S => p i.val) (fun i => hp i.val)
      (columnPrimeCoprime p hcop S) (fun i => hg i.val) (fun i => e i.val) /
        (‖eisEmbedding <| ∏ i ∈ S, p i‖ : ℂ) *
      ∑ E ∈ M.powerset,
        let d := primeSubsetGenerator (spans p) E
        (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, ⟮p i⟯ : ℂ) * blockRow p hg S e d /
          (‖eisEmbedding d‖ ^ 2 : ℝ) *
          ∑' h : O, star (blockRow p hg S e h) * paperRadialFourier W
            (lengthScale * ‖eisEmbedding h‖ ^ 2 / (‖eisEmbedding d‖ ^ 2 * ‖eisEmbedding <| ∏ i ∈ S, p i‖ ^ 2)) := by
  let Q := fun i : S => ⟮p i.val⟯
  let q := fun i : S => p i.val
  let hQ := columnPrimeCoprime p hcop S
  let j := fun i : S => e i.val
  have h := canonical_masked_radial_poisson_collected (spans p) hinj M
    Q hQ (fun i => hg i.val) (fun i => hc i.val) j
    (fun i => he i.val i.property) (fun i => he6 i.val i.property) W lengthScale hL
  have hn : ‖eisEmbedding <| finitePrimeModulus Q‖ = ‖eisEmbedding <| ∏ i ∈ S, p i‖ := by
    rw [GaussGeneratorTransport.finitePrimeModulus_norm_eq_product q, Finset.prod_coe_sort]
  dsimp only at h
  rw [hn] at h
  have hrow : finiteSexticRow Q (fun i => hg i.val) j = blockRow p hg S e := rfl
  rw [hrow] at h
  rw [h]
  let a := fun E : Finset ι =>
    let d := primeSubsetGenerator (spans p) E
    (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, ⟮p i⟯ : ℂ) * blockRow p hg S e d /
      (‖eisEmbedding d‖ ^ 2 : ℝ)
  let F := fun E : Finset ι => fun t : ℝ =>
    let d := primeSubsetGenerator (spans p) E
    paperRadialFourier W (lengthScale * t / (‖eisEmbedding d‖ ^ 2 * ‖eisEmbedding <| ∏ i ∈ S, p i‖ ^ 2))
  have ht := GaussGeneratorTransport.gauss_weighted_finite_radial_sum_transport
    q (fun i => hp i.val) hQ (fun i => hg i.val) j M.powerset a F
  rw [hrow] at ht
  grind

def cubeBaseFactor (hg : ∀ i, lambda ∉ ⟮p i⟯) (B : Finset ι)
    (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (d h : O) : ℂ :=
  let C := cubeActiveSupport B v ε₁ ε₂
  let e := fun i => conductorExponent (parity <| v i) (ε₁ i) (ε₂ i) |>.val
  gaussBlock p hp hg C e * blockRow p hg C e d * star (blockRow p hg C e h)

section
variable (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯) (N P B : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool)
  (C₁ C₂ : Finset ι → ℂ) (d h : O)

def threeGaussRowFactor : ℂ :=
  let S := N ∪ P ∪ cubeActiveSupport B v ε₁ ε₂
  let e := threeBlockExponent N P v ε₁ ε₂
  star (MixedCrossSeparation.columnCoefficient p hp hcop hg N * C₁ N) *
    (MixedCrossSeparation.columnCoefficient p hp hcop hg P * C₂ P) *
    canonicalProductGauss (fun i : S => p i.val) (fun i => hp i.val)
      (columnPrimeCoprime p hcop S) (fun i => hg i.val) (fun i => e i.val) *
    (blockRow p hg S e d * star (blockRow p hg S e h))

def cubeTransformedPair : ℂ :=
  cubeBaseFactor p hp hg B v ε₁ ε₂ d h * quadraticCrossPhase p hg N P *
    quadraticCrossPhase p hg N (cubeOddSupport B v ε₁ ε₂) *
    quadraticCrossPhase p hg P (cubeOddSupport B v ε₁ ε₂) *
    star (FirstCauchyArithmetic.supportMobius (spans p) N *
      FirstCauchyArithmetic.firstPassColumnMinus p hp hcop hg C₁ (d * crtLabel p B v ε₁ ε₂ true) N *
      star (finiteSquarefreeRow (spans p) hg N h)) *
    (FirstCauchyArithmetic.supportMobius (spans p) P *
      FirstCauchyArithmetic.firstPassColumnPlus p hp hcop hg C₂ (d * crtLabel p B v ε₁ ε₂ false) P *
      star (finiteSquarefreeRow (spans p) hg P h))

end

theorem threeGaussRowFactor_eq_transformedPair
    (hcop : CoprimeSpans p)
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (N P B : Finset ι) (hNP : Disjoint N P) (hNB : Disjoint N B) (hPB : Disjoint P B)
    (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (C₁ C₂ : Finset ι → ℂ) (d h : O) :
    threeGaussRowFactor p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ d h =
      cubeTransformedPair p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ d h := by
  unfold threeGaussRowFactor
  dsimp only
  rw [a_weighted_three_cube_gauss p hp hcop hg hc hpr N P B hNP hNB hPB,
    threeBlockRow_factor p hg N P B hNP hNB hPB,
    threeBlockRow_factor p hg N P B hNP hNB hPB]
  simp only [cubeTransformedPair, cubeBaseFactor,
    FirstCauchyArithmetic.firstPassColumnMinus, FirstCauchyArithmetic.firstPassColumnPlus,
    finiteSquarefreeRow_mul, star_mul, star_star]
  ring

end FirstPassCubeLabels

namespace LocalReflectionBrackets

section

abbrev O := ActualEisensteinCubic.O

variable {F : Type*} [Field F] [Fintype F]

def rootCard (F : Type*) [Fintype F] : ℝ := Real.sqrt <| Fintype.card F

theorem rootCard_pos : 0 < rootCard F := by
  apply Real.sqrt_pos.mpr
  positivity

theorem rootCard_sq : rootCard F ^ 2 = (Fintype.card F : ℝ) := Real.sq_sqrt <| by positivity

variable (χ : MulChar F ℂ)

def tau (ψ : AddChar F ℂ) (j : ℕ) : ℂ :=
  (rootCard F : ℂ)⁻¹ * gaussSum (χ ^ j) ψ

def bracket (j : ℕ) (x : F) : ℂ :=
  if j = 4 then
    (rootCard F : ℂ)⁻¹ * (-1 + (Fintype.card F : ℂ) * if x = 0 then 1 else 0)
  else if j = 0 then (rootCard F : ℂ)⁻¹ * (χ ^ 2)⁻¹ x
  else (χ ^ (j + 2))⁻¹ x

section
variable (ψ : AddChar F ℂ) (j : ℕ)

def phase (ε : Fˣ) : ℂ :=
  if j = 4 then tau χ (ψ.mulShift <| -1) 4
  else if j = 0 then -tau χ ψ 2 * (χ ^ 2)⁻¹ ε
  else tau χ (ψ.mulShift <| -1) j * tau χ ψ (j + 2) * (χ ^ (j + 2))⁻¹ ε

theorem norm_tau (hχ : χ ^ j ≠ 1) (hψ : ψ.IsPrimitive) : ‖tau χ ψ j‖ = 1 :=
  ShortDraftGauss.norm_normalized_gaussSum (χ ^ j) ψ hχ hψ

end

theorem bracket_four_split (x : F) :
    bracket χ 4 x = -(rootCard F : ℂ)⁻¹ + (rootCard F : ℂ) * if x = 0 then 1 else 0 := by
  have hr : (rootCard F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| ne_of_gt rootCard_pos
  have hsq : (rootCard F : ℂ) ^ 2 = (Fintype.card F : ℂ) := by exact_mod_cast (rootCard_sq (F := F))
  simp only [bracket, ↓reduceIte]
  rw [← hsq]
  field_simp

theorem bracket_four_cube_split (n b : F) :
    bracket χ 4 (n * b ^ 3) = -(rootCard F : ℂ)⁻¹ +
      (rootCard F : ℂ) * (if n = 0 then 1 else 0) +
      (rootCard F : ℂ) * (if n ≠ 0 ∧ b = 0 then 1 else 0) := by
  rw [bracket_four_split]
  grind

theorem norm_bracket_nonexceptional (j : ℕ)
    (hj4 : j ≠ 4) (hj0 : j ≠ 0) (x : F) :
    ‖bracket χ j x‖ = if x = 0 then 0 else 1 := by
  simp only [bracket, ite_eq_right hj4, ite_eq_right hj0]
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    exact FiniteRayExpansion.norm_char_unit ((χ ^ (j + 2))⁻¹) <| Units.mk0 x hx

theorem norm_bracket_zero (x : F) :
    ‖bracket χ 0 x‖ = (rootCard F)⁻¹ * if x = 0 then 0 else 1 := by
  simp only [bracket, show (0 : ℕ) ≠ 4 by decide, ↓reduceIte, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg rootCard_pos.le]
  congr 1
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    exact FiniteRayExpansion.norm_char_unit ((χ ^ 2)⁻¹) <| Units.mk0 x hx

theorem norm_bracket_four_nonzero (x : F) (hx : x ≠ 0) :
    ‖bracket χ 4 x‖ = (rootCard F)⁻¹ := by
  rw [bracket_four_split]
  simp [hx, Complex.norm_real, Real.norm_of_nonneg rootCard_pos.le]

theorem norm_bracket_four_zero :
    ‖bracket χ 4 (0 : F)‖ = ((Fintype.card F : ℝ) - 1) / rootCard F := by
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  simp only [bracket, ↓reduceIte, mul_one, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg rootCard_pos.le]
  rw [show -1 + (Fintype.card F : ℂ) = (((Fintype.card F : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg <| sub_nonneg.mpr hq]
  ring

end

section
variable {F : Type*} [Field F] [Fintype F]

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (h6 : χ ^ 6 = 1)
  (hn : ∀ k : ℕ, k ≠ 0 → k < 6 → χ ^ k ≠ 1) (hψ : ψ.IsPrimitive) (j : ℕ)
include h6 hn

omit [Fintype F] in
theorem shifted_power_nontrivial (hj0 : j ≠ 0) (hj6 : j < 6) (hj4 : j ≠ 4) : χ ^ (j + 2) ≠ 1 := by
  by_cases hj : j = 5
  · subst j
    have heq : χ ^ (5 + 2) = χ ^ 1 := by
      rw [show (5 + 2 : ℕ) = 6 + 1 by decide, pow_add, h6, one_mul]
    grind
  grind

include hψ in
theorem phase_norm (hj6 : j < 6) (ε : Fˣ) :
    ‖phase χ ψ j ε‖ = 1 := by
  have hψminus :=
    AddChar.IsPrimitive.of_ne_one <| hψ (a := (-1 : F)) <| by simp
  by_cases hj4 : j = 4
  · subst j
    exact norm_tau χ _ 4 (hn 4 (by decide) <| by decide) hψminus
  by_cases hj0 : j = 0
  · subst j
    simp only [phase, ite_eq_right hj4, ↓reduceIte, norm_mul, norm_neg]
    rw [norm_tau χ ψ 2 (hn 2 (by decide) <| by decide) hψ,
      FiniteRayExpansion.norm_char_unit]
    norm_num
  · simp only [phase, ite_eq_right hj4, ite_eq_right hj0, norm_mul]
    rw [norm_tau χ _ j (hn j hj0 hj6) hψminus,
      norm_tau χ ψ (j + 2) (shifted_power_nontrivial χ h6 hn j hj0 hj6 hj4) hψ,
      FiniteRayExpansion.norm_char_unit]
    norm_num

end

noncomputable local instance quotientField (P : Ideal O) [P.IsMaximal] : Field <| O ⧸ P := Ideal.Quotient.field P
noncomputable local instance quotientFintype (P : Ideal O) [P.IsMaximal] : Fintype <| O ⧸ P := Fintype.ofFinite _

theorem canonical_phase_norm (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (ψ : AddChar (O ⧸ P) ℂ) (hψ : ψ.IsPrimitive)
    (j : ℕ) (hj6 : j < 6) (ε : (O ⧸ P)ˣ) :
    ‖phase (canonicalSextic P hgood) ψ j ε‖ = 1 := by
  exact phase_norm (canonicalSextic P hgood) ψ (canonicalSextic_pow_six P hgood)
    (fun k hk0 hk6 => canonicalSextic_pow_ne_one P hgood hchar hk0 hk6) hψ j hj6 ε

end LocalReflectionBrackets

namespace LocalReflectionBrackets
variable {F : Type*} [Field F] [Fintype F]

def activeRow (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (j : ℕ) (σ ε : Fˣ) (x : F) : ℂ :=
  (Fintype.card F : ℂ)⁻¹ *
    ∑ h : Fˣ, (∑ t : F, (χ ^ j) t * ψ (-(h * t))) *
      (((χ⁻¹) ^ 2) <| σ * h) * ψ (((ε : F) * x) * ((h⁻¹ : Fˣ) : F))

noncomputable local instance quotientFieldNormalized (P : Ideal O) [P.IsMaximal] : Field <| O ⧸ P := Ideal.Quotient.field P
noncomputable local instance quotientFintypeNormalized (P : Ideal O) [P.IsMaximal] : Fintype <| O ⧸ P := Fintype.ofFinite _

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

theorem canonical_A5_normalized (hchar : ringChar (O ⧸ P) ≠ 2)
    (ψ : AddChar (O ⧸ P) ℂ) (hψ : ψ.IsPrimitive)
    (j : ℕ) (hj6 : j < 6) (σ ε : (O ⧸ P)ˣ) (x : O ⧸ P) :
    activeRow (canonicalSextic P hgood) ψ j σ ε x =
      (((canonicalSextic P hgood)⁻¹) ^ 2) σ *
        phase (canonicalSextic P hgood) ψ j ε * bracket (canonicalSextic P hgood) j x := by
  have hψne : ψ ≠ 1 := by simpa only [AddChar.mulShift_one] using hψ (a := 1) one_ne_zero
  have hr : (rootCard <| O ⧸ P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| ne_of_gt rootCard_pos
  have hsq : (rootCard <| O ⧸ P : ℂ) ^ 2 = (Fintype.card <| O ⧸ P : ℂ) := by
    exact_mod_cast (rootCard_sq (F := O ⧸ P))
  by_cases hj0 : j = 0
  · subst j
    have hh := canonical_A5_jzero_active P hgood hchar ψ hψne σ ε x
    simp only [Nat.card_eq_fintype_card] at hh
    rw [activeRow, hh]
    simp only [phase, bracket, tau, show (0 : ℕ) ≠ 4 by decide, ↓reduceIte]
    rw [← hsq]
    field_simp
  by_cases hj4 : j = 4
  · subst j
    have hh := canonical_A5_jfour P hgood hchar ψ hψne σ ε x
    simp only [Nat.card_eq_fintype_card] at hh
    rw [activeRow, hh]
    have hcardunits : (Fintype.card (O ⧸ P)ˣ : ℂ) = (Fintype.card <| O ⧸ P : ℂ) - 1 := by
      rw [Fintype.card_units, Nat.cast_sub <| Fintype.card_pos_iff.mpr ⟨0⟩, Nat.cast_one]
    have hsum : (if (ε : O ⧸ P) * x = 0 then (Fintype.card (O ⧸ P)ˣ : ℂ) else -1) =
        -1 + (Fintype.card <| O ⧸ P : ℂ) * if x = 0 then 1 else 0 := by
      by_cases hx : x = 0
      · simp [hx, hcardunits]
        ring
      · simp [*]
    rw [hsum]
    simp only [phase, bracket, tau,  ↓reduceIte]
    rw [← hsq]
    field_simp
  · have hh := canonical_A5_nonexceptional P hgood hchar ψ j hj0 hj6 hj4 σ ε x
    simp only [Nat.card_eq_fintype_card] at hh
    rw [activeRow, hh]
    simp only [phase, bracket, tau, ite_eq_right hj4, ite_eq_right hj0]
    rw [← hsq]
    field_simp

theorem canonical_bracket_four_cube_split (n b : O) :
    bracket (canonicalSextic P hgood) 4 (Ideal.Quotient.mk P <| n * b ^ 3) =
      -(rootCard <| O ⧸ P : ℂ)⁻¹ + (rootCard <| O ⧸ P : ℂ) * (if n ∈ P then 1 else 0) +
      (rootCard <| O ⧸ P : ℂ) * (if n ∉ P ∧ b ∈ P then 1 else 0) := by
  rw [map_mul, map_pow, bracket_four_cube_split]
  simp only [ne_eq, Ideal.Quotient.eq_zero_iff_mem]

end LocalReflectionBrackets

end OAI
