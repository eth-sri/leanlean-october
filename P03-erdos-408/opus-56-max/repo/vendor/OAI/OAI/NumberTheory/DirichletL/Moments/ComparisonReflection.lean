module

public import OAI.NumberTheory.DirichletL.Hecke.Primitive
public import OAI.NumberTheory.DirichletL.Hecke.Dyadic
public import OAI.NumberTheory.DirichletL.Detector.RadialMellin

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentComparisonReflection

open HeckeFamily HeckePrimitive ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson ConcretePrimeRowBridge GaussGeneratorTransport

local notation "O" => HeckeFamily.O

local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

lemma residue_zero (c) [NeZero c] (χ)
    (hu : ∀u:Oˣ,χ (Ideal.Quotient.mk (Ideal.span {c}) u.val)=1) (hχ : χ≠1) :
    elementCoeff (character c χ hu) 0=0 := by
  let := show Nontrivial (O⧸Ideal.span {c}) by
      by_contra h
      have : Subsingleton (O⧸Ideal.span {c}) := not_nontrivial_iff_subsingleton.mp h
      apply hχ
      ext x
      simp [show x=1 from Subsingleton.elim _ _]
  change χ (Ideal.Quotient.mk (Ideal.span {c}) 0)=0
  rw [map_zero,χ.map_zero]

section
variable (η : Character) (W : ℝ→ℂ) (X : ℝ)

theorem radial_ideal_reindex
    (hzero : elementCoeff η 0=0)
    (hs : Summable (fun z => elementCoeff η z*W (‖eisEmbedding z‖^2/X))) :
    ∑' z : O,elementCoeff η z*W (‖eisEmbedding z‖^2/X) =
      6*∑' I : NI,idealCoeff η I.val*W (I.val.absNorm /X) := by
  rw [UnrestrictedIdealReindex.tsum_unit_invariant_of_zero
        (fun z => elementCoeff η z*W _) hs
        (by grind)
        (fun u z => by rw [elementCoeff_unit_mul,norm_eisEmbedding_unit_mul])]
  congr 1
  apply tsum_congr
  intro I
  rw [eisEmbedding_norm_sq_eq_absNorm_span,span_idealGenerator]
  congr 1
  exact (IdealCharacter.ofResidue_of_generator η.modulus η.residue η.unit_trivial
    I.property (span_idealGenerator I.val)).symm

lemma bounded_radial_summable
    (hs : Summable (fun z : O => ‖W (‖eisEmbedding z‖^2/X)‖)) :
    Summable (fun z => elementCoeff η z*W (‖eisEmbedding z‖^2/X)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs
  intro z
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  let : Finite (O⧸η.modulus) := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
  let : Fintype (O⧸η.modulus) := Fintype.ofFinite _
  exact FiniteRayExpansion.norm_char_le_one η.residue _

end

lemma inverse_half_power (X) (hX : 0≤X) :
    X ^(-(1/2:ℂ))=(Real.sqrt X:ℂ)⁻¹ := by
  rw [Complex.cpow_neg]
  congr 1
  rw [Real.sqrt_eq_rpow]
  simpa  using (Complex.ofReal_cpow hX (1/2)).symm

lemma polynomial_plain (η) (W) (X) (hX : 0<X) :
    HeckeDyadic.polynomial η false W X 0 0=
      (Real.sqrt X:ℂ)⁻¹*∑' I : NI,idealCoeff η I.val*W (I.val.absNorm /X) := by
  simp only [HeckeDyadic.polynomial,HeckeDyadic.summand,HeckeDyadic.coefficient,
    Bool.false_eq_true,ite_false,HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,
    sub_zero,neg_zero,Complex.cpow_zero,mul_one,HeckeDyadic.norm]
  rw [inverse_half_power X hX.le]

theorem primitive_normalized_reflection (c) [NeZero c]
    (χ)
    (hu : ∀u:Oˣ,χ (Ideal.Quotient.mk (Ideal.span {c}) u.val)=1)
    (hp : FiniteFourier.IsPrimitiveOnIdeals χ) (hχ : χ≠1)
    (W : 𝓢(ℝ,ℂ)) (X) (hX : 0<X) :
    HeckeDyadic.polynomial (character c χ hu) false W X 0 0=
      TraceCharacter.normalizedGauss c χ*
        HeckeDyadic.polynomial (character c χ⁻¹ (inverse_unit_trivial c χ hu)) false
          (paperRadialFourier W) (‖eisEmbedding c‖^2/X) 0 0 := by
  have hc : 0<‖eisEmbedding c‖ := norm_pos_iff.mpr (eisEmbedding_ne_zero (NeZero.ne c))
  have hY : 0<‖eisEmbedding c‖^2/X := by positivity
  rw [polynomial_plain _ _ _ hX, show ∑' I : NI,idealCoeff (character c χ hu) I.val*W ((I.val.absNorm:ℝ)/X) = (X:ℂ)*TraceCharacter.normalizedGauss c χ/(‖eisEmbedding c‖:ℂ) * ∑' I : NI,idealCoeff (character c χ⁻¹ (inverse_unit_trivial c χ hu)) I.val* paperRadialFourier W ((I.val.absNorm:ℝ)/(‖eisEmbedding c‖^2/X)) by
      have hc : 0<‖eisEmbedding c‖ := norm_pos_iff.mpr (eisEmbedding_ne_zero (NeZero.ne c))
      have hQ : 0<‖eisEmbedding c‖^2 := sq_pos_of_pos hc
      have hχi : χ⁻¹≠1 := inv_ne_one.mpr hχ
      have hs : Summable (fun z : O => ‖W (‖eisEmbedding z‖^2/X)‖) := by
        simpa only [scaledRadialTest_apply] using actual_eisenstein_summable_norm (scaledRadialTest W X hX)
      have hd : Summable (fun z : O => ‖paperRadialFourier W
          (‖eisEmbedding z‖^2/(‖eisEmbedding c‖^2/X))‖) := by
        convert paperRadialFourier_lattice_summable_norm W (X/‖eisEmbedding c‖^2) (div_pos hX hQ) using 1
        grind
      have he := TraceCharacter.primitive_radial_paper_poisson_normalized c W X hX χ hp
      have he' : ∑' z : O,elementCoeff (character c χ hu) z*W (‖eisEmbedding z‖^2/X) =
          (X:ℂ)*TraceCharacter.normalizedGauss c χ/(‖eisEmbedding c‖:ℂ) *
          ∑' z : O,elementCoeff (character c χ⁻¹ (inverse_unit_trivial c χ hu)) z*
            paperRadialFourier W (‖eisEmbedding z‖^2/(‖eisEmbedding c‖^2/X)) := by
        change ∑' z : O,χ (Ideal.Quotient.mk (Ideal.span {c}) z)*W (‖eisEmbedding z‖^2/X) =_
        rw [he]
        congr 1
        apply tsum_congr
        intro z
        congr 2
        field_simp
      rw [radial_ideal_reindex _ W X (residue_zero c χ hu hχ) (bounded_radial_summable _ W X hs),
        radial_ideal_reindex _ _ _ (residue_zero c χ⁻¹ _ hχi)
          (bounded_radial_summable _ _ _ hd)] at he'
      grind,
    polynomial_plain _ _ _ hY]
  have hs : Real.sqrt (‖eisEmbedding c‖^2/X)=‖eisEmbedding c‖/Real.sqrt X := by
    simp
  have hx : (Real.sqrt X:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hX).ne'
  have hcn : (‖eisEmbedding c‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsq : Real.sqrt X ^2=(X:ℂ) := by exact_mod_cast Real.sq_sqrt hX.le
  have hfac : (Real.sqrt X:ℂ)⁻¹*((X:ℂ)*TraceCharacter.normalizedGauss c χ/(‖eisEmbedding c‖:ℂ))=
      TraceCharacter.normalizedGauss c χ*(Real.sqrt (‖eisEmbedding c‖^2/X):ℂ)⁻¹ := by
    rw [hs,Complex.ofReal_div]
    grind
  grind
