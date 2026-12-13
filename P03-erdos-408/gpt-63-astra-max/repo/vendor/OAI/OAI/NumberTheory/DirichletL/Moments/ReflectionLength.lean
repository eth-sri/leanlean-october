module

public import OAI.NumberTheory.DirichletL.Hecke.Primitive
public import OAI.NumberTheory.DirichletL.Hecke.Dyadic
public import OAI.NumberTheory.DirichletL.Detector.RadialMellin
public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentComparisonReflection

section
open scoped Classical SchwartzMap ContDiff
open HeckeFamily HeckePrimitive ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson
open ConcretePrimeRowBridge GaussGeneratorTransport
local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

lemma residue_nontrivial (c : HeckeO) (χ : MulChar (HeckeO⧸⟮c⟯) ℂ) (hχ : χ≠1) :
    Nontrivial <| HeckeO⧸⟮c⟯ := by
  by_contra h
  have := not_nontrivial_iff_subsingleton.mp h
  apply hχ
  ext x
  have hx : x=1 := Subsingleton.elim _ _
  simp [hx]

lemma residue_zero (c : HeckeO) [NeZero c] (χ : MulChar (HeckeO⧸⟮c⟯) ℂ)
    (hu : ∀u:HeckeOˣ,χ (Ideal.Quotient.mk ⟮c⟯ u.val)=1) (hχ : χ≠1) :
    elementCoeff (character c χ hu) 0=0 := by
  let := residue_nontrivial c χ hχ
  change χ (Ideal.Quotient.mk ⟮c⟯ 0)=0
  rw [map_zero,χ.map_zero]

section
variable (η : Character) (W : ℝ→ℂ) (X : ℝ)

theorem radial_ideal_reindex (hzero : elementCoeff η 0=0)
    (hs : Summable fun z : HeckeO => elementCoeff η z*W (‖eisEmbedding z‖^2/X)) :
    (∑' z : HeckeO,elementCoeff η z*W (‖eisEmbedding z‖^2/X))=
      6*∑' I : NI,idealCoeff η I.val*W ((I.val.absNorm:ℝ)/X) := by
  rw [UnrestrictedIdealReindex.tsum_unit_invariant_of_zero
    (fun z : HeckeO => elementCoeff η z*W (‖eisEmbedding z‖^2/X)) hs
    (by rw [hzero,zero_mul])
    fun u z => by rw [elementCoeff_unit_mul,norm_eisEmbedding_unit_mul]]
  congr 1
  apply tsum_congr
  intro I
  rw [eisEmbedding_norm_sq_eq_absNorm_span,span_idealGenerator]
  congr 1
  exact IdealCharacter.ofResidue_of_generator η.modulus η.residue η.unit_trivial
    I.property (span_idealGenerator I.val) |>.symm

lemma bounded_radial_summable
    (hs : Summable fun z : HeckeO => ‖W <| ‖eisEmbedding z‖^2/X‖) :
    Summable fun z : HeckeO => elementCoeff η z*W (‖eisEmbedding z‖^2/X) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs
  intro z
  rw [norm_mul]
  apply mul_le_of_le_one_left <| norm_nonneg _
  let := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
  let : Fintype <| HeckeO⧸η.modulus := Fintype.ofFinite _
  exact FiniteRayExpansion.norm_char_le_one η.residue _

end

theorem primitive_plain_reflection (c : HeckeO) [NeZero c]
    (χ : MulChar (HeckeO⧸⟮c⟯) ℂ)
    (hu : ∀u:HeckeOˣ,χ (Ideal.Quotient.mk ⟮c⟯ u.val)=1)
    (hp : FiniteFourier.IsPrimitiveOnIdeals χ) (hχ : χ≠1)
    (W : 𝒮ℂ) (X : ℝ) (hX : 0<X) :
    (∑' I : NI,idealCoeff (character c χ hu) I.val*W ((I.val.absNorm:ℝ)/X))=
      (X:ℂ)*TraceCharacter.normalizedGauss c χ/(‖eisEmbedding c‖:ℂ)*
      ∑' I : NI,idealCoeff (character c χ⁻¹ <| inverse_unit_trivial c χ hu) I.val*
        paperRadialFourier W ((I.val.absNorm:ℝ)/(‖eisEmbedding c‖^2/X)) := by
  have hc := norm_pos_iff.mpr <| eisEmbedding_ne_zero <| NeZero.ne c
  have hχi := inv_ne_one.mpr hχ
  have hs : Summable fun z : HeckeO => ‖W <| ‖eisEmbedding z‖^2/X‖ := by
    simpa only [scaledRadialTest_apply] using actual_eisenstein_summable_norm <| scaledRadialTest W X hX
  have hd : Summable fun z : HeckeO => ‖paperRadialFourier W
      <| ‖eisEmbedding z‖^2/(‖eisEmbedding c‖^2/X)‖ := by
    convert paperRadialFourier_lattice_summable_norm W (X/‖eisEmbedding c‖^2) <| div_pos hX <| sq_pos_of_pos hc using 1
    funext z
    congr 2
    field_simp
  have he' : (∑' z : HeckeO,elementCoeff (character c χ hu) z*W (‖eisEmbedding z‖^2/X))=
      (X:ℂ)*TraceCharacter.normalizedGauss c χ/(‖eisEmbedding c‖:ℂ)*
      ∑' z : HeckeO,elementCoeff (character c χ⁻¹ <| inverse_unit_trivial c χ hu) z*
        paperRadialFourier W (‖eisEmbedding z‖^2/(‖eisEmbedding c‖^2/X)) := by
    change (∑' z : HeckeO,χ (Ideal.Quotient.mk ⟮c⟯ z)*W (‖eisEmbedding z‖^2/X))=_
    rw [TraceCharacter.primitive_radial_paper_poisson_normalized c W X hX χ hp]
    congr 1
    apply tsum_congr
    intro z
    congr 2
    field_simp
  rw [radial_ideal_reindex _ W X (residue_zero c χ hu hχ) <| bounded_radial_summable _ W X hs,
    radial_ideal_reindex _ (paperRadialFourier W) _ (residue_zero c χ⁻¹ _ hχi)
      <| bounded_radial_summable _ (paperRadialFourier W) _ hd] at he'
  linear_combination he'/6

lemma inverse_half_power (X : ℝ) (hX : 0≤X) :
    (X:ℂ)^(-(1/2:ℂ))=(Real.sqrt X:ℂ)⁻¹ := by
  rw [Complex.cpow_neg]
  congr 1
  rw [Real.sqrt_eq_rpow]
  simpa using Complex.ofReal_cpow hX (1/2) |>.symm

lemma polynomial_plain (η : Character) (W : ℝ→ℂ) (X : ℝ) (hX : 0<X) :
    HeckeDyadic.polynomial η false W X 0 0=
      (Real.sqrt X:ℂ)⁻¹*∑' I : NI,idealCoeff η I.val*W ((I.val.absNorm:ℝ)/X) := by
  simp only [HeckeDyadic.polynomial,HeckeDyadic.summand,HeckeDyadic.coefficient,
    Bool.false_eq_true,ite_false,HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,
    sub_zero,neg_zero,Complex.cpow_zero,mul_one,HeckeDyadic.norm]
  rw [inverse_half_power X hX.le]

theorem primitive_normalized_reflection (c : HeckeO) [NeZero c]
    (χ : MulChar (HeckeO⧸⟮c⟯) ℂ)
    (hu : ∀u:HeckeOˣ,χ (Ideal.Quotient.mk ⟮c⟯ u.val)=1)
    (hp : FiniteFourier.IsPrimitiveOnIdeals χ) (hχ : χ≠1)
    (W : 𝒮ℂ) (X : ℝ) (hX : 0<X) :
    HeckeDyadic.polynomial (character c χ hu) false W X 0 0=
      TraceCharacter.normalizedGauss c χ*
        HeckeDyadic.polynomial (character c χ⁻¹ <| inverse_unit_trivial c χ hu) false
          (paperRadialFourier W) (‖eisEmbedding c‖^2/X) 0 0 := by
  have hc := norm_pos_iff.mpr <| eisEmbedding_ne_zero <| NeZero.ne c
  rw [polynomial_plain _ _ _ hX,primitive_plain_reflection c χ hu hp hχ W X hX,
    polynomial_plain _ _ _ <| div_pos (sq_pos_of_pos hc) hX]
  have hs : Real.sqrt (‖eisEmbedding c‖^2/X)=‖eisEmbedding c‖/Real.sqrt X := by
    rw [Real.sqrt_div <| sq_nonneg _,Real.sqrt_sq hc.le]
  have hx := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hX).ne'
  have hcn := Complex.ofReal_ne_zero.mpr hc.ne'
  have hfac : (Real.sqrt X:ℂ)⁻¹*((X:ℂ)*TraceCharacter.normalizedGauss c χ/(‖eisEmbedding c‖:ℂ))=
      TraceCharacter.normalizedGauss c χ*(Real.sqrt <| ‖eisEmbedding c‖^2/X:ℂ)⁻¹ := by
    rw [hs,Complex.ofReal_div]
    field_simp
    rw [show (Real.sqrt X:ℂ)^2=(X:ℂ) by exact_mod_cast Real.sq_sqrt hX.le]
  rw [←mul_assoc,hfac,mul_assoc]

lemma ideal_norm_rpow_summable (B : ℕ) (hB : 2≤B) :
    Summable fun I : NI=>(I.val.absNorm:ℝ)^(-(B:ℝ)) := by
  have hb : (1:ℝ)<B := by exact_mod_cast (by omega : 1<B)
  have hs := CubicEisenstein.fullIdealWeight_summable_norm (B:ℂ)
    (by simpa using hb) |>.comp_injective
      (Subtype.val_injective : Function.Injective (fun I : NI=>I.val))
  apply hs.congr
  intro I
  rw [Function.comp_apply,CubicEisenstein.fullIdealWeight,ite_eq_right I.property]
  change ‖((I.val.absNorm:ℝ):ℂ)^(-(B:ℂ))‖=_
  have hi : 0<(I.val.absNorm:ℝ) := HeckeDyadic.norm_pos I
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hi]
  simp

section
variable (η : Character) (F : ℝ→ℂ) (B : ℕ) (hB : 2≤B) (D Y : ℝ) (hY : 0<Y)
  (hF : ∀x : ℝ,0<x → x^B*‖F x‖≤D)
include hY hF

lemma plain_term_rapid_bound (I : NI) :
    ‖idealCoeff η I.val*F ((I.val.absNorm:ℝ)/Y)‖≤
      D*Y^B*(I.val.absNorm:ℝ)^(-(B:ℝ)) := by
  have hi : 0<(I.val.absNorm:ℝ) := HeckeDyadic.norm_pos I
  have hx : 0<(I.val.absNorm:ℝ)/Y := div_pos hi hY
  have hb : ‖F <| (I.val.absNorm:ℝ)/Y‖≤D/((I.val.absNorm:ℝ)/Y)^B :=
    le_div_iff₀ (pow_pos hx B) |>.mpr <| by simpa only [mul_comm] using hF _ hx
  calc
    _≤‖F <| (I.val.absNorm:ℝ)/Y‖:=by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) <| idealCoeff_norm_le_one η _
    _≤D/((I.val.absNorm:ℝ)/Y)^B:=hb
    _=_:=by
      rw [Real.rpow_neg hi.le,Real.rpow_natCast,div_pow]
      field_simp

include hB in
theorem plain_rapid_summable :
    Summable fun I : NI=>idealCoeff η I.val*F ((I.val.absNorm:ℝ)/Y) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (plain_term_rapid_bound η F B D Y hY hF)
    <| ideal_norm_rpow_summable B hB |>.mul_left <| D*Y^B

end

theorem plain_rapid_bound (B : ℕ) (hB : 2≤B) :
    ∃C : ℝ,0<C ∧ ∀(η : Character)(F : ℝ→ℂ)(D Y : ℝ),0≤D → 0<Y →
      (∀x : ℝ,0<x → x^B*‖F x‖≤D) →
      ‖HeckeDyadic.polynomial η false F Y 0 0‖≤C*D*(Y^B/Real.sqrt Y) := by
  let C := 1+∑' I : NI,(I.val.absNorm:ℝ)^(-(B:ℝ))
  have hs := ideal_norm_rpow_summable B hB
  have hnon : 0≤∑' I : NI,(I.val.absNorm:ℝ)^(-(B:ℝ)) :=
    tsum_nonneg fun I=>Real.rpow_nonneg (HeckeDyadic.norm_pos I).le _
  refine ⟨C,by linarith,?_⟩
  intro η F D Y hD hY hF
  have ht := plain_rapid_summable η F B hB D Y hY hF
  have hh := ht.norm.tsum_le_tsum (plain_term_rapid_bound η F B D Y hY hF)
    <| hs.mul_left <| D*Y^B
  rw [tsum_mul_left] at hh
  have hb : ‖∑' I : NI,idealCoeff η I.val*F ((I.val.absNorm:ℝ)/Y)‖≤D*Y^B*C := norm_tsum_le_tsum_norm ht.norm |>.trans <| hh.trans
      <| mul_le_mul_of_nonneg_left (by dsimp [C];linarith) <| by positivity
  rw [polynomial_plain η F Y hY,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg <| Real.sqrt_nonneg Y]
  calc
    _≤_:=mul_le_mul_of_nonneg_left hb <| by positivity
    _=_:=by ring

lemma discarded_rapid_control (F : ℝ→ℂ) (A B : ℕ) (D R : ℝ)
    (hD : 0≤D) (hR : 0<R) (hF : ∀x : ℝ,0<x → x^(B+A)*‖F x‖≤D) :
    ∀x : ℝ,0<x → x^B*‖(CenteredMomentSectorLocalization.discardedWeight R x:ℂ)*F x‖≤D/R^A := by
  intro x hx
  by_cases hz : CenteredMomentSectorLocalization.discardedWeight R x=0
  · simp only [hz,Complex.ofReal_zero,zero_mul,norm_zero,mul_zero]
    positivity
  have hRx := CenteredMomentSectorLocalization.discardedWeight_support R x hz |>.le
  have hw := CenteredMomentSectorLocalization.discardedWeight_bounds R x
  have hnorm : ‖(CenteredMomentSectorLocalization.discardedWeight R x:ℂ)*F x‖≤‖F x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hw.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hw.2
  apply mul_le_mul_of_nonneg_left hnorm (pow_nonneg hx.le B) |>.trans
  apply le_div_iff₀ (pow_pos hR A) |>.mpr
  calc
    _ ≤ x^(B+A)*‖F x‖ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRx A) <| by positivity) <| by rw [pow_add];ring
    _≤D :=hF x hx

end
open scoped Classical

lemma reflected_scale_bound (Z M n xi C Q R d h s : ℝ)
    (hZ : 1<Z) (_hC : 0≤C) (hQ : 0≤Q) (hd : 0≤d) (_hs : 0≤s)
    (hcap : Q*R≤C*Z^M) (hdR : d≤R) (hh : 1≤h) (hsmax : s≤Z^(xi/2)) :
    s*(Q*d/(Z^n*h))≤C*Z^(M-n+xi/2) := by
  have hz := zero_lt_one.trans hZ
  have hn : 0<Z^n := Real.rpow_pos_of_pos hz _
  have hp := mul_le_mul_of_nonneg_left hdR hQ |>.trans hcap
  exact le_of_le_of_eq (mul_le_mul hsmax (by
      calc
        _≤Q*d/Z^n := div_le_div_of_nonneg_left (mul_nonneg hQ hd) hn <| by nlinarith
        _≤C*Z^M/Z^n := div_le_div_of_nonneg_right hp hn.le) (by positivity) <| by positivity) <| by
      rw [Real.rpow_add hz,Real.rpow_sub hz]
      ring

open scoped ContDiff

lemma normalized_power_eq (Y : ℝ) (hY : 0<Y) (B : ℕ) :
    Y^B/Real.sqrt Y=Y^((B:ℝ)-1/2) := by
  rw [Real.rpow_sub hY,Real.rpow_natCast,Real.sqrt_eq_rpow]

end OAI.SevenEighths.CenteredMomentComparisonReflection
