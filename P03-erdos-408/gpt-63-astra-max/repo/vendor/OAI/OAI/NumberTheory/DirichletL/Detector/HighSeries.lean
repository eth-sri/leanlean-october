module

public import OAI.NumberTheory.DirichletL.Detector.SourceCoefficient
public import OAI.NumberTheory.DirichletL.CubicSieve.GaussNorm

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open ActualEisensteinCubic CanonicalRowCompletion CanonicalQuadraticSieve ProbePhase ProbeRow

theorem bareCongruenceCoefficient_norm_le (A s : Eis) (hA : A≠0) (hs : s≠0) (H : Eis) :
    ‖bareCongruenceCoefficient A s hA H‖ ≤
      𝒩 ⟮s⟯*𝒩 ⟮A⟯ := by
  apply congruenceCoefficient_norm_le A s hA hs
  · intro m
    exact idealRowHom_norm _ _
  · intro m
    exact idealRowHom_norm _ _

theorem bareSourceCoefficient_norm_le (η : HeckeFamily.Character)
    (I : EisIdeal) (hI : CubicSieve.Admissible I) (A s : Eis)
    (hA : Supported ⟮A⟯) (hs : Supported ⟮s⟯) (H : Eis) :
    ‖bareSourceCoefficient η I hI.2 A s (supportedElement_ne_zero A hA) H‖ ≤
      𝒩 ⟮s⟯*𝒩 ⟮A⟯ := by
  have hR := sexticReciprocityPhase_norm A s
  have ht := targetMonoid_norm_le_one η A
  calc
    _ = ‖targetMonoid η A‖*‖reciprocitySign A s‖*
        ‖bareCongruenceCoefficient A s (supportedElement_ne_zero A hA) H‖ := by
      simp only [bareSourceCoefficient, correctedFiniteCoefficient, reciprocityCoefficient,
        norm_mul,norm_star,CubicSieve.gaussTwo_norm_one I hI,
        FiniteGaussPhase.norm_angularFactor A <| supportedElement_ne_zero A hA,
        G_norm_one_of_odd A <| supported_residue_odd A hA,one_mul,mul_one]
      ring
    _ ≤ _ := le_trans (mul_le_of_le_one_left (norm_nonneg _) <| mul_le_of_le_one_left (norm_nonneg _) ht |>.trans hR) <| bareCongruenceCoefficient_norm_le A s (supportedElement_ne_zero A hA)
      (supportedElement_ne_zero s hs) H

end
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein

section
variable (η : HeckeFamily.Character) (u : Eis)

section
variable (I J K L : EisIdeal)

def bareIdealHighCoefficient : ℂ :=
  if h : Squarefree I ∧ Supported I ∧ Supported J ∧ Supported K ∧ Supported L then
    bareSourceCoefficient η I (supported_primaryGenerator_ne_zero I h.2.1)
      (primaryGenerator I * primaryGenerator J^3) (primaryGenerator K)
      (mul_ne_zero (supported_primaryGenerator_ne_zero I h.2.1)
        <| pow_ne_zero _ <| supported_primaryGenerator_ne_zero J h.2.2.1)
      (u*primaryGenerator L^6)
  else 0

theorem bareIdealHighCoefficient_norm_le :
    ‖bareIdealHighCoefficient η u I J K L‖ ≤ 𝒩 K*𝒩 I*𝒩 J^3 := by
  unfold bareIdealHighCoefficient
  split_ifs with h
  · have hi := supported_span_primaryGenerator_iff I |>.mpr h.2.1
    have hj := supported_span_primaryGenerator_iff J |>.mpr h.2.2.1
    have hb := bareSourceCoefficient_norm_le η I ⟨h.1,supported_primaryGenerator_ne_zero I h.2.1⟩
      (primaryGenerator I*primaryGenerator J^3) (primaryGenerator K)
      (supported_completed _ _ hi hj) (supported_span_primaryGenerator_iff K |>.mpr h.2.2.2.1) <| u*primaryGenerator L^6
    rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow,
      primaryGenerator_spec I (supported_primaryGenerator_ne_zero I h.2.1) |>.1,
      primaryGenerator_spec J (supported_primaryGenerator_ne_zero J h.2.2.1) |>.1,
      primaryGenerator_spec K (supported_primaryGenerator_ne_zero K h.2.2.2.1) |>.1,
      map_mul,map_pow,Nat.cast_mul,Nat.cast_pow] at hb
    convert hb using 1 ; ring
  · simp only [norm_zero]
    positivity

end

def bareIdealHighSummand (x w z : ℂ) (I J K L : EisIdeal) : ℂ :=
  bareIdealHighCoefficient η u I J K L * fullIdealWeight (x+1/2) I *
    fullIdealWeight (1+3*x) J * fullIdealWeight w K * fullIdealWeight (6*z) L

end

lemma fullIdealWeight_nat_scale (s : ℂ) (I : EisIdeal) (hI : I≠0) (k : ℕ) :
    𝒩 I^k * ‖fullIdealWeight s I‖ = ‖fullIdealWeight (s-k) I‖ := by
  have hN : 0<𝒩 I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  simp only [fullIdealWeight,ite_eq_right hI]
  simp only [← Complex.ofReal_natCast]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hN,Complex.norm_cpow_eq_rpow_re_of_pos hN]
  simp only [Complex.neg_re,Complex.sub_re,Complex.ofReal_re]
  rw [← Real.rpow_natCast,← Real.rpow_add hN]
  congr 1
  ring

variable (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ)

theorem bareIdealHighSummand_norm_le (I J K L : EisIdeal) :
    ‖bareIdealHighSummand η u x w z I J K L‖ ≤
      ‖fullIdealWeight (x-1/2) I‖ * ‖fullIdealWeight (3*x-2) J‖ *
      ‖fullIdealWeight (w-1) K‖ * ‖fullIdealWeight (6*z) L‖ := by
  by_cases h : Squarefree I ∧ Supported I ∧ Supported J ∧ Supported K ∧ Supported L
  · have hb := bareIdealHighCoefficient_norm_le η u I J K L
    calc
      _ ≤ 𝒩 K*𝒩 I*𝒩 J^3 *
          ‖fullIdealWeight (x+1/2) I‖ * ‖fullIdealWeight (1+3*x) J‖ *
          ‖fullIdealWeight w K‖ * ‖fullIdealWeight (6*z) L‖ := by
        simp only [bareIdealHighSummand,norm_mul]
        gcongr
      _ = 𝒩 I^1*‖fullIdealWeight (x+1/2) I‖ *
          (𝒩 J^3*‖fullIdealWeight (1+3*x) J‖) *
          (𝒩 K^1*‖fullIdealWeight w K‖) * ‖fullIdealWeight (6*z) L‖ := by ring
      _ = _ := by
        rw [fullIdealWeight_nat_scale _ I h.2.1.1 1,
          fullIdealWeight_nat_scale _ J h.2.2.1.1 3,
          fullIdealWeight_nat_scale _ K h.2.2.2.1.1 1]
        ring
  · simp only [bareIdealHighSummand,bareIdealHighCoefficient,dite_eq_right h,zero_mul,norm_zero]
    positivity

theorem bareIdealHighSummand_summable
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    Summable fun p : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal =>
      bareIdealHighSummand η u x w z p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h1 := fullIdealWeight_summable_norm (x-1/2) <| by
    simp only [Complex.sub_re,Complex.div_re,Complex.one_re,Complex.one_im,
      show (2:ℂ).re=2 by rfl,show (2:ℂ).im=0 by rfl]
    norm_num
    linarith
  have h2 := fullIdealWeight_summable_norm (3*x-2) <| by
    norm_num [Complex.sub_re,Complex.mul_re]
    linarith
  have h3 := fullIdealWeight_summable_norm (w-1) <| by
    simp only [Complex.sub_re,Complex.one_re]
    linarith
  have h4 := fullIdealWeight_summable_norm (6*z) <| by
    norm_num [Complex.mul_re]
    linarith
  have h12 := h1.mul_of_nonneg h2 (fun _=>norm_nonneg _) fun _=>norm_nonneg _
  have hall := h12.mul_of_nonneg (h3.mul_of_nonneg h4 (fun _=>norm_nonneg _) fun _=>norm_nonneg _)
    (fun _=>mul_nonneg (norm_nonneg _) <| norm_nonneg _)
    fun _=>mul_nonneg (norm_nonneg _) <| norm_nonneg _
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hall
  intro p
  simpa only [mul_assoc] using bareIdealHighSummand_norm_le η u x w z p.1.1 p.1.2 p.2.1 p.2.2

end OAI.SevenEighths.ProbePhysical
