module

public import OAI.NumberTheory.DirichletL.Detector.PhaseCancellation
public import OAI.NumberTheory.DirichletL.Detector.LiftedFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhase
open scoped Classical
open ActualEisensteinCubic ActualEisensteinCoordinates CompletedGauss ConcreteTraceCRT
open ConcretePrimeRowBridge QuadraticGaussRay FiniteGaussPhase CubicEisenstein

variable (p : Eis) (hp : p ≠ 0) [(⟮p⟯ : EisIdeal).IsMaximal]
include hp

theorem normalizedTraceGauss_eq_normalizedGauss
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) :
    letI : Field <| Eis ⧸ ⟮p⟯ := Ideal.Quotient.field _
    letI : Fintype <| Eis ⧸ ⟮p⟯ := Fintype.ofFinite _
    ConcreteBreveE.normalizedTraceGauss p hp χ =
      ProbeGauss.normalizedGauss χ (quotientTrace p hp) := by
  simp only [ConcreteBreveE.normalizedTraceGauss, ProbeGauss.normalizedGauss,
    quotientTrace, ← Nat.card_eq_fintype_card, show Real.sqrt (Nat.card <| Eis ⧸ ⟮p⟯ : ℝ) = ‖eisEmbedding p‖ by
      change Real.sqrt 𝒩 ⟮p⟯ = _
      rw [← eisEmbedding_norm_sq_eq_absNorm_span, Real.sqrt_sq <| norm_nonneg _]]

variable (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
include hc

theorem quadraticRayValue_eq_normalizedTraceGauss :
    quadraticRayValue (residue p) =
      ConcreteBreveE.normalizedTraceGauss p hp (actualSextic ⟮p⟯ hg ^ 3) := by
  let pp : Unit → Eis := fun _ => p
  have hpp : ∀ i, pp i ≠ 0 := fun _ => hp
  have hcop : CoprimeSpans pp := fun i j hij => hij (Subsingleton.elim i j) |>.elim
  have he := canonicalProductGauss_three_eq_rayValue pp hpp hcop (fun _ => hg) fun _ => hc
  rw [canonicalProductGauss_cross_factors pp hpp hcop (fun _ => hg) fun _ => 3] at he
  simpa [pp] using he.symm

theorem G_cube_eq_normalizedTraceGauss
    (ho : EisensteinEPrimaryPhase.odd <| residue p) :
    G (p ^ 3) =
      ConcreteBreveE.normalizedTraceGauss p hp (actualSextic ⟮p⟯ hg ^ 3) := by
  rw [G_cube p ho <| cubicTwo_isUnit_of_odd p ho]
  exact quadraticRayValue_eq_normalizedTraceGauss p hp hg hc

theorem normalizedTraceGauss_three_sq :
    ConcreteBreveE.normalizedTraceGauss p hp (actualSextic ⟮p⟯ hg ^ 3) ^ 2 =
      actualSextic ⟮p⟯ hg (-1) := by
  let : Field <| Eis ⧸ ⟮p⟯ := Ideal.Quotient.field _
  let : Fintype <| Eis ⧸ ⟮p⟯ := Fintype.ofFinite _
  let χ := actualSextic ⟮p⟯ hg
  have h6 := ProbePrimePower.actualSextic_pow_eq_one_iff _ hg hc 6 |>.mpr <| by decide
  have h3 := fun h => (by decide : ¬6 ∣ 3)
    <| ProbePrimePower.actualSextic_pow_eq_one_iff _ hg hc 3 |>.mp h
  have hi : (χ ^ 3)⁻¹ = χ ^ 3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    exact h6
  have he := ProbeGauss.normalizedGauss_inverse_pair (χ ^ 3) (quotientTrace p hp) h3 <| GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp
  rw [hi, ← pow_two] at he
  rw [normalizedTraceGauss_eq_normalizedGauss, he]
  simp only [MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0), ← map_pow]
  norm_num
  rfl

theorem reciprocitySign_self_eq_sextic_neg_one
    (ho : EisensteinEPrimaryPhase.odd <| residue p) :
    reciprocitySign p p = actualSextic ⟮p⟯ hg (-1) := by
  have hq := QuadraticAllOddCRT.quadraticRayValue_mul (residue p) (residue p) ho ho
  rw [quadraticRayValue_square _ ho] at hq
  have hprod : reciprocitySign p p * quadraticRayValue (residue p) ^ 2 = 1 := by
    simpa only [reciprocitySign, pow_two, mul_assoc] using hq.symm
  have he := normalizedTraceGauss_three_sq p hp hg hc
  rw [← quadraticRayValue_eq_normalizedTraceGauss p hp hg hc] at he
  rw [he] at hprod
  calc
    _ = reciprocitySign p p * (reciprocitySign p p * actualSextic ⟮p⟯ hg (-1)) :=
      Eq.trans (mul_one _).symm <| by rw [hprod]
    _ = reciprocitySign p p ^ 2 * actualSextic ⟮p⟯ hg (-1) := by ring
  rw [reciprocitySign_sq p p ho ho, one_mul]

end OAI.SevenEighths.ProbePhase
