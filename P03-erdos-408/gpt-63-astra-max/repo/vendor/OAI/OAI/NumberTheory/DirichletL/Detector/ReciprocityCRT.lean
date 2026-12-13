module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalCRT
public import OAI.NumberTheory.DirichletL.Detector.PhasePowers

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open ActualEisensteinCubic CanonicalRowCompletion CanonicalQuadraticSieve ConcretePrimeRowBridge
open ProbePhase

def reciprocityCoefficient (A s : Eis) (hA : A≠0) (H : Eis) : ℂ :=
  reciprocitySign A s * bareCongruenceCoefficient A s hA H

theorem reciprocityCoefficient_product (A B s r : Eis)
    (hA : Supported ⟮A⟯) (hB : Supported ⟮B⟯)
    (hs : Supported ⟮s⟯) (hr : Supported ⟮r⟯)
    (hpA : goodLambda^2∣A-1) (hpB : goodLambda^2∣B-1)
    (hps : goodLambda^2∣s-1) (hpr : goodLambda^2∣r-1)
    (hcop : IsCoprime (A*s) <| B*r) (H : Eis) :
    reciprocityCoefficient (A*B) (s*r)
      (mul_ne_zero (supportedElement_ne_zero A hA) <| supportedElement_ne_zero B hB) H =
      idealRowHom B ⟮A⟯ * idealRowHom A ⟮B⟯ *
        reciprocityCoefficient A s (supportedElement_ne_zero A hA) H *
        reciprocityCoefficient B r (supportedElement_ne_zero B hB) H := by
  have hsB := idealRowHom_ne_zero_of_coprime s B hs hcop.of_mul_left_right.of_mul_right_left
  have hrA := idealRowHom_ne_zero_of_coprime r A hr hcop.of_mul_left_left.of_mul_right_right.symm
  have hAr : idealRowHom r ⟮A⟯ = reciprocitySign A r * idealRowHom A ⟮r⟯ :=
    idealRowHom_primary_reciprocity A r hpA hpr hA hr
  have hBs : idealRowHom s ⟮B⟯ = reciprocitySign B s * idealRowHom B ⟮s⟯ :=
    idealRowHom_primary_reciprocity B s hpB hps hB hs
  have hratio :
      idealRowHom B ⟮A⟯ * idealRowHom r ⟮A⟯ *
       idealRowHom A ⟮B⟯ * idealRowHom s ⟮B⟯ /
      (idealRowHom B ⟮s⟯ * idealRowHom A ⟮r⟯) =
      idealRowHom B ⟮A⟯ * idealRowHom A ⟮B⟯ *
        reciprocitySign A r * reciprocitySign B s := by
    rw [hAr, hBs]
    field_simp
  have hsign : reciprocitySign (A*B) (s*r) * reciprocitySign A r * reciprocitySign B s =
      reciprocitySign A s * reciprocitySign B r := by
    calc
      _ = reciprocitySign A s * reciprocitySign B r *
          reciprocitySign A r ^ 2 * reciprocitySign B s ^ 2 := by
        simp only [reciprocitySign_mul_left, reciprocitySign_mul_right]
        ring
      _ = _ := by
        rw [reciprocitySign_sq A r (supported_residue_odd A hA) <| supported_residue_odd r hr,
          reciprocitySign_sq B s (supported_residue_odd B hB) <| supported_residue_odd s hs,
          mul_one, mul_one]
  unfold reciprocityCoefficient
  rw [bareCongruenceCoefficient_product_reduced A B s r (supportedElement_ne_zero A hA)
    (supportedElement_ne_zero B hB) hs hr hcop H, hratio]
  calc
    _ = reciprocitySign (A*B) (s*r) * reciprocitySign A r * reciprocitySign B s *
        (idealRowHom B ⟮A⟯ * idealRowHom A ⟮B⟯) *
        bareCongruenceCoefficient A s (supportedElement_ne_zero A hA) H *
        bareCongruenceCoefficient B r (supportedElement_ne_zero B hB) H := by ring
    _ = _ := by rw [hsign]; ring

end OAI.SevenEighths.ProbePhysical
