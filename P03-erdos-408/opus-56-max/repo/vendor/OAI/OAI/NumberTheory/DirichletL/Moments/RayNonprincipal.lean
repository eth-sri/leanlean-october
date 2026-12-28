module

public import OAI.NumberTheory.DirichletL.Moments.NonprincipalGate
public import OAI.NumberTheory.DirichletL.Hecke.MaskDescent
public import OAI.NumberTheory.DirichletL.Hecke.PrimeRay

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRayNonprincipal

open HeckeFamily HeckeRowClosure CenteredExceptionalProfile CanonicalRowCompletion HeckePrimeRay

variable (M:Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ) (hH:RayOrthogonality.globalUnits M≤H)

theorem all_ray_twists_nonprincipal (η χ) (Q) (m A z:O)
    (hrow:∀n:O,elementCoeff χ n=rowTwist (elementHom η) m 1 (A*z) n)
    (hQ:Q≤M) (hex:¬FixedInducingRow η Q m A z) :
    ∀θ:RayQuotient.Characters M H, (twistedFamily M H hH χ θ).residue≠1 := by
  intro θ
  exact show (χ.product (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ)).residue≠1 by
      intro hp
      obtain ⟨ψ,hψ,hmod,hind⟩ := HeckeMaskDescent.exists_primitive_above χ (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ).modulus
          (by
              let : Finite (O ⧸ χ.modulus) := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
              rw [FiniteConductor.factorsThroughIdeal_iff]
              intro u hu
              obtain ⟨q,hq,hqu⟩ := (Ideal.mem_map_iff_of_surjective
                (Ideal.Quotient.mk χ.modulus) Ideal.Quotient.mk_surjective).mp hu
              let a:O := 1+q
              have ha:Ideal.Quotient.mk χ.modulus a=(u:O⧸χ.modulus) := by
                rw [map_add,map_one,hqu]; ring
              have hθa:Ideal.Quotient.mk (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ).modulus a=1 := by
                simp only [a,map_add,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr hq,add_zero]
              have hv:elementCoeff (χ.product (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ)) a=1 := by
                change (χ.product (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ)).residue _=1
                rw [hp]
                exact MulChar.one_apply ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mpr ((((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (ha ▸ u.isUnit)).mul_right ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (hθa ▸ isUnit_one))).of_isCoprime_of_dvd_right
                      (Ideal.dvd_iff_le.mpr Ideal.mul_le_inf)))
              rw [elementCoeff_product] at hv
              change χ.residue (Ideal.Quotient.mk χ.modulus a)*
                (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ).residue (Ideal.Quotient.mk (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ).modulus a)=1 at hv
              simpa only [ha,hθa,map_one,mul_one] using hv)
      exact hex ⟨χ,ψ,hψ,hind,hQ.trans hmod,hrow⟩
