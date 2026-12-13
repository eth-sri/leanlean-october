module

public import OAI.NumberTheory.DirichletL.Moments.NonprincipalGate
public import OAI.NumberTheory.DirichletL.Hecke.PrimeScale
public import OAI.NumberTheory.DirichletL.Moments.WholeSlotDeletion

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRayNonprincipal
open scoped Classical
open HeckeFamily HeckeRowClosure CenteredExceptionalProfile CanonicalRowCompletion HeckePrimeRay

section
variable (χ θ:Character) (hp:(χ.product θ).residue=1)
include hp

theorem product_principal_descent :
    FiniteConductor.FactorsThroughIdeal χ.residue
      <| θ.modulus.map <| Ideal.Quotient.mk χ.modulus := by
  let := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  rw [FiniteConductor.factorsThroughIdeal_iff]
  intro u hu
  obtain ⟨q,hq,hqu⟩ := Ideal.mem_map_iff_of_surjective
    (Ideal.Quotient.mk χ.modulus) Ideal.Quotient.mk_surjective |>.mp hu
  let a := 1+q
  have ha:Ideal.Quotient.mk χ.modulus a=(u:HeckeO⧸χ.modulus) := by
    dsimp [a]; rw [map_add,map_one,hqu]; ring
  have hθa:Ideal.Quotient.mk θ.modulus a=1 := by
    simp only [a,map_add,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr hq,add_zero]
  have hcχ :=
    IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mp <| ha ▸ u.isUnit
  have hcθ :=
    IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mp <| hθa ▸ isUnit_one
  have hv:elementCoeff (χ.product θ) a=1 := by
    change (χ.product θ).residue _=1
    rw [hp]
    exact MulChar.one_apply <| IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mpr <| hcχ.mul_right hcθ |>.of_isCoprime_of_dvd_right
        <| Ideal.dvd_iff_le.mpr Ideal.mul_le_inf
  rw [elementCoeff_product] at hv
  change χ.residue (Ideal.Quotient.mk χ.modulus a)*
    θ.residue (Ideal.Quotient.mk θ.modulus a)=1 at hv
  simpa only [ha,hθa,map_one,mul_one] using hv

theorem product_principal_inducing :
    ∃ψ:Character, FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      θ.modulus≤ψ.modulus ∧ InducedBy χ ψ :=
  HeckeMaskDescent.exists_primitive_above χ θ.modulus
    <| product_principal_descent χ θ hp

end

theorem actual_row_twist_nonprincipal (η χ θ:Character) (Q:HeckeIdeal) (m A z:HeckeO)
    (hrow:∀n:HeckeO,elementCoeff χ n=rowTwist (elementHom η) m 1 (A*z) n)
    (hQ:Q≤θ.modulus) (hex:¬FixedInducingRow η Q m A z) :
    (χ.product θ).residue≠1 := by
  intro hp
  obtain ⟨ψ,hψ,hmod,hind⟩ := product_principal_inducing χ θ hp
  exact hex ⟨χ,ψ,hψ,hind,hQ.trans hmod,hrow⟩

variable (M:HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ) (hH:RayOrthogonality.globalUnits M≤H)

theorem all_ray_twists_nonprincipal (η χ:Character) (Q:HeckeIdeal) (m A z:HeckeO)
    (hrow:∀n:HeckeO,elementCoeff χ n=rowTwist (elementHom η) m 1 (A*z) n)
    (hQ:Q≤M) (hex:¬FixedInducingRow η Q m A z) :
    ∀θ:RayQuotient.Characters M H, (twistedFamily M H hH χ θ).residue≠1 := by
  intro θ
  apply actual_row_twist_nonprincipal <;> assumption

end OAI.SevenEighths.CenteredMomentRayNonprincipal

namespace OAI.SevenEighths.CenteredMomentPrimeSlot
open scoped Classical
open HeckeFamily HeckePrimeAnnular

def primePool (M:HeckeIdeal) (H:Subgroup (HeckeO⧸M)ˣ) (b D:ℝ) : HeckeIdeals :=
  annulusSet b D |>.filter fun I=>Prime I ∧ I∈RayQuotient.identityClass M H

lemma sqrt_inverse_cpow (D:ℝ) (hD:0<D) :
    (Real.sqrt D:ℂ)⁻¹=(D:ℂ)^(-(1/2:ℂ)) := by
  rw [Complex.cpow_neg,Real.sqrt_eq_rpow]
  congr 1
  simpa using (Complex.ofReal_cpow hD.le (1/2:ℝ))

end OAI.SevenEighths.CenteredMomentPrimeSlot

namespace OAI.SevenEighths.CenteredMomentPrimeSlotShift
open scoped Classical
open HeckeFamily HeckeRowClosure HeckePrimeRay HeckePrimeAnnular HeckeDyadic
open CenteredMomentHeckeSlots CenteredMomentWholeSlotDeletion CenteredMomentPrimeSlot

lemma norm_height_split (N D σ t v:ℝ) (hN:0<N) (hD:0<D) :
    ((N/D:ℝ):ℂ)^(-shift σ v)*(N:ℂ)^(Complex.I*t)=
      (D:ℂ)^(Complex.I*t)*((N/D:ℝ):ℂ)^(-shift σ (t+v)) := by
  rw [Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr (div_pos hN hD).ne',
    Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hN.ne',
    Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hD.ne',
    Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr (div_pos hN hD).ne',
    ←Complex.ofReal_log (div_pos hN hD).le,←Complex.ofReal_log hN.le,
    ←Complex.ofReal_log hD.le,Real.log_div hN.ne' hD.ne',←Complex.exp_add,←Complex.exp_add]
  congr 1
  simp only [HeckeDyadic.shift,Complex.ofReal_sub,Complex.ofReal_add]
  ring

theorem normalizedSlot_eq_ray (M:HeckeIdeal) (H:Subgroup (HeckeO⧸M)ˣ)
    (η χ:Character) (m A z:HeckeO)
    (hrow:∀n:HeckeO,elementCoeff χ n=CanonicalRowCompletion.rowTwist (elementHom η) m 1 (A*z) n)
    (W:ℝ→ℂ) (b D σ t v:ℝ) (hD:0<D) :
    normalizedSlot η m A z (primePool M H b D) (annularWeight W D σ v) t D=
      (D:ℂ)^(Complex.I*t)*rayPrimePolynomial M H χ W b D σ (t+v) := by
  unfold normalizedSlot rowSlot rayPrimePolynomial primePool
  rw [sqrt_inverse_cpow D hD]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hp := Finset.mem_filter.mp hI |>.2.1
  have hc:=idealCoeff_eq_row η χ m 1 (A*z) hrow I
  simp only [one_pow,mul_one] at hc
  rw [←hc]
  change (D:ℂ)^(-(1/2:ℂ))*
    (W (𝒩 I/D)*((𝒩 I/D:ℝ):ℂ)^(-shift σ v)*idealCoeff χ I*
      (I.absNorm:ℂ)^(Complex.I*t))=_
  have hn:=norm_height_split 𝒩 I D σ t v (norm_pos ⟨I,hp.ne_zero⟩) hD
  simp only [Complex.ofReal_natCast] at hn
  trans (D:ℂ)^(-(1/2:ℂ))*(W (𝒩 I/D)*idealCoeff χ I)*
      (((𝒩 I/D:ℝ):ℂ)^(-shift σ v)*(I.absNorm:ℂ)^(Complex.I*t))
  · ring
  · rw [hn]; unfold annularWeight; ring

end OAI.SevenEighths.CenteredMomentPrimeSlotShift
