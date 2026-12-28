module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceSource

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentEnergyReferenceWeightedEnergy

lemma finite_weighted_energy {ι κ }[Fintype ι][Fintype κ]
    (a f:ι→κ→ℂ)(ρ q:κ→ℝ)(hρ:∀j,0≤ρ j)(hq:∀j,0≤q j)
    (ha:∀i j,‖a i j‖≤ρ j)(E)(hE:0≤E)
    (hf:∀j,∑i,‖f i j‖^2≤E* q j ^2):
    ∑i,‖∑j,a i j*f i j‖^2 ≤(∑j,ρ j*q j)^2*E :=by
  have hb(j:κ): ∑i,‖a i j*f i j‖^2 ≤(ρ j*q j*Real.sqrt E)^2:=by
    calc
      _≤∑i, ρ j ^2*‖f i j‖^2:=Finset.sum_le_sum (fun i _=>by
        rw [norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i j) 2) (sq_nonneg _))
      _= ρ j ^2* ∑i,‖f i j‖^2 :=(Finset.mul_sum _ _ _).symm
      _≤ ρ j ^2*(E* q j ^2):=mul_le_mul_of_nonneg_left (hf j) (sq_nonneg _)
      _=_:=by grind
  have hh:=CompletedGauss.finite_tsum_energy_bound (fun j i=>a i j*f i j)
    (fun j=>ρ j*q j*Real.sqrt E) (fun j=>mul_nonneg (mul_nonneg (hρ j) (hq j)) (Real.sqrt_nonneg E))
    (summable_of_hasFiniteSupport (Set.toFinite _)) hb
  simpa only [tsum_fintype,←Finset.sum_mul,mul_pow,Real.sq_sqrt hE] using hh.2
