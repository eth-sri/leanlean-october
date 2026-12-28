module

public import OAI.NumberTheory.DirichletL.Energy.Bands
public import OAI.NumberTheory.DirichletL.Moments.PrimeSlotShift

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentEnergySlotHeight

open HeckeFamily CenteredMomentInductionEnergy CenteredMomentRetainedEnergy CenteredMomentHeckeSlots CenteredMomentCommonMaskEnergy HeckePrimeAnnular CenteredMomentPrimeSlotShift

variable {α:Type*}[Fintype α]

variable (η : Character) (m A : O)

lemma row_slot_phase (z : O)(pool:Finset (Ideal O))
    (β γ:Ideal O→ℂ)(phase)(t)(he:∀I∈pool,β I=phase*γ I):
    rowSlot η m A z pool β t=phase*rowSlot η m A z pool γ t :=by
  unfold rowSlot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  grind

variable (W₁ W₂ : ℝ→ℂ) (pool : α→Finset (Ideal O))

theorem energy_phase(β γ)(phase:α→ℂ)(P)
    (t X₁ X₂)(keep)(Φ)(K)
    (he:∀i I,I∈pool i→β i I=phase i*γ i I)(hp:∀i,‖phase i‖=1):
    energy η m A t W₁ W₂ pool β P X₁ X₂ keep Φ K=
      energy η m A t W₁ W₂ pool γ P X₁ X₂ keep Φ K :=by
  unfold energy
  apply tsum_congr
  intro z
  rw [show positiveSlotRow η m A z W₁ W₂ pool β P t X₁ X₂= (∏i,phase i)*positiveSlotRow η m A z W₁ W₂ pool γ P t X₁ X₂ by
      have hs (i:α):rowSlot η m A z (pool i) (β i) t=
          phase i*rowSlot η m A z (pool i) (γ i) t:=
        by grind [row_slot_phase]
      unfold positiveSlotRow
      simp_rw [hs]
      rw [Finset.prod_mul_distrib]
      ring]
  simp only [norm_mul,show ‖∏i,phase i‖=1 by
      rw [norm_prod]
      simp only [hp,Finset.prod_const_one],one_mul]

theorem inherited_height_energy(ν:α→Ideal O→ℂ)(W:α→ℝ→ℂ)
    (P σ freq:α→ℝ)(hP:∀i,0<P i)(hpool:∀i I,I∈pool i→I≠0)
    (t rowt X₁ X₂)(keep)(Φ)(K):
    energy η m A rowt W₁ W₂ pool
      (fun i=>heightCoefficient (fun I=>ν i I*annularWeight (W i) (P i) (σ i) (freq i) I) t)
      P X₁ X₂ keep Φ K=
    energy η m A rowt W₁ W₂ pool
      (fun i I=>ν i I*annularWeight (W i) (P i) (σ i) (t+freq i) I)
      P X₁ X₂ keep Φ K :=by
  apply energy_phase η m A W₁ W₂ pool _ _ _ P rowt X₁ X₂ keep Φ K
  · intro i I hi
    have hh:=norm_height_split I.absNorm (P i) (σ i) t (freq i) (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hpool i I hi))) (hP i)
    unfold heightCoefficient annularWeight
    calc
      _= (ν i) I*(W i) _ *
        (((I.absNorm:ℝ)/ P i :ℝ)^(-HeckeDyadic.shift (σ i) (freq i)) *I.absNorm^(Complex.I*t)):=by ring
      _=_:=by rw [show I.absNorm=((I.absNorm:ℝ):ℂ) by simp,hh];ring
  · intro i
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (hP i) (Complex.I*t)
