module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorPlainFiberCount

public section

namespace OAI

open Set

namespace SevenEighths.HeckeDetectorNoSlotPlainCount

open HeckeFamily HeckeDyadic HeckeDetectorWitnessRows HeckeDetectorDyadicProfiles HeckeDetectorRowwisePolynomial

theorem no_slot_plain_count {Row Label }
    (rows) (χ : Row→Label→Character)
    (U a ε tstar T allowance) (i) (hU : 1<U) (ha : 0≤a)
    (witness : ∀ u,Witness (χ u) U a ε tstar T allowance i)
    (label) (J K)
    (hlabel : ∀ u∈rows,(witness u).label=label)
    (hJ : ∀ u∈rows,(witness u).left=J) (hK : ∀ u∈rows,(witness u).right=K)
    (εm C height) (hC : 0≤C) (hheight : 0≤height)
    (hfreq : 2*Real.pi*allowance+(3*i : ℕ)*T≤height)
    (hraw : ∀ j k,j+k≤2 → ∀ σ∈Icc 0 1,∀ freq∈Icc (-height) height,
      ∑ u∈rows,‖polynomial (χ u label) false ((logProfile^[j]) positiveAnnular)
        (U^ Real.logb U (2 ^K.val)) σ freq*
        polynomial (χ u label) false ((logProfile^[k]) positiveAnnular)
        (U^ Real.logb U (2 ^K.val)) σ freq‖^2≤
          C*U^(max 1 (2*Real.logb U (2 ^K.val))+εm)) :
    rows.card ≤ 192*(1+height)*C *
      U^(max 1 (2*Real.logb U (2 ^K.val))-
        2*(2*a-1)*Real.logb U (2 ^K.val)+4*ε+εm) := by
  let m := Real.logb U (2^K.val)
  have hUp := zero_lt_one.trans hU
  have hsp := HeckeDetectorFiberSpikes.fiber_spikes rows χ U a ε tstar T allowance i hU ha
    witness label J K hlabel hJ hK
  have he := HeckeDetectorFiberEnergy.plain_energy rows χ U a ε tstar T allowance i ha
    witness label positiveAnnular (U^m) (1/4) (9/4) (C*U^(max 1 (2*m)+εm))
    (fun _ => 1) (Real.rpow_pos_of_pos hUp _) (by norm_num) positiveAnnular_support (by positivity) height hheight hfreq
    (by grind)
  simp only [mul_one] at he
  have hs (u : Row) (hu : u∈rows) : U^(2*((2*a-1)*m-2*ε))≤
      ‖polynomial (χ u label) false positiveAnnular (U^m) (witness u).zero.re (witness u).frequency*
        polynomial (χ u label) false positiveAnnular (U^m) (witness u).zero.re (witness u).frequency‖^2 := by
    rw [show 2*((2*a-1)*m-2*ε)= (2*a-1)*m-2*ε +((2*a-1)*m-2*ε) by ring,
      Real.rpow_add hUp,norm_mul,mul_pow]
    exact mul_le_mul (hsp u hu).2.2.2 (hsp u hu).2.2.2
      (Real.rpow_nonneg hUp.le _) (sq_nonneg _)
  have hh := HeckeDetectorRowCount.card_of_energy rows _ U (2*((2*a-1)*m-2*ε))
    (max 1 (2*m)+εm) (192*(1+height)*C) hUp hs (by linarith)
  grind
