module

public import PottsDiscontinuity.RCMProof.Contracts
public import PottsDiscontinuity.Torus.Corollary313Final

@[expose] public section

open Finset

namespace PottsDiscontinuity.RCMProof

open PottsDiscontinuity

private lemma weightedMass_eq_correctedWeight {N M : ℕ} (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (hNpos : 0 < N) (hMpos : 0 < M) (A : Torus.RCConfig N M) :
    torusWeightedRCMass hN hM q hNpos hMpos A =
      Torus.torusCorrectedRCWeight hN hM ⟨0, hNpos⟩ ⟨0, hMpos⟩ q A := by
  unfold torusWeightedRCMass torusLoopWeightFactor Torus.torusCorrectedRCWeight
  rw [show Real.rpow (2 / Real.sqrt q.val) _ = (2 / Real.sqrt q.val) ^ _ from Real.rpow_natCast _ _,
      show Real.rpow q.val (-(Torus.rcNetIndicator hN hM A : ℝ)) = (q.val ^ Torus.rcNetIndicator hN hM A)⁻¹ from
        (Real.rpow_neg (le_trans (by norm_num) q.property) _).trans (congrArg Inv.inv (Real.rpow_natCast _ _))]
  ring

private lemma filter_weightedMass_eq_subtype {N M : ℕ} (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (hNpos : 0 < N) (hMpos : 0 < M) (P : Torus.RCConfig N M → Prop) [DecidablePred P] :
    (∑ A ∈ Finset.univ.filter P, torusWeightedRCMass hN hM q hNpos hMpos A) =
      ∑ A : {A : Torus.RCConfig N M // P A},
        Torus.torusCorrectedRCWeight hN hM ⟨0, hNpos⟩ ⟨0, hMpos⟩ q A.val := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp)]
  exact Finset.sum_congr rfl fun A _ => weightedMass_eq_correctedWeight hN hM q hNpos hMpos A

theorem contract_cor313_i_proved : contract_cor313_i := fun q hq _ _ hN hM hNp hMp =>
  (Finset.sum_congr rfl fun A _ => weightedMass_eq_correctedWeight hN hM q hNp hMp A).trans
    (Torus.corollary_313_i_final hN hM q hq ⟨0, hNp⟩ ⟨0, hMp⟩)

theorem contract_cor313_ii_proved : contract_cor313_ii := fun q hq _ _ hN hM hNp hMp =>
  (filter_weightedMass_eq_subtype hN hM q hNp hMp _).trans_le
    (Torus.corollary_313_ii_final hN hM q hq ⟨0, hNp⟩ ⟨0, hMp⟩)

theorem contract_cor313_iii_proved : contract_cor313_iii := fun q hq r _ _ _ hN hM hNp hMp =>
  (Torus.corollary_313_iii_final hN hM q hq ⟨0, hNp⟩ ⟨0, hMp⟩ r).trans_eq
    (filter_weightedMass_eq_subtype hN hM q hNp hMp _).symm

end PottsDiscontinuity.RCMProof
