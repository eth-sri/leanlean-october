module

public import Erdos821.P3High.PerAssignment

/-! A birth event is covered by the prescriptions of block values (one value per block, in
its pivot's group); summing the prescription bounds over the block values gives one tilted
moment per block, hence `(C / Pstar) ^ rank`. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding permuteActive

open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High

attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

instance pivotAssignmentFintype {n B : ℕ} (pi : Finset (Finset (AddrIdx P (J + F.ell) n B)))
    (hpi : BirthCollection pi) : Fintype (PivotAssignment pi hpi) := by
  unfold PivotAssignment
  infer_instance

/-- The prescribed value of an address of the collection: its block's value. -/
def blockTarget {n B } (pi : Finset (Finset (AddrIdx P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (values : PivotAssignment pi hpi)
    (j : AddrIdx P (J + F.ell) n B)  :=
  if hj : j ∈ performedAddressSet pi then (values (blockContaining pi j hj)).val else 0

/-- The literal high-rank expression is covered by the prescriptions of block values. -/
theorem highRank_le_assign (A : Model F P J m) (n B : ℕ) (rho theta : ℝ)
    (pi : Finset (Finset (AddrIdx P (J + F.ell) n B))) (hpi : BirthCollection pi) :
    highRankHistoryExpression A n B rho theta pi ≤
      ∑ values : PivotAssignment pi hpi, ∑' H : MemoryHistory A n,
        if H.Valid ∧ H.Truncated B ∧
            Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖H.Weight rho theta‖ else 0 := by
  unfold highRankHistoryExpression
  rw [tsum_truncR A n B _ (fun H hH => ite_eq_right (fun h => hH h.2.1)), Finset.sum_congr rfl (fun v _ => (show ∀ values : PivotAssignment pi hpi, ∑' H : MemoryHistory A n, (if H.Valid ∧ H.Truncated B ∧ Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values) then ‖H.Weight rho theta‖ else 0) = ∑ d : BoundedHistoryData A n B, if (mkH d).Valid ∧ (mkH d).Truncated B ∧ Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values) then ‖(mkH d).Weight rho theta‖ else 0 from fun values => tsum_truncR A n B _ (fun H hH => ite_eq_right (fun h => hH h.2.1))) v), Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  by_cases hc : (mkH d).Valid ∧ (mkH d).Truncated B ∧
      birthEvent ((mkH d).performedFin B) ((mkH d).valueFin B) pi
  · rw [ite_eq_left hc]
    obtain ⟨values, hv⟩ := (birthEvent_iff_exists_pivotAssignment (mkH d) pi hpi).mp hc.2.2
    have hpre := show Prescribed B (Erdos821.P3Lowrank.mkH d) (performedAddressSet pi) (blockTarget pi hpi values) by
        intro j hj
        have h := hv _ j (blockContaining_mem pi j hj)
        refine ⟨h.1, ?_⟩
        rw [h.2]
        unfold blockTarget
        grind
    calc _
        = _ := by grind
      _ ≤ _ := Finset.single_le_sum (f := fun values =>
            if (mkH d).Valid ∧ (mkH d).Truncated B ∧
              Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
            then ‖(mkH d).Weight rho theta‖ else 0)
          (fun v _ => by positivity) (Finset.mem_univ values)
  · rw [ite_eq_right hc]
    positivity
