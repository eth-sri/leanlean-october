module

public import Erdos821.S2Root.AbsoluteClosedRoot
public import Erdos821.S2.RootMemoryBound

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Root

open Erdos821.Blueprint.Graph Erdos821.S2Core

private theorem reconstructed_batch_norm_sum
    {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
    (Q : ResiduePath A n) (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (y) (rho theta) :
    ∑ sigma : (Q.reconstructedHistory S hS y).BatchOrders,
      ‖((Q.reconstructedHistory S hS y).reorderBatches sigma).Weight rho theta‖ =
      (∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)) *
        ‖(Q.reconstructedHistory S hS y).Weight rho theta‖ := by
  let H := Q.reconstructedHistory S hS y
  have hweight (sigma : H.BatchOrders) :
      ‖(H.reorderBatches sigma).Weight rho theta‖ = ‖H.Weight rho theta‖ := by
    rw [H.reorderBatches_weight]
  calc
    _ = _ :=
      Finset.sum_congr rfl (fun sigma _ => hweight sigma)
    _ = Fintype.card H.BatchOrders * ‖H.Weight rho theta‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [show Fintype.card H.BatchOrders = ∏ i : Fin (n + 1), ∏ g : P.BigGroup, (Q.ghostBirthPrimes S i g).card.factorial by
          rw [H.batchOrders_card]
          apply Finset.prod_congr rfl
          intro i hi
          apply Finset.prod_congr rfl
          intro g hg
          simp [H, ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice]]
      push_cast
      rfl

theorem AbsoluteClosedRootTask_proof : AbsoluteClosedRootTask := by
  intro hStructure hGhost hMark hSpan hRes F P J m n A hn hk hV hbp rho v CG CE hrho hv hCG hCE hG hE
  have hClosedTerm (Q : ResiduePath A n) :
      ‖closedPathCoefficient A n Q‖ *
          P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
        if Q.Valid then
          if Q.offset (Fin.last n) = 0 then ‖Q.Weight 0‖ else 0
        else 0 := by
    by_cases hQ : Q.Valid
    · by_cases hc : Q.offset (Fin.last n) = 0
      · rw [show Q.Weight 0 = closedPathCoefficient A n Q * P.residueExpectation n (visitQ F.q n) Q.offset Q.active by simp [Erdos821.S2Core.ResiduePath.Weight, closedPathCoefficient, hQ, hc]]
        simp only [ite_eq_left hQ, ite_eq_left hc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ P.residueExpectation n (visitQ F.q n) Q.offset Q.active by
              have hpath (y : P.Residues) :
                  0 ≤ P.residuePathFactor n (visitQ F.q n) Q.offset Q.active y := by
                unfold PrimeGroups.residuePathFactor
                apply Finset.prod_nonneg
                intro p hp
                apply Finset.prod_nonneg
                grind [visitQ_nonneg]
              unfold PrimeGroups.residueExpectation
              apply mul_nonneg
              · exact inv_nonneg.mpr (Nat.cast_nonneg _)
              · exact Finset.sum_nonneg fun y _ => hpath y)]
      · simp [closedPathCoefficient, hQ, hc]
    · simp [closedPathCoefficient, hQ]
  calc
    _ =
        _ := show closedAbsoluteResidueExpression A n = ∑ Q : {Q : ResiduePath A n // Q.Valid}, if Q.val.offset (Fin.last n) = 0 then ‖Q.val.Weight 0‖ else 0 by
              unfold closedAbsoluteResidueExpression
              calc
                _ = _ := Finset.sum_congr rfl (fun Q _ => hClosedTerm Q)
                _ = _ := by
                  rw [← Finset.sum_filter]
                  exact Finset.sum_subtype (Finset.univ.filter (fun Q : ResiduePath A n => Q.Valid))
                    (by simp) (fun Q => if Q.offset (Fin.last n) = 0 then ‖Q.Weight 0‖ else 0)
    _ ≤ ∑ Q : {Q : ResiduePath A n // Q.Valid},
          ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S},
            ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y},
              ∑ sigma : (Q.val.reconstructedHistory S.val S.property y.val).BatchOrders,
                ‖((Q.val.reconstructedHistory S.val S.property y.val).reorderBatches sigma).Weight
                  rho 0‖ := by
        apply Finset.sum_le_sum
        intro Q hQ
        by_cases hc : Q.val.offset (Fin.last n) = 0
        · simpa [hc] using by
            have hId := Q.val.memory_fiber_sum hGhost hMark hSpan hRes hn Q.property hk hV (fun g p => (hbp g p).ne')
              rho 0 hrho
            calc
              _ =
                  _ := by
                    grind
              _ = _ := norm_mul _ _
              _ ≤ _ :=
                    mul_le_mul_of_nonneg_right (bigBaseline_norm_le_one F P n (fun g p => (hbp g p).le)) (norm_nonneg _)
              _ = _ := one_mul _
              _ ≤ _ := (show ‖∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S}, ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y}, (∏ i : Fin (n + 1), ∏ g : P.BigGroup, (Q.val.ghostBirthPrimes S.val i g).card.factorial) * (Q.val.reconstructedHistory S.val S.property y.val).Weight rho 0‖ ≤ ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S}, ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y}, (∏ i : Fin (n + 1), ∏ g : P.BigGroup, (Q.val.ghostBirthPrimes S.val i g).card.factorial : ℝ) * ‖(Q.val.reconstructedHistory S.val S.property y.val).Weight rho 0‖ by
                  calc
                    _ ≤ ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S},
                          ‖∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y},
                            ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
                              (Q.val.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) *
                              (Q.val.reconstructedHistory S.val S.property y.val).Weight rho 0‖ :=
                        norm_sum_le _ _
                    _ ≤ ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S},
                          ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y},
                            ‖((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
                              (Q.val.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) *
                              (Q.val.reconstructedHistory S.val S.property y.val).Weight rho 0‖ :=
                        Finset.sum_le_sum fun S _ => norm_sum_le _ _
                    _ = _ := by
                        apply Finset.sum_congr rfl
                        intro S hS
                        apply Finset.sum_congr rfl
                        intro y hy
                        rw [norm_mul, Complex.norm_natCast]
                        push_cast
                        rfl).trans_eq (by
                  apply Finset.sum_congr rfl
                  intro S hS
                  apply Finset.sum_congr rfl
                  grind [reconstructed_batch_norm_sum])
        · simp only [hc, ite_false]
          apply Finset.sum_nonneg
          intro S hS
          apply Finset.sum_nonneg
          intro y hy
          apply Finset.sum_nonneg
          grind
    _ = _ := show ∑ Q : {Q : ResiduePath A n // Q.Valid}, ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S}, ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y}, ∑ sigma : (Q.val.reconstructedHistory S.val S.property y.val).BatchOrders, ‖((Q.val.reconstructedHistory S.val S.property y.val).reorderBatches sigma).Weight rho 0‖ = ∑ c : SpanConfiguration A n, ‖c.history.Weight rho 0‖ by simp only [SpanConfiguration, Fintype.sum_sigma, SpanConfiguration.history]
    _ = _ := by
        exact Fintype.sum_equiv (SpanConfiguration.historyEquiv hStructure hn hk)
          (fun c => ‖c.history.Weight rho 0‖)
          (fun H => ‖H.val.Weight rho 0‖) (fun _ => rfl)
    _ ≤ _ :=
      by
          classical
          let S : Finset (MemoryHistory A n) := Finset.univ.image (fun H : ValidDistinctHistory A n => H.val)
          calc
            _ ≤ _ :=
                Finset.sum_le_sum fun H _ =>
                  by
                      calc
                        _ = _ := (mul_one _).symm
                        _ ≤ _ :=
                          mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (norm_nonneg _)
                        _ = _ :=
                          Erdos821.P3Tail.norm_weight_mul_pow H.val rho 0 H.property.1
            _ = _ := by
                unfold S
                simp
            _ ≤ _ :=
              Erdos821.P3Tail.finite_doubled_sum_le A n rho 0 v CG CE hv hCG hCE hG hE S (by grind)
