module

public import Erdos821.S2.SpanGhostWeightTask

/-! The factorial-normalized local ghost coefficient, factored by prime spans. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Gw

open Erdos821.S2Core Erdos821.S2Core.ResiduePath Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ}

variable {A : Model F P J m}

namespace ResiduePath

variable {Q : Erdos821.S2Core.ResiduePath A n}

variable (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)

def pendingZeroPrimes  :=
  Q.pendingBeforePrimes S i g |>.filter
    fun p => ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0

def survivingZeroHitPrimes  :=
  Finset.univ.filter (fun p =>
    Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
      ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0)

end ResiduePath

section
variable (F : FixedData) (P : PrimeGroups)

theorem value_mul_tiltedMu (n)
    (g) (p) (hV : P.V g ≠ 0) :
    P.V g * tiltedMu F P n g p = (p.val * baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu
  grind

theorem groupGhostWeight_factor (J m n : ℕ) (A : Model F P J m)
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hV : ∀ g, P.V g ≠ 0) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
        visitQ F.q n i ^
          ((zeroMemoryIndices (Q.memoryBefore S i g)).card -
            (Q.ghostTerminationIndices S i g).card) *
        ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
        (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
        (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
          tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) *
        (Q.ghostBirthPrimes S i g).card.factorial =
      ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
  classical
  let B := Q.ghostBirthPrimes S i g
  let T := Q.ghostStopPrimes S i g
  let R := ResiduePath.survivingZeroHitPrimes (Q := Q) S i g
  have hZcard :
      (zeroMemoryIndices (Q.memoryBefore S i g)).card = T.card + R.card := by
    rw [show (zeroMemoryIndices (Q.memoryBefore S i g)).card = (Erdos821.P3Gw.ResiduePath.pendingZeroPrimes (Q := Q) S i g).card by
        rw [zeroMemoryIndices_card, Q.memoryBefore_eq_map]
        simp only [Multiset.filter_map, Multiset.card_map]
        rfl, show Erdos821.P3Gw.ResiduePath.pendingZeroPrimes (Q := Q) S i g = Q.ghostStopPrimes S i g ∪ Erdos821.P3Gw.ResiduePath.survivingZeroHitPrimes (Q := Q) S i g by
        ext p
        constructor
        · intro hp
          simp only [Erdos821.P3Gw.ResiduePath.pendingZeroPrimes, Finset.mem_filter] at hp
          have hbefore := hp.1
          have hzero := hp.2
          have hbefore' : Q.pendingBefore g p (S g p) i := by
            simpa only [pendingBeforePrimes, Finset.mem_filter, Finset.mem_univ, true_and] using hbefore
          rcases show Q.ghostStopAt g p (S g p) i ∨ Q.pendingAfter g p (S g p) i by
              rcases he : S g p with _ | ⟨birth, stop⟩
              · rw [he] at hbefore'
                exact (show False by simp only [Erdos821.S2Core.ResiduePath.pendingBefore] at hbefore').elim
              · rw [he] at hbefore'
                rcases hbefore' with ⟨hb, hs, ha⟩
                by_cases hstop : stop = i
                · left
                  exact ⟨hstop, ha⟩
                · right
                  refine ⟨le_of_lt hb, ?_, ha⟩
                  omega with hs | ha
          · apply Finset.mem_union.mpr
            left
            change p ∈ Finset.univ.filter
              (fun q : P.Prime g.val => Q.ghostStopAt g q (S g q) i)
            grind
          · apply Finset.mem_union.mpr
            right
            change p ∈ Finset.univ.filter
              (fun q : P.Prime g.val =>
                Q.pendingBefore g q (S g q) i ∧ Q.pendingAfter g q (S g q) i ∧
                  ((Q.offset i - Q.spanAnchor (S g q) : ℤ) : ZMod q.val) = 0)
            grind
        · intro hp
          rcases Finset.mem_union.mp hp with hs | hh
          · have hs' := hs
            have hbefore := Q.ghostStopPrimes_subset S hS i g hs'
            have hzero := Q.ghostStop_residue_zero S hS i g p hs'
            simp only [Erdos821.P3Gw.ResiduePath.pendingZeroPrimes, Finset.mem_filter]
            grind
          · have hh' := (Finset.mem_filter.mp hh).2
            simp only [Erdos821.P3Gw.ResiduePath.pendingZeroPrimes, Finset.mem_filter]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh'.1⟩, hh'.2.2⟩]
    exact Finset.card_union_of_disjoint (by
        apply Finset.disjoint_left.mpr
        intro p hp hh
        have hs := (Finset.mem_filter.mp hp).2
        have hh' := (Finset.mem_filter.mp hh).2
        rcases he : S g p with _ | ⟨birth, stop⟩
        · rw [he] at hs
          exact (show False by simp only [ghostStopAt] at hs).elim
        · rw [he] at hs hh'
          simp only [ghostStopAt, pendingAfter] at hs hh'
          grind)
  have hterm : (Q.ghostTerminationIndices S i g).card = T.card := by
    have hdeleted := congrArg Multiset.card (Q.ghostDeleted_eq_map S i g)
    simp only [deleteMemoryIndices_eq_map, Multiset.card_map] at hdeleted
    change (Finset.univ \ Q.ghostTerminationIndices S i g).card =
      (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).card at hdeleted
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Q.ghostStopPrimes_subset S hS i g)] at hdeleted
    have hUniv :
        (Finset.univ : Finset (Fin (Q.memoryBefore S i g).card)).card =
          (Q.memoryBefore S i g).card := by simp
    rw [hUniv] at hdeleted
    have hmem := Q.memoryBefore_card S i g
    have htermLE' :=
      Finset.card_le_card (Finset.subset_univ (Q.ghostTerminationIndices S i g))
    have htermLE :
        (Q.ghostTerminationIndices S i g).card ≤ (Q.memoryBefore S i g).card := by
      omega
    have hstopLE :
        (Q.ghostStopPrimes S i g).card ≤ (Q.pendingBeforePrimes S i g).card :=
      Finset.card_le_card (Q.ghostStopPrimes_subset S hS i g)
    grind
  have hexponent :
      (zeroMemoryIndices (Q.memoryBefore S i g)).card -
          (Q.ghostTerminationIndices S i g).card = R.card := by
    omega
  have hfact : (B.card.factorial : ℝ) ≠ 0 := by
    positivity
  have hbirth :
      (-eta F n i * P.V g.val) ^ B.card *
          ∏ h : Fin B.card, tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) =
        ∏ p ∈ B, -eta F n i * (p.val * baselinePrime F n p.val)⁻¹ := by
    calc
      _ = ∏ h : Fin B.card,
            -eta F n i * P.V g.val *
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) := by
        simpa [B] using
          Finset.pow_card_mul_prod (s := Finset.univ)
            (b := -eta F n i * P.V g.val)
            (f := fun h : Fin B.card =>
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h))
      _ = ∏ h : Fin B.card,
            -eta F n i *
              ((Q.ghostBatchLabels S i g h).val *
                baselinePrime F n (Q.ghostBatchLabels S i g h).val)⁻¹ := by
        grind [value_mul_tiltedMu]
      _ = ∏ p ∈ B, -eta F n i * (p.val * baselinePrime F n p.val)⁻¹ := by
        calc
          _ = ((List.ofFn (Q.ghostBatchLabels S i g)).map (fun p => -eta F n i * (p.val * baselinePrime F n p.val)⁻¹)).prod := by
            rw [List.map_ofFn, List.prod_ofFn]
            rfl
          _ = ((Q.ghostBirthPrimes S i g).toList.map (fun p => -eta F n i * (p.val * baselinePrime F n p.val)⁻¹)).prod := by
            rw [Q.ghostBatchLabels_enumeration]
          _ = _ :=
            Finset.prod_map_toList _ _
  have hstop : ∏ p ∈ T, -eta F n i = (-eta F n i) ^ T.card := by
    simp
  have hhit : ∏ p ∈ R, visitQ F.q n i = visitQ F.q n i ^ R.card := by
    simp
  have hfactor :
      ∏ p : P.Prime g.val,
        Q.spanGhostFactor S i g p =
        (∏ p ∈ B, -eta F n i * (p.val * baselinePrime F n p.val)⁻¹) *
          (∏ p ∈ T, -eta F n i) *
          ∏ p ∈ R, visitQ F.q n i := by
    calc
      _ = ∏ p : P.Prime g.val,
          (if p ∈ B then -eta F n i * (p.val * baselinePrime F n p.val)⁻¹ else 1) *
          (if p ∈ T then -eta F n i else 1) *
          if p ∈ R then visitQ F.q n i else 1 := by
        apply Finset.prod_congr rfl
        intro p hp
        simp only [Erdos821.S2Core.ResiduePath.spanGhostFactor, ← show p ∈ B ↔ Q.ghostBirthAt g p (S g p) i by
            change p ∈ Finset.univ.filter
              (fun q => Q.ghostBirthAt g q (S g q) i) ↔ _
            simp, ← show p ∈ T ↔ Q.ghostStopAt g p (S g p) i by
            change p ∈ Finset.univ.filter
              (fun q => Q.ghostStopAt g q (S g q) i) ↔ _
            simp, ← show p ∈ R ↔ Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧ ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 by
                change p ∈ Finset.univ.filter
                  (fun q : P.Prime g.val =>
                    Q.pendingBefore g q (S g q) i ∧ Q.pendingAfter g q (S g q) i ∧
                      ((Q.offset i - Q.spanAnchor (S g q) : ℤ) : ZMod q.val) = 0) ↔ _
                simp]
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq]
  calc
    _ = (-eta F n i) ^ T.card * visitQ F.q n i ^ R.card *
          ∏ p ∈ B, -eta F n i * (p.val * baselinePrime F n p.val)⁻¹ := by
      rw [hexponent, hterm]
      calc
        _ = (-eta F n i) ^ T.card * visitQ F.q n i ^ R.card *
              ((B.card.factorial : ℝ)⁻¹ * (B.card.factorial : ℝ) *
                ((-eta F n i * P.V g.val) ^ B.card *
                  ∏ h : Fin B.card,
                    tiltedMu F P n g.val (Q.ghostBatchLabels S i g h))) := by
          ring
        _ = (-eta F n i) ^ T.card * visitQ F.q n i ^ R.card *
              ((-eta F n i * P.V g.val) ^ B.card *
                ∏ h : Fin B.card,
                  tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) := by
          grind
        _ = _ := by grind
    _ = ∏ p : P.Prime g.val,
          Q.spanGhostFactor S i g p := by
      grind

end

theorem SpanGhostWeightTask_proof : Erdos821.S2Core.SpanGhostWeightTask := by
  intro F P J m n A Q S hV hS y i
  classical
  have hweight :
      ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i) =
        ∏ g : P.BigGroup,
          (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
            visitQ F.q n i ^
              ((zeroMemoryIndices (Q.memoryBefore S i g)).card -
                (Q.ghostTerminationIndices S i g).card) *
            ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
            (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
            ∏ h : Fin (Q.ghostBirthPrimes S i g).card,
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) := by
    unfold ghostChoiceWeight
    apply Finset.prod_congr rfl
    intro g hg
    simp only [Erdos821.S2Core.ResiduePath.reconstructedGhostChoice,
      Erdos821.S2Core.ResiduePath.stateBefore, div_one, one_pow]; rfl
  calc
    _ = (∏ g : P.BigGroup,
          (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
            visitQ F.q n i ^
              ((zeroMemoryIndices (Q.memoryBefore S i g)).card -
                (Q.ghostTerminationIndices S i g).card) *
            ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
            (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
            ∏ h : Fin (Q.ghostBirthPrimes S i g).card,
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) *
          (∏ g : P.BigGroup,
            (Q.ghostBirthPrimes S i g).card.factorial : ℝ) := by
      grind
    _ = _ := by
      exact Finset.prod_mul_distrib.symm
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
      grind [groupGhostWeight_factor]
