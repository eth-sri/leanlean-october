module

public import Erdos821.S2.SpanMarkWeightTask

/-! Prime lifespans are determined by their active and pending occupancies. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core.ResiduePath

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (g : P.BigGroup) (p : P.Prime g.val)

def spanLiveAt (span : PrimeSpan n)
    (i : Fin <| n + 1) : Prop :=
  i ∈ Q.activeVisits g p ∨ Q.pendingBefore g p span i ∨ Q.pendingAfter g p span i

theorem spanLiveAt_none (hs : Q.spanValid g p none) (i : Fin <| n + 1) :
    ¬ Q.spanLiveAt g p none i := by
  simp only [spanLiveAt, pendingBefore, pendingAfter, or_false]
  rw [hs]
  simp

theorem spanLiveAt_some (b e : Fin <| n + 1)
    (hs : Q.spanValid g p <| some (b, e)) (i : Fin <| n + 1) :
    Q.spanLiveAt g p (some (b, e)) i ↔ b ≤ i ∧ i ≤ e := by
  constructor
  · rintro (ha | hp | hp)
    · exact hs.2.2.1 i ha
    · exact ⟨le_of_lt hp.1, hp.2.1⟩
    · exact ⟨hp.1, le_of_lt hp.2.1⟩
  · intro hi
    by_cases ha : i ∈ Q.activeVisits g p
    · exact Or.inl ha
    · by_cases hb : b < i
      · exact Or.inr <| Or.inl ⟨hb, hi.2, ha⟩
      · have hib := le_antisymm (le_of_not_gt hb) hi.1
        have hbe : b ≠ e := by
          intro he
          apply ha
          simpa only [hib] using Q.coincident_span_active g p b e hs he
        have he : i < e := by
          subst i
          exact lt_of_le_of_ne hs.1 hbe
        exact Or.inr <| Or.inr ⟨hi.1, he, ha⟩

theorem span_eq_of_live_iff
    (s t : PrimeSpan n) (hs : Q.spanValid g p s) (ht : Q.spanValid g p t)
    (he : ∀ i, Q.spanLiveAt g p s i ↔ Q.spanLiveAt g p t i) : s = t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some be =>
      rcases be with ⟨b, e⟩
      exact False.elim <| Q.spanLiveAt_none g p hs b <| he b |>.mpr <| Q.spanLiveAt_some g p b e ht b |>.mpr ⟨le_rfl, ht.1⟩
  | some be =>
    rcases be with ⟨b, e⟩
    cases t with
    | none =>
      exact False.elim <| Q.spanLiveAt_none g p ht b <| he b |>.mp <| Q.spanLiveAt_some g p b e hs b |>.mpr ⟨le_rfl, hs.1⟩
    | some bf =>
      rcases bf with ⟨c, d⟩
      have hb := Q.spanLiveAt_some g p c d ht b |>.mp
        <| he b |>.mp <| Q.spanLiveAt_some g p b e hs b |>.mpr ⟨le_rfl, hs.1⟩
      have hc := Q.spanLiveAt_some g p b e hs c |>.mp
        <| he c |>.mpr <| Q.spanLiveAt_some g p c d ht c |>.mpr ⟨le_rfl, ht.1⟩
      have he' := Q.spanLiveAt_some g p c d ht e |>.mp
        <| he e |>.mp <| Q.spanLiveAt_some g p b e hs e |>.mpr ⟨hs.1, le_rfl⟩
      have hd := Q.spanLiveAt_some g p b e hs d |>.mp
        <| he d |>.mpr <| Q.spanLiveAt_some g p c d ht d |>.mpr ⟨ht.1, le_rfl⟩
      grind

end

theorem lifespan_eq_of_memories (S T : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (hT : Q.lifespanValid T)
    (hb : ∀ i g, Q.memoryBefore S i g = Q.memoryBefore T i g)
    (ha : ∀ i g, Q.memoryAfter S i g = Q.memoryAfter T i g) : S = T := by
  funext g p
  apply Q.span_eq_of_live_iff g p (S g p) (T g p) (hS g p) <| hT g p
  intro i
  have hbefore : Q.pendingBefore g p (S g p) i ↔ Q.pendingBefore g p (T g p) i := by
    have he := congrArg (pendingPrimes (P := P)) <| hb i g
    rw [Q.pendingPrimes_memoryBefore, Q.pendingPrimes_memoryBefore] at he
    have hm := congrArg (p ∈ ·) he
    simpa only [pendingBeforePrimes, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and] using Iff.of_eq hm
  exact or_congr Iff.rfl <| or_congr hbefore <| by
    have he := congrArg (pendingPrimes (P := P)) <| ha i g
    rw [Q.pendingPrimes_memoryAfter, Q.pendingPrimes_memoryAfter] at he
    have hm := congrArg (fun s : Multiset <| P.Prime g.val => p ∈ s) he
    simpa only [pendingAfterPrimes, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and] using Iff.of_eq hm

end

/-! All inverse-edge gates follow once the pending-memory equality is known. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def SmallCompatible (y : P.SmallResidues) : Prop :=
  ∀ i, P.smallPhysical (translateSmallResidues (Q.offset i) y) <| Q.labels i

theorem reconstructedTransferChoice_valid (hMem : SpanEdgeMemoryTask)
    (S : LifespanAssignment P n) (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) (i : Fin n) :
    rawEdgeValid A (A.pattern <| Q.pattern i) (edgeForward i) (Q.free i)
      (Erdos821.S2Core.permuteActive (Q.sourcePerm i) <| Q.stateAfter S y i.castSucc)
      (Erdos821.S2Core.permuteActive (Q.targetPerm i) <| Q.stateBefore S y i.succ)
      <| Q.reconstructedTransferChoice S y i := by
  dsimp only [rawEdgeValid, Erdos821.S2Core.permuteActive, stateAfter, stateBefore, reconstructedTransferChoice]
  refine ⟨?_, ?_, hq.2 i |>.1, hq.2 i |>.2, ?_, ?_⟩
  · exact smallPhysical_act_iff _ _ _ |>.mpr <| hy i.castSucc
  · exact smallPhysical_act_iff _ _ _ |>.mpr <| hy i.succ
  · change translateSmallResidues (Q.offset i.succ) y =
      translateSmallResidues (Q.step i) (translateSmallResidues (Q.offset i.castSucc) y)
    rw [residuePath_offset_succ, translateSmallResidues_add]
  · intro g
    refine ⟨?_, ?_, Q.promotionIndex_injective S hq i g, ?_, ?_⟩
    · intro j hj
      exact Q.store_slot_allowed S hq i g j hj
    · intro j hj
      exact Q.promotion_slot_allowed S hq i g ⟨j, hj⟩ |>.1
    · intro j
      refine ⟨Q.promotionIndex_spec S i g j, Q.promotion_translated_zero S hS i g j, ?_⟩
      rw [Q.promotionIndex_spec S i g j]
      exact Q.promotion_slot_allowed S hq i g j |>.2
    · apply hMem <;> assumption

end

/-! A literal history reconstructed from a residue path and prime lifespans. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def reconstructedHistory (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (y : P.SmallResidues) : MemoryHistory A n where
  before := Q.stateBefore S y
  after := Q.stateAfter S y
  ghost := Q.reconstructedGhostChoice S hS y
  edge := fun i => ⟨Q.sourcePerm i, Q.targetPerm i, Q.pattern i, Q.free i,
    Q.reconstructedTransferChoice S y i⟩

theorem reconstructedHistory_valid (hMem : SpanEdgeMemoryTask)
    (S : LifespanAssignment P n) (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) :
    Q.reconstructedHistory S hS y |>.Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    exact Q.memoryBefore_zero S g
  · intro g
    exact Q.memoryAfter_last S g
  · intro i
    exact ⟨rfl, rfl, Q.reconstructedGhostChoice_valid S hS y i⟩
  · intro i
    exact ⟨Q.reconstructedTransferChoice_valid hMem S hq hS hk y hy i, trivial⟩

theorem reconstructedHistory_projection (S : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (y : P.SmallResidues) :
    (Q.reconstructedHistory S hS y).toResiduePath = Q := by
  cases Q
  rfl

end

/-! Signed coefficients and phases are unchanged by the lifespan construction. -/

open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (theta : ℝ) (i : Fin n)

def edgeOscillation : ℂ :=
  let ν := A.pattern <| Q.pattern i
  let D := ν.D (Q.source i) <| Q.free i
  let uBig : P.BigAux J := fun g => Q.free i g.val
  let z := ν.coefficient (P.restrictBig <| Q.source i) (P.restrictBig <| Q.target i) uBig *
    imaginaryPower D A.zeta
  let zr := star <| ν.coefficient (P.restrictBig <| Q.target i) (P.restrictBig <| Q.source i) uBig *
    imaginaryPower D A.zeta
  (if edgeForward i then z else zr) * phase (theta * (Q.step i : ℝ))

theorem edgeCoefficient_split :
    Q.edgeCoefficient theta i =
      (edgeSymmetryFactor P (J + F.ell) *
        (A.pattern <| Q.pattern i).auxMass (Q.free i) *
        (A.pattern <| Q.pattern i).physicalTargetMass : ℝ) * Q.edgeOscillation theta i := by
  dsimp only [edgeCoefficient, edgeOscillation]
  rw [mul_assoc]

end

variable (S : LifespanAssignment P n)

def reconstructedRawWeight (y : P.SmallResidues)
    (rho : ℝ) (i : Fin n) : ℝ :=
  rawEdgeWeight A n rho (A.pattern <| Q.pattern i) (Q.free i)
    (Erdos821.S2Core.permuteActive (Q.sourcePerm i) <| Q.stateAfter S y i.castSucc)
    (Erdos821.S2Core.permuteActive (Q.targetPerm i) <| Q.stateBefore S y i.succ)
    <| Q.reconstructedTransferChoice S y i

variable (hS : Q.lifespanValid S) (y : P.SmallResidues)

theorem reconstructed_edge_coefficient (rho theta : ℝ) (i : Fin n) :
    edgeChoiceCoefficient A n rho theta i
        (Q.reconstructedHistory S hS y |>.after i.castSucc)
        (Q.reconstructedHistory S hS y |>.before i.succ)
        (Q.reconstructedHistory S hS y |>.edge i) =
      (Q.reconstructedRawWeight S y rho i : ℂ) * Q.edgeOscillation theta i := by
  dsimp only [reconstructedHistory, edgeChoiceCoefficient, reconstructedRawWeight,
    edgeOscillation, stateAfter, stateBefore, Erdos821.S2Core.permuteActive, source, target, step]
  rw [mul_assoc]

def reconstructedScalarWeight (rho : ℝ) : ℝ :=
  P.memoryMass F J n (Q.stateBefore S y 0) *
    (∏ i : Fin (n + 1), ghostChoiceWeight F n rho i (Q.reconstructedGhostChoice S hS y i)) *
    (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) * Q.reconstructedRawWeight S y rho i)

theorem reconstructed_weight_split (rho theta : ℝ) :
    (Q.reconstructedHistory S hS y).Weight rho theta =
      (Q.reconstructedScalarWeight S hS y rho : ℂ) * ∏ i : Fin n, Q.edgeOscillation theta i := by
  unfold MemoryHistory.Weight
  simp_rw [Q.reconstructed_edge_coefficient S hS y rho theta]
  simp only [reconstructedHistory, reconstructedScalarWeight, Complex.ofReal_mul,
    Complex.ofReal_prod, Finset.prod_mul_distrib]
  ac_rfl

end Erdos821.S2Core.ResiduePath
