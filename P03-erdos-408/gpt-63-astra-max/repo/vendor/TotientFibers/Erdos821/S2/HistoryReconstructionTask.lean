module

public import Erdos821.S2.LifespanEnds
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Erdos821.S2.SpanUniqueness
public import Mathlib.Data.List.FinRange

/-! The forward classification of a literal distinct history into prime spans. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph

/-- The structural anchor theorem is an explicit input. The task reconstructs
all pending memories; coefficients, analytic estimates and permutations of ghost
batches are left to the lead's weighted fiber identity. -/
def LifespanClassificationTask : Prop :=
  HistoryAnchorTask →
    ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
      (H : MemoryHistory A n), H.Valid → H.DistinctBirths →
      ∃ S : LifespanAssignment P n,
        H.toResiduePath.lifespanValid S ∧
        ∀ (i : Fin <| n + 1) (g : P.BigGroup),
          H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
          H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g

end

/-! The finite one-prime lifespan sum, including the absent and orphan cases. -/

section
open Erdos821.Blueprint.Graph

def SpanSumTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (g : P.BigGroup) (p : P.Prime g.val),
    baselinePrime F n p.val ≠ 0 →
    (∑ span : PrimeSpan n, Q.spanWeight g p span) =
      (baselinePrime F n p.val)⁻¹ *
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p)

end

/-! Ordered ghost batches have permutation fibers with invariant coefficients. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

theorem zeroBirthBatch_perm {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g)
    (sigma : Equiv.Perm <| Fin b) :
    zeroBirthBatch (fun i => p <| sigma i) = zeroBirthBatch p := by
  exact Multiset.coe_eq_coe.mpr <| sigma.ofFn_comp_perm fun i => (⟨p i, 0⟩ : P.Particle g)

section
variable {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
  (sigma : (g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val))

def reorderGhostChoice : GhostChoice s t :=
  ⟨c.1, c.2.1, fun g i => c.2.2 g <| sigma g i⟩

theorem reorderGhostChoice_valid :
    ghostChoiceValid (reorderGhostChoice c sigma) ↔ ghostChoiceValid c := by
  unfold ghostChoiceValid reorderGhostChoice
  simp only [zeroBirthBatch_perm]

end

theorem reorderGhostChoice_weight (F : FixedData) (n : ℕ) (rho : ℝ)
    (i : Fin <| n + 1) {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (sigma : (g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val)) :
    ghostChoiceWeight F n rho i (reorderGhostChoice c sigma) =
      ghostChoiceWeight F n rho i c := by
  unfold ghostChoiceWeight reorderGhostChoice
  apply Finset.prod_congr rfl
  intro g _
  congr 1
  exact Equiv.prod_comp (sigma g) fun h => tiltedMu F P n g.val <| c.2.2 g h

theorem reorderGhostChoice_injective {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hp : ∀ g, Function.Injective <| c.2.2 g) :
    Function.Injective <| reorderGhostChoice c := by
  intro sigma tau he
  have hbatch : (fun g i => c.2.2 g <| sigma g i) =
      (fun g i => c.2.2 g <| tau g i) := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj he).2).2
  funext g
  apply Equiv.ext
  intro i
  exact hp g <| congrFun (congrFun hbatch g) i

end

/-! A prime lifespan creates exactly one original birth in the inverse history. -/

open Erdos821.Blueprint.Graph

def SpanBirthTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    Q.Valid → ∀ hS : Q.lifespanValid S,
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ y : P.SmallResidues, Q.reconstructedHistory S hS y |>.DistinctBirths

end Erdos821.S2Core

namespace Erdos821.S2Core.MemoryHistory

/-! Full histories retain all ghost-batch orderings with the same weight. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}
variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

abbrev BatchOrders := (i : Fin <| n + 1) →
  (g : P.BigGroup) → Equiv.Perm (Fin (H.ghost i |>.2.1 g).val)

def reorderBatches (sigma : H.BatchOrders) : MemoryHistory A n where
  before := H.before
  after := H.after
  ghost := fun i => reorderGhostChoice (H.ghost i) <| sigma i
  edge := H.edge

theorem reorderBatches_valid (sigma : H.BatchOrders) :
    (H.reorderBatches sigma).Valid ↔ H.Valid := by
  simp only [Valid, reorderBatches, reorderGhostChoice_valid]

theorem reorderBatches_weight (rho theta : ℝ) (sigma : H.BatchOrders) :
    (H.reorderBatches sigma).Weight rho theta = H.Weight rho theta := by
  simp only [Weight, reorderBatches, reorderGhostChoice_weight]

section
variable (sigma : H.BatchOrders)

theorem reorderBatches_birthValues :
    (H.reorderBatches sigma).birthValues = H.birthValues := by
  have hg (i : Fin <| n + 1) :
      (H.reorderBatches sigma).ghostBirthValues i = H.ghostBirthValues i := by
    dsimp only [ghostBirthValues, reorderBatches, reorderGhostChoice]
    apply Finset.sum_congr rfl
    intro g _
    exact Equiv.sum_comp (sigma i g) fun h => ({(H.ghost i |>.2.2 g h).val} : Multiset ℕ)
  unfold birthValues
  rw [Finset.sum_congr rfl fun i _ => hg i]
  rfl

theorem reorderBatches_distinct :
    (H.reorderBatches sigma).DistinctBirths ↔ H.DistinctBirths := by
  unfold DistinctBirths
  rw [H.reorderBatches_birthValues]

theorem reorderBatches_projection :
    (H.reorderBatches sigma).toResiduePath = H.toResiduePath := rfl

end

theorem reorderBatches_injective
    (hp : ∀ i g, Function.Injective <| H.ghost i |>.2.2 g) :
    Function.Injective H.reorderBatches := by
  intro sigma tau he
  let pack (K : MemoryHistory A n) :
      Σ b : Fin (n + 1) → P.MemoryState (J + F.ell),
        Σ a : Fin (n + 1) → P.MemoryState (J + F.ell),
          (i : Fin <| n + 1) → GhostChoice (b i) (a i) :=
    ⟨K.before, K.after, K.ghost⟩
  have ha := eq_of_heq (Sigma.mk.inj_iff.mp <| congrArg pack he).2
  have hg := eq_of_heq (Sigma.mk.inj_iff.mp ha).2
  funext i
  apply reorderGhostChoice_injective (H.ghost i) <| hp i
  exact congrFun hg i

theorem batchOrders_card :
    Fintype.card H.BatchOrders =
      ∏ i : Fin (n + 1), ∏ g : P.BigGroup, (H.ghost i |>.2.1 g).val.factorial := by
  simp [BatchOrders, Fintype.card_pi, Fintype.card_perm]

theorem reorderBatches_weight_sum (rho theta : ℝ) :
    (∑ sigma : H.BatchOrders, (H.reorderBatches sigma).Weight rho theta) =
      ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        (H.ghost i |>.2.1 g).val.factorial : ℕ) : ℂ) * H.Weight rho theta := by
  simp only [H.reorderBatches_weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    H.batchOrders_card]

end Erdos821.S2Core.MemoryHistory

namespace Erdos821.S2Core

/-! Surjectivity of the lifespan construction, retaining ordered ghost fibers. -/

open Erdos821.Blueprint.Graph

def HistoryReconstructionTask : Prop :=
  LifespanClassificationTask → HistoryAnchorTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (H : MemoryHistory A n),
    0 < n → H.Valid → H.DistinctBirths →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∃ S : LifespanAssignment P n, ∃ hS : H.toResiduePath.lifespanValid S,
      H.toResiduePath.SmallCompatible (H.before 0).1 ∧
      ∃ sigma : (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).BatchOrders,
        H = (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).reorderBatches sigma

end Erdos821.S2Core
