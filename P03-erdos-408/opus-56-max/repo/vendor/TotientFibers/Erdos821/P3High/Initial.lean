module

public import Erdos821.P3High.GhostRelabel

/-! The initial boundary with prescribed initial big labels: each prescribed slot replaces
its total tilted mass by a point mass. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding permuteActive

open Erdos821.S2Core Erdos821.P3Lowrank

attribute [local instance] bmsFintype

variable {F : FixedData} {P : PrimeGroups}

variable (F : FixedData) (J n : ℕ)

/-- Initial boundary term: empty memory and absolute mass. -/
def initTerm (z)  :=
  if ∀ g, z.2.2 g = 0 then |P.memoryMass F J n z| else 0

variable (B : ℕ) (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p) (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
include hμ hmass1

theorem init_single
    (Q : P.MemoryState (J + F.ell) → Prop) (x : P.BigGroup × Fin (J + F.ell))
    (hQ : ∀ p z, Q (relabelState x.1 x.2 p z) ↔ Q z) (vx) :
    ∑ z : BoundedMemoryState P (J + F.ell) B,
        (if Q z.val ∧ (z.val.2.1 x.1.val x.2).val = vx then initTerm F J n z.val else 0) ≤
      muHat F P n x.1 vx * ∑ z : BoundedMemoryState P (J + F.ell) B,
        if Q z.val then initTerm F J n z.val else 0 := by
  rcases x with ⟨g, h⟩
  have hf0 : ∀ z : BoundedMemoryState P (J + F.ell) B, 0 ≤ initTerm F J n z.val :=
    fun z => by
        unfold initTerm
        positivity
  have hR0 : 0 ≤ ∑ z : BoundedMemoryState P (J + F.ell) B,
      if Q z.val then initTerm F J n z.val else 0 :=
    Finset.sum_nonneg fun z _ => by
      grind
  have hRHS0 := mul_nonneg (muHat_nonneg F P n hμ g vx) hR0
  by_cases hvx : vx ∈ P.primes g.val
  swap
  · have hz : ∀ z : BoundedMemoryState P (J + F.ell) B,
        ¬ (Q z.val ∧ (z.val.2.1 g.val h).val = vx) := by
      grind
    rwa [Finset.sum_eq_zero fun z _ => ite_eq_right (hz z)]
  let α : P.Prime g.val := ⟨vx, hvx⟩
  have hmu : muHat F P n g vx = tiltedMu F P n g.val α := muHat_of_mem F P n g α
  let T := Finset.univ.filter (fun z : BoundedMemoryState P (J + F.ell) B =>
    Q z.val ∧ z.val.2.1 g.val h = α)
  let S := Finset.univ.filter (fun z : BoundedMemoryState P (J + F.ell) B => Q z.val)
  have hLHS : ∑ z : BoundedMemoryState P (J + F.ell) B,
      (if Q z.val ∧ (z.val.2.1 g.val h).val = vx then initTerm F J n z.val else 0) =
      ∑ z ∈ T, initTerm F J n z.val := by
    rw [Finset.sum_filter]
    grind
  have hS : ∑ z : BoundedMemoryState P (J + F.ell) B,
      (if Q z.val then initTerm F J n z.val else 0) = ∑ z ∈ S, initTerm F J n z.val :=
    (Finset.sum_filter _ _).symm
  have key := relabel_sum_le (fun z => initTerm F J n z.val)
    T S Finset.univ (fun z p => relabelB g h p z) (tiltedMu F P n g.val)
    (tiltedMu F P n g.val α) 1
    (fun z _ => hf0 z) (fun z _ => hf0 z) (hμ _ _).le one_pos (hmass1 g)
    (by
      intro z hz p _
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, (hQ p z.val).mpr hz.2.1⟩)
    (by
      intro z1 hz1 p1 _ z2 hz2 p2 _ he
      have he' : relabelState g h p1 z1.val = relabelState g h p2 z2.val :=
        congrArg Subtype.val he
      refine ⟨?_, by
          have h3 := congrArg (fun z => z.2.1 g.val h) he'
          change relabelLabels z1.val.2.1 g h p1 g.val h =
            relabelLabels z2.val.2.1 g h p2 g.val h at h3
          rwa [relabelLabels_self, relabelLabels_self] at h3⟩
      apply Subtype.ext
      have h1 : z1.val.2.1 g.val h = α := by grind
      have h2 : z2.val.2.1 g.val h = α := by grind
      calc z1.val = relabelState g h α (relabelState g h p1 z1.val) := by
            rw [relabelState_relabel, ← h1, relabelState_eq_self]
        _ = relabelState g h α (relabelState g h p2 z2.val) := by grind
        _ = z2.val := by rw [relabelState_relabel, ← h2, relabelState_eq_self])
    (by
      intro z hz p _
      change initTerm F J n z.val * tiltedMu F P n g.val p =
        initTerm F J n (relabelState g h p z.val) * tiltedMu F P n g.val α
      unfold initTerm
      by_cases hem : ∀ g', z.val.2.2 g' = 0
      · rw [ite_eq_left hem, ite_eq_left (show ∀ g', (relabelState g h p z.val).2.2 g' = 0 from hem)]
        have hM := congrArg abs (show P.memoryMass F J n (relabelState g h p z.val) * tiltedMu F P n g.val (z.val.2.1 g.val h) = P.memoryMass F J n z.val * tiltedMu F P n g.val p by
            have hiff : P.smallPhysical (relabelState g h p z.val).1 (relabelState g h p z.val).2.1 ↔
                P.smallPhysical z.val.1 z.val.2.1 := show P.smallPhysical z.val.1 (relabelLabels z.val.2.1 g h p) ↔ P.smallPhysical z.val.1 z.val.2.1 by
                    unfold PrimeGroups.smallPhysical
                    apply forall_congr'
                    intro g'
                    rw [relabelLabels_ne_group z.val.2.1 g h p g'.val (by grind)]
            unfold PrimeGroups.memoryMass
            split_ifs with h1 h2 h2
            · simp only [relabelState]
              have key := by
                  let f : P.BigGroup × Fin (J + F.ell) → ℝ := fun x => tiltedMu F P n x.1.val (z.val.2.1 x.1.val x.2)
                  have key := prod_update_mul f (g, h) (tiltedMu F P n g.val p)
                  rwa [← show (fun x => tiltedMu F P n x.1.val (relabelLabels z.val.2.1 g h p x.1.val x.2)) = Function.update f (g, h) (tiltedMu F P n g.val p) by
                      funext x
                      by_cases hx : x = (g, h)
                      · subst hx
                        simp only [Function.update_self, relabelLabels_self]
                      · rw [Function.update_of_ne hx]
                        rcases x with ⟨g', i⟩
                        rw [relabelLabels_of_ne z.val.2.1 g h p g' i hx], Fintype.prod_prod_type, Fintype.prod_prod_type] at key
              grind
            · grind
            · grind
            simp)
        rw [abs_mul, abs_mul, abs_of_pos (hμ _ _), abs_of_pos (hμ _ _), show z.val.2.1 g.val h = α by grind] at hM
        exact hM.symm
      · have hem' : ¬ ∀ g', (relabelState g h p z.val).2.2 g' = 0 := hem
        grind)
  grind

theorem init_slots
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    ∀ Sl : Finset (P.BigGroup × Fin (J + F.ell)),
    ∑ z : BoundedMemoryState P (J + F.ell) B,
        (if ∀ x ∈ Sl, (z.val.2.1 x.1.val x.2).val = vals x then initTerm F J n z.val else 0) ≤
      (∏ x ∈ Sl, muHat F P n x.1 (vals x)) *
        ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      rw [Finset.sum_congr rfl (fun z _ => (show ∀ z : BoundedMemoryState P (J + F.ell) B, (if ∀ x ∈ insert y S, (z.val.2.1 x.1.val x.2).val = vals x then initTerm F J n z.val else 0) = if (∀ x ∈ S, (z.val.2.1 x.1.val x.2).val = vals x) ∧ (z.val.2.1 y.1.val y.2).val = vals y then initTerm F J n z.val else 0 by grind) z)]
      have hstep := init_single F J n B hμ hmass1
        (fun z => ∀ x ∈ S, (z.2.1 x.1.val x.2).val = vals x) y (by
            intro p z
            have hx : ∀ x ∈ S, ((relabelState y.1 y.2 p z).2.1 x.1.val x.2).val = vals x ↔
                (z.2.1 x.1.val x.2).val = vals x := by
              intro x hxS
              change (relabelLabels z.2.1 y.1 y.2 p x.1.val x.2).val = vals x ↔ _
              rw [relabelLabels_of_ne _ y.1 y.2 p x.1 x.2 (by grind)]
            grind) (vals y)
      calc _ ≤ _ := by
            convert hstep
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left ih (muHat_nonneg F P n hμ _ _)
        _ = _ := by grind
