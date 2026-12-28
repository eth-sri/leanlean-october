module

public import Erdos821.P3Edge.ColFinite
public import Erdos821.P3Edge.RowSummable

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma col_kernel_set_finite (A : Model F P J m) {n } (rho theta) (i)
    (t : P.MemoryState (J + F.ell)) :
    Set.Finite {s | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} := (show Set.Finite {s : P.MemoryState (J + F.ell) | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} by
        classical
        let bound : (g : P.BigGroup) → ℕ := fun g => (t.2.2 g).card + (J + F.ell)
        have hlabels : Set.Finite (Set.univ : Set (P.Labels (J + F.ell))) := Set.finite_univ
        exact (Set.finite_univ.prod (hlabels.prod (Set.Finite.pi (fun g => (show ∀ g : P.BigGroup, Set.Finite {z : P.Memory (g : P.Group) | z.card ≤ bound g} by
            intro g
            classical
            -- Work with subtype
            let S : Set (Multiset (P.Particle (g : P.Group))) := {z | z.card ≤ bound g }
            suffices h : Finite S by exact h
            -- Inject counts into finite pi type
            let F := (a : (P.Particle (g : P.Group))) → Fin (bound g + 1)
            have hFinF : Finite F := inferInstance
            let f : S → F := fun z a =>
              ⟨z.val.count a, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card a z.val) z.property)⟩
            have hfinj : Function.Injective f := by
              intro ⟨z1, h1⟩ ⟨z2, h2⟩ heq
              have heqz : z1 = z2 := by
                ext a
                exact (show ∀ a : (P.Particle (g : P.Group)), z1.count a = z2.count a by
                    intro a
                    have h : f ⟨z1, h1⟩ a = f ⟨z2, h2⟩ a := by rw [heq]
                    grind) a
              grind
            exact Finite.of_injective f hfinj) g)))).subset (by
            intro s hs
            obtain ⟨c, hc⟩ := hs
            simp only [Set.mem_prod, Set.mem_univ, Set.mem_pi, Set.mem_ofPred_eq, true_and] at ⊢
            intro g _
            have hb := show (s.2.2 g).card ≤ (t.2.2 g).card + (J + F.ell) by
                have hcard := rawEdgeValid_memory_card A (A.pattern c.2.2.1) (edgeForward i)
                  c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 (by simpa [edgeChoiceValid] using hc.1) g
                rw [show ((permuteActive c.2.1 t).2.2 g).card = (t.2.2 g).card from rfl, show ((permuteActive c.1 s).2.2 g).card = (s.2.2 g).card from rfl] at hcard
                have hb : (c.2.2.2.2.2.1 g).card ≤ J + F.ell := by
                  calc _ ≤ _ := Finset.card_le_univ _
                    _ = _ := Fintype.card_fin _
                omega
            omega)).subset (by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [absKernel_eq] at hs
        by_contra hnone
        push Not at hnone
        exact (show (∑ c : EdgeChoice A s, if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) ≠ 0 by grind) (by simp [show ∀ c : EdgeChoice A s, (if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 by grind]))
