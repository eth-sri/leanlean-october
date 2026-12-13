module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts
public import ThreeSumApsp.Spec.Sec2.Theorem5.Counters

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

def countersRound : Stmt :=
  .store (v 3 +' v 4) (v 5) ;; .store (v 3 +' v 0 +' v 4) (v 6) ;;
  .set 4 (v 4 +' k 1) ;; .set 7 (v 7 +' k 1) ;;
  .ite (v 7 <' v 2) .skip
    (.set 7 (k 0) ;; .set 6 (v 6 +' k 1) ;; .ite (v 6 <' v 1) .skip (.set 6 (k 0) ;; .set 5 (v 5 +' k 1)))

def countersBody : Stmt := .while (v 4 <' v 0) countersRound

theorem counters_entry (std : Std lim) (hP : P[pCounters]? = some countersBody) {c : ℕ} (hc : 44 ≤ c) :
    CountersSpec lim P c := by
  intro N K0 N0 dst μ hsp hK hN0 hw d _
  refine .mono_const (.of_body hP ?_) hc
  light_facts std; push_cast at hw
  refine Ends.whileConst (fun i σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [N, K0, N0, dst, i, (Spec.ctrAt K0 N0 i).band, (Spec.ctrAt K0 N0 i).block, (Spec.ctrAt K0 N0 i).off], μ'⟩ ∧
      (∀ I < i, μ' (dst + I) = (I / (K0 * N0) : ℕ) ∧ μ' (dst + N + I) = (I / N0 % K0 : ℕ)) ∧
      SameOutside μ μ' dst (2 * N)) N countersRound.blockCost
    ⟨μ, by rw [← frame_append_zeros _ 4]; simp [Spec.ctrAt], fun _ hI => absurd hI (by omega), .refl⟩
    (fun i _ hi ⟨μ', hσ, hcells, same⟩ => by
      subst hσ; refine ⟨by light_side, by light_side, ?_⟩
      have hnext := Spec.ctrAt_succ hK hN0 i
      have hstep : (∀ I < i + 1, Function.update (Function.update μ' (dst + i) ((Spec.ctrAt K0 N0 i).band : ℕ)) (dst + N + i) ((Spec.ctrAt K0 N0 i).block : ℕ) (dst + I) = (I / (K0 * N0) : ℕ) ∧
          Function.update (Function.update μ' (dst + i) ((Spec.ctrAt K0 N0 i).band : ℕ)) (dst + N + i) ((Spec.ctrAt K0 N0 i).block : ℕ) (dst + N + I) = (I / N0 % K0 : ℕ)) ∧
          SameOutside μ (Function.update (Function.update μ' (dst + i) ((Spec.ctrAt K0 N0 i).band : ℕ)) (dst + N + i) ((Spec.ctrAt K0 N0 i).block : ℕ)) dst (2 * N) :=
        ⟨fun I hI => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hI with hI | rfl
            · simp only [Function.update_of_ne (show dst + I ≠ dst + N + i by omega), Function.update_of_ne (show dst + I ≠ dst + i by omega),
                Function.update_of_ne (show dst + N + I ≠ dst + N + i by omega), Function.update_of_ne (show dst + N + I ≠ dst + i by omega)]
              exact hcells I hI
            · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]; exact ⟨rfl, rfl⟩,
         (same.update ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩ _⟩
      have hband : (Spec.ctrAt K0 N0 i).band ≤ i := Nat.div_le_self _ _
      have hblock : (Spec.ctrAt K0 N0 i).block < K0 := Nat.mod_lt _ hK
      have hoff : (Spec.ctrAt K0 N0 i).off < N0 := Nat.mod_lt _ hN0
      generalize Spec.ctrAt K0 N0 i = ctr at *; unfold countersRound; rw [Spec.stepCtr] at hnext
      light_store (dst + i) ctr.band; light_store (dst + N + i) ctr.block
      light_set (i + 1 : ℕ); light_set (ctr.off + 1 : ℕ)
      refine Ends.iteLast (fun hc => Ends.skip ⟨_, by rw [hnext, if_pos (by simp at hc; omega)]; rfl, hstep⟩) fun hc => ?_
      light_set 0; light_set (ctr.block + 1 : ℕ)
      exact Ends.iteLast
        (fun hc' => Ends.skip ⟨_, by rw [hnext, if_neg (by simp at hc; omega), if_pos (by simp at hc'; omega)]; rfl, hstep⟩)
        (fun hc' => Ends.setToThen 0 (Ends.setTo ((ctr.band + 1 : ℕ) : ℤ) ⟨_, by rw [hnext, if_neg (by simp at hc; omega), if_neg (by simp at hc'; omega)]; rfl, hstep⟩)))
    (fun _ ⟨_, hσ, hcells, same⟩ => by subst hσ; exact ⟨by light_side, by light_side, hcells, same⟩)
    (by simp [countersRound]; omega)

end Light.Sec2
