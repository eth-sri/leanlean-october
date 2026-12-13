module

public import ThreeSumApsp.Lang.Lib.Seg
public import ThreeSumApsp.Lang.Tactics

@[expose] public section

namespace Light.Sec3

variable {lim : Limits} {P : Program} {d : ℕ}

def szList (p J : ℕ) : List ℤ := (List.range (J + 1)).map fun i : ℕ => ((4 ^ i * p : ℕ) : ℤ)

@[simp] theorem length_szList (p J : ℕ) : (szList p J).length = J + 1 := by simp [szList]

def szTableBody : Stmt :=
  .set 3 (k 0) ;; .set 4 (v 1) ;; .store (v 0) (v 4) ;;
  .while (v 3 <' v 2) (.set 4 (k 4 *' v 4) ;; .set 3 (v 3 +' k 1) ;; .store (v 0 +' v 3) (v 4))

def tSzTable (J : ℕ) : ℕ := 17 * J + 11

theorem szTable_meets {μ : ℕ → ℤ} {q dst p J : ℕ} (hP : P[q]? = some szTableBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) (hdst : dst + (J + 1) ≤ lim.space)
    (hp : ((4 ^ J * p : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [dst, p, J] μ (tSzTable J) fun _ μ' =>
      Seg μ' dst (szList p J) ∧ SameOutside μ μ' dst (J + 1) := by
  refine .of_body hP ?_
  have hfits : ∀ j ≤ J, ((4 ^ j * p : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by norm_num) hj)) hp
  unfold tSzTable; light_set (0 : ℕ); light_set p; light_store dst p
  exact Ends.whileBlock (fun j σ => ∃ μ', σ = ⟨frame [dst, p, J, j, (4 ^ j * p : ℕ)], μ'⟩ ∧
      Seg μ' dst (szList p j) ∧ SameOutside μ μ' dst (J + 1)) J
    ⟨Function.update μ dst p, by simp, by simpa [szList] using (Seg.nil (μ := μ) (a := dst)).snoc p,
      SameOutside.refl.update ⟨by omega, by omega⟩ _⟩
    (fun j _ hj ⟨μ', hσ, seg, rest⟩ => by
      subst hσ
      have hnext := hfits (j + 1) hj; have hfour : 4 ^ (j + 1) * p = 4 * (4 ^ j * p) := by ring
      have haddr : ((dst : ℤ) + ((j : ℤ) + 1)).toNat = dst + (szList p j).length := by rw [length_szList]; omega
      exact ⟨by light_side, by light_side, by rw [hfour] at hnext; generalize 4 ^ j * p = q at hnext; light_side,
        Function.update μ' (dst + (szList p j).length) ((4 ^ (j + 1) * p : ℕ) : ℤ),
        by rw [hfour]; simp [update_frame_setLocal, haddr],
        (by simp [szList, List.range_succ] : szList p (j + 1) = szList p j ++ [((4 ^ (j + 1) * p : ℕ) : ℤ)]) ▸ seg.snoc _,
        rest.update ⟨by omega, by rw [length_szList]; omega⟩ _⟩)
    (fun _ ⟨_, hσ, seg, rest⟩ => by subst hσ; exact ⟨by light_side, by light_side, seg, rest⟩)

end Light.Sec3
