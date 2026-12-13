module

public import ThreeSumApsp.Lang.Lib.Seg
public import ThreeSumApsp.Lang.Tactics
public import Mathlib.Data.Int.SuccPred

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

def powList (b L : ℕ) : List ℤ := (List.range L).map fun j => ((b ^ j : ℕ) : ℤ)
@[simp] theorem length_powList (b L : ℕ) : (powList b L).length = L := by simp [powList]
@[simp] theorem getElem_powList {b L j : ℕ} (h : j < (powList b L).length) :
    (powList b L)[j] = ((b ^ j : ℕ) : ℤ) := by simp [powList]

def powTableBody : Stmt :=
  .set 4 (k 1) ;; .for 3 (v 1) (.store (v 0 +' v 3) (v 4) ;; .set 4 (v 4 *' v 2))

def powTableTime (L : ℕ) : ℕ := 17 * L + 8

theorem powTable_ends {μ : ℕ → ℤ} {dst L b : ℕ} (e p : ℤ) (t : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + L ≤ lim.space)
    (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d powTableBody ⟨frame (dst :: L :: b :: e :: p :: t), μ⟩ (powTableTime L) fun σ' =>
      Seg σ'.mem dst (powList b L) ∧ SameOutside μ σ'.mem dst L := by
  have h1 : (1 : ℤ) ≤ lim.word := by simpa using hpow 0 (Nat.zero_le _)
  unfold powTableBody powTableTime; light_set 1
  refine Ends.for (fun j σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (dst :: L :: b :: j :: ((b ^ j : ℕ) : ℤ) :: t), μ'⟩ ∧
      (∀ i < j, μ' (dst + i) = ((b ^ i : ℕ) : ℤ)) ∧ SameOutside μ μ' dst L) L 9
    ⟨μ, by simp [update_frame_setLocal], fun _ hi => absurd hi (by omega), .refl⟩
    ?_ (fun _ _ ⟨_, h, pw, same⟩ => h ▸ ⟨fun i hi => by rw [getElem_powList]; exact pw i (by simpa using hi), same⟩)
    (fun _ _ _ _ ⟨_, h, _⟩ => h ▸ by light_side) (hT := by light_time)
  rintro j _ hj - ⟨μ', rfl, powers, same⟩
  have hfits : (b : ℤ) ^ (j + 1) ≤ lim.word := by exact_mod_cast hpow (j + 1) (by omega)
  have hnonneg : 0 ≤ (b : ℤ) ^ (j + 1) := by positivity
  light_store (dst + j) (b ^ j : ℕ)
  light_set (b ^ (j + 1) : ℕ) using ← pow_succ
  refine ⟨by simp, Function.update μ' (dst + j) (b ^ j : ℕ), by simp [update_frame_setLocal], fun i hi => ?_, by light_keep⟩
  obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
  · rw [Function.update_of_ne (by omega)]; exact powers i hi
  · exact Function.update_self ..

end Light
