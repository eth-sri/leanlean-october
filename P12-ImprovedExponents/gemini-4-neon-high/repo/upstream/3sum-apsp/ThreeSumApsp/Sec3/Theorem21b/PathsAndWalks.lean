module

public import PaperStatements

public section

namespace ThreeSumApsp

open EndStatement (Path)

variable {n : ℕ} {w : Fin n → Fin n → Option ℤ}

@[expose] def toTop : Option ℤ → WithTop ℤ
  | some z => (z : WithTop ℤ)
  | none => ⊤

private theorem exists_walk_of_path {i j : Fin n} {d : ℤ} (h : Path w i j d) :
    ∃ rest : List (Fin n), walkEnd i rest = j ∧
      walkWeight (fun a b => toTop (w a b)) i rest = (d : WithTop ℤ) := by
  induction h with
  | nil i => exact ⟨[], rfl, rfl⟩
  | @cons i j k d e hd _ ih =>
    obtain ⟨rest, hend, hw⟩ := ih
    exact ⟨j :: rest, hend, by rw [walkWeight, hw, hd]; rfl⟩

private theorem path_of_walk : ∀ (rest : List (Fin n)) (i : Fin n) (d : ℤ),
    walkWeight (fun a b => toTop (w a b)) i rest = (d : WithTop ℤ) → Path w i (walkEnd i rest) d
  | [], i, d, h => by
    rw [walkWeight] at h
    obtain rfl : d = 0 := by exact_mod_cast h.symm
    exact .nil i
  | k :: rest, i, d, h => by
    rw [walkWeight] at h
    cases hk : w i k with
    | none => simp [hk, toTop] at h
    | some a =>
      cases hr : walkWeight (fun a b => toTop (w a b)) k rest with
      | top => simp [hr] at h
      | coe b =>
        rw [hk, hr] at h
        obtain rfl : d = a + b := by
          have : ((a + b : ℤ) : WithTop ℤ) = d := h
          exact_mod_cast this.symm
        exact .cons hk (path_of_walk rest k b hr)

theorem noNegativeCycle_toTop (hneg : ∀ i d, Path w i i d → 0 ≤ d) :
    NoNegativeCycle fun i j => toTop (w i j) := fun i rest hend => by
  cases hw : walkWeight (fun a b => toTop (w a b)) i rest with
  | top => exact le_top
  | coe z =>
    have hp := path_of_walk rest i z hw; rw [hend] at hp
    exact_mod_cast hneg i z hp

theorem reachable_or_not {dist : Fin n → Fin n → WithTop ℤ}
    (hdist : IsDistanceMatrix (fun i j => toTop (w i j)) dist) {i j : Fin n}
    {flag d : ℤ} (htop : dist i j = ⊤ → flag = 0)
    (hfin : ∀ z : ℤ, dist i j = (z : WithTop ℤ) → flag = 1 ∧ d = z) :
    (flag = 1 ∧ Path w i j d ∧ ∀ e, Path w i j e → d ≤ e) ∨ (flag = 0 ∧ ∀ e, ¬ Path w i j e) := by
  cases hd : dist i j with
  | top =>
    refine .inr ⟨htop hd, fun e hp => ?_⟩
    have := (hdist i j).2 (exists_walk_of_path hp)
    rw [hd] at this; exact absurd this (by simp)
  | coe z =>
    obtain ⟨hflag, rfl⟩ := hfin z hd
    obtain ⟨rest, hend, hw⟩ := (hdist i j).1
    have hp := path_of_walk rest i d (hd ▸ hw); rw [hend] at hp
    refine .inl ⟨hflag, hp, fun e he => ?_⟩
    have := (hdist i j).2 (exists_walk_of_path he)
    rw [hd] at this; exact_mod_cast this

theorem output_apsp (x : EndStatement.APSP.Instance n) (out : ℕ → ℤ)
    (h : ∀ i j : Fin n,
      (out (2 * (i.val * n + j.val)) = 1 ∧ Path x.1 i j (out (2 * (i.val * n + j.val) + 1)) ∧
          ∀ e, Path x.1 i j e → out (2 * (i.val * n + j.val) + 1) ≤ e) ∨
        (out (2 * (i.val * n + j.val)) = 0 ∧ ∀ e, ¬ Path x.1 i j e)) :
    EndStatement.APSP.output x out := h

end ThreeSumApsp
