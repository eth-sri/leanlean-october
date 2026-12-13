module

public import PaperStatements

public section

namespace ThreeSumApsp

namespace Theorem21

private theorem walkEnd_append {n : ℕ} (i : Fin n) (p q : List (Fin n)) :
    walkEnd i (p ++ q) = walkEnd (walkEnd i p) q := by
  induction p generalizing i with
  | nil => rfl
  | cons j p ih => exact ih j

private theorem walkWeight_append {R : Type} [AddCommGroup R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) (i : Fin n) (p q : List (Fin n)) :
    walkWeight w i (p ++ q) = walkWeight w i p + walkWeight w (walkEnd i p) q := by
  induction p generalizing i with
  | nil => simp [walkWeight, walkEnd]
  | cons j p ih => simp [walkWeight, walkEnd, ih, add_assoc]

private theorem exists_walk_of_entry {R : Type} [AddCommGroup R] [LinearOrder R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) (t : ℕ) (i j : Fin n) :
    ∃ rest : List (Fin n), walkEnd i rest = j ∧ rest.length ≤ 2 ^ t ∧
      walkWeight w i rest = minPlusSquares w t i j := by
  induction t generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; exact ⟨[], rfl, by simp, by simp [walkWeight, minPlusSquares, weightMatrix]⟩
    · exact ⟨[j], rfl, by simp, by simp [walkWeight, minPlusSquares, weightMatrix, hij]⟩
  | succ t ih =>
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨i, Finset.mem_univ i⟩
      fun k => minPlusSquares w t i k + minPlusSquares w t k j
    obtain ⟨p, hpe, hpl, hpw⟩ := ih i k
    obtain ⟨q, hqe, hql, hqw⟩ := ih k j
    exact ⟨p ++ q, by rw [walkEnd_append, hpe, hqe], by rw [List.length_append, pow_succ]; omega,
      by rw [walkWeight_append, hpe, hpw, hqw]; exact hk.symm⟩

private theorem exists_short_walk {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} (w : Fin n → Fin n → WithTop R) (hw : NoNegativeCycle w) (i : Fin n)
    (rest : List (Fin n)) :
    ∃ rest' : List (Fin n), walkEnd i rest' = walkEnd i rest ∧ rest'.length < n ∧
      rest'.length ≤ rest.length ∧ walkWeight w i rest' ≤ walkWeight w i rest := by
  induction hlen : rest.length using Nat.strong_induction_on generalizing rest with
  | _ len ih =>
    rcases lt_or_ge rest.length n with hshort | hlong
    · exact ⟨rest, rfl, hshort, hlen.le, le_rfl⟩
    · obtain ⟨a, b, hab, hb, hrep⟩ : ∃ a b : ℕ, a < b ∧ b ≤ rest.length ∧
          walkEnd i (rest.take a) = walkEnd i (rest.take b) := by
        obtain ⟨a, b, hne, hrep⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin (rest.length + 1) => walkEnd i (rest.take k)) (by simp; omega)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact ⟨a, b, hlt, by omega, hrep⟩
        · exact ⟨b, a, hlt, by omega, hrep.symm⟩
      have htake : rest.take b = rest.take a ++ (rest.drop a).take (b - a) := by
        rw [← List.take_add, Nat.add_sub_cancel' hab.le]
      set p := rest.take a; set c := (rest.drop a).take (b - a); set q := rest.drop b
      have hsplit : rest = p ++ c ++ q := by rw [← htake, List.take_append_drop]
      have hclosed : walkEnd (walkEnd i p) c = walkEnd i p := by
        rw [← walkEnd_append, ← htake, hrep]
      have hend : walkEnd i (p ++ q) = walkEnd i rest := by
        rw [hsplit]; simp only [walkEnd_append, hclosed]
      have hweight : walkWeight w i (p ++ q) ≤ walkWeight w i rest := by
        rw [hsplit]; simp only [walkWeight_append, walkEnd_append, hclosed]
        gcongr; exact le_add_of_nonneg_right (hw _ _ hclosed)
      have hless : (p ++ q).length < len := by
        have hc : 0 < c.length := by simp [c]; omega
        rw [hsplit] at hlen; simp only [List.length_append] at hlen ⊢; omega
      obtain ⟨rest', hend', hlt, hle, hweight'⟩ := ih _ hless (p ++ q) rfl
      exact ⟨rest', hend'.trans hend, hlt, by omega, hweight'.trans hweight⟩

private theorem entry_le_walkWeight {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (w : Fin n → Fin n → WithTop R) (hw : NoNegativeCycle w)
    (t : ℕ) (i : Fin n) (rest : List (Fin n)) (hlen : rest.length ≤ 2 ^ t) :
    minPlusSquares w t i (walkEnd i rest) ≤ walkWeight w i rest := by
  induction t generalizing i rest with
  | zero =>
    match rest, hlen with
    | [], _ => simp [walkWeight, walkEnd, minPlusSquares, weightMatrix]
    | [j], _ =>
      by_cases hij : i = j
      · subst hij; simpa [walkEnd, minPlusSquares, weightMatrix] using hw i [i] rfl
      · simp [walkWeight, walkEnd, minPlusSquares, weightMatrix, hij]
    | _ :: _ :: _, h => simp at h
  | succ t ih =>
    set p := rest.take (2 ^ t); set q := rest.drop (2 ^ t)
    have hsplit : rest = p ++ q := (List.take_append_drop _ _).symm
    rw [hsplit, walkEnd_append, walkWeight_append]
    exact (Finset.inf_le (f := fun k =>
        minPlusSquares w t i k + minPlusSquares w t k (walkEnd (walkEnd i p) q))
        (Finset.mem_univ _)).trans
      (add_le_add (ih i p (List.length_take_le _ _))
        (ih _ q (by simp [q]; rw [pow_succ] at hlen; omega)))

end Theorem21

theorem theorem_21b_repeated_squaring {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (w : Fin n → Fin n → WithTop R) (hw : NoNegativeCycle w) :
    IsDistanceMatrix w (minPlusSquares w (Nat.clog 2 n)) := fun i j =>
  ⟨by obtain ⟨rest, hend, -, hw⟩ := Theorem21.exists_walk_of_entry w (Nat.clog 2 n) i j
      exact ⟨rest, hend, hw⟩,
   fun _ ⟨rest, h1, h2⟩ => by
    subst h1; subst h2
    obtain ⟨rest', hend, hlt, -, hle⟩ := Theorem21.exists_short_walk w hw i rest
    rw [← hend]
    exact (Theorem21.entry_le_walkWeight w hw _ i rest'
      (hlt.le.trans (Nat.le_pow_clog (by norm_num) n))).trans hle⟩

theorem theorem_21b_entries_bounded {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (w : Fin n → Fin n → WithTop R) (hw : NoNegativeCycle w) (U : R)
    (hU : 0 ≤ U) (hwU : EdgeWeightsBoundedBy w U) (t : ℕ) (i j : Fin n) (x : R)
    (hx : minPlusSquares w t i j = (x : WithTop R)) : |x| ≤ n • U := by
  have habs : ∀ (rest : List (Fin n)) (i : Fin n) (x : R),
      walkWeight w i rest = (x : WithTop R) → |x| ≤ rest.length • U := by
    intro rest; induction rest with
    | nil =>
      intro _ x hx
      obtain rfl : x = 0 := (WithTop.coe_injective (hx : ((0 : R) : WithTop R) = x)).symm
      simp
    | cons j rest ih =>
      intro i x hx
      obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp hx
      rw [← hab, List.length_cons, succ_nsmul']
      exact (abs_add_le a b).trans (add_le_add (hwU i j a ha.symm) (ih j b hb.symm))
  obtain ⟨rest, hend, hlen, hweight⟩ := Theorem21.exists_walk_of_entry w t i j
  obtain ⟨rest', hend', hlt, hlen', hle⟩ := Theorem21.exists_short_walk w hw i rest
  have hge := Theorem21.entry_le_walkWeight w hw t i rest' (hlen'.trans hlen)
  rw [hend', hend, hx] at hge
  exact (habs rest' i x (le_antisymm (hle.trans (hweight.trans hx).le) hge)).trans
    (nsmul_le_nsmul_left hU hlt.le)

end ThreeSumApsp
