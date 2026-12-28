module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Ears.Basic
public import Chazelle.Existence.Diagonal

/-!
# Existence of ears

Every simple polygon with at least four vertices has an ear (`exists_ear`).

The route follows the "ears in every chain" argument: for every interior diagonal `(s, L)` of
`P` some vertex strictly inside the chain `s, …, s + L` is the apex of an ear
(`exists_ear_in_arc`).  Strong induction on the number of vertices: if `L = 2` the apex is
`s + 1`; otherwise the arc `A = P.arc s L` has at least four vertices, so it has an interior
diagonal, and the induction hypothesis applied to that diagonal of `A` and to its complement
gives ear apexes of `A` strictly inside the two chains of that diagonal.  Two such apexes are
never adjacent in `A`, so they cannot both be endpoints `0`, `L` of the closing chord, and an
ear of `A` at an apex `k` with `0 < k < L` lifts to an ear of `P` at `s + k`
(`isEar_of_arc`): its chord avoids the boundary of `A` by assumption and the boundary of the
complementary arc because the filled regions of the two arcs meet only on the chord.
-/

namespace Chazelle.Ears

@[expose] public section

open Chazelle.Jordan Chazelle.Existence

variable {s L k N s' L' k₁ k₂ : ℕ}

variable (P : Polygon)

/-- A diagonal `(s, 2)` with its chord inside `P` is an ear at `(s + 1) % n`. -/
theorem isEar_of_diagonal_two (hd : IsDiagonal P s 2)
    (hin : Chazelle.segment (P.vtx (s % P.n)) (P.vtx ((s + 2) % P.n)) ⊆ P.filled) :
    IsEar P ((s + 1) % P.n) := by
  have_hn_3
  refine ⟨?_, ?_⟩
  · rw [prevIdx_succ_mod P hn, isDiagonal_mod_iff]; omega
  · rw [prevIdx_succ_mod P hn, mod_add_one_mod]; omega

section
variable (hP : P.Simple) (hd : IsDiagonal P s L)
  (hin : Chazelle.segment (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) ⊆ P.filled)
include hP hd hin

/-- The filled region of an arc of an interior diagonal lies in the filled region of `P`. -/
theorem filled_arc_subset :
    (P.arc s L).filled ⊆ P.filled := by
  rw [auto filled_eq_union_arcs P s L]; grind

/-- **Lifting an ear from an arc.**  Let `(s, L)` be an interior diagonal of `P` and `A = P.arc s L`.
An ear of `A` at an apex `k` with `0 < k < L` is an ear of `P` at `(s + k) % n`. -/
theorem isEar_of_arc
    (hk0 : 0 < k) (hkL : k < L) (he : IsEar (P.arc s L) k) :
    IsEar P ((s + k) % P.n) := by
  have hLn := hd.2.1
  have hAn := n_arc P s L
  have h4 : 4 ≤ (P.arc s L).n := he.1.2.1
  have hprev : prevIdx (P.arc s L) k = k - 1 := by
    rwd [prevIdx_eq]; grind
  have hch := he.1.2.2
  rwd [hprev, hAn, Nat.mod_eq_of_lt (by omega : k - 1 < L + 1),
    Nat.mod_eq_of_lt (by omega : k - 1 + 2 < L + 1), vtx_arc,
    vtx_arc, ← Nat.add_assoc] at hch
  have hsub := he.2
  rw [show (P.arc s L).vtx (prevIdx (P.arc s L) k) = P.vtx ((s + (k - 1)) % P.n) by
      grind [Polygon.arc, Polygon.vtx], show (P.arc s L).vtx ((k + 1) % (P.arc s L).n) = P.vtx ((s + (k - 1) + 2) % P.n) by
      rwd [hAn, Nat.mod_eq_of_lt, vtx_arc]
      grind] at hsub
  have hkey : IsEar P ((s + (k - 1) + 1) % P.n) := by
    apply isEar_of_diagonal_two
    · refine ⟨le_rfl, by omega, ?_⟩
      intro p hp hp1 hp2 hpB
      rcases auto boundary_subset_arcs P s L _ _ hpB with h | h
      · grind
      · have hpf :=
          filled_arcs_meet_on_chord P s L hP hd hin p (hsub hp) (Jordan.boundary_subset_filled _ h)
        rw [segment_comm] at hpf
        exact (hch p hp hp1 hp2) (chord_subset_boundary_arc P s L hpf)
    grind [filled_arc_subset]
  rw [show s + (k - 1) + 1 = s + k by omega] at hkey
  omega

end

/-- **Two apexes strictly inside opposite chains of a diagonal are never adjacent.**  Index
arithmetic modulo `N = L + 1`: for a diagonal `(s', L')` of a polygon with `N` vertices, and
apexes `s' + k₁` (`0 < k₁ < L'`) and `s' + L' + k₂` (`0 < k₂ < N - L'`), not both apexes lie in
`{0, L}`. -/
theorem apex_not_both_endpoints (hN : N = L + 1)
    (hk₁0 : 0 < k₁) (hk₁ : k₁ < L') (hk₂0 : 0 < k₂) (hk₂ : k₂ < N - L') (hL' : L' + 2 ≤ N) :
    (0 < (s' + k₁) % N ∧ (s' + k₁) % N < L) ∨
      (0 < (s' + (L' + k₂)) % N ∧ (s' + (L' + k₂)) % N < L) := by
  have hN0 : 0 < N := by omega
  have ha₁ : (s' + k₁) % N < N := Nat.mod_lt _ hN0
  have ha₂ : (s' + (L' + k₂)) % N < N := Nat.mod_lt _ hN0
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h₁⟩ := hcon
  have c₁ : (s' + k₁) % N = 0 ∨ (s' + k₁) % N = L := by omega
  have c₂ : (s' + (L' + k₂)) % N = 0 ∨ (s' + (L' + k₂)) % N = L := by omega
  rcases c₁ with c₁ | c₁ <;> rcases c₂ with c₂ | c₂
  · -- equal apexes
    have := auto rot_index_inj (n := N) (s := s') (i := k₁) (j := L' + k₂)
    omega
  · -- `a₁ = 0` is the successor of `a₂ = L`
    have e : (s' + (L' + k₂ + 1)) % N = (s' + k₁) % N := by
      rw [← mod_add_one_mod, c₂, c₁, hN, Nat.mod_self]
    rcases Nat.lt_or_ge (L' + k₂ + 1) N with h | h
    · have := rot_index_inj h (by omega) e
      omega
    · rw [show L' + k₂ + 1 = N by omega, Nat.add_mod_right] at e
      have := rot_index_inj (j := k₁) hN0 (by omega)
        (by omega)
      omega
  · -- `a₂ = 0` is the successor of `a₁ = L`
    have := auto rot_index_inj (n := N) (i := k₁ + 1) (j := L' + k₂) _ _ (by rw [← mod_add_one_mod, c₁, c₂, hN, Nat.mod_self])
    omega
  · -- equal apexes
    have := auto rot_index_inj (n := N) (s := s') (i := k₁) (j := L' + k₂)
    omega

/-- **Ears in every chain** (auxiliary form, for the strong induction on the number of
vertices).  For every interior diagonal `(s, L)` of a simple polygon with `m` vertices, some
vertex strictly inside the chain `s, …, s + L` is the apex of an ear. -/
theorem exists_ear_in_arc_aux (m : ℕ) : ∀ Q : Polygon, Q.n = m → Q.Simple → ∀ s L : ℕ,
    IsDiagonal Q s L → Chazelle.segment (Q.vtx (s % Q.n)) (Q.vtx ((s + L) % Q.n)) ⊆ Q.filled →
    ∃ k, 0 < k ∧ k < L ∧ IsEar Q ((s + k) % Q.n) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Q hQm hQ s L hd hin
  rcases eq_or_lt_of_le hd.1 with hL2 | hL3
  · -- `L = 2`: the apex is `s + 1`
    subst hL2
    exact ⟨1, one_pos, one_lt_two, isEar_of_diagonal_two Q hd hin⟩
  · -- `L ≥ 3`: cut the arc along a diagonal
    set A := Q.arc s L with hAdef
    have hA : A.Simple := simple_arc Q s L hQ hd
    have hAn : A.n = L + 1 := n_arc Q s L
    have hAm : A.n < m := by have := hd.2.1; omega
    obtain ⟨s', L', hd', hin'⟩ := exists_diagonal hA (by omega)
    obtain ⟨k₁, hk₁0, hk₁, he₁⟩ := ih A.n hAm A rfl hA s' L' hd' hin'
    obtain ⟨k₂, hk₂0, hk₂, he₂⟩ := ih A.n hAm A rfl hA _ _ (isDiagonal_compl A s' L' hd') (by
        rw [Nat.mod_mod, compl_arc_last_index A s' L' (by have := hd'.2.1; omega), segment_comm]; omega)
    rw [compl_arc_index, Nat.add_assoc] at he₂
    rcases apex_not_both_endpoints hAn hk₁0 hk₁ hk₂0 hk₂ hd'.2.1 with ⟨h0, hL⟩ | ⟨h0, hL⟩
    · exact ⟨_, h0, hL, isEar_of_arc Q hQ hd hin h0 hL he₁⟩
    · exact ⟨_, h0, hL, isEar_of_arc Q hQ hd hin h0 hL he₂⟩

/-- **Ears in every chain.**  For every interior diagonal `(s, L)` of a simple polygon `P`,
some vertex `(s + k) % n` with `0 < k < L` (strictly inside the chain `s, …, s + L`) is the
apex of an ear. -/
theorem exists_ear_in_arc (hP : P.Simple) (hd : IsDiagonal P s L)
    (hin : Chazelle.segment (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) ⊆ P.filled) :
    ∃ k, 0 < k ∧ k < L ∧ IsEar P ((s + k) % P.n) :=
  exists_ear_in_arc_aux P.n P rfl hP s L hd hin
