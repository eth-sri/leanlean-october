module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepLib

/-!
# Lemma 3.6 (WP-H), preprocessing part 4: walk keys in natural arithmetic

The zipper of the preprocessing works with walk positions `⟨w, hc⟩` of the chain model and needs
three tests on their keys, all decided here by natural arithmetic on `w`, `hc` and the chain
constants:

* `vaIdx C w`: the index in `C.P` of the walk vertex `w` (`6 ≤ w ≤ 2 m + 6`, `walk_vtx`);
* `nz C w hc`: the height code normalised to `0` when the parameter is `0` (`param_eq_zero_iff`);
  two keys are equal iff the walk edges and the normalised codes are (`key_eq_iff`);
* `inTest`: the key lies in the open halves `InI` of the tour range (`inI_iff`);
* `mirPos`: the mirrored walk position, whose key is `mk (key x)` (`mir_key`).
-/

namespace Chazelle.Core

@[expose] public section

open Chazelle.Chain (sideE)

namespace OracleQ

/-! ## Residues of small multiples -/

variable {x M w hc w2 hc2 : ℕ}

theorem mod_lt_two (hx : x < 2 * M) :
    (x < M ∧ x % M = x) ∨ (M ≤ x ∧ x % M = x - M) := by
  rcases Nat.lt_or_ge x M with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨h, ?_⟩
    rwd [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt]

theorem mod_le_two (_hM : 0 < M) (hx : x ≤ 2 * M) :
    (x < M ∧ x % M = x) ∨ (M ≤ x ∧ x < 2 * M ∧ x % M = x - M) ∨ (x = 2 * M ∧ x % M = 0) := by
  rcases Nat.lt_or_ge x (2 * M) with h | h
  · rcases mod_lt_two h with h' | h'
    all_goals omega
  · have : x = 2 * M := by omega
    subst this
    exact Or.inr (Or.inr ⟨rfl, by rw [Nat.mul_mod_left]⟩)

variable (C : Chain)

/-! ## The walk vertices -/

/-- The index in `C.P` of the walk vertex `w`, for `6 ≤ w ≤ 2 m + 6`. -/
noncomputable def vaIdx (w : ℕ) : ℕ := (C.s + sideE C.m (tj C (w - 6))) % C.P.n

theorem vaIdx_lt (w : ℕ) : vaIdx C w < C.P.n := Nat.mod_lt _ C.n_pos

section
variable (h6 : 6 ≤ w)
include h6

/-- **The walk vertex `w`** is the vertex `vaIdx w` of `C.P`. -/
theorem walk_vtx (h7 : w ≤ 2 * C.m + 6) :
    C.model.W.vtx w = C.P.vtx (vaIdx C w) := by
  obtain_i_4
  show_sideWalk
  rwd [C.sideWalk_vtx_tour]
  grind [Chain.vertex, Chain.sideIdx, tj, Chain.sideTour, Chain.edgeIdx, vaIdx]

theorem walk_next (h7 : w < 2 * C.m + 6) :
    C.model.W.vtx ((w + 1) % C.model.W.n) = C.P.vtx (vaIdx C (w + 1)) := by
  rwd [walk_n, Nat.mod_eq_of_lt]
  grind [walk_vtx]

/-- Consecutive walk vertices of the tour are distinct vertices of `C.P`. -/
theorem vaIdx_succ_ne :
    vaIdx C w ≠ vaIdx C (w + 1) := by
  have hm := C.one_le
  have hmn := C.m_lt
  have hS := C.sideS_lt C.sideBeta
  unfold vaIdx tj
  rw [show w + 1 - 6 = (w - 6) + 1 by omega]
  set S := C.sideS C.sideBeta
  set i := w - 6
  obtain ⟨k, k', hk, hk', hkk⟩ : ∃ k k', sideE C.m ((S + i) % (2 * C.m)) = k ∧
      sideE C.m ((S + (i + 1)) % (2 * C.m)) = k' ∧ (k' = k + 1 ∨ k = k' + 1) := by
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [show (S + (i + 1)) % (2 * C.m) = ((S + i) % (2 * C.m) + 1) % (2 * C.m) by
        grind]
    have hX : (S + i) % (2 * C.m) < 2 * C.m := auto Nat.mod_lt
    generalize (S + i) % (2 * C.m) = X at hX ⊢
    rcases Nat.lt_or_ge (X + 1) (2 * C.m) with h | h
    · rw [Nat.mod_eq_of_lt h]; grind
    · rw [show X + 1 = 2 * C.m by omega, Nat.mod_self]; grind
  rw [hk, hk']
  have hkm : k ≤ C.m := by grind
  have hkm' : k' ≤ C.m := by grind
  intro h
  rcases hkk with rfl | rfl
  · have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [show C.s + (k + 1) - (C.s + k) = 1 by omega, Nat.one_mod_eq_zero_iff] at this; omega
  · have := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [show C.s + (k' + 1) - (C.s + k') = 1 by omega, Nat.one_mod_eq_zero_iff] at this; omega

end

section
variable (hD : C.P.DistinctHeights) (h6 : 6 ≤ w) (h7 : w ≤ 2 * C.m + 6)
include hD h6 h7

/-- The walk edges `6 … 2 m + 6` are not horizontal. -/
theorem walk_nonhoriz :
    (C.model.W.vtx w).2 ≠ (C.model.W.vtx ((w + 1) % C.model.W.n)).2 := by
  rcases Nat.lt_or_ge w (2 * C.m + 6) with h | h
  · rw [walk_vtx C h6 h7, walk_next C h6 h]
    exact hD _ _ (vaIdx_lt C w) (vaIdx_lt C (w + 1)) (vaIdx_succ_ne C h6)
  · have hw : w = 2 * C.m + 6 := by omega
    subst hw
    show ((C.sideWalk C.sideBeta).vtx (2 * C.m + 6)).2 ≠
      ((C.sideWalk C.sideBeta).vtx ((2 * C.m + 6 + 1) % (C.sideWalk C.sideBeta).n)).2
    rw [C.sideWalk_vtx_wrap, C.sideWalk_vtx_tour _ le_rfl, C.sideTour_two_m]
    exact (C.top_snd_lt_radius).ne

/-! ## Parameters and keys -/

/-- The height code, normalised to `0` at the start vertex of the walk edge. -/
noncomputable def nz (w hc : ℕ) : ℕ := if hc = 0 ∨ hc = vaIdx C w + 1 then 0 else hc

theorem param_of_ne
    (h : ℕ) : C.model.param C.P ⟨w, h + 1⟩ =
      ((C.P.vtx h).2 - (C.model.W.vtx w).2) /
        ((C.model.W.vtx ((w + 1) % C.model.W.n)).2 - (C.model.W.vtx w).2) := by
  grind [Model.wa, Model.wb, Model.param]

/-- **The parameter is zero iff the normalised code is.** -/
theorem param_eq_zero_iff
    (hh : hc ≤ C.P.n) :
    C.model.param C.P ⟨w, hc⟩ = 0 ↔ nz C w hc = 0 := by
  unfold nz
  rcases hc with _ | h
  · simp [Model.param]
  · rw [show ((if h + 1 = 0 ∨ h + 1 = vaIdx C w + 1 then 0 else h + 1) = 0) ↔
        h = vaIdx C w by
        grind, param_of_ne C hD h6 h7, walk_vtx C h6 h7]
    have hne := walk_nonhoriz C hD h6 h7
    rw [walk_vtx C h6 h7] at hne
    rw [div_eq_zero_iff, sub_eq_zero, auto or_iff_left]
    constructor
    · intro e
      by_contra hne'
      exact auto hD _ _ _ (vaIdx_lt C w)
    grind

end

theorem key_eq_param (w hc : ℕ) :
    C.model.key C.P ⟨w, hc⟩ = w + C.model.param C.P ⟨w, hc⟩ := rfl

theorem floor_eq {t t2 : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (ht2 : 0 ≤ t2) (ht21 : t2 < 1)
    (h : w2 + t2 = w + t) : w2 = w ∧ t2 = t := by
  have a' : w2 < w + 1 := by exact_mod_cast (show (w2 : ℝ) < w + 1 by linarith)
  have b' : w < w2 + 1 := by exact_mod_cast (show (w : ℝ) < w2 + 1 by linarith)
  grind

theorem nz_of_ne (h : nz C w hc ≠ 0) : nz C w hc = hc := by
  grind [nz]

/-- **Equal keys**: for `6 ≤ w ≤ 2 m + 6`, a proper position has the key of `⟨w, hc⟩` iff it lies
on the walk edge `w` with the same normalised height code. -/
theorem key_eq_iff (hD : C.P.DistinctHeights) (h6 : 6 ≤ w)
    (h7 : w ≤ 2 * C.m + 6) (hh : hc ≤ C.P.n) (hh2 : hc2 ≤ C.P.n)
    (hp : 0 ≤ C.model.param C.P ⟨w, hc⟩ ∧ C.model.param C.P ⟨w, hc⟩ < 1)
    (hp2 : 0 ≤ C.model.param C.P ⟨w2, hc2⟩ ∧ C.model.param C.P ⟨w2, hc2⟩ < 1) :
    C.model.key C.P ⟨w2, hc2⟩ = C.model.key C.P ⟨w, hc⟩ ↔
      w2 = w ∧ nz C w hc2 = nz C w hc := by
  rw [key_eq_param, key_eq_param]
  constructor
  · intro h
    obtain ⟨rfl, ht⟩ := floor_eq hp.1 hp.2 hp2.1 hp2.2 h
    refine ⟨rfl, ?_⟩
    by_cases h0 : C.model.param C.P ⟨w2, hc⟩ = 0
    · grind [param_eq_zero_iff]
    · have n1 : nz C w2 hc ≠ 0 := fun e => h0 ((param_eq_zero_iff C hD h6 h7 hh).2 e)
      have n2 : nz C w2 hc2 ≠ 0 := fun e => (show C.model.param C.P ⟨w2, hc2⟩ ≠ 0 by grind) ((auto param_eq_zero_iff C).2 e)
      rw [nz_of_ne C n1, nz_of_ne C n2]
      have hc0 : hc ≠ 0 := fun e => by
        grind [nz]
      have hc20 : hc2 ≠ 0 := fun e => by
        grind [nz]
      obtain ⟨h1, rfl⟩ : ∃ h1, hc = h1 + 1 := ⟨hc - 1, by omega⟩
      obtain ⟨h2, rfl⟩ : ∃ h2, hc2 = h2 + 1 := ⟨hc2 - 1, by omega⟩
      rw [param_of_ne C hD h6 h7, param_of_ne C hD h6 h7] at ht
      have hne := walk_nonhoriz C hD h6 h7
      rw [auto div_left_inj', sub_left_inj] at ht
      by_contra hne'
      exact auto hD h2 h1
  grind [nz_of_ne, param_eq_zero_iff]

/-- The key of a vertex position `⟨X, 0⟩`. -/
theorem key_zero (X : ℕ) : C.model.key C.P ⟨X, 0⟩ = X := by
  simp [Model.key, Model.param]

/-! ## The mirror -/

/-- The mirrored walk edge of a vertex position. -/
noncomputable def mirW0 (w : ℕ) : ℕ :=
  (if w ≤ 6 + rT C then 12 + rT C else 12 + rT C + 2 * C.m) - w

/-- The mirrored walk edge of an inner position. -/
noncomputable def mirW1 (w : ℕ) : ℕ :=
  (if w < 6 + rT C then 11 + rT C else 11 + rT C + 2 * C.m) - w

/-- **The mirrored walk position.** -/
noncomputable def mirPos (w hc : ℕ) : WPos :=
  if nz C w hc = 0 then ⟨mirW0 C w, 0⟩ else ⟨mirW1 C w, hc⟩

theorem rT_def : (rT C) + 6 = κT C := by unfold κT; ring

/-- **The tour reversal**: the mirrored walk edge runs along the same chain edge backwards. -/
theorem rev_idx (h6 : 6 ≤ w) (h7 : w < 2 * C.m + 6) :
    vaIdx C (mirW1 C w) = vaIdx C (w + 1) ∧ vaIdx C (mirW1 C w + 1) = vaIdx C w := by
  have hm := C.one_le
  have hS := C.sideS_lt C.sideBeta
  have hR := rT_lt C
  unfold vaIdx tj
  set S := C.sideS C.sideBeta
  set R := rT C
  set M := 2 * C.m with hM
  have hRdef : R = (4 * C.m - 2 * S) % M := rfl
  set i := w - 6 with hi
  have hiM : i < M := by omega
  -- the mirrored tour index
  obtain ⟨i', hi', hi'M⟩ : ∃ i', mirW1 C w - 6 = i' ∧ (i' = (if i < R then R - 1 - i else R + M - 1 - i)) := by
    grind [mirW1]
  rw [show mirW1 C w + 1 - 6 = i' + 1 by
      grind [mirW1], hi', show w + 1 - 6 = i + 1 by omega]
  -- the residues
  have hX := auto mod_lt_two (x := S + i) (M := M)
  have hY := auto mod_lt_two (x := S + i') (M := M)
  have hR4 := auto mod_le_two (x := 4 * C.m - 2 * S) (M := M)
  obtain ⟨X, hXd⟩ : ∃ X, (S + i) % M = X := by grind
  obtain ⟨Y, hYd⟩ : ∃ Y, (S + i') % M = Y := by grind
  have hXM : X < M := by omega
  rw [hYd, hXd, show (S + (i + 1)) % M = (X + 1) % M by
      rw [← Nat.add_assoc, Nat.add_mod, hXd, Nat.mod_eq_of_lt (show 1 < M by omega)], show (S + (i' + 1)) % M = (Y + 1) % M by
      rw [← Nat.add_assoc, Nat.add_mod, hYd, Nat.mod_eq_of_lt (show 1 < M by omega)], show Y = M - 1 - X by
      grind]
  have sym : ∀ j, j ≤ M → sideE C.m (M - j) = sideE C.m j := by
    grind
  constructor
  · rcases Nat.lt_or_ge (X + 1) M with h | h
    · rw [Nat.mod_eq_of_lt h, show M - 1 - X = M - (X + 1) by omega, sym _ h.le]
    · rw [show X + 1 = M by omega, Nat.mod_self, show M - 1 - X = 0 by omega]
  · rcases Nat.eq_zero_or_pos X with h | h
    · rw [h, show M - 1 - 0 + 1 = M by omega, Nat.mod_self]
    · rw [show M - 1 - X + 1 = M - X by omega, Nat.mod_eq_of_lt (show M - X < M by omega),
        sym _ hXM.le]

section
variable (hD : C.P.DistinctHeights) (h6 : 6 ≤ w) (h7 : w < 2 * C.m + 6) (hh : hc ≤ C.P.n)
  (hp : 0 ≤ C.model.param C.P ⟨w, hc⟩ ∧ C.model.param C.P ⟨w, hc⟩ < 1)
include hD h6 h7 hh hp

/-- **The mirror of a walk position**: a proper position in the tour range whose key is the
mirror `mk` of the key. -/
theorem mir_key :
    C.model.key C.P (mirPos C w hc) = mk C (C.model.key C.P ⟨w, hc⟩) ∧
      0 ≤ C.model.param C.P (mirPos C w hc) ∧
      C.model.param C.P (mirPos C w hc) < 1 ∧ (mirPos C w hc).hgt ≤ C.P.n ∧
      6 ≤ (mirPos C w hc).edge ∧ (mirPos C w hc).edge ≤ 2 * C.m + 6 ∧
      (nz C w hc ≠ 0 → 0 < C.model.param C.P (mirPos C w hc)) := by
  have hR := rT_lt C
  have hT := rT_def C
  unfold mirPos
  split_ifs with h0
  · -- a vertex position
    have hpar := (param_eq_zero_iff C hD h6 h7.le hh).2 h0
    rw [show C.model.key C.P ⟨w, hc⟩ = w by grind [Model.key], key_zero]
    have hm0 : 6 ≤ mirW0 C w ∧ mirW0 C w ≤ 2 * C.m + 6 := by grind [mirW0]
    refine ⟨?_, by simp [Model.param], by simp [Model.param], Nat.zero_le _, hm0.1, hm0.2,
      by omega⟩
    unfold mk mirW0
    by_cases hw : w ≤ 6 + rT C
    · rwd [ite_eq_left hw, ite_eq_left (by rw [← hT]; exact_mod_cast (by omega)), Nat.cast_sub]; grind
    · rwd [ite_eq_right hw, ite_eq_right (by rw [← hT]; push Not; exact_mod_cast (by omega)), Nat.cast_sub]; grind
  · -- an inner position
    have hc0 : hc ≠ 0 := fun e => h0 (by grind [nz])
    obtain ⟨h, rfl⟩ : ∃ h, hc = h + 1 := ⟨hc - 1, by omega⟩
    have hm1 : 6 ≤ mirW1 C w ∧ mirW1 C w < 2 * C.m + 6 := by grind [mirW1]
    obtain ⟨r1, r2⟩ := rev_idx C h6 h7
    have ht := param_of_ne C hD h6 h7.le h
    have ht' := param_of_ne C hD hm1.1 hm1.2.le h
    rw [walk_vtx C h6 h7.le, walk_next C h6 h7] at ht
    rw [walk_vtx C hm1.1 hm1.2.le, walk_next C hm1.1 hm1.2, r1, r2] at ht'
    set a := (C.P.vtx (vaIdx C w)).2
    set b := (C.P.vtx (vaIdx C (w + 1))).2
    have hab : b - a ≠ 0 := by
      have := walk_nonhoriz C hD h6 h7.le
      grind [walk_vtx, walk_next]
    set t := C.model.param C.P ⟨w, h + 1⟩ with htdef
    have hpt : C.model.param C.P ⟨mirW1 C w, h + 1⟩ = 1 - t := by
      grind
    have ht0 : t ≠ 0 := fun e => h0 ((param_eq_zero_iff C hD h6 h7.le hh).1 e)
    have htp : 0 < t := by grind
    refine ⟨?_, by grind, by grind, hh, hm1.1, hm1.2.le,
      by grind⟩
    rw [key_eq_param, key_eq_param, hpt, ← htdef]
    unfold mk mirW1
    by_cases hw : w < 6 + rT C
    · rwd [ite_eq_left hw, ite_eq_left (by
          rw [← hT]
          have : (w : ℝ) + 1 ≤ rT C + 6 := by exact_mod_cast (by omega)
          grind), Nat.cast_sub]; grind
    · rwd [ite_eq_right hw, ite_eq_right (by
          rw [← hT]; push Not
          have : (rT C : ℝ) + 6 ≤ w := by exact_mod_cast (by omega)
          linarith), Nat.cast_sub]; grind

/-- The normalised code of the mirror is its height code. -/
theorem nz_mir :
    nz C (mirPos C w hc).edge (mirPos C w hc).hgt = (mirPos C w hc).hgt := by
  obtain ⟨-, -, -, ph⟩ := auto mir_key C
  grind [mirPos, nz_of_ne, param_eq_zero_iff]

end

/-- The natural test of `InI`. -/
def inTest (C : Chain) (z w : ℕ) : Prop :=
  if z = 0 then (6 < w ∧ w < 6 + rT C) ∨ (6 + rT C < w ∧ w < 2 * C.m + 6)
  else 6 ≤ w ∧ w < 2 * C.m + 6

/-- **The open halves of the tour range in natural arithmetic.** -/
theorem inI_iff (hD : C.P.DistinctHeights) (hw : w < 2 * C.m + 7) (hh : hc ≤ C.P.n)
    (hp : 0 ≤ C.model.param C.P ⟨w, hc⟩ ∧ C.model.param C.P ⟨w, hc⟩ < 1) :
    InI C (C.model.key C.P ⟨w, hc⟩) ↔ inTest C (nz C w hc) w := by
  have hR := rT_lt C
  rw [key_eq_param]
  unfold InI inTest
  rw [← rT_def C]
  set t := C.model.param C.P ⟨w, hc⟩
  by_cases hin : 6 ≤ w ∧ w < 2 * C.m + 6
  · by_cases h0 : nz C w hc = 0
    · rw [ite_eq_left h0, show t = 0 from (param_eq_zero_iff C hD hin.1 hin.2.le hh).2 h0, add_zero]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · left; constructor <;> [exact_mod_cast a; (exact_mod_cast (show w < rT C + 6 by exact_mod_cast b) |>.trans_le (by omega))]
        · right; constructor
          · have : rT C + 6 < w := by exact_mod_cast a
            omega
          omega
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · left; refine ⟨by exact_mod_cast a, ?_⟩
          exact_mod_cast (by omega)
        · right; refine ⟨?_, by exact_mod_cast b⟩
          exact_mod_cast (by omega)
    · have ht0 : t ≠ 0 := fun e => h0 ((param_eq_zero_iff C hD hin.1 hin.2.le hh).1 e)
      have htp : 0 < t := by grind
      rw [ite_eq_right h0]
      simp only [hin, and_self, iff_true]
      have h6 : (6 : ℝ) ≤ w := by exact_mod_cast hin.1
      have h7 : (w : ℝ) + 1 ≤ 2 * C.m + 6 := by exact_mod_cast (by omega)
      rcases Nat.lt_or_ge w (rT C + 6) with h | h
      · left; refine ⟨by linarith, ?_⟩
        have : (w : ℝ) + 1 ≤ rT C + 6 := by exact_mod_cast (by omega)
        grind
      · right; refine ⟨?_, by grind⟩
        have : (rT C : ℝ) + 6 ≤ w := by exact_mod_cast h
        linarith
  · simp only [show ¬ ((if nz C w hc = 0 then (6 < w ∧ w < 6 + rT C) ∨
        (6 + rT C < w ∧ w < 2 * C.m + 6) else 6 ≤ w ∧ w < 2 * C.m + 6)) by
        grind, iff_false]
    rcases Nat.lt_or_ge w 6 with h | h
    · have : (w : ℝ) + 1 ≤ 6 := by exact_mod_cast (by omega)
      grind
    · have : (2 * C.m + 6 : ℝ) = w := by rw [show w = 2 * C.m + 6 by omega]; grind
      have hRl : (rT C : ℝ) + 1 ≤ 2 * C.m := by exact_mod_cast hR
      grind
