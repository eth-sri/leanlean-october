module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepStar

/-!
# Lemma 3.6 (WP-H), preprocessing part 8: the raw zipper pairs

The zipper pairs the preprocessing generates, as a list `zipRaw` of normalised pairs: for every
arc, the arc just before the mirror of its start (`zipSk`) and the arc just after the mirror of
its end (`zipEk`), and five special pairs at the top of the tour (`zipSp`).  Every raw pair is a
chord of the outer page (`zipRaw_sound`), and every pair of arcs meeting at a point of the chain
that is not a spine edge is raw (`zipRaw_complete`).
-/

namespace Chazelle.Core

@[expose] public section

open Chazelle.Chain (sideInArc)

namespace OracleQ

variable {a b A p q : ℕ} {c : ℕ × ℕ} {y : ℝ}

variable (C : Chain) (Q : Polygon) (N : NF)

/-- The normalised pair of two spine positions, if it is not a spine edge or a loop. -/
def normP (a b : ℕ) : Option (ℕ × ℕ) :=
  if min a b + 2 ≤ max a b then some (min a b, max a b) else none

theorem normP_comm (a b : ℕ) : normP a b = normP b a := by
  grind [normP]

theorem normP_some (h : normP a b = some c) :
    c.1 + 2 ≤ c.2 ∧ ((c.1 = a ∧ c.2 = b) ∨ (c.1 = b ∧ c.2 = a)) := by
  unfold normP at h
  grind

theorem normP_of_lt (h : a + 2 ≤ b) : normP a b = some (a, b) := by
  grind [normP]

theorem normP_none_of_le_one (hA : A ≤ 1) (ha : a < max A 1) (hb : b < max A 1) :
    normP a b = none := by
  grind [normP]

open Classical in
/-- The arc containing the keys just before `y`. -/
noncomputable def befArc (y : ℝ) : ℕ :=
  if h : ∃ q, q < N.arcs.length ∧ Before C Q N q y then h.choose else 0

open Classical in
/-- The arc containing the keys just after `y`. -/
noncomputable def aftArc (y : ℝ) : ℕ :=
  if h : ∃ q, q < N.arcs.length ∧ After C Q N q y then h.choose else 0

/-- Some arc contains `y` in its interior. -/
def InArc (y : ℝ) : Prop :=
  ∃ q, q < N.arcs.length ∧
    sideInArc (sk C.model Q N q) (ek C.model Q N q) y

open Classical in
/-- The arc containing `y` in its interior. -/
noncomputable def inArcIdx (y : ℝ) : ℕ := if h : InArc C Q N y then h.choose else 0

theorem befArc_spec (h : ∃ q, q < N.arcs.length ∧ Before C Q N q y) :
    befArc C Q N y < N.arcs.length ∧ Before C Q N (befArc C Q N y) y := by
  unfold befArc; rw [dite_eq_left h]; grind

theorem aftArc_spec (h : ∃ q, q < N.arcs.length ∧ After C Q N q y) :
    aftArc C Q N y < N.arcs.length ∧ After C Q N (aftArc C Q N y) y := by
  unfold aftArc; rw [dite_eq_left h]; grind

theorem inArcIdx_spec (h : InArc C Q N y) :
    inArcIdx C Q N y < N.arcs.length ∧
      sideInArc (sk C.model Q N (inArcIdx C Q N y)) (ek C.model Q N (inArcIdx C Q N y)) y := by
  grind [inArcIdx]

theorem befArc_lt (y : ℝ) : befArc C Q N y < max N.arcs.length 1 := by
  unfold befArc; split_ifs with h
  all_goals omega

theorem aftArc_lt (y : ℝ) : aftArc C Q N y < max N.arcs.length 1 := by
  unfold aftArc; split_ifs with h
  all_goals omega

theorem inArcIdx_lt (y : ℝ) : inArcIdx C Q N y < max N.arcs.length 1 := by
  grind [inArcIdx]

open Classical in
/-- The pair of the start of arc `x`. -/
noncomputable def zipSk (x : ℕ) : Option (ℕ × ℕ) :=
  if InI C (sk C.model Q N x) ∧
      ∃ q, q < N.arcs.length ∧ Before C Q N q (mk C (sk C.model Q N x))
  then normP x (befArc C Q N (mk C (sk C.model Q N x))) else none

open Classical in
/-- The pair of the end of arc `x`. -/
noncomputable def zipEk (x : ℕ) : Option (ℕ × ℕ) :=
  if InI C (ek C.model Q N x) ∧
      ∃ q, q < N.arcs.length ∧ After C Q N q (mk C (ek C.model Q N x))
  then normP (aftArc C Q N (mk C (ek C.model Q N x))) x else none

open Classical in
/-- The special pair after `6` and before `κT`. -/
noncomputable def sp1 : Option (ℕ × ℕ) :=
  if 0 < rT C ∧ (∃ p, p < N.arcs.length ∧ After C Q N p 6) ∧
      (∃ q, q < N.arcs.length ∧ Before C Q N q (κT C))
    then normP (aftArc C Q N 6) (befArc C Q N (κT C)) else none

open Classical in
/-- The special pair after `κT` and before `2 m + 6`. -/
noncomputable def sp2 : Option (ℕ × ℕ) :=
  if (∃ p, p < N.arcs.length ∧ After C Q N p (κT C)) ∧
      (∃ q, q < N.arcs.length ∧ Before C Q N q (2 * C.m + 6))
    then normP (aftArc C Q N (κT C)) (befArc C Q N (2 * C.m + 6)) else none

open Classical in
/-- The top pair at `6` and `κT`. -/
noncomputable def sp3 : Option (ℕ × ℕ) :=
  if 0 < rT C ∧ InArc C Q N 6 ∧ InArc C Q N (κT C)
    then normP (inArcIdx C Q N 6) (inArcIdx C Q N (κT C)) else none

open Classical in
/-- The top pair at `κT` and `2 m + 6`. -/
noncomputable def sp4 : Option (ℕ × ℕ) :=
  if InArc C Q N (κT C) ∧ InArc C Q N (2 * C.m + 6)
    then normP (inArcIdx C Q N (κT C)) (inArcIdx C Q N (2 * C.m + 6)) else none

open Classical in
/-- The top pair at `6` and `2 m + 6`. -/
noncomputable def sp5 : Option (ℕ × ℕ) :=
  if InArc C Q N 6 ∧ InArc C Q N (2 * C.m + 6)
    then normP (inArcIdx C Q N 6) (inArcIdx C Q N (2 * C.m + 6)) else none

/-- The five special pairs at the top of the tour. -/
noncomputable def zipSpO : List (Option (ℕ × ℕ)) :=
  [sp1 C Q N, sp2 C Q N, sp3 C Q N, sp4 C Q N, sp5 C Q N]

/-- The special pairs. -/
noncomputable def zipSp : List (ℕ × ℕ) := (zipSpO C Q N).filterMap id

/-- **The raw zipper pairs.** -/
noncomputable def zipRaw : List (ℕ × ℕ) :=
  OracleR.emitted (zipSk C Q N) N.arcs.length ++ OracleR.emitted (zipEk C Q N) N.arcs.length ++
    zipSp C Q N

variable {C Q N}

/-- The pair of a generating case is a zipper pair, in both orders. -/
theorem pair_of_gen (hN : C.model.IsNF Q N)
    (hne : (N.F C.model Q).Nonempty) (ha : a < N.arcs.length)
    (hb : b < N.arcs.length) (hG : ZipGen C Q N a b) (h : normP a b = some c) :
    c.1 + 2 ≤ c.2 ∧ c.2 < N.arcs.length ∧ ZipRel C Q N c.1 c.2 := by
  obtain ⟨h1⟩ := normP_some h
  have hZ := zipRel_of_gen hN hne ha hb hG
  grind [ZipRel]

set_option hygiene false

local macro "unfold_zipRaw" : tactic => `(tactic| (
    unfold zipRaw zipSp zipSpO at hc
    simp only [List.mem_append, OracleR.mem_emitted, List.mem_filterMap, List.mem_cons,
      List.mem_nil_iff, or_false, id] at hc
    rcases hc with (⟨j, hj, hφ⟩ | ⟨j, hj, hφ⟩) | ⟨o, ho, ho'⟩))

local macro "obtain_e1" : tactic => `(tactic| (
    obtain ⟨e1, e2⟩ := h
    obtain ⟨ha, hA'⟩ := inArcIdx_spec C Q N e1
    obtain ⟨hb, hB⟩ := inArcIdx_spec C Q N e2
    exact pair_of_gen hN hne ha hb (Or.inl (by grind [TopKey])) ho'))

/-- **Every raw pair is a zipper chord**: not a spine edge, in range, and a zipper pair. -/
theorem zipRaw_sound (hN : C.model.IsNF Q N) (hP : C.P.Simple)
    (hc : c ∈ zipRaw C Q N) : c.1 + 2 ≤ c.2 ∧ c.2 < N.arcs.length ∧ ZipRel C Q N c.1 c.2 := by
  by_cases hne : (N.F C.model Q).Nonempty
  swap
  · -- the empty family: at most one arc, so no pair
    exfalso
    have hA := arcs_le_one_of_empty hN (auto Or.inl) (Set.not_nonempty_iff_eq_empty.1 hne)
    unfold_zipRaw
    · unfold zipSk at hφ; split_ifs at hφ
      grind [normP_none_of_le_one, befArc_lt]
    · unfold zipEk at hφ; split_ifs at hφ
      grind [normP_none_of_le_one, aftArc_lt]
    · have n1 := normP_none_of_le_one hA (aftArc_lt C Q N 6) (befArc_lt C Q N (κT C))
      have_n2
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · unfold sp1 at ho'; split_ifs at ho'; simp_all
      · unfold sp2 at ho'; split_ifs at ho'; simp_all
      · unfold sp3 at ho'; grind
      · unfold sp4 at ho'; split_ifs at ho'; simp_all
      · unfold sp5 at ho'; simp_all
  unfold_zipRaw
  · unfold zipSk at hφ; split_ifs at hφ with h
    obtain ⟨hI, hex⟩ := h
    obtain ⟨hb, hB⟩ := befArc_spec C Q N hex
    exact pair_of_gen hN hne hj hb (auto Or.inr) hφ
  · unfold zipEk at hφ; split_ifs at hφ with h
    obtain ⟨hI, hex⟩ := h
    obtain ⟨ha, hA'⟩ := aftArc_spec C Q N hex
    exact pair_of_gen hN hne ha hj (auto Or.inr) hφ
  · have hT6 := κT_ge C
    have hT7 := κT_lt C
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · unfold sp1 at ho'; split_ifs at ho' with h
      obtain ⟨hr, e1, e2⟩ := h
      obtain ⟨ha, hA'⟩ := aftArc_spec C Q N e1
      obtain ⟨hb, hB⟩ := befArc_spec C Q N e2
      have : 6 < κT C := by
        rw [← rT_def C]; have : (0 : ℝ) < rT C := by exact_mod_cast hr
        linarith
      exact pair_of_gen hN hne ha hb (auto Or.inr) ho'
    · unfold sp2 at ho'; split_ifs at ho' with h
      obtain ⟨e1, e2⟩ := h
      obtain ⟨ha, hA'⟩ := aftArc_spec C Q N e1
      obtain ⟨hb, hB⟩ := befArc_spec C Q N e2
      exact pair_of_gen hN hne ha hb (auto Or.inr) ho'
    · unfold sp3 at ho'; split_ifs at ho' with h
      obtain ⟨hr, e1, e2⟩ := h
      obtain ⟨ha, hA'⟩ := inArcIdx_spec C Q N e1
      obtain ⟨hb, hB⟩ := inArcIdx_spec C Q N e2
      exact pair_of_gen hN hne ha hb (Or.inl ⟨6, κT C, Or.inl rfl, Or.inr (Or.inl rfl), by
          rw [← rT_def C]; have : (0 : ℝ) < rT C := by exact_mod_cast hr
          grind,
        hA', hB⟩) ho'
    · unfold sp4 at ho'; split_ifs at ho' with h
      obtain_e1
    · unfold sp5 at ho'; split_ifs at ho' with h
      obtain_e1

theorem mem_zipSp {o : Option (ℕ × ℕ)} (ho : o ∈ zipSpO C Q N) (h : o = some c) :
    c ∈ zipSp C Q N := by
  grind [zipSp]

/-- **Every zipper pair that is not a spine edge is raw.** -/
theorem zipRaw_complete (hN : C.model.IsNF Q N) (hP : C.P.Simple) (hpq : p < q)
    (hq : q < N.arcs.length) (hZ : ZipRel C Q N p q) : q = p + 1 ∨ (p, q) ∈ zipRaw C Q N := by
  by_cases hq1 : q = p + 1
  · omega
  right
  have h2 : p + 2 ≤ q := by omega
  have hp : p < N.arcs.length := by omega
  have hne : (N.F C.model Q).Nonempty := by
    by_contra hF
    have := arcs_le_one_of_empty hN (auto Or.inl) (Set.not_nonempty_iff_eq_empty.1 hF)
    omega
  have hn := normP_of_lt h2
  have hn' : normP q p = some (p, q) := by grind [normP]
  have inIdx : ∀ {r : ℕ} {y : ℝ}, r < N.arcs.length →
      sideInArc (sk C.model Q N r) (ek C.model Q N r) y →
      InArc C Q N y ∧ inArcIdx C Q N y = r := fun {r y} hr h => by
    obtain ⟨a, b⟩ := inArcIdx_spec C Q N ⟨r, hr, h⟩
    exact ⟨⟨r, hr, h⟩, auto interior_unique hN (auto Or.inl)⟩
  have hr0 : ∀ {x : ℝ}, x ≠ κT C → x = 6 → 0 < rT C := fun {x} h1 h2 => by
    subst h2
    by_contra h0
    apply h1; rw [← rT_def C, show rT C = 0 by omega]; norm_num
  unfold zipRaw
  simp only [List.mem_append, OracleR.mem_emitted]
  rcases auto zip_cases hN hP hne hp hq _ hZ with
    ⟨x, y, hx, hy, hxy, h1, h2'⟩ | ⟨hI, hB⟩ | ⟨hI, hA⟩ | ⟨h6, hA, hB⟩ | ⟨hA, hB⟩
  · right
    obtain ⟨ix⟩ := inIdx hp h1
    obtain ⟨iy⟩ := inIdx hq h2'
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · omega
    · exact mem_zipSp (o := sp3 C Q N) (by simp [zipSpO]) (by grind [sp3])
    · exact mem_zipSp (o := sp5 C Q N) (by simp [zipSpO]) (by grind [sp5])
    · exact mem_zipSp (o := sp3 C Q N) (by simp [zipSpO]) (by grind [sp3])
    · omega
    · exact mem_zipSp (o := sp4 C Q N) (by simp [zipSpO]) (by grind [sp4])
    · exact mem_zipSp (o := sp5 C Q N) (by simp [zipSpO]) (by grind [sp5])
    · exact mem_zipSp (o := sp4 C Q N) (by simp [zipSpO]) (by grind [sp4])
    omega
  · left; left
    refine ⟨p, hp, ?_⟩
    obtain ⟨hb, hB'⟩ := befArc_spec C Q N (show ∃ q', q' < N.arcs.length ∧ Before C Q N q' (mk C (sk C.model Q N p)) by grind)
    unfold zipSk
    rw [auto ite_eq_left, before_unique hN hP hne hb hq hB' hB, hn]
  · left; right
    refine ⟨q, hq, ?_⟩
    obtain ⟨ha, hA'⟩ := aftArc_spec C Q N (show ∃ p', p' < N.arcs.length ∧ After C Q N p' (mk C (ek C.model Q N q)) by grind)
    unfold zipEk
    rw [auto ite_eq_left, after_unique hN hP hne ha hp hA' hA, hn]
  · right
    have hr : 0 < rT C := by
      grind
    obtain ⟨ha, hA'⟩ := aftArc_spec C Q N (show ∃ p', p' < N.arcs.length ∧ After C Q N p' 6 by grind)
    obtain ⟨hb, hB'⟩ := befArc_spec C Q N (show ∃ q', q' < N.arcs.length ∧ Before C Q N q' (κT C) by grind)
    exact mem_zipSp (o := sp1 C Q N) (by simp [zipSpO]) (by
      unfold sp1; rw [auto ite_eq_left, after_unique hN hP hne ha hp hA' hA,
        before_unique hN hP hne hb hq hB' hB, hn])
  · right
    obtain ⟨ha, hA'⟩ := aftArc_spec C Q N (show ∃ p', p' < N.arcs.length ∧ After C Q N p' (κT C) by grind)
    obtain ⟨hb, hB'⟩ := befArc_spec C Q N (show ∃ q', q' < N.arcs.length ∧ Before C Q N q' (2 * C.m + 6) by grind)
    exact mem_zipSp (o := sp2 C Q N) (by simp [zipSpO]) (by
      unfold sp2; rw [auto ite_eq_left, after_unique hN hP hne ha hp hA' hA,
        before_unique hN hP hne hb hq hB' hB, hn])
