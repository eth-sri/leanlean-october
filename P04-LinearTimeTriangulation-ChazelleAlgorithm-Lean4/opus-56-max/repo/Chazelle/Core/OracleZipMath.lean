module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleQueryMeets

/-!
# Lemma 3.6 (WP-H), part 29: the mirror of the chain in walk keys

The walk keys `κ ∈ [6, 2 m + 6]` are the tour positions of the double boundary of the chain; two
of them have the same point iff they are equal or their sum is `12 - 2 S` modulo `2 m`
(`mirror_sum`, and its converse `same_point_of_sum`).  In walk keys the mirror is two reflections:
of `[6, κT]` and of `[κT, 2 m + 6]` (`mk`), where `κT` is the key of the second visit of the top.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideE sideInArc)
open Chazelle.Geometry (lerp lerp_zero)

namespace OracleQ

variable {i i' p p' q A r j q' : ℕ} {t t' κ κ' x L R c a b y s e : ℝ} {z : ℤ}

variable (C : Chain)

/-- **Tour positions with opposite tour coordinates have the same point.** -/
theorem same_point_of_opp (hi : i < 2 * C.m) (hi' : i' < 2 * C.m)
    (ht : 0 ≤ t) (ht1 : t < 1) (ht' : 0 ≤ t') (ht1' : t' < 1)
    (h : ((tj C i + tj C i' : ℕ)) + t + t' = 2 * C.m ∨
      ((tj C i + tj C i' : ℕ)) + t + t' = 0) :
    (C.sideWalk C.sideBeta).sidePt (i + 6) t = (C.sideWalk C.sideBeta).sidePt (i' + 6) t' := by
  rw [tour_pt C i hi, tour_pt C i' hi']
  have ha := tj_lt C i
  have hb := tj_lt C i'
  set a := tj C i with hadef
  set b := tj C i' with hbdef
  push_cast at h
  -- the fractional parts
  rcases h with h | h
  · rcases (show ∀ z : ℤ, a + b + t + t' = z → t + t' = 0 ∨ t + t' = 1 by
        intro z hz
        have h1 : ((z - a - b : ℤ)) = t + t' := by push_cast; linarith
        have h2 : (z - a - b) < 2 := by
          have : ((z - a - b : ℤ) : ℝ) < 2 := by grind
          exact_mod_cast this
        have h3 : 0 ≤ (z - a - b) := by
          have : 0 ≤ ((z - a - b : ℤ) : ℝ) := by grind
          exact_mod_cast this
        rcases (by omega : (z - a - b) = 0 ∨ (z - a - b) = 1) with e | e
        · left; rw [← h1, e]; simp
        · right; rw [← h1, e]; simp) (2 * C.m) (by push_cast; linarith) with h0 | h1
    · have ht0 : t = 0 := by linarith
      have ht0' : t' = 0 := by linarith
      subst ht0 ht0'
      have hab : a + b = 2 * C.m := by
        have : ((a + b : ℕ)) = ((2 * C.m : ℕ) : ℝ) := by grind
        exact_mod_cast this
      grind [tk]
    · have hab : a + b + 1 = 2 * C.m := by
        have : ((a + b + 1 : ℕ)) = ((2 * C.m : ℕ) : ℝ) := by grind
        exact_mod_cast this
      grind [tk]
  · have ht0 : t = 0 := by
      grind
    have ht0' : t' = 0 := by
      grind
    subst ht0 ht0'
    have hab : a + b = 0 := by
      have : ((a + b : ℕ) : ℝ) = 0 := by grind
      exact_mod_cast this
    grind [tk]

section
variable (hp : p < 2 * C.m + 7)
include hp

/-- A walk position with key in `[6, 2 m + 6]` is a tour position, up to the closing vertex. -/
theorem tour_norm (ht : 0 ≤ t) (ht1 : t < 1)
    (h6 : 6 ≤ p + t) (h7 : p + t ≤ 2 * C.m + 6) :
    ∃ i, ∃ e, i < 2 * C.m ∧ (e = 0 ∨ e = 2 * C.m) ∧ p + t = 6 + i + t + e ∧
      (C.sideWalk C.sideBeta).sidePt p t = (C.sideWalk C.sideBeta).sidePt (i + 6) t := by
  have hm := C.one_le
  have hp6 : 6 ≤ p := by
    have : (5 : ℝ) < p := by linarith
    have : 5 < p := by exact_mod_cast this
    omega
  rcases Nat.lt_or_ge p (2 * C.m + 6) with h | h
  · refine ⟨p - 6, 0, by omega, Or.inl rfl, ?_, by grind⟩
    rw [Nat.cast_sub hp6]; grind
  · have_hp_2
    have ht0 : t = 0 := by grind
    subst ht0
    exact ⟨0, 2 * C.m, by omega, Or.inr rfl, by grind, sidePt_last C⟩

/-- **Keys with sum `12 - 2 S` modulo `2 m` have the same point.** -/
theorem same_point_of_sum (hp' : p' < 2 * C.m + 7)
 (ht : 0 ≤ t) (ht1 : t < 1) (ht' : 0 ≤ t') (ht1' : t' < 1)
    (h6 : 6 ≤ p + t) (h7 : p + t ≤ 2 * C.m + 6)
    (h6' : 6 ≤ p' + t') (h7' : p' + t' ≤ 2 * C.m + 6)
 (hz : (p + t) + (p' + t') = 12 - 2 * C.sideS C.sideBeta + 2 * C.m * z) :
    (C.sideWalk C.sideBeta).sidePt p t = (C.sideWalk C.sideBeta).sidePt p' t' := by
  have hm := C.one_le
  obtain ⟨i, e, hi, he, hk, hpt⟩ := tour_norm C hp ht ht1 h6 h7
  obtain ⟨i', e', hi', he', hk', hpt'⟩ := auto tour_norm C
  rw [hpt, hpt']
  refine same_point_of_opp C hi hi' ht ht1 ht' ht1' ?_
  -- the tour indices
  have e1 := Nat.mod_add_div (C.sideS C.sideBeta + i) (2 * C.m)
  have e2 := Nat.mod_add_div (C.sideS C.sideBeta + i') (2 * C.m)
  set qa := (C.sideS C.sideBeta + i) / (2 * C.m)
  set qb := (C.sideS C.sideBeta + i') / (2 * C.m)
  have e1r : ((tj C i : ℕ) : ℝ) + 2 * C.m * qa = C.sideS C.sideBeta + i := by
    exact_mod_cast e1
  have e2r : ((tj C i' : ℕ) : ℝ) + 2 * C.m * qb = C.sideS C.sideBeta + i' := by
    exact_mod_cast e2
  set A := ((tj C i + tj C i' : ℕ)) + t + t' with hAdef
  have hAz : ∃ w : ℤ, A = 2 * C.m * w := by
    have ee : (e : ℝ) + e' = 2 * C.m * ((if e = 0 then 0 else 1) + (if e' = 0 then 0 else 1)) := by
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
        simp [show 2 * C.m ≠ 0 by omega]; ring
    refine ⟨z - qa - qb - ((if e = 0 then 0 else 1) + (if e' = 0 then 0 else 1)), ?_⟩
    rw [hAdef]; push_cast at ee ⊢
    grind
  obtain ⟨w, hw⟩ := hAz
  have hA4 : A < 4 * C.m := by
    rw [hAdef]; push_cast
    have : ((tj C i : ℕ) : ℝ) + 1 ≤ 2 * C.m := by exact_mod_cast (tj_lt C i)
    have : ((tj C i' : ℕ) : ℝ) + 1 ≤ 2 * C.m := by exact_mod_cast (tj_lt C i')
    linarith
  have hm0 : (0 : ℝ) < C.m := by grind
  have hw0 : 0 ≤ w := by
    by_contra hc; push Not at hc
    have : (w : ℝ) ≤ -1 := by exact_mod_cast (by omega)
    nlinarith
  have hw2 : w < 2 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ≤ w := by exact_mod_cast hc
    nlinarith
  rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl
  all_goals grind

end

/-- The tour index of the second visit of the top. -/
noncomputable def rT : ℕ := (4 * C.m - 2 * C.sideS C.sideBeta) % (2 * C.m)

/-- The key of the second visit of the top. -/
noncomputable def κT : ℝ := 6 + rT C

open Classical in
/-- **The mirror of the chain in walk keys**: the reflections of `[6, κT]` and `[κT, 2 m + 6]`. -/
noncomputable def mk (κ : ℝ) : ℝ := if κ ≤ κT C then 6 + κT C - κ else κT C + 2 * C.m + 6 - κ

theorem rT_lt : rT C < 2 * C.m := Nat.mod_lt _ (by have := C.one_le; omega)

theorem κT_ge : 6 ≤ κT C := by grind [κT]

theorem κT_lt : κT C < 2 * C.m + 6 := by
  unfold κT
  have : ((rT C : ℕ) : ℝ) + 1 ≤ 2 * C.m := by exact_mod_cast rT_lt C
  linarith

section
variable (h6 : 6 ≤ κ) (h7 : κ ≤ 2 * C.m + 6)
include h6 h7

/-- The mirror stays in the tour range, and the sum of a key and its mirror is `12 - 2 S`
modulo `2 m`. -/
theorem mk_facts :
    6 ≤ mk C κ ∧ mk C κ ≤ 2 * C.m + 6 ∧
      ∃ z : ℤ, κ + mk C κ = 12 - 2 * C.sideS C.sideBeta + 2 * C.m * z := by
  have hS := C.sideS_lt C.sideBeta
  have hr := Nat.mod_add_div (4 * C.m - 2 * C.sideS C.sideBeta) (2 * C.m)
  set q := (4 * C.m - 2 * C.sideS C.sideBeta) / (2 * C.m)
  have hrr : ((rT C : ℕ) : ℝ) + 2 * C.m * q = 4 * C.m - 2 * C.sideS C.sideBeta := by
    have : ((rT C + 2 * C.m * q : ℕ)) = ((4 * C.m - 2 * C.sideS C.sideBeta : ℕ) : ℝ) := by
      unfold rT; rw [hr]
    rwd [Nat.cast_sub] at this; grind
  have hT6 := κT_ge C
  have hT7 := κT_lt C
  unfold mk
  split_ifs with h
  · refine ⟨by linarith, by linarith, 2 - q, ?_⟩
    unfold κT at *; push_cast; linarith
  · push Not at h
    refine ⟨by linarith, by linarith, 3 - q, ?_⟩
    unfold κT at *; push_cast; linarith

/-- **Keys of one point**: a key with sum `12 - 2 S` (mod `2 m`) with `κ` is `mk κ`, up to `2 m`. -/
theorem eq_mk_of_sum (h6' : 6 ≤ κ')
    (h7' : κ' ≤ 2 * C.m + 6)
    (hz : κ + κ' = 12 - 2 * C.sideS C.sideBeta + 2 * C.m * z) :
    κ' = mk C κ ∨ κ' + 2 * C.m = mk C κ ∨ κ' = mk C κ + 2 * C.m := by
  obtain ⟨a1, a2, z0, hz0⟩ := mk_facts C h6 h7
  have hm : (0 : ℝ) < C.m := by exact_mod_cast C.one_le
  have hd : κ' - mk C κ = 2 * C.m * ((z - z0 : ℤ)) := by grind
  have h1 : z - z0 < 2 := by exact_mod_cast (show ((z - z0 : ℤ) : ℝ) < 2 by nlinarith)
  have h2 : -2 < z - z0 := by exact_mod_cast (show -2 < ((z - z0 : ℤ) : ℝ) by nlinarith)
  rcases (by omega : z - z0 = 0 ∨ z - z0 = 1 ∨ z - z0 = -1) with e | e | e <;> rw [e] at hd <;>
    grind
  all_goals grind

end

/-! ## The zipper pairs -/

section Zip

variable {C} {Q : Polygon} {N : NF}

/-- The arc at spine position `q` contains the keys just before `y`. -/
def Before (C : Chain) (Q : Polygon) (N : NF) (q : ℕ) (y : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
    sideInArc (sk C.model Q N q) (ek C.model Q N q) (y - ε)

/-- The arc at spine position `q` contains the keys just after `y`. -/
def After (C : Chain) (Q : Polygon) (N : NF) (q : ℕ) (y : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
    sideInArc (sk C.model Q N q) (ek C.model Q N q) (y + ε)

section
variable (hN : C.model.IsNF Q N) (hne : (N.F C.model Q).Nonempty)
include hN hne

/-- The interior of an arc is free of cuts. -/
theorem not_cut_of_int
    (hp : p < N.arcs.length)
    (hx : sideInArc (sk C.model Q N p) (ek C.model Q N p) x) :
    ¬ C.model.IsCut (N.F C.model Q) x :=
  (arc_facts hN hne hp).2.2.2 x hx

/-- **An interval ending at an interior key and free of cuts lies in the arc.** -/
theorem int_of_noCut_left
    (hp : p < N.arcs.length)
    (hκ : sideInArc (sk C.model Q N p) (ek C.model Q N p) κ)
    (hno : ∀ x, L < x → x ≤ κ → ¬ C.model.IsCut (N.F C.model Q) x)
 (h1 : L < x) (h2 : x ≤ κ) :
    sideInArc (sk C.model Q N p) (ek C.model Q N p) x := by
  obtain ⟨hs, he, -⟩ := auto arc_facts
  grind [sideInArc]

/-- **An interval starting at an interior key and free of cuts lies in the arc.** -/
theorem int_of_noCut_right
    (hq : q < N.arcs.length)
    (hκ : sideInArc (sk C.model Q N q) (ek C.model Q N q) κ)
    (hno : ∀ x, κ ≤ x → x < R → ¬ C.model.IsCut (N.F C.model Q) x)
 (h1 : κ ≤ x) (h2 : x < R) :
    sideInArc (sk C.model Q N q) (ek C.model Q N q) x := by
  obtain ⟨hs, he, -⟩ := auto arc_facts
  grind [sideInArc]

/-- A cut just before an interval inside an arc is the start of the arc. -/
theorem start_eq_of
    (hp : p < N.arcs.length) (hc : C.model.IsCut (N.F C.model Q) c)
    (hcκ : c < κ)
    (hin : ∀ x, c < x → x ≤ κ → sideInArc (sk C.model Q N p) (ek C.model Q N p) x) :
    sk C.model Q N p = c := by
  obtain ⟨-, -, -, hfree⟩ := auto arc_facts
  set s := sk C.model Q N p
  set e := ek C.model Q N p
  have hss : ¬ sideInArc s e s := by grind [sideInArc]
  grind [sideInArc]

/-- A cut just after an interval inside an arc is the end of the arc. -/
theorem end_eq_of
    (hq : q < N.arcs.length) (hc : C.model.IsCut (N.F C.model Q) c)
    (hcκ : κ < c)
    (hin : ∀ x, κ ≤ x → x < c → sideInArc (sk C.model Q N q) (ek C.model Q N q) x) :
    ek C.model Q N q = c := by
  obtain ⟨-, -, -, hfree⟩ := auto arc_facts
  set s := sk C.model Q N q
  set e := ek C.model Q N q
  have hee : ¬ sideInArc s e e := by grind [sideInArc]
  grind [sideInArc]

end

section
variable (hN : C.model.IsNF Q N) (hP : C.P.Simple) (hne : (N.F C.model Q).Nonempty)
  (hp : p < N.arcs.length) (hq : q < N.arcs.length)
include hN hP hne hp hq

/-- **The core of the zipper**: two arcs containing `κ` and its reflection `a + b - κ` in the
interval `[a, b]` meet at the ends of `[a, b]`, at the start of the first (its reflection in the
second), or at the end of the second (its reflection in the first). -/
theorem zip_core
    (haκ : a < κ) (hκb : κ < b)
    (hmk : ∀ x, a < x → x < b → mk C x = a + b - x)
    (hκp : sideInArc (sk C.model Q N p) (ek C.model Q N p) κ)
    (hκq : sideInArc (sk C.model Q N q) (ek C.model Q N q) (a + b - κ)) :
    (After C Q N p a ∧ Before C Q N q b) ∨
      (a < sk C.model Q N p ∧ sk C.model Q N p < b ∧
        Before C Q N q (mk C (sk C.model Q N p))) ∨
      (a < ek C.model Q N q ∧ ek C.model Q N q < b ∧
        After C Q N p (mk C (ek C.model Q N q))) := by
  classical
  set F := N.F C.model Q
  have hCu : {x : ℝ | C.model.IsCut F x}.Finite := (walkAx_of_goodModel (auto Or.inl)).finite_cuts hN.1.2.1 hN.1.1
  set Cu := hCu.toFinset
  set Z := insert a ((Cu.filter fun c => a < c ∧ c < κ) ∪
    ((Cu.filter fun c => a < c ∧ c < b ∧ a + b - c < κ).image fun c => a + b - c)) with hZ
  have haZ : a ∈ Z := Finset.mem_insert_self _ _
  set L := auto Z.max' with hL
  have hLa : a ≤ L := Z.le_max' a haZ
  have hLκ := (show ∀ x ∈ Z, x < κ by
      grind) L (Z.max'_mem _)
  have hcutκ : ¬ C.model.IsCut F κ := not_cut_of_int hN hne hp hκp
  have hcutκ' : ¬ C.model.IsCut F (a + b - κ) := not_cut_of_int hN hne hq hκq
  -- no cut after `L`
  have hin1 : ∀ x, L < x → x ≤ κ →
      sideInArc (sk C.model Q N p) (ek C.model Q N p) x :=
    fun x h1 h2 => int_of_noCut_left hN hne hp hκp (by
      intro x h1 h2 hx
      rcases eq_or_lt_of_le h2 with e | e
      · grind
      have : x ∈ Z := by
        rw [hZ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        exact Or.inr (Or.inl ⟨hCu.mem_toFinset.2 hx, by linarith, e⟩)
      have := Z.le_max' x this
      linarith) h1 h2
  have hin2 : ∀ x, a + b - κ ≤ x → x < a + b - L →
      sideInArc (sk C.model Q N q) (ek C.model Q N q) x :=
    fun x h1 h2 => int_of_noCut_right hN hne hq hκq (by
      intro x h1 h2 hx
      rcases eq_or_lt_of_le h1 with e | e
      · grind
      have : a + b - x ∈ Z := by
        rw [hZ, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        refine Or.inr (Or.inr ⟨x, ?_, rfl⟩)
        rw [Finset.mem_filter]
        exact ⟨hCu.mem_toFinset.2 hx, by linarith, by linarith, by linarith⟩
      have := Z.le_max' _ this
      linarith) h1 h2
  -- the origin of `L`
  have hLZ := auto Z.max'_mem
  rw [← hL, hZ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hLZ
  rcases hLZ with hLa' | ⟨hc, h1, h2⟩ | ⟨c, hc, hcL⟩
  · -- the end of the interval
    left
    refine ⟨⟨κ - a, by linarith, by grind⟩,
      ⟨κ - a, by linarith, by grind⟩⟩
  · -- the start of `p`
    right; left
    rw [start_eq_of hN hne hp (hCu.mem_toFinset.1 hc) hLκ hin1]
    refine ⟨h1, by linarith, κ - L, by linarith, fun ε e1 e2 => ?_⟩
    grind
  · -- the end of `q`
    right; right
    rw [Finset.mem_filter] at hc
    obtain ⟨hc, c1, c2, c3⟩ := hc
    have hcL' : c = a + b - L := by linarith
    rw [auto end_eq_of hN hne hq (hCu.mem_toFinset.1 hc) (show a + b - κ < c by linarith)]
    refine ⟨c1, c2, κ - L, by linarith, fun ε e1 e2 => ?_⟩
    grind

/-- The keys of the top. -/
def TopKey (C : Chain) (x : ℝ) : Prop := x = 6 ∨ x = κT C ∨ x = 2 * C.m + 6

/-- The open halves of the tour range. -/
def InI (C : Chain) (x : ℝ) : Prop := (6 < x ∧ x < κT C) ∨ (κT C < x ∧ x < 2 * C.m + 6)

/-- **The generating cases of the zipper pairs.** -/
def ZipGen (C : Chain) (Q : Polygon) (N : NF) (p q : ℕ) : Prop :=
  (∃ x y, TopKey C x ∧ TopKey C y ∧ x ≠ y ∧
    sideInArc (sk C.model Q N p) (ek C.model Q N p) x ∧
    sideInArc (sk C.model Q N q) (ek C.model Q N q) y) ∨
  (InI C (sk C.model Q N p) ∧ Before C Q N q (mk C (sk C.model Q N p))) ∨
  (InI C (ek C.model Q N q) ∧ After C Q N p (mk C (ek C.model Q N q))) ∨
  (6 < κT C ∧ After C Q N p 6 ∧ Before C Q N q (κT C)) ∨
  (After C Q N p (κT C) ∧ Before C Q N q (2 * C.m + 6))

/-- **Every zipper pair is generated.** -/
theorem zip_cases
    (hpq : p ≠ q) (hZ : ZipRel C Q N p q) : ZipGen C Q N p q := by
  obtain ⟨p₁, p₂, t₁, t₂, h1, h2, h3, h4, h5, h6, hx, he, i1, i2⟩ := hZ
  rw [walk_n C] at h1 h2
  obtain ⟨r1, r2⟩ := key_range C h1 h3 h4 hx
  obtain ⟨r1', r2'⟩ := key_range C h2 h5 h6 (he ▸ hx)
  have hkk : p₁ + t₁ ≠ p₂ + t₂ := fun e => hpq (interior_unique hN (Or.inl (by grind)) hne hp hq i1 (e ▸ i2))
  have ms := mirror_sum C hP h1 h2 h3 h4 h5 h6 hx he hkk
  generalize p₁ + t₁ = κ at r1 r2 i1 hkk ms
  generalize p₂ + t₂ = κ' at r1' r2' i2 hkk ms
  have hT6 := κT_ge C
  have hT7 := κT_lt C
  have top : ∀ x y, TopKey C x → TopKey C y → x ≠ y →
      sideInArc (sk C.model Q N p) (ek C.model Q N p) x →
      sideInArc (sk C.model Q N q) (ek C.model Q N q) y → ZipGen C Q N p q :=
    fun x y a b c d e => Or.inl (by grind)
  rcases ms with ⟨z, hz⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  swap
  · exact top κ κ' (Or.inl e1) (Or.inr (by grind)) hkk i1 i2
  swap
  · exact top κ κ' (Or.inr (by grind)) (Or.inl e2) hkk i1 i2
  have hmk6 : mk C 6 = κT C := by grind [mk]
  have hmkT : mk C (κT C) = 6 := by grind [mk]
  have hmkl : mk C (2 * C.m + 6) = κT C := by
    grind [mk]
  rcases eq_mk_of_sum C (by linarith) (by linarith) (by linarith) (by linarith) hz with e | e | e
  swap
  · -- `κ' + 2 m = mk κ`: impossible
    exfalso
    unfold mk at e
    grind
  swap
  · -- `κ' = mk κ + 2 m`: `κ = κT`, `κ' = 2 m + 6`
    unfold mk at e
    split_ifs at e with h
    swap
    · grind
    exact auto top κ κ' (Or.inr (auto Or.inl)) (Or.inr (auto Or.inr))
  -- the mirror
  by_cases h6k : κ = 6
  · exact auto top κ κ' (Or.inl h6k) (Or.inr (by grind))
  by_cases hTk : κ = κT C
  · exact auto top κ κ' (Or.inr (Or.inl hTk)) (Or.inl (by grind))
  by_cases hlk : κ = 2 * C.m + 6
  · exact auto top κ κ' (Or.inr (Or.inr hlk)) (Or.inr (by grind))
  rcases lt_or_gt_of_ne hTk with hlt | hgt
  · -- the first half
    have hmk : ∀ x, 6 < x → x < κT C → mk C x = 6 + κT C - x := fun x a b => by
      grind [mk]
    rcases zip_core hN hP hne hp hq (by grind) hlt hmk i1 (by grind) with ⟨a1⟩ | ⟨a1⟩ | ⟨a1⟩
    all_goals grind [ZipGen, InI]
  · -- the second half
    have hmk : ∀ x, κT C < x → x < 2 * C.m + 6 → mk C x = κT C + (2 * C.m + 6) - x :=
      fun x a b => by grind [mk]
    rcases zip_core hN hP hne hp hq hgt (by grind) hmk i1 (by grind) with ⟨a1⟩ | ⟨a1⟩ | ⟨a1⟩
    all_goals grind [ZipGen, InI]

end

/-- A key of the tour range is the key of a walk position. -/
theorem key_decomp (h6 : 6 ≤ κ) (h7 : κ ≤ 2 * C.m + 6) :
    ∃ p, ∃ t, p < 2 * C.m + 7 ∧ 0 ≤ t ∧ t < 1 ∧ p + t = κ := by
  have h0 : 0 ≤ κ := by linarith
  refine ⟨⌊κ⌋₊, κ - ⌊κ⌋₊, ?_, by linarith [Nat.floor_le h0], by
    linarith [Nat.lt_floor_add_one κ], by ring⟩
  have : ⌊κ⌋₊ ≤ 2 * C.m + 6 := by exact_mod_cast ((Nat.floor_le h0).trans h7)
  omega

/-- The point of a key of the tour range is on the chain. -/
theorem pt_on_chain (hp : p < 2 * C.m + 7) (ht : 0 ≤ t) (ht1 : t < 1)
    (h6 : 6 ≤ p + t) (h7 : p + t ≤ 2 * C.m + 6) :
    (C.sideWalk C.sideBeta).sidePt p t ∈ C.set := by
  obtain ⟨i, e, hi, -, -, hpt⟩ := auto tour_norm C
  rw [hpt, C.sidePt_tour C.sideBeta hi]
  refine ⟨tci C i, tci_lt C i, ?_⟩
  rw [← tour_seg C i]; exact ⟨t, ht, ht1.le, rfl⟩

/-- **A key and its mirror in two arcs make a zipper pair.** -/
theorem zipRel_of_mk (h6 : 6 ≤ κ) (h7 : κ ≤ 2 * C.m + 6)
    (hp : sideInArc (sk C.model Q N p) (ek C.model Q N p) κ)
    (hq : sideInArc (sk C.model Q N q) (ek C.model Q N q) (mk C κ)) :
    ZipRel C Q N p q := by
  obtain ⟨a1, a2, z⟩ := mk_facts C h6 h7
  obtain ⟨p₁⟩ := key_decomp h6 h7
  obtain ⟨p₂⟩ := key_decomp a1 a2
  have hnW := walk_n C
  grind [ZipRel, Chain.model, same_point_of_sum, pt_on_chain]

/-- The top keys have one point: the top. -/
theorem top_keys_same (hx : TopKey C x) (hy : TopKey C y) :
    ∃ p₁ p₂, p₁ < 2 * C.m + 7 ∧ p₂ < 2 * C.m + 7 ∧ p₁ = x ∧ p₂ = y ∧
      (C.sideWalk C.sideBeta).sidePt p₁ 0 = (C.sideWalk C.sideBeta).sidePt p₂ 0 := by
  have hm := C.one_le
  have hr := rT_lt C
  -- the three keys as naturals with the top as point
  have key : ∀ x, TopKey C x → ∃ p : ℕ, p < 2 * C.m + 7 ∧ p = x ∧
      (C.sideWalk C.sideBeta).sidePt p 0 = (C.sideWalk C.sideBeta).sidePt 6 0 := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨6, by omega, by norm_num, rfl⟩
    · refine ⟨6 + rT C, by omega, by grind [κT], ?_⟩
      have hsum := mk_facts C (κT_ge C) (le_of_lt (κT_lt C))
      obtain ⟨-, -, z, hz⟩ := hsum
      rw [show mk C (κT C) = 6 by grind [mk]] at hz
      refine same_point_of_sum C (by omega) (by omega) le_rfl one_pos le_rfl one_pos
        (by grind)
        (by
          have hrR : ((rT C : ℕ) : ℝ) + 1 ≤ 2 * C.m := by exact_mod_cast hr
          grind)
        (by norm_num) (by grind) (z := z) ?_
      push_cast; unfold κT at hz; linarith
    · refine ⟨2 * C.m + 6, by omega, by grind, ?_⟩
      have := sidePt_last C; omega
  obtain ⟨p₁, a1, b1, c1⟩ := key x hx
  obtain ⟨p₂, a2, b2, c2⟩ := key y hy
  exact ⟨p₁, p₂, a1, a2, b1, b2, c1.trans c2.symm⟩

set_option hygiene false

local macro "refine_ek" : tactic => `(tactic| (
    refine ⟨ek C.model Q N r - sk C.model Q N r, by linarith, fun ε e1 e2 => ?_⟩
    grind [sideInArc]))

local macro "obtain_δ_2" : tactic => `(tactic| (
    obtain ⟨δ, hδ, h⟩ := h
    obtain ⟨δ', hδ', h'⟩ := h'
    have e0 : 0 < min δ δ' / 2 := by grind
    exact interior_unique hN (auto Or.inl) hne hq hq' (auto h) (auto h')))

local macro "by_cases_h_2" : tactic => `(tactic| (
    by_cases h : sk C.model Q N r < ek C.model Q N r))

local macro "refine_one_pos" : tactic => `(tactic| (
    refine ⟨1, one_pos, fun ε e1 e2 => ?_⟩))

/-- **Every generated pair is a zipper pair.** -/
theorem zipRel_of_gen (hN : C.model.IsNF Q N)
    (hne : (N.F C.model Q).Nonempty) (hp : p < N.arcs.length)
    (hq : q < N.arcs.length) (hG : ZipGen C Q N p q) : ZipRel C Q N p q := by
  have hT6 := κT_ge C
  have hT7 := κT_lt C
  have hnW := walk_n C
  obtain ⟨-, -, hne_p, -⟩ := arc_facts hN hne hp
  obtain ⟨-, -, hne_q, -⟩ := auto arc_facts
  -- points just after the start / before the end of an arc are inside it
  rcases hG with ⟨x, y, hx, hy, -, i1⟩ | ⟨hI, δ, hδ⟩ | ⟨hI, δ, hδ, hA⟩ |
      ⟨h6T, ⟨δ, hδ, hA⟩, ⟨δ', hδ', hB⟩⟩ | ⟨⟨δ, hδ, hA⟩, ⟨δ', hδ', hB⟩⟩
  · -- the top
    obtain ⟨p₁⟩ := top_keys_same hx hy
    grind [ZipRel, TopKey, Chain.model, pt_on_chain]
  · -- the start of `p`
    obtain ⟨δ', hδ', hAs⟩ := (show ∀ r, r < N.arcs.length → After C Q N r (sk C.model Q N r) by
        intro r hr
        by_cases_h_2
        · refine_ek
        · refine_one_pos
          grind [sideInArc]) p hp
    set s := sk C.model Q N p
    obtain ⟨a, b, h6a, has, hsb, hb, hmk⟩ : ∃ a b : ℝ, 6 ≤ a ∧ a < s ∧ s < b ∧ b ≤ 2 * C.m + 6 ∧
        ∀ x, a < x → x < b → mk C x = a + b - x := by
      grind [InI, mk]
    set ε := min (min δ δ') (b - s) / 2 with hε
    have_hε0_4
    have hε3 : ε < b - s := by grind
    refine zipRel_of_mk (by linarith) (by linarith) (auto hAs ε) ?_
    grind
  · -- the end of `q`
    obtain ⟨δ', hδ'⟩ := (show ∀ r, r < N.arcs.length → Before C Q N r (ek C.model Q N r) by
        intro r hr
        by_cases_h_2
        · refine_ek
        · refine_one_pos
          grind [sideInArc]) q hq
    set e := ek C.model Q N q
    obtain ⟨a, b, h6a, has, hsb, hb, hmk⟩ : ∃ a b : ℝ, 6 ≤ a ∧ a < e ∧ e < b ∧ b ≤ 2 * C.m + 6 ∧
        ∀ x, a < x → x < b → mk C x = a + b - x := by
      grind [InI, mk]
    set ε := min (min δ δ') (e - a) / 2 with hε
    have hε1 : ε < δ := by grind
    have hε3 : ε < e - a := by grind
    have hme := hmk e has hsb
    refine zipRel_of_mk (by grind) (by grind)
      (auto hA ε) ?_
    grind
  · -- the first half from its ends
    set ε := min (min δ δ') (κT C - 6) / 2 with hε
    have_hε0_4
    have hε3 : ε < κT C - 6 := by grind
    refine zipRel_of_mk (by linarith) (by linarith) (auto hA ε) ?_
    grind [mk]
  · -- the second half from its ends
    set ε := min (min δ δ') (2 * C.m + 6 - κT C) / 2 with hε
    have_hε0_4
    have hε3 : ε < 2 * C.m + 6 - κT C := by
      grind
    refine zipRel_of_mk (by linarith) (by linarith) (auto hA ε) ?_
    grind [mk]

theorem succP_predP (hp : p < A) : succP A (predP A p) = p := by
  grind

section
variable (hN : C.model.IsNF Q N)
include hN

/-- Every arc ends where its successor starts. -/
theorem ek_eq_sk_succ (hP : C.P.Simple)
    (hne : (N.F C.model Q).Nonempty) (hp : p < N.arcs.length) :
    ek C.model Q N p = sk C.model Q N (succP N.arcs.length p) := by
  obtain ⟨-, hc, -⟩ := auto arc_facts
  obtain ⟨U, hU, b, hab⟩ := (arcCover C.model Q _ (auto Or.inl) hN.1).2 _ hc
  obtain ⟨j, hj, hjs, -⟩ := auto NFLoc.listed_of_isArc
  obtain ⟨r, hr, hrj⟩ := NFLoc.seq_surj hN hj
  have hsr : sk C.model Q N r = ek C.model Q N p := by
    show C.model.key Q (N.arc (N.seq.getD r 0)).s = _
    grind
  have := end_start_adj hN (auto Or.inl) hne hp hr hsr.symm
  grind

/-- Points just after the start of an arc are inside it. -/
theorem after_start (hne : (N.F C.model Q).Nonempty)
 (hr : r < N.arcs.length) : After C Q N r (sk C.model Q N r) := by
  by_cases_h_2
  · refine_ek
  · refine_one_pos
    grind [sideInArc]

/-- Points just before the end of an arc are inside it. -/
theorem before_end (hne : (N.F C.model Q).Nonempty)
 (hr : r < N.arcs.length) : Before C Q N r (ek C.model Q N r) := by
  by_cases_h_2
  · refine_ek
  · refine_one_pos
    grind [sideInArc]

end

/-- Interior points have their neighbours inside. -/
theorem int_nhd (h : sideInArc s e x) : ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
    sideInArc s e (x - ε) ∧ sideInArc s e (x + ε) := by
  unfold sideInArc at h ⊢
  split_ifs at h ⊢ with hse
  · refine ⟨min (x - s) (e - x), by grind, fun ε e1 e2 => ?_⟩
    have := min_le_left (x - s) (e - x); have := min_le_right (x - s) (e - x)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rcases h with h | h
    · refine ⟨x - s, by linarith, by grind⟩
    · refine ⟨e - x, by linarith, by grind⟩

section
variable (hN : C.model.IsNF Q N) (hP : C.P.Simple) (hne : (N.F C.model Q).Nonempty)
  (hj : j < N.arcs.length)
  (hl1 : ¬ C.model.IsCut (N.F C.model Q) y → sideInArc (sk C.model Q N j) (ek C.model Q N j) y)
  (hl2 : C.model.IsCut (N.F C.model Q) y → sk C.model Q N j = y ∨ ek C.model Q N j = y)
include hN hP hne hj hl1 hl2

open Classical in
/-- **The arc just before a located key.** -/
theorem before_of_loc :
    Before C Q N (if sk C.model Q N j = y then predP N.arcs.length j else j) y := by
  by_cases hc : C.model.IsCut (N.F C.model Q) y
  all_goals grind [int_nhd, succP_predP, before_end, Before, ek_eq_sk_succ]

open Classical in
/-- **The arc just after a located key.** -/
theorem after_of_loc :
    After C Q N (if ek C.model Q N j = y then succP N.arcs.length j else j) y := by
  by_cases hc : C.model.IsCut (N.F C.model Q) y
  · split_ifs with he
    all_goals grind [after_start, ek_eq_sk_succ]
  grind [sideInArc, After, int_nhd]

end

section
variable (hN : C.model.IsNF Q N) (hP : C.P.Simple) (hne : (N.F C.model Q).Nonempty)
  (hq : q < N.arcs.length) (hq' : q' < N.arcs.length)
include hN hP hne hq hq'

theorem before_unique
    (h : Before C Q N q y) (h' : Before C Q N q' y) :
    q = q' := by
  obtain_δ_2

theorem after_unique
    (h : After C Q N q y) (h' : After C Q N q' y) :
    q = q' := by
  obtain_δ_2
