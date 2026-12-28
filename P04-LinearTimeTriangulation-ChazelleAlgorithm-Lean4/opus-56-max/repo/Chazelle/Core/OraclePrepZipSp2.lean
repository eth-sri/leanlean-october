module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepZipSp

/-!
# Lemma 3.6 (WP-H), preprocessing part 13: the emission of the special pairs

* `emit1`: append the pair `(110291, 110292)` to the raw arrays when the flag `110290` is set
  (`emit1_exec`);
* `emitG`: normalise the pair `(110299, 110214)`, clear the flag unless the guard `110245` is
  set, append (`emitG_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs OracleQ
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {P Q : Polygon}
  {W R1 R2 c₀ bef aft j s bef6 aft6 j6 s6 befT aftT jT sT bef2 aft2 j2 s2 : ℕ} {c : Config}
  {C : Chain} {N : NF}

/-- **Append one pair** to the raw arrays when the flag is set. -/
def emit1 : Stmt :=
  .ifLtN 110290 120011 .skip
    (block [.addN 110296 110293 110295, .storeN 110296 110291, .addN 110296 110294 110295,
      .storeN 110296 110292, .addN 110295 110295 120011])

section
variable (hw : WordsBounded W c) (h1 : c.nreg 120011 = 1)
include hw h1

theorem emit1_exec
    (hR1 : c.nreg 110293 = R1) (hR2 : c.nreg 110294 = R2)
    (hc : c.nreg 110295 = c₀) (o : Option (ℕ × ℕ)) (hn : o = none → c.nreg 110290 = 0)
    (hs : ∀ z, o = some z → c.nreg 110290 = 1 ∧ c.nreg 110291 = z.1 ∧ c.nreg 110292 = z.2)
    (hR12 : R1 + c₀ + 1 ≤ R2) (hRW : R2 + c₀ + 1 ≤ W) :
    runs P W emit1 c 7 c',
      keeps c' c [110295, 110296] ∧ c'.rreg = c.rreg ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧ c'.nreg 110295 = c₀ + o.toList.length ∧
      PairsAt c'.nmem (R1 + c₀) (R2 + c₀) o.toList ∧
      (∀ a, (a < R1 + c₀ ∨ (R1 + c₀ + o.toList.length ≤ a ∧ a < R2 + c₀) ∨
        R2 + c₀ + o.toList.length ≤ a) → c'.nmem a = c.nmem a) := by
  cases ho : o with
  | none =>
    have hf := hn ho
    have ht : c.nreg 110290 < c.nreg 120011 := by omega
    exact ⟨c, 1, .ifLtN_true ht (.skip hw), by omega, by omega, rfl, rfl, rfl,
      by grind, fun t ht => by grind, by omega⟩
  | some z =>
    obtain ⟨hf⟩ := hs z ho
    obtain ⟨c', k, e, hk, n', m', rr', rm', o'⟩ : runsEq P W (block [.addN 110296 110293 110295,
        .storeN 110296 110291, .addN 110296 110294 110295, .storeN 110296 110292,
        .addN 110295 110295 120011]) c 5 c',
      c'.nreg = upd (upd c.nreg 110296 (R2 + c₀)) 110295 (c₀ + 1) ∧
        c'.nmem = upd (upd c.nmem (R1 + c₀) z.1) (R2 + c₀) z.2 ∧ sameRest c' c := by
      exec_block
      all_goals grind
    refine ⟨c', _, auto .ifLtN_false, by omega, fun r a b => ?_, rr', rm', o', ?_, fun t ht' => ?_,
      fun a ha => ?_⟩
    · rw [n', auto upd_other, auto upd_other]
    · rw [n']; grind
    · simp only [Option.toList_some, List.length_cons, List.length_nil] at ht'
      have : t = 0 := by omega
      subst this
      rw [m']
      grind
    · rw [m', auto upd_other, auto upd_other]

/-- **Normalise, guard, append.** -/
def emitG : Stmt :=
  normS ;; .ifLtN 120012 110245 .skip (.instr (.constN 110290 0)) ;; emit1

/-- The option emitted by `emitG`. -/
def gOpt (g a b : ℕ) : Option (ℕ × ℕ) := if g = 0 then none else normP a b

theorem emitG_exec
    (h0 : c.nreg 120012 = 0) (hR1 : c.nreg 110293 = R1)
    (hR2 : c.nreg 110294 = R2) (hc : c.nreg 110295 = c₀) (hR12 : R1 + c₀ + 1 ≤ R2)
    (hRW : R2 + c₀ + 1 ≤ W) (ha : c.nreg 110299 + 1 ≤ W) (hb : c.nreg 110214 + 1 ≤ W) :
    runs P W emitG c 25 c',
      (agreesOn r c' c, r ≠ 110295 → r ≠ 110296 → r ≠ 110215 → (r < 110290 ∨ 110292 < r)) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output ∧
      c'.nreg 110295 = c₀ + (gOpt (c.nreg 110245) (c.nreg 110299) (c.nreg 110214)).toList.length ∧
      PairsAt c'.nmem (R1 + c₀) (R2 + c₀) (gOpt (c.nreg 110245) (c.nreg 110299) (c.nreg 110214)).toList ∧
      (∀ a, (a < R1 + c₀ ∨ (R1 + c₀ + (gOpt (c.nreg 110245) (c.nreg 110299)
        (c.nreg 110214)).toList.length ≤ a ∧ a < R2 + c₀) ∨ R2 + c₀ + (gOpt (c.nreg 110245)
        (c.nreg 110299) (c.nreg 110214)).toList.length ≤ a) → c'.nmem a = c.nmem a) := by
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, n₁⟩ := auto normS_exec (P := P)
  have R₁ : agreesOn r c₁ c, (r < 110290 ∨ 110292 < r) → r ≠ 110215 := by grind
  -- the guard
  obtain ⟨g, hg⟩ : ∃ g, c.nreg 110245 = g := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, n₂, s₂, R₂⟩ : runs P W (.ifLtN 120012 110245 .skip
      (.instr (.constN 110290 0))) c₁ 3 c₂,
    (gOpt g (c.nreg 110299) (c.nreg 110214) = none → c₂.nreg 110290 = 0) ∧
      (∀ z, gOpt g (c.nreg 110299) (c.nreg 110214) = some z →
        c₂.nreg 110290 = 1 ∧ c₂.nreg 110291 = z.1 ∧ c₂.nreg 110292 = z.2) ∧
      keeps c₂ c₁ [110290] ∧ c₂.nmem = c₁.nmem ∧ sameRest c₂ c₁ := by
    unfold gOpt
    by_cases hg0 : g = 0
    · refine ⟨_, _, auto .ifLtN_false _ (Exec.constN e₁.wb_right 110290 0 (Nat.zero_le _)), by omega,
        (by grind), by grind,
        (by grind), rfl, rfl, rfl, rfl⟩
    · refine ⟨_, _, auto .ifLtN_true _ (.skip e₁.wb_right), by omega, fun hn => ?_, fun z hz => ?_,
        by omega, rfl, rfl, rfl, rfl⟩
      all_goals grind
  rw [hg]
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, rr₃, rm₃, o₃, cnt₃, pr₃, mm₃⟩ := auto emit1_exec (P := P) e₂.wb_right _ _
    _ _ _ n₂ s₂ hR12 hRW
  have hm₁ := f₁.2.2.1
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, fun r a b c' d => ?_, ?_, ?_, ?_, cnt₃, pr₃,
    by grind⟩
  · rwd [r₃ r a b, R₂.1, R₁ r d c']
  · rw [rr₃, R₂.2.2.1]; funext r
    exact auto WalkKey.exec_rframe e₁ (B := fun _ => false) _ r rfl
  all_goals grind

end

/-! ## The special pairs from the analyses of the three top keys -/

/-- The facts of the analysis of a walk vertex `X`. -/
def KInfo (C : Chain) (Q : Polygon) (N : NF) (X : ℝ) (bef aft j s : ℕ) : Prop :=
  bef < N.arcs.length ∧ aft < N.arcs.length ∧ j < N.arcs.length ∧
    ((N.F C.model Q).Nonempty →
      Before C Q N bef X ∧ After C Q N aft X ∧
      (s = 0 ↔ sideInArc (sk C.model Q N j) (ek C.model Q N j) X) ∧
      ∀ q, q < N.arcs.length → sideInArc (sk C.model Q N q) (ek C.model Q N q) X →
        q = j)

/-- The five options emitted. -/
def spRam (R _bef6 aft6 j6 s6 befT aftT jT sT bef2 _aft2 j2 s2 : ℕ) : List (Option (ℕ × ℕ)) :=
  [gOpt (if 0 < R then 1 else 0) aft6 befT, gOpt 1 aftT bef2,
    gOpt (if 0 < R ∧ s6 + sT = 0 then 1 else 0) j6 jT,
    gOpt (if sT + s2 = 0 then 1 else 0) jT j2, gOpt (if s6 + s2 = 0 then 1 else 0) j6 j2]

theorem inArc_iff {X : ℝ}
    (hK : KInfo C Q N X bef aft j s) (hne : (N.F C.model Q).Nonempty) :
    (s = 0 ↔ InArc C Q N X) ∧ (InArc C Q N X → inArcIdx C Q N X = j) := by
  grind [inArcIdx, KInfo, InArc]

/-- **The special pairs**: the options of the analyses are those of `zipSpO`. -/
theorem spRam_eq (hN : C.model.IsNF Q N)
    (hP : C.P.Simple)
    (h6 : KInfo C Q N 6 bef6 aft6 j6 s6) (hT : KInfo C Q N (κT C) befT aftT jT sT)
    (h2 : KInfo C Q N (2 * C.m + 6) bef2 aft2 j2 s2) :
    (spRam (rT C) bef6 aft6 j6 s6 befT aftT jT sT bef2 aft2 j2 s2).filterMap id =
      zipSp C Q N := by
  unfold zipSp zipSpO spRam
  by_cases hne : (N.F C.model Q).Nonempty
  · obtain ⟨b6, a6, j6l, K6⟩ := h6
    obtain ⟨bT, aT, jTl, KT⟩ := hT
    obtain ⟨b2, a2, j2l, K2⟩ := h2
    obtain ⟨-, A6, -⟩ := K6 hne
    obtain ⟨BT, AT, -⟩ := KT hne
    obtain ⟨B2, -⟩ := K2 hne
    obtain ⟨i6⟩ := inArc_iff ⟨b6, a6, j6l, K6⟩ hne
    obtain ⟨iT⟩ := inArc_iff ⟨bT, aT, jTl, KT⟩ hne
    obtain ⟨i2⟩ := inArc_iff ⟨b2, a2, j2l, K2⟩ hne
    have e1 : gOpt (if 0 < rT C then 1 else 0) aft6 befT = sp1 C Q N := by
      unfold sp1 gOpt
      by_cases hr : 0 < rT C
      · rw [ite_eq_left hr, ite_eq_right one_ne_zero, auto ite_eq_left, show aftArc C Q N 6 = aft6 by
            obtain ⟨a, b⟩ := aftArc_spec C Q N ⟨aft6, a6, A6⟩
            exact auto after_unique, show befArc C Q N (κT C) = befT by
            obtain ⟨a, b⟩ := befArc_spec C Q N ⟨befT, bT, BT⟩
            exact auto before_unique]
      grind
    have e2 : gOpt 1 aftT bef2 = sp2 C Q N := by
      unfold sp2 gOpt
      rw [ite_eq_right one_ne_zero, auto ite_eq_left, show aftArc C Q N (κT C) = aftT by
          obtain ⟨a, b⟩ := aftArc_spec C Q N ⟨aftT, aT, AT⟩
          exact auto after_unique, show befArc C Q N (2 * C.m + 6) = bef2 by
          obtain ⟨a, b⟩ := befArc_spec C Q N ⟨bef2, b2, B2⟩
          exact auto before_unique]
    have e3 : gOpt (if 0 < rT C ∧ s6 + sT = 0 then 1 else 0) j6 jT = sp3 C Q N := by
      unfold sp3 gOpt
      grind
    have e4 : gOpt (if sT + s2 = 0 then 1 else 0) jT j2 = sp4 C Q N := by
      unfold sp4 gOpt
      grind
    have e5 : gOpt (if s6 + s2 = 0 then 1 else 0) j6 j2 = sp5 C Q N := by
      unfold sp5 gOpt
      grind
    grind
  · have hA := arcs_le_one_of_empty hN (auto Or.inl) (Set.not_nonempty_iff_eq_empty.1 hne)
    obtain ⟨b6, a6, j6l, -⟩ := h6
    obtain ⟨bT, aT, jTl, -⟩ := hT
    obtain ⟨b2, a2, j2l, -⟩ := h2
    have hn : ∀ g a b, a < N.arcs.length → b < N.arcs.length → gOpt g a b = none := by
      grind [gOpt, normP]
    have hs : ∀ o : Option (ℕ × ℕ), o ∈ zipSpO C Q N → o = none := by
      intro o ho
      have n1 := normP_none_of_le_one hA (aftArc_lt C Q N 6) (befArc_lt C Q N (κT C))
      have_n2
      simp only [zipSpO, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · unfold sp1; split_ifs <;> simp_all
      · unfold sp2; split_ifs <;> simp_all
      all_goals grind [sp3, sp4, sp5]
    have hz : (zipSpO C Q N).filterMap id = [] := by
      rw [List.filterMap_eq_nil_iff]; grind
    unfold zipSpO at hz
    rw [hz, auto hn, auto hn, auto hn, auto hn, auto hn]
    rfl
