module

public import Chazelle.Auto
public import Chazelle.Core.OraclePrepZipBody

/-!
# Lemma 3.6 (WP-H), preprocessing part 11: the zipper loops

* `zipBody d`: the analysis of an end of the arc at spine position `x` and, when its key lies in
  the open halves of the tour range, the located part; `zipBody_exec`: the flag and the pair of
  `zipSk x` (`d`) or `zipEk x` (`¬ d`).
* `zS`: two raw pair arrays of capacity `2 A + 5` at the allocator (bases `110293`, `110294`,
  count `110295`), and the pairs of the starts and of the ends emitted into them (`zS_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {P : Polygon} {W lo x r A₀ : ℕ} {C : Chain} {N : NF} {V : QV} {c : Config}

/-- **One step of the zipper.** -/
def zipBody (d : Bool) : Stmt :=
  prepS d ;; .ifLtN 120012 110104 (locS d) (.instr (.constN 110290 0))

/-- The registers written by `zipBody`. -/
def BZB (r : ℕ) : Bool := BPR r || BLS r

attribute [grind =] BZB

/-- The pair function of a side. -/
noncomputable def zipF (C : Chain) (Q : Polygon) (N : NF) (d : Bool) : ℕ → Option (ℕ × ℕ) :=
  if d then zipSk C Q N else zipEk C Q N

theorem zipBody_exec
    (hw : WordsBounded W c) (h : ZEnv P W lo C N V c) (hx : c.nreg 110299 = x)
    (hxA : x < V.A) (d : Bool) :
    runs P W (zipBody d) c (5500 * (V.L + 1) + 400) c', FrameB BZB c c' ∧
      (zipF C P.sheared N d x = none → c'.nreg 110290 = 0) ∧
      ∀ z, zipF C P.sheared N d x = some z →
        c'.nreg 110290 = 1 ∧ c'.nreg 110291 = z.1 ∧ c'.nreg 110292 = z.2 := by
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, o₁, -, fl₁, mir₁⟩ := prepS_exec hw h hx hxA d
  have h₁ : ZEnv P W lo C N V c₁ := auto h.stable
  have x₁ : c₁.nreg 110299 = x := by grind
  have hA := h.mem.1.A
  have hkx : C.model.key C.P (endPos N d x) =
      if d then sk C.model P.sheared N x else ek C.model P.sheared N x := by
    rw [h.CQ, key_endPos]
  have hkx' : C.model.key P.sheared (endPos N d x) =
      if d then sk C.model P.sheared N x else ek C.model P.sheared N x := by
    rw [key_endPos]
  have hGM : C.model.GoodModel := Or.inl ⟨C, h.simple, rfl⟩
  by_cases hI : InI C (C.model.key C.P (endPos N d x))
  · rw [ite_eq_left hI] at fl₁
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, q, hqA, hq, n₂⟩ := auto locS_exec e₁.wb_right h₁ x₁ hxA d
    have ex : Exec P W (zipBody d) c c₂ _ :=
      e₁ ;; .ifLtN_true (by rw [h₁.pk.zero, fl₁]; omega) e₂
    have fr : FrameB BZB c c₂ := by grind
    -- the pair function is `normP x q`
    suffices H : zipF C P.sheared N d x = normP x q by
      grind
    rw [hkx] at hI
    by_cases hne : (N.F C.model P.sheared).Nonempty
    · have hq' := hq hne
      rw [hkx'] at hq'
      unfold zipF
      cases d
      · simp only [Bool.false_eq_true, ite_false] at hI hq' ⊢
        obtain ⟨ha, hA'⟩ := aftArc_spec C P.sheared N (show ∃ p, p < N.arcs.length ∧
            After C P.sheared N p (mk C (ek C.model P.sheared N x)) by grind)
        unfold zipEk
        rw [auto ite_eq_left, after_unique h.isNF h.simple hne ha (by omega) hA' hq', normP_comm]
      · simp only [ite_true] at hI hq' ⊢
        obtain ⟨hb, hB'⟩ := befArc_spec C P.sheared N (show ∃ p, p < N.arcs.length ∧
            Before C P.sheared N p (mk C (sk C.model P.sheared N x)) by grind)
        unfold zipSk
        rw [auto ite_eq_left, before_unique h.isNF h.simple hne hb (by omega) hB' hq']
    · have hA1 := arcs_le_one_of_empty h.isNF hGM (Set.not_nonempty_iff_eq_empty.1 hne)
      rwd [normP_none_of_le_one]
      unfold zipF
      cases d
      · simp only [Bool.false_eq_true, ite_false]
        unfold zipEk; split_ifs
        · exact auto normP_none_of_le_one hA1 (aftArc_lt C P.sheared N _)
        grind
      · simp only [ite_true]
        unfold zipSk; split_ifs
        · exact auto normP_none_of_le_one hA1 _ (befArc_lt C P.sheared N _)
        grind
  · rw [ite_eq_right hI] at fl₁
    have e₂ := Exec.constN (P := P) e₁.wb_right 110290 0 (Nat.zero_le _)
    have ex : Exec P W (zipBody d) c _ _ := e₁ ;; auto .ifLtN_false
    have fr : FrameB BZB c _ := (FrameB.mono f₁ fun r hr => by simp [BZB, hr]).trans
      (FrameB.mono (exec_frameB e₂ (B := fun r => decide (r = 110290)) (by decide))
        fun r hr => by simp at hr; subst hr; decide)
    have hnone : zipF C P.sheared N d x = none := by
      rw [hkx] at hI
      unfold zipF
      cases d
      · grind [zipEk]
      grind [zipSk]
    grind

theorem BZB_keep (h : ZKeep r = true ∨ (110293 ≤ r ∧ r ≤ 110299)) : BZB r = false := by
  grind

/-- The capacity of the raw pair arrays. -/
def zCap (A : ℕ) : ℕ := 2 * A + 5

/-- **The zipper loops.** -/
def zS : Stmt :=
  block [.copyN 110293 9999, .addN 110297 120030 120030, .constN 110298 5,
      .addN 110297 110297 110298, .addN 110294 110293 110297, .addN 9999 110294 110297,
      .constN 110295 0] ;;
    emitS 110299 120030 120011 110290 110291 110292 110293 110294 110295 110296 (zipBody true) ;;
      emitS 110299 120030 120011 110290 110291 110292 110293 110294 110295 110296 (zipBody false)

/-- The registers written by `zS`. -/
def BZS (r : ℕ) : Bool := decide (r = 9999) || BZB r || decide (110293 ≤ r ∧ r ≤ 110299)

attribute [grind =] zCap BZS

theorem zS_exec
    (hw : WordsBounded W c) (h : ZEnv P W lo C N V c) (hAl : c.nreg 9999 = A₀)
    (hlo : lo ≤ A₀) (hW : A₀ + 2 * zCap V.A ≤ W) :
    runs P W zS c (2 * V.A * (5500 * (V.L + 1) + 410) + 20) c', PF BZS A₀ c c' ∧
      c'.nreg 9999 = A₀ + 2 * zCap V.A ∧ c'.nreg 110293 = A₀ ∧
      c'.nreg 110294 = A₀ + zCap V.A ∧ c'.nreg 110297 = zCap V.A ∧
      c'.nreg 110295 = (emitted (zipSk C P.sheared N) V.A ++ emitted (zipEk C P.sheared N) V.A).length ∧
      PairsAt c'.nmem A₀ (A₀ + zCap V.A)
        (emitted (zipSk C P.sheared N) V.A ++ emitted (zipEk C P.sheared N) V.A) ∧
      ZEnv P W lo C N V c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, m₁, rr₁, rm₁, o₁⟩ : runsEq P W (block [.copyN 110293 9999,
      .addN 110297 120030 120030, .constN 110298 5, .addN 110297 110297 110298,
      .addN 110294 110293 110297, .addN 9999 110294 110297, .constN 110295 0]) c 7 c₁,
    c₁.nreg = upd (upd (upd (upd (upd (upd c.nreg 110293 A₀) 110297 (zCap V.A)) 110298 5)
        110294 (A₀ + zCap V.A)) 9999 (A₀ + 2 * zCap V.A)) 110295 0 ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    unfold zCap at hW ⊢
    have hA := h.rA
    exec_block
    · grind
    all_goals grind
  have R₁ : agreesOn r c₁ c, BZS r = false := fun r hr => by
    rw [n₁]; grind
  have h₁ : ZEnv P W lo C N V c₁ := auto h.stable
  have v93 : c₁.nreg 110293 = A₀ := by rw [n₁]; config_simp
  have v94 : c₁.nreg 110294 = A₀ + zCap V.A := by rw [n₁]; config_simp
  have hJs : ∀ d d', ZEnv P W lo C N V d →
      (agreesOn r d' d, BZB r = false → r ≠ 110299 → r ≠ 110295 → r ≠ 110296) →
      (sameBelow A₀ d'.nmem d.nmem) → ZEnv P W lo C N V d' := fun d d' hJ hr hm =>
    auto hJ.stable
  -- the starts
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, cnt₂, pr₂, mm₂, rm₂, o₂, J₂⟩ := emitS_exec (P := P) (W := W)
    (ri := 110299) (rn := 120030) (r1 := 120011) (rf := 110290) (rv1 := 110291) (rv2 := 110292)
    (rR1 := 110293) (rR2 := 110294) (rc := 110295) (rt := 110296) (body := zipBody true)
    (B := BZB) (by decide) (by grind) (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (R1 := A₀) (ZEnv P W lo C N V)
    (by grind) (n := V.A)
    (κ := 5500 * (V.L + 1) + 400) (zipSk C P.sheared N)
    (fun i d hi hJ hwd hri => by
      obtain ⟨d', k, e, hk, f, a, b⟩ := zipBody_exec hwd hJ hri hi true
      exact ⟨d', k, e, hk, f, a, b⟩)
    e₁.wb_right h₁ h₁.rA h₁.pk.one v93 v94 (show c₁.nreg 110295 = 0 by rw [n₁]; config_simp) (by grind)
    (by grind)
  rw [Nat.zero_add] at cnt₂
  simp only [Nat.add_zero] at pr₂
  set L1 := emitted (zipSk C P.sheared N) V.A
  have hL1 : L1.length ≤ V.A := emitted_length_le _ _
  -- the ends
  have g93 : c₂.nreg 110293 = A₀ := by
    grind
  have g94 : c₂.nreg 110294 = A₀ + zCap V.A := by
    grind
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, rr₃, cnt₃, pr₃, mm₃, rm₃, o₃, J₃⟩ := emitS_exec (P := P) (W := W)
    (ri := 110299) (rn := 120030) (r1 := 120011) (rf := 110290) (rv1 := 110291) (rv2 := 110292)
    (rR1 := 110293) (rR2 := 110294) (rc := 110295) (rt := 110296) (body := zipBody false)
    (B := BZB) (by decide) (by grind) (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (R1 := A₀) (ZEnv P W lo C N V)
    (fun d d' hJ hr hm => auto hJs d d') (n := V.A)
    (κ := 5500 * (V.L + 1) + 400) (zipEk C P.sheared N)
    (fun i d hi hJ hwd hri => by
      obtain ⟨d', k, e, hk, f, a, b⟩ := zipBody_exec hwd hJ hri hi false
      exact ⟨d', k, e, hk, f, a, b⟩)
    e₂.wb_right J₂ J₂.rA J₂.pk.one g93 g94 cnt₂ (by grind)
    (by grind)
  set L2 := emitted (zipEk C P.sheared N) V.A
  have hL2 : L2.length ≤ V.A := emitted_length_le _ _
  have hB : ∀ r, BZS r = false → BZB r = false ∧ r ≠ 110299 ∧ r ≠ 110295 ∧ r ≠ 110296 := by
    grind
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, ?_, ⟨fun r hr => ?_, fun r hr => ?_, fun a ha => ?_,
    fun a _ => by rw [rm₃, rm₂, rm₁], by rw [o₃, o₂, o₁]⟩, ?_, ?_, ?_, ?_, ?_, ?_, J₃⟩
  · nlinarith
  · obtain ⟨a, b, c', d'⟩ := hB r hr
    rw [auto r₃ r, auto r₂ r]; exact R₁ r hr
  · obtain ⟨a, -⟩ := hB r hr
    rw [rr₃ r a, rr₂ r a, rr₁]
  · rw [mm₃ a (auto Or.inl), mm₂ a (auto Or.inl), m₁]
  · rwd [r₃,
      r₂, show c₁.nreg 9999 = A₀ + 2 * zCap V.A by rw [n₁]; config_simp]
  · rw [auto r₃ _ (BZB_keep (auto Or.inr)), g93]
  · rw [auto r₃ _ (BZB_keep (auto Or.inr)), g94]
  · rw [auto r₃ _ (BZB_keep (auto Or.inr)),
      auto r₂ _ (BZB_keep (auto Or.inr)), show c₁.nreg 110297 = zCap V.A by rw [n₁]; config_simp]
  · rw [cnt₃, List.length_append]
  · refine PairsAt.append (PairsAt.congr pr₂ fun t ht => ⟨mm₃ _ (auto Or.inl),
      mm₃ _ (Or.inr (Or.inl ⟨by unfold zCap at *; omega, by omega⟩))⟩) pr₃
