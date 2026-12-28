module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepZipSp2

/-!
# Lemma 3.6 (WP-H), preprocessing part 14: the special pairs on the RAM

`spS`: the analyses of the walk vertices `6`, `6 + rT`, `2 m + 6` (`kiS`), then the five guarded
emissions of the special pairs; `spS_exec`: the pairs `zipSp` are appended to the raw arrays.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {m₀ m m' : ℕ → ℕ} {R1 R2 c₀ W R lo X a b g : ℕ} {l L : List (ℕ × ℕ)} {P : Polygon}
  {c c₁ c' : Config} {C : Chain} {N : NF} {V : QV} {v : Fin 12 → ℕ}

/-- The pairs appended so far and the memory outside them. -/
def PInv (m₀ m : ℕ → ℕ) (R1 R2 c₀ : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  PairsAt m (R1 + c₀) (R2 + c₀) l ∧
    ∀ a, (a < R1 + c₀ ∨ (R1 + c₀ + l.length ≤ a ∧ a < R2 + c₀) ∨ R2 + c₀ + l.length ≤ a) →
      m a = m₀ a

theorem PInv.nil (m₀ : ℕ → ℕ) (R1 R2 c₀ : ℕ) : PInv m₀ m₀ R1 R2 c₀ [] :=
  ⟨fun t ht => by grind, by omega⟩

theorem PInv.step
    (h : PInv m₀ m R1 R2 c₀ l) (hR : R1 + c₀ + l.length + L.length ≤ R2)
    (hp : PairsAt m' (R1 + (c₀ + l.length)) (R2 + (c₀ + l.length)) L)
    (hm : ∀ a, (a < R1 + (c₀ + l.length) ∨ (R1 + (c₀ + l.length) + L.length ≤ a ∧
      a < R2 + (c₀ + l.length)) ∨ R2 + (c₀ + l.length) + L.length ≤ a) → m' a = m a) :
    PInv m₀ m' R1 R2 c₀ (l ++ L) := by
  obtain ⟨p, o⟩ := h
  refine ⟨PairsAt.append (PairsAt.congr p (by grind)) (by grind), fun a ha => ?_⟩
  rw [List.length_append] at ha
  rwd [hm]; exact auto o a

/-! ## The guards -/

/-- Guard of the first special pair: `0 < rT`. -/
def g1S : Stmt :=
  block [.copyN 110299 110231, .copyN 110214 110234, .constN 110245 0] ;;
    .ifLtN 120028 110050 (.instr (.constN 110245 1)) .skip

/-- Guard of the second special pair: none. -/
def g2S : Stmt := block [.copyN 110299 110235, .copyN 110214 110238, .constN 110245 1]

/-- Guard of the top pair `6`, `κT`. -/
def g3S : Stmt :=
  block [.copyN 110299 110232, .copyN 110214 110236, .addN 110246 110233 110237,
      .constN 110245 0] ;;
    .ifLtN 120028 110050 (.ifLtN 120012 110246 .skip (.instr (.constN 110245 1))) .skip

/-- Guard of the top pair `κT`, `2 m + 6`. -/
def g4S : Stmt :=
  block [.copyN 110299 110236, .copyN 110214 110240, .addN 110246 110237 110241,
      .constN 110245 0] ;;
    .ifLtN 120012 110246 .skip (.instr (.constN 110245 1))

/-- Guard of the top pair `6`, `2 m + 6`. -/
def g5S : Stmt :=
  block [.copyN 110299 110232, .copyN 110214 110240, .addN 110246 110233 110241,
      .constN 110245 0] ;;
    .ifLtN 120012 110246 .skip (.instr (.constN 110245 1))

/-- The registers written by the guards. -/
def BG (r : ℕ) : Bool :=
  decide (r = 110299) || decide (r = 110214) || decide (r = 110245) || decide (r = 110246)

attribute [grind =] BG

/-- The result of a guard. -/
def GRes (c c' : Config) (a b g : ℕ) : Prop :=
  FrameB BG c c' ∧ c'.nreg 110299 = a ∧ c'.nreg 110214 = b ∧ c'.nreg 110245 = g

set_option hygiene false

local macro "obtain_c₂_6" : tactic => `(tactic| (
    obtain ⟨c₂, k₂, e₂, hk₂, r₂, -, -, -, -, v₂⟩ := gSum_exec (P := P) e₁.wb_right
      (by rw [n₁]; grind) rfl (by rw [n₁]; config_simp) hW))

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, e, hk, a, b, g⟩ := H
    exact ⟨c', k, e, hk, auto exec_frameB, a, b, g⟩))

section
variable (hw : WordsBounded W c)
include hw

theorem g1S_exec
    (h6 : c.nreg 120028 = 6) (hR : c.nreg 110050 = 6 + R) (hW : 1 ≤ W) :
    runs P W g1S c 6 c', GRes c c' (c.nreg 110231) (c.nreg 110234) (if 0 < R then 1 else 0) := by
  suffices H : ∃ c' k, Exec P W g1S c c' k ∧ k ≤ 6 ∧ c'.nreg 110299 = c.nreg 110231 ∧
      c'.nreg 110214 = c.nreg 110234 ∧ c'.nreg 110245 = (if 0 < R then 1 else 0) by
    obtain_c_11
  refine spec_seq ?_
  exec_block
  · omega
  · by_cases h : 0 < R
    · refine spec_ifLtN_true (by grind) ?_
      refine spec_instr (auto Exec.constN ‹_›) fun _ => ⟨by omega, ?_, ?_, ?_⟩ <;> config_simp
      rw [ite_eq_left h]
    · refine spec_ifLtN_false (by grind) ?_
      refine spec_skip ‹_› ⟨by omega, ?_, ?_, ?_⟩ <;> config_simp
      rw [ite_eq_right h]

theorem g2S_exec (hW : 1 ≤ W) :
    runs P W g2S c 6 c', GRes c c' (c.nreg 110235) (c.nreg 110238) 1 := by
  suffices H : ∃ c' k, Exec P W g2S c c' k ∧ k ≤ 6 ∧ c'.nreg 110299 = c.nreg 110235 ∧
      c'.nreg 110214 = c.nreg 110238 ∧ c'.nreg 110245 = 1 by
    obtain_c_11
  exec_block
  all_goals grind

end

/-- A guard from a sum of flags (and optionally `0 < rT`). -/
theorem gSum_exec {s : Stmt} (hw₁ : WordsBounded W c₁)
    (h0 : c₁.nreg 120012 = 0)
    (hs : s = .ifLtN 120012 110246 .skip (.instr (.constN 110245 1))) (hg : c₁.nreg 110245 = 0)
    (hW : 1 ≤ W) :
    runs P W s c₁ 3 c₂, keeps c₂ c₁ [110245] ∧
      c₂.nmem = c₁.nmem ∧ c₂.rreg = c₁.rreg ∧ c₂.rmem = c₁.rmem ∧ c₂.output = c₁.output ∧
      c₂.nreg 110245 = if c₁.nreg 110246 = 0 then 1 else 0 := by
  subst hs
  by_cases h : c₁.nreg 110246 = 0
  · exact ⟨_, _, auto .ifLtN_false _ (Exec.constN hw₁ 110245 1 hW), by omega,
      by grind, rfl, rfl, rfl, rfl,
      by grind⟩
  · exact ⟨_, _, auto .ifLtN_true _ (.skip hw₁), by omega, by omega, rfl, rfl, rfl, rfl,
      by grind⟩

section
variable (hw : WordsBounded W c) (h0 : c.nreg 120012 = 0)
include hw h0

theorem g4S_exec
    (hb : c.nreg 110237 + c.nreg 110241 ≤ W) (hW : 1 ≤ W) :
    runs P W g4S c 8 c', GRes c c' (c.nreg 110236) (c.nreg 110240)
      (if c.nreg 110237 + c.nreg 110241 = 0 then 1 else 0) := by
  obtain ⟨c₁, k₁, e₁, hk₁, n₁⟩ : runsEq P W (block [.copyN 110299 110236,
      .copyN 110214 110240, .addN 110246 110237 110241, .constN 110245 0]) c 4 c₁,
    c₁.nreg = upd (upd (upd (upd c.nreg 110299 (c.nreg 110236)) 110214 (c.nreg 110240)) 110246
        (c.nreg 110237 + c.nreg 110241)) 110245 0 := by
    exec_block
    all_goals grind
  obtain_c₂_6
  refine ⟨c₂, _, e₁ ;; e₂, by omega, auto exec_frameB (e₁ ;; e₂), ?_, ?_, ?_⟩
  · rwd_r₂
  · rwd_r₂
  · rw [v₂, n₁]; config_simp

theorem g5S_exec
    (hb : c.nreg 110233 + c.nreg 110241 ≤ W) (hW : 1 ≤ W) :
    runs P W g5S c 8 c', GRes c c' (c.nreg 110232) (c.nreg 110240)
      (if c.nreg 110233 + c.nreg 110241 = 0 then 1 else 0) := by
  obtain ⟨c₁, k₁, e₁, hk₁, n₁⟩ : runsEq P W (block [.copyN 110299 110232,
      .copyN 110214 110240, .addN 110246 110233 110241, .constN 110245 0]) c 4 c₁,
    c₁.nreg = upd (upd (upd (upd c.nreg 110299 (c.nreg 110232)) 110214 (c.nreg 110240)) 110246
        (c.nreg 110233 + c.nreg 110241)) 110245 0 := by
    exec_block
    all_goals grind
  obtain_c₂_6
  refine ⟨c₂, _, e₁ ;; e₂, by omega, auto exec_frameB (e₁ ;; e₂), ?_, ?_, ?_⟩
  · rwd_r₂
  · rwd_r₂
  · rw [v₂, n₁]; config_simp

theorem g3S_exec
    (h6 : c.nreg 120028 = 6) (hR : c.nreg 110050 = 6 + R)
    (hb : c.nreg 110233 + c.nreg 110237 ≤ W) (hW : 1 ≤ W) :
    runs P W g3S c 10 c', GRes c c' (c.nreg 110232) (c.nreg 110236)
      (if 0 < R ∧ c.nreg 110233 + c.nreg 110237 = 0 then 1 else 0) := by
  have hwr : wr BG g3S = true := by decide
  obtain ⟨c₁, k₁, e₁, hk₁, n₁⟩ : runsEq P W (block [.copyN 110299 110232,
      .copyN 110214 110236, .addN 110246 110233 110237, .constN 110245 0]) c 4 c₁,
    c₁.nreg = upd (upd (upd (upd c.nreg 110299 (c.nreg 110232)) 110214 (c.nreg 110236)) 110246
        (c.nreg 110233 + c.nreg 110237)) 110245 0 := by
    exec_block
    all_goals grind
  have x28 : c₁.nreg 120028 = 6 := by rw [n₁]; grind
  have x50 : c₁.nreg 110050 = 6 + R := by rw [n₁]; grind
  have g299 : c₁.nreg 110299 = c.nreg 110232 := by rw [n₁]; config_simp
  have g214 : c₁.nreg 110214 = c.nreg 110236 := by rw [n₁]; config_simp
  have g246 : c₁.nreg 110246 = c.nreg 110233 + c.nreg 110237 := by rw [n₁]; config_simp
  by_cases hr : 0 < R
  · have ht : c₁.nreg 120028 < c₁.nreg 110050 := by omega
    obtain_c₂_6
    refine ⟨c₂, _, e₁ ;; .ifLtN_true ht e₂, by omega, exec_frameB (e₁ ;; .ifLtN_true ht e₂) hwr, ?_, ?_, ?_⟩
    all_goals grind
  · have ex : Exec P W g3S c c₁ _ := e₁ ;; auto .ifLtN_false _ (.skip e₁.wb_right)
    refine ⟨c₁, _, ex, by omega, exec_frameB ex hwr, g299, g214, ?_⟩
    rwd [ite_eq_right, n₁]; config_simp

end

/-! ## The analyses of the three top keys -/

/-- Save the analysis of the first key. -/
def cp1 : Stmt := block [.copyN 110230 110223, .copyN 110231 110224, .copyN 110232 110227,
  .copyN 110233 110228]
/-- Save the analysis of the second key. -/
def cp2 : Stmt := block [.copyN 110234 110223, .copyN 110235 110224, .copyN 110236 110227,
  .copyN 110237 110228]
/-- Save the analysis of the third key. -/
def cp3 : Stmt := block [.copyN 110238 110223, .copyN 110239 110224, .copyN 110240 110227,
  .copyN 110241 110228]

/-- **The analyses of `6`, `6 + rT`, `2 m + 6`.** -/
def spA : Stmt :=
  .instr (.constN 110220 6) ;; (kiS ;; cp1) ;; .instr (.copyN 110220 110050) ;;
    (kiS ;; cp2) ;; .instr (.copyN 110220 120029) ;; kiS ;; cp3

/-- The registers written by `spA`. -/
def BSA (r : ℕ) : Bool := BKI r || decide (r = 110220) || decide (110230 ≤ r ∧ r ≤ 110241)

attribute [grind =] BSA

/-- One analysis and its saving. -/
theorem kiCp_exec
    (hw : WordsBounded W c) (h : ZEnv P W lo C N V c) (hX : c.nreg 110220 = X)
    (h6 : 6 ≤ X) (h7 : X ≤ 2 * C.m + 6) (cp : Stmt) (b : ℕ)
    (hcp : cp = block [.copyN b 110223, .copyN (b + 1) 110224, .copyN (b + 2) 110227,
      .copyN (b + 3) 110228]) (hb : b = 110230 ∨ b = 110234 ∨ b = 110238) :
    runs P W (kiS ;; cp) c (5500 * (V.L + 1) + 260) c', FrameB BSA c c' ∧
      (agreesOn r c' c, r ≠ b → r ≠ b + 1 → r ≠ b + 2 → r ≠ b + 3 → (r < 110223 ∨ 110228 < r) →
        BKI r = false) ∧
      c'.nreg (b + 3) ≤ 2 ∧
      KInfo C P.sheared N X (c'.nreg b) (c'.nreg (b + 1)) (c'.nreg (b + 2)) (c'.nreg (b + 3)) := by
  obtain ⟨hL, -⟩ := h.mem
  have hA := hL.A
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, j₁⟩ := auto kiS_exec
  subst hcp
  have w₁ := e₁.wb_right
  have KI : KInfo C P.sheared N X (c₁.nreg 110223) (c₁.nreg 110224) (c₁.nreg 110227)
      (c₁.nreg 110228) := ⟨by omega, by omega, by omega,
    by grind⟩
  obtain ⟨c₂, k₂, e₂, hk₂, n₂⟩ : runsEq P W (block [.copyN b 110223, .copyN (b + 1) 110224,
      .copyN (b + 2) 110227, .copyN (b + 3) 110228]) c₁ 4 c₂,
    c₂.nreg = upd (upd (upd (upd c₁.nreg b (c₁.nreg 110223)) (b + 1) (c₁.nreg 110224))
        (b + 2) (c₁.nreg 110227)) (b + 3) (c₁.nreg 110228) := by
    rcases hb with rfl | rfl | rfl <;> (exec_block; grind)
  have e0 : c₂.nreg b = c₁.nreg 110223 := by
    rw [n₂]; grind
  have e1 : c₂.nreg (b + 1) = c₁.nreg 110224 := by
    rw [n₂]; grind
  have e2' : c₂.nreg (b + 2) = c₁.nreg 110227 := by
    rw [n₂]; grind
  have e3 : c₂.nreg (b + 3) = c₁.nreg 110228 := by
    rw [n₂]; grind
  refine ⟨c₂, _, Exec.seq e₁ e₂, by omega, (FrameB.mono f₁ (by grind)).trans (by
      rcases hb with rfl | rfl | rfl <;> exact auto exec_frameB),
    fun r a1 a2 a3 a4 a5 a6 => ?_, by grind⟩
  rw [n₂]; grind

theorem ZEnv.of_BSA
    (h : ZEnv P W lo C N V c) (f : FrameB BSA c c') : ZEnv P W lo C N V c' :=
  auto h.stable

theorem spA_exec
    (hw : WordsBounded W c) (h : ZEnv P W lo C N V c) :
    runs P W spA c (3 * (5500 * (V.L + 1) + 262)) c', FrameB BSA c c' ∧
      c'.nreg 110233 ≤ 2 ∧ c'.nreg 110237 ≤ 2 ∧ c'.nreg 110241 ≤ 2 ∧
      KInfo C P.sheared N (6 : ℕ) (c'.nreg 110230) (c'.nreg 110231) (c'.nreg 110232) (c'.nreg 110233) ∧
      KInfo C P.sheared N (6 + rT C : ℕ) (c'.nreg 110234) (c'.nreg 110235) (c'.nreg 110236)
        (c'.nreg 110237) ∧
      KInfo C P.sheared N (2 * C.m + 6 : ℕ) (c'.nreg 110238) (c'.nreg 110239) (c'.nreg 110240)
        (c'.nreg 110241) := by
  have hR := rT_lt C
  -- the first key
  have e₀ := Exec.constN (P := P) hw 110220 6 (by have := h.hW; omega)
  set c₀ := { c with nreg := upd c.nreg 110220 6 } with hc₀
  have f₀ : FrameB BSA c c₀ := by grind
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, r₁⟩ := auto kiCp_exec e₀.wb_right (h.of_BSA f₀)
    _ le_rfl _ cp1 110230 rfl (Or.inl rfl)
  have h₁ := (h.of_BSA f₀).of_BSA f₁
  -- the second key
  have e₂ := Exec.copyN (P := P) e₁.wb_right 110220 110050
  set c₂ := { c₁ with nreg := upd c₁.nreg 110220 (c₁.nreg 110050) } with hc₂
  have f₂ : FrameB BSA c₁ c₂ := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, r₃⟩ := auto kiCp_exec e₂.wb_right (h₁.of_BSA f₂)
    (X := 6 + rT C) (by rw [hc₂]; exact h₁.pk.k0) _ _ cp2 110234 rfl
  have h₃ := (h₁.of_BSA f₂).of_BSA f₃
  -- the third key
  have e₄ := Exec.copyN (P := P) e₃.wb_right 110220 120029
  set c₄ := { c₃ with nreg := upd c₃.nreg 110220 (c₃.nreg 120029) } with hc₄
  have f₄ : FrameB BSA c₃ c₄ := by grind
  obtain ⟨c₅, k₅, e₅, hk₅⟩ := auto kiCp_exec e₄.wb_right (h₃.of_BSA f₄) (by rw [hc₄]; exact h₃.pk.tEnd) _ le_rfl cp3 110238 rfl
  have ex : Exec P W spA c c₅ _ := e₀ ;; e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅
  -- the saved values survive
  grind

/-! ## The five emissions -/

/-- The registers written by the emissions. -/
def BEm (r : ℕ) : Bool :=
  BG r || decide (r = 110295) || decide (r = 110296) || decide (r = 110215) ||
    decide (110290 ≤ r ∧ r ≤ 110292)

attribute [grind =] BEm

/-- The state of the emissions. -/
structure EmSt (m₀ : ℕ → ℕ) (R1 R2 c₀ : ℕ) (l : List (ℕ × ℕ)) (c : Config) : Prop where
  one : c.nreg 120011 = 1
  zero : c.nreg 120012 = 0
  r1 : c.nreg 110293 = R1
  r2 : c.nreg 110294 = R2
  cnt : c.nreg 110295 = c₀ + l.length
  inv : PInv m₀ c.nmem R1 R2 c₀ l

theorem emitStep_exec
    (hs : EmSt m₀ R1 R2 c₀ l c) (hw₁ : WordsBounded W c₁)
    (hG : GRes c c₁ a b g) (hroom : R1 + c₀ + l.length + 1 ≤ R2)
    (hRW : R2 + c₀ + l.length + 1 ≤ W) (ha : a + 1 ≤ W) (hb : b + 1 ≤ W) :
    runs P W emitG c₁ 25 c₂, (agreesOn r c₂ c, BEm r = false) ∧
      (∀ r, BEm r = false → c₂.rreg r = c.rreg r) ∧ c₂.rmem = c.rmem ∧ c₂.output = c.output ∧
      EmSt m₀ R1 R2 c₀ (l ++ (gOpt g a b).toList) c₂ := by
  obtain ⟨f, va, vb, vg⟩ := hG
  have gg := f.1
  obtain ⟨c₂, k, e, hk, r₂, rr₂, rm₂, o₂, cnt₂, pr₂, mm₂⟩ := auto emitG_exec (P := P) (R1 := R1)
    (R2 := R2) (c₀ := c₀ + l.length) hw₁
    (by grind [EmSt.one]) (by grind [EmSt.zero])
    (by grind [EmSt.r1]) (by grind [EmSt.r2])
    (by grind [EmSt.cnt])
  rw [vg, va, vb] at cnt₂ pr₂ mm₂
  have hm₁ := f.2.2.1
  have hlen : (gOpt g a b).toList.length ≤ 1 := by grind
  refine ⟨c₂, k, e, hk, fun r hr => ?_, fun r hr => ?_, by grind,
    by grind, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [BEm, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
    rwd [r₂]
    exact gg r hr.1.1.1.1
  · simp only [BEm, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
    rw [rr₂]; exact f.2.1 r hr.1.1.1.1
  · rwd [r₂, gg]
    exact hs.one
  · rwd [r₂, gg]
    exact hs.zero
  · rwd [r₂, gg]
    exact hs.r1
  · rwd [r₂, gg]
    exact hs.r2
  · rw [cnt₂, List.length_append]; ring
  · exact auto PInv.step hs.inv _ pr₂ ((by grind))

theorem fm5 {α : Type} (o1 o2 o3 o4 o5 : Option α) :
    [o1, o2, o3, o4, o5].filterMap id =
      [] ++ o1.toList ++ o2.toList ++ o3.toList ++ o4.toList ++ o5.toList := by
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> cases o5 <;> rfl

/-- **The five emissions.** -/
def spB : Stmt :=
  g1S ;; emitG ;; g2S ;; emitG ;; g3S ;; emitG ;; g4S ;; emitG ;;
    g5S ;; emitG

/-- The saved values and the constants read by the emissions. -/
structure SpVals (c : Config) (R : ℕ) (v : Fin 12 → ℕ) : Prop where
  val : ∀ i : Fin 12, c.nreg (110230 + i) = v i
  six : c.nreg 120028 = 6
  k0 : c.nreg 110050 = 6 + R

theorem SpVals.congr (h : SpVals c R v)
    (hr : agreesOn r c' c, BEm r = false) : SpVals c' R v :=
  ⟨by grind [val],
    by grind [six], by grind [k0]⟩

section
variable (hw : WordsBounded W c)
include hw

theorem spB_exec
    (hv : SpVals c R v) (hs : EmSt c.nmem R1 R2 c₀ [] c)
    (hroom : R1 + c₀ + 5 ≤ R2) (hRW : R2 + c₀ + 5 ≤ W) (hvW : ∀ i, v i + 1 ≤ W)
    (hs3 : v 3 ≤ 2) (hs7 : v 7 ≤ 2) (hs11 : v 11 ≤ 2) (hW4 : 4 ≤ W) :
    runs P W spB c 200 c', (agreesOn r c' c, BEm r = false) ∧
      (∀ r, BEm r = false → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧ c'.output = c.output ∧
      EmSt c.nmem R1 R2 c₀ ((spRam R (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
        (v 10) (v 11)).filterMap id) c' := by
  have len1 : ∀ o : Option (ℕ × ℕ), o.toList.length ≤ 1 := by grind
  -- 1
  obtain ⟨c₁, k₁, e₁, hk₁, G₁⟩ := auto g1S_exec (P := P) hw hv.six hv.k0
  obtain ⟨c₂, k₂, e₂, hk₂, R₂, rr₂, rm₂, o₂, S₂⟩ := auto emitStep_exec (P := P) hs e₁.wb_right G₁
    _ _ (by rw [(show c.nreg 110231 = v 1 from hv.val 1)]; grind) (by rw [(show c.nreg 110234 = v 4 from hv.val 4)]; grind)
  have hv₂ := hv.congr R₂
  rw [(show c.nreg 110231 = v 1 from hv.val 1), (show c.nreg 110234 = v 4 from hv.val 4)] at S₂
  -- 2
  obtain ⟨c₃, k₃, e₃, hk₃, G₃⟩ := auto g2S_exec (P := P) e₂.wb_right
  obtain ⟨c₄, k₄, e₄, hk₄, R₄, rr₄, rm₄, o₄, S₄⟩ := auto emitStep_exec (P := P) S₂ e₃.wb_right G₃
    _
    _
    (by rw [(show c₂.nreg 110235 = v 5 from hv₂.val 5)]; grind) (by rw [(show c₂.nreg 110238 = v 8 from hv₂.val 8)]; grind)
  have hv₄ := hv₂.congr R₄
  rw [(show c₂.nreg 110235 = v 5 from hv₂.val 5), (show c₂.nreg 110238 = v 8 from hv₂.val 8)] at S₄
  -- 3
  obtain ⟨c₅, k₅, e₅, hk₅, G₅⟩ := auto g3S_exec (P := P) e₄.wb_right S₄.zero hv₄.six hv₄.k0
    (by rw [(show c₄.nreg 110233 = v 3 from hv₄.val 3), (show c₄.nreg 110237 = v 7 from hv₄.val 7)]; omega)
  rw [(show c₄.nreg 110232 = v 2 from hv₄.val 2), (show c₄.nreg 110236 = v 6 from hv₄.val 6), (show c₄.nreg 110233 = v 3 from hv₄.val 3), (show c₄.nreg 110237 = v 7 from hv₄.val 7)] at G₅
  obtain ⟨c₆, k₆, e₆, hk₆, R₆, rr₆, rm₆, o₆, S₆⟩ := auto emitStep_exec (P := P) S₄ e₅.wb_right G₅
    _
    _
    (hvW 2) (hvW 6)
  have hv₆ := hv₄.congr R₆
  -- 4
  obtain ⟨c₇, k₇, e₇, hk₇, G₇⟩ := auto g4S_exec (P := P) e₆.wb_right S₆.zero
    (by rw [(show c₆.nreg 110237 = v 7 from hv₆.val 7), (show c₆.nreg 110241 = v 11 from hv₆.val 11)]; omega)
  rw [(show c₆.nreg 110236 = v 6 from hv₆.val 6), (show c₆.nreg 110240 = v 10 from hv₆.val 10), (show c₆.nreg 110237 = v 7 from hv₆.val 7), (show c₆.nreg 110241 = v 11 from hv₆.val 11)] at G₇
  obtain ⟨c₈, k₈, e₈, hk₈, R₈, rr₈, rm₈, o₈, S₈⟩ := auto emitStep_exec (P := P) S₆ e₇.wb_right G₇
    _
    _
    (hvW 6) (hvW 10)
  have hv₈ := hv₆.congr R₈
  -- 5
  obtain ⟨c₉, k₉, e₉, hk₉, G₉⟩ := auto g5S_exec (P := P) e₈.wb_right S₈.zero
    (by rw [(show c₈.nreg 110233 = v 3 from hv₈.val 3), (show c₈.nreg 110241 = v 11 from hv₈.val 11)]; omega)
  rw [(show c₈.nreg 110232 = v 2 from hv₈.val 2), (show c₈.nreg 110240 = v 10 from hv₈.val 10), (show c₈.nreg 110233 = v 3 from hv₈.val 3), (show c₈.nreg 110241 = v 11 from hv₈.val 11)] at G₉
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀⟩ := auto emitStep_exec (P := P) S₈ e₉.wb_right G₉
    _
    _
    (hvW 2) (hvW 10)
  have ex : Exec P W spB c c₁₀ _ := e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;;
    e₈ ;; e₉ ;; e₁₀
  grind [spRam, fm5]

/-- **The special pairs.** -/
def spS : Stmt := spA ;; spB

/-- The registers written by `spS`. -/
def BSP (r : ℕ) : Bool := BSA r || BEm r

attribute [grind =] BSP

theorem spS_exec
    (h : ZEnv P W lo C N V c) (hR1 : c.nreg 110293 = R1)
    (hR2 : c.nreg 110294 = R2) (hc : c.nreg 110295 = c₀) (hlo : lo ≤ R1)
    (hroom : R1 + c₀ + 5 ≤ R2) (hRW : R2 + c₀ + 5 ≤ W) :
    runs P W spS c (3 * (5500 * (V.L + 1) + 262) + 200) c',
      (agreesOn r c' c, BSP r = false) ∧ (∀ r, BSP r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧
      c'.nreg 110295 = c₀ + (zipSp C P.sheared N).length ∧
      PInv c.nmem c'.nmem R1 R2 c₀ (zipSp C P.sheared N) ∧ ZEnv P W lo C N V c' := by
  obtain ⟨hL, -⟩ := h.mem
  have hA := hL.A
  have_hAW
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, s3, s7, s11, K6, KT, K2⟩ := spA_exec hw h
  have h₁ := h.of_BSA f₁
  set v : Fin 12 → ℕ := fun i => c₁.nreg (110230 + i) with hv
  have SV : SpVals c₁ (rT C) v := ⟨fun i => rfl, h₁.pk.six, h₁.pk.k0⟩
  have keep : agreesOn r c₁ c, 110293 ≤ r → r ≤ 110295 := by grind
  have ES : EmSt c₁.nmem R1 R2 c₀ [] c₁ := ⟨h₁.pk.one, h₁.pk.zero,
    by grind, by grind,
    by grind, PInv.nil _ _ _ _⟩
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, rm₂, o₂, ES₂⟩ := auto spB_exec (P := P) e₁.wb_right SV ES
    _ _ (by
      obtain ⟨a0, a1, a2, -⟩ := K6
      obtain ⟨b0, b1, b2, -⟩ := KT
      obtain ⟨d0, d1, d2, -⟩ := K2
      intro i; fin_cases i <;> simp [hv] <;> omega)
  rw [show (spRam (rT C) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
    (v 11)).filterMap id = zipSp C P.sheared N from (auto spRam_eq h.isNF h.simple _ (show KInfo C P.sheared N (κT C) (c₁.nreg 110234) (c₁.nreg 110235) (c₁.nreg 110236)
      (c₁.nreg 110237) by grind [κT]) (show KInfo C P.sheared N (2 * C.m + 6) (c₁.nreg 110238) (c₁.nreg 110239) (c₁.nreg 110240)
      (c₁.nreg 110241) by grind))] at ES₂
  have hm₁ := f₁.2.2.1
  rw [hm₁] at ES₂
  refine ⟨c₂, _, e₁ ;; e₂, by omega, fun r hr => ?_, fun r hr => ?_, by grind,
    by grind, ES₂.cnt, ES₂.inv, ?_⟩
  · simp only [BSP, Bool.or_eq_false_iff] at hr
    rw [r₂ r hr.2, f₁.1 r hr.1]
  · simp only [BSP, Bool.or_eq_false_iff] at hr
    rw [rr₂ r hr.2, f₁.2.1 r hr.1]
  · refine h₁.stable (fun r hr => r₂ r ?_) fun a ha => ?_
    · grind
    · rwd [ES₂.inv.2, hm₁]
