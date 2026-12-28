module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildPhaseB

/-!
# WP-C (BuildNF), RAM part 25: the empty chord list

For `K = 0`, `buildNF` is the normal form of the root region alone: one arc `(0, 0)` (the whole
walk) whose weight is the number of counted edges (`arcWt_self`).  `zeroCase` writes it at
`H = ALLOC` (24 words) — `zeroCase_exec`.
-/

namespace Chazelle.Core

open Set
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {lo hi H hd D : ℕ} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {m : ℕ → ℕ}

/-- **The weight of the full arc** `(x, x)` is the number of counted edges. -/
theorem Model.arcWt_self (M : Model)
    (hc : ∀ p, p < M.W.n → (M.counted p ↔ lo ≤ p ∧ p < hi)) (hhi : hi ≤ M.W.n) (x : ℝ) :
    M.arcWt x x = hi - lo := by
  unfold Model.arcWt
  rw [show {p : ℕ | p < M.W.n ∧ M.counted p ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      sideInArc x x (p + t)} = ↑(Finset.Ico lo hi) by
      ext p
      simp only [mem_ofPred_eq, Finset.coe_Ico, mem_Ico]
      rw [Model.mem_arcEdges_iff, ite_eq_right (lt_irrefl x)]
      grind, ncard_coe_finset, Nat.card_Ico]

namespace BuildRam

open Machine Machine.Stmt Programs NFLoc

/-- The normal form for `K = 0`. -/
def zeroCase : Stmt :=
  block [.copyN 44000 9999, .constN 44030 24, .addN 9999 9999 44030] ;; lohiS ;;
    block [.constN 44033 1, .copyN 44031 44000,
      .constN 44032 0, .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44032 1, .storeN 44031 44032, .addN 44031 44031 44033,
      .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44034 12, .addN 44032 44000 44034, .storeN 44031 44032,
      .addN 44031 44031 44033,
      .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44034 17, .addN 44032 44000 44034, .storeN 44031 44032,
      .addN 44031 44031 44033,
      .constN 44034 22, .addN 44032 44000 44034, .storeN 44031 44032,
      .addN 44031 44031 44033,
      .constN 44034 23, .addN 44032 44000 44034, .storeN 44031 44032,
      .addN 44031 44031 44033,
      .copyN 44032 44000, .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44032 0, .storeN 44031 44032, .addN 44031 44031 44033,
      .copyN 44032 44000, .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44032 0, .storeN 44031 44032, .addN 44031 44031 44033,
      .storeN 44031 44032, .addN 44031 44031 44033,
      .storeN 44031 44032, .addN 44031 44031 44033,
      .storeN 44031 44032, .addN 44031 44031 44033,
      .storeN 44031 44032, .addN 44031 44031 44033,
      .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44032 1, .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44032 0, .storeN 44031 44032, .addN 44031 44031 44033,
      .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44032 1, .storeN 44031 44032, .addN 44031 44031 44033,
      .copyN 44032 44021, .storeN 44031 44032, .addN 44031 44031 44033,
      .constN 44032 0, .storeN 44031 44032, .addN 44031 44031 44033,
      .storeN 44031 44032,
      .copyN 40003 44000]

/-- The 24 words written by `zeroCase` at `H`. -/
def zeroW (H wt : ℕ) (f : ℕ) : ℕ :=
  if f = 1 ∨ f = 2 ∨ f = 17 ∨ f = 20 then 1 else if f = 3 ∨ f = 4 then H + 12
  else if f = 5 then H + 17 else if f = 6 then H + 22 else if f = 7 then H + 23
  else if f = 8 ∨ f = 10 then H else if f = 21 then wt else 0

attribute [grind =] zeroW

theorem zeroW_eq (H wt f : ℕ) (hf : f < 24) : zeroW H wt f =
    [0, 1, 1, H + 12, H + 12, H + 17, H + 22, H + 23, H, 0, H, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, wt,
      0, 0].getD f 0 := by
  unfold zeroW
  interval_cases f <;> simp

/-- **The layout for `K = 0`.** -/
theorem nfAt_zero {M : Model} {Q : Polygon}
    (hL : L.length = 0)
    (hm : ∀ f, f < 24 → m (H + f) =
      zeroW H (BuildNF.regWt M Q L E 0) f) :
    NFAt m H (BuildNF.buildNF M Q L E) := by
  have hL' := List.length_eq_zero_iff.1 hL
  subst hL'
  have v : ∀ f, f < 24 → m (H + f) = [0, 1, 1, H + 12, H + 12, H + 17, H + 22, H + 23, H, 0, H, 0,
      0, 0, 0, 0, 0, 1, 0, 0, 1, BuildNF.regWt M Q [] E 0, 0, 0].getD f 0 := fun f hf => by
    grind [zeroW_eq]
  have e0 : m H = 0 := auto v 0
  have e13 : m (H + 13) = 0 := by grind
  have e14 : m (H + 14) = 0 := by grind
  have e15 : m (H + 15) = 0 := by grind
  have e16 : m (H + 16) = 0 := by grind
  have hA : BuildNF.arcList M Q [] E = [⟨0, ⟨0, 0⟩, ⟨0, 0⟩⟩] := by
    unfold BuildNF.arcList; simp
  refine_i
  · grind [BuildNF.buildNF]
  · grind [BuildNF.buildNF]
  · grind [BuildNF.buildNF]
  · grind [BuildNF.buildNF]
  · grind [BuildNF.buildNF]
  · simp [BuildNF.buildNF] at hi
  · have hj' : j = 0 := by
      grind [BuildNF.buildNF]
    subst hj'
    grind [NF.arc, BuildNF.buildNF]
  · have hr' : r = 0 := by simpa [BuildNF.buildNF] using hr
    subst hr'
    rw [show m (H + 5) = H + 17 by grind, (show (BuildNF.buildNF M Q [] E).region 0 =
        ⟨BuildNF.regArcs M Q [] E 0, BuildNF.regChords M Q [] E 0, BuildNF.regWt M Q [] E 0⟩ by
          rfl), show BuildNF.regArcs M Q [] E 0 = [0] by
        unfold BuildNF.regArcs; rw [hA]; decide, show BuildNF.regChords M Q [] E 0 = [] by
        unfold BuildNF.regChords; simp]
    simp only [Nat.mul_zero, Nat.add_zero]
    refine ⟨?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · grind
    · grind
    · grind
    · simp only [List.length_singleton, Nat.lt_one_iff] at ht
      subst ht
      rw [show m (H + 7) = H + 23 by grind, show H + 17 + 1 = H + 18 from rfl, show m (H + 18) = 0 by grind, Nat.add_zero, Nat.add_zero,
        show H + 23 = H + 23 from rfl, show m (H + 23) = 0 by grind]; rfl
    · simp at ht
  · have hj' : j = 0 := by
      grind [BuildNF.buildNF]
    subst hj'
    grind [BuildNF.buildNF]
  all_goals grind [BuildNF.buildNF]

/-- The stores of `zeroCase`. -/
def zeroStores : Stmt :=
  match zeroCase with
  | .seq _ (_ ;; s) => s
  | _ => .skip

theorem zeroCase_eq : zeroCase = block [.copyN 44000 9999, .constN 44030 24,
    .addN 9999 9999 44030] ;; lohiS ;; zeroStores := rfl

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
theorem zeroStores_exec (d : Config) (hw : WordsBounded W d)
    (hH : d.nreg 44000 = H) (hhd : d.nreg 44021 = hd) (hW : H + 24 ≤ W) :
    ∃ d' k, Exec P W zeroStores d d' k ∧ k ≤ 90 ∧ 24 ≤ k ∧ d'.nreg 40003 = H ∧
      (agreesOn r d' d, (r < 44031 ∨ 44034 < r) → r ≠ 40003) ∧
      (∀ f, f < 24 → d'.nmem (H + f) = zeroW H hd f) ∧
      (∀ a, (a < H ∨ H + 24 ≤ a) → d'.nmem a = d.nmem a) := by
  unfold zeroStores zeroCase
  simp only
  exec_block
  all_goals first
    | (config_simp; simp (config := { failIfUnchanged := false }) only [hH]; omega)
    | skip
  refine ⟨by omega, by omega, ?_, fun r h1 h2 => ?_, fun f hf => ?_, fun a ha => ?_⟩ <;>
    config_simp
  · omega
  · simp_disch_4
  · simp only [hH, hhd, upd_apply]
    rw [auto zeroW_eq]
    interval_cases f <;> ifs_omega <;> rfl
  · simp only [hH, upd_apply]
    ifs_omega

end exec

theorem regWt_zero {M : Model} {P : Polygon}
    (hL : L.length = 0) (hM : ModelDescAt m D P.sheared M) :
    BuildNF.regWt M P.sheared L E 0 = hdOf m D P.n := by
  have hL' := List.length_eq_zero_iff.1 hL
  subst hL'
  have hA : BuildNF.arcList M P.sheared [] E = [⟨0, ⟨0, 0⟩, ⟨0, 0⟩⟩] := by
    unfold BuildNF.arcList; simp
  obtain ⟨hc, hhi⟩ := countedIv hM
  unfold BuildNF.regWt
  rw [show BuildNF.regArcs M P.sheared [] E 0 = [0] by
      grind [BuildNF.regArcs], hA]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.getD_cons_zero]
  unfold BuildNF.arcW
  rw [M.arcWt_self hc hhi, hdOf_eq]
  omega

section exec

variable {P : Polygon} {W : ℕ}

theorem wr_zeroCase : wrM BphaseB zeroCase = true := by decide

/-- **The empty chord list.** -/
theorem zeroCase_exec (hWn : hostWords P.n ≤ W) (c : Config) (hw : WordsBounded W c)
    {M : Model} (hL : L.length = 0)
    (hD : c.nreg 40000 = D) (hH : c.nreg 9999 = H) (hwf : ModelDescWF P H c.nmem D)
    (hM : ModelDescAt c.nmem D P.sheared M) (hroom : H + 24 ≤ W) :
    ∃ c' k, Exec P W zeroCase c c' k ∧ k ≤ 110 ∧ 24 ≤ k ∧ WordsBounded W c' ∧
      FrameM BphaseB c c' ∧ c'.nreg 40003 = H ∧ c'.nreg 9999 = H + 24 ∧
      sameBelow H c'.nmem c.nmem ∧
      NFWithin c'.nmem H (c'.nreg 9999) (BuildNF.buildNF M P.sheared L E) := by
  obtain ⟨hDW, hCW⟩ := auto locChainWF_of hwf _ hWn
  obtain ⟨c₁, k₁, x₁, hk₁, v1, v2, g₁, mm₁⟩ : runsEq P W (block [.copyN 44000 9999,
      .constN 44030 24, .addN 9999 9999 44030]) c 3 c₁,
    c₁.nreg 44000 = H ∧
      c₁.nreg 9999 = H + 24 ∧ keeps c₁ c [44000, 44030, 9999] ∧
      c₁.nmem = c.nmem := by
    exec_block
    · omega
    · grind
    · refine_rfl_2
      all_goals grind
  obtain ⟨c₂, k₂, x₂, hk₂, l1, l2, l3, l4⟩ := auto lohiS_exec (P := P) c₁ x₁.wb_right (D := D)
    _
    (by rw [mm₁]; exact twice_m_le hM hCW)
  rw [mm₁] at l1 l2 l3
  obtain ⟨c₃, k₃, x₃, hk₃, hk₃', v40003, g₃⟩ := auto zeroStores_exec (P := P) c₂ x₂.wb_right _ l2 hroom
  have X : Exec P W zeroCase c c₃ (k₁ + (k₂ + k₃)) := by
    exact x₁ ;; x₂ ;; x₃
  refine ⟨c₃, _, X, by omega, by omega, x₃.wb_right, exec_frameM X wr_zeroCase, v40003, by grind,
    by grind, ?_⟩
  intro m' hm'
  grind [nfAt_zero, regWt_zero]
