module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepClus

/-!
# Lemma 3.6 (WP-H), preprocessing part 25: the list of `D*`, the order by label, the ranks

* `dlS`: the flagged nodes `v < μ` (`FL[v] = 1`) in increasing order at the allocator (`60100`),
  their number in `60102` (an emission loop, `dlS_exec`);
* `ordS`: the nodes sorted by label (`sortCore` with both keys `LAB`, base in `60007`);
* `rkS`: the ranks `RK[ORD[i]] := i` (`60110`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleBook.BookData

@[expose] public section

/-! ## The list of `D*` -/

variable {P : Polygon} {W FL v μ A₀ LAB DL nD ORD RK X i A : ℕ} {c : Config}

/-- The flagged nodes as pairs `(v, v)`. -/
def flφ (m : ℕ → ℕ) (FL : ℕ) (v : ℕ) : Option (ℕ × ℕ) := if m (FL + v) = 1 then some (v, v) else none

/-- The body: the flag of node `60103`. -/
def flBody : Stmt :=
  block [.addN 60107 130004 60103, .loadN 60107 60107] ;;
    .ifLtN 60107 120011 (.instr (.constN 60104 0))
      (.ifLtN 120011 60107 (.instr (.constN 60104 0))
        (block [.constN 60104 1, .copyN 60105 60103]))

/-- The registers written by `flBody`. -/
def BFl (r : ℕ) : Bool := decide (r = 60104 ∨ r = 60105 ∨ r = 60107)

attribute [grind =] BFl

section
variable (hw : WordsBounded W c)
include hw

theorem flBody_exec
    (hFL : c.nreg 130004 = FL) (hv : c.nreg 60103 = v) (h1 : c.nreg 120011 = 1)
    (hW : FL + v ≤ W) :
    runs P W flBody c 8 c', FrameB BFl c c' ∧
      (flφ c.nmem FL v = none → c'.nreg 60104 = 0) ∧
      ∀ x, flφ c.nmem FL v = some x → c'.nreg 60104 = 1 ∧ c'.nreg 60105 = x.1 ∧
        c'.nreg 60105 = x.2 := by
  have hwr : wr BFl flBody = true := by decide
  suffices H : ∃ c' k, Exec P W flBody c c' k ∧ k ≤ 8 ∧
      (flφ c.nmem FL v = none → c'.nreg 60104 = 0) ∧
      ∀ x, flφ c.nmem FL v = some x → c'.nreg 60104 = 1 ∧ c'.nreg 60105 = x.1 ∧
        c'.nreg 60105 = x.2 by
    obtain ⟨c', k, ex, hk, a, b⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex hwr, a, b⟩
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.addN 60107 130004 60103, .loadN 60107 60107]) c 2 c₁,
    c₁.nreg 60107 = c.nmem (FL + v) ∧ keeps c₁ c [60107] ∧
      c₁.nmem = c.nmem := by
    exec_block
    all_goals grind
  have hW1 : 1 ≤ W := by have := hw.1 120011; omega
  have w₁ := e₁.wb_right
  have g1 : c₁.nreg 120011 = 1 := by grind
  unfold flφ
  by_cases hf : c.nmem (FL + v) = 1
  · simp only [hf, ite_true, reduceCtorEq, false_imp_iff, Option.some.injEq, true_and]
    obtain ⟨c₂, k₂, e₂, hk₂, a, b⟩ : runsEq P W (block [.constN 60104 1, .copyN 60105 60103]) c₁ 2 c₂,
      c₂.nreg 60104 = 1 ∧ c₂.nreg 60105 = v := by
      exec_block
      all_goals grind
    refine ⟨c₂, _, e₁ ;; auto .ifLtN_false _
      (auto .ifLtN_false), by omega, fun x hx => ?_⟩
    subst hx; exact ⟨a, b, b⟩
  · simp only [hf, ite_false, forall_const, reduceCtorEq, false_imp_iff, and_true]
    rcases Nat.lt_or_gt_of_ne hf with h | h
    · exact ⟨_, _, e₁ ;; auto .ifLtN_true _ (Exec.constN w₁ 60104 0 (Nat.zero_le _)), by omega,
        by config_simp⟩
    · exact ⟨_, _, e₁ ;; auto .ifLtN_false _
        (auto .ifLtN_true _ (Exec.constN w₁ 60104 0 (Nat.zero_le _))), by omega, by config_simp⟩

/-- **The list of `D*`.** -/
def dlS : Stmt :=
  block [.copyN 60100 9999, .addN 60101 60100 60034, .addN 9999 60101 60034,
      .constN 60102 0] ;;
    emitS 60103 60034 120011 60104 60105 60105 60100 60101 60102 60106 flBody

theorem dlS_exec
    (hμ : c.nreg 60034 = μ) (hFL : c.nreg 130004 = FL) (h1 : c.nreg 120011 = 1)
    (hAl : c.nreg 9999 = A₀) (hFA : FL + μ ≤ A₀) (hW : A₀ + 2 * μ ≤ W) :
    runs P W dlS c (μ * 18 + 7) c',
      (agreesOn r c' c, (r < 60100 ∨ 60107 < r) → r ≠ 9999) ∧
      (∀ r, BFl r = false → c'.rreg r = c.rreg r) ∧
      sameBelow A₀ c'.nmem c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output ∧
      c'.nreg 9999 = A₀ + 2 * μ ∧ c'.nreg 60100 = A₀ ∧
      c'.nreg 60102 = (emitted (flφ c.nmem FL) μ).length ∧
      PairsAt c'.nmem A₀ (A₀ + μ) (emitted (flφ c.nmem FL) μ) := by
  obtain ⟨c₁, k₁, e₁, hk₁, a100, a101, a99, a102, K₁⟩ : runsEq P W (block [.copyN 60100 9999, .addN 60101 60100 60034, .addN 9999 60101 60034,
        .constN 60102 0]) c 4 c₁,
    c₁.nreg 60100 = A₀ ∧ c₁.nreg 60101 = A₀ + μ ∧
      c₁.nreg 9999 = A₀ + 2 * μ ∧ c₁.nreg 60102 = 0 ∧
      keeps c₁ c [60100, 60101, 9999, 60102] ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  let J : Config → Prop := fun d => d.nreg 130004 = FL ∧ d.nreg 120011 = 1 ∧
    ∀ a, a < A₀ → d.nmem a = c.nmem a
  obtain ⟨c', k, ex, hk, r', rr', cnt, pairs, mem, rm, o, -⟩ := emitS_exec (P := P) (W := W)
    (ri := 60103) (rn := 60034) (r1 := 120011) (rf := 60104) (rv1 := 60105) (rv2 := 60105)
    (rR1 := 60100) (rR2 := 60101) (rc := 60102) (rt := 60106) (body := flBody) (B := BFl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (R1 := A₀) (R2 := A₀ + μ) (c₀ := 0) (n := μ) (κ := 8) J
    (by grind)
    (flφ c.nmem FL)
    (fun i d hi hJd hwd hri => by
      obtain ⟨d'⟩ := auto flBody_exec (P := P) hwd hJd.1 hri hJd.2.1
      grind [flφ])
    e₁.wb_right (by grind)
    (by grind)
    (by grind) a100 a101 a102
    (by omega) (by omega)
  simp only [Nat.add_zero, Nat.zero_add] at cnt pairs mem
  refine ⟨c', _, e₁ ;; ex, by omega, by grind, by grind,
    (by grind), by grind, by grind, ?_, ?_, cnt, pairs⟩
  all_goals grind

end

/-- **The facts of the list of `D*`.** -/
theorem dl_facts (m : ℕ → ℕ) (FL μ : ℕ) :
    (∀ i, i < (emitted (flφ m FL) μ).length →
      ((emitted (flφ m FL) μ).getD i (0, 0)).1 < μ ∧
        m (FL + ((emitted (flφ m FL) μ).getD i (0, 0)).1) = 1) ∧
    (∀ v, v < μ → m (FL + v) = 1 → ∃ i, i < (emitted (flφ m FL) μ).length ∧
      ((emitted (flφ m FL) μ).getD i (0, 0)).1 = v) ∧
    (emitted (flφ m FL) μ).length = ((Finset.range μ).filter fun v => m (FL + v) = 1).card := by
  set L := emitted (flφ m FL) μ with hL
  have hφ : ∀ j x, flφ m FL j = some x → x = (j, j) ∧ m (FL + j) = 1 := by grind [flφ]
  refine ⟨fun i hi => ?_, fun v hv hf => ?_, ?_⟩
  · obtain ⟨j⟩ := mem_emitted.1 (getD_mem hi)
    grind
  · have : (v, v) ∈ L := mem_emitted.2 ⟨v, hv, by grind [flφ]⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem this
    exact ⟨i, hi, by grind⟩
  · rw [← List.toFinset_card_of_nodup (auto emitted_nodup _ μ), show L.toFinset = ((Finset.range μ).filter fun v => m (FL + v) = 1).image (fun v => (v, v))
      by
        ext x
        simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · grind [emitted]
        · rintro ⟨j, ⟨hj, h'⟩, rfl⟩
          exact mem_emitted.2 ⟨j, hj, by grind [flφ]⟩]
    exact Finset.card_image_of_injective _ fun a b h => by grind

/-! ## The order by label and the ranks -/

/-- The inputs of the sort by label. -/
def ordPrep : Stmt := block [.copyN 60004 130005, .copyN 60005 130005, .copyN 60006 60034]

/-- The body of the ranks: address `RK + ORD[i]`, value `i`. -/
def rkBody : Stmt :=
  block [.addN 60111 60007 60112, .loadN 60111 60111, .addN 60113 60110 60111, .copyN 60114 60112]

/-- **The ranks.** -/
def rkS : Stmt := allocS 60110 60034 ;; scatS 60112 60034 120011 60113 60114 rkBody

/-- **The list of `D*`, the order by label and the ranks.** -/
def ordStage : Stmt := dlS ;; ordPrep ;; sortCore ;; rkS

/-- The facts of the order stage. -/
structure OrdFacts (m : ℕ → ℕ) (μ FL LAB DL nD ORD RK : ℕ) : Prop where
  dl : ∀ i, i < nD → m (DL + i) < μ ∧ m (FL + m (DL + i)) = 1
  dl_all : ∀ v, v < μ → m (FL + v) = 1 → ∃ i, i < nD ∧ m (DL + i) = v
  nD_eq : nD = ((Finset.range μ).filter fun v => m (FL + v) = 1).card
  ord_lt : ∀ i, i < μ → m (ORD + i) < μ
  ord_inj : ∀ i j, i < μ → j < μ → m (ORD + i) = m (ORD + j) → i = j
  ord_rk : ∀ u, u < μ → m (RK + u) < μ ∧ m (ORD + m (RK + u)) = u
  ord_sorted : ∀ i j, i ≤ j → j < μ → m (LAB + m (ORD + i)) ≤ m (LAB + m (ORD + j))

/-- The facts survive memories agreeing below a bound above all the arrays. -/
theorem OrdFacts.mono {m m' : ℕ → ℕ}
    (h : OrdFacts m μ FL LAB DL nD ORD RK) (hX : sameBelow X m' m)
    (hFL : FL + μ ≤ X) (hLAB : LAB + μ ≤ X) (hDL : DL + nD ≤ X) (hORD : ORD + μ ≤ X)
    (hRK : RK + μ ≤ X) : OrdFacts m' μ FL LAB DL nD ORD RK where
  dl i hi := by
    rwd [hX]; obtain ⟨a⟩ := h.dl i hi; grind
  dl_all v hv hf := by
    grind [dl_all]
  nD_eq := by
    rw [h.nD_eq]; congr 1; grind
  ord_lt i hi := by grind [ord_lt]
  ord_inj i j hi hj e := by
    grind [ord_inj]
  ord_rk u hu := by
    grind [ord_rk]
  ord_sorted i j hij hj := by
    have a := auto h.ord_lt i
    have b := h.ord_lt j hj
    grind [ord_sorted]

section
variable (hw : WordsBounded W c) (h7 : c.nreg 60007 = ORD)
include hw h7

theorem rkBody_exec
    (h10 : c.nreg 60110 = RK) (hi : c.nreg 60112 = i)
    (hb1 : ORD + i ≤ W) (hb2 : RK + c.nmem (ORD + i) ≤ W) :
    runs P W rkBody c 4 c', FrameB (fun r => decide (r = 60111 ∨ r = 60113 ∨ r = 60114)) c c' ∧
      c'.nreg 60113 = RK + c.nmem (ORD + i) ∧ c'.nreg 60114 = i := by
  suffices H : ∃ c' k, Exec P W rkBody c c' k ∧ k ≤ 4 ∧
      c'.nreg 60113 = RK + c.nmem (ORD + i) ∧ c'.nreg 60114 = i by
    obtain_c_3
  exec_block
  all_goals grind

theorem rkS_exec
    (hμ : c.nreg 60034 = μ) (h1 : c.nreg 120011 = 1)
    (hAl : c.nreg 9999 = A) (hOA : ORD + μ ≤ A) (hW : A + μ ≤ W)
    (hlt : ∀ t, t < μ → c.nmem (ORD + t) < μ) :
    runs P W rkS c (μ * 8 + 5) c',
      (agreesOn r c' c, (r < 60110 ∨ 60114 < r) → r ≠ 9999) ∧
      (∀ r, (r < 60110 ∨ 60114 < r) → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧ c'.output = c.output ∧
      c'.nreg 60110 = A ∧ c'.nreg 9999 = A + μ ∧
      c'.nmem = scat c.nmem (fun i => A + c.nmem (ORD + i)) (fun i => i) μ := by
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, rr₁⟩ := auto allocS_exec (P := P) hw (rb := 60110) _ hAl hμ _ hW
  have hm₁ := F₁.2.2.1
  obtain ⟨c', k, ex, hk, r', rr', mm, rm, o, -⟩ := scatS_exec (P := P)
    (ri := 60112) (rn := 60034) (r1 := 120011) (ra := 60113) (rv := 60114) (body := rkBody)
    (B := fun r => decide (r = 60111 ∨ r = 60113 ∨ r = 60114)) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun d => d.nreg 60007 = ORD ∧ d.nreg 60110 = A ∧ sameBelow A d.nmem c.nmem) A
    (by grind)
    (n := μ) (κ := 4) (fun i => A + c.nmem (ORD + i)) (fun i => i) (by omega)
    (fun i d hi hJd hwd hri => by
      obtain ⟨d'⟩ := auto rkBody_exec (P := P) hwd hJd.1 hJd.2.1
      grind)
    e₁.wb_right (by grind)
    (by grind) (by grind) (by omega)
  refine ⟨c', _, e₁ ;; ex, by nlinarith, fun r hr h9 => ?_, ?_, by grind⟩
  · rw [auto r' r,
      auto F₁.1 r]
  grind

end

/-- The band-`6` registers kept by `ordStage`. -/
def OKeep (r : ℕ) : Prop :=
  r < 60004 ∨ (60008 ≤ r ∧ r ≤ 60015) ∨ (60021 ≤ r ∧ r ≤ 60099) ∨ 60115 ≤ r

attribute [grind =] OKeep

set_option maxHeartbeats 4000000 in
theorem ordStage_exec (hw : WordsBounded W c)
 (hμ : c.nreg 60034 = μ) (hFL : c.nreg 130004 = FL)
    (hLAB : c.nreg 130005 = LAB) (h1 : c.nreg 120011 = 1) (hAl : c.nreg ALLOC = A₀)
    (hFA : FL + μ ≤ A₀) (hLA : LAB + μ ≤ A₀)
    (hroom : A₀ + 4 * μ + SortR.sortCost 20 μ ≤ W) :
    runs P W ordStage c (40 * μ + SortR.sortCost 20 μ + 40) c',
      FrameN dBands c c' ∧ A₀ ≤ c'.nreg ALLOC ∧
      c'.nreg ALLOC ≤ A₀ + 4 * μ + SortR.sortCost 20 μ ∧
      (agreesOn r c' c, bandOf r = 6 → OKeep r) ∧
      sameBelow A₀ c'.nmem c.nmem ∧
      c'.nreg 60100 + c'.nreg 60102 ≤ c'.nreg ALLOC ∧ c'.nreg 60007 + μ ≤ c'.nreg ALLOC ∧
      c'.nreg 60110 + μ ≤ c'.nreg ALLOC ∧
      OrdFacts c'.nmem μ FL LAB (c'.nreg 60100) (c'.nreg 60102) (c'.nreg 60007) (c'.nreg 60110) := by
  have_hAL
  have hAl' : c.nreg 9999 = A₀ := hAl
  -- 1. the list of `D*`
  obtain ⟨c₁, k₁, e₁, hk₁, r₁, rr₁, mem₁, rm₁, o₁, a99, a100, cnt, pairs⟩ :=
    auto dlS_exec (P := P)
  set L := emitted (flφ c.nmem FL) μ with hL
  have hLlen : L.length ≤ μ := emitted_length_le _ _
  -- 2. the inputs of the sort
  have b130005 : c₁.nreg 130005 = LAB := by grind
  have b60034 : c₁.nreg 60034 = μ := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, w4, w5, w6⟩ : runsEq P W ordPrep c₁ 3 c₂,
    FrameB (fun r => decide (60004 ≤ r ∧ r ≤ 60006)) c₁ c₂ ∧ c₂.nreg 60004 = LAB ∧
      c₂.nreg 60005 = LAB ∧ c₂.nreg 60006 = μ := by
    suffices H : ∃ c₂ k₂, Exec P W ordPrep c₁ c₂ k₂ ∧ k₂ = 3 ∧ c₂.nreg 60004 = LAB ∧
        c₂.nreg 60005 = LAB ∧ c₂.nreg 60006 = μ by
      obtain ⟨c₂, k₂, ex, hk, a, b, d⟩ := H
      exact ⟨c₂, k₂, ex, hk, auto exec_frameB, a, b, d⟩
    have w₁ := e₁.wb_right
    exec_block
    grind
  have hm₂ := F₂.2.2.1
  have c99 : c₂.nreg 9999 = A₀ + 2 * μ := by grind
  have c1 : c₂.nreg 120011 = 1 := by grind
  -- 3. the sort
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, al3a, al3b, R₃, sb₁, sb₂, hsort, hsurj, hlt⟩ :=
    auto sortCore_exec (P := P) e₂.wb_right
  rw [hAL] at al3a al3b
  set ORD := c₃.nreg 60007 with hORD
  set A₃ := c₃.nreg 9999 with hA₃
  have mem₃ : sameBelow (A₀ + 2 * μ) c₃.nmem c₁.nmem := fun a ha => by
    rw [auto F₃.2.2.1 a, hm₂]
  -- 4. the ranks
  have d34 : c₃.nreg 60034 = μ := by
    grind
  have d1 : c₃.nreg 120011 = 1 := by
    rwd [F₃.1, c1]
  obtain ⟨c₄, k₄, e₄, hk₄, r₄, rr₄, rm₄, o₄, v110, v99, mm₄⟩ := auto rkS_exec (P := P) e₃.wb_right
    (ORD := ORD) (A := A₃) rfl d34 d1 rfl
  have below₄ : sameBelow A₃ c₄.nmem c₃.nmem := fun a ha => by
    rw [mm₄, auto scat_below _ ha]
  have ex : Exec P W ordStage c c₄ _ := e₁ ;; e₂ ;; e₃ ;; e₄
  have K6 : agreesOn r c₄ c, bandOf r = 6 → OKeep r := by grind
  have g100 : c₄.nreg 60100 = A₀ := by
    grind
  have g102 : c₄.nreg 60102 = L.length := by
    grind
  have g7 : c₄.nreg 60007 = ORD := by grind
  have mem : sameBelow A₀ c₄.nmem c.nmem := by grind
  have hDL : ∀ i, i < L.length → c₄.nmem (A₀ + i) = (L.getD i (0, 0)).1 := fun i hi => by
    rwd [below₄, mem₃]; exact (pairs i hi).1
  have hORDm : ∀ t, t < μ → c₄.nmem (ORD + t) = c₃.nmem (ORD + t) := by grind
  obtain ⟨D1, D2, D3⟩ := dl_facts c.nmem FL μ
  refine ⟨c₄, _, ex, ?_, ?_, ?_, ?_, K6, mem, ?_, ?_, ?_, ?_⟩
  · omega
  · -- the frame
    grind [FrameN]
  · grind
  · grind
  · grind
  · grind
  · grind
  · rw [g100, g102, g7, v110]
    have hinj : ∀ t t', t < μ → t' < μ → c₃.nmem (ORD + t) = c₃.nmem (ORD + t') → t = t' :=
      fun t t' ht ht' e => auto inj_of_surj
    exact
      { dl := by grind
        dl_all := fun v hv hf => by
          rw [(show ∀ v, v < μ → c₄.nmem (FL + v) = c.nmem (FL + v) by grind) v hv] at hf
          obtain ⟨i⟩ := D2 v hv hf
          grind
        nD_eq := by
          rw [D3]; congr 1; grind
        ord_lt := by grind
        ord_inj := by grind
        ord_rk := fun u hu => by
          obtain ⟨t, ht, e⟩ := hsurj u hu
          have : c₄.nmem (A₃ + u) = t := by
            rw [mm₄, ← e]
            exact auto scat_at
          grind
        ord_sorted := fun i j hij hj => by
          have hs := hsort i j hij hj
          rwd [hORDm, hORDm j hj, auto below₄ (LAB + c₃.nmem (ORD + i)),
            auto below₄ (LAB + c₃.nmem (ORD + j))]
          simp only at hs
          rw [auto F₃.2.2.1 (LAB + c₃.nmem (ORD + i)),
            auto F₃.2.2.1 (LAB + c₃.nmem (ORD + j))]
          unfold PLe at hs; omega }
