module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmAux

/-!
# WP-F fusion assembly, part 28: the fusion driver

`fuseRun sw sB`: the query list of side `0`, the sweep of side `0`, the query list of side `1`,
the sweep of side `1`, the collection of the answers, the deduplication and `BuildNF`
(`fuseRun_exec`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs

@[expose] public section

variable {P : Polygon} {W κB : ℕ}

/-- The arguments of the deduplication. -/
def ddSet : Stmt := block [.copyN 70240 70156, .copyN 70241 70110]

/-- **The fusion driver.** -/
def fuseRun (sw sB : Stmt) : Stmt :=
  sideQ₀ ;; swStage sw 0 70150 70128 70153 ;; sideQ₁ ;;
    swStage sw 1 70151 70128 70155 ;; collectS ;; ddSet ;; ddRun ;;
      bldStage sB

theorem ddSet_exec (c : Config) (hw : WordsBounded W c) :
    runsEq P W ddSet c 2 c', c'.nreg 70240 = c.nreg 70156 ∧
      c'.nreg 70241 = c.nreg 70110 ∧ keeps c' c [70240, 70241] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  grind

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- **The fusion driver.** -/
theorem fuseRun_exec {sw sB : Stmt} {κs F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop}
    (hM : Meets sw (sweepBands ∪ oracleBands) (SwPre X Ok) SwPost (SwCost κs F))
    (hB : Meets sB {bBuild, bSort, bSign} BPre BPost (BCost κB)) (hloc : X.CapLocal)
 (c : Config) (hw : WordsBounded W c) {J : Merge.Junction} {H : Host}
    {N₁ N₂ : NF} (hF : FCtx P W J H N₁ N₂ (c.nreg ALLOC) c) (hP : FPre P X Ok J N₁ N₂ c)
    (hroom : c.nreg ALLOC + fuseκ κs κB (c.nreg 70006) * (N₁.nChords + N₂.nChords + 1) *
      (F (c.nreg 70005) + Nat.clog 2 (N₁.nChords + N₂.nChords + 1) + 1) ≤ W) :
    ∃ c' k N, Exec P W (fuseRun sw sB) c c' k ∧
      k ≤ fuseκ κs κB (c.nreg 70006) * (N₁.nChords + N₂.nChords + 1) *
        (F (c.nreg 70005) + Nat.clog 2 (N₁.nChords + N₂.nChords + 1) + 1) ∧
      Frame FB c c' k ∧ c.nreg ALLOC ≤ c'.nreg 70007 ∧
      NFWithin c'.nmem (c'.nreg 70007) (c'.nreg ALLOC) N ∧
      J.whole.model.IsNF P.sheared N ∧
      N.F J.whole.model P.sheared =
        J.fusion (N₁.F J.left.model P.sheared) (N₂.F J.right.model P.sheared) ∪
          J.glueChords ∧
      N.nChords ≤ 2 * (N₁.nChords + N₂.nChords) + 7 := by
  obtain_A
  obtain ⟨K₁, hK₁⟩ : ∃ x, N₁.nChords = x := by grind
  obtain ⟨K₂, hK₂⟩ : ∃ x, N₂.nChords = x := by grind
  obtain ⟨D, hD⟩ : ∃ x, c.nreg 70006 = x := by grind
  obtain ⟨γ, hγ⟩ : ∃ x, c.nreg 70005 = x := by grind
  rw [hK₁, hK₂, hD, hγ, hA] at hroom
  rw [hK₁, hK₂, hD, hγ]
  have hlen₁ : N₁.chords.length = K₁ := hK₁
  have hlen₂ : N₂.chords.length = K₂ := hK₂
  -- the budget
  obtain ⟨B₂, hB₂⟩ : ∃ x, x = κs D * (K₁ + K₂ + (2 * K₁ + 5) + 1) *
      (F γ + Nat.clog 2 (K₁ + K₂ + (2 * K₁ + 5) + 1) + 1) := by grind
  obtain ⟨B₄, hB₄⟩ : ∃ x, x = κs D * (K₁ + K₂ + (2 * K₂ + 3) + 1) *
      (F γ + Nat.clog 2 (K₁ + K₂ + (2 * K₂ + 3) + 1) + 1) := by grind
  obtain ⟨B₆, hB₆⟩ : ∃ x, x = SortR.sortCost 40 (2 * K₁ + 2 * K₂ + 8) := by grind
  obtain ⟨B₇, hB₇⟩ : ∃ x, x = κB * ((2 * K₁ + 2 * K₂ + 8) *
      (Nat.clog 2 (2 * K₁ + 2 * K₂ + 8) + 1) + 1) := by grind
  obtain ⟨T, hT⟩ : ∃ x, x = fuseκ κs κB D * (K₁ + K₂ + 1) *
      (F γ + Nat.clog 2 (K₁ + K₂ + 1) + 1) := by grind
  rw [← hT] at hroom
  rw [← hT]
  have hbud := auto fuse_total (κs := κs) (κB := κB) (D := D)
    (L₀ := 2 * K₁ + 5) (L₁ := 2 * K₂ + 3)
    (Kd := 2 * K₁ + 2 * K₂ + 8) (Fg := F γ) le_rfl le_rfl _ le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl
  rw [← hB₂, ← hB₄, ← hB₆, ← hB₇, ← hT] at hbud
  simp only [← Nat.add_assoc] at hbud
  -- 1. the query list of side `0`
  obtain ⟨c₁, k₁, v₁, v₀, t₁, t₀, k₀, e₁, hk₁, hk₁', lv₁, lv₀, lt₁, lt₀, lk₀, s₁, a₁, n₁, L₁,
      m₁, r₁, rr₁, rm₁, o₁, q05, q08, R₁, pv₁, pv₀, pt₁, pt₀, pk₀, nk₀⟩ :=
    auto sideQ₀_exec c
  rw [hK₁] at hk₁
  obtain ⟨L₀, hL₀⟩ : ∃ l, l = endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀) := by grind
  rw [← hL₀] at hk₁' a₁ n₁ L₁
  have hL₀l : L₀.length ≤ 2 * K₁ + 5 := by
    grind [endQL]
  have F₁ := auto frame_side (Or.inl rfl)
  have hF₁ : FCtx P W J H N₁ N₂ A c₁ := by
    rw [← hA]; exact auto hF.keep fun r h1 h2 => r₁ r (auto bside_lo (Or.inl rfl))
  have hP₁ :=
    hP.keep hloc (fun r h1 h2 => r₁ r (auto bside_lo (Or.inl rfl))) F₁
  have e06₁ : c₁.nreg 70006 = D := by rwd [r₁, hD]
  have e05₁ : c₁.nreg 70005 = γ := by rwd [r₁, hγ]
  have ok₀ := side₀_ok J P.sheared hF.is₁ pv₁ pv₀ pt₁ pt₀ pk₀ nk₀
  rw [← hL₀] at ok₀
  -- 2. the sweep of side `0`
  have mono₂ := sweepc_mono (κs D) (K₁ + K₂) (F γ) hL₀l
  rw [← hB₂] at mono₂
  obtain ⟨c₂, k₂, R₀, e₂, hk₂, hR₀l, hRB₀, hRB₀', hR₀, sees₀, F₂, g₂, n₂⟩ :=
    auto swStage_exec hM c₁ e₁.wb_right hF₁ hP₁ (S := 70150) (RB := 70153)
      _ _ _ _ _ n₁
      _ _ _ _
      fun q hq => (ok₀ q hq).2
  rw [e06₁, e05₁, hK₁, hK₂] at hk₂
  have g₂' : agreesOn r c₂ c₁, 70000 ≤ r → r < 70152 := fun r h1 h2 =>
    auto g₂ r
  have hF₂ := auto hF₁.keep _
    (fun a ha => auto F₂.2.2.1 a) F₂.2.2.2.2.2.1
  obtain ⟨c₃, k₃, t'₁, t'₀, k₁', e₃, hk₃, hk₃', lt'₁, lt'₀, lk₁, s₃, a₃, n₃, L₃, m₃, r₃, rr₃, rm₃,
      o₃, q305, q308, pt'₁, pt'₀, pk₁, nk₁⟩ :=
    auto sideQ₁_exec c₂ e₂.wb_right hF₂ (R₁.keep fun r h => auto g₂' r)
  rw [hK₂] at hk₃
  obtain ⟨L₁', hL₁'⟩ : ∃ l, l = endQL N₂.chords ++ (t'₁ ++ t'₀ ++ k₁') := by grind
  rw [← hL₁'] at hk₃' a₃ n₃ L₃
  have hL₁l : L₁'.length ≤ 2 * K₂ + 3 := by
    rw [hL₁']; simp only [List.length_append, endQL_length, NF.nChords] at *; omega
  have F₃ := auto frame_side (Or.inr rfl)
  have hF₃ := auto hF₂.keep
    fun r h1 h2 => r₃ r (auto bside_lo (Or.inr rfl))
  have ok₁ := side₁_ok J P.sheared hF.is₂ pt'₁ pt'₀ pk₁ nk₁
  rw [← hL₁'] at ok₁
  have e06₃ : c₃.nreg 70006 = D := by
    rwd [r₃, g₂', e06₁]
  have e05₃ : c₃.nreg 70005 = γ := by
    rwd [r₃, g₂', e05₁]
  -- 4. the sweep of side `1`
  have mono₄ := sweepc_mono (κs D) (K₁ + K₂) (F γ) hL₁l
  rw [← hB₄] at mono₄
  have al₂ := F₂.2.2.2.2.2.2
  have al₂' := F₂.2.2.2.2.2.1
  obtain ⟨c₄, k₄, R₁', e₄, hk₄, hR₁l, hRB₁, hRB₁', hR₁, sees₁, F₄, g₄, n₄⟩ :=
    auto swStage_exec hM c₃ e₃.wb_right hF₃ ((auto hP₁.keep hloc _ F₂).keep hloc (fun r h1 h2 => r₃ r (auto bside_lo (Or.inr rfl))) F₃) (S := 70151) (RB := 70155)
      _ _ _ _ _ n₃
      _ _ (fun q hq => (ok₁ q hq).1)
      (fun _ => ⟨_, by rw [hL₁', endQL_eq], by simp only [List.length_append]; omega⟩)
      fun q hq => (ok₁ q hq).2
  rw [e06₃, e05₃, hK₁, hK₂] at hk₄
  have g₄' : agreesOn r c₄ c₃, 70000 ≤ r → r < 70154 := fun r h1 h2 =>
    auto g₄ r
  have al₄ := F₄.2.2.2.2.2.2
  have al₄' := F₄.2.2.2.2.2.1
  -- the lists at `c₄`
  have mem24 : sameBelow (c₂.nreg ALLOC) c₄.nmem c₂.nmem := fun a ha => by
    rwd [F₄.2.2.1, m₃ a ha]
  have x50 : c₄.nreg 70150 = A := by
    rwd [g₄', r₃, g₂',
      s₁, hA]
  have x52 : c₄.nreg 70152 = L₀.length := by
    rw [auto g₄', r₃ _ (by decide)]; omega
  have x53 : c₄.nreg 70153 = c₂.nreg 70153 := by
    rwd [g₄', r₃]
  have x51 : c₄.nreg 70151 = c₂.nreg ALLOC := by grind
  obtain ⟨c₅, k₅, e₅, hk₅, s₅, n₅, a₅, L₅, F₅, r₅⟩ := auto collectS_exec (P := P) c₄ e₄.wb_right _ _
    (by rw [x50, ← hA]; exact chordList_agree L₁ a₁.symm.le fun a ha => by
                            rw [auto F₄.2.2.1 a, auto m₃ a, F₂.2.2.1 a ha])
    x52 (by rw [x53]; exact resultList_agree hR₀ (by omega) mem24) hR₀l
    _ _
    (by rw [x51]; exact (chordList_agree (E := c₃.nreg ALLOC) L₃ a₃.symm.le
          fun a ha => F₄.2.2.1 a ha))
  obtain ⟨C, hC⟩ : ∃ l, l = collectQ L₀ R₀ ++ collectQ L₁' R₁' := by grind
  rw [← hC] at n₅ a₅ L₅
  have hCl : C.length ≤ L₀.length + L₁'.length := by
    rw [hC, List.length_append]
    have := collectQ_length_le L₀ R₀; have := collectQ_length_le L₁' R₁'; omega
  have al₅ := F₅.2.2.2.2.2.2
  -- 6. the arguments of the deduplication
  obtain ⟨c₆, k₆, e₆, hk₆, t40, t41, tr₆, tm₆, trr₆, trm₆, to₆⟩ := ddSet_exec (P := P) c₅ e₅.wb_right
  have a₆ : c₆.nreg ALLOC = c₅.nreg ALLOC := auto tr₆
  have hdd := sortc_mono 40 (show C.length ≤ 2 * K₁ + 2 * K₂ + 8 by omega)
  rw [← hB₆] at hdd
  obtain ⟨c₇, k₇, e₇, hk₇, F₇, keep₇, h42a, h42b, Dl, hDL, hDc, hDlen, hDmem, hDnd⟩ :=
    auto ddRun_exec (P := P) c₆ e₆.wb_right (T := c₄.nreg ALLOC) (K := C.length) _
      _ _
      (by
        unfold ddCost
        grind)
  unfold ddCost at hk₇
  have w₇ := e₇.wb_right
  rw [show tlist c₆.nmem (c₄.nreg ALLOC) C.length = C by rw [tm₆]; exact tlist_eq L₅] at hDmem
  have al₇ := F₇.2.2.2.2.2.2
  -- the context at `c₇`
  obtain ⟨-, -, -, -, sdw, sww⟩ := (auto (hF₃.keep (fun r h1 h2 => auto g₄' r)
        (fun a ha => auto F₄.2.2.1 a) al₄').keep
      (fun r h1 h2 => by
        rw [auto keep₇ r, auto tr₆ r, auto r₅ r _
          _ (by unfold ALLOC; omega)])
      fun a ha => by
        rw [F₇.2.2.1 a (by rw [a₆, a₅]; omega), tm₆, auto F₅.2.2.1 a]).side
  -- the chord list
  obtain ⟨hcap, hk01⟩ := auto capAns_of J P.sheared
  have hCov := (cover_of J P.sheared hF.is₁ hF.is₂
    (⟨pv₁, pv₀, pt₁, pt₀, pt'₁, pt'₀, hcap⟩ : PtLists J P.sheared v₁ v₀ t₁ t₀ k₀ t'₁ t'₀ k₁')).1
  rw [← hL₀, ← hL₁'] at hCov
  obtain ⟨hok, hset, hDL'⟩ := fuseList_ok J P.sheared hF.simple
    (OracleR.distinctHeights_of_goodEnv hF.good) hF.gen hF.is₁.1 hF.is₂.1 ⟨hR₀l, hR₁l, sees₀, sees₁, ok₀, ok₁⟩ hCov
    (fun x => by rw [hDmem, hC]) hDnd
  -- 8. the normal form
  have hbl := nlogc_mono κB (show Dl.length ≤ 2 * K₁ + 2 * K₂ + 8 by omega)
  rw [← hB₇] at hbl
  obtain ⟨c₈, k₈, N, e₈, hk₈, h07, hNW, hIs, hNmap, F₈, -⟩ := bldStage_exec hB c₇ w₇ hF.good hF.hw
    sww sdw hF.simple hDL hDc (by rw [hDc] at h42b; exact h42b) hok
    (by rw [a₆, a₅] at al₇; rw [a₁, hA] at al₂; rw [a₃] at al₄; omega)
  have hcost := fuse_total (κs := κs) (κB := κB) (D := D) (K₁ := K₁) (K₂ := K₂)
    (L₀ := L₀.length) (L₁ := L₁'.length) (Kc := C.length) (Kd := Dl.length) (Fg := F γ)
    (k₆ := k₆ + k₇) (k₇ := k₈) hL₀l hL₁l hCl hDlen hk₁ hk₂ hk₃ hk₄ hk₅
    (by simp only [← Nat.add_assoc]; omega) hk₈
  rw [← hT] at hcost
  have eL₀ : L₀.length = 2 * K₁ + v₁.length + v₀.length + t₁.length + t₀.length + k₀.length := by
    rw [hL₀]; simp only [List.length_append, endQL_length, hlen₁]; ring
  have eL₁ : L₁'.length = 2 * K₂ + t'₁.length + t'₀.length + k₁'.length := by
    rw [hL₁']; simp only [List.length_append, endQL_length, hlen₂]; ring
  have hNl : N.chords.length = Dl.length := by rw [← hNmap, List.length_map]
  refine ⟨c₈, _, N, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, by omega, ftrF F₁ (ftrF F₂ (ftrF F₃ (ftrF F₄ (ftrF F₅ (ftrF ⟨fun r hr ha => tr₆ r (fun h => hr (by rw [h]; exact band7))
          fun h => hr (by rw [h]; exact band7), by grind, by grind,
        (by grind), to₆, by omega, by omega⟩ (ftrF (auto F₇.mono)
        F₈)))))), ?_, hNW, hIs, ?_, ?_⟩
  · have := F₇.2.2.2.2.2.1
    rw [a₆, a₅] at this; rw [a₃] at al₄'; rw [a₁] at al₂'
    omega
  · rw [← hset]
    ext x
    simp only [NF.F, Set.mem_ofPred_eq]
    constructor
    · rintro_r
      exact ⟨(r.h, r.lp, r.rp), by rw [← hNmap]; exact List.mem_map_of_mem hr, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← hNmap] at hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
      exact ⟨r, hr, rfl⟩
  · unfold NF.nChords
    omega
