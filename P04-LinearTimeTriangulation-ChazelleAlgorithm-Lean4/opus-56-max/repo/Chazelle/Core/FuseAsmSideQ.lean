module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmSide

/-!
# WP-F fusion assembly, part 22: the query lists of the two sides (driver pieces)

`sideQ₀` writes `endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)` (base in `70150`) and
computes the cap data; `sideQ₁` writes `endQL N₂.chords ++ (t'₁ ++ t'₀ ++ k₁)` (base in
`70151`), using the cap data.
-/

namespace Chazelle.Core.FuseAsm

open Machine Programs

@[expose] public section

variable {r W A : ℕ} {P : Polygon} {J : Merge.Junction} {H : Host} {N₁ N₂ : NF}

/-- The query list of side `0`. -/
def sideQ₀ : Stmt :=
  endPart 70150 70003 ;; vtxPts 70000 2 ;; vtxPts 70000 3 ;; capS ;; capQ₀

/-- The query list of side `1`. -/
def sideQ₁ : Stmt := endPart 70151 70004 ;; vtxPts 70001 3 ;; capQ₁

/-- The registers written by the side stages. -/
def Bside (S r : ℕ) : Bool := Bend S r || Bpt r || Bcs r

/-- The cost bound of `sideQ₀`. -/
def sq0Cost (K : ℕ) : ℕ := 22 * K + 200000

/-- The cost bound of `sideQ₁`. -/
def sq1Cost (K : ℕ) : ℕ := 22 * K + 120000

attribute [grind =] Bside sq0Cost sq1Cost

theorem bcs_lo (h1 : 70000 ≤ r) (h2 : r < 70120) : Bcs r = false := by
  grind

theorem bpt_cap (h : r = 70126 ∨ (70140 ≤ r ∧ r < 70144)) : Bpt r = false := by
  grind

section
variable (c : Config) (hw : WordsBounded W c) (hF : FCtx P W J H N₁ N₂ A c)
include hw hF

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem sideQ₀_exec
    (hroom : c.nreg ALLOC + sq0Cost N₁.nChords ≤ W) :
    ∃ c' k v₁ v₀ t₁ t₀ k₀, Exec P W sideQ₀ c c' k ∧ k ≤ sq0Cost N₁.nChords ∧
      3 * (endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)).length ≤ k ∧
      v₁.length ≤ 1 ∧ v₀.length ≤ 1 ∧ t₁.length ≤ 1 ∧ t₀.length ≤ 1 ∧ k₀.length ≤ 1 ∧
      c'.nreg 70150 = c.nreg ALLOC ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * (endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)).length ∧
      c'.nreg 70128 = (endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)).length ∧
      ChordListAt c'.nmem (c.nreg ALLOC) (endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bside 70150 r = false) ∧
      (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ c'.nreg 70105 = 1 ∧ c'.nreg 70108 = 0 ∧ CapRegs P J c' ∧
      PtAns J P.sheared 0 (J.whole.vertex J.m₁) 1 v₁ ∧
      PtAns J P.sheared 0 (J.whole.vertex J.m₁) (-1) v₀ ∧
      PtAns J P.sheared 0 (J.whole.vertex J.left.topIdx) 1 t₁ ∧
      PtAns J P.sheared 0 (J.whole.vertex J.left.topIdx) (-1) t₀ ∧
      (SharedExtremum J → ¬ NearU J → PtAns J P.sheared 0 J.capOrigin J.capDir k₀) ∧
      (¬ (SharedExtremum J ∧ ¬ NearU J) → k₀ = []) := by
  have hG := hF.good
  have hHW := hF.hw
  unfold sq0Cost at hroom
  rw [← Nat.add_assoc] at hroom
  obtain_A₀
  -- the chord-end queries
  obtain ⟨c₁, k₁, e₁, hk₁, hk₁', s₁, a₁, n₁, o05, o08, L₁, m₁, r₁⟩ :=
    auto endPart_exec c hw (Or.inl rfl) (Or.inl rfl) hF.nf₁ hF.le
      hF.is₁
  have hF₁ := auto hF.keep _ fun a ha => m₁ a (by have := hF.le; omega)
  obtain ⟨sd0, sw0, -⟩ := hF₁.side
  obtain ⟨pre, hpre⟩ : ∃ l, l = endQL N₁.chords := by grind
  have hlenpre : pre.length = 2 * N₁.nChords := by grind [endQL, NF.nChords]
  rw [← hpre] at a₁ n₁ L₁ ⊢
  -- the shared vertex
  obtain ⟨c₂, k₂, v₁, v₀, e₂, hk₂, hk₂', hv₁, hv₀, a₂, n₂, L₂, m₂, r₂, rr₂, rm₂, ou₂, pv₁, pv₀⟩ :=
    auto vtxPts_exec c₁ e₁.wb_right hG hHW _ _ sw0 J 0
      sd0 hF.simple (kk := J.m₁) sd0.2.2.2.1 (by show J.m₁ ≤ J.m₁; omega) o05 o08
      (LB := A₀) _ n₁
  have hF₂ := auto hF₁.keep _ fun a ha => m₂ a (by have := hF₁.le; omega)
  obtain ⟨sd0', sw0', -⟩ := hF₂.side
  -- the top of `C₁`
  obtain ⟨c₃, k₃, t₁, t₀, e₃, hk₃, hk₃', ht₁, ht₀, a₃, n₃, L₃, m₃, r₃, rr₃, rm₃, ou₃, pt₁, pt₀⟩ :=
    auto vtxPts_exec c₂ e₂.wb_right hG hHW _ _ sw0' J 0
      sd0' hF.simple (kk := J.left.topIdx) sd0'.2.2.2.2.1 J.left.topIdx_le
  have hF₃ := auto hF₂.keep _ fun a ha => m₃ a (by have := hF₂.le; omega)
  obtain ⟨sd0'', sw0'', -, -, sdw'', sww''⟩ := hF₃.side
  -- the cap data
  obtain ⟨c₄, k₄, e₄, hk₄, R₄, m₄, r₄, rr₄⟩ := auto capS_exec c₃ e₃.wb_right hG hHW J hF.gen
    sww'' sdw'' sd0''
    (by have h5 := sw0''.1; grind)
  have a₄ : c₄.nreg ALLOC = c₃.nreg ALLOC := by grind
  obtain ⟨sd0₄, sw0₄, -⟩ := (auto hF₃.keep fun r h1 h2 => r₄ r (auto bcs_lo)).side
  -- the cap query
  obtain ⟨c₅, k₅, k₀, e₅, hk₅, hk₅', hk₀, a₅, n₅, L₅, m₅, r₅, rr₅, rm₅, ou₅, pk₀, nk₀⟩ :=
    auto capQ₀_exec c₄ e₄.wb_right hG hHW J hF.simple hF.gen sw0₄ sd0₄ R₄
      _
      _
      (LB := A₀) (pre := pre ++ v₁ ++ v₀ ++ t₁ ++ t₀)
  refine ⟨c₅, _, v₁, v₀, t₁, t₀, k₀, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, ?_, ?_, hv₁, hv₀, ht₁, ht₀, hk₀, ?_, ?_, ?_, ?_,
    fun a ha => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, pv₁, pv₀, pt₁, pt₀,
    pk₀, nk₀⟩
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · rwd [r₅, r₄, r₃, r₂, o05]
  · rwd [r₅, r₄, r₃, r₂, o08]
  · exact R₄.keep fun r h1 => r₅ r (bpt_cap h1)

set_option maxHeartbeats 16000000 in
theorem sideQ₁_exec
    (hR : CapRegs P J c) (hroom : c.nreg ALLOC + sq1Cost N₂.nChords ≤ W) :
    ∃ c' k t₁ t₀ k₁, Exec P W sideQ₁ c c' k ∧ k ≤ sq1Cost N₂.nChords ∧
      3 * (endQL N₂.chords ++ (t₁ ++ t₀ ++ k₁)).length ≤ k ∧
      t₁.length ≤ 1 ∧ t₀.length ≤ 1 ∧ k₁.length ≤ 1 ∧
      c'.nreg 70151 = c.nreg ALLOC ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * (endQL N₂.chords ++ (t₁ ++ t₀ ++ k₁)).length ∧
      c'.nreg 70128 = (endQL N₂.chords ++ (t₁ ++ t₀ ++ k₁)).length ∧
      ChordListAt c'.nmem (c.nreg ALLOC) (endQL N₂.chords ++ (t₁ ++ t₀ ++ k₁)) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bside 70151 r = false) ∧
      (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ c'.nreg 70105 = 1 ∧ c'.nreg 70108 = 0 ∧
      PtAns J P.sheared 1 (J.whole.vertex (J.m₁ + J.right.topIdx)) 1 t₁ ∧
      PtAns J P.sheared 1 (J.whole.vertex (J.m₁ + J.right.topIdx)) (-1) t₀ ∧
      (SharedExtremum J → NearU J → PtAns J P.sheared 1 J.capOrigin J.capDir k₁) ∧
      (¬ (SharedExtremum J ∧ NearU J) → k₁ = []) := by
  have hG := hF.good
  have hHW := hF.hw
  unfold sq1Cost at hroom
  rw [← Nat.add_assoc] at hroom
  obtain_A₀
  obtain ⟨c₁, k₁, e₁, hk₁, hk₁', s₁, a₁, n₁, o05, o08, L₁, m₁, r₁⟩ :=
    auto endPart_exec c hw (Or.inr rfl) (Or.inr rfl) hF.nf₂ hF.le
      hF.is₂
  have hF₁ := auto hF.keep _ fun a ha => m₁ a (by have := hF.le; omega)
  have hR₁ : CapRegs P J c₁ := auto hR.keep
  obtain ⟨-, -, sd1, sw1, -⟩ := hF₁.side
  obtain ⟨pre, hpre⟩ : ∃ l, l = endQL N₂.chords := by grind
  have hlenpre : pre.length = 2 * N₂.nChords := by grind [endQL, NF.nChords]
  rw [← hpre] at a₁ n₁ L₁ ⊢
  -- the top of `C₂`
  obtain ⟨c₂, k₂, t₁, t₀, e₂, hk₂, hk₂', ht₁, ht₀, a₂, n₂, L₂, m₂, r₂⟩ :=
    auto vtxPts_exec c₁ e₁.wb_right hG hHW _ _ sw1 J 1
      sd1 hF.simple (kk := J.right.topIdx) sd1.2.2.2.2.1 J.right.topIdx_le o05 o08
      (LB := A₀) _ n₁
  obtain ⟨-, -, sd1', sw1', -⟩ := (auto hF₁.keep _
        fun a ha => m₂ a (by have := hF₁.le; omega)).side
  -- the cap query
  obtain ⟨c₃, k₃, k₁', e₃, hk₃, hk₃', hk₀, a₃, n₃, L₃, m₃, r₃, rr₃, rm₃, ou₃, pk₁, nk₁⟩ :=
    auto capQ₁_exec c₂ e₂.wb_right hG hHW J hF.simple hF.gen sw1' sd1' (auto hR₁.keep)
  have hL : pre ++ t₁ ++ t₀ ++ k₁' = pre ++ (t₁ ++ t₀ ++ k₁') := by
    grind
  have hlen : (pre ++ (t₁ ++ t₀ ++ k₁')).length =
      2 * N₂.nChords + t₁.length + t₀.length + k₁'.length := by
    grind
  have hv : J.whole.vertex (J.m₁ + J.right.topIdx) = (J.sideChain 1).vertex J.right.topIdx :=
    Merge.Junction.whole_vertex_add J _
  refine ⟨c₃, _, t₁, t₀, k₁', e₁ ;; e₂ ;; e₃, by grind, by omega, ht₁, ht₀, hk₀, by grind, by grind, by grind, by grind,
    by grind, by grind, by grind, by grind, ?_, ?_, ?_, by grind,
    by grind, pk₁, nk₁⟩
  all_goals grind
