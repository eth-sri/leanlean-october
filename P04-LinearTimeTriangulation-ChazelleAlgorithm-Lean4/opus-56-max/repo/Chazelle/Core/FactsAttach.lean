module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsTree

/-!
# WP-B: the walk next to an attachment (`AttachFaceSpec`, corrected)

The first version of `AttachFaceSpec` (without the hypothesis that `c` is the only chord of `F`
attached at the position) was false (review finding B2) when two chords of `F` are attached at the
same walk position (a walk vertex whose left sector contains both horizontal directions, e.g. the
outer side of a local minimum of a chain, with the two vertex chords going east and west): the
positions just before and just after that position face the regions *above* the two chords, and
the region on the far side of one chord does not touch the other.  `AttachFaceSpec` now has the
hypothesis; `AttachFaceSpecNC` is the same statement, `attachFaceNC`/`attachFace` prove it.
Without that hypothesis, `WalkAx.attach_face_regions` still gives two distinct regions faced just
after and just before the attachment, on the two sides of `c`.

Main ingredients: the gaps between consecutive cut keys (`exists_succ_gap`, `exists_pred_gap`),
the arcs of these gaps (`WalkAx.arc_of_gap`), the exit chord at the start of an arc
(`WalkAx.exists_exit_at_start`, mirror of `WalkAx.exists_exit_at_end`), and the split of the walk
by `c` (`WalkAx.split`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc ChordSystem freeIn regionsIn TouchesIn sideKey_inj)

variable {a b y k r x n δ l k' t : ℝ} {K : Set ℝ} {F : Set (Set Point)} {U c : Set Point}

/-- **Corrected `AttachFaceSpec`**: the conclusion of `AttachFaceSpec` for a chord that is the only
chord of `F` attached at the position. -/
def AttachFaceSpecNC : Prop :=
  ∀ (M : Model) (Q : Polygon) (F : Set (Set Point)), M.GoodModel → M.ChordFamily Q F →
    ∀ c ∈ F, ∀ (p : ℕ) (t : ℝ), M.W.SideAttach c p t →
      (∀ c' ∈ F, M.W.SideAttach c' p t → c' = c) →
      ∃ U V, U ∈ M.regions F ∧ V ∈ M.regions F ∧ U ≠ V ∧
        Chazelle.Chain.TouchesIn M.D c U ∧ Chazelle.Chain.TouchesIn M.D c V ∧
        ∃ δ > (0 : ℝ), ∀ (p' : ℕ) (t' : ℝ), p' < M.W.n → 0 < t' → t' < 1 →
          ((0 < (p' : ℝ) + t' - (p + t) ∧ (p' : ℝ) + t' - (p + t) < δ) ∨
              (0 < (p' : ℝ) + t' + M.W.n - (p + t) ∧ (p' : ℝ) + t' + M.W.n - (p + t) < δ) →
            M.Faces p' t' U) ∧
          ((0 < (p + t) - ((p' : ℝ) + t') ∧ (p + t) - ((p' : ℝ) + t') < δ) ∨
              (0 < (p + t) + M.W.n - ((p' : ℝ) + t') ∧ (p + t) + M.W.n - ((p' : ℝ) + t') < δ) →
            M.Faces p' t' V)

attribute [grind =] AttachFaceSpecNC

/-! ## Cyclic facts -/

theorem cyc_sub_start (hy : sideInArc a b y) (hk : ¬ sideInArc a b k)
    (hka : k ≠ a) : sideInArc a k y := by
  grind [sideInArc]

theorem cyc_after_delta (hkr : k ≠ r) (hx0 : 0 ≤ x) (_hxn : x < n)
    (hrn : r < n) (hδ : δ ≤ if k < r then r - k else r + n - k)
    (h : (0 < x - k ∧ x - k < δ) ∨ (0 < x + n - k ∧ x + n - k < δ)) : sideInArc k r x := by
  grind [sideInArc]

theorem cyc_before_delta (hlk : l ≠ k) (_hx0 : 0 ≤ x) (hxn : x < n) (hl0 : 0 ≤ l)
    (hδ : δ ≤ if l < k then k - l else k + n - l)
    (h : (0 < k - x ∧ k - x < δ) ∨ (0 < k + n - x ∧ k + n - x < δ)) : sideInArc l k x := by
  grind [sideInArc]

section
variable (hK : K.Finite) (hk : k ∈ K) (hk' : k' ∈ K) (hne : k ≠ k')
include hK hk hk' hne

/-- The successor of an element of a finite set of at least two reals. -/
theorem exists_succ_gap : ∃ r ∈ K, r ≠ k ∧ ∀ m ∈ K, ¬ sideInArc k r m := by
  obtain ⟨m₀⟩ := Set.exists_min_image K id hK ⟨k, hk⟩
  by_cases hA : ∃ m ∈ K, k < m
  · obtain ⟨r, ⟨hr, hkr⟩, hrm⟩ := Set.exists_min_image {m | m ∈ K ∧ k < m} id
      (auto hK.subset) (by obtain ⟨m, hm, hkm⟩ := hA; exact ⟨m, hm, hkm⟩)
    refine ⟨r, hr, ne_of_gt hkr, fun m hm hin => ?_⟩
    unfold sideInArc at hin
    rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)] at hin
    have := hrm m ⟨hm, hin.1⟩
    simp only [id] at this
    linarith [hin.2]
  grind [sideInArc]

/-- The predecessor of an element of a finite set of at least two reals. -/
theorem exists_pred_gap : ∃ l ∈ K, l ≠ k ∧ ∀ m ∈ K, ¬ sideInArc l k m := by
  obtain ⟨M₀⟩ := Set.exists_max_image K id hK ⟨k, hk⟩
  by_cases hB : ∃ m ∈ K, m < k
  · obtain ⟨l, ⟨hl, hlk⟩, hlm⟩ := Set.exists_max_image {m | m ∈ K ∧ m < k} id
      (auto hK.subset) (by obtain ⟨m, hm, hmk⟩ := hB; exact ⟨m, hm, hmk⟩)
    refine ⟨l, hl, ne_of_lt hlk, fun m hm hin => ?_⟩
    unfold sideInArc at hin
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlk)] at hin
    have := hlm m ⟨hm, hin.2⟩
    simp only [id] at this
    linarith [hin.1]
  grind [sideInArc]

end

namespace WalkAx

variable {M : Model}

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
include hM hF hfin

/-- **The start of an arc carries an exit chord**: some chord of `F` touching `U` is attached at
the start key of every arc of `U` (mirror of `exists_exit_at_end`). -/
theorem exists_exit_at_start
    (hne : F.Nonempty) (hU : U ∈ M.regions F)
    (harc : M.IsArc F U a b) :
    ∃ c ∈ {c | c ∈ F ∧ TouchesIn M.D c U}, ∃ p t, M.W.SideAttach c p t ∧ a = p + t := by
  set_T
  have hTF : T ⊆ F := by grind
  obtain ⟨hcuta, hcutb, hab⟩ := arc_cuts hne harc
  have hfree := harc.2.2.2.2.2.1
  by_contra hno
  -- a position `y` inside the arc
  obtain ⟨py, hpy, ty, hty, hyin, hycut, hyf⟩ := exists_pos_in_arc hne harc
  -- the gap before `a` and a position `x` in it
  obtain ⟨l, hl, hla, hlgap⟩ := exists_pred_gap (hM.finite_cuts hF hfin) hcuta hcutb hab
  obtain ⟨V, hV, harcV⟩ := auto hM.arc_of_gap hF hfin hl hcuta hla
  obtain ⟨px, hpx, tx, htx, hxin, hxcut, hxV⟩ := exists_pos_in_arc hne harcV
  -- `V = U`
  obtain_v
  obtain_u_5
  have_hVfree
  have hlb : ¬ sideInArc a b l := by grind
  have hVU := (show VT = U by
      refine (auto hM.eq_iff_not_separates _ (hfin.subset hTF) ⟨v, hVfree hv, rfl⟩ (by
          rw [show U = connectedComponentIn (freeIn M.D T) u from region_of_exits (hM.sys F hF hfin) hU hu]
          exact ⟨u, ((Chazelle.Chain.regionsIn_subset hU).trans
            (Chazelle.Chain.freeIn_anti M.D hTF)) hu, rfl⟩) hpx hpy htx
        hty _ _ (auto hxV.mono) hyf).2 ?_
      rintro c hc ⟨pa', pb', ta', tb', hA, hB, hAB⟩
      have hkey : ∀ m, M.IsCut T m → ¬ sideInArc l a m ∧ m ≠ a ∧ ¬ sideInArc a b m := by
        intro m hm
        refine ⟨by grind, ?_, by grind⟩
        rintro rfl
        obtain ⟨c⟩ := hm
        grind
      have kA := hkey _ ⟨c, hc, pa', ta', hA, rfl⟩
      have kB := hkey _ ⟨c, hc, pb', tb', hB, rfl⟩
      grind [sideInArc]) ▸ hVVT
  rw [show V = U by
      rcases Chazelle.Chain.regionsIn_eq_or_disjoint hV hU with h | h
      all_goals grind] at hxV
  -- the chord attached at `a` separates `x` from `y`
  obtain ⟨c₀, hc₀, pa, ta, hA₀, ha⟩ := hcuta
  obtain ⟨pb₀, tb₀, hB₀, hB₀ne⟩ := hM.other_attach (hF hc₀) hA₀
  obtain ⟨K₁, K₂, hne', ⟨k₁, rfl⟩, ⟨k₂, rfl⟩, hK₁, hK₂⟩ :=
    hM.split (hF hc₀) hA₀ hB₀ (Ne.symm hB₀ne)
  have hkB : M.IsCut F (pb₀ + tb₀) := ⟨c₀, hc₀, pb₀, tb₀, hB₀, rfl⟩
  have hkne : pb₀ + tb₀ ≠ a := by
    rw [ha]; exact key_ne_of_pt_ne hB₀ hA₀ hB₀ne
  exact hne' ((connectedComponentIn_eq ((hM.region_subset_of_sector hc₀ hU hpy hty hyf (hK₁ py hpy ty hty.1.le hty.2 (by
        grind [cyc_sub_start]))) hu)).trans (connectedComponentIn_eq ((hM.region_subset_of_sector hc₀ hU hpx htx hxV (hK₂ px hpx tx htx.1.le htx.2 (by
      rw [← ha]; exact auto cyc_sub))) hu)).symm)

/-- **The walk next to an attachment.**  For a chord `c ∈ F` attached at `A = (p, t)` (key `k`),
the keys of the cut-free gap after `k` are an arc of a region `U`, those of the gap before `k` an
arc of a region `V`, `U ≠ V`, and `U` (resp. `V`) touches `c` when `c` is the only chord of `F`
attached at `A`. -/
theorem attach_face
    (hc : c ∈ F) {p : ℕ} (hA : M.W.SideAttach c p t) :
    ∃ U V l r, U ∈ M.regions F ∧ V ∈ M.regions F ∧ U ≠ V ∧
      M.IsArc F U (p + t) r ∧ M.IsArc F V l (p + t) ∧
      ((∀ c' ∈ F, M.W.SideAttach c' p t → c' = c) →
        TouchesIn M.D c U ∧ TouchesIn M.D c V) := by
  have hne : F.Nonempty := ⟨c, hc⟩
  have hK := hM.finite_cuts hF hfin
  have hk : M.IsCut F (p + t) := ⟨c, hc, p, t, hA, rfl⟩
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hF hc) hA
  have hkB : M.IsCut F (pb + tb) := ⟨c, hc, pb, tb, hB, rfl⟩
  have hkne := key_ne_of_pt_ne hA hB (Ne.symm hBne)
  obtain ⟨r, hr, hrk, hrgap⟩ := exists_succ_gap hK hk hkB hkne
  obtain ⟨l, hl, hlk, hlgap⟩ := exists_pred_gap hK hk hkB hkne
  obtain ⟨U, hU, harcU⟩ := auto hM.arc_of_gap hF hfin hk hr (Ne.symm hrk)
  obtain ⟨V, hV, harcV⟩ := auto hM.arc_of_gap hF hfin hl hk hlk
  refine ⟨U, V, l, r, hU, hV, ?_, harcU, harcV, fun hsole => ⟨?_, ?_⟩⟩
  · -- the two sides of `c`
    intro hUV
    obtain ⟨K₁, K₂, hne', ⟨k₁, rfl⟩, ⟨k₂, rfl⟩, hK₁, hK₂⟩ := hM.split (hF hc) hA hB (Ne.symm hBne)
    obtain ⟨py, hpy, ty, hty, hyin, -, hyf⟩ := exists_pos_in_arc hne harcU
    obtain ⟨px, hpx, tx, htx, hxin, -, hxf⟩ := exists_pos_in_arc hne harcV
    have hU1 := hM.region_subset_of_sector hc hU hpy hty hyf (hK₁ py hpy ty hty.1.le hty.2 (auto cyc_sub_start hyin _ (Ne.symm hkne)))
    rw [hUV] at hU1
    obtain_v
    exact hne' ((connectedComponentIn_eq (hU1 hv)).trans (connectedComponentIn_eq ((hM.region_subset_of_sector hc hV hpx htx hxf (hK₂ px hpx tx htx.1.le htx.2 (auto cyc_sub hxin _ (Ne.symm hkne)))) hv)).symm)
  · obtain ⟨c', hc', p', t', hA', hk'⟩ := hM.exists_exit_at_start hF hfin hne hU harcU
    obtain ⟨rfl, rfl⟩ := sideKey_inj hA'.2.1 hA'.2.2.1 hA.2.1 hA.2.2.1 hk'.symm
    grind
  · obtain ⟨c', hc', p', t', hA', hk'⟩ := auto hM.exists_exit_at_end
    obtain ⟨rfl, rfl⟩ := sideKey_inj hA'.2.1 hA'.2.2.1 hA.2.1 hA.2.2.1 hk'.symm
    grind

end

end WalkAx

/-- **WP-B: the walk next to an attachment** (`AttachFaceSpec` for a chord alone at its
position). -/
theorem attachFaceNC : AttachFaceSpecNC := by
  intro M Q F hM hF c hc p t hA hsole
  obtain ⟨U, V, l, r, hU, hV, hUV, harcU, harcV, htouch⟩ :=
    (walkAx_of_goodModel hM).attach_face hF.2.1 hF.1 hc hA
  obtain ⟨hcU, hcV⟩ := htouch hsole
  have hk0 : 0 ≤ p + t := by have := hA.2.1; positivity
  have hkn : p + t < M.W.n := by
    have : (p : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hA.1
    linarith [hA.2.2.1]
  obtain ⟨hr0, hrn⟩ := WalkAx.cut_bounds (auto harcU.2.2.2.2.1.resolve_right).2.1
  obtain ⟨hl0, hln⟩ := WalkAx.cut_bounds (auto harcV.2.2.2.2.1.resolve_right).1
  set δ₁ := if p + t < r then r - (p + t) else r + M.W.n - (p + t) with hδ₁
  set δ₂ := if l < p + t then (p + t) - l else (p + t) + M.W.n - l with hδ₂
  refine ⟨U, V, hU, hV, hUV, hcU, hcV, min δ₁ δ₂, auto lt_min,
    fun p' t' hp' ht0 ht1 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact harcU.2.2.2.2.2.2 p' t' hp' ht0 ht1 (cyc_after_delta ((auto harcU.2.2.2.2.1.resolve_right).2.2) (by positivity) (by
          have : (p' : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hp'
          linarith) hrn (min_le_left δ₁ δ₂) (by
        rcases h with h | h
        · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
        · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩))
  · exact harcV.2.2.2.2.2.2 p' t' hp' ht0 ht1 (auto cyc_before_delta ((auto harcV.2.2.2.2.1.resolve_right).2.2) (by positivity) (by
          have : (p' : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hp'
          linarith) hl0 (min_le_right δ₁ δ₂))

end

end Chazelle.Core

namespace Chazelle.Core

@[expose] public section

/-- **WP-B: the cut structure** (`CutStructureSpec`, part 3 for non-cut positions). -/
theorem cutStructure : CutStructureSpec := cutStructureNC
