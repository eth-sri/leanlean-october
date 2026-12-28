module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseDegCover

/-!
# The degree bound of the revised fusion (`FusionDegSpec`, WP-D math)

Let `R` be a region of `S' = J.fusion S₁ S₂ ∪ glueChords J`, where `Sᵢ` has degree `≤ D`.

1. **Exceptional exit chords** (at most `49`): the chords through the shared vertex or the tops of
   `C₁`, `C₂` (these include the shared and the top chords; `≤ 6`), the cap chord (`≤ 1`), and
   the exit chords attached on a walk edge of the box block (`≤ 42`, by `edge_two`).
2. **Exit chords faced next to an attachment** (`adjExits`): apart from the exceptions, each is
   attached inside one of four pieces (`side_two_pieces`), next to a position faced by `R`, and is
   of type (I) (`≤ 4 D` per piece: `typeI_ncard_le`, using the one region of `Sᵢ` per piece,
   `one_piece`) or crossing (`≤ 4` per piece: `crossX_ncard_le`).  So there are at most
   `16 D + 65` of them.
3. **All exit chords**: apart from the exceptions, an exit chord is shot from an end of a chord of
   `S₁ ∪ S₂` containing it; by the chains of wedges and the strip argument (`parents_ncard_le`)
   these parents are at most `D (16 D + 65)` per side, each giving at most two fused chords.

Hence `deg R ≤ 7 + 4 D (16 D + 65)`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft TouchesIn freeIn regionsIn)
open Chazelle.Geometry (lerp)
open WalkEmbed FuseMath

namespace FuseDeg

variable {S₁ S₂ Sj F Si S' : Set (Set Point)} {c R f : Set Point} {Q : Polygon} {C' C'' : Chain}
  {g g' L p D : ℕ}

variable (J : Merge.Junction)

/-! ## The family and the two sides -/

theorem fuse_adm (hgen : SharedGeneric J)
    (h₁ : S₁ ⊆ J.left.augChords) (h₂ : S₂ ⊆ J.right.augChords) :
    J.fusion S₁ S₂ ∪ J.glueChords ⊆ J.whole.model.Adm :=
  union_subset (J.fusion_subset_augChords h₁ h₂) (glue_subset_aug J hgen)

theorem fuse_fin (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    (J.fusion S₁ S₂ ∪ J.glueChords).Finite :=
  (J.fusion_finite h₁ h₂).union (glueChords_finite J)

section
variable (hP : J.P.Simple)
include hP

theorem fuse_endm (h₁ : S₁ ⊆ J.left.augChords)
    (h₂ : S₂ ⊆ J.right.augChords) (hc : c ∈ S₁ ∪ S₂) :
    (Merge.lend c ≠ J.shared → ∃ e ∈ J.fusion S₁ S₂ ∪ J.glueChords, Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared →
        ∃ e ∈ J.fusion S₁ S₂ ∪ J.glueChords, Merge.rend c ∈ e ∧ e ⊆ c) := by
  obtain ⟨hl⟩ := auto Merge.Junction.end_mem_fusion J
  grind

theorem sideOK_left (hgen : SharedGeneric J)
 (hS₁ : J.left.model.ChordFamily Q S₁)
    (hS₂ : J.right.model.ChordFamily Q S₂) :
    SideOK J J.left Q S₁ (J.fusion S₁ S₂ ∪ J.glueChords) where
  simple := hP
  fam := hS₁
  endm := fun _c hc => fuse_endm J hP hS₁.2.1 hS₂.2.1 (Or.inl hc)
  ends := fun _c hc => ⟨(J.ends_left (hS₁.2.1 hc)).2.1, (J.ends_left (hS₁.2.1 hc)).2.2.2⟩
  shared := fun _ hc => Or.inl (Or.inr hc)
  adm := fuse_adm J hgen hS₁.2.1 hS₂.2.1
  fin := fuse_fin J hS₁.1 hS₂.1

theorem sideOK_right (hgen : SharedGeneric J)
 (hS₁ : J.left.model.ChordFamily Q S₁)
    (hS₂ : J.right.model.ChordFamily Q S₂) :
    SideOK J J.right Q S₂ (J.fusion S₁ S₂ ∪ J.glueChords) where
  simple := hP
  fam := hS₂
  endm := fun _c hc => fuse_endm J hP hS₁.2.1 hS₂.2.1 (Or.inr hc)
  ends := fun _c hc => ⟨(J.ends_right (hS₂.2.1 hc)).2.1, (J.ends_right (hS₂.2.1 hc)).2.2.2⟩
  shared := fun _ hc => Or.inl (Or.inr hc)
  adm := fuse_adm J hgen hS₁.2.1 hS₂.2.1
  fin := fuse_fin J hS₁.1 hS₂.1

end

/-- An end of a chord of the other side lying on this side chain is the shared vertex. -/
theorem jend (hR : C'.radius = C''.radius)
    (hinter : C'.set ∩ C''.set ⊆ {J.shared})
    (hj : Sj ⊆ C''.augChords) :
    ∀ c ∈ Sj, ∀ q, (q = Merge.lend c ∨ q = Merge.rend c) → q ∈ C'.set → q = J.shared := by
  intro c hc q hq hqC
  obtain ⟨y, a, b, hH, hy, -, hl, hr⟩ := Merge.augChords_spec (hj hc)
  have hnd : q ∉ C''.dom ∧ q.2 ≤ C''.top.2 := by
    rcases hq with rfl | rfl
    · rw [hl]; exact ⟨hH.left_not, hy⟩
    · rw [hr]; exact ⟨hH.right_not, hy⟩
  rcases (Merge.not_mem_dom_iff C'' hnd.2).1 hnd.1 with h | h
  · exact absurd (hR ▸ C'.set_subset_box hqC) h
  · exact hinter (by grind)

section
variable (hP : J.P.Simple)
include hP

theorem jend_left (hj : S₂ ⊆ J.right.augChords) :
    ∀ c ∈ S₂, ∀ q, (q = Merge.lend c ∨ q = Merge.rend c) → q ∈ J.left.set →
      q = J.shared :=
  jend J (C' := J.left) (C'' := J.right) rfl (by rw [J.left_inter_right hP]) hj

theorem jend_right (hj : S₁ ⊆ J.left.augChords) :
    ∀ c ∈ S₁, ∀ q, (q = Merge.lend c ∨ q = Merge.rend c) → q ∈ J.right.set →
      q = J.shared :=
  jend J (C' := J.right) (C'' := J.left) rfl
    (by rw [Set.inter_comm, J.left_inter_right hP]) hj


/-! ## The exceptional exit chords -/

/-- The chord passes through the shared vertex or through the top of `C₁` or of `C₂`. -/
def Thr (f : Set Point) : Prop := J.shared ∈ f ∨ J.left.top ∈ f ∨ J.right.top ∈ f

theorem thr_ncard (hFA : F ⊆ J.whole.model.Adm)
    (hfin : F.Finite) : {f | f ∈ F ∧ Thr J f}.ncard ≤ 6 := by
  have hv : ∀ v ∈ J.whole.set, v ∉ J.whole.model.D := fun v hv h =>
    J.whole.not_mem_set_of_mem_dom h hv
  have h1 := ncard_through_le (walkAx_chainModel hP) hFA (hv _ (J.left_set_subset J.shared_mem_left))
  have h2 := ncard_through_le (walkAx_chainModel hP) hFA (hv _ (J.left_set_subset J.left.top_mem_set))
  have h3 := ncard_through_le (walkAx_chainModel hP) hFA (hv _ (J.right_set_subset J.right.top_mem_set))
  calc {f | f ∈ F ∧ Thr J f}.ncard
      ≤ (({c | c ∈ F ∧ J.shared ∈ c} ∪ {c | c ∈ F ∧ J.left.top ∈ c}) ∪
          {c | c ∈ F ∧ J.right.top ∈ c}).ncard :=
        Set.ncard_le_ncard (by grind [Thr]) (auto hfin.subset)
    _ ≤ 6 := by
        refine (Set.ncard_union_le _ _).trans ?_
        have := Set.ncard_union_le {c | c ∈ F ∧ J.shared ∈ c} {c | c ∈ F ∧ J.left.top ∈ c}
        omega

/-- **The exit chords attached on the box block**: at most `42`. -/
theorem nc_ncard (hFA : F ⊆ J.whole.model.Adm)
    (hfin : F.Finite) (hR : R ∈ J.whole.model.regions F) :
    {f | f ∈ exits J.whole.model F R ∧ ∃ p t,
      J.whole.model.W.SideAttach f p t ∧ ¬ J.whole.model.counted p}.ncard ≤ 42 := by
  classical
  set M := J.whole.model with hMdef
  have hM : WalkAx M := walkAx_chainModel hP
  have hn := cm_n J.whole
  set P0 := Finset.range 6 ∪ {2 * J.whole.m + 6} with hP0
  have hP0c : P0.card ≤ 7 := by grind
  set X : ℕ → Set (Set Point) := fun p =>
    {f | f ∈ exits M F R ∧ ∃ t : ℝ, M.W.SideAttach f p t} with hX
  calc _ ≤ (⋃ p ∈ P0, X p).ncard :=
        Set.ncard_le_ncard (by
      rintro f ⟨hf, p, t, hA, hc⟩
      simp only [Set.mem_iUnion]
      refine ⟨p, ?_, hf, t, hA⟩
      have hp := hA.1
      grind [Chain.model]) (hfin.subset (by
          intro f hf; simp only [Set.mem_iUnion] at hf; grind [exits]))
    _ ≤ 6 * (P0 : Set ℕ).ncard := ncard_biUnion_le_mul P0.finite_toSet _ fun p _ => (show ∀ p, (X p).ncard ≤ 6 by
      intro p
      set T := {t : ℝ | 0 < t ∧ ∃ c ∈ exits M F R, M.W.SideAttach c p t} with hT
      have hT2 : T.ncard ≤ 2 := edge_two hM hFA hfin hR p
      calc (X p).ncard ≤ (⋃ t ∈ insert 0 T, {f | f ∈ F ∧ M.W.SideAttach f p t}).ncard :=
            Set.ncard_le_ncard (by
          rintro f ⟨hf, t, hA⟩
          simp only [Set.mem_iUnion]
          rcases hA.2.1.lt_or_eq with h | h
          · exact ⟨t, by grind, hf.1, hA⟩
          · exact ⟨t, Or.inl h.symm, hf.1, hA⟩) (hfin.subset (by
              intro f hf; simp only [Set.mem_iUnion] at hf; grind))
        _ ≤ 2 * (insert 0 T).ncard :=
            ncard_biUnion_le_mul ((show T.Finite by
          refine (Set.Finite.image (fun x : ℝ => x - p) (hM.finite_cuts hFA hfin)).subset ?_
          rintro t ⟨-, c, hc, hA⟩
          exact ⟨p + t, ⟨c, hc.1, p, t, hA, rfl⟩, by ring⟩).insert 0) _ fun t _ => ncard_at_le hM hFA hfin p t
        _ ≤ 6 := by have := Set.ncard_insert_le 0 T; omega) p
    _ ≤ 42 := by rw [Set.ncard_coe_finset]; omega

end

/-- **Glue and shared chords pass through the shared vertex or a top, or are the cap chord.** -/
theorem glue_thr
    (hf : f ∈ J.glueChords ∨ f ∈ J.sharedChords) : Thr J f ∨ f ∈ capChords J := by
  rcases hf with (⟨k, hk, σ, -, -, rfl⟩ | hcap) | ⟨σ, -, -, rfl⟩
  · left
    simp only [topIdxs, Finset.mem_insert, Finset.mem_singleton] at hk
    have hmem : J.whole.vertex k ∈ J.whole.chordSet k σ := Geometry.left_mem_segment _ _
    rcases hk with rfl | rfl
    · right; left; exact hmem
    · right; right
      rw [Merge.Junction.whole_vertex_add] at hmem
      exact hmem
  · grind
  · left; left
    exact Geometry.left_mem_segment _ _

/-- **A fused chord other than a shared chord is shot from an end of its parent.** -/
theorem fused_parent (h₁ : S₁ ⊆ J.left.augChords)
    (h₂ : S₂ ⊆ J.right.augChords) (hf : f ∈ J.fusion S₁ S₂)
    (hsh : f ∉ J.sharedChords) :
    ∃ c ∈ S₁ ∪ S₂, (f = J.whole.shoot (Merge.lend c) 1 ∨
      f = J.whole.shoot (Merge.rend c) (-1)) ∧ f ⊆ c ∧
      (Merge.lend c ∈ f ∨ Merge.rend c ∈ f) := by
  have hc' : ∀ c ∈ S₁ ∪ S₂, c ∈ J.left.augChords ∪ J.right.augChords := by
    grind
  rcases hf with (⟨c, hc, -, rfl⟩ | ⟨c, hc, -, rfl⟩) | hd
  · exact ⟨c, hc, Or.inl rfl, J.shoot_lend_subset (hc' c hc),
      Or.inl (Geometry.left_mem_segment _ _)⟩
  · exact ⟨c, hc, Or.inr rfl, J.shoot_rend_subset (hc' c hc),
      Or.inr (Geometry.left_mem_segment _ _)⟩
  grind


/-! ## The four pieces -/

/-- **The walk of `C` is covered by four pieces** (two along each side chain), each starting at a
copy of the shared vertex or of the top of its side chain. -/
theorem four_pieces :
    ∃ gA gA' LA gB gB' LB gC gC' LC gD gD' LD,
      PieceAt J J.left gA gA' LA ∧ PieceAt J J.left gB gB' LB ∧
      PieceAt J J.right gC gC' LC ∧ PieceAt J J.right gD gD' LD ∧
      (J.whole.model.W.vtx gA = J.shared ∨ J.whole.model.W.vtx gA = J.left.top) ∧
      (J.whole.model.W.vtx gB = J.shared ∨ J.whole.model.W.vtx gB = J.left.top) ∧
      (J.whole.model.W.vtx gC = J.shared ∨ J.whole.model.W.vtx gC = J.right.top) ∧
      (J.whole.model.W.vtx gD = J.shared ∨ J.whole.model.W.vtx gD = J.right.top) ∧
      ∀ p, p < J.whole.model.W.n → J.whole.model.counted p →
        dOf J.whole.model.W.n gA p < LA ∨ dOf J.whole.model.W.n gB p < LB ∨
          dOf J.whole.model.W.n gC p < LC ∨ dOf J.whole.model.W.n gD p < LD := by
  have_h1_5
  have_hwm
  obtain ⟨gA, gA', LA, gB, gB', LB, hA, hB, hsA, hsB, hcovL⟩ :=
    auto side_two_pieces J rfl (fun e he => tourV_left J he)
      (by rwd [tourV_left, tourV_left_zero]; rfl) (by simp) _
      (left_box_eq J)
  obtain ⟨gC, gC', LC, gD, gD', LD, hC, hD, hsC, hsD, hcovR⟩ :=
    auto side_two_pieces J rfl (fun e he => tourV_right J he)
      (by rwd [tourV_right, tourV_right_zero]; rfl) (by simp) _
      (right_box_eq J)
  refine ⟨gA, gA', LA, gB, gB', LB, gC, gC', LC, gD, gD', LD, hA, hB, hC, hD, hsA, hsB, hsC, hsD,
    fun p hp hc => ?_⟩
  obtain_hc1
  have hτlt := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  rw_hwm
  · rcases hcovL _ hp (by rwa [cm_n J.whole, hwm]) with h | h
    all_goals omega
  · rcases hcovR _ hp (by rwa [cm_n J.whole, hwm]) with h | h
    all_goals omega

/-- An exit chord faced next to an attachment inside a piece is of type (I) or crossing. -/
theorem in_piece (hP : J.P.Simple)
    (hS : SideOK J C' Q Si S') (hpc : PieceAt J C' g g' L)
    (hstart : J.whole.model.W.vtx g = J.shared ∨ J.whole.model.W.vtx g = C'.top)
    (hjend : ∀ c ∈ Sj, ∀ q, (q = Merge.lend c ∨ q = Merge.rend c) → q ∈ C'.set →
      q = J.shared)
    (hjnd : ∀ c ∈ Sj, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom)
 (hf : f ∈ exits J.whole.model S' R)
    (hpar : ∃ c ∈ Si ∪ Sj, f ⊆ c ∧ (Merge.lend c ∈ f ∨ Merge.rend c ∈ f))
    (hcnt : ∀ pb tb, J.whole.model.W.SideAttach f pb tb →
      J.whole.model.counted pb)
    (hsh : J.shared ∉ f) (htop : C'.top ∉ f) {t : ℝ}
    (hA : J.whole.model.W.SideAttach f p t) (hadj : Adj J.whole.model S' R p t)
    (hdp : dOf J.whole.model.W.n g p < L) :
    f ∈ TypeI J C' Si S' R g g' L ∨ f ∈ CrossX J.whole.model S' R g L := by
  have hpd :=
    add_dOf hpc.1 hA.1
  rw [← hpd] at hA hadj
  by_cases h0 : 0 < (dOf J.whole.model.W.n g p) + t
  · exact auto classify J hP hS hpc hjend hjnd hf hpar hcnt hsh hdp hA.2.1 hA.2.2.1
  · exfalso
    have ht := auto le_antisymm _
      hA.2.1
    rw [show dOf J.whole.model.W.n g p = 0 by
        have : (dOf J.whole.model.W.n g p : ℝ) ≤ 0 := by linarith
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _), ht, add_zero, Nat.mod_eq_of_lt hpc.1] at hA
    have hmem := hA.2.2.2.1
    grind [Polygon.sidePt]


theorem cap_ncard : (capChords J).ncard ≤ 1 :=
  (Set.ncard_le_one (capChords_subsingleton J).finite).2
    fun _ ha _ hb => capChords_subsingleton J ha hb

set_option hygiene false

local macro "set_M_4" : tactic => `(tactic| (
    set M := J.whole.model with hMdef
    set F := J.fusion S₁ S₂ ∪ J.glueChords with hFdef
    have hFA := fuse_adm J hgen hS₁.2.1 hS₂.2.1
    have hfin := fuse_fin J hS₁.1 hS₂.1))

/-- **At most `16 D + 65` exit chords of `R` are faced next to an attachment.** -/
theorem adj_ncard (hP : J.P.Simple) (hgen : SharedGeneric J)
 (hS₁ : J.left.model.ChordFamily Q S₁)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hD₁ : J.left.model.DegLe S₁ D) (hD₂ : J.right.model.DegLe S₂ D)
 (hR : R ∈ J.whole.model.regions (J.fusion S₁ S₂ ∪ J.glueChords)) :
    (adjExits J.whole.model (J.fusion S₁ S₂ ∪ J.glueChords) R).ncard ≤ 16 * D + 65 := by
  set_M_4
  have SL := auto sideOK_left J
  have SR := auto sideOK_right J
  obtain ⟨gA, gA', LA, gB, gB', LB, gC, gC', LC, gD, gD', LD, hA, hB, hC, hD, hsA, hsB, hsC, hsD,
    hcov⟩ := four_pieces J
  have hjL := jend_left J hP hS₂.2.1
  have hjR := jend_right J hP hS₁.2.1
  have hndL : ∀ c ∈ S₂, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom := fun c hc =>
    ⟨(J.ends_right (hS₂.2.1 hc)).2.1, (J.ends_right (hS₂.2.1 hc)).2.2.2⟩
  have hndR : ∀ c ∈ S₁, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom := fun c hc =>
    ⟨(J.ends_left (hS₁.2.1 hc)).2.1, (J.ends_left (hS₁.2.1 hc)).2.2.2⟩
  set NC := {f | f ∈ exits M F R ∧ ∃ p t, M.W.SideAttach f p t ∧ ¬ M.counted p}
    with hNC
  set E₀ := ({f | f ∈ F ∧ Thr J f} ∪ capChords J) ∪ NC with hE₀
  set PA := TypeI J J.left S₁ F R gA gA' LA ∪ CrossX M F R gA LA
  set PB := TypeI J J.left S₁ F R gB gB' LB ∪ CrossX M F R gB LB
  set PC := TypeI J J.right S₂ F R gC gC' LC ∪ CrossX M F R gC LC
  set PD := TypeI J J.right S₂ F R gD gD' LD ∪ CrossX M F R gD LD
  have hPiece : ∀ {C' : Chain} {Si : Set (Set Point)} {g g' L : ℕ},
      SideOK J C' Q Si F → PieceAt J C' g g' L → C'.model.DegLe Si D →
      (TypeI J C' Si F R g g' L ∪ CrossX M F R g L).ncard ≤ 4 * D + 4 := by
    intro C' Si g g' L hS hpc hdeg
    have h1 := auto typeI_ncard_le J
    have h2 : (CrossX M F R g L).ncard ≤ 4 := crossX_ncard_le (walkAx_chainModel hP) hFA hfin hpc.1 hpc.2.2.1 hR
    have h3 := Set.ncard_union_le (TypeI J C' Si F R g g' L) (CrossX M F R g L)
    omega
  have hThr : {f | f ∈ F ∧ Thr J f}.ncard ≤ 6 := auto thr_ncard J
  have hCap := cap_ncard J
  have hNCn : NC.ncard ≤ 42 := auto nc_ncard J
  have u1 := Set.ncard_union_le ({f | f ∈ F ∧ Thr J f}) (capChords J)
  have u2 : E₀.ncard ≤ ({f | f ∈ F ∧ Thr J f} ∪ capChords J).ncard + NC.ncard :=
    Set.ncard_union_le _ _
  have u3 := Set.ncard_union_le PA PB
  have u4 := Set.ncard_union_le PC PD
  have u5 := Set.ncard_union_le (PA ∪ PB) (PC ∪ PD)
  have u6 := Set.ncard_union_le E₀ ((PA ∪ PB) ∪ (PC ∪ PD))
  have := Set.ncard_le_ncard (show adjExits M F R ⊆ E₀ ∪ ((PA ∪ PB) ∪ (PC ∪ PD)) by
      rintro f ⟨hf, p, t, hAt, hadj⟩
      by_cases hthr : Thr J f
      · exact Or.inl (Or.inl (Or.inl ⟨hf.1, hthr⟩))
      by_cases hcap : f ∈ capChords J
      · grind
      by_cases hnc : ∃ p t, M.W.SideAttach f p t ∧ ¬ M.counted p
      · grind
      push Not at hnc
      right
      have hfus : f ∈ J.fusion S₁ S₂ ∧ f ∉ J.sharedChords := by
        rcases hf.1 with h | h
        all_goals grind [glue_thr]
      obtain ⟨c, hc, -, hfc⟩ := fused_parent J hS₁.2.1 hS₂.2.1 hfus.1 hfus.2
      have hsh : J.shared ∉ f := fun h => hthr (Or.inl h)
      have hlt : J.left.top ∉ f := fun h => hthr (Or.inr (Or.inl h))
      have hrt : J.right.top ∉ f := fun h => hthr (Or.inr (Or.inr h))
      rcases hcov p hAt.1 (hnc p t hAt) with h | h | h | h
      · exact Or.inl (Or.inl (auto in_piece J))
      · exact Or.inl (Or.inr (auto in_piece J))
      · exact Or.inr (Or.inl (auto in_piece J))
      · exact Or.inr (Or.inr (auto in_piece J))) (by
      refine hfin.subset ?_
      rintro f (((⟨hf, -⟩ | hf) | ⟨hf, -⟩) | ((hf | hf) | (hf | hf)))
      · omega
      · grind [Merge.Junction.glueChords]
      · exact hf.1
      all_goals rcases hf with hf | hf
      all_goals first | exact hf.1 | exact hf.1.1)
  grind


/-! ## The degree bound -/

/-- **WP-D (math): the degree bound of the revised fusion** (`FusionDegSpec`, finding D4): the
fusion of two submaps of degree `≤ D` plus the glue chords has degree
`≤ 7 + 4 D (16 D + 65)`. -/
theorem fusionDegSpec : FusionDegSpec := by
  refine ⟨fun D => 7 + 4 * D * (16 * D + 65), ?_⟩
  intro J Q S₁ S₂ D hP hgen hS₁ hS₂ hD₁ hD₂ R hR
  set_M_4
  have hA : (adjExits M F R).ncard ≤ 16 * D + 65 := auto adj_ncard J
  set P₁ := {c | c ∈ S₁ ∧ ∃ e ∈ exits M F R, e ⊆ c} with hP₁
  set P₂ := {c | c ∈ S₂ ∧ ∃ e ∈ exits M F R, e ⊆ c} with hP₂
  have h₁ : P₁.ncard ≤ D * (adjExits M F R).ncard :=
    parents_ncard_le J hP rfl J.left_set_subset hS₁ hFA hfin (fun c hc =>
      ⟨(J.ends_left (hS₁.2.1 hc)).2.1, (J.ends_left (hS₁.2.1 hc)).2.2.2⟩) hR hD₁
  have h₂ : P₂.ncard ≤ D * (adjExits M F R).ncard :=
    parents_ncard_le J hP rfl J.right_set_subset hS₂ hFA hfin (fun c hc =>
      ⟨(J.ends_right (hS₂.2.1 hc)).2.1, (J.ends_right (hS₂.2.1 hc)).2.2.2⟩) hR hD₂
  set P := P₁ ∪ P₂ with hPdef
  have hPfin : P.Finite := auto (hS₁.1.union hS₂.1).subset
  set I₁ := (fun c => J.whole.shoot (Merge.lend c) 1) '' P
  set I₂ := (fun c => J.whole.shoot (Merge.rend c) (-1)) '' P
  set E₀ := {f | f ∈ F ∧ Thr J f} ∪ capChords J
  have hThr : {f | f ∈ F ∧ Thr J f}.ncard ≤ 6 := auto thr_ncard J
  have hCap := cap_ncard J
  have u1 : E₀.ncard ≤ {f | f ∈ F ∧ Thr J f}.ncard + (capChords J).ncard := Set.ncard_union_le _ _
  have u2 := Set.ncard_union_le I₁ I₂
  have u3 := Set.ncard_union_le E₀ (I₁ ∪ I₂)
  have i1 : I₁.ncard ≤ P.ncard := Set.ncard_image_le hPfin
  have i2 : I₂.ncard ≤ P.ncard := Set.ncard_image_le hPfin
  have hPu : P.ncard ≤ P₁.ncard + P₂.ncard := Set.ncard_union_le _ _
  have hsubn := Set.ncard_le_ncard (show exits M F R ⊆ E₀ ∪ (I₁ ∪ I₂) by
      intro f hf
      by_cases hthr : Thr J f
      · exact Or.inl (Or.inl ⟨hf.1, hthr⟩)
      by_cases hcap : f ∈ capChords J
      · grind
      right
      have hfus : f ∈ J.fusion S₁ S₂ ∧ f ∉ J.sharedChords := by
        rcases hf.1 with h | h
        all_goals grind [glue_thr]
      obtain ⟨c, hc, hshoot, hfc, -⟩ := fused_parent J hS₁.2.1 hS₂.2.1 hfus.1 hfus.2
      grind) ((hfin.subset (by grind [Merge.Junction.glueChords])).union
        ((hPfin.image _).union (hPfin.image _)))
  have hDA := Nat.mul_le_mul_left D hA
  grind [Model.deg, exits]
