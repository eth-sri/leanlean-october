module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseMirrorWalk
public import Chazelle.Core.SpecBase

/-!
# Mirror symmetry (F-D7), part 4: mirrored disk models

`ModelMir M M' c`: the model `M'` is the mirror image of `M` (domain, admissible chords and full
map reflected by `mir`), its walk is the mirror image of the walk of `M` traversed backwards
(`WalkMir`, shift `c`), and the counted edges correspond.  Then, for the mirrored family
`mirF F` of a family `F`:

* the regions are the mirrored regions (`regions`), with the same degrees (`deg`, `degLe`);
* the cut keys are the reflected cut keys (`isCut`), the facing relation reverses the walk edge
  (`faces`), an arc `(a', b')` is the reflected arc `(rk b', rk a')` (`isArc`) with the same
  number of counted edges (`arcWt`), hence the weights agree (`weight`, `semigranular`);
* chord families correspond (`chordFamily`, for the mirrored height polygon).
-/

namespace Chazelle.Core.Mir

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (freeIn regionsIn TouchesIn sideInArc IsHChordIn)
open Chazelle.Visibility (hseg rayPt)

/-! ## Points, rays, horizontal segments -/

variable {D e U : Set Point} {y a b x x' a' b' : ℝ} {F G : Set (Set Point)}

theorem mir_pt (x y : ℝ) : mir ((x, y)) = (-x, y) := rfl

theorem mir_rayPt (p : Point) (σ t : ℝ) : mir (rayPt p σ t) = rayPt (mir p) (-σ) t := by
  grind [mir]

theorem hseg_mir (y a b : ℝ) : mir '' hseg y a b = hseg y (-b) (-a) := by
  ext x
  rw [mem_image_mir]
  grind [mir, hseg]

set_option hygiene false

local macro "have_hq" : tactic => `(tactic| (
    have hq := Nat.mod_lt (c + 2 * n - 1 - p) hn
    have hql : (((c + 2 * n - 1 - p) % n : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hq))

local macro "rw_sideInArc_rk" : tactic => `(tactic| (
    rw [sideInArc_rk hc ha0 han hb0 hbn (by positivity) (by linarith),
      rk_edge hc hq (by linarith) (by linarith), idx_q_invol hc hp, sub_sub_cancel]
    omega))

local macro "intro_h_3" : tactic => `(tactic| (
    intro h
    refine ⟨by linarith [h.lt], fun hm => h.right_not ?_, fun hm => h.left_not ?_,
      fun x h1 h2 => ?_⟩))

/-- **Horizontal chords of the mirrored domain.** -/
theorem isHChordIn_mir :
    IsHChordIn (mir '' D) y (-b) (-a) ↔ IsHChordIn D y a b := by
  constructor
  · intro_h_3
    · grind [mir_pt]
    · grind [mir_pt]
    · have := h.open_mem (-x) (by linarith) (by linarith)
      grind [mir_pt]
  · intro_h_3
    · grind [mir_pt]
    · grind [mir_pt]
    · rw [mem_image_mir, mir_pt]; exact h.open_mem (-x) (by linarith) (by linarith)

theorem closure_mir (U : Set Point) : closure (mir '' U) = mir '' closure U :=
  (mirHomeo.image_closure U).symm

/-! ## Mirrored families -/

/-- The mirror image of a family of sets. -/
def mirF (F : Set (Set Point)) : Set (Set Point) := (fun c => mir '' c) '' F

theorem mem_mirF {c : Set Point} : c ∈ mirF F ↔ mir '' c ∈ F := by
  constructor
  · rintro ⟨e, he, rfl⟩; rwa [image_mir_image_mir]
  · intro h; exact ⟨mir '' c, h, image_mir_image_mir c⟩

theorem image_mem_mirF : mir '' e ∈ mirF F ↔ e ∈ F := by
  rw [mem_mirF, image_mir_image_mir]

theorem mirF_mirF (F : Set (Set Point)) : mirF (mirF F) = F := by
  grind [mem_mirF, mirF]

theorem mirF_injective : Function.Injective (fun c => mir '' c) := fun a b hab => by
  simpa only [image_mir_image_mir] using (congrArg (fun c : Set Point => mir '' c) hab)

theorem mirF_finite : (mirF F).Finite ↔ F.Finite :=
  ⟨fun h => by rw [← mirF_mirF F]; exact h.image _, fun h => h.image _⟩

@[simp] theorem mirF_empty : mirF ∅ = ∅ := image_empty _

theorem mirF_nonempty : (mirF F).Nonempty ↔ F.Nonempty := image_nonempty

theorem mirF_subset : mirF F ⊆ mirF G ↔ F ⊆ G :=
  image_subset_image_iff mirF_injective

theorem mirF_union (F G : Set (Set Point)) : mirF (F ∪ G) = mirF F ∪ mirF G := image_union _ _ _

theorem sUnion_mirF (F : Set (Set Point)) : ⋃₀ mirF F = mir '' ⋃₀ F := by
  ext x
  rw [mem_image_mir, mem_sUnion, mem_sUnion]
  constructor
  · grind [mir, mirF]
  · rintro ⟨e, he, hx⟩
    exact ⟨mir '' e, image_mem_mirF.2 he, mem_image_mir.2 hx⟩

theorem freeIn_mir (D : Set Point) (F : Set (Set Point)) :
    freeIn (mir '' D) (mirF F) = mir '' freeIn D F := by
  grind [mir, sUnion_mirF, freeIn]

/-- **The regions of the mirrored family are the mirrored regions.** -/
theorem regionsIn_mir (D : Set Point) (F : Set (Set Point)) :
    regionsIn (mir '' D) (mirF F) = mirF (regionsIn D F) := by
  ext U
  rw [mem_mirF]
  unfold regionsIn
  rw [freeIn_mir]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mir z, mem_image_mir.1 hz, ?_⟩
    rw [image_connectedComponentIn_mir, image_mir_image_mir]
  · rintro ⟨z, hz, hU⟩
    refine ⟨mir z, by grind, ?_⟩
    rw [← image_mir_image_mir U, hU, image_connectedComponentIn_mir]

theorem touchesIn_mir {c : Set Point} :
    TouchesIn (mir '' D) (mir '' c) (mir '' U) ↔ TouchesIn D c U := by
  unfold TouchesIn
  rw [← image_inter mir_injective, closure_mir]
  constructor
  · grind [mir]
  · rintro ⟨z, hz⟩
    exact ⟨mir z, by grind⟩

/-! ## Mirrored models -/

/-- **`M'` is the mirror image of the model `M`**, its walk traversed backwards (shift `c`). -/
structure ModelMir (M M' : Model) (c : ℕ) : Prop where
  D : M'.D = mir '' M.D
  walk : WalkMir M.W M'.W c
  counted : ∀ p, p < M.W.n → (M'.counted p ↔ M.counted ((c + 2 * M.W.n - 1 - p) % M.W.n))
  Adm : M'.Adm = mirF M.Adm
  Full : M'.Full = mirF M.Full

/-- Cut keys lie in `[0, n)`. -/
theorem isCut_bounds {M : Model} (hx : M.IsCut F x) :
    0 ≤ x ∧ x < M.W.n := by
  obtain ⟨e, -, p, t, hA, rfl⟩ := hx
  have hp : (p : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hA.1
  exact ⟨by linarith [hA.2.1, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)], by linarith [hA.2.2.1]⟩

/-- For the empty family, the only arc is the pinned whole walk. -/
theorem isArc_empty {M : Model} :
    M.IsArc ∅ U a b ↔ a = 0 ∧ b = 0 ∧ 0 < M.W.n ∧
      ∀ p, ∀ t, p < M.W.n → 0 < t → t < 1 → M.Faces p t U := by
  have hnc : ∀ x, ¬ M.IsCut ∅ x := fun x ⟨_, he, _⟩ => he
  constructor
  · rintro ⟨-, han, -, -, hc, -, hf⟩
    obtain ⟨ha, hb⟩ : a = 0 ∧ b = 0 := by
      grind
    subst ha hb
    refine ⟨rfl, rfl, by exact_mod_cast han, fun p t hp ht0 ht1 => hf p t hp ht0 ht1 ?_⟩
    grind [sideInArc]
  · rintro ⟨rfl, rfl, hn, hf⟩
    have hn' : (0 : ℝ) < M.W.n := by exact_mod_cast hn
    grind [Model.IsArc]

/-- The arc weight of a degenerate interval `(a, a)`: every counted edge. -/
theorem arcWt_self (M : Model) (a : ℝ) :
    M.arcWt a a = {p : ℕ | p < M.W.n ∧ M.counted p}.ncard := by
  unfold Model.arcWt
  congr 1
  ext p
  simp only [mem_ofPred_eq]
  constructor
  · grind
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    unfold sideInArc
    simp only [lt_irrefl, ite_false]
    by_cases h : p + 1 / 2 = a
    · exact ⟨1 / 4, by norm_num, by norm_num, by grind⟩
    · rcases lt_or_gt_of_ne h with h | h
      all_goals grind

namespace ModelMir

variable {M M' : Model} {c : ℕ} (h : ModelMir M M' c)
include h

theorem n_eq : M'.W.n = M.W.n := h.walk.n_eq

/-- **Regions correspond.** -/
theorem regions (F : Set (Set Point)) : M'.regions (mirF F) = mirF (M.regions F) := by
  unfold Model.regions; rw [h.D, regionsIn_mir]

/-- **Degrees correspond.** -/
theorem deg (F : Set (Set Point)) (U : Set Point) : M'.deg (mirF F) (mir '' U) = M.deg F U := by
  unfold Model.deg
  rw [show {e' | e' ∈ mirF F ∧ TouchesIn M'.D e' (mir '' U)} =
      (fun e => mir '' e) '' {e | e ∈ F ∧ TouchesIn M.D e U} by
      ext e'
      constructor
      · rintro ⟨he, ht⟩
        refine ⟨mir '' e', ⟨mem_mirF.1 he, ?_⟩, image_mir_image_mir e'⟩
        rw [h.D] at ht
        rw [← touchesIn_mir, image_mir_image_mir]; omega
      grind [touchesIn_mir, mirF, D], Set.ncard_image_of_injective _ mirF_injective]

theorem deg' (F : Set (Set Point)) (U' : Set Point) :
    M'.deg (mirF F) U' = M.deg F (mir '' U') := by
  rw [← h.deg, image_mir_image_mir]

/-- **Cut keys correspond** (reflected keys). -/
theorem isCut (F : Set (Set Point)) (hx0 : 0 ≤ x') (hxn : x' < M.W.n) :
    M'.IsCut (mirF F) x' ↔ M.IsCut F (rk M.W.n c x') := by
  constructor
  · rintro ⟨e', he', p', t', hA, rfl⟩
    have hp := h.n_eq ▸ hA.1
    have hA' : M'.W.SideAttach (mir '' (mir '' e')) p' t' := by rwa [image_mir_image_mir]
    rw [h.walk.sideAttach_mir hp hA.2.1 hA.2.2.1] at hA'
    exact ⟨_, mem_mirF.1 he', _, _, hA', (posMir_key h.walk.c_lt hp hA.2.1 hA.2.2.1).symm⟩
  · rintro ⟨e, he, p, t, hA, hx⟩
    have hp := h.n_eq.symm ▸ hA.1
    have hA' : M.W.SideAttach (mir '' (mir '' e)) p t := by rwa [image_mir_image_mir]
    rw [h.walk.symm.sideAttach_mir hp hA.2.1 hA.2.2.1] at hA'
    refine ⟨_, ⟨e, he, rfl⟩, _, _, hA', ?_⟩
    rw [posMir_key h.walk.symm.c_lt hp hA.2.1 hA.2.2.1, h.n_eq, ← hx,
      rk_rk h.walk.c_lt hx0 hxn]

/-- **Facing reverses the walk edge.** -/
theorem faces {p' : ℕ} (hp : p' < M.W.n) (t' : ℝ) (U : Set Point) :
    M'.Faces p' t' (mir '' U) ↔ M.Faces ((c + 2 * M.W.n - 1 - p') % M.W.n) (1 - t') U := by
  unfold Model.Faces Model.wa Model.wb
  rw [h.n_eq, h.walk.vtx p' hp, h.walk.vtx _ (Nat.mod_lt _ h.walk.n_pos),
    idx_next h.walk.n_pos hp, idx_succ h.walk.n_pos hp]
  simp only [mem_image_mir, mir_offset, mir_mir, offset_rev]

/-- Facing at all interior edge positions. -/
theorem faces_all (U : Set Point) :
    (∀ p', ∀ t', p' < M'.W.n → 0 < t' → t' < 1 → M'.Faces p' t' (mir '' U)) ↔
      ∀ p, ∀ t, p < M.W.n → 0 < t → t < 1 → M.Faces p t U := by
  rw [h.n_eq]
  constructor
  · intro H p t hp ht0 ht1
    have := H _ (1 - t) (Nat.mod_lt (c + 2 * M.W.n - 1 - p) h.walk.n_pos) (by linarith) (by linarith)
    rwa [h.faces (Nat.mod_lt _ h.walk.n_pos), idx_q_invol h.walk.c_lt hp, sub_sub_cancel] at this
  · intro H p' t' hp ht0 ht1
    rw [h.faces hp]
    exact H _ _ (Nat.mod_lt _ h.walk.n_pos) (by linarith) (by linarith)

theorem rk_lt (hx0 : 0 ≤ x) (hxn : x < M.W.n) :
    0 ≤ rk M.W.n c x ∧ rk M.W.n c x < M.W.n := rk_bounds h.walk.c_lt hx0 hxn

/-- **Arcs correspond** (nonempty families): the arc `(a', b')` is the reflected arc
`(rk b', rk a')`. -/
theorem isArc (hF : F.Nonempty) (U : Set Point) (ha0 : 0 ≤ a')
    (han : a' < M.W.n) (hb0 : 0 ≤ b') (hbn : b' < M.W.n) :
    M'.IsArc (mirF F) (mir '' U) a' b' ↔
      M.IsArc F U (rk M.W.n c b') (rk M.W.n c a') := by
  have hn := h.walk.n_pos
  have hc := h.walk.c_lt
  set n := M.W.n with hn_def
  obtain ⟨ra0⟩ := h.rk_lt ha0 han
  obtain ⟨rb0⟩ := h.rk_lt hb0 hbn
  have hF' := (mirF_nonempty.2 hF).ne_empty
  have hF0 := hF.ne_empty
  have hnocut : (∀ x, sideInArc a' b' x → ¬ M'.IsCut (mirF F) x) ↔
      (∀ x, sideInArc (rk n c b') (rk n c a') x → ¬ M.IsCut F x) := by
    constructor
    · intro H x hx hcx
      obtain ⟨hx0, hxn⟩ := isCut_bounds hcx
      obtain ⟨r0, rn⟩ := h.rk_lt hx0 hxn
      apply H (rk n c x)
      · rw [auto sideInArc_rk, auto rk_rk]; omega
      · rw [h.isCut F r0 rn, auto rk_rk]; omega
    · intro H x' hx' hcx'
      obtain ⟨hx0, hxn⟩ := isCut_bounds hcx'
      rw [h.n_eq] at hxn
      exact H _ ((sideInArc_rk hc ha0 han hb0 hbn hx0 hxn).1 hx') ((h.isCut F hx0 hxn).1 hcx')
  have hfaces : (∀ p' : ℕ, ∀ t' : ℝ, p' < M'.W.n → 0 < t' → t' < 1 → sideInArc a' b' (p' + t') →
      M'.Faces p' t' (mir '' U)) ↔
      (∀ p : ℕ, ∀ t : ℝ, p < n → 0 < t → t < 1 → sideInArc (rk n c b') (rk n c a') (p + t) →
        M.Faces p t U) := by
    rw [h.n_eq]
    constructor
    · intro H p t hp ht0 ht1 hin
      have_hq
      have := H _ (1 - t) hq (by linarith) (by linarith) ?_
      · rwa [h.faces hq, idx_q_invol hc hp, sub_sub_cancel] at this
      · rw_sideInArc_rk
    · intro H p' t' hp ht0 ht1 hin
      have hpl : (p' : ℝ) + 1 ≤ n := by exact_mod_cast hp
      rw [h.faces hp]
      apply H _ _ (Nat.mod_lt _ hn) (by linarith) (by linarith)
      rw [← auto rk_edge]
      exact (sideInArc_rk hc ha0 han hb0 hbn (by positivity) (by linarith)).1 hin
  grind [Model.IsArc, n_eq, rk, isCut]

/-- **Arc weights correspond.** -/
theorem arcWt {a' b' : ℝ} (ha0 : 0 ≤ a') (han : a' < M.W.n) (hb0 : 0 ≤ b') (hbn : b' < M.W.n) :
    M'.arcWt a' b' = M.arcWt (rk M.W.n c b') (rk M.W.n c a') := by
  have hn := h.walk.n_pos
  have hc := h.walk.c_lt
  set n := M.W.n with hn_def
  unfold Model.arcWt
  rw [h.n_eq]
  refine Set.ncard_congr (fun p' _ => (c + 2 * n - 1 - p') % n) ?_ ?_ ?_
  · rintro p' ⟨hp, hcnt, t', ht0, ht1, hin⟩
    have hpl : (p' : ℝ) + 1 ≤ n := by exact_mod_cast hp
    refine ⟨Nat.mod_lt _ hn, (h.counted p' hp).1 hcnt, 1 - t', by linarith, by linarith, ?_⟩
    rw [← auto rk_edge]
    grind [sideInArc, rk]
  · rintro p₁ p₂ ⟨hp₁, -⟩ ⟨hp₂, -⟩ e
    rw [← idx_q_invol hc hp₁, ← idx_q_invol hc hp₂]
    grind
  · rintro p ⟨hp, hcnt, t, ht0, ht1, hin⟩
    have_hq
    refine ⟨(c + 2 * n - 1 - p) % n, ⟨hq, ?_, 1 - t, by linarith, by linarith, ?_⟩,
      idx_q_invol hc hp⟩
    · rw [h.counted _ hq, idx_q_invol hc hp]; omega
    · rw_sideInArc_rk

/-- **Weights correspond.** -/
theorem weight (F : Set (Set Point)) (U : Set Point) :
    M'.weight (mirF F) (mir '' U) = M.weight F U := by
  have hc := h.walk.c_lt
  unfold Model.weight
  congr 1
  rcases F.eq_empty_or_nonempty with rfl | hF
  · rw [mirF_empty]
    have e0 : M'.arcWt 0 0 = M.arcWt 0 0 := by
      rw [h.arcWt le_rfl (by exact_mod_cast h.walk.n_pos) le_rfl (by exact_mod_cast h.walk.n_pos), arcWt_self, arcWt_self]
    ext w
    simp only [mem_image, mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      obtain ⟨rfl, rfl, hn', hf⟩ := isArc_empty.1 hab
      exact ⟨0, 0, isArc_empty.2 ⟨rfl, rfl, h.walk.n_pos, (h.faces_all U).1 hf⟩, e0.symm⟩
    · rintro ⟨a, b, hab, rfl⟩
      obtain ⟨rfl, rfl, -, hf⟩ := isArc_empty.1 hab
      exact ⟨0, 0, isArc_empty.2 ⟨rfl, rfl, h.n_eq ▸ h.walk.n_pos, (h.faces_all U).2 hf⟩, e0⟩
  · ext w
    simp only [mem_image, mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨a', b', hab, rfl⟩
      have ha := hab.2.1; have hb := hab.2.2.2.1
      rw [h.n_eq] at ha hb
      refine ⟨_, _, (h.isArc hF U hab.1 ha hab.2.2.1 hb).1 hab, ?_⟩
      exact (h.arcWt hab.1 ha hab.2.2.1 hb).symm
    · rintro ⟨a, b, hab, rfl⟩
      obtain ⟨ra0, ran⟩ := h.rk_lt hab.1 hab.2.1
      obtain ⟨rb0, rbn⟩ := h.rk_lt hab.2.2.1 hab.2.2.2.1
      refine ⟨rk M.W.n c b, rk M.W.n c a, ?_, ?_⟩
      · rw [auto h.isArc hF U, rk_rk hc hab.1 hab.2.1,
          rk_rk hc hab.2.2.1 hab.2.2.2.1]
        omega
      · rw [auto h.arcWt, rk_rk hc hab.1 hab.2.1, rk_rk hc hab.2.2.1 hab.2.2.2.1]

/-- **Chord families correspond** (for the mirrored height polygon). -/
theorem chordFamily (Q : Polygon) (F : Set (Set Point)) :
    M'.ChordFamily Q.mir (mirF F) ↔ M.ChordFamily Q F := by
  unfold Model.ChordFamily
  rw [mirF_finite, h.Adm, mirF_subset, mir_n]
  have hy : ∀ k, (Q.mir.vtx k).2 = (Q.vtx k).2 := fun k => by rw [mir_vtx, mir_snd]
  constructor
  · rintro_h1
    refine ⟨h1, h2, fun e he => ?_⟩
    obtain ⟨k, hk, a, b, hab⟩ := h3 _ (image_mem_mirF.2 he)
    refine ⟨k, hk, -b, -a, ?_⟩
    rw [← image_mir_image_mir e, hab, hseg_mir, hy]
  grind [hseg_mir, mirF]
