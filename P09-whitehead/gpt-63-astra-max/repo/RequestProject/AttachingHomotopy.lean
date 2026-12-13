module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import RequestProject.Attachment

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped Classical

namespace FiniteChains.RelativeAttachment

section

open scoped unitInterval Topology

section
variable {D : Type u} [TopologicalSpace D] (S : Set D)

/-! Continuous pasting on the two ends and the side of a cylinder.
The side is any closed subspace, including an arbitrary disjoint family of
disk boundaries. -/

abbrev FullCylinderBoundary :=
  {z : I × D // z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ S}

variable {Z : Type v} [TopologicalSpace Z]

def fullCylinderPastingFun (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (z : FullCylinderBoundary S) :=
  if h₀ : z.val.1 = 0 then f₀ z.val.2
  else if h₁ : z.val.1 = 1 then f₁ z.val.2
  else H (z.val.1, ⟨z.val.2, (z.property.resolve_left h₀).resolve_left h₁⟩)

theorem fullCylinderPastingFun_zero (f₀ f₁ : C(D, Z)) H
    z (hz : z.val.1 = 0) :
    fullCylinderPastingFun S f₀ f₁ H z = f₀ z.val.2 := by
  simp_all [fullCylinderPastingFun]

theorem fullCylinderPastingFun_one (f₀ f₁ : C(D, Z)) H
    z (hz : z.val.1 = 1) :
    fullCylinderPastingFun S f₀ f₁ H z = f₁ z.val.2 := by
  simp_all [fullCylinderPastingFun]

theorem fullCylinderPastingFun_side (f₀ f₁ : C(D, Z)) H
    (h₀ : ∀ x, H (0, x) = f₀ x.val) (h₁ : ∀ x, H (1, x) = f₁ x.val)
    z hz :
    fullCylinderPastingFun S f₀ f₁ H z = H (z.val.1, ⟨z.val.2, hz⟩) := by
  grind [fullCylinderPastingFun_zero, fullCylinderPastingFun_one, fullCylinderPastingFun]

/-- Pasting on the full cylinder boundary, with exact formulas on each of
the three closed pieces. -/
def fullCylinderPasting (hS : IsClosed S) (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (h₀ : ∀ x, H (0, x) = f₀ x.val) (h₁ : ∀ x, H (1, x) = f₁ x.val) :
    C(FullCylinderBoundary S, Z) where
  toFun := fullCylinderPastingFun S f₀ f₁ H
  continuous_toFun := by
    let B₀ : Set (FullCylinderBoundary S) := {z | z.val.1 = 0}
    let B₁ : Set (FullCylinderBoundary S) := {z | z.val.1 = 1}
    let C : Set (FullCylinderBoundary S) := {z | z.val.2 ∈ S}
    have hb₀ : IsClosed B₀ := isClosed_eq (by fun_prop) continuous_const
    have hb₁ : IsClosed B₁ := isClosed_eq (by fun_prop) continuous_const
    have hc : IsClosed C := hS.preimage (continuous_snd.comp continuous_subtype_val)
    have hcover : (B₀ ∪ B₁) ∪ C = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      rcases z.property with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hf₀ : ContinuousOn (fullCylinderPastingFun S f₀ f₁ H) B₀ := by
      apply (f₀.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      exact fun z hz => fullCylinderPastingFun_zero S f₀ f₁ H z hz
    have hf₁ : ContinuousOn (fullCylinderPastingFun S f₀ f₁ H) B₁ := by
      apply (f₁.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      exact fun z hz => fullCylinderPastingFun_one S f₀ f₁ H z hz
    have hh : ContinuousOn (fullCylinderPastingFun S f₀ f₁ H) C := by
      rw [continuousOn_iff_continuous_restrict]
      let k : C(C, I × S) := {
        toFun := fun z => (z.val.val.1, ⟨z.val.val.2, z.property⟩)
        continuous_toFun := by fun_prop }
      have he : C.domRestrict (fullCylinderPastingFun S f₀ f₁ H) = H ∘ k := by
        funext z
        exact fullCylinderPastingFun_side S f₀ f₁ H h₀ h₁ z.val z.property
      rw [he]
      exact H.continuous.comp k.continuous
    rw [← continuousOn_univ, ← hcover]
    exact (hf₀.union_of_isClosed hf₁ hb₀ hb₁).union_of_isClosed hh (hb₀.union hb₁) hc

@[simp] theorem fullCylinderPasting_zero hS (f₀ f₁ : C(D, Z))
    H h₀
    h₁ d :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁ ⟨(0, d), Or.inl rfl⟩ = f₀ d :=
  fullCylinderPastingFun_zero S f₀ f₁ H _ rfl

@[simp] theorem fullCylinderPasting_one hS (f₀ f₁ : C(D, Z))
    H h₀
    h₁ d :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁ ⟨(1, d), Or.inr (Or.inl rfl)⟩ = f₁ d :=
  fullCylinderPastingFun_one S f₀ f₁ H _ rfl

@[simp] theorem fullCylinderPasting_side hS (f₀ f₁ : C(D, Z))
    H h₀
    h₁ t x :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁
      ⟨(t, x.val), Or.inr (Or.inr x.property)⟩ = H (t, x) :=
  fullCylinderPastingFun_side S f₀ f₁ H h₀ h₁ _ x.property

end

/-! Turn a homotopy with a contractible boundary track into a homotopy
relative to that boundary. Endpoint maps are retained exactly. -/

variable {D Z : Type u} [TopologicalSpace D] [TopologicalSpace Z] in
theorem homotopyRel_of_boundaryContraction S (hS : IsClosed S)
    (hext : HasHomotopyExtension
      (Subtype.val : FullCylinderBoundary S → I × D))
    {f₀ f₁ : C(D, Z)} (F : f₀.Homotopy f₁)
    (J : C(I × (I × S), Z))
    (hJ₀ : ∀ t a, J (0, (t, a)) = F (t, a.val))
    (hJ₁ : ∀ t a, J (1, (t, a)) = f₀ a.val)
    (hJl : ∀ s a, J (s, (0, a)) = f₀ a.val)
    (hJr : ∀ s a, J (s, (1, a)) = f₁ a.val) :
    f₀.HomotopicRel f₁ S := by
  let P₀ : C(D, C(I, Z)) := {
    toFun := fun d => ContinuousMap.const I (f₀ d)
    continuous_toFun := ContinuousMap.continuous_const'.comp f₀.continuous }
  let P₁ : C(D, C(I, Z)) := {
    toFun := fun d => ContinuousMap.const I (f₁ d)
    continuous_toFun := ContinuousMap.continuous_const'.comp f₁.continuous }
  let PS :=
    (J.comp ⟨fun z : (I × S) × I => (z.2, z.1), continuous_swap⟩).curry
  have hP₀ : ∀ a, PS (0, a) = P₀ a.val := by
    intro a
    apply ContinuousMap.ext
    exact fun s => hJl s a
  have hP₁ : ∀ a, PS (1, a) = P₁ a.val := by
    intro a
    apply ContinuousMap.ext
    exact fun s => hJr s a
  let PB :=
    fullCylinderPasting S hS P₀ P₁ PS hP₀ hP₁
  let HB :=
    PB.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  have hBleft s d :
      HB (s, ⟨(0, d), Or.inl rfl⟩) = f₀ d := by
    exact congrArg (fun f : C(I, Z) => f s)
      (fullCylinderPasting_zero S hS P₀ P₁ PS hP₀ hP₁ d)
  have hBright s d :
      HB (s, ⟨(1, d), Or.inr (Or.inl rfl)⟩) = f₁ d := by
    exact congrArg (fun f : C(I, Z) => f s)
      (fullCylinderPasting_one S hS P₀ P₁ PS hP₀ hP₁ d)
  have hBside s t a :
      HB (s, ⟨(t, a.val), Or.inr (Or.inr a.property)⟩) = J (s, (t, a)) := by
    exact congrArg (fun f : C(I, Z) => f s)
      (fullCylinderPasting_side S hS P₀ P₁ PS hP₀ hP₁ t a)
  have hB₀ : ∀ b : FullCylinderBoundary S, HB (0, b) = F b.val := by
    intro b
    rcases b.property with hb | hb | hb
    · have he : b = ⟨(0, b.val.2), Or.inl rfl⟩ := by
        apply Subtype.ext
        exact Prod.ext hb rfl
      rw [he, hBleft]
      exact (F.apply_zero _).symm
    · have he : b = ⟨(1, b.val.2), Or.inr (Or.inl rfl)⟩ := by
        apply Subtype.ext
        exact Prod.ext hb rfl
      rw [he, hBright]
      exact (F.apply_one _).symm
    · exact (hBside 0 b.val.1 ⟨b.val.2, hb⟩).trans (hJ₀ ..)
  obtain ⟨G, _, hGB⟩ := hext Z F.toContinuousMap HB hB₀
  refine ⟨{
    toFun := fun td => G (1, td)
    continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro d
    exact (hGB 1 ⟨(0, d), Or.inl rfl⟩).trans (hBleft 1 d)
  · intro d
    exact (hGB 1 ⟨(1, d), Or.inr (Or.inl rfl)⟩).trans (hBright 1 d)
  · intro t d hd
    exact (hGB 1 ⟨(t, d), Or.inr (Or.inr hd)⟩).trans
      ((hBside 1 t ⟨d, hd⟩).trans (hJ₁ t ⟨d, hd⟩))

/-! Cancelling a homotopy of attaching maps followed by its reverse. The
boundary contraction is explicit; full-cylinder extension makes the disk
homotopy stationary on the attaching boundary. -/

def backtrackTime (t : I) : I :=
  ⟨min (2 * t) (2 - 2 * t), by
    grind⟩

theorem backtrackTime_continuous : Continuous backtrackTime := by
  unfold backtrackTime
  fun_prop

theorem backtrackTime_zero : backtrackTime 0 = 0 := by
  simp [backtrackTime]

theorem backtrackTime_one : backtrackTime 1 = 0 := by
  simp [backtrackTime]

variable {D P : Type u} [TopologicalSpace D] [TopologicalSpace P]

/-- The composite of the two actual collar maps is homotopic to the
identity. All map equations below are discharged by `desc` in the final
construction of the attaching-homotopy equivalence. -/
theorem attachingBacktrack_homotopic_id S (hS : IsClosed S)
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁)
    (C : C(Space a₁ Subtype.val, Space a₀ Subtype.val))
    B
    (hCold : ∀ p, C (old a₁ Subtype.val p) = old a₀ Subtype.val p)
    (hBold : ∀ p, B (old a₀ Subtype.val p) = old a₁ Subtype.val p)
    (L₀ : C(I × D, Space a₀ Subtype.val))
    (L₁ : C(I × D, Space a₁ Subtype.val))
    (hL₀zero : ∀ d, L₀ (0, d) = cell a₀ Subtype.val d)
    (hL₁zero : ∀ d, L₁ (0, d) = cell a₁ Subtype.val d)
    (hL₀side : ∀ t a, L₀ (t, a.val) = old a₀ Subtype.val (H (t, a)))
    (hL₁side : ∀ t a, L₁ (t, a.val) = old a₁ Subtype.val (H.symm (t, a)))
    (hCcell : ∀ d, C (cell a₁ Subtype.val d) = L₀ (1, d))
    (hBcell : ∀ d, B (cell a₀ Subtype.val d) = L₁ (1, d)) :
    (C.comp B).Homotopic (ContinuousMap.id (Space a₀ Subtype.val)) := by
  let f₀ : C(D, Space a₀ Subtype.val) := ⟨cell a₀ Subtype.val, cell_continuous _ _⟩
  let fm :=
    C.comp ⟨cell a₁ Subtype.val, cell_continuous _ _⟩
  let f₁ := (C.comp B).comp f₀
  let F₀ : f₀.Homotopy fm := {
    toContinuousMap := L₀
    map_zero_left := hL₀zero
    map_one_left := fun d => (hCcell d).symm }
  let F₁ : fm.Homotopy f₁ := {
    toContinuousMap := C.comp L₁
    map_zero_left := fun d => congrArg C (hL₁zero d)
    map_one_left := fun d => congrArg C (hBcell d).symm }
  let F : f₀.Homotopy f₁ := F₀.trans F₁
  have hFside t a :
      F (t, a.val) = old a₀ Subtype.val (H (backtrackTime t, a)) := by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · change L₀ (_, a.val) = _
      rw [hL₀side]
      congr 2
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      change 2 * t = min (2 * (t : ℝ)) (2 - 2 * t)
      exact (min_eq_left (by linarith)).symm
    · change C (L₁ (_, a.val)) = _
      rw [hL₁side, hCold]
      change old a₀ Subtype.val (H (unitInterval.symm _, a)) = _
      congr 2
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      change 1 - (2 * t - 1) = min (2 * (t : ℝ)) (2 - 2 * t)
      rw [min_eq_right (by linarith)]
      ring
  have htime : Continuous (fun sta : I × (I × S) =>
      unitInterval.symm sta.1 * backtrackTime sta.2.1) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp
      (unitInterval.continuous_symm.comp continuous_fst)).mul
        (continuous_subtype_val.comp
          (backtrackTime_continuous.comp (continuous_fst.comp continuous_snd)))
  let J : C(I × (I × S), Space a₀ Subtype.val) := {
    toFun := fun sta => old a₀ Subtype.val
      (H (unitInterval.symm sta.1 * backtrackTime sta.2.1, sta.2.2))
    continuous_toFun := (old_continuous _ _).comp (H.continuous.comp
      (htime.prodMk (continuous_snd.comp continuous_snd))) }
  have hJ₀ t a : J (0, (t, a)) = F (t, a.val) := by
    change old a₀ Subtype.val (H (unitInterval.symm 0 * backtrackTime t, a)) = _
    simpa using (hFside t a).symm
  have hJ₁ t a : J (1, (t, a)) = f₀ a.val := by
    change old a₀ Subtype.val (H (unitInterval.symm 1 * backtrackTime t, a)) =
      cell a₀ Subtype.val a.val
    simp only [unitInterval.symm_one, zero_mul, H.apply_zero]
    exact (cell_boundary a₀ Subtype.val Subtype.val_injective a).symm
  have hJl s a : J (s, (0, a)) = f₀ a.val := by
    change old a₀ Subtype.val (H (unitInterval.symm s * backtrackTime 0, a)) =
      cell a₀ Subtype.val a.val
    rw [backtrackTime_zero, mul_zero, H.apply_zero]
    exact (cell_boundary a₀ Subtype.val Subtype.val_injective a).symm
  have hJr s a : J (s, (1, a)) = f₁ a.val := by
    change old a₀ Subtype.val (H (unitInterval.symm s * backtrackTime 1, a)) =
      C (B (cell a₀ Subtype.val a.val))
    rw [backtrackTime_one, mul_zero, H.apply_zero,
      cell_boundary a₀ Subtype.val Subtype.val_injective, hBold, hCold]
  obtain ⟨G⟩ := homotopyRel_of_boundaryContraction S hS hfull F J hJ₀ hJ₁ hJl hJr
  let HOld : C(I × P, Space a₀ Subtype.val) :=
    ⟨fun tp => old a₀ Subtype.val tp.2, (old_continuous _ _).comp continuous_snd⟩
  have hg : ∀ t a, HOld (t, a₀ a) = G (t, a.val) := by
    intro t a
    change old a₀ Subtype.val (a₀ a) = G (t, a.val)
    rw [G.eq_fst t a.property]
    exact (cell_boundary a₀ Subtype.val Subtype.val_injective a).symm
  let T := attachmentHomotopyPasting a₀ Subtype.val HOld G.toContinuousMap hg
  have Htotal : ContinuousMap.Homotopy (ContinuousMap.id (Space a₀ Subtype.val))
      (C.comp B) := {
    toContinuousMap := T
    map_zero_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a₀ Subtype.val z
      cases w with
      | inl p => rfl
      | inr d => exact (attachmentHomotopyPasting_cell a₀ Subtype.val
          HOld G.toContinuousMap hg 0 d).trans (G.apply_zero d)
    map_one_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a₀ Subtype.val z
      cases w with
      | inl p => exact ((congrArg C (hBold p)).trans (hCold p)).symm
      | inr d => exact (attachmentHomotopyPasting_cell a₀ Subtype.val
          HOld G.toContinuousMap hg 1 d).trans (G.apply_one d) }
  exact ⟨Htotal.symm⟩

/-! Homotopic attaching maps have homotopy equivalent attachment spaces.
The equivalence is the identity on the literal old summand. The inverse
and both homotopies are constructed using disk and cylinder extension. -/

theorem exists_attachingDiskExtension (S : Set D)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) :
    ∃ L : C(I × D, Space a₀ Subtype.val),
      (∀ d, L (0, d) = cell a₀ Subtype.val d) ∧
      ∀ t a, L (t, a.val) = old a₀ Subtype.val (H (t, a)) := by
  apply hext (Space a₀ Subtype.val)
    ⟨cell a₀ Subtype.val, cell_continuous ..⟩
    ((⟨old a₀ Subtype.val, old_continuous ..⟩ : C(P, Space a₀ Subtype.val)).comp
      H.toContinuousMap)
  intro a
  change old a₀ Subtype.val (H (0, a)) = cell a₀ Subtype.val a.val
  rw [H.apply_zero]
  exact (cell_boundary a₀ Subtype.val Subtype.val_injective a).symm

def attachingDiskExtension (S : Set D)
    hext
    (a₀ a₁ : C(S, P)) H :=
  Classical.choose (exists_attachingDiskExtension S hext a₀ a₁ H)

theorem attachingDiskExtension_zero (S : Set D)
    hext
    (a₀ a₁ : C(S, P)) H d :
    attachingDiskExtension S hext a₀ a₁ H (0, d) = cell a₀ Subtype.val d :=
  (Classical.choose_spec (exists_attachingDiskExtension S hext a₀ a₁ H)).1 d

theorem attachingDiskExtension_side (S : Set D)
    hext
    (a₀ a₁ : C(S, P)) H t a :
    attachingDiskExtension S hext a₀ a₁ H (t, a.val) = old a₀ Subtype.val (H (t, a)) :=
  (Classical.choose_spec (exists_attachingDiskExtension S hext a₀ a₁ H)).2 t a

def attachingBackwardMap (S : Set D)
    hext
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) :=
  desc a₁ Subtype.val ⟨old a₀ Subtype.val, old_continuous _ _⟩
    ((attachingDiskExtension S hext a₀ a₁ H).comp
      ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    (fun a => by
      simp [attachingDiskExtension_side])

@[simp] theorem attachingBackwardMap_old (S : Set D)
    hext
    a₀ a₁ H (p : P) :
    attachingBackwardMap S hext a₀ a₁ H (old a₁ Subtype.val p) = old a₀ Subtype.val p := rfl

@[simp] theorem attachingBackwardMap_cell (S : Set D)
    hext
    (a₀ a₁ : C(S, P)) H d :
    attachingBackwardMap S hext a₀ a₁ H (cell a₁ Subtype.val d) =
      attachingDiskExtension S hext a₀ a₁ H (1, d) := by
  simp [attachingBackwardMap, desc_cell]

def attachingHomotopyEquiv (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) :
    ContinuousMap.HomotopyEquiv (Space a₀ Subtype.val) (Space a₁ Subtype.val) where
  toFun := attachingBackwardMap S hext a₁ a₀ H.symm
  invFun := attachingBackwardMap S hext a₀ a₁ H
  left_inv := attachingBacktrack_homotopic_id S hS hfull a₀ a₁ H _ _
    (attachingBackwardMap_old S hext a₀ a₁ H)
    (attachingBackwardMap_old S hext a₁ a₀ H.symm)
    (attachingDiskExtension S hext a₀ a₁ H)
    (attachingDiskExtension S hext a₁ a₀ H.symm)
    (attachingDiskExtension_zero S hext a₀ a₁ H)
    (attachingDiskExtension_zero S hext a₁ a₀ H.symm)
    (attachingDiskExtension_side S hext a₀ a₁ H)
    (attachingDiskExtension_side S hext a₁ a₀ H.symm)
    (attachingBackwardMap_cell S hext a₀ a₁ H)
    (attachingBackwardMap_cell S hext a₁ a₀ H.symm)
  right_inv := by
    apply attachingBacktrack_homotopic_id S hS hfull a₁ a₀ H.symm _ _
      (attachingBackwardMap_old S hext a₁ a₀ H.symm)
      (attachingBackwardMap_old S hext a₀ a₁ H)
      (attachingDiskExtension S hext a₁ a₀ H.symm)
      (attachingDiskExtension S hext a₀ a₁ H)
      (attachingDiskExtension_zero S hext a₁ a₀ H.symm)
      (attachingDiskExtension_zero S hext a₀ a₁ H)
      (attachingDiskExtension_side S hext a₁ a₀ H.symm) _
      (attachingBackwardMap_cell S hext a₁ a₀ H.symm)
      (attachingBackwardMap_cell S hext a₀ a₁ H)
    intro t a
    simpa using attachingDiskExtension_side S hext a₀ a₁ H t a

end

section

open scoped unitInterval Topology ContinuousMap
variable {D P : Type u} [TopologicalSpace D] [TopologicalSpace P] (S : Set D) (a₀ a₁ : C(S, P))
  (H : a₀.Homotopy a₁) (L₀ : C(I × D, Space a₀ Subtype.val)) (L₁ : C(I × D, Space a₁ Subtype.val))
  (h₀ : ∀ d, L₀ (0, d) = cell a₀ Subtype.val d) (h₁ : ∀ d, L₁ (0, d) = cell a₁ Subtype.val d)
  (hs₀ : ∀ t a, L₀ (t, a.val) = old a₀ Subtype.val (H (t, a)))
  (hs₁ : ∀ t a, L₁ (t, a.val) = old a₁ Subtype.val (H.symm (t, a)))

/-! The attaching equivalence with specified extensions. -/

def chosenAttachingBackward :=
  desc a₁ Subtype.val ⟨old a₀ Subtype.val, old_continuous ..⟩
    (L₀.comp ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    fun a => by
      simp [hs₀, H.apply_one]

def chosenAttachingForward :=
  desc a₀ Subtype.val ⟨old a₁ Subtype.val, old_continuous ..⟩
    (L₁.comp ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    fun a => by
      simp [hs₁, H.symm.apply_one]

@[simp] theorem chosenAttachingBackward_cell d :
    chosenAttachingBackward S a₀ a₁ H L₀ hs₀ (cell a₁ Subtype.val d) = L₀ (1, d) := by
  simp [chosenAttachingBackward, desc_cell]

@[simp] theorem chosenAttachingForward_cell d :
    chosenAttachingForward S a₀ a₁ H L₁ hs₁ (cell a₀ Subtype.val d) = L₁ (1, d) := by
  simp [chosenAttachingForward, desc_cell]

def attachingHomotopyEquivOfExtensions (hS : IsClosed S)
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D)) :
    Space a₀ Subtype.val ≃ₕ Space a₁ Subtype.val where
  toFun := chosenAttachingForward S a₀ a₁ H L₁ hs₁
  invFun := chosenAttachingBackward S a₀ a₁ H L₀ hs₀
  left_inv := attachingBacktrack_homotopic_id S hS hfull a₀ a₁ H _ _
    (fun _ => rfl) (fun _ => rfl) L₀ L₁ h₀ h₁ hs₀ hs₁
    (chosenAttachingBackward_cell S a₀ a₁ H L₀ hs₀)
    (chosenAttachingForward_cell S a₀ a₁ H L₁ hs₁)
  right_inv := by
    apply attachingBacktrack_homotopic_id S hS hfull a₁ a₀ H.symm _ _
      (fun _ => rfl) (fun _ => rfl) L₁ L₀ h₁ h₀ hs₁ _
      (chosenAttachingForward_cell S a₀ a₁ H L₁ hs₁)
      (chosenAttachingBackward_cell S a₀ a₁ H L₀ hs₀)
    intro t a
    simpa using hs₀ t a

end

section

open scoped unitInterval Topology

section
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Homotopy extension on the entire boundary of `I × D`, including both
ends. The cylinder is the unit ball for the product supremum norm. -/

abbrev FullBallCylinderBoundary :=
  {z : I × ClosedUnitBall E // z.1 = 0 ∨ z.1 = 1 ∨ ‖z.2.val‖ = 1}

def ballCylinderForward (z : ClosedUnitBall (ℝ × E)) : I × ClosedUnitBall E :=
  (⟨(z.val.1 + 1) / 2, by
    have h : |z.val.1| ≤ 1 := by
      aesop
    grind⟩,
   ⟨z.val.2, (norm_snd_le z.val).trans z.property⟩)

def ballCylinderInverse (z : I × ClosedUnitBall E) : ClosedUnitBall (ℝ × E) :=
  ⟨(2 * z.1 - 1, z.2.val), by
    rw [Prod.norm_mk, Real.norm_eq_abs]
    grind⟩

/-- The cylinder is literally a ball in the product norm, after rescaling
its interval coordinate from `[-1,1]` to `[0,1]`. -/
def ballCylinderHomeomorph : ClosedUnitBall (ℝ × E) ≃ₜ I × ClosedUnitBall E where
  toFun := ballCylinderForward E
  invFun := ballCylinderInverse E
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change 2 * ((z.val.1 + 1) / 2) - 1 = z.val.1
      ring
    · rfl
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      change ((2 * z.1 - 1) + 1) / 2 = (z.1 : ℝ)
      ring
    · rfl
  continuous_toFun := by
    unfold ballCylinderForward
    fun_prop
  continuous_invFun := by
    unfold ballCylinderInverse
    fun_prop

section

omit [NormedSpace ℝ E]

theorem ballCylinderForward_boundary z :
    (ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).1 = 0 ∨
    (ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).1 = 1 ∨
    ‖(ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).2.val‖ = 1 := by
  have he : max |z.val.1| ‖z.val.2‖ = 1 := by
    have hz := z.property
    erw [Prod.norm_mk, Real.norm_eq_abs] at hz
    exact hz
  by_cases hs : ‖z.val.2‖ = 1
  · exact Or.inr (Or.inr hs)
  have hf : |z.val.1| = 1 := by
    grind
  by_cases hz : 0 ≤ z.val.1
  · right
    left
    apply Subtype.ext
    change (z.val.1 + 1) / 2 = 1
    rw [abs_of_nonneg hz] at hf
    linarith
  · left
    apply Subtype.ext
    change (z.val.1 + 1) / 2 = 0
    rw [abs_of_nonpos (le_of_not_ge hz)] at hf
    linarith

theorem ballCylinderInverse_boundary (z : FullBallCylinderBoundary E) :
    ‖((ballCylinderHomeomorph E).symm z.val).val‖ = 1 := by
  apply le_antisymm ((ballCylinderHomeomorph E).symm z.val).property
  change 1 ≤ max ‖2 * (z.val.1 : ℝ) - 1‖ ‖z.val.2.val‖
  rcases z.property with hz | hz | hz
  · simp_all
  · have ht : ‖2 * (z.val.1 : ℝ) - 1‖ = 1 := by norm_num [hz]
    simp_all
  · simp_all

end

/-- The sphere for the product norm is exactly the union of the two ends
and the side boundary of the disk cylinder. -/
def ballCylinderBoundaryHomeomorph : UnitBoundary (ℝ × E) ≃ₜ FullBallCylinderBoundary E where
  toFun z := ⟨ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z),
    ballCylinderForward_boundary E z⟩
  invFun z := ⟨((ballCylinderHomeomorph E).symm z.val).val,
    ballCylinderInverse_boundary E z⟩
  left_inv z := by
    aesop
  right_inv z := by
    apply Subtype.ext
    exact (ballCylinderHomeomorph E).apply_symm_apply z.val
  continuous_toFun :=
    ((ballCylinderHomeomorph E).continuous.comp
      (unitBoundaryInclusion (ℝ × E)).continuous).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp
      ((ballCylinderHomeomorph E).symm.continuous.comp continuous_subtype_val)).subtype_mk _

/-- Relative homotopy extension that also keeps both endpoint disk maps
fixed. This is the geometric input for cancelling a boundary backtrack. -/
theorem fullBallCylinderBoundary_hasHomotopyExtension :
    HasHomotopyExtension (Subtype.val : FullBallCylinderBoundary E → I × ClosedUnitBall E) :=
  (unitBoundary_hasHomotopyExtension (ℝ × E)).homeomorph
    (ballCylinderBoundaryHomeomorph E) (ballCylinderHomeomorph E) Subtype.val
    fun _ => rfl

end

variable {J : Type u} {D : J → Type u} [∀ j, TopologicalSpace (D j)]

/-! Disk and cylinder homotopy extension for arbitrary disjoint families.
The construction never puts a finiteness condition on the family. -/

def sigmaCylinderHomeomorph : (Σ j, I × D j) ≃ₜ I × (Σ j, D j) where
  toFun z := (z.2.1, ⟨z.1, z.2.2⟩)
  invFun z := ⟨z.2.1, (z.1, z.2.2)⟩
  left_inv z := rfl
  right_inv z := rfl
  continuous_toFun := continuous_sigma fun _ =>
    continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
  continuous_invFun := by
    let swapFibres : (Σ j, D j × I) → Σ j, I × D j := fun z => ⟨z.1, (z.2.2, z.2.1)⟩
    have hs : Continuous swapFibres := continuous_sigma fun _ =>
      continuous_sigmaMk.comp continuous_swap
    exact hs.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

def SigmaSubspace (S : ∀ j, Set (D j)) : Set (Σ j, D j) := {d | d.2 ∈ S d.1}

theorem sigmaSubspace_isClosed (S : ∀ j, Set (D j)) (hS : ∀ j, IsClosed (S j)) :
    IsClosed (SigmaSubspace S) :=
  isClosed_sigma_iff.mpr hS

theorem sigmaSubspace_hasHomotopyExtension S
    (h : ∀ j, HasHomotopyExtension (Subtype.val : S j → D j)) :
    HasHomotopyExtension (Subtype.val : SigmaSubspace S → Σ j, D j) := by
  intro Z _ f H h₀
  have hex j : ∃ G : C(I × D j, Z),
      (∀ d, G (0, d) = f ⟨j, d⟩) ∧
      ∀ t (a : S j), G (t, a.val) = H (t, ⟨⟨j, a.val⟩, a.property⟩) := by
    let k : C(S j, SigmaSubspace S) :=
      ⟨fun a => ⟨⟨j, a.val⟩, a.property⟩,
        (continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _⟩
    exact h j Z (f.comp ⟨Sigma.mk j, continuous_sigmaMk⟩)
      (H.comp ⟨fun ta => (ta.1, k ta.2),
        continuous_fst.prodMk (k.continuous.comp continuous_snd)⟩)
      fun a => h₀ (k a)
  choose G hG₀ hGA using hex
  let F : C((Σ j, D j), C(I, Z)) := {
    toFun := fun d => ((G d.1).comp ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma fun j =>
      ((G j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous }
  let L := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  refine ⟨L, ?_, ?_⟩
  · rintro ⟨j, d⟩
    exact hG₀ j d
  · intro t ⟨⟨j, d⟩, hd⟩
    exact hGA j t ⟨d, hd⟩

theorem sigmaFullCylinder_hasHomotopyExtension S
    (h : ∀ j, HasHomotopyExtension
      (Subtype.val : FullCylinderBoundary (S j) → I × D j)) :
    HasHomotopyExtension
      (Subtype.val : FullCylinderBoundary (SigmaSubspace S) → I × (Σ j, D j)) := by
  intro Z _ f H h₀
  have hex j : ∃ G : C(I × (I × D j), Z),
      (∀ td, G (0, td) = f (td.1, ⟨j, td.2⟩)) ∧
      ∀ s (b : FullCylinderBoundary (S j)),
        G (s, b.val) = H (s, ⟨(b.val.1, ⟨j, b.val.2⟩), b.property⟩) := by
    let k : C(I × D j, I × (Σ j, D j)) :=
      ⟨fun td => (td.1, ⟨j, td.2⟩),
        continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)⟩
    let kb : C(FullCylinderBoundary (S j), FullCylinderBoundary (SigmaSubspace S)) :=
      ⟨fun b => ⟨k b.val, b.property⟩, (k.continuous.comp continuous_subtype_val).subtype_mk _⟩
    exact h j Z (f.comp k)
      (H.comp ⟨fun sb => (sb.1, kb sb.2),
        continuous_fst.prodMk (kb.continuous.comp continuous_snd)⟩)
      fun b => h₀ (kb b)
  choose G hG₀ hGA using hex
  let F : C((Σ j, I × D j), C(I, Z)) := {
    toFun := fun d => ((G d.1).comp ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma fun j =>
      ((G j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous }
  let L : C(I × (I × (Σ j, D j)), Z) := F.uncurry.comp
    ⟨fun s_td => (sigmaCylinderHomeomorph.symm s_td.2, s_td.1),
      (sigmaCylinderHomeomorph.symm.continuous.comp continuous_snd).prodMk
        continuous_fst⟩
  refine ⟨L, ?_, ?_⟩
  · rintro ⟨t, ⟨j, d⟩⟩
    exact hG₀ j (t, d)
  · intro s ⟨⟨t, ⟨j, d⟩⟩, hb⟩
    exact hGA j s ⟨(t, d), hb⟩

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

def unitBoundarySubspaceHomeomorph :
    UnitBoundary E ≃ₜ {d : ClosedUnitBall E // ‖d.val‖ = 1} where
  toFun d := ⟨unitBoundaryInclusion E d, d.property⟩
  invFun d := ⟨d.val.val, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (unitBoundaryInclusion E).continuous.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem unitBoundarySubspace_hasHomotopyExtension :
    HasHomotopyExtension
      (Subtype.val : {d : ClosedUnitBall E // ‖d.val‖ = 1} → ClosedUnitBall E) :=
  (unitBoundary_hasHomotopyExtension E).homeomorph
    (unitBoundarySubspaceHomeomorph E) (Homeomorph.refl _) Subtype.val fun _ => rfl

theorem diskFamilySubspace_hasHomotopyExtension J :
    HasHomotopyExtension
      (Subtype.val : SigmaSubspace (fun _ : J => {d : ClosedUnitBall E | ‖d.val‖ = 1}) →
        Σ _ : J, ClosedUnitBall E) :=
  sigmaSubspace_hasHomotopyExtension _ fun _ => unitBoundarySubspace_hasHomotopyExtension E

theorem diskFamilyFullCylinder_hasHomotopyExtension J :
    HasHomotopyExtension (Subtype.val :
      FullCylinderBoundary (SigmaSubspace fun _ : J => {d : ClosedUnitBall E | ‖d.val‖ = 1}) →
        I × (Σ _ : J, ClosedUnitBall E)) :=
  sigmaFullCylinder_hasHomotopyExtension _ fun _ =>
    fullBallCylinderBoundary_hasHomotopyExtension E

end

section

open scoped Topology unitInterval
variable {J K E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [TopologicalSpace Y]

/-! Explicit disk extensions, natural in the base map and disk labels. -/

theorem ballHomotopyExtension_natural
    (f : C(X, Y)) d d'
    H H'
    h₀
    h₀'
    (hd : ∀ x, f (d x) = d' x) (hH : ∀ t a, f (H (t, a)) = H' (t, a))
    t (x : ClosedUnitBall E) :
    f (ballHomotopyExtension d H h₀ (t, x)) =
      ballHomotopyExtension d' H' h₀' (t, x) := by
  let z := ballCylinderRetraction (t, x)
  change f (if hz : z.val.1 = 0 then d z.val.2 else
      H (z.val.1, ⟨z.val.2.val, z.property.resolve_left hz⟩)) =
    if hz : z.val.1 = 0 then d' z.val.2 else
      H' (z.val.1, ⟨z.val.2.val, z.property.resolve_left hz⟩)
  split_ifs with hz
  · exact hd _
  · exact hH ..

variable (r₀ r₁ : C(BoundaryFamily J E, X)) (H : r₀.Homotopy r₁)

omit [NormedSpace ℝ E] in
theorem naturalDiskBoundaryStart j a :
    old r₀ (boundaryFamilyInclusion J E) (H (0, ⟨j, a⟩)) =
      cell r₀ (boundaryFamilyInclusion J E) ⟨j, unitBoundaryInclusion E a⟩ := by
  rw [H.apply_zero]
  exact (cell_boundary r₀ _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    ⟨j, a⟩).symm

def naturalDiskExtensionAt j :=
  ballHomotopyExtension
    ⟨fun x => cell r₀ (boundaryFamilyInclusion J E) ⟨j, x⟩,
      (cell_continuous ..).comp
        continuous_sigmaMk⟩
    ⟨fun ta => old r₀ (boundaryFamilyInclusion J E) (H (ta.1, ⟨j, ta.2⟩)),
      (old_continuous ..).comp (H.continuous.comp
        (continuous_fst.prodMk
          (continuous_sigmaMk.comp
            continuous_snd)))⟩
    (naturalDiskBoundaryStart r₀ r₁ H j)

def naturalDiskExtension :=
  (⟨fun z : Σ _ : J, I × ClosedUnitBall E => naturalDiskExtensionAt r₀ r₁ H z.1 z.2,
    continuous_sigma fun j => (naturalDiskExtensionAt r₀ r₁ H j).continuous⟩ :
      C((Σ _ : J, I × ClosedUnitBall E), DiskAttachment r₀)).comp
    sigmaCylinderHomeomorph.symm.toContinuousMap

theorem naturalDiskExtension_zero d :
    naturalDiskExtension r₀ r₁ H (0, d) = cell r₀ (boundaryFamilyInclusion J E) d := by
  change naturalDiskExtensionAt r₀ r₁ H d.1 (0, d.2) = _
  unfold naturalDiskExtensionAt
  rw [ballHomotopyExtension_zero]
  rfl

theorem naturalDiskExtension_boundary t a :
    naturalDiskExtension r₀ r₁ H (t, boundaryFamilyInclusion J E a) =
      old r₀ (boundaryFamilyInclusion J E) (H (t, a)) := by
  change naturalDiskExtensionAt r₀ r₁ H a.1 (t, unitBoundaryInclusion E a.2) = _
  simp [naturalDiskExtensionAt, ballHomotopyExtension_boundary]

def naturalDiskBackward :=
  desc r₁ (boundaryFamilyInclusion J E)
    ⟨old r₀ (boundaryFamilyInclusion J E), old_continuous ..⟩
    ((naturalDiskExtension r₀ r₁ H).comp
      ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    fun a => by
      simp [naturalDiskExtension_boundary]

@[simp] theorem naturalDiskBackward_cell d :
    naturalDiskBackward r₀ r₁ H (cell r₁ (boundaryFamilyInclusion J E) d) =
      naturalDiskExtension r₀ r₁ H (1, d) := by
  simp [naturalDiskBackward, desc_cell]

variable (s₀ s₁ : C(BoundaryFamily K E, Y)) (G : s₀.Homotopy s₁) (f : C(X, Y)) (i : J → K)
  (h₀ : ∀ j a, f (r₀ ⟨j, a⟩) = s₀ ⟨i j, a⟩) (h₁ : ∀ j a, f (r₁ ⟨j, a⟩) = s₁ ⟨i j, a⟩)
  (hH : ∀ t j a, f (H (t, ⟨j, a⟩)) = G (t, ⟨i j, a⟩))
include hH

theorem naturalDiskExtension_natural t j x :
    diskFamilyMap r₀ s₀ f i h₀ (naturalDiskExtension r₀ r₁ H (t, ⟨j, x⟩)) =
      naturalDiskExtension s₀ s₁ G (t, ⟨i j, x⟩) := by
  apply ballHomotopyExtension_natural (diskFamilyMap r₀ s₀ f i h₀) _ _ _ _
    (naturalDiskBoundaryStart r₀ r₁ H j) (naturalDiskBoundaryStart s₀ s₁ G (i j))
  · intro d
    exact diskFamilyMap_cell r₀ s₀ f i h₀ j d
  · intro τ a
    change diskFamilyMap r₀ s₀ f i h₀
      (old r₀ (boundaryFamilyInclusion J E) (H (τ, ⟨j, a⟩))) =
        old s₀ (boundaryFamilyInclusion K E) (G (τ, ⟨i j, a⟩))
    rw [diskFamilyMap_old, hH]

theorem naturalDiskBackward_natural :
    (diskFamilyMap r₀ s₀ f i h₀).comp (naturalDiskBackward r₀ r₁ H) =
      (naturalDiskBackward s₀ s₁ G).comp (diskFamilyMap r₁ s₁ f i h₁) := by
  apply hom_ext r₁ (boundaryFamilyInclusion J E)
  · intro x
    rfl
  · rintro ⟨j, x⟩
    dsimp only [ContinuousMap.comp_apply]
    erw [naturalDiskBackward_cell, naturalDiskExtension_natural r₀ r₁ H s₀ s₁ G f i h₀ hH,
      diskFamilyMap_cell, naturalDiskBackward_cell]

end

section
variable {A D P : Type u} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace P]

/-! Reparametrizing the boundary changes neither the literal old points
nor the attached disk points, and gives a genuine homeomorphism. -/

def attachmentBoundaryReparamForward (a : A → P) (i : A → D) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :=
  desc a i ⟨old (a ∘ b.symm) Subtype.val, old_continuous _ _⟩
    ⟨cell (a ∘ b.symm) Subtype.val, cell_continuous _ _⟩ (fun x => by
      change old (a ∘ b.symm) Subtype.val (a x) = cell (a ∘ b.symm) Subtype.val (i x)
      rw [← hb x, cell_boundary _ Subtype.val Subtype.val_injective]
      simp)

def attachmentBoundaryReparamBackward (a : A → P) i
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :=
  desc (a ∘ b.symm) Subtype.val ⟨old a i, old_continuous ..⟩
    ⟨cell a i, cell_continuous ..⟩ fun x => by
      change old a i (a (b.symm x)) = cell a i x.val
      have hx :=
        (hb (b.symm x)).symm.trans (congrArg Subtype.val (b.apply_symm_apply x))
      rw [← hx, cell_boundary a i hi]

def attachmentBoundaryReparam (a : A → P) i
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :
    Space a i ≃ₜ Space (a ∘ b.symm) Subtype.val where
  toFun := attachmentBoundaryReparamForward a i S b hb
  invFun := attachmentBoundaryReparamBackward a i hi S b hb
  left_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective a i z
    cases w with
    | inl p => rfl
    | inr d =>
      change desc _ _ _ _ _ (desc _ _ _ _ _ (cell a i d)) = cell a i d
      simp
  right_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective (a ∘ b.symm) Subtype.val z
    cases w with
    | inl p => rfl
    | inr d =>
      change desc _ _ _ _ _ (desc _ _ _ _ _ (cell (a ∘ b.symm) Subtype.val d)) = _
      simp only [desc_cell, ContinuousMap.coe_mk]
      rfl
  continuous_toFun := (attachmentBoundaryReparamForward a i S b hb).continuous
  continuous_invFun := (attachmentBoundaryReparamBackward a i hi S b hb).continuous

@[simp] theorem attachmentBoundaryReparam_cell (a : A → P) i
    hi S
    b hb (d : D) :
    attachmentBoundaryReparam a i hi S b hb (cell a i d) =
      cell (a ∘ b.symm) Subtype.val d := by
  change attachmentBoundaryReparamForward a i S b hb (cell a i d) = _
  simp [attachmentBoundaryReparamForward, desc_cell]

@[simp] theorem attachmentBoundaryReparam_symm_cell (a : A → P) i
    hi S
    b hb (d : D) :
    (attachmentBoundaryReparam a i hi S b hb).symm (cell (a ∘ b.symm) Subtype.val d) =
      cell a i d := by
  change attachmentBoundaryReparamBackward a i hi S b hb
    (cell (a ∘ b.symm) Subtype.val d) = _
  simp [attachmentBoundaryReparamBackward, desc_cell]

end

section

open scoped Topology
variable {X J E : Type} [TopologicalSpace X] [NormedAddCommGroup E] (r : BoundaryFamily J E → X)
  (p : J → Prop)

/-! Partition an arbitrary disk family and attach its two parts successively.
The homeomorphism is constructed directly from both quotient universal maps. -/

def partitionFirstAttaching : BoundaryFamily {j : J // p j} E → X :=
  fun a => r ⟨a.1.val, a.2⟩

def partitionRestAttaching : BoundaryFamily {j : J // ¬p j} E →
    DiskAttachment (partitionFirstAttaching r p) :=
  fun a => old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
    (r ⟨a.1.val, a.2⟩)

abbrev PartitionAttachment := DiskAttachment (partitionRestAttaching r p)

def partitionDiskForget (s : J → Prop) :
    C(DiskFamily {j : J // s j} E, DiskFamily J E) where
  toFun d := ⟨d.1.val, d.2⟩
  continuous_toFun := continuous_sigma fun j =>
    continuous_sigmaMk (σ := fun _ : J => ClosedUnitBall E) (i := j.val)

def partitionFirstInto :=
  desc (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
    ⟨old r (boundaryFamilyInclusion J E), old_continuous ..⟩
    ((⟨cell r (boundaryFamilyInclusion J E), cell_continuous ..⟩ : C(DiskFamily J E, _)).comp
      (partitionDiskForget p))
    fun a => (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
      ⟨a.1.val, a.2⟩).symm

def partitionFlatten :=
  desc (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
    (partitionFirstInto r p)
    ((⟨cell r (boundaryFamilyInclusion J E), cell_continuous ..⟩ : C(DiskFamily J E, _)).comp
      (partitionDiskForget fun j => ¬p j))
    fun a => (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
      ⟨a.1.val, a.2⟩).symm

@[simp] theorem partitionFlatten_firstCell d :
    partitionFlatten r p
      (old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
        (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) d)) =
      cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩ := by
  change partitionFirstInto r p
    (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) d) = _
  unfold partitionFirstInto
  rw [desc_cell]
  rfl

@[simp] theorem partitionFlatten_restCell d :
    partitionFlatten r p
      (cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E) d) =
      cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩ := by
  unfold partitionFlatten
  rw [desc_cell]
  rfl

def partitionCellMap : C(DiskFamily J E, PartitionAttachment r p) where
  toFun d := if h : p d.1 then
    old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
        ⟨⟨d.1, h⟩, d.2⟩)
    else cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      ⟨⟨d.1, h⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro j
    by_cases hj : p j
    · simp only [dif_pos hj]
      exact (old_continuous ..).comp ((cell_continuous ..).comp
        (continuous_sigmaMk (σ := fun _ : {j : J // p j} => ClosedUnitBall E) (i := ⟨j, hj⟩)))
    · simp only [dif_neg hj]
      exact (cell_continuous ..).comp
        (continuous_sigmaMk (σ := fun _ : {j : J // ¬p j} => ClosedUnitBall E) (i := ⟨j, hj⟩))

theorem partitionCellMap_boundary a :
    old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      (old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) (r a)) =
      partitionCellMap r p (boundaryFamilyInclusion J E a) := by
  rcases a with ⟨j, a⟩
  by_cases hj : p j
  · simp only [partitionCellMap, ContinuousMap.coe_mk, boundaryFamilyInclusion, dif_pos hj]
    exact congrArg (old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E))
      (cell_boundary (partitionFirstAttaching r p) _
        (boundaryFamilyInclusion_isClosedEmbedding {j // p j} E).injective
        ⟨⟨j, hj⟩, a⟩).symm
  · simp only [partitionCellMap, ContinuousMap.coe_mk, boundaryFamilyInclusion, dif_neg hj]
    exact (cell_boundary (partitionRestAttaching r p) _
      (boundaryFamilyInclusion_isClosedEmbedding {j // ¬p j} E).injective
      ⟨⟨j, hj⟩, a⟩).symm

def partitionRegroup :=
  desc r (boundaryFamilyInclusion J E)
    ((⟨old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E),
      old_continuous ..⟩ : C(DiskAttachment (partitionFirstAttaching r p), _)).comp
        ⟨old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E),
          old_continuous ..⟩)
    (partitionCellMap r p) (partitionCellMap_boundary r p)

@[simp] theorem partitionRegroup_firstCell d :
    partitionRegroup r p (cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩) =
      old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
        (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) d) := by
  erw [desc_cell]
  simp only [partitionCellMap, ContinuousMap.coe_mk, dif_pos d.1.property]

@[simp] theorem partitionRegroup_restCell d :
    partitionRegroup r p (cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩) =
      cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E) d := by
  erw [desc_cell]
  simp only [partitionCellMap, ContinuousMap.coe_mk, dif_neg d.1.property]

/-- Regrouping preserves each disk point and every old point, with the
original quotient topologies on both sides. -/
def diskAttachmentPartitionHomeomorph : DiskAttachment r ≃ₜ PartitionAttachment r p where
  toFun := partitionRegroup r p
  invFun := partitionFlatten r p
  left_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J E) z
    cases w with
    | inl x => rfl
    | inr d =>
        by_cases hd : p d.1
        · exact (congrArg (partitionFlatten r p)
            (partitionRegroup_firstCell r p ⟨⟨d.1, hd⟩, d.2⟩)).trans
            (partitionFlatten_firstCell r p ⟨⟨d.1, hd⟩, d.2⟩)
        · exact (congrArg (partitionFlatten r p)
            (partitionRegroup_restCell r p ⟨⟨d.1, hd⟩, d.2⟩)).trans
            (partitionFlatten_restCell r p ⟨⟨d.1, hd⟩, d.2⟩)
  right_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective (partitionRestAttaching r p)
      (boundaryFamilyInclusion {j // ¬p j} E) z
    cases w with
    | inl y =>
        obtain ⟨w, rfl⟩ := quotientMap_surjective (partitionFirstAttaching r p)
          (boundaryFamilyInclusion {j // p j} E) y
        cases w with
        | inl x => rfl
        | inr d => exact (congrArg (partitionRegroup r p)
            (partitionFlatten_firstCell r p d)).trans (partitionRegroup_firstCell r p d)
    | inr d => exact (congrArg (partitionRegroup r p)
        (partitionFlatten_restCell r p d)).trans (partitionRegroup_restCell r p d)
  continuous_toFun := (partitionRegroup r p).continuous
  continuous_invFun := (partitionFlatten r p).continuous

theorem partitionRestAttaching_continuous (hr : Continuous r) :
    Continuous (partitionRestAttaching r p) := by
  apply (old_continuous ..).comp
  simp_all

end

section

open Topology

section
variable {J K X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] (r : BoundaryFamily K E → X)
  (e : J ≃ K) (q : ∀ _ : J, C(ClosedUnitBall E, ClosedUnitBall E))
  (b : ∀ _ : J, C(UnitBoundary E, UnitBoundary E))
  (hb : ∀ j z, q j (unitBoundaryInclusion E z) = unitBoundaryInclusion E (b j z))
  (hq : ∀ j, IsQuotientMap (q j)) (hint : ∀ j x, ‖(q j x).val‖ < 1 ↔ ‖x.val‖ < 1)
  (hinj : ∀ j, Set.InjOn (q j) {x | ‖x.val‖ < 1})

/-! A closed-disk quotient which preserves the interior bijectively may
replace the characteristic parametrization of an attached cell. Boundary
arcs may collapse: they were already attached to the old space. This
constructs an actual homeomorphism, also for infinite cell families. -/

def reparametrizedAttaching (a : BoundaryFamily J E) :=
  r ⟨e a.1, b a.1 a.2⟩

def reparametrizedDiskFamily : C(DiskFamily J E, DiskFamily K E) where
  toFun d := ⟨e d.1, q d.1 d.2⟩
  continuous_toFun := continuous_sigma fun j =>
    (show Continuous (Sigma.mk (e j)) from
      continuous_sigmaMk).comp (q j).continuous

include hint in
theorem reparametrizedDiskFamily_boundary_iff d :
    reparametrizedDiskFamily e q d ∈ Set.range (boundaryFamilyInclusion K E) ↔
      d ∈ Set.range (boundaryFamilyInclusion J E) := by
  rw [boundaryFamilyInclusion_range, boundaryFamilyInclusion_range]
  change ‖(q d.1 d.2).val‖ = 1 ↔ ‖d.2.val‖ = 1
  grind

include hinj in
theorem reparametrizedDiskFamily_injective_interior
    d d'
    (hd : d ∉ Set.range (boundaryFamilyInclusion J E))
    (hd' : d' ∉ Set.range (boundaryFamilyInclusion J E))
    (he : reparametrizedDiskFamily e q d = reparametrizedDiskFamily e q d') : d = d' := by
  rcases d with ⟨j, x⟩
  rcases d' with ⟨k, y⟩
  have hjk : j = k := e.injective (congrArg Sigma.fst he)
  subst k
  have hxy := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hx := lt_of_le_of_ne x.property
    fun h => hd ((boundaryFamilyInclusion_range J E _).mpr h)
  have hy := lt_of_le_of_ne y.property
    fun h => hd' ((boundaryFamilyInclusion_range J E _).mpr h)
  exact congrArg (Sigma.mk j) (hinj j hx hy hxy)

include hq in
theorem reparametrizedDiskFamily_isQuotientMap :
    IsQuotientMap (reparametrizedDiskFamily e q) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · rintro ⟨k, y⟩
    obtain ⟨j, rfl⟩ := e.surjective k
    obtain ⟨x, rfl⟩ := (hq j).surjective y
    exact ⟨⟨j, x⟩, rfl⟩
  · intro S
    constructor
    · intro hS
      exact hS.preimage (reparametrizedDiskFamily e q).continuous
    · intro hS
      apply isClosed_sigma_iff.mpr
      intro k
      obtain ⟨j, rfl⟩ := e.surjective k
      apply (hq j).isClosed_preimage.mp
      exact (isClosed_sigma_iff.mp hS) j

def reparametrizedOldAndDisks : X ⊕ DiskFamily J E → X ⊕ DiskFamily K E :=
  Sum.map id (reparametrizedDiskFamily e q)

include hq in
theorem reparametrizedOldAndDisks_isQuotientMap :
    IsQuotientMap (reparametrizedOldAndDisks (X := X) e q) := by
  have hQ := reparametrizedDiskFamily_isQuotientMap e q hq
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · rintro (x | d)
    · exact ⟨Sum.inl x, rfl⟩
    · obtain ⟨d', rfl⟩ := hQ.surjective d
      exact ⟨Sum.inr d', rfl⟩
  · intro S
    rw [isClosed_sum_iff, isClosed_sum_iff]
    change (IsClosed (Sum.inl ⁻¹' S) ∧ IsClosed (Sum.inr ⁻¹' S)) ↔
      (IsClosed (Sum.inl ⁻¹' S) ∧
        IsClosed ((reparametrizedDiskFamily e q) ⁻¹' (Sum.inr ⁻¹' S)))
    exact and_congr Iff.rfl hQ.isClosed_preimage.symm

def reparametrizedDiskEvaluation :=
  (⟨cell r (boundaryFamilyInclusion K E), cell_continuous r _⟩ :
    C(DiskFamily K E, DiskAttachment r)).comp
    (reparametrizedDiskFamily e q)

include hint in
theorem reparametrizedDiskEvaluation_separation d :
    reparametrizedDiskEvaluation r e q d ∈ Set.range (old r (boundaryFamilyInclusion K E)) ↔
      d ∈ Set.range (boundaryFamilyInclusion J E) := by
  rw [← reparametrizedDiskFamily_boundary_iff e q hint d]
  let d' := reparametrizedDiskFamily e q d
  change cell r (boundaryFamilyInclusion K E) d' ∈ Set.range (old r _) ↔
    d' ∈ Set.range (boundaryFamilyInclusion K E)
  constructor
  · rintro ⟨x, hx⟩
    by_contra hd
    rw [cell_of_not_mem r _ d' hd] at hx
    exact Sum.inl_ne_inr hx
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact ⟨r a, (cell_boundary r _
      (boundaryFamilyInclusion_isClosedEmbedding K E).injective a).symm⟩

def diskAttachmentQuotientReparametrization :
    DiskAttachment (reparametrizedAttaching r e b) ≃ₜ DiskAttachment r := by
  let f : C(X, DiskAttachment r) := ⟨old r (boundaryFamilyInclusion K E), old_continuous r _⟩
  let g := reparametrizedDiskEvaluation r e q
  have hbd : ∀ a, f (reparametrizedAttaching r e b a) =
      g (boundaryFamilyInclusion J E a) := by
    rintro ⟨j, z⟩
    change old r (boundaryFamilyInclusion K E) (r ⟨e j, b j z⟩) =
      cell r (boundaryFamilyInclusion K E) ⟨e j, q j (unitBoundaryInclusion E z)⟩
    rw [hb]
    exact (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding K E).injective
      ⟨e j, b j z⟩).symm
  have hnew : ∀ d d', d ∉ Set.range (boundaryFamilyInclusion J E) →
      d' ∉ Set.range (boundaryFamilyInclusion J E) → g d = g d' → d = d' := by
    intro d d' hd hd' he
    have hdq :=
      fun h => hd ((reparametrizedDiskFamily_boundary_iff e q hint d).mp h)
    have hdq' :=
      fun h => hd' ((reparametrizedDiskFamily_boundary_iff e q hint d').mp h)
    change cell r _ (reparametrizedDiskFamily e q d) =
      cell r _ (reparametrizedDiskFamily e q d') at he
    rw [cell_of_not_mem r _ _ hdq, cell_of_not_mem r _ _ hdq'] at he
    exact reparametrizedDiskFamily_injective_interior e q hinj d d' hd hd'
      (congrArg Subtype.val (Sum.inr.inj he))
  have hq₀ : IsQuotientMap (quotientMap r (boundaryFamilyInclusion K E)) :=
    ⟨⟨rfl⟩, quotientMap_surjective r _⟩
  have hcomp : quotientMap r (boundaryFamilyInclusion K E) ∘
      reparametrizedOldAndDisks e q = Sum.elim f g := by
    funext x
    cases x <;> rfl
  have hq' : IsQuotientMap (Sum.elim f g) := by
    rw [← hcomp]
    exact hq₀.comp (reparametrizedOldAndDisks_isQuotientMap e q hq)
  exact attachmentQuotientHomeomorph (reparametrizedAttaching r e b)
    (boundaryFamilyInclusion J E) f g hbd (old_injective r _)
    (reparametrizedDiskEvaluation_separation r e q hint) hnew hq'

@[simp] theorem diskAttachmentQuotientReparametrization_cell d :
    diskAttachmentQuotientReparametrization r e q b hb hq hint hinj
      (cell (reparametrizedAttaching r e b) (boundaryFamilyInclusion J E) d) =
        cell r (boundaryFamilyInclusion K E) (reparametrizedDiskFamily e q d) := by
  unfold diskAttachmentQuotientReparametrization
  exact attachmentQuotientHomeomorph_cell ..

end

open scoped Topology
variable {X C S D : Type u} [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace S]
  [TopologicalSpace D] (x : X) (c : C) (b : S ≃ₜ C) (i : C(S, D)) (hi : Function.Injective i)

/-! Fill an attached pointed circle (or, more generally, a pointed
boundary space) by its disk. The resulting iterated attachment is
homeomorphic to attaching the disk at the single marked boundary point.
This is an actual quotient argument, preserving every old point. -/

def pointFillAttaching := (pointCell x c).comp b.toContinuousMap

abbrev FilledPointAttachment := Space (pointFillAttaching x c b) i

def pointFillBase :=
  (⟨old (pointFillAttaching x c b) i, old_continuous ..⟩ :
    C(PointAttachment x c, _)).comp (pointOld x c)

def pointFillDisk : C(D, FilledPointAttachment x c b i) :=
  ⟨cell (pointFillAttaching x c b) i, cell_continuous ..⟩

section

include hi

theorem pointFillDisk_boundary a :
    pointFillDisk x c b i (i a) = old (pointFillAttaching x c b) i (pointCell x c (b a)) :=
  cell_boundary _ _ hi a

theorem pointFillDisk_circle y :
    pointFillDisk x c b i (i (b.symm y)) = old (pointFillAttaching x c b) i (pointCell x c y) := by
  simp_all [pointFillDisk_boundary]

theorem pointFillDisk_mark :
    pointFillDisk x c b i (i (b.symm c)) = pointFillBase x c b i x := by
  rw [pointFillDisk_circle x c b i hi, pointCell_mark]
  rfl

end

theorem pointFillBase_injective : Function.Injective (pointFillBase x c b i) :=
  (old_injective ..).comp (old_injective ..)

theorem pointFillDisk_injective : Function.Injective (pointFillDisk x c b i) :=
  attachmentCell_injective _ _ ((pointCell_injective x c).comp b.injective)

section

include hi

theorem pointFillDisk_mem_base_iff d :
    pointFillDisk x c b i d ∈ Set.range (pointFillBase x c b i) ↔ d = i (b.symm c) := by
  have hrange : Set.range (pointFillBase x c b i) =
      old (pointFillAttaching x c b) i '' Set.range (pointOld x c) := by
    aesop
  rw [hrange]
  change d ∈ cell (pointFillAttaching x c b) i ⁻¹'
    (old (pointFillAttaching x c b) i '' Set.range (pointOld x c)) ↔ _
  rw [cell_preimage_old_image _ _ hi]
  constructor
  · rintro ⟨a, ha, had⟩
    have hac := (pointCell_mem_old_iff x c (b a)).mp ha
    have he := b.injective (hac.trans (b.apply_symm_apply c).symm)
    simp_all
  · intro hd
    refine ⟨b.symm c, ?_, hd.symm⟩
    apply (pointCell_mem_old_iff x c (b (b.symm c))).mpr
    exact b.apply_symm_apply c

theorem pointFill_piece_isQuotientMap :
    IsQuotientMap (Sum.elim (pointFillBase x c b i) (pointFillDisk x c b i)) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective (pointFillAttaching x c b) i z
    cases z with
    | inl y =>
        obtain ⟨y, rfl⟩ := quotientMap_surjective (fun _ : PUnit => x) (fun _ : PUnit => c) y
        cases y with
        | inl t => exact ⟨Sum.inl t, rfl⟩
        | inr a => exact ⟨Sum.inr (i (b.symm a)), pointFillDisk_circle x c b i hi a⟩
    | inr d => exact ⟨Sum.inr d, rfl⟩
  · intro T
    constructor
    · exact fun hT => hT.preimage ((pointFillBase x c b i).continuous.sumElim
        (pointFillDisk x c b i).continuous)
    · intro hT
      have hX := hT.preimage continuous_inl
      have hD := hT.preimage continuous_inr
      apply isClosed_coinduced.mpr
      apply isClosed_sum_iff.mpr
      constructor
      · change IsClosed ((old (pointFillAttaching x c b) i) ⁻¹' T)
        apply isClosed_coinduced.mpr
        apply isClosed_sum_iff.mpr
        constructor
        · exact hX
        · have hc := hD.preimage (i.continuous.comp b.symm.continuous)
          convert hc using 1
          ext y
          exact iff_of_eq (congrArg (fun z => z ∈ T) (pointFillDisk_circle x c b i hi y).symm)
      · exact hD

end

/-- The two-stage pointed-boundary filling is literally a disk attached
at one point, with exact base and disk formulas. -/
def pointAttachmentFillingHomeomorph :=
  attachmentQuotientHomeomorph (fun _ : PUnit => x) (fun _ : PUnit => i (b.symm c))
    (pointFillBase x c b i) (pointFillDisk x c b i)
    (fun _ => (pointFillDisk_mark x c b i hi).symm)
    (pointFillBase_injective x c b i)
    (fun d => by
      grind [pointFillDisk_mem_base_iff])
    (fun _ _ _ _ h => pointFillDisk_injective x c b i h)
    (pointFill_piece_isQuotientMap x c b i hi)

@[simp] theorem pointAttachmentFillingHomeomorph_old y :
    pointAttachmentFillingHomeomorph x c b i hi (pointOld x (i (b.symm c)) y) =
      pointFillBase x c b i y := attachmentQuotientHomeomorph_old ..

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pointBoundaryFillingHomotopyEquiv b :=
  (pointBallAttachmentHomotopyEquiv x (unitBoundaryInclusion E (b.symm c))).trans
    (pointAttachmentFillingHomeomorph x c b (unitBoundaryInclusion E)
      fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall E => z.val) h)).toHomotopyEquiv

@[simp] theorem pointBoundaryFillingHomotopyEquiv_old b y :
    pointBoundaryFillingHomotopyEquiv x c b y = pointFillBase x c b (unitBoundaryInclusion E) y :=
  pointAttachmentFillingHomeomorph_old ..

end

open scoped unitInterval
open Set
variable {X : Type} [TopologicalSpace X]

/-! Nonempty finite concatenation without an inserted constant initial or
terminal segment. -/

/-- `n+1` arcs, with no artificial stationary part. -/
def arcConcat : (n : ℕ) → (v : Fin (n + 2) → X) →
    (∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ)) → Path (v 0) (v (Fin.last (n + 1)))
  | 0, _, F => F 0
  | n + 1, v, F =>
      (arcConcat n (v ∘ Fin.castSucc) fun i => F i.castSucc).trans (F (Fin.last (n + 1)))

theorem arcConcat_homotopic_concat n (v : Fin (n + 2) → X)
    F :
    (arcConcat n v F).Homotopic (Path.concat v F) := by
  induction n with
  | zero =>
    rw [Path.concat_succ, Path.concat_zero]
    exact (Path.Homotopic.refl_trans (F 0)).symm
  | succ n ih =>
    rw [Path.concat_succ]
    exact (ih (v ∘ Fin.castSucc) fun i => F i.castSucc).hcomp
      (Path.Homotopic.refl (F (Fin.last (n + 1))))

theorem arcConcat_range n v
    F (x : X) :
    x ∈ Set.range (arcConcat n v F) ↔ ∃ i, x ∈ Set.range (F i) := by
  induction n with
  | zero =>
    constructor
    · intro hx
      exact ⟨0, hx⟩
    · rintro ⟨i, hi⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      subst i
      exact hi
  | succ n ih =>
    erw [Path.trans_range, Set.mem_union, ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (n + 1), hlast⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases (fun hi => Or.inr hi)
        (fun j hj => Or.inl ⟨j, hj⟩) i hi

theorem arcConcat_injective n (v : Fin (n + 2) → X)
    F
    (hF : ∀ i, Function.Injective (F i))
    (hmeet : ∀ i j : Fin (n + 1), i < j → ∀ s t : I,
      F i s = F j t → s = 1 ∧ t = 0) : Function.Injective (arcConcat n v F) := by
  induction n with
  | zero => exact hF 0
  | succ n ih =>
    apply path_trans_injective
    · exact ih (v ∘ Fin.castSucc) (fun i => F i.castSucc)
        (fun i => hF i.castSucc)
        fun i j hij s t h => hmeet i.castSucc j.castSucc hij s t h
    · exact hF (Fin.last (n + 1))
    · intro s t h
      obtain ⟨i, u, hu⟩ := (arcConcat_range n (v ∘ Fin.castSucc)
        (fun i => F i.castSucc) _).mp ⟨s, rfl⟩
      have ht := (hmeet i.castSucc (Fin.last (n + 1))
        (Fin.castSucc_lt_last i) u t (hu.trans h)).2
      rw [ht, (F (Fin.last (n + 1))).source] at h
      exact h

end FiniteChains.RelativeAttachment

namespace ContinuousMap.HomotopyEquiv

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type z} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-! Cancellation and two-of-six with prescribed continuous forward maps. -/

/-- A left homotopy inverse and a possibly different right homotopy inverse
agree up to homotopy.  The result retains exactly the specified forward map. -/
def ofLeftRightHomotopyInverse f (l r : C(Y, X))
    (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hr : (f.comp r).Homotopic (ContinuousMap.id Y)) : HomotopyEquiv X Y where
  toFun := f
  invFun := l
  left_inv := hl
  right_inv := by
    have hlr :=
      ((Homotopic.refl l).comp hr.symm).trans (hl.comp (Homotopic.refl r))
    exact ((Homotopic.refl f).comp hlr).trans hr

/-- If `C ∘ F` is homotopic to the identity and `C` is an equivalence, then
`F` is its homotopy inverse.  The forward map is literally `F`. -/
def ofHomotopicSection (C : HomotopyEquiv Y X) F
    (H : (C.toFun.comp F).Homotopic (ContinuousMap.id X)) : HomotopyEquiv X Y where
  toFun := F
  invFun := C.toFun
  left_inv := H
  right_inv := by
    have hF :=
      (C.left_inv.symm.comp (Homotopic.refl F)).trans
        ((Homotopic.refl C.invFun).comp H)
    exact (hF.comp (Homotopic.refl C.toFun)).trans C.left_inv

variable (f : C(X, Y)) (g : C(Y, Z)) (h : C(Z, W)) (E : HomotopyEquiv X Z)
  (hE : E.toFun = g.comp f) (D : HomotopyEquiv Y W) (hD : D.toFun = h.comp g)

/-- Two-of-six, middle map.  The inverse supplied by `D` is a left inverse
of `g`, and the inverse supplied by `E` gives a right inverse. -/
def twoOfSixMiddle :=
  ofLeftRightHomotopyInverse g (D.invFun.comp h) (f.comp E.invFun)
    (by
      simpa [hD] using D.left_inv)
    (by
      simpa [hE] using E.right_inv)

/-- Two-of-six, left map, with forward map exactly `f` and inverse
`E.invFun ∘ g`. -/
def twoOfSixLeft :=
  ofHomotopicSection ((twoOfSixMiddle f g h E hE D hD).trans E.symm) f (by
    change (E.invFun.comp (g.comp f)).Homotopic (ContinuousMap.id X)
    rw [← hE]
    exact E.left_inv)

/-- Two-of-six, right map, retaining the specified `h`. -/
def twoOfSixRight :=
  ofHomotopicSection (D.symm.trans (twoOfSixMiddle f g h E hE D hD)) h (twoOfSixMiddle f g h E hE D hD).right_inv

end ContinuousMap.HomotopyEquiv

namespace FiniteChains.RelativeAttachment

section

open scoped unitInterval Topology

section
variable {D P K : Type u} [TopologicalSpace D] [TopologicalSpace P] [TopologicalSpace K]

/-! Homotopy invariance of actual cell attachments under change of their
base. Both required homotopy extension properties are supplied for disks
by the explicit ball constructions. No equivalence of the pushout is
assumed in the conclusion's construction. -/

def attachmentBaseMapEquivOfHomotopicId S (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) h
    (H : ContinuousMap.Homotopy (ContinuousMap.id P) h) :
    ContinuousMap.HomotopyEquiv (Space a Subtype.val) (Space (h ∘ a) Subtype.val) := by
  let Hatt := H.compContinuousMap a
  let C := (attachingHomotopyEquiv S hS hext hfull a (h.comp a) Hatt).symm
  let F := attachmentBaseMap a Subtype.val Subtype.val_injective h
  let L := attachingDiskExtension S hext a (h.comp a) Hatt
  let HOld : C(I × P, Space a Subtype.val) :=
    ⟨fun tp => old a Subtype.val (H tp), (old_continuous ..).comp H.continuous⟩
  have hcompat : ∀ t b, HOld (t, a b) = L (t, b.val) := fun t b => (attachingDiskExtension_side S hext a (h.comp a) Hatt t b).symm
  let T := attachmentHomotopyPasting a Subtype.val HOld L hcompat
  have HT : ContinuousMap.Homotopy (ContinuousMap.id (Space a Subtype.val))
      (C.toFun.comp F) := {
    toContinuousMap := T
    map_zero_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a Subtype.val z
      cases w with
      | inl p => exact congrArg (old a Subtype.val) (H.apply_zero p)
      | inr d =>
        exact (attachmentHomotopyPasting_cell a Subtype.val HOld L hcompat 0 d).trans
          (attachingDiskExtension_zero S hext a (h.comp a) Hatt d)
    map_one_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a Subtype.val z
      cases w with
      | inl p =>
        exact congrArg (old a Subtype.val) (H.apply_one p)
      | inr d =>
        change T (1, cell a Subtype.val d) =
          attachingBackwardMap S hext a (h.comp a) Hatt (F (cell a Subtype.val d))
        rw [attachmentHomotopyPasting_cell, attachmentBaseMap_cell]
        exact (attachingBackwardMap_cell S hext a (h.comp a) Hatt d).symm }
  exact ContinuousMap.HomotopyEquiv.ofHomotopicSection C F ⟨HT.symm⟩

/-- Change of the base by an actual homotopy equivalence induces an actual
homotopy equivalence on the attached spaces. Its forward map is precisely
the universal pushout map extending the original base map and disk maps. -/
def attachmentBaseChangeHomotopyEquiv S (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (e : ContinuousMap.HomotopyEquiv P K) :
    ContinuousMap.HomotopyEquiv (Space a Subtype.val) (Space (e.toFun ∘ a) Subtype.val) := by
  let f := attachmentBaseMap a Subtype.val Subtype.val_injective e.toFun
  let g := attachmentBaseMap (e.toFun ∘ a) Subtype.val Subtype.val_injective e.invFun
  let h := attachmentBaseMap (e.invFun ∘ e.toFun ∘ a) Subtype.val
    Subtype.val_injective e.toFun
  let E := attachmentBaseMapEquivOfHomotopicId S hS hext hfull a
    (e.invFun.comp e.toFun) (Classical.choice e.left_inv).symm
  let D := attachmentBaseMapEquivOfHomotopicId S hS hext hfull (e.toFun.comp a)
    (e.toFun.comp e.invFun) (Classical.choice e.right_inv).symm
  have hE :=
    (attachmentBaseMap_comp a Subtype.val Subtype.val_injective e.toFun e.invFun).symm
  have hD :=
    (attachmentBaseMap_comp (e.toFun ∘ a) Subtype.val
      Subtype.val_injective e.invFun e.toFun).symm
  exact ContinuousMap.HomotopyEquiv.twoOfSixLeft f g h E hE D hD

@[simp] theorem attachmentBaseChangeHomotopyEquiv_toFun (S : Set D) hS
    hext
    hfull
    a (e : ContinuousMap.HomotopyEquiv P K) :
    (attachmentBaseChangeHomotopyEquiv S hS hext hfull a e).toFun =
      attachmentBaseMap a Subtype.val Subtype.val_injective e.toFun := rfl

end

variable (J E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Homotopy invariance for arbitrary families of actual disk attachments.
All extension inputs are discharged by the explicit ball/cylinder maps.
The forward map retains the disk labels and is the given map on old points. -/

def diskFamilyBoundarySet :=
  SigmaSubspace fun _ : J => {d : ClosedUnitBall E | ‖d.val‖ = 1}

section

omit [NormedSpace ℝ E]

theorem diskFamilyBoundarySet_isClosed : IsClosed (diskFamilyBoundarySet J E) :=
  sigmaSubspace_isClosed _ fun _ =>
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

theorem boundaryFamilyInclusion_range_eq :
    Set.range (boundaryFamilyInclusion J E) = diskFamilyBoundarySet J E := by
  ext d
  exact boundaryFamilyInclusion_range J E d

end

def diskFamilyBoundaryHomeomorph :=
  (boundaryFamilyInclusion_isClosedEmbedding J E).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (boundaryFamilyInclusion_range_eq J E))

variable {J E} {P K : Type u} [TopologicalSpace P] [TopologicalSpace K]

/-- The actual homotopy equivalence after attaching an arbitrary family
of disks along a homotopy equivalence of the old spaces. -/
def diskAttachmentBaseChangeHomotopyEquiv (r : C(BoundaryFamily J E, P))
    (e : ContinuousMap.HomotopyEquiv P K) :
    ContinuousMap.HomotopyEquiv (DiskAttachment r) (DiskAttachment (e.toFun ∘ r)) := by
  let S := diskFamilyBoundarySet J E
  let b := diskFamilyBoundaryHomeomorph J E
  have hb : ∀ a, (b a).val = boundaryFamilyInclusion J E a := fun _ => rfl
  have hi := (boundaryFamilyInclusion_isClosedEmbedding J E).injective
  let R₀ := attachmentBoundaryReparam r (boundaryFamilyInclusion J E) hi S b hb
  let R₁ := attachmentBoundaryReparam (e.toFun ∘ r) (boundaryFamilyInclusion J E) hi S b hb
  let a := r.comp b.symm.toContinuousMap
  let H := attachmentBaseChangeHomotopyEquiv S (diskFamilyBoundarySet_isClosed J E)
    (diskFamilySubspace_hasHomotopyExtension E J)
    (diskFamilyFullCylinder_hasHomotopyExtension E J) a e
  exact (R₀.toHomotopyEquiv.trans H).trans R₁.symm.toHomotopyEquiv

@[simp] theorem diskAttachmentBaseChangeHomotopyEquiv_old
    r (e : ContinuousMap.HomotopyEquiv P K) p :
    diskAttachmentBaseChangeHomotopyEquiv r e (old r (boundaryFamilyInclusion J E) p) =
      old (e.toFun ∘ r) (boundaryFamilyInclusion J E) (e p) := rfl

@[simp] theorem diskAttachmentBaseChangeHomotopyEquiv_cell
    r (e : ContinuousMap.HomotopyEquiv P K)
    d :
    diskAttachmentBaseChangeHomotopyEquiv r e (cell r (boundaryFamilyInclusion J E) d) =
      cell (e.toFun ∘ r) (boundaryFamilyInclusion J E) d := by
  simp only [diskAttachmentBaseChangeHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans,
    ContinuousMap.comp_apply, ContinuousMap.coe_coe,
    Homeomorph.toHomotopyEquiv, attachmentBoundaryReparam_cell,
    attachmentBaseChangeHomotopyEquiv_toFun]
  let R := attachmentBoundaryReparam (e.toFun ∘ r) (boundaryFamilyInclusion J E)
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    (diskFamilyBoundarySet J E) (diskFamilyBoundaryHomeomorph J E) fun _ => rfl
  exact (congrArg R.symm
    (attachmentBaseMap_cell (r.comp (diskFamilyBoundaryHomeomorph J E).symm.toContinuousMap)
      Subtype.val Subtype.val_injective e.toFun d)).trans
    (attachmentBoundaryReparam_symm_cell (e.toFun ∘ r) (boundaryFamilyInclusion J E)
      (boundaryFamilyInclusion_isClosedEmbedding J E).injective
      (diskFamilyBoundarySet J E) (diskFamilyBoundaryHomeomorph J E) (fun _ => rfl) d)

/-- Moving all attaching maps through specified homotopies gives an actual
equivalence which is the identity on the old space. This permits cellular
representatives to be chosen after changing the base. -/
def diskAttachingHomotopyEquiv (r₀ r₁ : C(BoundaryFamily J E, P))
    (H : r₀.Homotopy r₁) :
    ContinuousMap.HomotopyEquiv (DiskAttachment r₀) (DiskAttachment r₁) := by
  let S := diskFamilyBoundarySet J E
  let b := diskFamilyBoundaryHomeomorph J E
  have hb : ∀ a, (b a).val = boundaryFamilyInclusion J E a := fun _ => rfl
  have hi := (boundaryFamilyInclusion_isClosedEmbedding J E).injective
  let R₀ := attachmentBoundaryReparam r₀ (boundaryFamilyInclusion J E) hi S b hb
  let R₁ := attachmentBoundaryReparam r₁ (boundaryFamilyInclusion J E) hi S b hb
  let E' := attachingHomotopyEquiv S (diskFamilyBoundarySet_isClosed J E)
    (diskFamilySubspace_hasHomotopyExtension E J)
    (diskFamilyFullCylinder_hasHomotopyExtension E J)
    (r₀.comp b.symm.toContinuousMap) (r₁.comp b.symm.toContinuousMap)
    (H.compContinuousMap b.symm.toContinuousMap)
  exact (R₀.toHomotopyEquiv.trans E').trans R₁.symm.toHomotopyEquiv

@[simp] theorem diskAttachingHomotopyEquiv_old r₀ r₁
    H (p : P) :
    diskAttachingHomotopyEquiv r₀ r₁ H (old r₀ (boundaryFamilyInclusion J E) p) =
      old r₁ (boundaryFamilyInclusion J E) p := rfl

end

open scoped Topology unitInterval ContinuousMap
variable {J E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-! Attaching-map change with natural forward map. -/

def naturalDiskReparam (r : C(BoundaryFamily J E, X)) :=
  attachmentBoundaryReparam r (boundaryFamilyInclusion J E)
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    (diskFamilyBoundarySet J E) (diskFamilyBoundaryHomeomorph J E) fun _ => rfl

def naturalSubspaceExtension (r₀ r₁ : C(BoundaryFamily J E, X)) H :=
  (naturalDiskReparam r₀).toContinuousMap.comp (naturalDiskExtension r₀ r₁ H)

theorem naturalSubspaceExtension_zero (r₀ r₁ : C(BoundaryFamily J E, X))
    H d :
    naturalSubspaceExtension r₀ r₁ H (0, d) =
      cell (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val d := by
  change naturalDiskReparam r₀ (naturalDiskExtension r₀ r₁ H (0, d)) = _
  rw [naturalDiskExtension_zero]
  exact attachmentBoundaryReparam_cell ..

theorem naturalSubspaceExtension_side (r₀ r₁ : C(BoundaryFamily J E, X))
    H t a :
    naturalSubspaceExtension r₀ r₁ H (t, a.val) =
      old (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val
        ((H.compContinuousMap (diskFamilyBoundaryHomeomorph J E).symm.toContinuousMap) (t, a)) := by
  let b := diskFamilyBoundaryHomeomorph J E
  have ha : boundaryFamilyInclusion J E (b.symm a) = a.val :=
    congrArg Subtype.val (b.apply_symm_apply a)
  change naturalDiskReparam r₀ (naturalDiskExtension r₀ r₁ H (t, a.val)) = _
  rw [← ha, naturalDiskExtension_boundary]
  rfl

def naturalDiskAttachingEquiv (r₀ r₁ : C(BoundaryFamily J E, X))
    (H : r₀.Homotopy r₁) : DiskAttachment r₀ ≃ₕ DiskAttachment r₁ :=
  let b := diskFamilyBoundaryHomeomorph J E
  let e := attachingHomotopyEquivOfExtensions (diskFamilyBoundarySet J E)
    (r₀.comp b.symm.toContinuousMap) (r₁.comp b.symm.toContinuousMap)
    (H.compContinuousMap b.symm.toContinuousMap)
    (naturalSubspaceExtension r₀ r₁ H) (naturalSubspaceExtension r₁ r₀ H.symm)
    (naturalSubspaceExtension_zero r₀ r₁ H) (naturalSubspaceExtension_zero r₁ r₀ H.symm)
    (naturalSubspaceExtension_side r₀ r₁ H) (naturalSubspaceExtension_side r₁ r₀ H.symm)
    (diskFamilyBoundarySet_isClosed J E) (diskFamilyFullCylinder_hasHomotopyExtension E J)
  ((naturalDiskReparam r₀).toHomotopyEquiv.trans e).trans
    (naturalDiskReparam r₁).symm.toHomotopyEquiv

theorem naturalDiskAttachingEquiv_toFun (r₀ r₁ : C(BoundaryFamily J E, X))
    H :
    (naturalDiskAttachingEquiv r₀ r₁ H).toFun = naturalDiskBackward r₁ r₀ H.symm := by
  apply hom_ext r₀ (boundaryFamilyInclusion J E)
  · intro x
    rfl
  · intro d
    let b := diskFamilyBoundaryHomeomorph J E
    change (naturalDiskReparam r₁).symm
      (chosenAttachingForward (diskFamilyBoundarySet J E)
        (r₀.comp b.symm.toContinuousMap) (r₁.comp b.symm.toContinuousMap)
        (H.compContinuousMap b.symm.toContinuousMap)
        (naturalSubspaceExtension r₁ r₀ H.symm)
        (naturalSubspaceExtension_side r₁ r₀ H.symm)
        (naturalDiskReparam r₀ (cell r₀ (boundaryFamilyInclusion J E) d))) = _
    rw [show naturalDiskReparam r₀ (cell r₀ (boundaryFamilyInclusion J E) d) =
      cell (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val d
        from attachmentBoundaryReparam_cell ..]
    erw [desc_cell]
    change (naturalDiskReparam r₁).symm
      (naturalDiskReparam r₁ (naturalDiskExtension r₁ r₀ H.symm (1, d))) = _
    rw [Homeomorph.symm_apply_apply, naturalDiskBackward_cell]

theorem naturalDiskAttachingEquiv_natural
    {K Y : Type} [TopologicalSpace Y]
    r₀ r₁ H
    (s₀ s₁ : C(BoundaryFamily K E, Y)) G
    (f : C(X, Y)) (i : J → K)
    h₀
    h₁
    (hH : ∀ t j a, f (H (t, ⟨j, a⟩)) = G (t, ⟨i j, a⟩)) :
    (diskFamilyMap r₁ s₁ f i h₁).comp (naturalDiskAttachingEquiv r₀ r₁ H).toFun =
      (naturalDiskAttachingEquiv s₀ s₁ G).toFun.comp (diskFamilyMap r₀ s₀ f i h₀) := by
  simpa [naturalDiskAttachingEquiv_toFun] using naturalDiskBackward_natural r₁ r₀ H.symm s₁ s₀ G.symm f i h₁ h₀ (fun t j a => hH (unitInterval.symm t) j a)

end FiniteChains.RelativeAttachment
