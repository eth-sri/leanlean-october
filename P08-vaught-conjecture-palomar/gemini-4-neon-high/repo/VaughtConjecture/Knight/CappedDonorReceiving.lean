module

public import VaughtConjecture.Knight.ReferenceOrbitRow
public import VaughtConjecture.Knight.FiniteOrbitEmbedding
public import VaughtConjecture.Knight.SourceBlockPadding
public import VaughtConjecture.Knight.RelativeLiftData
public import VaughtConjecture.Knight.MixedGradeInterpolation
public import VaughtConjecture.Knight.RowReadback
public import VaughtConjecture.Knight.TopSupport
public import VaughtConjecture.Knight.CountedRecoding
public import VaughtConjecture.Knight.CappedLocalityRecoding
public import VaughtConjecture.Knight.Semantics
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.VisibilityAlgebra
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import VaughtConjecture.Knight.FullScopeZeroExtension
public import VaughtConjecture.Knight.RowCorrectness
public import VaughtConjecture.Knight.PositiveNormalization

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd SharpWitnessComposition AmalgamationPlan

theorem Witness.comm_gTop {N : ℕ} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop N) τ) (x : ExtOrd)
    {i : ℕ} (hi : i ≤ N) : τ (extVisibilityReplace x N i) = extVisibilityReplace (τ x) N i :=
  hτ.clause5 x N (by rw [gTop_of_le le_rfl]; exact le_top) i hi

theorem Semantics.IsBountiful.extend {ι : Type*} [DecidableEq ι] {A : Finset ι}
    {D : CellScheme A} {sem : Semantics D} (hb : sem.IsBountiful) {CI BJ : Finset ι × ℕ}
    (hCI : CI ∈ Plan.gradedPlan D.plan) (hBJ : BJ ∈ Plan.gradedPlan D.plan) (h : GradedLe CI BJ)
    {p : D.below CI → ExtOrd} {q : D.below BJ → ExtOrd} {γ : ExtOrd}
    (hp : RespectsSemanticsBelow sem CI p) (hq : RespectsSemanticsBelow sem BJ q)
    (hγ : extVisibilityReplace γ BJ.2 BJ.2 = γ)
    (hcompat : ∀ d : D.below CI, min (q (CellScheme.below.mono h d)) γ = min (p d) γ) :
    ∃ q' : D.below BJ → ExtOrd, RespectsSemanticsBelow sem BJ q' ∧
      (∀ d : D.below BJ, min (q' d) γ = min (q d) γ) ∧
      ∀ d : D.below CI, q' (CellScheme.below.mono h d) = p d := by
  by_cases heq : CI = BJ
  · subst heq; exact ⟨p, hp, fun d => (hcompat d).symm, fun _ => rfl⟩
  · exact hb CI BJ hCI hBJ h heq p q γ hp hq hγ hcompat

namespace CappedDonor

structure Ref (I : Type*) [Fintype I] (nP N J : ℕ) (P : SemScheme (nP + 1)) (C : SemScheme J) where
  arity_lt : nP + 1 < N
  N_le : N ≤ J
  μ : I → Ordinal.{0}
  μ_limit : ∀ i, limitPart (μ i) = μ i
  μ_inj : Function.Injective μ
  ref : I → Cell C.scheme
  off : I → ℕ
  off_lt : ∀ i, off i < N
  C₀ : Finset (Fin J)
  cap : Cell C.scheme
  cap_cell : C.scheme.cell cap = (C₀, N)
  ref_scope : ∀ i, C.scheme.scope (ref i) ⊆ C₀
  vact : Cell C.scheme → ExtOrd
  vact_respects : RespectsSemantics C.rows vact
  vact_ref : ∀ i, vact (ref i) = ofOrd (μ i + off i)
  cap_pos : ⊥ < vact cap
  margin : ∀ i, ofOrd (μ i + N) < vact cap
  p : Cell P.scheme → ExtOrd
  p_respects : RespectsSemantics P.rows p
  p_code : ∀ d, p d ≠ ⊥ → p d ≠ ⊤ → ∃ (i : I) (k : ℕ), k < N ∧ p d = ofOrd (μ i + k)
  A : Finset (Fin (nP + 1))
  A' : Finset (Fin J)
  KA : ℕ
  A_mem : A ∈ P.scheme.plan
  A'_mem : A' ∈ C.scheme.plan
  KA_le_card : KA ≤ A.card
  KA_le_card' : KA ≤ A'.card
  A'_sub : A' ⊆ C₀
  face : P.scheme.below (A, KA) ≃ C.scheme.below (A', KA)
  face_grade : ∀ a, C.scheme.grade (face a).1 = P.scheme.grade a.1
  face_actual : ∀ a, vact (face a).1 = p a.1
  face_respects : ∀ (k : ℕ) (hk : k ≤ KA) (r : C.scheme.below (A', k) → ExtOrd),
    RespectsSemanticsBelow C.rows (A', k) r ↔
      RespectsSemanticsBelow P.rows (A, k) (fun a => r
        ⟨(face ⟨a.1, a.2.trans ⟨Finset.Subset.refl _, hk⟩⟩).1,
          ⟨(face ⟨a.1, a.2.trans ⟨Finset.Subset.refl _, hk⟩⟩).2.1,
            (face_grade ⟨a.1, a.2.trans ⟨Finset.Subset.refl _, hk⟩⟩).trans_le a.2.2⟩⟩)

def effP (nP j : ℕ) : Finset (Fin (nP + 1)) × ℕ := (Finset.univ, min j (nP + 1))
def effC (J j : ℕ) : Finset (Fin J) × ℕ := (Finset.univ, min j J)

theorem gradeC_le {J : ℕ} {C : SemScheme J} (d : Cell C.scheme) : C.scheme.grade d ≤ J :=
  (C.scheme.grade_le_card_scope d).trans (by simpa using Finset.card_le_univ (C.scheme.scope d))

theorem effC_mem {J j : ℕ} {C : SemScheme J} (hj : 0 < j) (hJ : 0 < J) :
    effC J j ∈ Plan.gradedPlan C.scheme.plan :=
  Plan.mem_gradedPlan.mpr ⟨C.scheme.isPlan.domain_mem, lt_min hj hJ, by
    change min j J ≤ (Finset.univ : Finset (Fin J)).card; rw [Finset.card_univ, Fintype.card_fin]; exact min_le_right _ _⟩

namespace Ref

variable {I : Type*} [Fintype I] {nP N J : ℕ} {P : SemScheme (nP + 1)} {C : SemScheme J}
  (R : Ref I nP N J P C)

theorem gradeP_le (d : Cell P.scheme) : P.scheme.grade d ≤ nP + 1 := gradeC_le d
theorem KA_le : R.KA ≤ nP + 1 := R.KA_le_card.trans (by simpa using Finset.card_le_univ R.A)
theorem KA_lt_N : R.KA < N := R.KA_le.trans_lt R.arity_lt
private theorem grade_cap : C.scheme.grade R.cap = N := congrArg Prod.snd R.cap_cell

def faceLift {k : ℕ} (hk : k ≤ R.KA) (a : P.scheme.below (R.A, k)) : P.scheme.below (R.A, R.KA) :=
  ⟨a.1, a.2.trans ⟨Finset.Subset.refl _, hk⟩⟩

def faceLift' {k : ℕ} (hk : k ≤ R.KA) (b : C.scheme.below (R.A', k)) : C.scheme.below (R.A', R.KA) :=
  ⟨b.1, b.2.trans ⟨Finset.Subset.refl _, hk⟩⟩

def faceAt {k : ℕ} (hk : k ≤ R.KA) : P.scheme.below (R.A, k) ≃ C.scheme.below (R.A', k) where
  toFun a := ⟨(R.face (R.faceLift hk a)).1, ⟨(R.face (R.faceLift hk a)).2.1,
    (R.face_grade (R.faceLift hk a)).trans_le a.2.2⟩⟩
  invFun b := ⟨(R.face.symm (R.faceLift' hk b)).1, ⟨(R.face.symm (R.faceLift' hk b)).2.1,
    (show P.scheme.grade (R.face.symm (R.faceLift' hk b)).1 = C.scheme.grade b.1 by
      have h := R.face_grade (R.face.symm (R.faceLift' hk b)); rw [Equiv.apply_symm_apply] at h; exact h.symm).trans_le b.2.2⟩⟩
  left_inv a := by
    apply Subtype.ext; change (R.face.symm (R.face (R.faceLift hk a))).1 = a.1; rw [Equiv.symm_apply_apply]; rfl
  right_inv b := by
    apply Subtype.ext; change (R.face (R.face.symm (R.faceLift' hk b))).1 = b.1; rw [Equiv.apply_symm_apply]; rfl

private theorem finitePart_μ_add (i : I) (k : ℕ) : finitePart (R.μ i + k) = k := by
  have := finitePart_limitPart_add_nat (R.μ i) k; rwa [R.μ_limit i] at this

theorem ref_grade_lt (i : I) : C.scheme.grade (R.ref i) < N := by
  have h : SelfVis (C.scheme.grade (R.ref i)) (R.vact (R.ref i)) := (R.vact_respects.orderly (R.ref i)).symm
  rw [R.vact_ref i, selfVis_ofOrd_iff, R.finitePart_μ_add] at h; exact h.trans_lt (R.off_lt i)

abbrev Low : Type := C.scheme.below (C.scheme.cell R.cap)
def lowOf (d : Cell C.scheme) (hs : C.scheme.scope d ⊆ R.C₀) (h : C.scheme.grade d ≤ N) : R.Low :=
  ⟨d, by rw [R.cap_cell]; exact ⟨hs, h⟩⟩
def capL : R.Low := ⟨R.cap, GradedLe.refl _⟩
def lowRef (i : I) : R.Low := R.lowOf (R.ref i) (R.ref_scope i) (R.ref_grade_lt i).le
def lowFace (a : P.scheme.below (R.A, R.KA)) : R.Low :=
  R.lowOf (R.face a).1 ((R.face a).2.1.trans R.A'_sub) ((R.face a).2.2.trans R.KA_lt_N.le)

noncomputable abbrev srcE : R.Low → ExtOrd := C.rows.E R.cap
abbrev vactL : R.Low → ExtOrd := fun d => R.vact d.1

noncomputable def blk (d : Cell P.scheme) (h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤) : I := (R.p_code d h.1 h.2).choose
noncomputable def poff (d : Cell P.scheme) (h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤) : ℕ := (R.p_code d h.1 h.2).choose_spec.choose
theorem poff_lt (d : Cell P.scheme) (h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤) : R.poff d h < N :=
  (R.p_code d h.1 h.2).choose_spec.choose_spec.1
private theorem p_eq (d : Cell P.scheme) (h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤) :
    R.p d = ofOrd (R.μ (R.blk d h) + R.poff d h) := (R.p_code d h.1 h.2).choose_spec.choose_spec.2

noncomputable def cut (v : R.Low → ExtOrd) : ExtOrd :=
  min (v R.capL) (Finset.univ.sup fun i => extVisibilityReplace (v (R.lowRef i)) N N)

open Classical in
noncomputable def sel (v : R.Low → ExtOrd) (d : Cell P.scheme) : ExtOrd :=
  if h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤ then
    min (extVisibilityReplace (v (R.lowRef (R.blk d h))) N (R.poff d h)) (R.cut v)
  else if R.p d = ⊥ then ⊥ else R.cut v

theorem sel_of_bot {v : R.Low → ExtOrd} {d : Cell P.scheme} (h : R.p d = ⊥) : R.sel v d = ⊥ := by
  unfold sel; rw [dite_eq_right (fun h' => h'.1 h), ite_eq_left h]

theorem sel_of_top {v : R.Low → ExtOrd} {d : Cell P.scheme} (h : R.p d = ⊤) : R.sel v d = R.cut v := by
  unfold sel; rw [dite_eq_right (fun h' => h'.2 h), ite_eq_right (by rw [h]; exact top_ne_bot)]

theorem sel_of_proper {v : R.Low → ExtOrd} {d : Cell P.scheme} (h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤) :
    R.sel v d = min (extVisibilityReplace (v (R.lowRef (R.blk d h))) N (R.poff d h)) (R.cut v) := by
  unfold sel; rw [dite_eq_left h]

theorem sel_le_cut (v : R.Low → ExtOrd) (d : Cell P.scheme) : R.sel v d ≤ R.cut v := by
  by_cases h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤
  · rw [R.sel_of_proper h]; exact min_le_right _ _
  by_cases hb : R.p d = ⊥
  · rw [R.sel_of_bot hb]; exact bot_le
  · rw [R.sel_of_top (not_not.mp fun ht => h ⟨hb, ht⟩)]

theorem sel_of_isEmpty [IsEmpty I] (v : R.Low → ExtOrd) (d : Cell P.scheme) : R.sel v d = ⊥ := by
  have hcut : R.cut v = ⊥ := by unfold cut; rw [Finset.univ_eq_empty, Finset.sup_empty, min_bot_right]
  by_cases h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤
  · exact (IsEmpty.false (R.blk d h)).elim
  by_cases hb : R.p d = ⊥
  · exact R.sel_of_bot hb
  · rw [R.sel_of_top (not_not.mp fun ht => h ⟨hb, ht⟩), hcut]

theorem selfVis_cut {v : R.Low → ExtOrd} (hv : SelfVis N (v R.capL)) : SelfVis N (R.cut v) := by
  classical
  refine selfVis_min hv (Finset.sup_induction (selfVis_bot N) (fun _ ha _ hb => TopSupport.selfVis_max_of ha hb)
    fun _ _ => TopSupport.selfVis_evr_self N _)

private theorem sup_min_eq {γ : ExtOrd} (f : I → ExtOrd) :
    (Finset.univ.sup fun i => min (f i) γ) = min (Finset.univ.sup f) γ := by
  rw [min_comm, Finset.sup_inf_distrib_left]; simp only [min_comm γ]

theorem cut_min {γ : ExtOrd} (hγ : SelfVis N γ) (v : R.Low → ExtOrd) :
    R.cut (fun d => min (v d) γ) = min (R.cut v) γ := by
  unfold cut; simp only [evr_min_of_selfVis hγ le_rfl le_rfl]; rw [sup_min_eq, min_min_min_comm, min_self]

theorem sel_min {γ : ExtOrd} (hγ : SelfVis N γ) (v : R.Low → ExtOrd) (d : Cell P.scheme) :
    R.sel (fun d => min (v d) γ) d = min (R.sel v d) γ := by
  by_cases h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤
  · rw [R.sel_of_proper h, R.sel_of_proper h, R.cut_min hγ, evr_min_of_selfVis hγ le_rfl (R.poff_lt d h).le,
      min_min_min_comm, min_self]
  by_cases hb : R.p d = ⊥
  · rw [R.sel_of_bot hb, R.sel_of_bot hb, min_bot_left]
  · have ht := not_not.mp fun ht => h ⟨hb, ht⟩; rw [R.sel_of_top ht, R.sel_of_top ht, R.cut_min hγ]

theorem exists_witness {v : R.Low → ExtOrd} (hv : RespectsSemanticsBelow C.rows (C.scheme.cell R.cap) v) :
    ∃ τ : ExtOrd → ExtOrd, Witness (gTop N) τ ∧ (∀ x, τ x ≤ v R.capL) ∧
      ∀ d : R.Low, τ (R.srcE d) = min (v d) (v R.capL) := by
  have h := exists_bounded_exact_capped_witness (grade := fun d : R.Low => C.scheme.grade d.1)
    (c := R.capL) (p := v) (fun d => d.2.2) (hv.orderly R.capL).symm (hv.locality R.capL)
  rwa [show C.scheme.grade R.capL.1 = N from R.grade_cap] at h

theorem ref_lt_cap (i : I) : R.vact (R.ref i) < R.vact R.cap :=
  (R.vact_ref i).symm ▸ ((ofOrd_lt_ofOrd.mpr ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (R.off_lt i)))).trans (R.margin i))

theorem exists_srcBlock (i : I) : ∃ b : ℕ, R.srcE (R.lowRef i) = ofOrd (Ordinal.omega0 * b + R.off i) := by
  obtain ⟨τ, hτ, -, hread⟩ := R.exists_witness (R.vact_respects.toBelow _)
  have hr : τ (R.srcE (R.lowRef i)) = ofOrd (R.μ i + R.off i) := by
    rw [hread]; change min (R.vact (R.ref i)) (R.vact R.cap) = _; rw [min_eq_left (R.ref_lt_cap i).le, R.vact_ref i]
  have hcod : IsCodedLabel N (R.srcE (R.lowRef i)) := by have := C.rows_coded R.cap (R.lowRef i); rwa [R.grade_cap] at this
  rcases hcod with hbot | ⟨b, j, -, hcode⟩
  · rw [hbot, hτ.bot] at hr; exact False.elim (ofOrd_ne_bot _ hr.symm)
  · have hf := finitePart_eq_of_nonvisible_image (fun x i hi => hτ.comm_gTop x hi) (hcode ▸ hr)
      (by rw [R.finitePart_μ_add]; exact R.off_lt i)
    rw [finitePart_mul_add, R.finitePart_μ_add] at hf; exact ⟨b, by rw [hcode, hf]⟩

noncomputable def srcBlock (i : I) : ℕ := (R.exists_srcBlock i).choose
theorem srcE_ref (i : I) : R.srcE (R.lowRef i) = ofOrd (Ordinal.omega0 * R.srcBlock i + R.off i) :=
  (R.exists_srcBlock i).choose_spec

theorem read_ref_rep {v : R.Low → ExtOrd} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop N) τ)
    (hread : ∀ d : R.Low, τ (R.srcE d) = min (v d) (v R.capL)) (i : I) {k : ℕ} (hk : k ≤ N) :
    τ (ofOrd (Ordinal.omega0 * R.srcBlock i + k)) = extVisibilityReplace (min (v (R.lowRef i)) (v R.capL)) N k := by
  rw [← hread (R.lowRef i), ← hτ.comm_gTop _ hk, R.srcE_ref i, extVisibilityReplace_rep (limitPart_mul_nat _) (R.off_lt i)]

private theorem read_ref_rep_actual {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop N) τ)
    (hread : ∀ d : R.Low, τ (R.srcE d) = min (R.vactL d) (R.vactL R.capL)) (i : I) {k : ℕ} (hk : k ≤ N) :
    τ (ofOrd (Ordinal.omega0 * R.srcBlock i + k)) = ofOrd (R.μ i + k) := by
  rw [R.read_ref_rep hτ hread i hk]
  change extVisibilityReplace (min (R.vact (R.ref i)) (R.vact R.cap)) N k = _
  rw [min_eq_left (R.ref_lt_cap i).le, R.vact_ref i, extVisibilityReplace_rep (R.μ_limit i) (R.off_lt i)]

structure Active (v : R.Low → ExtOrd) : Prop where
  respects : RespectsSemanticsBelow C.rows (C.scheme.cell R.cap) v
  cap_pos : v R.capL ≠ ⊥
  ref_pos : ∀ i, v (R.lowRef i) ≠ ⊥
  face_bot : ∀ a : P.scheme.below (R.A, R.KA), R.p a.1 = ⊥ → v (R.lowFace a) = ⊥

theorem Active.selfVis_cap {v : R.Low → ExtOrd} (hv : R.Active v) : SelfVis N (v R.capL) := by
  have h : SelfVis (C.scheme.grade R.cap) (v R.capL) := (hv.respects.orderly R.capL).symm; rwa [R.grade_cap] at h

theorem Active.sel_respects {v : R.Low → ExtOrd} (hv : R.Active v) : RespectsSemantics P.rows (R.sel v) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · rw [show R.sel v = fun _ => ⊥ from funext (R.sel_of_isEmpty v)]; exact RespectsSemantics.bot _
  obtain ⟨i₀⟩ := hI
  obtain ⟨τ, hτ, -, hread⟩ := R.exists_witness hv.respects
  obtain ⟨τ₀, hτ₀, -, hread₀⟩ := R.exists_witness (R.vact_respects.toBelow _)
  have hcap := Active.selfVis_cap R hv
  let padBlock (i : I) : Ordinal.{0} := Ordinal.omega0 * ((R.srcBlock i + 1 : ℕ) : Ordinal)
  have hpadlim (i : I) : limitPart (padBlock i) = padBlock i := limitPart_mul_nat _
  let emb : ExtOrd → ExtOrd := FiniteOrbitEmbedding.interpolate N R.μ padBlock
  let e (d : Cell P.scheme) : ExtOrd := emb (R.p d)
  have hemb_bot : emb ⊥ = ⊥ := by change max ⊥ (Finset.univ.sup fun _ => (⊥ : ExtOrd)) = ⊥; rw [Finset.sup_bot, max_self]
  have hsrc_strict {i j : I} (h : R.μ i < R.μ j) : R.srcBlock i < R.srcBlock j := lt_of_not_ge fun hle => by
    have hh := hτ₀.mono (ofOrd_le_ofOrd.mpr (by
      simpa only [Nat.cast_zero, add_zero] using mul_le_mul_right (Nat.cast_le.mpr hle) Ordinal.omega0 :
        Ordinal.omega0 * R.srcBlock j + (0 : ℕ) ≤ Ordinal.omega0 * R.srcBlock i + (0 : ℕ)))
    rw [R.read_ref_rep_actual hτ₀ hread₀ j (Nat.zero_le _), R.read_ref_rep_actual hτ₀ hread₀ i (Nat.zero_le _),
      ofOrd_le_ofOrd, Nat.cast_zero, add_zero, add_zero] at hh
    exact not_le_of_gt h hh
  have hunpad (i : I) (k : ℕ) : SourceBlockPadding.unpad (ofOrd (padBlock i + k)) = ofOrd (Ordinal.omega0 * R.srcBlock i + k) := by
    change SourceBlockPadding.unpad (ofOrd (Ordinal.omega0 * ((R.srcBlock i + 1 : ℕ) : Ordinal) + k)) = _
    rw [← SourceBlockPadding.pad_code, SourceBlockPadding.unpad_pad]
  have hsel_eq (d : Cell P.scheme) : R.sel v d = τ (SourceBlockPadding.unpad (e d)) := by
    by_cases h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤
    · have he_p : e d = ofOrd (padBlock (R.blk d h) + R.poff d h) := by
        change emb (R.p d) = _; rw [R.p_eq d h]
        exact FiniteOrbitEmbedding.interpolate_at N R.μ padBlock R.μ_limit hpadlim
          (fun _ _ hμ => (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mpr (Nat.cast_lt.mpr (by have := hsrc_strict hμ; omega)))
          (fun _ _ hμ => by rw [R.μ_inj hμ])
          (fun _ _ => le_mul_of_one_le_right zero_le (Nat.one_le_cast.mpr (Nat.succ_pos _))) (R.blk d h) (R.poff_lt d h).le
      rw [he_p, hunpad, R.read_ref_rep hτ hread _ (R.poff_lt d h).le, evr_min_of_selfVis hcap le_rfl (R.poff_lt d h).le, R.sel_of_proper h]
      have hle : extVisibilityReplace (v (R.lowRef (R.blk d h))) N (R.poff d h) ≤
          extVisibilityReplace (v (R.lowRef (R.blk d h))) N N :=
        extVisibilityReplace_le_of_le_selfVis (R.poff_lt d h).le (TopSupport.selfVis_evr_self N _) (TopSupport.le_evr_self _ N)
      unfold cut; rw [← min_assoc, min_eq_left ((min_le_left _ _).trans (hle.trans (Finset.le_sup
        (f := fun i => extVisibilityReplace (v (R.lowRef i)) N N) (Finset.mem_univ _))))]
    by_cases hb : R.p d = ⊥
    · rw [R.sel_of_bot hb]; change ⊥ = τ (SourceBlockPadding.unpad (emb (R.p d)))
      rw [hb, hemb_bot, SourceBlockPadding.unpad_bot, hτ.bot]
    · have ht := not_not.mp fun ht => h ⟨hb, ht⟩
      rw [R.sel_of_top ht]; symm
      change τ (SourceBlockPadding.unpad (emb (R.p d))) = _
      rw [ht]
      change τ (SourceBlockPadding.unpad (max (ofOrd ((0 : Ordinal) + N)) (Finset.univ.sup fun i => ofOrd (padBlock i + N)))) = _
      rw [SourceBlockPadding.unpad_mono.map_max,
        Finset.apply_sup_eq_sup_comp SourceBlockPadding.unpad (fun _ _ => SourceBlockPadding.unpad_mono.map_max) SourceBlockPadding.unpad_bot,
        show SourceBlockPadding.unpad (ofOrd ((0 : Ordinal) + N)) = ⊥ by
          rw [SourceBlockPadding.unpad_ofOrd, zero_add, ite_eq_right (not_le_of_gt (Ordinal.natCast_lt_omega0 N))],
        max_bot_left, Finset.apply_sup_eq_sup_comp τ (fun _ _ => hτ.mono.map_max) hτ.bot]
      unfold cut; rw [min_comm, ← sup_min_eq]; congr 1; funext i
      simp only [Function.comp_apply]; rw [hunpad, R.read_ref_rep hτ hread i le_rfl, evr_min_of_selfVis hcap le_rfl le_rfl]
  have hcut_ne : R.cut v ≠ ⊥ := fun h => (min_eq_bot.mp h).elim hv.cap_pos fun hs =>
    extVisibilityReplace_ne_bot (hv.ref_pos i₀) N N
      (le_bot_iff.mp (hs ▸ Finset.le_sup (f := fun i => extVisibilityReplace (v (R.lowRef i)) N N) (Finset.mem_univ i₀)))
  have he_resp : RespectsSemanticsBelow P.rows (Finset.univ, nP + 1) (fun d => e d.1) :=
    FiniteOrbitEmbedding.incoming_respects R.μ padBlock hpadlim (R.p_respects.toBelow _) (fun d => (gradeP_le d.1 |>.trans_lt R.arity_lt).le)
  have hB : RespectsSemanticsBelow P.rows (Finset.univ, nP + 1) (fun d => τ (SourceBlockPadding.unpad (e d.1))) :=
    (map_respects_iff_rowBlockBottom he_resp (fun d => (gradeP_le d.1 |>.trans_lt R.arity_lt).le)
      (boundedMap_of_witness (SourceBlockPadding.witness_precompose_unpad hτ))).mpr <|
      rowBlockBottom_of_same_pattern (rowBlockBottom_of_respects he_resp) fun d => by
        rw [← hsel_eq d.1]
        have hpat : R.sel v d.1 = ⊥ ↔ R.p d.1 = ⊥ := by
          by_cases h : R.p d.1 ≠ ⊥ ∧ R.p d.1 ≠ ⊤
          · simp only [R.sel_of_proper h, h.1, iff_false, min_eq_bot, not_or]
            exact ⟨extVisibilityReplace_ne_bot (hv.ref_pos _) _ _, hcut_ne⟩
          by_cases hb : R.p d.1 = ⊥
          · simp only [R.sel_of_bot hb, hb]
          · simp only [R.sel_of_top (not_not.mp fun ht => h ⟨hb, ht⟩), hb, iff_false]; exact hcut_ne
        exact hpat.trans ⟨fun h => h.symm ▸ hemb_bot, FiniteOrbitEmbedding.interpolate_reflects_bottom _ _ _ _⟩
  rw [show (fun d : P.scheme.below (Finset.univ, nP + 1) => τ (SourceBlockPadding.unpad (e d.1))) =
      fun d => R.sel v d.1 from funext fun d => (hsel_eq d.1).symm] at hB
  exact hB.toRespects (StageType.gradedLe_univ_succ P.scheme)

theorem Active.sel_face {v : R.Low → ExtOrd} (hv : R.Active v) (a : P.scheme.below (R.A, R.KA)) :
    R.sel v a.1 = min (v (R.lowFace a)) (R.cut v) := by
  obtain ⟨τ, hτ, -, hread⟩ := R.exists_witness hv.respects
  obtain ⟨τ₀, hτ₀, -, hread₀⟩ := R.exists_witness (R.vact_respects.toBelow _)
  have hcapvis := Active.selfVis_cap R hv
  by_cases h : R.p a.1 ≠ ⊥ ∧ R.p a.1 ≠ ⊤
  · have hface_src : R.srcE (R.lowFace a) = ofOrd (Ordinal.omega0 * R.srcBlock (R.blk a.1 h) + R.poff a.1 h) := by
      have hlt : ofOrd (R.μ (R.blk a.1 h) + R.poff a.1 h) < R.vact R.cap :=
        (ofOrd_lt_ofOrd.mpr ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (R.poff_lt a.1 h)))).trans (R.margin _)
      have hface : τ₀ (R.srcE (R.lowFace a)) = ofOrd (R.μ (R.blk a.1 h) + R.poff a.1 h) := by
        rw [hread₀]; change min (R.vact (R.face a).1) (R.vact R.cap) = _; rw [R.face_actual a, R.p_eq a.1 h, min_eq_left hlt.le]
      have hrep := R.read_ref_rep_actual hτ₀ hread₀ (R.blk a.1 h) (R.poff_lt a.1 h).le
      have hcod : IsCodedLabel N (R.srcE (R.lowFace a)) := by have := C.rows_coded R.cap (R.lowFace a); rwa [R.grade_cap] at this
      rcases hcod with hbot | ⟨b, j, -, hcode⟩
      · rw [hbot, hτ₀.bot] at hface; exact False.elim (ofOrd_ne_bot _ hface.symm)
      · rw [hcode] at hface ⊢
        have ht : finitePart (R.μ (R.blk a.1 h) + R.poff a.1 h) < N := by rw [R.finitePart_μ_add]; exact R.poff_lt a.1 h
        have hnv : ¬ SelfVis N (ofOrd (R.μ (R.blk a.1 h) + R.poff a.1 h)) := by rw [selfVis_ofOrd_iff]; exact not_le_of_gt ht
        have hbl : limitPart (Ordinal.omega0 * b + j) = limitPart (Ordinal.omega0 * R.srcBlock (R.blk a.1 h) + R.poff a.1 h) := by
          rcases lt_trichotomy (limitPart (Ordinal.omega0 * b + j))
              (limitPart (Ordinal.omega0 * R.srcBlock (R.blk a.1 h) + R.poff a.1 h)) with h1 | h1 | h1
          · exact False.elim (hnv (hface ▸ selfVis_of_equal_images_separated_blocks hτ₀.mono (fun x => hτ₀.comm_gTop x le_rfl) h1 (hface.trans hrep.symm)))
          · exact h1
          · exact False.elim (hnv (hrep ▸ selfVis_of_equal_images_separated_blocks hτ₀.mono (fun x => hτ₀.comm_gTop x le_rfl) h1 (hrep.trans hface.symm)))
        have hfa := finitePart_eq_of_nonvisible_image (fun x i hi => hτ₀.comm_gTop x hi) hface ht
        have hfb := finitePart_eq_of_nonvisible_image (fun x i hi => hτ₀.comm_gTop x hi) hrep ht
        exact congrArg ofOrd (by rw [← decomposition (Ordinal.omega0 * b + j), ← decomposition (Ordinal.omega0 * R.srcBlock (R.blk a.1 h) + R.poff a.1 h), hbl, hfa, hfb])
    have h1 := hread (R.lowFace a)
    rw [hface_src, R.read_ref_rep hτ hread _ (R.poff_lt a.1 h).le, evr_min_of_selfVis hcapvis le_rfl (R.poff_lt a.1 h).le] at h1
    rw [R.sel_of_proper h]
    calc min (extVisibilityReplace (v (R.lowRef (R.blk a.1 h))) N (R.poff a.1 h)) (R.cut v)
        = min (min (extVisibilityReplace (v (R.lowRef (R.blk a.1 h))) N (R.poff a.1 h)) (v R.capL)) (R.cut v) := by
            rw [min_assoc, min_eq_right (show R.cut v ≤ v R.capL from min_le_left _ _)]
      _ = min (min (v (R.lowFace a)) (v R.capL)) (R.cut v) := by rw [h1]
      _ = min (v (R.lowFace a)) (R.cut v) := by rw [min_assoc, min_eq_right (show R.cut v ≤ v R.capL from min_le_left _ _)]
  by_cases hb : R.p a.1 = ⊥
  · rw [R.sel_of_bot hb, hv.face_bot a hb, min_bot_left]
  · have ht := not_not.mp fun ht => h ⟨hb, ht⟩
    rw [R.sel_of_top ht]; symm; apply min_eq_right; unfold cut; rw [min_comm, ← sup_min_eq]
    refine Finset.sup_le fun i _ => ?_
    have htop_lt : ofOrd (Ordinal.omega0 * R.srcBlock i + N) < R.srcE (R.lowFace a) := lt_of_not_ge fun hle => by
      have hh := hτ₀.mono hle
      have hface : τ₀ (R.srcE (R.lowFace a)) = R.vact R.cap := by
        rw [hread₀]; change min (R.vact (R.face a).1) (R.vact R.cap) = _; rw [R.face_actual a, ht, min_eq_right le_top]
      rw [hface, R.read_ref_rep_actual hτ₀ hread₀ i le_rfl] at hh; exact not_le_of_gt (R.margin i) hh
    have h1 := hτ.mono htop_lt.le
    rw [R.read_ref_rep hτ hread i le_rfl, evr_min_of_selfVis hcapvis le_rfl le_rfl, hread (R.lowFace a)] at h1
    exact h1.trans (min_le_left _ _)

theorem cut_actual : R.cut R.vactL = Finset.univ.sup fun i => ofOrd (R.μ i + N) := by
  unfold cut
  have hi (i : I) : extVisibilityReplace (R.vactL (R.lowRef i)) N N = ofOrd (R.μ i + N) := by
    change extVisibilityReplace (R.vact (R.ref i)) N N = _
    rw [R.vact_ref i, extVisibilityReplace_rep (R.μ_limit i) (R.off_lt i)]
  simp only [hi]; exact min_eq_right (Finset.sup_le fun i _ => (R.margin i).le)

theorem sel_actual (d : Cell P.scheme) : R.sel R.vactL d = min (R.p d) (R.cut R.vactL) := by
  by_cases h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤
  · rw [R.sel_of_proper h]
    change min (extVisibilityReplace (R.vact (R.ref (R.blk d h))) N (R.poff d h)) _ = _
    rw [R.vact_ref, extVisibilityReplace_rep (R.μ_limit _) (R.off_lt _), ← R.p_eq d h]
  by_cases hb : R.p d = ⊥
  · rw [R.sel_of_bot hb, hb, min_bot_left]
  · rw [R.sel_of_top (not_not.mp fun ht => h ⟨hb, ht⟩), not_not.mp fun ht => h ⟨hb, ht⟩, min_top_left]

/-! ## Receiving states, admissibility, and private lift -/

include R in
theorem effP_snd_le_effC (j : ℕ) : (effP nP j).2 ≤ (effC J j).2 :=
  min_le_min_left j (R.arity_lt.le.trans R.N_le)

theorem capLe {j : ℕ} (hj : N ≤ j) : GradedLe (C.scheme.cell R.cap) (effC J j) := by
  rw [R.cap_cell]; exact ⟨Finset.subset_univ _, le_min hj R.N_le⟩

def capC {j : ℕ} (hj : N ≤ j) : C.scheme.below (effC J j) := CellScheme.below.mono (R.capLe hj) R.capL

def lowC {j : ℕ} (hj : N ≤ j) (v : C.scheme.below (effC J j) → ExtOrd) (d : R.Low) : ExtOrd :=
  v (CellScheme.below.mono (R.capLe hj) d)

def reqFace {j : ℕ} (a : P.scheme.below (R.A, R.KA)) (h : P.scheme.grade a.1 ≤ j) : P.scheme.below (effP nP j) :=
  ⟨a.1, ⟨Finset.subset_univ _, le_min h (gradeP_le a.1)⟩⟩

def privFace {j : ℕ} (a : P.scheme.below (R.A, R.KA)) (h : P.scheme.grade a.1 ≤ j) : C.scheme.below (effC J j) :=
  ⟨(R.face a).1, ⟨Finset.subset_univ _, le_min ((R.face_grade a).trans_le h) (gradeC_le _)⟩⟩

structure State (R : Ref I nP N J P C) (j : ℕ) where
  u : P.scheme.below (effP nP j) → ExtOrd
  v : C.scheme.below (effC J j) → ExtOrd
  gate : ExtOrd
  shadowP : Cell P.scheme → ExtOrd
  shadowC : Cell C.scheme → ExtOrd

structure Admissible {j : ℕ} (st : R.State j) : Prop where
  u_respects : RespectsSemanticsBelow P.rows (effP nP j) st.u
  v_respects : RespectsSemanticsBelow C.rows (effC J j) st.v
  face : ∀ (a : P.scheme.below (R.A, R.KA)) (h : P.scheme.grade a.1 ≤ j),
    st.u (R.reqFace a h) = st.v (R.privFace a h)
  gate_vis : SelfVis 1 st.gate
  shadowP_vis : ∀ d, SelfVis 1 (st.shadowP d)
  shadowC_vis : ∀ d, SelfVis 1 (st.shadowC d)
  shadowP_iff : ∀ d : P.scheme.below (effP nP j), st.shadowP d.1 ≠ ⊥ ↔ st.u d ≠ ⊥
  shadowC_iff : ∀ d : C.scheme.below (effC J j), st.shadowC d.1 ≠ ⊥ ↔ st.v d ≠ ⊥
  support : st.gate ≠ ⊥ → st.shadowC R.cap ≠ ⊥ →
    (∀ i, st.shadowC (R.ref i) ≠ ⊥) ∧ ∀ d, st.shadowP d ≠ ⊥ ↔ R.p d ≠ ⊥
  relation : ∀ (hj : N ≤ j), st.gate ≠ ⊥ → st.v (R.capC hj) ≠ ⊥ →
    ∀ d : P.scheme.below (effP nP j), min (st.u d) (R.cut (R.lowC hj st.v)) = R.sel (R.lowC hj st.v) d.1

theorem Admissible.active {j : ℕ} {st : R.State j} (hst : R.Admissible st) (hj : N ≤ j)
    (hg : st.gate ≠ ⊥) (hc : st.v (R.capC hj) ≠ ⊥) : R.Active (R.lowC hj st.v) := by
  obtain ⟨href, hsupp⟩ := hst.support hg ((hst.shadowC_iff (R.capC hj)).mpr hc)
  refine ⟨hst.v_respects.mono (R.capLe hj), hc, fun i => (hst.shadowC_iff _).mp (href i), fun a ha => ?_⟩
  have hle : P.scheme.grade a.1 ≤ j := a.2.2.trans (R.KA_lt_N.le.trans hj)
  have hu : st.u (R.reqFace a hle) = ⊥ := by_contra fun hne => (hsupp a.1).mp ((hst.shadowP_iff _).mpr hne) ha
  exact (hst.face a hle).symm.trans hu

def CapReceipts {j : ℕ} (γ : ExtOrd) (st st₁ : R.State j) : Prop :=
  min st₁.gate γ = min st.gate γ ∧ (∀ d, min (st₁.shadowP d) γ = min (st.shadowP d) γ) ∧
    ∀ d, min (st₁.shadowC d) γ = min (st.shadowC d) γ

open Classical in
noncomputable def offState {j : ℕ} (st : R.State j) (u₁ : P.scheme.below (effP nP j) → ExtOrd)
    (v₁ : C.scheme.below (effC J j) → ExtOrd) : R.State j where
  u := u₁
  v := v₁
  gate := ⊥
  shadowP d := if h : GradedLe (P.scheme.cell d) (effP nP j) then extVisibilityReplace (u₁ ⟨d, h⟩) 1 1 else st.shadowP d
  shadowC d := if h : GradedLe (C.scheme.cell d) (effC J j) then extVisibilityReplace (v₁ ⟨d, h⟩) 1 1 else st.shadowC d

private theorem exists_installP {j : ℕ} {u : P.scheme.below (effP nP j) → ExtOrd}
    (hu : RespectsSemanticsBelow P.rows (effP nP j) u)
    {v₁ : C.scheme.below (effC J j) → ExtOrd} (hv₁ : RespectsSemanticsBelow C.rows (effC J j) v₁)
    {γ : ExtOrd} (hγ : SelfVis (effP nP j).2 γ)
    (hcompat : ∀ (a : P.scheme.below (R.A, R.KA)) (h : P.scheme.grade a.1 ≤ j),
      min (u (R.reqFace a h)) γ = min (v₁ (R.privFace a h)) γ) :
    ∃ u₁ : P.scheme.below (effP nP j) → ExtOrd, RespectsSemanticsBelow P.rows (effP nP j) u₁ ∧
      (∀ d, min (u₁ d) γ = min (u d) γ) ∧
      ∀ (a : P.scheme.below (R.A, R.KA)) (h : P.scheme.grade a.1 ≤ j), u₁ (R.reqFace a h) = v₁ (R.privFace a h) := by
  by_cases hk : 0 < min R.KA j
  · have hface_resp : RespectsSemanticsBelow P.rows (R.A, min R.KA j)
        (fun a => v₁ (R.privFace (R.faceLift (min_le_left _ _) a) (a.2.2.trans (min_le_right _ _)))) :=
      (R.face_respects _ (min_le_left _ _) _).mp
        (hv₁.mono ⟨Finset.subset_univ _, le_min (min_le_right _ _) ((min_le_left _ _).trans (R.KA_lt_N.le.trans R.N_le))⟩)
    obtain ⟨u₁, hu₁, hcap, hface⟩ := P.bountiful.extend
      (Plan.mem_gradedPlan.mpr ⟨R.A_mem, hk, (min_le_left _ _).trans R.KA_le_card⟩)
      (effC_mem (hk.trans_le (min_le_right _ _)) (Nat.succ_pos _))
      ⟨Finset.subset_univ _, le_min (min_le_right _ _) ((min_le_left _ _).trans R.KA_le)⟩
      hface_resp hu hγ (fun a => hcompat (R.faceLift (min_le_left _ _) a) (a.2.2.trans (min_le_right _ _)))
    exact ⟨u₁, hu₁, hcap, fun a h => hface ⟨a.1, ⟨a.2.1, le_min a.2.2 h⟩⟩⟩
  · exact ⟨u, hu, fun _ => rfl, fun a h => (hk (lt_min ((P.scheme.grade_pos a.1).trans_le a.2.2) ((P.scheme.grade_pos a.1).trans_le h))).elim⟩

theorem exists_private_lift {j : ℕ} {st : R.State j} (hst : R.Admissible st)
    {v₁ : C.scheme.below (effC J j) → ExtOrd} (hv₁ : RespectsSemanticsBelow C.rows (effC J j) v₁)
    {γ : ExtOrd} (hγ : SelfVis (effC J j).2 γ) (hagree : ∀ d, min (v₁ d) γ = min (st.v d) γ) :
    ∃ st₁ : R.State j, R.Admissible st₁ ∧ st₁.v = v₁ ∧ (∀ d, min (st₁.u d) γ = min (st.u d) γ) ∧
      R.CapReceipts γ st st₁ ∧
      (γ ≠ ⊥ → st₁.gate = st.gate ∧ st₁.shadowP = st.shadowP ∧ st₁.shadowC = st.shadowC) := by
  have hcompat (a : P.scheme.below (R.A, R.KA)) (h : P.scheme.grade a.1 ≤ j) :
      min (st.u (R.reqFace a h)) γ = min (v₁ (R.privFace a h)) γ := by rw [hst.face a h]; exact (hagree _).symm
  by_cases hbot : γ = ⊥
  · subst hbot
    obtain ⟨u₁, hu₁, hcap, hface⟩ := R.exists_installP hst.u_respects hv₁ (selfVis_bot _) hcompat
    classical
    refine ⟨R.offState st u₁ v₁, ⟨hu₁, hv₁, hface, selfVis_bot 1,
      fun d => by dsimp only [offState]; split_ifs; exacts [TopSupport.selfVis_evr_self 1 _, hst.shadowP_vis d],
      fun d => by dsimp only [offState]; split_ifs; exacts [TopSupport.selfVis_evr_self 1 _, hst.shadowC_vis d],
      fun d => by dsimp only [offState]; rw [dite_eq_left d.2]; exact not_congr (evr_eq_bot_iff 1 1),
      fun d => by dsimp only [offState]; rw [dite_eq_left d.2]; exact not_congr (evr_eq_bot_iff 1 1),
      fun h => (h rfl).elim, fun _ h => (h rfl).elim⟩, rfl, hcap,
      ⟨by simp, fun _ => by simp, fun _ => by simp⟩, fun h => absurd rfl h⟩
  have hγP : SelfVis (effP nP j).2 γ := hγ.mono (R.effP_snd_le_effC j)
  have hpat := bottom_pattern_of_cap_agreement hbot hagree
  have mk_persist {u₁} (hu₁ : RespectsSemanticsBelow P.rows (effP nP j) u₁)
      (hcap : ∀ d, min (u₁ d) γ = min (st.u d) γ)
      (hface : ∀ (a : P.scheme.below (R.A, R.KA)) (h : P.scheme.grade a.1 ≤ j), u₁ (R.reqFace a h) = v₁ (R.privFace a h))
      (hrel : ∀ (hj : N ≤ j), st.gate ≠ ⊥ → v₁ (R.capC hj) ≠ ⊥ → ∀ d, min (u₁ d) (R.cut (R.lowC hj v₁)) = R.sel (R.lowC hj v₁) d.1) :
      ∃ st₁ : R.State j, R.Admissible st₁ ∧ st₁.v = v₁ ∧ (∀ d, min (st₁.u d) γ = min (st.u d) γ) ∧
        R.CapReceipts γ st st₁ ∧ (γ ≠ ⊥ → st₁.gate = st.gate ∧ st₁.shadowP = st.shadowP ∧ st₁.shadowC = st.shadowC) :=
    ⟨⟨u₁, v₁, st.gate, st.shadowP, st.shadowC⟩,
      ⟨hu₁, hv₁, hface, hst.gate_vis, hst.shadowP_vis, hst.shadowC_vis,
        fun d => by rw [hst.shadowP_iff d]; exact not_congr (bottom_pattern_of_cap_agreement hbot hcap d).symm,
        fun d => by rw [hst.shadowC_iff d]; exact not_congr (hpat d).symm, hst.support, hrel⟩,
      rfl, hcap, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  by_cases hact : ∃ hj : N ≤ j, st.gate ≠ ⊥ ∧ st.v (R.capC hj) ≠ ⊥
  · obtain ⟨hj, hg, hc⟩ := hact
    have hγN : SelfVis N γ := hγ.mono (le_min hj R.N_le)
    have hA₀ := Admissible.active R hst hj hg hc
    have hrel₀ := hst.relation hj hg hc
    have hA₁ : R.Active (R.lowC hj v₁) :=
      ⟨hv₁.mono (R.capLe hj), fun h => hc ((hpat _).mp h),
        fun i h => hA₀.ref_pos i ((hpat _).mp h), fun a ha => (hpat _).mpr (hA₀.face_bot a ha)⟩
    have hVγ : (fun d => min (R.lowC hj v₁ d) γ) = fun d => min (R.lowC hj st.v d) γ := funext fun d => hagree _
    have hcutγ : min (R.cut (R.lowC hj v₁)) γ = min (R.cut (R.lowC hj st.v)) γ := by rw [← R.cut_min hγN, ← R.cut_min hγN, hVγ]
    have hselγ (e : Cell P.scheme) : min (R.sel (R.lowC hj v₁) e) γ = min (R.sel (R.lowC hj st.v) e) γ := by
      rw [← R.sel_min hγN, ← R.sel_min hγN, hVγ]
    by_cases hβ : R.cut (R.lowC hj v₁) ≤ γ
    · obtain ⟨u₁, hu₁, hcap, hface⟩ := R.exists_installP hst.u_respects hv₁ hγP hcompat
      refine mk_persist hu₁ hcap hface fun _ _ _ d => ?_
      have hβ' : R.cut (R.lowC hj v₁) = min (R.cut (R.lowC hj st.v)) γ := by rw [← hcutγ, min_eq_left hβ]
      calc min (u₁ d) (R.cut (R.lowC hj v₁))
          = min (min (u₁ d) γ) (R.cut (R.lowC hj v₁)) := by rw [min_assoc, min_eq_right hβ]
        _ = min (min (st.u d) γ) (R.cut (R.lowC hj v₁)) := by rw [hcap d]
        _ = min (st.u d) (R.cut (R.lowC hj v₁)) := by rw [min_assoc, min_eq_right hβ]
        _ = min (min (st.u d) (R.cut (R.lowC hj st.v))) γ := by rw [hβ', min_assoc]
        _ = min (R.sel (R.lowC hj st.v) d.1) γ := by rw [hrel₀ d]
        _ = min (R.sel (R.lowC hj v₁) d.1) γ := (hselγ d.1).symm
        _ = R.sel (R.lowC hj v₁) d.1 := min_eq_left ((R.sel_le_cut _ d.1).trans hβ)
    · have hγβ := (not_le.mp hβ).le
      obtain ⟨u₁, hu₁, hcap₁, hface₁⟩ := R.exists_installP
        (u := fun d => R.sel (R.lowC hj v₁) d.1) ((Active.sel_respects R hA₁).toBelow _) hv₁
        ((R.selfVis_cut (Active.selfVis_cap R hA₁)).mono ((min_le_right _ _).trans R.arity_lt.le))
        (fun a h => by
          change min (R.sel (R.lowC hj v₁) a.1) (R.cut (R.lowC hj v₁)) = min (v₁ (R.privFace a h)) (R.cut (R.lowC hj v₁))
          rw [Active.sel_face R hA₁ a, min_assoc, min_self]; rfl)
      have hrel₁ (d : P.scheme.below (effP nP j)) : min (u₁ d) (R.cut (R.lowC hj v₁)) = R.sel (R.lowC hj v₁) d.1 :=
        (hcap₁ d).trans (min_eq_left (R.sel_le_cut _ d.1))
      refine mk_persist hu₁ (fun d => by
        calc min (u₁ d) γ = min (min (u₁ d) (R.cut (R.lowC hj v₁))) γ := by rw [min_assoc, min_eq_right hγβ]
          _ = min (R.sel (R.lowC hj st.v) d.1) γ := by rw [hrel₁ d, hselγ d.1]
          _ = min (st.u d) (min (R.cut (R.lowC hj v₁)) γ) := by rw [← hrel₀ d, min_assoc, hcutγ]
          _ = min (st.u d) γ := by rw [min_eq_right hγβ]) hface₁ fun _ _ _ d => hrel₁ d
  · obtain ⟨u₁, hu₁, hcap, hface⟩ := R.exists_installP hst.u_respects hv₁ hγP hcompat
    exact mk_persist hu₁ hcap hface fun hj hg hc => absurd ⟨hj, hg, fun h => hc ((hpat _).mpr h)⟩ hact

noncomputable def actualState (j : ℕ) : R.State j where
  u d := R.p d.1
  v d := R.vact d.1
  gate := ⊤
  shadowP d := extVisibilityReplace (R.p d) 1 1
  shadowC d := extVisibilityReplace (R.vact d) 1 1

theorem actual_admissible (j : ℕ) : R.Admissible (R.actualState j) where
  u_respects := R.p_respects.toBelow _
  v_respects := R.vact_respects.toBelow _
  face a _ := (R.face_actual a).symm
  gate_vis := TopSupport.selfVis_top_ext 1
  shadowP_vis _ := TopSupport.selfVis_evr_self 1 _
  shadowC_vis _ := TopSupport.selfVis_evr_self 1 _
  shadowP_iff _ := not_congr (evr_eq_bot_iff 1 1)
  shadowC_iff _ := not_congr (evr_eq_bot_iff 1 1)
  support _ _ := ⟨fun i => by
    change extVisibilityReplace (R.vact (R.ref i)) 1 1 ≠ ⊥; rw [R.vact_ref, ne_eq, evr_eq_bot_iff]; exact ofOrd_ne_bot _,
    fun _ => not_congr (evr_eq_bot_iff 1 1)⟩
  relation _ _ _ d := (R.sel_actual d.1).symm

theorem cut_actual_lt_cap : R.cut R.vactL < R.vact R.cap := by
  rw [R.cut_actual]; exact (Finset.sup_lt_iff R.cap_pos).mpr fun i _ => R.margin i

end Ref
end CappedDonor
end VaughtConjecture.Knight
