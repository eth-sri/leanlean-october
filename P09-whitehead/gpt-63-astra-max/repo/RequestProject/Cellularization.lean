module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Path
public import Mathlib.Topology.Subpath
public import RequestProject.Attachment
public import RequestProject.Statement

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.PathReplacement

open scoped unitInterval
open Set

section
variable {X : Type} [TopologicalSpace X]

/-! A finite open-cover argument for replacing a path after moving its
vertices along specified connector paths. -/

theorem concat_conjugate {n : ℕ} (p a : Fin (n + 1) → X)
    (C : ∀ i, Path (p i) (a i))
    F
    G
    (h : ∀ i, Path.Homotopic (((C i.castSucc).symm.trans (F i)).trans (C i.succ)) (G i)) :
    Path.Homotopic (((C 0).symm.trans (Path.concat p F)).trans (C (Fin.last n)))
      (Path.concat a G) := by
  induction n with
  | zero =>
    rw [Path.concat_zero, Path.concat_zero]
    change Path.Homotopic (((C 0).symm.trans (Path.refl (p 0))).trans (C 0))
      (Path.refl (a 0))
    apply Path.Homotopic.Quotient.eq.mp
    simp only [Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.symm_trans]
  | succ n ih =>
    have hi := Path.Homotopic.Quotient.eq.mpr
      (ih (p ∘ Fin.castSucc) (a ∘ Fin.castSucc) (fun i => C i.castSucc)
        (fun i => F i.castSucc) (fun i => G i.castSucc) fun i => h i.castSucc)
    have hj := Path.Homotopic.Quotient.eq.mpr (h (Fin.last n))
    apply Path.Homotopic.Quotient.eq.mp
    rw [Path.concat_succ, Path.concat_succ]
    calc
      _ = Path.Homotopic.Quotient.trans
          (Path.Homotopic.Quotient.mk (((C 0).symm.trans
            (Path.concat (p ∘ Fin.castSucc) fun i => F i.castSucc)).trans
              (C (Fin.castSucc (Fin.last n)))))
          (Path.Homotopic.Quotient.mk (((C (Fin.castSucc (Fin.last n))).symm.trans
            (F (Fin.last n))).trans (C (Fin.last (n + 1))))) := by
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc
            (Path.Homotopic.Quotient.mk (C (Fin.castSucc (Fin.last n))))
            (Path.Homotopic.Quotient.mk (C (Fin.castSucc (Fin.last n)))).symm
            ((Path.Homotopic.Quotient.mk (F (Fin.last n))).trans
              (Path.Homotopic.Quotient.mk (C (Fin.last (n + 1))))),
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      _ = Path.Homotopic.Quotient.trans
          (Path.Homotopic.Quotient.mk (Path.concat (a ∘ Fin.castSucc) fun i => G i.castSucc))
          (Path.Homotopic.Quotient.mk (G (Fin.last n))) := by
        congr 1
      _ = _ := rfl

theorem concat_range_subset {n : ℕ} (p : Fin (n + 1) → X)
    F A
    (hp : p 0 ∈ A) (hF : ∀ i, Set.range (F i) ⊆ A) : Set.range (Path.concat p F) ⊆ A := by
  induction n <;> simp_all [Path.concat_zero, Path.concat_succ, Path.trans_range]

/-- Local replacements on an open cover concatenate to a replacement of
the entire path. Connectors are allowed to move subdivision vertices. -/
theorem replace_of_open_cover {ι : Type} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : Set.univ ⊆ ⋃ i, U i)
    A (a : X → X) (ha : ∀ x, a x ∈ A) (C : ∀ x, Path x (a x))
    (hlocal : ∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
      ∃ q : Path (a x) (a y), Set.range q ⊆ A ∧
        Path.Homotopic (((C x).symm.trans p).trans (C y)) q)
    {x y : X} p :
    ∃ q : Path (a x) (a y), Set.range q ⊆ A ∧
      Path.Homotopic (((C x).symm.trans p).trans (C y)) q := by
  obtain ⟨t, ht0, htm, ⟨n, htn⟩, htU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (hU i).preimage p.continuous)
      (by intro s _; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ (p s)))
          exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  let ts : Fin (n + 1) → I := fun i => t i.val
  let points := p ∘ ts
  let F : ∀ i : Fin n, Path (points i.castSucc) (points i.succ) :=
    fun i => p.subpath (ts i.castSucc) (ts i.succ)
  have hloc i : ∃ q : Path (a (points i.castSucc)) (a (points i.succ)),
      Set.range q ⊆ A ∧
      Path.Homotopic (((C (points i.castSucc)).symm.trans (F i)).trans (C (points i.succ))) q := by
    obtain ⟨j, hj⟩ := htU i.val
    apply hlocal j (F i)
    rw [show Set.range (F i) = p '' Set.Icc (t i.val) (t (i.val + 1)) from
      p.range_subpath_of_le _ _ (htm (Nat.le_succ i.val))]
    rintro _ ⟨s, hs, rfl⟩
    exact hj hs
  choose G hGA hG using hloc
  have hcat := concat_conjugate points (a ∘ points) (fun i => C (points i)) F G hG
  have hsub := Path.Homotopic.concat_subpath p ts
  have hcat' :=
    ((Path.Homotopic.refl _).hcomp hsub.symm).hcomp (Path.Homotopic.refl _) |>.trans hcat
  have hp0 : points 0 = x := by change p (t 0) = x; rw [ht0, p.source]
  have hp1 : points (Fin.last n) = y := by
    change p (t n) = y
    rw [htn n le_rfl, p.target]
  let q := (Path.concat (a ∘ points) G).cast (congrArg a hp0.symm) (congrArg a hp1.symm)
  refine ⟨q, ?_, ?_⟩
  · exact concat_range_subset (a ∘ points) G A (ha _) hGA
  · have ht0' : ts 0 = 0 := ht0
    have ht1' : ts (Fin.last n) = 1 := htn n le_rfl
    have hc0 : (C (points 0)).cast hp0.symm (congrArg a hp0.symm) = C x := by
      apply Path.ext
      funext s
      change C (points 0) s = C x s
      rw [hp0]
    have hc1 : (C (points (Fin.last n))).cast hp1.symm (congrArg a hp1.symm) = C y := by
      apply Path.ext
      funext s
      change C (points (Fin.last n)) s = C y s
      rw [hp1]
    have hps : (p.subpath (ts 0) (ts (Fin.last n))).cast hp0.symm hp1.symm = p := by
      apply Path.ext
      funext s
      change p (Set.Icc.convexComb (ts 0) (ts (Fin.last n)) s) = p s
      rw [ht0', ht1']
      congr 1
      apply Subtype.ext
      simp [Set.Icc.convexComb]
    have hc := hcat'.pathCast (congrArg a hp0.symm) (congrArg a hp1.symm)
    rw [Path.cast_trans _ _ (congrArg a hp0.symm) hp1.symm (congrArg a hp1.symm),
      Path.cast_trans _ _ (congrArg a hp0.symm) hp0.symm hp1.symm,
      Path.cast_symm, hc0, hps, hc1] at hc
    exact hc

end

variable {X ι : Type} [TopologicalSpace X]

/-! Paths can be moved into an open core when its complementary charts are
disjoint simply connected sets with path-connected intersections with the
core. -/

theorem range_trans_subset {x y z : X} (p : Path x y) (q : Path y z) {A : Set X}
    (hp : Set.range p ⊆ A) (hq : Set.range q ⊆ A) : Set.range (p.trans q) ⊆ A := by
  simp_all [Path.trans_range]

theorem range_symm_subset {x y : X} (p : Path x y) {A : Set X}
    (hp : Set.range p ⊆ A) : Set.range p.symm ⊆ A := by
  simp_all

theorem homotopic_of_within_simplyConnected U (hU : IsSimplyConnected U)
    {x y : X} (p q : Path x y) (hp : Set.range p ⊆ U) (hq : Set.range q ⊆ U) :
    Path.Homotopic p q := by
  letI : SimplyConnectedSpace U := hU
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  let P : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ := {
    toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  let Q : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ := {
    toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }
  have h := (SimplyConnectedSpace.paths_homotopic P Q).map
    ⟨Subtype.val, continuous_subtype_val⟩
  exact h

variable (A : Set X) (U : ι → Set X) (hcover : A ∪ ⋃ i, U i = Set.univ)
  (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (hpath : ∀ i, IsPathConnected (A ∩ U i))
  (hsc : ∀ i, IsSimplyConnected (U i))

include hcover in
omit [TopologicalSpace X] in
theorem exists_chart {x : X} (hx : x ∉ A) : ∃ i, x ∈ U i := by
  have h : x ∈ A ∪ ⋃ i, U i := by simp_all
  exact Set.mem_iUnion.mp (h.resolve_left hx)

def corePoint x :=
  if hx : x ∈ A then x
  else Classical.choose (hpath (Classical.choose (exists_chart A U hcover hx))).nonempty

theorem corePoint_mem x : corePoint A U hcover hpath x ∈ A := by
  grind [corePoint]

theorem corePoint_eq {x : X} (hx : x ∈ A) : corePoint A U hcover hpath x = x :=
  dif_pos hx

include hsc in
theorem point_joined_corePoint {x : X} (hx : x ∉ A) :
    JoinedIn (U (Classical.choose (exists_chart A U hcover hx))) x
      (corePoint A U hcover hpath x) := by
  let i := Classical.choose (exists_chart A U hcover hx)
  have hi := Classical.choose_spec (exists_chart A U hcover hx)
  have ha : corePoint A U hcover hpath x ∈ U i := by
    grind [corePoint]
  exact (hsc i).isPathConnected.joinedIn _ hi _ ha

def coreConnector x :=
  if hx : x ∈ A then (Path.refl x).cast rfl (corePoint_eq A U hcover hpath hx)
  else (point_joined_corePoint A U hcover hpath hsc hx).somePath

theorem coreConnector_cast {x : X} hx :
    (coreConnector A U hcover hpath hsc x).cast rfl
      (corePoint_eq A U hcover hpath hx).symm = Path.refl x := by
  grind [coreConnector, Path.cast_coe]

theorem coreConnector_range_of_mem {x : X} (hx : x ∈ A) :
    Set.range (coreConnector A U hcover hpath hsc x) ⊆ A := by
  simp_all [coreConnector]

include hdisj in
theorem coreConnector_range_chart i {x : X} (hx : x ∈ U i) :
    Set.range (coreConnector A U hcover hpath hsc x) ⊆ U i := by
  by_cases hxA : x ∈ A
  · simp_all [coreConnector]
  · let k := Classical.choose (exists_chart A U hcover hxA)
    have hk := Classical.choose_spec (exists_chart A U hcover hxA)
    have hki : k = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hk hx
    rintro _ ⟨t, rfl⟩
    rw [coreConnector, dif_neg hxA]
    simpa only [← hki] using
      (point_joined_corePoint A U hcover hpath hsc hxA).somePath_mem t

include hcover hdisj hpath hsc in
theorem path_into_core (hA : IsOpen A) (hU : ∀ i, IsOpen (U i))
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) p :
    ∃ q : Path x y, Set.range q ⊆ A ∧ Path.Homotopic p q := by
  let V
    | none => A
    | some i => U i
  have hV : ∀ i, IsOpen (V i) := by
    rintro (_ | i)
    · exact hA
    · exact hU i
  have hcov : Set.univ ⊆ ⋃ i, V i := by
    intro z _
    have hz : z ∈ A ∪ ⋃ i, U i := by simp [hcover]
    rcases hz with hz | hz
    · exact Set.mem_iUnion.mpr ⟨none, hz⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
  have hlocal : ∀ i {b c : X} (v : Path b c), Set.range v ⊆ V i →
      ∃ w : Path (corePoint A U hcover hpath b) (corePoint A U hcover hpath c),
        Set.range w ⊆ A ∧ Path.Homotopic
          (((coreConnector A U hcover hpath hsc b).symm.trans v).trans
            (coreConnector A U hcover hpath hsc c)) w := by
    rintro (_ | i) b c v hv
    · refine ⟨_, ?_, Path.Homotopic.refl _⟩
      exact range_trans_subset _ _
        (range_trans_subset _ _
          (range_symm_subset _ (coreConnector_range_of_mem A U hcover hpath hsc
            (hv v.source_mem_range))) hv)
        (coreConnector_range_of_mem A U hcover hpath hsc (hv v.target_mem_range))
    · have hb := coreConnector_range_chart A U hcover hdisj hpath hsc i (hv v.source_mem_range)
      have hc := coreConnector_range_chart A U hcover hdisj hpath hsc i (hv v.target_mem_range)
      have hab : corePoint A U hcover hpath b ∈ A ∩ U i :=
        ⟨corePoint_mem A U hcover hpath b,
          hb (coreConnector A U hcover hpath hsc b).target_mem_range⟩
      have hac : corePoint A U hcover hpath c ∈ A ∩ U i :=
        ⟨corePoint_mem A U hcover hpath c,
          hc (coreConnector A U hcover hpath hsc c).target_mem_range⟩
      let hw := (hpath i).joinedIn _ hab _ hac
      refine ⟨hw.somePath, ?_, ?_⟩
      · rintro _ ⟨t, rfl⟩
        exact (hw.somePath_mem t).1
      · apply homotopic_of_within_simplyConnected (U i) (hsc i)
        · exact range_trans_subset _ _ (range_trans_subset _ _ (range_symm_subset _ hb) hv) hc
        · rintro _ ⟨t, rfl⟩
          exact (hw.somePath_mem t).2
  obtain ⟨q, hqA, hq⟩ := replace_of_open_cover V hV hcov A
    (corePoint A U hcover hpath) (corePoint_mem A U hcover hpath)
    (coreConnector A U hcover hpath hsc) hlocal p
  let hx' := corePoint_eq A U hcover hpath hx
  let hy' := corePoint_eq A U hcover hpath hy
  refine ⟨q.cast hx'.symm hy'.symm, hqA, ?_⟩
  have h := hq.pathCast hx'.symm hy'.symm
  rw [Path.cast_trans _ _ hx'.symm rfl hy'.symm,
    Path.cast_trans _ _ hx'.symm rfl rfl, Path.cast_symm,
    coreConnector_cast A U hcover hpath hsc hx,
    coreConnector_cast A U hcover hpath hsc hy, Path.cast_rfl_rfl] at h
  have hnorm :=
    (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p)
  exact hnorm.symm.trans h

end FiniteChains.PathReplacement

namespace FiniteChains.RelativeAttachment

open scoped unitInterval

section

open Set Topology Metric
variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-! Actual path cellularization away from the centers of arbitrary families
of attached disks of dimension at least two. -/

abbrev OpenNormBall (E : Type) [Norm E] := {x : E // ‖x‖ < 1}

def normBallHomeomorph : E ≃ₜ OpenNormBall E :=
  Homeomorph.unitBall.trans (Homeomorph.setCongr (by
    aesop))

theorem normBallHomeomorph_zero : (normBallHomeomorph (E := E) 0).val = 0 :=
  Homeomorph.coe_unitBall_apply_zero

theorem puncturedNormBall_pathConnected (hdim : 1 < Module.rank ℝ E) :
    IsPathConnected {x : OpenNormBall E | x.val ≠ 0} := by
  have hp := (isPathConnected_compl_singleton_of_one_lt_rank hdim 0).image
    normBallHomeomorph.continuous
  have he : normBallHomeomorph '' ({0})ᶜ =
      {x : OpenNormBall E | x.val ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ heq
      have hy0 := normBallHomeomorph.injective
        (Subtype.ext (heq.trans normBallHomeomorph_zero.symm))
      exact hy (Set.mem_singleton_iff.mpr hy0)
    · intro hx
      refine ⟨normBallHomeomorph.symm x, ?_,
        normBallHomeomorph.apply_symm_apply x⟩
      intro hzero
      have hz := hzero
      have h := congrArg (fun z => (normBallHomeomorph z).val) hz
      erw [normBallHomeomorph.apply_symm_apply, normBallHomeomorph_zero] at h
      exact hx h
  rwa [he] at hp

def openDiskMap (r : BoundaryFamily J E → X) j :=
  fresh r (boundaryFamilyInclusion J E) ∘ interiorDiskPoint j

omit [NormedSpace ℝ E] in
theorem openDiskMap_isOpenEmbedding (r : BoundaryFamily J E → X) j :
    IsOpenEmbedding (openDiskMap r j) :=
  (fresh_isOpenEmbedding r _ (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).comp
    (interiorDiskPoint_isOpenEmbedding j)

def openDisk (r : BoundaryFamily J E → X) j :=
  Set.range (openDiskMap r j)

def puncturedAttachment (r : BoundaryFamily J E → X) :=
  oldCollar r 0 le_rfl Set.univ

omit [NormedSpace ℝ E] in
theorem openDisk_isOpen (r : BoundaryFamily J E → X) j : IsOpen (openDisk r j) :=
  (openDiskMap_isOpenEmbedding r j).isOpen_range

omit [NormedSpace ℝ E] [TopologicalSpace X] in
theorem openDisk_pairwiseDisjoint (r : BoundaryFamily J E → X) :
    Pairwise fun i j => Disjoint (openDisk r i) (openDisk r j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  have h := Sum.inr_injective he
  exact hij (congrArg (fun d => d.val.1) h).symm

omit [TopologicalSpace X] in
theorem puncturedAttachment_union_openDisk (r : BoundaryFamily J E → X) :
    puncturedAttachment r ∪ ⋃ j, openDisk r j = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro (x | d)
  · exact Or.inl trivial
  · apply Or.inr
    have hd := lt_of_le_of_ne d.val.2.property
      fun h => d.property ((boundaryFamilyInclusion_range J E _).mpr h)
    exact Set.mem_iUnion.mpr ⟨d.val.1, ⟨⟨d.val.2.val, hd⟩, rfl⟩⟩

theorem puncturedAttachment_isOpen (r : BoundaryFamily J E → X) (hr : Continuous r) :
    IsOpen (puncturedAttachment r) :=
  oldCollar_isOpen r hr 0 le_rfl zero_lt_one Set.univ isOpen_univ

theorem openDisk_simplyConnected (r : BoundaryFamily J E → X) j :
    IsSimplyConnected (openDisk r j) := by
  letI : ContractibleSpace (Metric.ball (0 : E) 1) := Metric.contractibleSpace_ball zero_lt_one
  let e : Metric.ball (0 : E) 1 ≃ₜ OpenNormBall E := Homeomorph.setCongr (by
    aesop)
  letI := e.symm.toHomotopyEquiv.simplyConnectedSpace
  exact (openDiskMap_isOpenEmbedding r j).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

omit [TopologicalSpace X] in
theorem puncturedAttachment_inter_openDisk (r : BoundaryFamily J E → X) j :
    puncturedAttachment r ∩ openDisk r j =
      openDiskMap r j '' {x : OpenNormBall E | x.val ≠ 0} := by
  ext z
  constructor
  · rintro ⟨hz, ⟨x, rfl⟩⟩
    obtain ⟨hx, _⟩ := hz
    refine ⟨x, ?_, rfl⟩
    exact norm_pos_iff.mp hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨norm_pos_iff.mpr hx, trivial⟩, ⟨x, rfl⟩⟩

theorem puncturedAttachment_inter_pathConnected (r : BoundaryFamily J E → X)
    (hdim : 1 < Module.rank ℝ E) j :
    IsPathConnected (puncturedAttachment r ∩ openDisk r j) := by
  rw [puncturedAttachment_inter_openDisk]
  exact (puncturedNormBall_pathConnected hdim).image (openDiskMap_isOpenEmbedding r j).continuous

/-- The path and its homotopy are built in the actual attachment; neither
an abstract presentation nor a surjectivity premise is used. -/
theorem diskAttachment_path_avoid_centers (r : BoundaryFamily J E → X) (hr : Continuous r)
    (hdim : 1 < Module.rank ℝ E) {x y : DiskAttachment r}
    (hx : x ∈ puncturedAttachment r) (hy : y ∈ puncturedAttachment r) p :
    ∃ q : Path x y, Set.range q ⊆ puncturedAttachment r ∧ Path.Homotopic p q :=
  PathReplacement.path_into_core (puncturedAttachment r) (openDisk r)
    (puncturedAttachment_union_openDisk r) (openDisk_pairwiseDisjoint r)
    (puncturedAttachment_inter_pathConnected r hdim) (openDisk_simplyConnected r)
    (puncturedAttachment_isOpen r hr) (openDisk_isOpen r) hx hy p

end

open Set Topology

section
variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-! Explicit radial deformation of the complement of the disk centers to
the literal old space. -/

def radialDiskPoint (t : I) (x : ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨((1 - t) + t / ‖x.val‖) • x.val, by
    have ht0 := t.property.1
    have ht1 := t.property.2
    have hr := x.property
    have hs : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) / ‖x.val‖ :=
      add_nonneg (sub_nonneg.mpr ht1) (div_nonneg ht0 (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg hs, add_mul]
    by_cases hx : ‖x.val‖ = 0
    · simp_all
    · rw [div_mul_cancel₀ _ hx]
      nlinarith⟩

theorem radialDiskPoint_zero (x : ClosedUnitBall E) : radialDiskPoint 0 x = x := by
  simp [radialDiskPoint]

theorem radialDiskPoint_boundary t x :
    radialDiskPoint t (unitBoundaryInclusion E x) = unitBoundaryInclusion E x := by
  simp [radialDiskPoint, unitBoundaryInclusion, x.property]

theorem radialDiskPoint_one x hx :
    radialDiskPoint 1 x =
      unitBoundaryInclusion E (annulusBoundary 0 le_rfl ⟨x, hx⟩) := by
  simp [radialDiskPoint, annulusBoundary, unitBoundaryInclusion]

theorem radialDiskPoint_continuous (x : ClosedUnitBall E) :
    Continuous fun t : I => radialDiskPoint t x := by
  apply Continuous.subtype_mk
  fun_prop

theorem radialDiskPoint_continuous_positive :
    Continuous fun z : {x : ClosedUnitBall E // 0 < ‖x.val‖} × I =>
      radialDiskPoint z.2 z.1.val := by
  apply Continuous.subtype_mk
  have hn : Continuous fun z : {x : ClosedUnitBall E // 0 < ‖x.val‖} × I => ‖z.1.val.val‖ := by
    fun_prop
  exact ((continuous_const.sub continuous_snd.subtype_val).add
    (continuous_snd.subtype_val.div hn fun z => ne_of_gt z.1.property)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))

def radialCoreBack (r : BoundaryFamily J E → X) (z : puncturedAttachment r) :=
  match z with
  | ⟨Sum.inl x, _⟩ => x
  | ⟨Sum.inr d, hd⟩ =>
      r ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, Classical.choose hd⟩⟩

omit [TopologicalSpace X] in
theorem radialCoreBack_mem_iff (r : BoundaryFamily J E → X)
    z U :
    radialCoreBack r z ∈ U ↔ z.val ∈ oldCollar r 0 le_rfl U := by
  rcases z with ⟨x | d, hz⟩
  · rfl
  · change r ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, Classical.choose hz⟩⟩ ∈ U ↔
      ∃ h : 0 < ‖d.val.2.val‖, r ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, h⟩⟩ ∈ U
    tauto

theorem radialCoreBack_continuous (r : BoundaryFamily J E → X) (hr : Continuous r) :
    Continuous (radialCoreBack r) := by
  apply continuous_def.mpr
  intro U hU
  have he : radialCoreBack r ⁻¹' U =
      Subtype.val ⁻¹' oldCollar r 0 le_rfl U := by
    ext z
    exact radialCoreBack_mem_iff r z U
  rw [he]
  exact (oldCollar_isOpen r hr 0 le_rfl zero_lt_one U hU).preimage continuous_subtype_val

def radialDiskPath (r : BoundaryFamily J E → X) (j : J) (x : ClosedUnitBall E) :
    C(I, DiskAttachment r) :=
  ⟨fun t => cell r (boundaryFamilyInclusion J E) ⟨j, radialDiskPoint t x⟩,
    (cell_continuous r _).comp (continuous_sigmaMk.comp (radialDiskPoint_continuous x))⟩

def radialFamily (r : BoundaryFamily J E → X) : DiskAttachment r → C(I, DiskAttachment r)
  | Sum.inl x => ContinuousMap.const I (old r (boundaryFamilyInclusion J E) x)
  | Sum.inr d => radialDiskPath r d.val.1 d.val.2

theorem radialFamily_cell (r : BoundaryFamily J E → X) d :
    radialFamily r (cell r (boundaryFamilyInclusion J E) d) = radialDiskPath r d.1 d.2 := by
  by_cases hd : d ∈ Set.range (boundaryFamilyInclusion J E)
  · obtain ⟨a, rfl⟩ := hd
    rw [cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective]
    apply ContinuousMap.ext
    intro t
    change old r (boundaryFamilyInclusion J E) (r a) =
      cell r (boundaryFamilyInclusion J E) ⟨a.1, radialDiskPoint t (unitBoundaryInclusion E a.2)⟩
    rw [radialDiskPoint_boundary]
    exact (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective a).symm
  · rw [cell_of_not_mem r _ d hd]
    rfl

theorem radialDiskPath_continuous_positive (r : BoundaryFamily J E → X) j :
    Continuous fun x : {x : ClosedUnitBall E // 0 < ‖x.val‖} => radialDiskPath r j x.val := by
  let F : C({x : ClosedUnitBall E // 0 < ‖x.val‖} × I, DiskAttachment r) :=
    ⟨fun z => cell r (boundaryFamilyInclusion J E) ⟨j, radialDiskPoint z.2 z.1.val⟩,
      (cell_continuous r _).comp (continuous_sigmaMk.comp radialDiskPoint_continuous_positive)⟩
  exact F.curry.continuous

theorem radialFamily_continuousOn (r : BoundaryFamily J E → X) (hr : Continuous r) :
    ContinuousOn (radialFamily r) (puncturedAttachment r) := by
  have hq : IsQuotientMap (quotientMap r (boundaryFamilyInclusion J E)) :=
    ⟨⟨rfl⟩, quotientMap_surjective r _⟩
  apply (hq.continuousOn_isOpen_iff (puncturedAttachment_isOpen r hr)).mpr
  apply continuousOn_of_forall_continuousAt
  rintro (x | d) hz
  · apply IsOpenEmbedding.inl.continuousAt_iff.mp
    let F : C(X × I, DiskAttachment r) :=
      ⟨fun z => old r (boundaryFamilyInclusion J E) z.1, (old_continuous r _).comp continuous_fst⟩
    exact F.curry.continuous.continuousAt
  · apply IsOpenEmbedding.inr.continuousAt_iff.mp
    have he : radialFamily r ∘ cell r (boundaryFamilyInclusion J E) =
        fun d : DiskFamily J E => radialDiskPath r d.1 d.2 :=
      funext (radialFamily_cell r)
    erw [he]
    rcases d with ⟨j, x⟩
    apply IsOpenEmbedding.sigmaMk.continuousAt_iff.mp
    change ContinuousAt (fun x : ClosedUnitBall E => radialDiskPath r j x) x
    have hx :=
      ((cell_mem_oldCollar r 0 le_rfl zero_lt_one Set.univ j x).mp hz).choose
    have ho : IsOpen {x : ClosedUnitBall E | 0 < ‖x.val‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
    have hh : ContinuousAt
        (fun z : {x : ClosedUnitBall E // 0 < ‖x.val‖} => radialDiskPath r j z.val)
        ⟨x, hx⟩ := (radialDiskPath_continuous_positive r j).continuousAt
    exact (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).mp hh

/-- The radial homotopy lands in the actual attachment and fixes every
old point at every time. This is the part needed to cellularize paths. -/
def radialCoreHomotopy (r : BoundaryFamily J E → X) hr :
    ContinuousMap.Homotopy
      ⟨Subtype.val, continuous_subtype_val⟩
      ⟨fun z => old r (boundaryFamilyInclusion J E) (radialCoreBack r z),
        (old_continuous r _).comp (radialCoreBack_continuous r hr)⟩ := by
  let F : C(puncturedAttachment r, C(I, DiskAttachment r)) :=
    ⟨fun z => radialFamily r z.val, (radialFamily_continuousOn r hr).restrict⟩
  refine {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := ?_
    map_one_left := ?_ }
  · rintro ⟨x | d, hz⟩
    · rfl
    · change cell r (boundaryFamilyInclusion J E) ⟨d.val.1, radialDiskPoint 0 d.val.2⟩ = Sum.inr d
      rw [radialDiskPoint_zero]
      exact cell_of_not_mem r _ d.val d.property
  · rintro ⟨x | d, hz⟩
    · rfl
    · change cell r (boundaryFamilyInclusion J E) ⟨d.val.1, radialDiskPoint 1 d.val.2⟩ = _
      rw [radialDiskPoint_one]
      exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
        ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, Classical.choose hz⟩⟩

theorem radialCoreHomotopy_old r hr
    t (x : X) :
    radialCoreHomotopy r hr (t, ⟨old r (boundaryFamilyInclusion J E) x, trivial⟩) =
      old r (boundaryFamilyInclusion J E) x := rfl

theorem radialDiskPoint_positive t (x : ClosedUnitBall E)
    (hx : 0 < ‖x.val‖) : 0 < ‖(radialDiskPoint t x).val‖ := by
  have hs : 0 < (1 - t) + t / ‖x.val‖ := by
    by_cases ht : t < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
        (div_nonneg t.property.1 hx.le)
    · have ht' := le_antisymm t.property.2 (le_of_not_gt ht)
      rw [ht']
      positivity
  erw [norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_pos hs hx

theorem radialDiskPoint_normalize t (x : ClosedUnitBall E)
    hx :
    annulusBoundary 0 le_rfl ⟨radialDiskPoint t x, radialDiskPoint_positive t x hx⟩ =
      annulusBoundary 0 le_rfl ⟨x, hx⟩ := by
  have hs : 0 < (1 - t) + t / ‖x.val‖ := by
    by_cases ht : t < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
        (div_nonneg t.property.1 hx.le)
    · have ht' := le_antisymm t.property.2 (le_of_not_gt ht)
      rw [ht']
      positivity
  apply Subtype.ext
  change ‖((1 - t) + t / ‖x.val‖) • x.val‖⁻¹ •
      (((1 - t) + t / ‖x.val‖) • x.val) = ‖x.val‖⁻¹ • x.val
  simp [norm_smul, Real.norm_of_nonneg hs.le, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), mul_one]

/-- Every radial ray remains over its same point of the old space. -/
theorem radialCoreHomotopy_mem_oldCollar (r : BoundaryFamily J E → X)
    hr t z U
    (hz : z.val ∈ oldCollar r 0 le_rfl U) :
    radialCoreHomotopy r hr (t, z) ∈ oldCollar r 0 le_rfl U := by
  rcases z with ⟨x | d, hzcore⟩
  · exact hz
  · obtain ⟨hx, hU⟩ := hz
    change cell r (boundaryFamilyInclusion J E)
      ⟨d.val.1, radialDiskPoint t d.val.2⟩ ∈ oldCollar r 0 le_rfl U
    grind [cell_mem_oldCollar, radialDiskPoint_normalize]

/-- A path between old points in a disk attachment of dimension at least
two is homotopic, fixing its endpoints, to an actual path in the old space. -/
theorem diskAttachment_path_into_old r (hr : Continuous r)
    (hdim : 1 < Module.rank ℝ E) (x y : X)
    p :
    ∃ q : Path x y, Path.Homotopic p (q.map (old_continuous r (boundaryFamilyInclusion J E))) := by
  obtain ⟨q, hq, hpq⟩ := diskAttachment_path_avoid_centers r hr hdim
    (x := old r (boundaryFamilyInclusion J E) x)
    (y := old r (boundaryFamilyInclusion J E) y) trivial trivial p
  let Q : Path (⟨old r (boundaryFamilyInclusion J E) x, trivial⟩ : puncturedAttachment r)
      ⟨old r (boundaryFamilyInclusion J E) y, trivial⟩ := {
    toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }
  let v := Q.map (radialCoreBack_continuous r hr)
  let H := radialCoreHomotopy r hr
  have hqv : Path.Homotopic q (v.map (old_continuous r (boundaryFamilyInclusion J E))) := by
    refine ⟨{
      toFun := fun ts => H (ts.1, Q ts.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (Q.continuous.comp continuous_snd))
      map_zero_left := fun s => H.map_zero_left (Q s)
      map_one_left := fun s => H.map_one_left (Q s)
      prop' := ?_ }⟩
    intro t s hs
    rcases hs with hs | hs
    · subst s
      change H (t, Q 0) = q 0
      rw [Q.source, q.source]
      exact radialCoreHomotopy_old r hr t x
    · have hs' := hs
      subst s
      change H (t, Q 1) = q 1
      rw [Q.target, q.target]
      exact radialCoreHomotopy_old r hr t y
  exact ⟨v, hpq.trans hqv⟩

theorem twoCellAttachment_path_into_old
    r (hr : Continuous r) (x y : X)
    p :
    ∃ q : Path x y, Path.Homotopic p
      (q.map (old_continuous r (boundaryFamilyInclusion J (Fin 2 → ℝ)))) := by
  apply diskAttachment_path_into_old r hr _ x y p
  rw [rank_fun']
  norm_num

end

variable {E V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace V]

/-! Each radial vertex star in an arbitrary disk attachment is genuinely
contractible. -/

def vertexStar (r : BoundaryFamily J E → V) v :=
  oldCollar r 0 le_rfl {v}

omit [TopologicalSpace V] in
theorem vertexStar_subset_core (r : BoundaryFamily J E → V) v :
    vertexStar r v ⊆ puncturedAttachment r := by
  rintro (x | d) hx
  · trivial
  · exact ⟨hx.choose, trivial⟩

def vertexStarPoint (r : BoundaryFamily J E → V) v : vertexStar r v :=
  ⟨old r (boundaryFamilyInclusion J E) v, rfl⟩

theorem vertexStar_isOpen [DiscreteTopology V] (r : BoundaryFamily J E → V)
    (hr : Continuous r) v : IsOpen (vertexStar r v) :=
  oldCollar_isOpen r hr 0 le_rfl zero_lt_one {v} (isOpen_discrete _)

/-- Restricting the actual radial homotopy gives an actual contraction,
rather than just a claim about the induced fundamental group. -/
def vertexStarContraction (r : BoundaryFamily J E → V) (hr : Continuous r) v :
    ContinuousMap.Homotopy (ContinuousMap.id (vertexStar r v))
      (ContinuousMap.const _ (vertexStarPoint r v)) := by
  let j : C(vertexStar r v, puncturedAttachment r) :=
    ⟨fun z => ⟨z.val, vertexStar_subset_core r v z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let H := radialCoreHomotopy r hr
  refine {
    toFun := fun tx => ⟨H (tx.1, j tx.2),
      radialCoreHomotopy_mem_oldCollar r hr tx.1 (j tx.2) {v} tx.2.property⟩
    continuous_toFun :=
      (H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }
  · aesop
  · intro z
    apply Subtype.ext
    change H (1, j z) = old r (boundaryFamilyInclusion J E) v
    refine (H.map_one_left (j z)).trans ?_
    have hz :=
      (radialCoreBack_mem_iff r (j z) {v}).mpr z.property
    simp_all

theorem vertexStar_contractible (r : BoundaryFamily J E → V) (hr : Continuous r) v :
    ContractibleSpace (vertexStar r v) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨vertexStarPoint r v, ⟨vertexStarContraction r hr v⟩⟩

theorem vertexStar_simplyConnected (r : BoundaryFamily J E → V) (hr : Continuous r) v :
    IsSimplyConnected (vertexStar r v) := by
  letI := vertexStar_contractible r hr v
  change SimplyConnectedSpace (vertexStar r v)
  infer_instance

end FiniteChains.RelativeAttachment

namespace FiniteChains.ClassicalCW

section

open Set Topology
open ClassicalSkeletonAttachment RelativeAttachment

/-! Actual paths and loops in the given two-dimensional CW complex can be
moved, relative to endpoints already in its one-skeleton, into that original
one-skeleton. -/

def OneSkeleton (K : Whitehead.TwoComplex) := SkeletonCarrier (Set.univ : Set K) 2

instance (K : Whitehead.TwoComplex) : TopologicalSpace (OneSkeleton K) :=
  inferInstanceAs (TopologicalSpace (SkeletonCarrier Set.univ 2))

theorem twoComplex_mem_skeleton_three (K : Whitehead.TwoComplex) x :
    x ∈ CWComplex.skeletonLT (Set.univ : Set K) 3 := by
  have hx : x ∈ ⋃ n, ⋃ j : RelCWComplex.cell Set.univ n,
      CWComplex.closedCell n j := by simp [CWComplex.union]
  obtain ⟨n, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
  have hn : n ≤ 2 := by
    by_contra h
    letI := K.dimension n (Nat.lt_of_not_ge h)
    exact isEmptyElim j
  exact CWComplex.skeletonLT_mono
    (show (n : ℕ∞) + 1 ≤ 3 by exact_mod_cast by omega)
    (CWComplex.closedCell_subset_skeletonLT n j hj)

/-- Every path between original one-skeleton points is homotopic to a
path entirely in that original one-skeleton, fixing both endpoints. -/
theorem path_into_oneSkeleton K (x y : OneSkeleton K)
    p :
    ∃ q : Path x y, Path.Homotopic p (q.map continuous_subtype_val) := by
  let P : Path (skeletonInclusion Set.univ 2 x)
      (skeletonInclusion Set.univ 2 y) := {
    toFun := fun t => ⟨p t, twoComplex_mem_skeleton_three K (p t)⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  let e := skeletonAsDiskAttachment (Set.univ : Set K) 2
  let r := skeletonAttachingMap (Set.univ : Set K) 2
  let P' := (P.map e.continuous).cast
    (skeletonAsDiskAttachment_inclusion Set.univ 2 x).symm
    (skeletonAsDiskAttachment_inclusion Set.univ 2 y).symm
  obtain ⟨q, hq⟩ := twoCellAttachment_path_into_old r r.continuous x y P'
  refine ⟨q, ?_⟩
  have h := hq.map (skeletonAttachmentOrigin Set.univ 2)
  have hleft : P'.map (skeletonAttachmentOrigin Set.univ 2).continuous = p := by
    apply Path.ext
    funext t
    change (skeletonAttachmentHomeomorph Set.univ 2
      ((skeletonAttachmentHomeomorph Set.univ 2).symm (P t))).val = p t
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hright : (q.map (old_continuous r
      (boundaryFamilyInclusion (RelCWComplex.cell Set.univ 2) (Fin 2 → ℝ)))).map
        (skeletonAttachmentOrigin Set.univ 2).continuous =
      q.map continuous_subtype_val := by
    apply Path.ext
    funext t
    rfl
  rwa [hleft, hright] at h

end

section

open Set Topology Metric
variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

/-! Actual paths from arbitrary points of an original classical CW complex
to its original vertices. -/

def vertexPoint (v : RelCWComplex.cell (Set.univ : Set X) 0) :=
  RelCWComplex.map 0 v ![]

/-- Any two points in a single characteristic closed disk are joined in
the actual image of that disk, including points on its attached boundary. -/
theorem closedCell_joined n (j : RelCWComplex.cell Set.univ n)
    {x y : X} (hx : x ∈ RelCWComplex.closedCell n j)
    (hy : y ∈ RelCWComplex.closedCell n j) :
    JoinedIn (RelCWComplex.closedCell n j) x y := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ((isPathConnected_closedBall zero_le_one).joinedIn a ha b hb).map_continuousOn
    (RelCWComplex.continuousOn n j)

theorem closedCell_joined_vertex n
    (j : RelCWComplex.cell Set.univ n) {x : X}
    (hx : x ∈ RelCWComplex.closedCell n j) :
    ∃ v : RelCWComplex.cell Set.univ 0, Joined x (vertexPoint v) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨j, ?_⟩
      have he : x = vertexPoint j := by
        simpa only [RelCWComplex.closedCell_zero_eq_singleton, Set.mem_singleton_iff,
          vertexPoint] using hx
      simpa only [he] using (Joined.refl (vertexPoint j))
    · have hnpos := Nat.pos_of_ne_zero hn
      letI : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
      let a : Fin n → ℝ := fun _ => 1
      have ha : a ∈ sphere 0 1 := by
        simp only [Metric.mem_sphere, dist_zero_right, a, pi_norm_const, norm_one]
      obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo' n j
      obtain ⟨m, hmn, k, _, hk⟩ := by
        simpa only [Set.mem_iUnion] using hI ha
      obtain ⟨v, hv⟩ := ih m hmn k hk
      refine ⟨v, ?_⟩
      have hp :=
        (closedCell_joined n j hx
          ⟨a, Metric.sphere_subset_closedBall ha, rfl⟩).joined
      exact hp.trans hv

/-- Every actual point has an actual continuous path to an original
zero-cell. The CW complex need not be finite or connected. -/
theorem point_joined_vertex x :
    ∃ v : RelCWComplex.cell (Set.univ : Set X) 0, Joined x (vertexPoint v) := by
  have hx : x ∈ ⋃ n, ⋃ j : RelCWComplex.cell Set.univ n,
      RelCWComplex.closedCell n j := by simp [CWComplex.union]
  obtain ⟨n, j, hx⟩ := by simpa only [Set.mem_iUnion] using hx
  exact closedCell_joined_vertex n j hx

def pointVertex (x : X) :=
  Classical.choose (point_joined_vertex x)

def pointVertexPath (x : X) :=
  (Classical.choose_spec (point_joined_vertex x)).somePath

end

open Set Topology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

/-! Compact subsets of an original classical Hausdorff CW complex meet only
finitely many original open cells. -/

/-- At most one selected point lies in each original open cell. -/
def CellSeparated S :=
  ∀ n (j : RelCWComplex.cell (Set.univ : Set X) n),
    (S ∩ RelCWComplex.openCell n j).Subsingleton

section

omit [T2Space X]

theorem CellSeparated.mono {S T : Set X} (hS : CellSeparated S) (hTS : T ⊆ S) :
    CellSeparated T := fun n j x hx y hy => hS n j ⟨hTS hx.1, hx.2⟩ ⟨hTS hy.1, hy.2⟩

theorem CellSeparated.finite_inter_closedCell {S : Set X} (hS : CellSeparated S)
    n (j : RelCWComplex.cell Set.univ n) :
    (S ∩ RelCWComplex.closedCell n j).Finite := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n j
  have hf : (⋃ m : Fin n, ⋃ k ∈ I m.val, S ∩ RelCWComplex.openCell m.val k).Finite := by
    apply Set.finite_iUnion
    intro m
    exact (I m.val).finite_toSet.biUnion fun k _ => (hS m.val k).finite
  have hfront : (S ∩ RelCWComplex.cellFrontier n j).Finite := by
    apply hf.subset
    intro x hx
    obtain ⟨m, hm, k, hk, hcell⟩ := by
      simpa only [Set.mem_iUnion] using hI hx.2
    exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩,
      Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hx.1, hcell⟩⟩⟩
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell, Set.inter_union_distrib_left]
  exact hfront.union (hS n j).finite

end

theorem CellSeparated.isClosed {S : Set X} (hS : CellSeparated S) : IsClosed S := by
  apply (CWComplex.closed Set.univ S (Set.subset_univ _)).mpr
  intro n j
  exact (hS.finite_inter_closedCell n j).isClosed

theorem CellSeparated.isDiscrete {S : Set X} (hS : CellSeparated S) : IsDiscrete S := by
  constructor
  apply discreteTopology_iff_forall_isClosed.mpr
  intro T
  have hT : CellSeparated (Subtype.val '' T) := hS.mono (by
    simp)
  have hc := hT.isClosed.preimage (continuous_subtype_val : Continuous (Subtype.val : S → X))
  simp_all

theorem CellSeparated.finite_of_subset_compact {S K : Set X} (hS : CellSeparated S)
    (hK : IsCompact K) (hSK : S ⊆ K) : S.Finite :=
  (hK.of_isClosed_subset hS.isClosed hSK).finite hS.isDiscrete

def touchedCells (K : Set X) : Set (Σ n, RelCWComplex.cell (Set.univ : Set X) n) :=
  {c | (K ∩ RelCWComplex.openCell c.1 c.2).Nonempty}

/-- Compactness plus the actual CW weak topology rules out meeting
infinitely many different open cells. -/
theorem IsCompact.finite_touchedCells {K : Set X} (hK : IsCompact K) :
    (touchedCells K).Finite := by
  let p : touchedCells K → X := fun c => Classical.choose c.property
  have hp (c : touchedCells K) :=
    Classical.choose_spec c.property
  have heq {n m : ℕ} {i : RelCWComplex.cell Set.univ n}
      {j : RelCWComplex.cell Set.univ m} {x : X}
      (hi : x ∈ RelCWComplex.openCell n i) (hj : x ∈ RelCWComplex.openCell m j) :
      (⟨n, i⟩ : Σ n, RelCWComplex.cell (Set.univ : Set X) n) = ⟨m, j⟩ := by
    apply RelCWComplex.eq_of_not_disjoint_openCell
    intro hd
    exact Set.disjoint_left.mp hd hi hj
  have hinj : Function.Injective p := by
    intro c d h <;> grind
  have hs : CellSeparated (Set.range p) := by
    intro n j x hx y hy <;> grind
  have hpK : Set.range p ⊆ K := by
    grind
  have hf := hs.finite_of_subset_compact hK hpK
  letI := (Set.finite_range_iff hinj).mp hf
  exact Set.toFinite _

/-- A compact subset of a lower skeleton has genuine finite support by
cells of strictly lower dimension. -/
theorem IsCompact.finite_lower_support {K : Set X} (hK : IsCompact K) (d : ℕ)
    (hKd : K ⊆ CWComplex.skeletonLT (Set.univ : Set X) d) :
    ∃ I : ∀ m, Finset (RelCWComplex.cell Set.univ m),
      K ⊆ ⋃ (m < d) (j ∈ I m), RelCWComplex.closedCell m j := by
  have hT := IsCompact.finite_touchedCells hK
  have hI m : ((Sigma.mk m) ⁻¹' touchedCells K).Finite :=
    Set.Finite.preimage (by intro i _ j _ h; cases h; rfl) hT
  let I := fun m => (hI m).toFinset
  refine ⟨I, ?_⟩
  intro x hx
  have hxall : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell Set.univ m,
      RelCWComplex.openCell m j := by rw [CWComplex.iUnion_openCell_eq_complex]; trivial
  obtain ⟨m, j, hj⟩ := by simpa only [Set.mem_iUnion] using hxall
  have hmd : m < d := by
    by_contra h
    have hdm : (d : ℕ∞) ≤ m := by exact_mod_cast Nat.le_of_not_gt h
    exact Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell hdm) (hKd hx) hj
  simp only [Set.mem_iUnion]
  refine ⟨m, hmd, j, ?_, RelCWComplex.openCell_subset_closedCell m j hj⟩
  exact (Set.Finite.mem_toFinset (hI m)).mpr ⟨x, hx, hj⟩

end FiniteChains.ClassicalCW

namespace FiniteChains.ClosedEmbeddingCW

open Set Topology Metric
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
  [CWComplex (Set.univ : Set X)] (f : X → Y) (hf : IsClosedEmbedding f)

/-! Transport an existing classical CW structure onto its actual closed
embedded image. -/

def basePartial :=
  hf.injective.injOn.toPartialEquiv f Set.univ

def imageCharacteristic n j :=
  (RelCWComplex.map (C := (Set.univ : Set X)) n j).trans (basePartial f hf)

theorem imageCharacteristic_image n
    j S :
    imageCharacteristic f hf n j '' S =
      f '' (RelCWComplex.map n j '' S) := by
  aesop

theorem imageCharacteristic_source n
    j :
    (imageCharacteristic f hf n j).source = ball 0 1 := by
  rw [imageCharacteristic, PartialEquiv.trans_source]
  change (RelCWComplex.map n j).source ∩
    (RelCWComplex.map n j) ⁻¹' Set.univ = _
  simp [RelCWComplex.source_eq]

theorem imageCharacteristic_continuousOn n
    j :
    ContinuousOn (imageCharacteristic f hf n j) (closedBall 0 1) :=
  hf.continuous.comp_continuousOn (RelCWComplex.continuousOn n j)

theorem imageCharacteristic_continuousOn_symm n
    j :
    ContinuousOn (imageCharacteristic f hf n j).symm
      (imageCharacteristic f hf n j).target := by
  rw [imageCharacteristic, PartialEquiv.trans_target'']
  change ContinuousOn
    ((RelCWComplex.map n j).symm ∘ (basePartial f hf).symm)
    (f '' (Set.univ ∩ (RelCWComplex.map n j).target))
  rw [Set.univ_inter]
  apply hf.isEmbedding.isInducing.continuousOn_image_iff.mpr
  have he : ((RelCWComplex.map n j).symm ∘
      (basePartial f hf).symm) ∘ f =
      (RelCWComplex.map n j).symm := by
    funext x
    exact congrArg (RelCWComplex.map n j).symm
      ((basePartial f hf).left_inv (show x ∈ (basePartial f hf).source from trivial))
  rw [he]
  exact RelCWComplex.continuousOn_symm n j

end FiniteChains.ClosedEmbeddingCW

namespace FiniteChains.RelativeAttachment

section

open Set Topology Metric
variable {X J : Type} [TopologicalSpace X] [Nonempty X] [CWComplex (Set.univ : Set X)] (n : ℕ)
  (r : BoundaryFamily J (Fin n → ℝ) → X) (hr : Continuous r) (x₀ : X)

/-! The classical CW structure on an actual disk attachment. -/

/-- The precise cellular condition on the attaching maps. -/
def FiniteLowerBoundary := ∀ j : J,
  ∃ I : ∀ m, Finset (RelCWComplex.cell Set.univ m),
    ∀ a : UnitBoundary (Fin n → ℝ),
      r ⟨j, a⟩ ∈ ⋃ (m < n) (k ∈ I m), RelCWComplex.closedCell m k

abbrev AttachmentCell m :=
  RelCWComplex.cell (Set.univ : Set X) m ⊕ {_j : J // m = n}

def attachmentCharacteristic m : AttachmentCell (X := X) (J := J) n m →
    PartialEquiv (Fin m → ℝ) (DiskAttachment r)
  | Sum.inl j => ClosedEmbeddingCW.imageCharacteristic
      (old r (boundaryFamilyInclusion J (Fin n → ℝ)))
      (old_isClosedEmbedding r _ hr (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))) m j
  | Sum.inr ⟨j, h⟩ => by
      subst m
      exact diskCharacteristic r x₀ j

@[simp] theorem attachmentCharacteristic_new j :
    attachmentCharacteristic n r hr x₀ n (Sum.inr ⟨j, rfl⟩) =
      diskCharacteristic r x₀ j := rfl

theorem attachmentCharacteristic_old_image m
    j S :
    attachmentCharacteristic n r hr x₀ m (Sum.inl j) '' S =
      old r (boundaryFamilyInclusion J (Fin n → ℝ)) '' (RelCWComplex.map m j '' S) :=
  ClosedEmbeddingCW.imageCharacteristic_image _ _ m j S

theorem attachmentCharacteristic_source m
    j :
    (attachmentCharacteristic n r hr x₀ m j).source = ball 0 1 := by
  rcases j with j | ⟨j, h⟩
  · exact ClosedEmbeddingCW.imageCharacteristic_source _ _ m j
  · subst m
    exact diskCharacteristic_source r x₀ j

theorem attachmentCharacteristic_continuousOn m
    j :
    ContinuousOn (attachmentCharacteristic n r hr x₀ m j) (closedBall 0 1) := by
  rcases j with j | ⟨j, h⟩
  · exact ClosedEmbeddingCW.imageCharacteristic_continuousOn _ _ m j
  · subst m
    exact diskCharacteristic_continuousOn r x₀ j

theorem attachmentCharacteristic_continuousOn_symm m
    j :
    ContinuousOn (attachmentCharacteristic n r hr x₀ m j).symm
      (attachmentCharacteristic n r hr x₀ m j).target := by
  rcases j with j | ⟨j, h⟩
  · exact ClosedEmbeddingCW.imageCharacteristic_continuousOn_symm _ _ m j
  · subst m
    exact diskCharacteristic_continuousOn_symm r x₀ j

theorem attachmentCharacteristic_pairwiseDisjoint :
    (Set.univ : Set (Σ m, AttachmentCell (X := X) (J := J) n m)).PairwiseDisjoint
      fun mj => attachmentCharacteristic n r hr x₀ mj.1 mj.2 '' ball 0 1 := by
  rintro ⟨m, i⟩ _ ⟨k, j⟩ _ hne
  change Disjoint (attachmentCharacteristic n r hr x₀ m i '' ball 0 1)
    (attachmentCharacteristic n r hr x₀ k j '' ball 0 1)
  rcases i with i | ⟨i, hi⟩ <;> rcases j with j | ⟨j, hj⟩
  · rw [attachmentCharacteristic_old_image, attachmentCharacteristic_old_image]
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have he' := old_injective r (boundaryFamilyInclusion J (Fin n → ℝ)) he
    subst b
    apply Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne ?_) ha hb
    intro h
    apply hne
    exact congrArg (fun z : Σ m, RelCWComplex.cell Set.univ m =>
      (⟨z.1, Sum.inl z.2⟩ : Σ m, AttachmentCell (X := X) (J := J) n m)) h
  · subst k
    rw [attachmentCharacteristic_new, attachmentCharacteristic_old_image]
    apply (diskCharacteristic_disjoint_old r x₀ j).symm.mono_left
    exact Set.image_subset_range ..
  · subst m
    rw [attachmentCharacteristic_new, attachmentCharacteristic_old_image]
    apply (diskCharacteristic_disjoint_old r x₀ i).mono_right
    exact Set.image_subset_range ..
  · subst m
    subst k
    rw [attachmentCharacteristic_new, attachmentCharacteristic_new]
    apply diskCharacteristic_disjoint r x₀
    intro h
    subst j
    exact hne rfl

theorem attachmentCharacteristic_mapsTo (hb : FiniteLowerBoundary n r)
    m j :
    ∃ I : ∀ k, Finset (AttachmentCell n k),
      MapsTo (attachmentCharacteristic n r hr x₀ m j) (sphere 0 1)
        (⋃ (k < m) (i ∈ I k), attachmentCharacteristic n r hr x₀ k i '' closedBall 0 1) := by
  rcases j with j | ⟨j, hm⟩
  · obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo' m j
    refine ⟨fun k => (I k).image Sum.inl, ?_⟩
    intro x hx
    obtain ⟨k, hk, i, hi, hx'⟩ := by
      simpa only [Set.mem_iUnion] using hI hx
    simp only [Set.mem_iUnion]
    refine ⟨k, hk, Sum.inl i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [attachmentCharacteristic_old_image]
    exact ⟨RelCWComplex.map m j x, hx', rfl⟩
  · subst m
    obtain ⟨I, hI⟩ := hb j
    refine ⟨fun k => (I k).image Sum.inl, ?_⟩
    intro x hx
    have hx' : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    rw [attachmentCharacteristic_new, diskCharacteristic_boundary r x₀ j x hx']
    obtain ⟨k, hk, i, hi, ha⟩ := by
      simpa only [Set.mem_iUnion] using hI ⟨x, hx'⟩
    simp only [Set.mem_iUnion]
    refine ⟨k, hk, Sum.inl i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [attachmentCharacteristic_old_image]
    exact ⟨r ⟨j, ⟨x, hx'⟩⟩, ha, rfl⟩

variable [T2Space X]

/-- The inherited old cells and the genuinely attached disks form a
classical CW complex on the entire attachment space. -/
def attachmentCW (hb : FiniteLowerBoundary n r) : CWComplex (Set.univ : Set (DiskAttachment r)) where
  cell := AttachmentCell n
  map := attachmentCharacteristic n r hr x₀
  source_eq := attachmentCharacteristic_source n r hr x₀
  continuousOn := attachmentCharacteristic_continuousOn n r hr x₀
  continuousOn_symm := attachmentCharacteristic_continuousOn_symm n r hr x₀
  pairwiseDisjoint' := attachmentCharacteristic_pairwiseDisjoint n r hr x₀
  mapsTo' := attachmentCharacteristic_mapsTo n r hr x₀ hb
  closed' := by
    intro S _ hS
    apply diskAttachment_isClosed r S
    · apply (CWComplex.closed Set.univ _ (Set.subset_univ _)).mpr
      intro m j
      have hs := (hS m (Sum.inl j)).preimage (old_continuous r (boundaryFamilyInclusion J (Fin n → ℝ)))
      rw [attachmentCharacteristic_old_image] at hs
      simpa only [Set.preimage_inter, Set.preimage_image_eq _ (old_injective r _), RelCWComplex.closedCell] using hs
    · intro j
      have hs := (hS n (Sum.inr ⟨j, rfl⟩)).preimage
        (f := fun x : ClosedUnitBall (Fin n → ℝ) =>
          cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨j, x⟩)
        ((cell_continuous r (boundaryFamilyInclusion J (Fin n → ℝ))).comp continuous_sigmaMk)
      rw [attachmentCharacteristic_new, diskCharacteristic_closedCell] at hs
      have he : (fun x : ClosedUnitBall (Fin n → ℝ) =>
          cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨j, x⟩) ⁻¹'
          (S ∩ Set.range fun x : ClosedUnitBall (Fin n → ℝ) =>
            cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨j, x⟩) =
          (fun x : ClosedUnitBall (Fin n → ℝ) =>
            cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨j, x⟩) ⁻¹' S := by
        ext x
        exact and_iff_left ⟨x, rfl⟩
      rwa [he] at hs
  union' := by
    apply Set.eq_univ_of_forall
    rintro (x | d)
    · have hx : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell Set.univ m,
          RelCWComplex.closedCell m j := by rw [CWComplex.union]; trivial
      obtain ⟨m, j, hx⟩ := by simpa only [Set.mem_iUnion] using hx
      apply Set.mem_iUnion.mpr
      refine ⟨m, Set.mem_iUnion.mpr ⟨Sum.inl j, ?_⟩⟩
      rw [attachmentCharacteristic_old_image]
      exact ⟨x, hx, rfl⟩
    · apply Set.mem_iUnion.mpr
      refine ⟨n, Set.mem_iUnion.mpr ⟨Sum.inr ⟨d.val.1, rfl⟩, ?_⟩⟩
      rw [attachmentCharacteristic_new, diskCharacteristic_closedCell]
      exact ⟨d.val.2, cell_of_not_mem r _ d.val d.property⟩

variable (hb : FiniteLowerBoundary n r)

/-- The original space is a literal closed subcomplex, with precisely the
original cell summand in every dimension. -/
def attachmentOldSubcomplex :
    letI := attachmentCW n r hr x₀ hb
    CWComplex.Subcomplex (Set.univ : Set (DiskAttachment r)) := by
  letI := attachmentCW n r hr x₀ hb
  refine {
    carrier := Set.range (old r (boundaryFamilyInclusion J (Fin n → ℝ)))
    I := fun m => Set.range Sum.inl
    closed' := (old_isClosedEmbedding r _ hr
      (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))).isClosed_range
    union' := ?_ }
  rw [Set.empty_union]
  ext z
  constructor
  · intro hz
    obtain ⟨m, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j', hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := j'.property
    have hj' := hj.symm
    rw [hj'] at hz
    change z ∈ attachmentCharacteristic n r hr x₀ m (Sum.inl j) '' ball 0 1 at hz
    rw [attachmentCharacteristic_old_image] at hz
    obtain ⟨y, _, rfl⟩ := hz
    exact ⟨y, rfl⟩
  · rintro ⟨x, rfl⟩
    have hx : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell Set.univ m,
        RelCWComplex.openCell m j := by rw [CWComplex.iUnion_openCell_eq_complex]; trivial
    obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨m, Set.mem_iUnion.mpr ⟨⟨Sum.inl j, ⟨j, rfl⟩⟩, ?_⟩⟩
    change old r _ x ∈ attachmentCharacteristic n r hr x₀ m (Sum.inl j) '' ball 0 1
    rw [attachmentCharacteristic_old_image]
    exact ⟨x, hx, rfl⟩

def attachmentOldCellEquiv m :
    RelCWComplex.cell (Set.univ : Set X) m ≃
      {j : AttachmentCell (X := X) (J := J) n m // j ∈ Set.range Sum.inl} where
  toFun j := ⟨Sum.inl j, ⟨j, rfl⟩⟩
  invFun := by
    aesop
  left_inv _ := rfl
  right_inv j := by
    aesop

theorem attachment_old_openCell m j :
    letI := attachmentCW n r hr x₀ hb
    old r (boundaryFamilyInclusion J (Fin n → ℝ)) '' CWComplex.openCell m j =
      CWComplex.openCell (C := (Set.univ : Set (DiskAttachment r))) m
        (attachmentOldCellEquiv n m j).val :=
  (attachmentCharacteristic_old_image n r hr x₀ m j (ball 0 1)).symm

end

open scoped Topology
open Set Topology Metric

/-! Disk attachments as the actual two-complexes of the challenge. The
old space is a closed subcomplex retaining precisely its original cells.
Finiteness is asserted only when both the old cells and new labels are finite. -/

theorem closedUnitBall_connectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ConnectedSpace (ClosedUnitBall E) := by
  apply isConnected_iff_connectedSpace.mp
  convert isConnected_closedBall (x := (0 : E)) zero_le_one using 1
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right]
  rfl

/-- Every new disk meets the old connected space along its nonempty
boundary. This holds for arbitrary, possibly infinite families of disks. -/
theorem diskAttachment_connectedSpace {X J E : Type}
    [TopologicalSpace X] [ConnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : BoundaryFamily J E → X) (a : UnitBoundary E) :
    ConnectedSpace (DiskAttachment r) := by
  letI := closedUnitBall_connectedSpace (E := E)
  let x₀ : X := Classical.choice inferInstance
  let o := old r (boundaryFamilyInclusion J E)
  have ho : Set.range o ⊆ connectedComponent (o x₀) :=
    (isConnected_range (old_continuous r _)).subset_connectedComponent ⟨x₀, rfl⟩
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨o x₀, Set.eq_univ_of_forall ?_⟩
  rintro (x | d)
  · exact ho ⟨x, rfl⟩
  · let f :=
      fun v => cell r (boundaryFamilyInclusion J E) ⟨d.val.1, v⟩
    have hf : Continuous f := (cell_continuous r _).comp continuous_sigmaMk
    have hb :=
      cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
        ⟨d.val.1, a⟩
    have hc :=
      (isConnected_range hf).subset_connectedComponent
        ⟨unitBoundaryInclusion E a, hb⟩
        ⟨d.val.2, cell_of_not_mem r _ d.val d.property⟩
    rw [connectedComponent_eq (ho ⟨r ⟨d.val.1, a⟩, rfl⟩)]
    exact hc

/-- A distinguished boundary point for every positive-dimensional disk,
using the same sup norm as the original classical CW characteristic maps. -/
def positiveDiskBoundaryPoint n (hn : 0 < n) : UnitBoundary (Fin n → ℝ) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun _ => 1, by simp [pi_norm_const]⟩

variable {X J : Type} [TopologicalSpace X] [T2Space X] [Nonempty X] [CWComplex (Set.univ : Set X)] in
/-- Count all old cells once and all new cells once. In particular there
is no finiteness assumption on the dimension index itself. -/
def attachmentTotalCellEquiv n :
    (Σ m, AttachmentCell (X := X) (J := J) n m) ≃
      (Σ m, RelCWComplex.cell (Set.univ : Set X) m) ⊕ J where
  toFun
    | ⟨m, Sum.inl j⟩ => Sum.inl ⟨m, j⟩
    | ⟨_, Sum.inr j⟩ => Sum.inr j.val
  invFun
    | Sum.inl ⟨m, j⟩ => ⟨m, Sum.inl j⟩
    | Sum.inr j => ⟨n, Sum.inr ⟨j, rfl⟩⟩
  left_inv := by
    rintro ⟨m, j | ⟨j, h⟩⟩
    · rfl
    · subst m
      rfl
  right_inv := by rintro (⟨m, j⟩ | j) <;> rfl

end FiniteChains.RelativeAttachment

namespace Whitehead

open scoped Topology
open Set Topology Metric
open FiniteChains.RelativeAttachment
variable (K : TwoComplex) {J : Type} (n : ℕ) (hn : 0 < n) (hn₂ : n ≤ 2)
  (r : C(BoundaryFamily J (Fin n → ℝ), K)) (x₀ : K) (hb : FiniteLowerBoundary n r)

/-- The extension is built directly on the original space, retaining its
old cells and adding only the specified one- or two-dimensional disks. -/
def diskAttachmentTwoComplex : TwoComplex where
  space := DiskAttachment r
  topology := inferInstance
  hausdorff := diskAttachment_t2Space r r.continuous
  cw := attachmentCW n r r.continuous x₀ hb
  connected := diskAttachment_connectedSpace r (positiveDiskBoundaryPoint n hn)
  dimension m hm := ⟨by
    intro j
    change AttachmentCell n m at j
    rcases j with j | ⟨j, h⟩
    · exact (K.dimension m hm).false j
    · omega⟩

def diskAttachmentOldSubcomplex :
    CWComplex.Subcomplex (Set.univ : Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)) :=
  attachmentOldSubcomplex n r r.continuous x₀ hb

theorem diskAttachment_finiteCells (hK : FiniteCells K) [Finite J] :
    FiniteCells (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb) := by
  letI : Finite (Σ m, RelCWComplex.cell (Set.univ : Set K) m) := hK
  exact Finite.of_injective (attachmentTotalCellEquiv n) (attachmentTotalCellEquiv n).injective

/-- A nonempty attached family makes the old subcomplex proper. The
witness is the center of any added disk. -/
theorem diskAttachment_old_ne_univ [Nonempty J] :
    (diskAttachmentOldSubcomplex K n hn hn₂ r x₀ hb :
      Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)) ≠ Set.univ := by
  let j : J := Classical.choice inferInstance
  let d := interiorDiskPoint (E := Fin n → ℝ) j ⟨0, by simp⟩
  intro h
  have hd : fresh r (boundaryFamilyInclusion J (Fin n → ℝ)) d ∈
      (diskAttachmentOldSubcomplex K n hn hn₂ r x₀ hb :
        Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)) := by
    simp_all
  obtain ⟨x, hx⟩ := hd
  exact Sum.inl_ne_inr hx

end Whitehead

namespace FiniteChains.RelativeAttachment

section

open scoped unitInterval
open Set Topology

/-! Cellularization of the endpoints of any family of new one-cells in the
literal original CW complex. -/

theorem oneBoundary_finiteSet :
    ({x : Fin 1 → ℝ | ‖x‖ = 1}).Finite := by
  apply ((Set.finite_singleton fun _ : Fin 1 => -1).insert
    fun _ : Fin 1 => 1).subset
  intro x hx
  have he : x = fun _ : Fin 1 => x 0 := by
    funext i
    exact congrArg x (Subsingleton.elim i 0)
  have hx' : |x 0| = 1 := by
    calc
      |x 0| = ‖fun _ : Fin 1 => x 0‖ := by rw [pi_norm_const, Real.norm_eq_abs]
      _ = ‖x‖ := congrArg norm he.symm
      _ = 1 := hx
  grind

instance oneBoundary_finite : Finite (UnitBoundary (Fin 1 → ℝ)) :=
  oneBoundary_finiteSet.to_subtype

instance oneBoundary_discrete : DiscreteTopology (UnitBoundary (Fin 1 → ℝ)) := inferInstance

variable {X J : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

/-- The new one-cell endpoints are chosen among original zero-cells. -/
def vertexBoundaryMap (r : BoundaryFamily J (Fin 1 → ℝ) → X) :
    C(BoundaryFamily J (Fin 1 → ℝ), X) :=
  ⟨fun a => ClassicalCW.vertexPoint (ClassicalCW.pointVertex (r a)), continuous_of_discreteTopology⟩

/-- Arbitrarily many endpoints move simultaneously. Their disjoint domain
is discrete, so the chosen vertex paths give a continuous homotopy. -/
def vertexBoundaryHomotopy (r : C(BoundaryFamily J (Fin 1 → ℝ), X)) :
    ContinuousMap.Homotopy r (vertexBoundaryMap r) := by
  let F : C(BoundaryFamily J (Fin 1 → ℝ), C(I, X)) :=
    ⟨fun a => (ClassicalCW.pointVertexPath (r a)).toContinuousMap,
      continuous_of_discreteTopology⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (ClassicalCW.pointVertexPath (r a)).source
    map_one_left := fun a => (ClassicalCW.pointVertexPath (r a)).target }

theorem vertexBoundaryMap_finiteLowerBoundary
    (r : BoundaryFamily J (Fin 1 → ℝ) → X) :
    FiniteLowerBoundary 1 (vertexBoundaryMap r) := by
  letI := Fintype.ofFinite (UnitBoundary (Fin 1 → ℝ))
  intro j
  let V :=
    Finset.univ.image fun a : UnitBoundary (Fin 1 → ℝ) => ClassicalCW.pointVertex (r ⟨j, a⟩)
  let cells : ∀ m, Finset (RelCWComplex.cell (Set.univ : Set X) m)
    | 0 => V
    | _ + 1 => ∅
  refine ⟨cells, ?_⟩
  intro a
  simp only [Set.mem_iUnion]
  refine ⟨0, Nat.zero_lt_one, ClassicalCW.pointVertex (r ⟨j, a⟩), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  · rw [RelCWComplex.closedCell_zero_eq_singleton]
    rfl

end

open scoped Topology unitInterval
variable {X : Type} [TopologicalSpace X]

/-! Move both endpoints of a path along prescribed paths, extending the
motion continuously over the whole interval by the actual disk HEP. -/

structure IntervalEndpointExtension (f : C(I, X)) {x₀ x₁ : X}
    (p₀ : Path (f 0) x₀) (p₁ : Path (f 1) x₁) where
  map : C(I × I, X)
  zero : ∀ t, map (0, t) = f t
  side_zero : ∀ τ, map (τ, 0) = p₀ τ
  side_one : ∀ τ, map (τ, 1) = p₁ τ

def intervalEndpointExtension f {x₀ x₁ : X}
    (p₀ : Path (f 0) x₀) (p₁ : Path (f 1) x₁) :
    IntervalEndpointExtension f p₀ p₁ := by
  let e := oneBallIntervalHomeomorph
  let P : C(UnitBoundary (Fin 1 → ℝ), C(I, X)) :=
    ⟨fun a => if a.val 0 = -1 then p₀.toContinuousMap else p₁.toContinuousMap,
      continuous_of_discreteTopology⟩
  have hP₀ : P (oneBoundaryPoint false) = p₀.toContinuousMap := by
    simp [P, oneBoundaryPoint]
  have hP₁ : P (oneBoundaryPoint true) = p₁.toContinuousMap := by
    norm_num [P, oneBoundaryPoint]
  let H :=
    P.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  let F := f.comp e.toContinuousMap
  have h₀ : ∀ a, H (0, a) = F (unitBoundaryInclusion _ a) := by
    intro a
    change P a 0 = f (oneBallIntervalHomeomorph (unitBoundaryInclusion _ a))
    rcases oneBoundary_eq a with rfl | rfl
    · rw [hP₀, oneBallIntervalHomeomorph_boundary]
      exact p₀.source
    · rw [hP₁, oneBallIntervalHomeomorph_boundary]
      exact p₁.source
  let G := ballHomotopyExtension F H h₀
  have he b : e.symm (boolEndpoint b) =
      unitBoundaryInclusion _ (oneBoundaryPoint b) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (oneBallIntervalHomeomorph_boundary b).symm
  refine {
    map := G.comp ⟨fun z => (z.1, e.symm z.2),
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
    zero := ?_
    side_zero := ?_
    side_one := ?_ }
  · intro t
    change G (0, e.symm t) = f t
    rw [ballHomotopyExtension_zero]
    exact congrArg f (e.apply_symm_apply t)
  · intro τ
    change G (τ, e.symm (boolEndpoint false)) = p₀ τ
    rw [he, ballHomotopyExtension_boundary]
    change P (oneBoundaryPoint false) τ = p₀ τ
    rw [hP₀]
    rfl
  · intro τ
    change G (τ, e.symm (boolEndpoint true)) = p₁ τ
    rw [he, ballHomotopyExtension_boundary]
    change P (oneBoundaryPoint true) τ = p₁ τ
    rw [hP₁]
    rfl

end FiniteChains.RelativeAttachment

namespace FiniteChains.ClassicalCW

open scoped Topology unitInterval
open Topology
open RelativeAttachment

/-! Cellular representatives for actual attaching circle maps, including
maps whose chosen starting point is not in the one-skeleton. Four endpoint
motions are extended over the sides, then genuine path cellularization
and corner-compatible homotopy pasting finish the construction. -/

def pointVertexInOneSkeleton (K : Whitehead.TwoComplex) (x : K) : OneSkeleton K :=
  ⟨vertexPoint (pointVertex x), by
    apply CWComplex.skeletonLT_mono
      (show 0 + 1 ≤ 2 by norm_num)
    apply CWComplex.closedCell_subset_skeletonLT 0 (pointVertex x)
    rw [RelCWComplex.closedCell_zero_eq_singleton]
    rfl⟩

/-- Any continuous square-boundary map can be moved into the original
one-skeleton, without any initial condition on its corner values. -/
theorem squareBoundary_into_oneSkeleton (K : Whitehead.TwoComplex)
    (r : C(SquareBoundary, K)) :
    ∃ q : C(SquareBoundary, OneSkeleton K),
      r.Homotopic ((⟨Subtype.val, continuous_subtype_val⟩ : C(OneSkeleton K, K)).comp q) := by
  let v := fun z => pointVertexInOneSkeleton K (r z)
  let p z := pointVertexPath (r z)
  let E s := intervalEndpointExtension (r.comp (squareSideMap s))
    (p (squareSideMap s 0)) (p (squareSideMap s 1))
  have hE : ∀ s τ t, t = 0 ∨ t = 1 →
      (E s).map (τ, t) = p (squareSideMap s t) τ := by
    intro s τ t ht
    rcases ht with rfl | rfl
    · exact (E s).side_zero τ
    · exact (E s).side_one τ
  let G := squareBoundaryHomotopyPasting (fun s => (E s).map) (fun τ z => p z τ) hE
  let r₁ := G.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have hG₀ : ∀ z, G (0, z) = r z := by
    intro z
    obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
    erw [squareBoundaryHomotopyPasting_side]
    exact (E s).zero t
  let H₀ : r.Homotopy r₁ := {
    toContinuousMap := G
    map_zero_left := hG₀
    map_one_left := fun _ => rfl }
  let l s : Path (v (squareSideMap s 0)).val (v (squareSideMap s 1)).val := {
    toFun := fun t => (E s).map (1, t)
    continuous_toFun := (E s).map.continuous.comp (continuous_const.prodMk continuous_id)
    source' := ((E s).side_zero 1).trans (p (squareSideMap s 0)).target
    target' := ((E s).side_one 1).trans (p (squareSideMap s 1)).target }
  have hl : ∀ s, ∃ q : Path (v (squareSideMap s 0)) (v (squareSideMap s 1)),
      (l s).Homotopic (q.map continuous_subtype_val) := fun s => path_into_oneSkeleton K _ _ (l s)
  choose q hq using hl
  have hqV : ∀ s t, t = 0 ∨ t = 1 → q s t = v (squareSideMap s t) := by
    intro s t ht
    rcases ht with rfl | rfl
    · exact (q s).source
    · exact (q s).target
  let Q := squareBoundaryPasting (fun s => (q s).toContinuousMap) v hqV
  let H s := Classical.choice (hq s)
  have hHV : ∀ s τ t, t = 0 ∨ t = 1 →
      H s (τ, t) = (v (squareSideMap s t)).val := by
    intro s τ t ht
    rcases ht with rfl | rfl
    · exact (H s).source τ
    · exact (H s).target τ
  let G₁ := squareBoundaryHomotopyPasting (fun s => (H s).toHomotopy.toContinuousMap)
    (fun _ z => (v z).val) hHV
  let ι : C(OneSkeleton K, K) := ⟨Subtype.val, continuous_subtype_val⟩
  let H₁ : r₁.Homotopy (ι.comp Q) := {
    toContinuousMap := G₁
    map_zero_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G₁ (0, squareSideMap s t) = G (1, squareSideMap s t)
      rw [squareBoundaryHomotopyPasting_side, squareBoundaryHomotopyPasting_side]
      exact (H s).apply_zero t
    map_one_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G₁ (1, squareSideMap s t) = (Q (squareSideMap s t)).val
      rw [squareBoundaryHomotopyPasting_side, squareBoundaryPasting_side]
      exact (H s).apply_one t }
  exact ⟨Q, ⟨H₀.trans H₁⟩⟩

/-- This is the actual normed circle used by classical CW attachments,
not a replacement of the attaching domain by a combinatorial loop. -/
theorem boundary_into_oneSkeleton (K : Whitehead.TwoComplex)
    (r : C(UnitBoundary (Fin 2 → ℝ), K)) :
    ∃ q : C(UnitBoundary (Fin 2 → ℝ), OneSkeleton K),
      r.Homotopic ((⟨Subtype.val, continuous_subtype_val⟩ : C(OneSkeleton K, K)).comp q) := by
  let e := unitBoundarySquareHomeomorph
  obtain ⟨q, hq⟩ := squareBoundary_into_oneSkeleton K (r.comp e.symm.toContinuousMap)
  refine ⟨q.comp e.toContinuousMap, ?_⟩
  have h := hq.comp (ContinuousMap.Homotopic.refl e.toContinuousMap)
  simp_all

/-- Arbitrary families are cellularized simultaneously. Each new boundary
has finite support in the original lower-dimensional cells; the whole
family and the old CW complex may both be infinite. -/
theorem boundaryFamily_into_oneSkeleton (K : Whitehead.TwoComplex) {J : Type}
    (r : C(BoundaryFamily J (Fin 2 → ℝ), K)) :
    ∃ q : C(BoundaryFamily J (Fin 2 → ℝ), K),
      r.Homotopic q ∧ FiniteLowerBoundary 2 q := by
  let rj j :=
    r.comp ⟨fun a : UnitBoundary (Fin 2 → ℝ) => ⟨j, a⟩, by
      exact continuous_sigmaMk («σ» := fun _ : J => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩
  have hj := fun j => boundary_into_oneSkeleton K (rj j)
  choose q hq using hj
  let ι : C(OneSkeleton K, K) := ⟨Subtype.val, continuous_subtype_val⟩
  let Q : C(BoundaryFamily J (Fin 2 → ℝ), K) :=
    ⟨fun a => (q a.1 a.2).val,
      continuous_sigma fun j => continuous_subtype_val.comp (q j).continuous⟩
  let H j := Classical.choice (hq j)
  let F : C(BoundaryFamily J (Fin 2 → ℝ), C(I, K)) :=
    ⟨fun a => ((H a.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry a.2,
      continuous_sigma fun j =>
        ((H j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩
  refine ⟨Q, ⟨{
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (H a.1).apply_zero a.2
    map_one_left := fun a => (H a.1).apply_one a.2 }⟩, ?_⟩
  letI : CompactSpace (UnitBoundary (Fin 2 → ℝ)) := isCompact_iff_compactSpace.mp (by
    convert isCompact_sphere (0 : Fin 2 → ℝ) 1 using 1
    ext x
    simp only [Metric.mem_sphere, dist_zero_right]
    rfl)
  intro j
  obtain ⟨support, hsupport⟩ := IsCompact.finite_lower_support (isCompact_range (ι.comp (q j)).continuous) 2
    (by rintro _ ⟨a, rfl⟩; exact (q j a).property)
  exact ⟨support, fun a => hsupport ⟨a, rfl⟩⟩

end FiniteChains.ClassicalCW

namespace Path

open scoped unitInterval Topology
variable {X : Type*} [TopologicalSpace X] {a b z : X}

/-! A square filling obtained by sliding along a single concatenated path.
It extends an arbitrary contraction path at the initial end of an edge. -/

/-- Time runs vertically. At time zero the square is `p`; at time one it
is constant at `z`. Its left side is `q`, and its right side is `p.symm.trans q`. -/
def tailContraction (p : Path a b) (q : Path a z) : C(I × I, X) where
  toFun ts := (p.symm.trans q).extend
    ((1 - ts.2 + (1 + ts.2) * ts.1) / 2)
  continuous_toFun := (p.symm.trans q).continuous_extend.comp (by fun_prop)

@[simp] theorem tailContraction_zero (p : Path a b) (q : Path a z) s :
    tailContraction p q (0, s) = p s := by
  change (p.symm.trans q).extend ((1 - s + (1 + s) * 0) / 2) = p s
  grind

@[simp] theorem tailContraction_one (p : Path a b) (q : Path a z) s :
    tailContraction p q (1, s) = z := by
  change (p.symm.trans q).extend ((1 - s + (1 + s) * 1) / 2) = z
  simp

@[simp] theorem tailContraction_left (p : Path a b) (q : Path a z) t :
    tailContraction p q (t, 0) = q t := by
  change (p.symm.trans q).extend ((1 - 0 + (1 + 0) * t) / 2) = q t
  grind [Path.extend_trans_of_half_le, Path.extend_apply]

@[simp] theorem tailContraction_right (p : Path a b) (q : Path a z) t :
    tailContraction p q (t, 1) = (p.symm.trans q) t := by
  change (p.symm.trans q).extend ((1 - 1 + (1 + 1) * t) / 2) = _
  grind

end Path
