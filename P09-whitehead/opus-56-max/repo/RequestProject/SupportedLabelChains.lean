module

public import RequestProject.CellularChainMapZero
public import RequestProject.BlockFamilyBlockwiseFinsupp

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace Whitehead
open scoped unitInterval Topology
/-! A moving constant boundary can be made stationary by an explicit square collar.
The construction uses no local contractibility or cofibration hypothesis on the target. -/

abbrev Square := Fin 2 → I

def squareOrigin : Square := fun _ => 0

/-- Distance from the nearest face of the square, in its standard coordinates. -/
def squareDepth (z : Square) : ℝ :=
  min (min (z 0 : ℝ) (1 - z 0)) (min (z 1 : ℝ) (1 - z 1))

theorem squareDepth_nonneg (z : Square) : 0 ≤ squareDepth z := by
  grind [squareDepth]

theorem squareDepth_boundary (z : Square) (hz : z ∈ Cube.boundary (Fin 2)) :
    squareDepth z = 0 := by
  apply le_antisymm _ (squareDepth_nonneg z)
  obtain ⟨i, hi | hi⟩ := hz
  · simpa  [hi] using (by
    fin_cases i
    all_goals simp [squareDepth] : squareDepth z ≤ (z i : ℝ))
  · simpa  [hi] using (by
    fin_cases i
    all_goals simp [squareDepth] : squareDepth z ≤ 1 - (z i : ℝ))

theorem squareDepth_continuous : Continuous squareDepth := by
  unfold squareDepth
  fun_prop

theorem squareCollarDenom_pos (s : I) : 0 < 1 - (s : ℝ) / 2 := by
  grind

/-- The inner square expands to the whole square; points in the collar hit its boundary. -/
def squareCollarExpand (s : I) (z : Square) : Square := fun i =>
  Set.projIcc 0 1 zero_le_one (((z i : ℝ) - (s : ℝ) / 4) / (1 - (s : ℝ) / 2))

theorem squareCollarExpand_zero (z : Square) : squareCollarExpand 0 z = z := by
  funext i
  simp [squareCollarExpand]

theorem squareCollarExpand_boundary (s : I) (z : Square)
    (hz : squareDepth z ≤ (s : ℝ) / 4) :
    squareCollarExpand s z ∈ Cube.boundary (Fin 2) := by
  obtain ⟨i, hi | hi⟩ := (by
    have hmin (a b : ℝ) : min a b = a ∨ min a b = b := by
      all_goals grind
    rcases hmin (min (z 0 : ℝ) (1 - z 0)) (min (z 1 : ℝ) (1 - z 1)) with h | h <;> grind [squareDepth] : ∃ i : Fin 2, squareDepth z = (z i : ℝ) ∨ squareDepth z = 1 - (z i : ℝ))
  · refine ⟨i, Or.inl ?_⟩
    apply projIcc_eq_zero.mpr
    apply div_nonpos_of_nonpos_of_nonneg
    all_goals grind
  · refine ⟨i, Or.inr ?_⟩
    apply projIcc_eq_one.mpr
    apply (le_div_iff₀ (squareCollarDenom_pos s)).mpr
    linarith

/-- Time stops at the collar, whose boundary is always at time zero. -/
def squareCollarTime (s : I) (z : Square) : I :=
  ⟨min (s : ℝ) (4 * squareDepth z),
    le_min s.2.1 (mul_nonneg (by norm_num) (squareDepth_nonneg z)),
    (min_le_left _ _).trans s.2.2⟩

theorem squareCollarTime_continuous :
    Continuous (fun sz : I × Square => squareCollarTime sz.1 sz.2) :=
  (continuous_fst.subtype_val.min
    (continuous_const.mul (squareDepth_continuous.comp continuous_snd))).subtype_mk _

theorem squareCollarTime_zero (z : Square) : squareCollarTime 0 z = 0 := by
  simp [squareDepth_nonneg, squareCollarTime]

theorem squareCollarTime_boundary (s : I) (z : Square)
    (hz : z ∈ Cube.boundary (Fin 2)) : squareCollarTime s z = 0 := by
  grind [squareCollarTime, squareDepth_boundary]

/-- Constant boundary values are allowed to depend on homotopy time. -/
def SquareConstantBoundary {X : Type*} [TopologicalSpace X] (f : C((Fin 2 → I), X)) : Prop :=
  ∀ z ∈ Cube.boundary (Fin 2), f z = f (fun _ => 0)

/-- A null homotopy with moving but constant boundary gives a based null homotopy.
The first stage inserts a collar. The second contracts the resulting radial path. -/
theorem genLoop_null_of_movingBoundary {X : Type*} [TopologicalSpace X] {x y : X}
    (p : GenLoop (Fin 2) X x)
    (H : ContinuousMap.HomotopyWith p.val (ContinuousMap.const _ y) SquareConstantBoundary) :
    GenLoop.Homotopic p GenLoop.const := by
  let z₀ : Fin 2 → I := squareOrigin
  let h  := H.toContinuousMap.comp
    ⟨fun t => (t, z₀), continuous_id.prodMk continuous_const⟩
  have hzero : h 0 = x := (H.apply_zero z₀).trans (GenLoop.boundary p z₀ ⟨0, Or.inl rfl⟩)
  let r : C(_, I) :=
    ⟨squareCollarTime 1, squareCollarTime_continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  let q : GenLoop (Fin 2) X x := ⟨h.comp r, fun z hz => by
    change h (squareCollarTime 1 z) = x
    grind [squareCollarTime_boundary]⟩
  exact (by
    refine ⟨{
      toFun := fun sz => H (squareCollarTime sz.1 sz.2,
        squareCollarExpand sz.1 sz.2)
      continuous_toFun := H.continuous.comp
        (squareCollarTime_continuous.prodMk (by
          apply continuous_pi
          intro i
          apply continuous_projIcc.comp
          exact ((((continuous_apply i).comp continuous_snd).subtype_val.sub
            (continuous_fst.subtype_val.div_const 4)).div
            (continuous_const.sub (continuous_fst.subtype_val.div_const 2))
            (fun sz => ne_of_gt (squareCollarDenom_pos sz.1)))))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro z
      rw [squareCollarTime_zero, squareCollarExpand_zero]
      simp
    · intro z
      change H (squareCollarTime 1 z, squareCollarExpand 1 z) =
        H (squareCollarTime 1 z, z₀)
      by_cases hd : 1 ≤ 4 * squareDepth z
      · simp_all [squareCollarTime]
      · apply H.prop
        apply squareCollarExpand_boundary
        change squareDepth z ≤ 1 / 4
        linarith
    · intro s z hz
      change H (squareCollarTime s z, squareCollarExpand s z) = p z
      rw [squareCollarTime_boundary s z hz, H.apply_zero, GenLoop.boundary p z hz]
      exact GenLoop.boundary p _ (squareCollarExpand_boundary s z (by
        grind [squareDepth_boundary])) : GenLoop.Homotopic p q).trans (by
    refine ⟨{
      toFun := fun sz => h (unitInterval.symm sz.1 * r sz.2)
      continuous_toFun := h.continuous.comp (by
        fun_prop)
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · aesop
    · simp_all
    · intro s z hz
      change h (unitInterval.symm s * squareCollarTime 1 z) = h (squareCollarTime 1 z)
      rw [squareCollarTime_boundary 1 z hz, mul_zero])

/-! Invariance of the challenge's actual based-square zero condition under ordinary
homotopies and homotopy equivalences. Base points need not be fixed by the homotopies. -/

variable {X Y Z : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem killsPi2_precompose (f : C(X, Y)) (g : C(Y, Z)) (hg : KillsPi2 g) :
    KillsPi2 (g.comp f) := fun x p => hg _ (mapSquare f p)

theorem killsPi2_postcompose (f : C(X, Y)) (g : C(Y, Z)) (hf : KillsPi2 f) :
    KillsPi2 (g.comp f) := by
  intro x p
  have h := mapSquare_homotopic g (hf x p)
  aesop

/-- An ordinary homotopy preserves the vanishing of the induced second homotopy map. -/
theorem killsPi2_of_homotopic {f g : C(X, Y)} (hfg : f.Homotopic g)
    (hg : KillsPi2 g) : KillsPi2 f := by
  obtain ⟨H⟩ := hfg
  intro x p
  obtain ⟨G⟩ := hg x p
  have hz₀ : (fun _  => 0) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  let F : ContinuousMap.HomotopyWith _ _
      SquareConstantBoundary := {
    toHomotopy := H.compContinuousMap p.val
    prop' := by
      intro t z hz
      change H (t, p z) = H (t, p _)
      rw [GenLoop.boundary p z hz, GenLoop.boundary p _ hz₀] }
  let G' : ContinuousMap.HomotopyWith _
      _ SquareConstantBoundary := {
    toHomotopy := G.toHomotopy
    prop' := by
      intro t z hz
      change G (t, z) = G (t, fun _ => 0)
      rw [G.eq_fst t hz, G.eq_fst t hz₀]
      exact (GenLoop.boundary _ z hz).trans
        (GenLoop.boundary _ _ hz₀).symm }
  exact genLoop_null_of_movingBoundary _ (F.trans G')

theorem killsPi2_homotopic_iff {f g : C(X, Y)} (hfg : f.Homotopic g) :
    KillsPi2 f ↔ KillsPi2 g :=
  ⟨killsPi2_of_homotopic hfg.symm, killsPi2_of_homotopic hfg⟩

/-- A homotopy equivalence in the target reflects the based-square zero condition. -/
theorem killsPi2_homotopyEquiv_postcomp_iff (e : ContinuousMap.HomotopyEquiv Y Z)
    (f : C(X, Y)) : KillsPi2 (e.toFun.comp f) ↔ KillsPi2 f := by
  constructor
  · intro h
    have hk := killsPi2_postcompose _ e.invFun h
    change KillsPi2 ((e.invFun.comp e.toFun).comp f) at hk
    have hh : ((e.invFun.comp e.toFun).comp f).Homotopic f := e.left_inv.comp (ContinuousMap.Homotopic.refl f)
    grind [killsPi2_homotopic_iff]
  grind [killsPi2_postcompose]

/-- A homotopy equivalence in the source reflects the based-square zero condition. -/
theorem killsPi2_homotopyEquiv_precomp_iff (e : ContinuousMap.HomotopyEquiv X Y)
    (f : C(Y, Z)) : KillsPi2 (f.comp e.toFun) ↔ KillsPi2 f := by
  constructor
  · intro h
    have hk := killsPi2_precompose e.invFun _ h
    change KillsPi2 (f.comp (e.toFun.comp e.invFun)) at hk
    have hh : (f.comp (e.toFun.comp e.invFun)).Homotopic f := (ContinuousMap.Homotopic.refl f).comp e.right_inv
    grind [killsPi2_homotopic_iff]
  grind [killsPi2_precompose]

/-- The zero condition is transported across a homotopy-commutative square whose
vertical maps are genuine homotopy equivalences. -/
theorem killsPi2_homotopyEquiv_square_iff {X' Y' : Type}
    [TopologicalSpace X'] [TopologicalSpace Y']
    (e : ContinuousMap.HomotopyEquiv X X') (d : ContinuousMap.HomotopyEquiv Y Y')
    (f : C(X, Y)) (g : C(X', Y'))
    (h : (g.comp e.toFun).Homotopic (d.toFun.comp f)) :
    KillsPi2 g ↔ KillsPi2 f := by
  grind [killsPi2_homotopyEquiv_precomp_iff, killsPi2_homotopic_iff, killsPi2_homotopyEquiv_postcomp_iff]

end Whitehead
namespace Whitehead
open scoped unitInterval Topology Classical
/-! Pullbacks along homotopic maps are homeomorphic by covering path
transport. Pullback along a homotopy equivalence preserves the homotopy
type of the total space. All maps use actual homotopy lifts. -/

variable {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]

def coverPullbackHomotopyLift {f₀ f₁ : C(X, Y)} (p : C(D, Y)) (hp : IsCoveringMap p)
    (H : f₀.Homotopy f₁) : C(I × CoverPullback f₀ p, D) :=
  hp.liftHomotopy
    (H.toContinuousMap.comp ⟨fun tz => (tz.1, tz.2.val.1),
      continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))⟩)
    (coverPullbackMap f₀ p) (fun z => (H.apply_zero z.val.1).trans z.property)

theorem coverPullbackHomotopyLift_lifts {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) (t : I) (z : CoverPullback f₀ p) :
    p (coverPullbackHomotopyLift p hp H (t, z)) = H (t, z.val.1) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) (t, z)

@[simp] theorem coverPullbackHomotopyLift_zero {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) (z : CoverPullback f₀ p) :
    coverPullbackHomotopyLift p hp H (0, z) = z.val.2 :=
  hp.liftHomotopy_zero _ _ _ z

def coverPullbackTransport {f₀ f₁ : C(X, Y)} (p : C(D, Y)) (hp : IsCoveringMap p)
    (H : f₀.Homotopy f₁) : C(CoverPullback f₀ p, CoverPullback f₁ p) where
  toFun z := ⟨(z.val.1, coverPullbackHomotopyLift p hp H (1, z)),
    (H.apply_one z.val.1).symm.trans (coverPullbackHomotopyLift_lifts p hp H 1 z).symm⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((coverPullbackHomotopyLift p hp H).continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _

theorem coverPullbackTransport_symm_apply {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) (z : CoverPullback f₀ p) :
    coverPullbackTransport p hp H.symm (coverPullbackTransport p hp H z) = z := by
  let z₁ := coverPullbackTransport p hp H z
  let R  := fun t => coverPullbackHomotopyLift p hp H (unitInterval.symm t, z)
  let T  := fun t => coverPullbackHomotopyLift p hp H.symm (t, z₁)
  have hR : Continuous R := (coverPullbackHomotopyLift p hp H).continuous.comp
    (unitInterval.continuous_symm.prodMk continuous_const)
  have hT : Continuous T := (coverPullbackHomotopyLift p hp H.symm).continuous.comp
    (continuous_id.prodMk continuous_const)
  have he := congrFun (hp.eq_of_comp_eq hR hT (by
    funext t
    change p _ =
      p _
    rw [coverPullbackHomotopyLift_lifts, coverPullbackHomotopyLift_lifts]
    rfl) 0 (by
    aesop)) 1
  apply Subtype.ext
  aesop

def coverPullbackHomotopyHomeomorph {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) : CoverPullback f₀ p ≃ₜ CoverPullback f₁ p where
  toFun := coverPullbackTransport p hp H
  invFun := coverPullbackTransport p hp H.symm
  left_inv := coverPullbackTransport_symm_apply p hp H
  right_inv z := by
    simpa using
      coverPullbackTransport_symm_apply p hp H.symm z
  continuous_toFun := (coverPullbackTransport p hp H).continuous
  continuous_invFun := (coverPullbackTransport p hp H.symm).continuous

def coverPullbackMapHomotopy {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) :
    ContinuousMap.Homotopy (coverPullbackMap f₀ p)
      ((coverPullbackMap f₁ p).comp (coverPullbackTransport p hp H)) where
  toContinuousMap := coverPullbackHomotopyLift p hp H
  map_zero_left := coverPullbackHomotopyLift_zero p hp H
  map_one_left _ := rfl

def coverPullbackMapEquivOfHomotopicId (f : C(Y, Y)) (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f.Homotopy (ContinuousMap.id Y)) :
    ContinuousMap.HomotopyEquiv (CoverPullback f p) D := by
  let E := ((coverPullbackHomotopyHomeomorph p hp H).trans (coverPullbackIdentity p)).toHomotopyEquiv
  have h : (coverPullbackMap f p).Homotopic E.toFun := ⟨coverPullbackMapHomotopy p hp H⟩
  exact {
    toFun := coverPullbackMap f p
    invFun := E.invFun
    left_inv := ((ContinuousMap.Homotopic.refl E.invFun).comp h).trans E.left_inv
    right_inv := (h.comp (ContinuousMap.Homotopic.refl E.invFun)).trans E.right_inv }

/-- The projection from the pullback to the original total space is a
homotopy equivalence when the base map is. Two-of-six avoids imposing any
coherence or stationarity condition on the given base homotopies. -/
def coverPullbackMapHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (p : C(D, Y)) (hp : IsCoveringMap p) :
    ContinuousMap.HomotopyEquiv (CoverPullback e.toFun p) D := by
  let q := coverPullbackProjection e.toFun p
  have hq := coverPullbackProjection_isCoveringMap e.toFun p hp
  let r := coverPullbackProjection e.invFun q
  let f := coverPullbackMap e.toFun r
  let g := coverPullbackMap e.invFun q
  let h := coverPullbackMap e.toFun p
  let E := (coverPullbackComposition e.toFun e.invFun q).toHomotopyEquiv.trans
    (coverPullbackMapEquivOfHomotopicId (e.invFun.comp e.toFun) q hq
      (Classical.choice e.left_inv))
  let F := (coverPullbackComposition e.invFun e.toFun p).toHomotopyEquiv.trans
    (coverPullbackMapEquivOfHomotopicId (e.toFun.comp e.invFun) p hp
      (Classical.choice e.right_inv))
  have hE : E.toFun = g.comp f := rfl
  have hF : F.toFun = h.comp g := rfl
  exact ContinuousMap.HomotopyEquiv.twoOfSixRight f g h E hE F hF

@[simp] theorem coverPullbackMapHomotopyEquiv_toFun (e : ContinuousMap.HomotopyEquiv X Y)
    (p : C(D, Y)) (hp : IsCoveringMap p) :
    (coverPullbackMapHomotopyEquiv e p hp).toFun = coverPullbackMap e.toFun p := rfl

end Whitehead
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical ContinuousMap
/-! The attaching equivalence with specified extensions. This permits a
natural explicit extension to replace unrelated choices of HEP witnesses.
Both inverse homotopies remain the actual backtrack construction. Unverified. -/

variable {D P : Type u} [TopologicalSpace D] [TopologicalSpace P]
  (S : Set D) (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁)
  (L₀ : C(I × D, Space a₀ Subtype.val))
  (L₁ : C(I × D, Space a₁ Subtype.val))
  (h₀ : ∀ d, L₀ (0, d) = cell a₀ Subtype.val d)
  (h₁ : ∀ d, L₁ (0, d) = cell a₁ Subtype.val d)
  (hs₀ : ∀ t a, L₀ (t, a.val) = old a₀ Subtype.val (H (t, a)))
  (hs₁ : ∀ t a, L₁ (t, a.val) = old a₁ Subtype.val (H.symm (t, a)))

def chosenAttachingBackward : C(Space a₁ Subtype.val, Space a₀ Subtype.val) :=
  desc a₁ Subtype.val ⟨old a₀ Subtype.val, old_continuous _ _⟩
    (L₀.comp ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    (fun a => by
      simp_all)

def chosenAttachingForward : C(Space a₀ Subtype.val, Space a₁ Subtype.val) :=
  desc a₀ Subtype.val ⟨old a₁ Subtype.val, old_continuous _ _⟩
    (L₁.comp ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    (fun a => by
      simp_all)

@[simp] theorem chosenAttachingBackward_cell (d : D) :
    chosenAttachingBackward S a₀ a₁ H L₀ hs₀ (cell a₁ Subtype.val d) = L₀ (1, d) := by
  unfold chosenAttachingBackward
  simp

@[simp] theorem chosenAttachingForward_cell (d : D) :
    chosenAttachingForward S a₀ a₁ H L₁ hs₁ (cell a₀ Subtype.val d) = L₁ (1, d) := by
  unfold chosenAttachingForward
  simp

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

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Topology
section
/-! Fill an attached pointed circle (or, more generally, a pointed
boundary space) by its disk. The resulting iterated attachment is
homeomorphic to attaching the disk at the single marked boundary point.
This is an actual quotient argument, preserving every old point. -/

variable {X C S D : Type u} [TopologicalSpace X] [TopologicalSpace C]
  [TopologicalSpace S] [TopologicalSpace D]
  (x : X) (c : C) (b : S ≃ₜ C) (i : C(S, D)) (hi : Function.Injective i)

def pointFillAttaching : C(S, PointAttachment x c) := (pointCell x c).comp b.toContinuousMap

abbrev FilledPointAttachment := Space (pointFillAttaching x c b) i

def pointFillBase : C(X, FilledPointAttachment x c b i) :=
  (⟨old (pointFillAttaching x c b) i, old_continuous _ _⟩ :
    C(PointAttachment x c, _)).comp (pointOld x c)

def pointFillDisk : C(D, FilledPointAttachment x c b i) :=
  ⟨cell (pointFillAttaching x c b) i, cell_continuous _ _⟩

include hi in
theorem pointFillDisk_boundary (a : S) :
    pointFillDisk x c b i (i a) = old (pointFillAttaching x c b) i (pointCell x c (b a)) :=
  cell_boundary _ _ hi a

include hi in
theorem pointFillDisk_circle (y : C) :
    pointFillDisk x c b i (i (b.symm y)) = old (pointFillAttaching x c b) i (pointCell x c y) := by
  rw [pointFillDisk_boundary x c b i hi, Homeomorph.apply_symm_apply]

theorem pointFillBase_injective : Function.Injective (pointFillBase x c b i) :=
  (old_injective _ _).comp (old_injective _ _)

theorem pointFillDisk_injective : Function.Injective (pointFillDisk x c b i) :=
  attachmentCell_injective _ _ ((pointCell_injective x c).comp b.injective)

include hi in
theorem pointFillDisk_mem_base_iff (d : D) :
    pointFillDisk x c b i d ∈ Set.range (pointFillBase x c b i) ↔ d = i (b.symm c) := by
  rw [(by
    all_goals aesop : Set.range _ =
      old _ i '' Set.range (pointOld x c))]
  change d ∈ cell _ i ⁻¹'
    (_ '' _) ↔ _
  rw [cell_preimage_old_image _ _ hi]
  constructor
  · rintro ⟨a, ha, had⟩
    have hac  := (pointCell_mem_old_iff x c _).mp ha
    aesop
  · intro hd
    refine ⟨b.symm c, ?_, hd.symm⟩
    simp [pointFillAttaching]

include hi in
theorem pointFill_piece_isQuotientMap :
    IsQuotientMap (Sum.elim (pointFillBase x c b i) (pointFillDisk x c b i)) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective _ i z
    cases z with
    | inl y =>
        obtain ⟨y, rfl⟩ := quotientMap_surjective _ _ y
        cases y with
        | inl t => aesop
        | inr a => exact ⟨Sum.inr _, pointFillDisk_circle x c b i hi a⟩
    | inr d => aesop
  · intro T
    constructor
    · exact fun hT => hT.preimage ((pointFillBase x c b i).continuous.sumElim
        (pointFillDisk x c b i).continuous)
    · intro hT
      have hD := hT.preimage continuous_inr
      apply isClosed_coinduced.mpr
      apply isClosed_sum_iff.mpr
      constructor
      · apply isClosed_coinduced.mpr
        apply isClosed_sum_iff.mpr
        constructor
        · exact (hT.preimage continuous_inl)
        · convert (hD.preimage (i.continuous.comp b.symm.continuous)) using 1
          ext y
          exact iff_of_eq (congrArg _ (pointFillDisk_circle x c b i hi y).symm)
      trivial

/-- The two-stage pointed-boundary filling is literally a disk attached
at one point, with exact base and disk formulas. -/
def pointAttachmentFillingHomeomorph :
    PointAttachment x (i (b.symm c)) ≃ₜ FilledPointAttachment x c b i :=
  attachmentQuotientHomeomorph (fun _ : PUnit => x) (fun _ : PUnit => i (b.symm c))
    (pointFillBase x c b i) (pointFillDisk x c b i)
    (fun _ => (by
      rw [pointFillDisk_circle x c b i hi, pointCell_mark]
      rfl : pointFillDisk x c b i (i (b.symm c)) = pointFillBase x c b i x).symm)
    (pointFillBase_injective x c b i)
    (fun d => by
      grind [pointFillDisk_mem_base_iff])
    (fun _ _ _ _ h => pointFillDisk_injective x c b i h)
    (pointFill_piece_isQuotientMap x c b i hi)

@[simp] theorem pointAttachmentFillingHomeomorph_old (y : X) :
    pointAttachmentFillingHomeomorph x c b i hi (pointOld x (i (b.symm c)) y) =
      pointFillBase x c b i y := attachmentQuotientHomeomorph_old ..

@[simp] theorem pointAttachmentFillingHomeomorph_cell (d : D) :
    pointAttachmentFillingHomeomorph x c b i hi (pointCell x (i (b.symm c)) d) =
      pointFillDisk x c b i d := attachmentQuotientHomeomorph_cell ..

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pointBoundaryFillingHomotopyEquiv (b : UnitBoundary E ≃ₜ C) :
    ContinuousMap.HomotopyEquiv X
      (FilledPointAttachment x c b (unitBoundaryInclusion E)) :=
  (pointBallAttachmentHomotopyEquiv x (unitBoundaryInclusion E (b.symm c))).trans
    (pointAttachmentFillingHomeomorph x c b (unitBoundaryInclusion E)
      (fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall E => z.val) h))).toHomotopyEquiv

@[simp] theorem pointBoundaryFillingHomotopyEquiv_old (b : UnitBoundary E ≃ₜ C) (y : X) :
    pointBoundaryFillingHomotopyEquiv x c b y = pointFillBase x c b (unitBoundaryInclusion E) y :=
  pointAttachmentFillingHomeomorph_old ..

end
/-! Changing the single old point of a pointed attachment to an
arbitrary space is the actual pushout at that point. This identifies a
literal one-cell loop with its pointed circle, without a classification
or homotopy-type premise. -/

variable {A D P K X : Type u}
  [TopologicalSpace D] [TopologicalSpace P] [TopologicalSpace K] [TopologicalSpace X]

theorem attachmentBaseMap_injective (r : A → P) (i : A → D) (hi : Function.Injective i)
    (e : C(P, K)) (he : Function.Injective e) :
    Function.Injective (attachmentBaseMap r i hi e) := by
  rintro (p | d) (q | u) h
  · exact congrArg Sum.inl (he (Sum.inl.inj h))
  · change Sum.inl _ = cell _ i u.val at h
    aesop
  · change cell _ i d.val = Sum.inl _ at h
    aesop
  · change cell _ i d.val = cell _ i u.val at h
    rw [cell_of_not_mem _ _ _ d.property, cell_of_not_mem _ _ _ u.property] at h
    grind

abbrev SingletonAttachment (i : A → D) := Space (fun _ : A => (PUnit.unit : PUnit)) i

def singletonAttachmentPoint (i : A → D) : SingletonAttachment i :=
  old (fun _ : A => (PUnit.unit : PUnit)) i PUnit.unit

def singletonAttachmentInto (x : X) (i : A → D) (hi : Function.Injective i) :
    C(SingletonAttachment i, Space (fun _ : A => x) i) :=
  attachmentBaseMap (fun _ : A => (PUnit.unit : PUnit)) i hi (ContinuousMap.const PUnit x)

theorem singletonAttachmentInto_injective (x : X) (i : A → D) (hi : Function.Injective i) :
    Function.Injective (singletonAttachmentInto x i hi) :=
  attachmentBaseMap_injective _ _ hi _ (fun _ _ _ => Subsingleton.elim _ _)

@[simp] theorem singletonAttachmentInto_point (x : X) (i : A → D) (hi : Function.Injective i) :
    singletonAttachmentInto x i hi (singletonAttachmentPoint i) = old (fun _ : A => x) i x := rfl

@[simp] theorem singletonAttachmentInto_cell (x : X) (i : A → D) (hi : Function.Injective i) (d : D) :
    singletonAttachmentInto x i hi (cell (fun _ : A => (PUnit.unit : PUnit)) i d) =
      cell (fun _ : A => x) i d := attachmentBaseMap_cell ..

theorem singletonAttachmentInto_mem_old_iff (x : X) (i : A → D) (hi : Function.Injective i)
    (z : SingletonAttachment i) :
    singletonAttachmentInto x i hi z ∈ Set.range (old (fun _ : A => x) i) ↔
      z = singletonAttachmentPoint i := by
  rcases z with p | d
  · aesop
  · constructor
    · rintro ⟨y, hy⟩
      change Sum.inl y = cell _ i d.val at hy
      aesop
    simp_all

theorem singletonAttachment_piece_isQuotientMap (x : X) (i : A → D) (hi : Function.Injective i) :
    IsQuotientMap (Sum.elim (old (fun _ : A => x) i) (singletonAttachmentInto x i hi)) := by
  let F : C(X ⊕ D, X ⊕ SingletonAttachment i) :=
    ⟨Sum.elim Sum.inl (fun d => Sum.inr _),
      continuous_inl.sumElim (continuous_inr.comp (cell_continuous _ _))⟩
  let Q : C(X ⊕ SingletonAttachment i, _) :=
    ⟨_,
      (old_continuous _ _).sumElim (singletonAttachmentInto x i hi).continuous⟩
  apply IsQuotientMap.of_comp F.continuous Q.continuous
  rw [(by
    aesop : Q ∘ F = quotientMap _ i)]
  exact attachmentQuotientMap_isQuotientMap _ _

def pointAttachmentBaseChangeHomeomorph (x : X) (i : A → D) (hi : Function.Injective i) :
    PointAttachment x (singletonAttachmentPoint i) ≃ₜ Space (fun _ : A => x) i :=
  attachmentQuotientHomeomorph (fun _ : PUnit => x) (fun _ : PUnit => singletonAttachmentPoint i)
    ⟨old (fun _ : A => x) i, old_continuous _ _⟩ (singletonAttachmentInto x i hi)
    (fun _ => rfl) (old_injective _ _)
    (fun z => by
      change _ ∈ Set.range (old _ i) ↔
        _
      grind [singletonAttachmentInto_mem_old_iff])
    (fun _ _ _ _ h => singletonAttachmentInto_injective x i hi h)
    (singletonAttachment_piece_isQuotientMap x i hi)

@[simp] theorem pointAttachmentBaseChangeHomeomorph_old
    (x : X) (i : A → D) (hi : Function.Injective i) (y : X) :
    pointAttachmentBaseChangeHomeomorph x i hi (pointOld x (singletonAttachmentPoint i) y) =
      old (fun _ : A => x) i y := attachmentQuotientHomeomorph_old ..

@[simp] theorem pointAttachmentBaseChangeHomeomorph_cell
    (x : X) (i : A → D) (hi : Function.Injective i) (y : SingletonAttachment i) :
    pointAttachmentBaseChangeHomeomorph x i hi (pointCell x (singletonAttachmentPoint i) y) =
      singletonAttachmentInto x i hi y := attachmentQuotientHomeomorph_cell ..

def sigmaSingletonHomeomorph (Y : Type u) [TopologicalSpace Y] :
    (Σ _ : PUnit.{u + 1}, Y) ≃ₜ Y where
  toFun z := z.2
  invFun y := ⟨PUnit.unit, y⟩
  left_inv := by grind
  right_inv _ := rfl
  continuous_toFun := continuous_sigma (fun _ => continuous_id)
  continuous_invFun := continuous_sigmaMk (σ := fun _ : PUnit.{u + 1} => Y) (i := PUnit.unit)

variable {E : Type u} [NormedAddCommGroup E]

def singletonDiskAttaching (r : C(UnitBoundary E, X)) : C(BoundaryFamily PUnit E, X) :=
  r.comp (sigmaSingletonHomeomorph (UnitBoundary E)).toContinuousMap

def singletonDiskAttachmentHomeomorph (r : C(UnitBoundary E, X)) :
    DiskAttachment (singletonDiskAttaching r) ≃ₜ Space r (unitBoundaryInclusion E) :=
  attachmentDiagramHomeomorph (singletonDiskAttaching r) (boundaryFamilyInclusion PUnit E)
    r (unitBoundaryInclusion E) (sigmaSingletonHomeomorph (UnitBoundary E)).toEquiv
    (Homeomorph.refl X) (sigmaSingletonHomeomorph (ClosedUnitBall E))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall E => z.val) h))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit E).injective

@[simp] theorem singletonDiskAttachmentHomeomorph_old (r : C(UnitBoundary E, X)) (x : X) :
    singletonDiskAttachmentHomeomorph r (old (singletonDiskAttaching r) (boundaryFamilyInclusion PUnit E) x) =
      old r (unitBoundaryInclusion E) x := rfl

@[simp] theorem singletonDiskAttachmentHomeomorph_cell
    (r : C(UnitBoundary E, X)) (d : DiskFamily PUnit E) :
    singletonDiskAttachmentHomeomorph r
      (cell (singletonDiskAttaching r) (boundaryFamilyInclusion PUnit E) d) =
      cell r (unitBoundaryInclusion E) d.2 := attachmentDiagramHomeomorph_cell ..

end FiniteChains.RelativeAttachment
section
/-! Disk attachments as the actual two-complexes of the challenge. The
old space is a closed subcomplex retaining precisely its original cells.
Finiteness is asserted only when both the old cells and new labels are finite. -/

noncomputable section
open scoped Classical Topology
open Set Topology Metric

namespace FiniteChains.RelativeAttachment

/-- A distinguished boundary point for every positive-dimensional disk,
using the same sup norm as the original classical CW characteristic maps. -/
def positiveDiskBoundaryPoint (n : ℕ) (hn : 0 < n) : UnitBoundary (Fin n → ℝ) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun _ => 1, by simp⟩

variable {X J : Type} [TopologicalSpace X] [T2Space X] [Nonempty X]
  [CWComplex (Set.univ : Set X)]

/-- Count all old cells once and all new cells once. In particular there
is no finiteness assumption on the dimension index itself. -/
def attachmentTotalCellEquiv (n : ℕ) :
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
open FiniteChains.RelativeAttachment

variable (K : TwoComplex) {J : Type} (n : ℕ) (hn : 0 < n) (hn₂ : n ≤ 2)
  (r : C(BoundaryFamily J (Fin n → ℝ), K)) (x₀ : K)
  (hb : FiniteLowerBoundary n r)

/-- The extension is built directly on the original space, retaining its
old cells and adding only the specified one- or two-dimensional disks. -/
def diskAttachmentTwoComplex : TwoComplex where
  space := DiskAttachment r
  topology := inferInstance
  hausdorff := diskAttachment_t2Space r r.continuous
  cw := attachmentCW n r r.continuous x₀ hb
  connected := by
    letI := (by
      apply isConnected_iff_connectedSpace.mp
      convert isConnected_closedBall  (x := (0 : (Fin n → ℝ)))  zero_le_one using 1
      aesop : ConnectedSpace (ClosedUnitBall (Fin n → ℝ)))
    let x₀ : K.space := Classical.choice inferInstance
    let o := old r (boundaryFamilyInclusion J (Fin n → ℝ))
    have ho : Set.range o ⊆ connectedComponent (o x₀) :=
      (isConnected_range (old_continuous r _)).subset_connectedComponent ⟨x₀, rfl⟩
    apply connectedSpace_iff_connectedComponent.mpr
    refine ⟨o x₀, Set.eq_univ_of_forall ?_⟩
    rintro (x | d)
    · aesop
    · let f  :=
        fun v => cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨d.val.1, v⟩
      have hc  :=
        (isConnected_range ((cell_continuous r _).comp continuous_sigmaMk : Continuous f)).subset_connectedComponent
          ⟨unitBoundaryInclusion (Fin n → ℝ) (positiveDiskBoundaryPoint n hn), (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ)).injective
          ⟨d.val.1, (positiveDiskBoundaryPoint n hn)⟩)⟩
          ⟨d.val.2, cell_of_not_mem r _ d.val d.property⟩
      rwa [connectedComponent_eq (ho ⟨_, rfl⟩)]
  dimension m hm := ⟨by
    intro j
    rcases j with j | ⟨j, h⟩
    · exact (K.dimension m hm).false j
    · omega⟩

def diskAttachmentOldSubcomplex :
    CWComplex.Subcomplex (Set.univ : Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)) :=
  attachmentOldSubcomplex n r r.continuous x₀ hb

theorem diskAttachment_finiteCells (hK : FiniteCells K) [Finite J] :
    FiniteCells (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb) := by
  letI : Finite _ := hK
  exact Finite.of_injective _
    (attachmentTotalCellEquiv   n).injective

/-- A nonempty attached family makes the old subcomplex proper. The
witness is the center of any added disk. -/
theorem diskAttachment_old_ne_univ [Nonempty J] :
    (diskAttachmentOldSubcomplex K n hn hn₂ r x₀ hb :
      Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)) ≠ Set.univ := by
  let j : J := Classical.choice inferInstance
  let d := interiorDiskPoint (E := Fin n → ℝ) j ⟨0, by simp⟩
  intro h
  obtain ⟨x, hx⟩ := (by
    simp_all : fresh r _ d ∈
      (diskAttachmentOldSubcomplex K n hn hn₂ r x₀ hb :
        Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)))
  trivial

end Whitehead

end
end
namespace Whitehead
open Topology
/-! Closed embeddings retaining the actual open cells of classical CW
complexes. Compatible embeddings into a final stage give the exact chain
predicate, including its original-cell identification. -/

structure CWCellEmbedding (K L : TwoComplex) where
  map : C(K, L)
  closedEmbedding : IsClosedEmbedding map
  cellIndex : ∀ m, RelCWComplex.cell (Set.univ : Set K) m ↪
    RelCWComplex.cell (Set.univ : Set L) m
  openCell_image : ∀ m j,
    map '' CWComplex.openCell (C := (Set.univ : Set K)) m j =
      CWComplex.openCell (C := (Set.univ : Set L)) m (cellIndex m j)

namespace CWCellEmbedding

variable {K L M : TwoComplex}

def refl (K : TwoComplex) : CWCellEmbedding K K where
  map := ContinuousMap.id K
  closedEmbedding := IsClosedEmbedding.id
  cellIndex _ := Function.Embedding.refl _
  openCell_image _ _ := Set.image_id _

def comp (g : CWCellEmbedding L M) (f : CWCellEmbedding K L) : CWCellEmbedding K M where
  map := g.map.comp f.map
  closedEmbedding := g.closedEmbedding.comp f.closedEmbedding
  cellIndex m := (f.cellIndex m).trans (g.cellIndex m)
  openCell_image m j := by
    change (g.map ∘ f.map) '' _ = _
    rw [Set.image_comp, f.openCell_image, g.openCell_image]
    rfl

/-- The image has the CW subcomplex structure specified by the actual
cell images, not by a separately chosen CW decomposition of the range. -/
def imageSubcomplex (e : CWCellEmbedding K L) : CWComplex.Subcomplex (Set.univ : Set L) where
  carrier := Set.range e.map
  I m := Set.range (e.cellIndex m)
  closed' := e.closedEmbedding.isClosed_range
  union' := by
    rw [Set.empty_union]
    ext z
    constructor
    · intro hz
      obtain ⟨m, ⟨j, hj⟩, hz⟩ := by simpa only [Set.mem_iUnion] using hz
      obtain ⟨j, rfl⟩ := hj
      rw [← e.openCell_image] at hz
      grind
    · rintro ⟨x, rfl⟩
      have hx : x ∈ ⋃ m, ⋃ j : _,
          CWComplex.openCell (C := Set.univ) m j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        trivial
      obtain ⟨m, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
      apply Set.mem_iUnion.mpr
      refine ⟨m, Set.mem_iUnion.mpr ⟨⟨e.cellIndex m j, ⟨j, rfl⟩⟩, ?_⟩⟩
      rw [← e.openCell_image]
      grind

def imageHomeomorph (e : CWCellEmbedding K L) : K ≃ₜ (e.imageSubcomplex : Set L) :=
  e.closedEmbedding.isEmbedding.toHomeomorph

@[simp] theorem imageHomeomorph_val (e : CWCellEmbedding K L) (x : K) :
    (e.imageHomeomorph x).val = e.map x := rfl

def imageCellEquiv (e : CWCellEmbedding K L) (m : ℕ) :
    RelCWComplex.cell (Set.univ : Set K) m ≃
      {j : RelCWComplex.cell (Set.univ : Set L) m // j ∈ e.imageSubcomplex.I m} :=
  Equiv.ofInjective (e.cellIndex m) (e.cellIndex m).injective

theorem initialIdentification (e : CWCellEmbedding K L) :
    InitialIdentification e.imageSubcomplex e.imageHomeomorph := fun m => ⟨e.imageCellEquiv m, e.openCell_image m⟩

end CWCellEmbedding

/-- Each actual cellular disk extension supplies a closed embedding
retaining every original cell, for use in subsequent extensions. -/
def diskAttachmentCellEmbedding (K : TwoComplex) {J : Type}
    (n : ℕ) (hn : 0 < n) (hn₂ : n ≤ 2)
    (r : C(FiniteChains.RelativeAttachment.BoundaryFamily J (Fin n → ℝ), K)) (x₀ : K)
    (hb : FiniteChains.RelativeAttachment.FiniteLowerBoundary n r) :
    CWCellEmbedding K (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb) where
  map := ⟨FiniteChains.RelativeAttachment.old r
    (FiniteChains.RelativeAttachment.boundaryFamilyInclusion J (Fin n → ℝ)),
    FiniteChains.RelativeAttachment.old_continuous _ _⟩
  closedEmbedding := FiniteChains.RelativeAttachment.old_isClosedEmbedding r _ r.continuous
    (FiniteChains.RelativeAttachment.boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))
  cellIndex _ := ⟨Sum.inl, Sum.inl_injective⟩
  openCell_image :=
    FiniteChains.RelativeAttachment.attachment_old_openCell n r r.continuous x₀ hb

/-- A finite compatible family of embeddings yields the original chain
statement in the chosen common ambient two-complex. -/
theorem hasChain_of_cellEmbeddings {n : ℕ} (K : Fin (n + 1) → TwoComplex) (L : TwoComplex)
    (e : ∀ i, CWCellEmbedding (K i) L)
    (f : ∀ i : Fin n, C(K i.castSucc, K i.succ))
    (he : ∀ i : Fin n, (e i.succ).map.comp (f i) = (e i.castSucc).map)
    (hp : ∀ i : Fin n, ∃ x : K i.succ, (e i.succ).map x ∉ Set.range (e i.castSucc).map)
    (hk : ∀ i : Fin n, KillsPi2 (f i))
    (finite : Bool) (hfin : finite = true → FiniteCells L) :
    HasChain (K 0) n finite := by
  refine ⟨L, fun i => (e i).imageSubcomplex, _,
    (e 0).initialIdentification, hfin, fun i => (e i).imageHomeomorph.surjective.connectedSpace (e i).imageHomeomorph.continuous, ?_⟩
  intro i
  have hs : Set.range (e i.castSucc).map ⊆ Set.range (e i.succ).map := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f i x, congrArg (fun g  => g x) (he i)⟩
  refine ⟨hs, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hp i
    intro heq
    apply hx
    change Set.range _ = Set.range _ at heq
    grind
  · apply (killsPi2_homotopyEquiv_square_iff
      (e i.castSucc).imageHomeomorph.toHomotopyEquiv
      (e i.succ).imageHomeomorph.toHomotopyEquiv _
      ⟨Set.inclusion hs, continuous_inclusion hs⟩ ?_).mpr (hk i)
    exact (by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact (congrArg (fun g  => g x) (he i)).symm : (⟨Set.inclusion hs, continuous_inclusion hs⟩ :
          C((e i.castSucc).imageSubcomplex,
            (e i.succ).imageSubcomplex)).comp
            (e i.castSucc).imageHomeomorph.toContinuousMap =
        (e i.succ).imageHomeomorph.toContinuousMap.comp _) ▸ ContinuousMap.Homotopic.refl _

end Whitehead
section
/-! Compose the actual successive cellular embeddings into the last
stage. Thus the common ambient complex in HasChain is constructed from
the extensions themselves. -/

noncomputable section
namespace Whitehead

namespace CWCellEmbedding

variable {K : ℕ → TwoComplex} (f : ∀ i, CWCellEmbedding (K i) (K (i + 1)))

def chain (i j : ℕ) (hij : i ≤ j) : CWCellEmbedding (K i) (K j) :=
  Nat.leRecOn (C := fun k => CWCellEmbedding (K i) (K k)) hij
    (fun {k} e => (f k).comp e) (refl (K i))

theorem chain_map_self (i : ℕ) : (chain f i i le_rfl).map = ContinuousMap.id (K i) := by
  have he : chain f i i le_rfl = _ :=
    Nat.leRecOn_self  _
  aesop

theorem chain_map_succ_right (i j : ℕ) (hij : i ≤ j) :
    (chain f i (j + 1) (Nat.le_trans hij (Nat.le_succ j))).map =
      (f j).map.comp (chain f i j hij).map := by
  have he : chain f i _ (Nat.le_trans hij (Nat.le_succ j)) =
      _ :=
    Nat.leRecOn_succ  hij _
  aesop

theorem chain_map_step (i j : ℕ) (hij : i + 1 ≤ j) :
    (chain f i j (Nat.le_trans (Nat.le_succ i) hij)).map =
      (chain f (i + 1) j hij).map.comp (f i).map := by
  induction hij with
  | refl =>
      rw [chain_map_self, chain_map_succ_right f i i le_rfl, chain_map_self]
      rfl
  | @step j hij ih =>
      rw [chain_map_succ_right f i j (Nat.le_trans (Nat.le_succ i) hij),
        chain_map_succ_right f _ j hij, ih]
      rfl

end CWCellEmbedding

theorem hasChain_of_successive_cellEmbeddings {K : ℕ → TwoComplex}
    (f : ∀ i, CWCellEmbedding (K i) (K (i + 1))) (n : ℕ)
    (hp : ∀ i, i < n → ∃ x : K (i + 1), x ∉ Set.range (f i).map)
    (hk : ∀ i, i < n → KillsPi2 (f i).map)
    (finite : Bool) (hfin : finite = true → FiniteCells (K n)) :
    HasChain (K 0) n finite := by
  let e (i : Fin (n + 1))  :=
    CWCellEmbedding.chain f i.val n (Nat.le_of_lt_succ i.isLt)
  apply hasChain_of_cellEmbeddings _ _
    e _ ?_ ?_ (fun i => hk i.val i.isLt) finite hfin
  · grind [CWCellEmbedding.chain_map_step]
  · intro i
    obtain ⟨x, hx⟩ := hp i.val i.isLt
    refine ⟨x, ?_⟩
    rintro ⟨y, hy⟩
    apply hx
    refine ⟨y, (e i.succ).closedEmbedding.injective ?_⟩
    exact (congrArg (fun g  => g y)
      (CWCellEmbedding.chain_map_step f i.val n i.isLt)).symm.trans hy

end Whitehead

end
end
section
/-! Replace the characteristic maps on an embedded subcomplex by the
literal transported maps of its given CW structure. All ambient open and
closed cells, and hence all subcomplexes, remain the same. This removes
the chart-compatibility ambiguity in InitialIdentification. Unverified. -/

noncomputable section
open scoped Classical
open Set Topology Metric
namespace Whitehead.CWCellEmbedding
open FiniteChains
variable {K L : TwoComplex} (e : CWCellEmbedding K L)

def recharacterizationMap (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set L) n) :
    PartialEquiv (Fin n → ℝ) L :=
  if hj : j ∈ Set.range (e.cellIndex n) then
    ClosedEmbeddingCW.imageCharacteristic e.map e.closedEmbedding n (Classical.choose hj)
  else RelCWComplex.map (C := (Set.univ : Set L)) n j

theorem recharacterizationMap_old (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set K) n) :
    recharacterizationMap e n (e.cellIndex n j) =
      ClosedEmbeddingCW.imageCharacteristic e.map e.closedEmbedding n j := by
  simp [recharacterizationMap]

theorem recharacterizationMap_open (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set L) n) :
    recharacterizationMap e n j '' ball 0 1 = CWComplex.openCell (C := (Set.univ : Set L)) n j := by
  by_cases hj : j ∈ Set.range (e.cellIndex n)
  · rw [recharacterizationMap, dif_pos hj, ClosedEmbeddingCW.imageCharacteristic_image]
    change e.map '' CWComplex.openCell  n _ = _
    rw [e.openCell_image, Classical.choose_spec hj]
  · rw [recharacterizationMap, dif_neg hj]
    rfl

theorem image_closedCell (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set K) n) :
    e.map '' CWComplex.closedCell (C := (Set.univ : Set K)) n j =
      CWComplex.closedCell (C := (Set.univ : Set L)) n (e.cellIndex n j) := by
  rw [← CWComplex.closure_openCell_eq_closedCell,
    ← CWComplex.closure_openCell_eq_closedCell, ← e.openCell_image,
    e.closedEmbedding.closure_image_eq]

theorem recharacterizationMap_closed (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set L) n) :
    recharacterizationMap e n j '' closedBall 0 1 =
      CWComplex.closedCell (C := (Set.univ : Set L)) n j := by
  by_cases hj : j ∈ Set.range (e.cellIndex n)
  · rw [recharacterizationMap, dif_pos hj, ClosedEmbeddingCW.imageCharacteristic_image]
    change e.map '' CWComplex.closedCell  n _ = _
    grind [image_closedCell]
  · rw [recharacterizationMap, dif_neg hj]
    rfl

def recharacterizedCW : CWComplex (Set.univ : Set L) where
  cell n := RelCWComplex.cell (Set.univ : Set L) n
  map := recharacterizationMap e
  source_eq := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      apply ClosedEmbeddingCW.imageCharacteristic_source <;> assumption
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.source_eq n j
  continuousOn := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      apply ClosedEmbeddingCW.imageCharacteristic_continuousOn <;> assumption
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.continuousOn n j
  continuousOn_symm := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      apply ClosedEmbeddingCW.imageCharacteristic_continuousOn_symm <;> assumption
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.continuousOn_symm n j
  pairwiseDisjoint' := by
    intro a _ b _ hab
    change Disjoint (recharacterizationMap e a.1 a.2 '' ball 0 1)
      (recharacterizationMap e b.1 b.2 '' ball 0 1)
    rw [recharacterizationMap_open, recharacterizationMap_open]
    apply RelCWComplex.disjoint_openCell_of_ne <;> assumption
  mapsTo' := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · let k := Classical.choose hj
      obtain ⟨I, hI⟩ := CWComplex.mapsTo'  n k
      refine ⟨fun m => (I m).map (e.cellIndex m), ?_⟩
      intro x hx
      obtain ⟨m, hm, a, ha, hy⟩ := by simpa only [Set.mem_iUnion] using hI hx
      simp only [Set.mem_iUnion]
      refine ⟨m, hm, e.cellIndex m a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
      rw [recharacterizationMap_closed, ← image_closedCell]
      refine ⟨_, hy, ?_⟩
      rw [recharacterizationMap, dif_pos hj]
      rfl
    · obtain ⟨I, hI⟩ := CWComplex.mapsTo'  n j
      refine ⟨I, ?_⟩
      intro x hx
      simp only [recharacterizationMap_closed]
      rw [recharacterizationMap, dif_neg hj]
      exact hI hx
  closed' := by
    intro A hA hclosed
    apply (CWComplex.closed Set.univ A hA).mpr
    simp_all [recharacterizationMap_closed]
  union' := by
    simp  [recharacterizationMap_closed]
    exact CWComplex.union

def recharacterizedComplex : TwoComplex where
  space := L
  topology := L.topology
  hausdorff := L.hausdorff
  cw := recharacterizedCW e
  connected := L.connected
  dimension := L.dimension

def recharacterizedSubcomplex (D : CWComplex.Subcomplex (Set.univ : Set L)) :
    CWComplex.Subcomplex (Set.univ : Set (recharacterizedComplex e)) where
  carrier := D.carrier
  I := D.I
  closed' := D.closed
  union' := by
    change ∅ ∪ (⋃ m, ⋃ j : {j // j ∈ D.I m},
      recharacterizationMap e m j.val '' ball 0 1) = D.carrier
    simp only [recharacterizationMap_open]
    exact D.union

def recharacterizedEmbedding : CWCellEmbedding K (recharacterizedComplex e) where
  map := e.map
  closedEmbedding := e.closedEmbedding
  cellIndex := e.cellIndex
  openCell_image n j := (e.openCell_image n j).trans (recharacterizationMap_open e n ((e.cellIndex n) j)).symm

theorem recharacterizedEmbedding_characteristic (n : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set K) n) (x : Fin n → ℝ) :
    @CWComplex.map L L.topology Set.univ (recharacterizedCW e) n (e.cellIndex n j) x =
      e.map (RelCWComplex.map (C := (Set.univ : Set K)) n j x) := by
  change recharacterizationMap e n _ x = _
  rw [recharacterizationMap_old]
  rfl

end Whitehead.CWCellEmbedding

namespace Whitehead
variable {K L : TwoComplex} (C : CWComplex.Subcomplex (Set.univ : Set L))
  (e : K ≃ₜ (C : Set L)) (he : InitialIdentification C e)

def initialCellEmbedding : CWCellEmbedding K L where
  map := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
  closedEmbedding := C.closed.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
  cellIndex n := {
    toFun := fun j => (Classical.choose (he n) j).val
    inj' := fun _ _ hjk => (Classical.choose (he n)).injective (Subtype.ext hjk) }
  openCell_image n j := Classical.choose_spec (he n) j

theorem initialCellEmbedding_range : Set.range (initialCellEmbedding C e he).map = C := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    simp [initialCellEmbedding]
  · intro hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end Whitehead

end
end
namespace FiniteChains.Comb
/-! The part of a chain which lies in one copy of a subcomplex. -/

theorem apply_eq_zero_of_single {A B : Type*} (d : (B →₀ ℤ) →ₗ[ℤ] A →₀ ℤ) {e : A} {w : B →₀ ℤ}
    (hw : ∀ t, w t ≠ 0 → d (Finsupp.single t 1) e = 0) : d w e = 0 := by
  have h : d w = ∑ t ∈ w.support, w t • d (Finsupp.single t 1) := by
    conv_lhs => rw [← w.sum_single, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [← map_smul]; simp
  rw [h, Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun t ht => by simp [hw t (Finsupp.mem_support_iff.1 ht)]

/-- Restrict a chain to one copy. If its boundary vanishes on the cells `N`, and the remaining
cells have no boundary among the cells `N` of the copy, the same holds for the restriction. -/
theorem exists_restrict {A B A' B' : Type*} {d : (B →₀ ℤ) →ₗ[ℤ] A →₀ ℤ}
    {d' : (B' →₀ ℤ) →ₗ[ℤ] A' →₀ ℤ} {a : A' → A} {b : B' → B} (hb : Function.Injective b)
    (hd : ∀ c, d (c.mapDomain b) = (d' c).mapDomain a) {N : A → Prop} {c : B →₀ ℤ}
    (hs : ∀ t, c t ≠ 0 → t ∉ Set.range b → ∀ x, N (a x) → d (Finsupp.single t 1) (a x) = 0)
    (hz : ∀ e, N e → d c e = 0) :
    ∃ c' : B' →₀ ℤ, (∀ x, c' x = c (b x)) ∧ ∀ e, N e → d (c'.mapDomain b) e = 0 := by
  refine ⟨c.comapDomain b hb.injOn, fun x => rfl, fun e he => ?_⟩
  by_cases h : e ∈ Set.range a
  · obtain ⟨x, rfl⟩ := h
    have h1 := apply_eq_zero_of_single d (e := a x) (w := c - (c.comapDomain b hb.injOn).mapDomain b)
      fun t ht => by
        by_cases h : t ∈ Set.range b
        · obtain ⟨y, rfl⟩ := h
          simp [Finsupp.mapDomain_apply_of_injective hb] at ht
        · exact hs t (by simpa [Finsupp.mapDomain_of_notMem_range _ _ h] using ht) h x he
    rwa [map_sub, Finsupp.sub_apply, hz _ he, zero_sub, neg_eq_zero] at h1
  · rw [hd, Finsupp.mapDomain_of_notMem_range _ _ h]

variable {X Y : Complex2.{u}}

theorem bdry1_mem_range (f : Hom Y X) {e : Y.E} {v : X.V}
    (h : bdry1 X (Finsupp.single (f.onE e) 1) v ≠ 0) : v ∈ Set.range f.onV := by
  by_contra hn
  apply h
  rw [← Finsupp.mapDomain_single (f := f.onE)]
  change bdry1 X (chain1 f _) v = 0
  rw [bdry1_chain1]
  exact Finsupp.mapDomain_of_notMem_range _ _ hn

theorem bdry2_mem_range (f : Hom Y X) {t : Y.F} {e : X.E}
    (h : bdry2 X (Finsupp.single (f.onF t) 1) e ≠ 0) : e ∈ Set.range f.onE := by
  by_contra hn
  apply h
  rw [← Finsupp.mapDomain_single (f := f.onF)]
  change bdry2 X (chain2 f _) e = 0
  rw [bdry2_chain2]
  exact Finsupp.mapDomain_of_notMem_range _ _ hn

namespace DeckAction
variable {G : Type v} [Group G] (D : DeckAction X G) (g : G)

theorem cellHom_injective_E : Function.Injective (D.cellHom g).onE :=
  Function.LeftInverse.injective (g := D.smulE g⁻¹) fun e => by
    rw [cellHom, ← D.mul_smulE, inv_mul_cancel, D.one_smulE]

theorem cellHom_injective_F : Function.Injective (D.cellHom g).onF :=
  Function.LeftInverse.injective (g := D.smulF g⁻¹) fun e => by
    rw [cellHom, ← D.mul_smulF, inv_mul_cancel, D.one_smulF]

end DeckAction
end FiniteChains.Comb
namespace FiniteChains.Comb.RegularCoverLabels
open scoped Classical
section
/-! Actual group-valued sheet coordinates of a regular cellular covering.
Edge compatibility of its deck maps is recorded explicitly: the older
`IsRegular` predicate only records compatibility on vertices. A deck map
of a genuine topological covering has both properties. Unverified source. -/

variable {D K : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)

def sectionV (v : K.V) : D.V := Classical.choose (hp.surjV v)
theorem sectionV_spec (v : K.V) : p.onV (sectionV p hp v) = v := Classical.choose_spec (hp.surjV v)

def sheet (d : D.V) : Q := Classical.choose
  (hr.simply_transitive (sectionV p hp (p.onV d)) d (sectionV_spec p hp (p.onV d)))

theorem sheet_spec (d : D.V) : a.smulV (sheet p hp a hr d) (sectionV p hp (p.onV d)) = d :=
  (Classical.choose_spec (hr.simply_transitive _ d
    (sectionV_spec p hp _))).1

theorem sheet_unique (d : D.V) (q : Q)
    (hq : a.smulV q (sectionV p hp (p.onV d)) = d) : q = sheet p hp a hr d :=
  (Classical.choose_spec (hr.simply_transitive _ d
    (sectionV_spec p hp _))).2 q hq

theorem sheet_deck (q : Q) (d : D.V) :
    sheet p hp a hr (a.smulV q d) = q * sheet p hp a hr d := by
  symm
  apply sheet_unique
  rw [hr.compat, a.mul_smulV, sheet_spec]

theorem sheet_fibre_injective {d e : D.V} (hf : p.onV d = p.onV e)
    (hs : sheet p hp a hr d = sheet p hp a hr e) : d = e := by
  grind [sheet_spec]

def liftGerm (e : K.E) : D.E × Bool := Classical.choose
  (exists_unique_liftGerm hp (sectionV p hp (K.src e))
    (eb := (e, true)) (sectionV_spec p hp (K.src e)).symm)

theorem liftGerm_spec (e : K.E) :
    germSrc D.src D.tgt (liftGerm p hp e) = sectionV p hp (K.src e) ∧
      (p.onE (liftGerm p hp e).1, (liftGerm p hp e).2) = (e, true) :=
  (Classical.choose_spec (exists_unique_liftGerm hp _
    (eb := (e, true)) (sectionV_spec p hp _).symm)).1

def liftEdge (e : K.E) : D.E := (liftGerm p hp e).1
theorem liftEdge_source (e : K.E) : D.src (liftEdge p hp e) = sectionV p hp (K.src e) := by
  grind [liftGerm_spec, liftEdge, germSrc]
theorem liftEdge_projection (e : K.E) : p.onE (liftEdge p hp e) = e :=
  congrArg Prod.fst (liftGerm_spec p hp e).2

def edge (e : K.E) : Q := sheet p hp a hr (D.tgt (liftEdge p hp e))

include he in
theorem edge_projection (e : D.E) :
    edge p hp a hr (p.onE e) = (sheet p hp a hr (D.src e))⁻¹ * sheet p hp a hr (D.tgt e) := by
  have h := congrArg (fun e => sheet p hp a hr (D.tgt e)) (by
    have h := liftGerm_unique hp
      (x := (a.smulE (sheet p hp a hr _) (liftEdge p hp _), true))
      (y := (e, true)) (by
        change D.src _ = D.src e
        rw [a.src_smul, liftEdge_source, p.src_onE, sheet_spec]) rfl (by
        simp_all [liftEdge_projection])
    grind : a.smulE (sheet p hp a hr (D.src e)) (liftEdge p hp (p.onE e)) = e)
  rw [a.tgt_smul, sheet_deck] at h
  change _ * edge p hp a hr _ =
    _ at h
  rw [← h]
  group

include he in
theorem read_projected_path {l : List (D.E × Bool)} {d e : D.V}
    (hl : IsPath D.src D.tgt l d e) :
    EdgeLabels.read (edge p hp a hr) (mapPath p l) =
      (sheet p hp a hr d)⁻¹ * sheet p hp a hr e := by
  rw [EdgeLabels.read_mapPath]
  exact EdgeLabels.read_potential _ _ (edge_projection p hp a hr he) hl

include he in
theorem edge_rel (f : K.F) : EdgeLabels.read (edge p hp a hr) (K.att f) = 1 := by
  obtain ⟨g, ⟨hg, hb⟩, _⟩ := exists_unique_liftCell hp f
    (sectionV_spec p hp _).symm
  have h := read_projected_path p hp a hr he (D.att_isLoop g)
  rw [mapPath_att, hg] at h
  simpa using h

end
end FiniteChains.Comb.RegularCoverLabels
