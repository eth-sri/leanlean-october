module

public import RequestProject.AttachingHomotopy
public import RequestProject.Normalization

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace Whitehead

section

open scoped unitInterval Topology

/-! General topological covering/pi2 results moved unchanged from Solution. -/

/-- Covering maps reflect based homotopies of two-dimensional loops. -/
theorem mapSquare_homotopic_iff_of_covering {E X : Type}
    [TopologicalSpace E] [TopologicalSpace X] (p : C(E, X))
    (hp : IsCoveringMap p) {e : E} (a b : GenLoop (Fin 2) E e) :
    GenLoop.Homotopic (mapSquare p a) (mapSquare p b) ↔ GenLoop.Homotopic a b := (hp.homotopicRel_iff_comp (S := Cube.boundary (Fin 2))
    ⟨fun _ => 0, ⟨0, Or.inl rfl⟩,
      (GenLoop.boundary a _ ⟨0, Or.inl rfl⟩).trans (GenLoop.boundary b _ ⟨0, Or.inl rfl⟩).symm⟩).symm

theorem mapSquare_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {p q : GenLoop (Fin 2) X x}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (mapSquare f p) (mapSquare f q) :=
  h.comp_continuousMap f

@[simp] theorem mapSquare_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) x : mapSquare f (GenLoop.const (x := x)) = GenLoop.const := rfl

/-- The continuous map induced on Mathlib's topological second homotopy quotient. -/
def pi2Map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) x : HomotopyGroup (Fin 2) X x → HomotopyGroup (Fin 2) Y (f x) :=
  Quotient.map (mapSquare f) fun _ _ h => mapSquare_homotopic f h

/-- Radial contraction of the square, used to construct covering lifts directly. -/
def radialSquare : C(I × (Fin 2 → I), Fin 2 → I) where
  toFun ta i := ta.1 * ta.2 i
  continuous_toFun := continuous_pi fun i =>
    (continuous_fst.subtype_val.mul
      (((continuous_apply i).comp continuous_snd).subtype_val)).subtype_mk _

/-- A based square lifts through a covering map, including its constant boundary. -/
theorem exists_mapSquare_lift {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hp : IsCoveringMap p) e q :
    ∃ a : GenLoop (Fin 2) E e, mapSquare p a = q := by
  let z : Fin 2 → I := fun _ => 0
  have hz : z ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  let H := q.1.comp radialSquare
  have H0 : ∀ t, H (0, t) = p e := by
    intro t
    change q (fun i => 0 * t i) = p e
    simpa only [zero_mul] using GenLoop.boundary q z hz
  let F := hp.liftHomotopy H (ContinuousMap.const _ e) H0
  let G := F.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩
  have hG : ∀ t, p (G t) = q t := by
    intro t
    have he := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (1, t)
    change p (F (1, t)) = q fun i => 1 * t i at he
    simp only [one_mul] at he
    exact he

  have hbase : G z = e := by
    have he := hp.const_of_comp
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t s => by
        have ht := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (t, z)
        have hs := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (s, z)
        change p (F (t, z)) = q fun i => t * z i at ht
        change p (F (s, z)) = q fun i => s * z i at hs
        simp only [z, mul_zero] at ht hs
        exact ht.trans hs.symm) 1 0
    exact he.trans (hp.liftHomotopy_zero H (ContinuousMap.const _ e) H0 z)
  have hboundary : ∀ t ∈ Cube.boundary (Fin 2), G t = e := by
    intro t ht
    have he := hp.constOn_of_comp square_boundary_isPreconnected G.continuous.continuousOn
      (fun a ha b hb => (hG a).trans
        ((GenLoop.boundary q a ha).trans ((GenLoop.boundary q b hb).symm.trans (hG b).symm)))
      ht hz
    exact he.trans hbase
  refine ⟨⟨G, hboundary⟩, ?_⟩
  apply GenLoop.ext
  exact hG

theorem mapSquare_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) g {x : X}
    (a : GenLoop (Fin 2) X x) :
    mapSquare (f.comp g) a = mapSquare f (mapSquare g a) := rfl

/-- The square-map formulation in the challenge is exactly the zero-map condition on
Mathlib's topological homotopy group, not an auxiliary algebraic substitute. -/
theorem killsPi2_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : KillsPi2 f ↔ ∀ x z, pi2Map f x z = 1 := by
  constructor
  · intro h x z
    induction z using Quotient.inductionOn with
    | _ p => exact Quotient.sound (h x p)
  · intro h x p
    exact Quotient.exact (h x (Quotient.mk _ p))

/-- Postcomposing with a covering reflects the zero-map condition on `π₂`. -/
theorem killsPi2_covering_postcomp_iff {Y E X : Type}
    [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace X]
    (f : C(Y, E)) (p : C(E, X)) (hp : IsCoveringMap p) :
    KillsPi2 (p.comp f) ↔ KillsPi2 f := by
  constructor
  · intro h y a
    apply (mapSquare_homotopic_iff_of_covering p hp (mapSquare f a) GenLoop.const).mp
    exact h y a
  · intro h y a
    exact mapSquare_homotopic p (h y a)

/-- Surjective coverings also reflect the zero-map condition when precomposed. -/
theorem killsPi2_covering_precomp_iff {E X Y : Type}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(E, X)) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (f : C(X, Y)) : KillsPi2 (f.comp p) ↔ KillsPi2 f := by
  constructor
  · intro h x q
    obtain ⟨e, rfl⟩ := hs x
    obtain ⟨a, ha⟩ := exists_mapSquare_lift p hp e q
    have he := h e a
    change GenLoop.Homotopic (mapSquare f (mapSquare p a)) GenLoop.const at he
    simp_all
  · intro h e a
    exact h (p e) (mapSquare p a)

end

section

open scoped Topology
variable {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]

/-! The concrete topological pullback of a covering map. Its covering
charts and deck homeomorphisms are constructed from those of the given
cover, with no connectedness premise on the pullback. -/

def CoverPullback (f : C(X, Y)) (p : C(D, Y)) :=
  {z : X × D // f z.1 = p z.2}

instance (f : C(X, Y)) (p : C(D, Y)) : TopologicalSpace (CoverPullback f p) :=
  inferInstanceAs (TopologicalSpace {z : X × D // f z.1 = p z.2})

def coverPullbackProjection (f : C(X, Y)) (p : C(D, Y)) : C(CoverPullback f p, X) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

def coverPullbackMap (f : C(X, Y)) (p : C(D, Y)) : C(CoverPullback f p, D) :=
  ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩

theorem coveringChart_inverse_projection {F : Type} [TopologicalSpace F]
    (p : C(D, Y)) U (e : p ⁻¹' U ≃ₜ U × F)
    (he : ∀ d, (e d).1.val = p d.val) u i :
    p (e.symm (u, i)).val = u.val :=
  (he (e.symm (u, i))).symm.trans
    (congrArg (fun w : U × F => w.1.val) (e.apply_symm_apply (u, i)))

def coverPullbackLocalChart {F : Type} [TopologicalSpace F]
    (f : C(X, Y)) (p : C(D, Y)) U (e : p ⁻¹' U ≃ₜ U × F)
    (he : ∀ d, (e d).1.val = p d.val) :
    (coverPullbackProjection f p) ⁻¹' (f ⁻¹' U) ≃ₜ (f ⁻¹' U) × F where
  toFun z := (⟨z.val.val.1, z.property⟩,
    (e ⟨z.val.val.2, by
      change p z.val.val.2 ∈ U
      rw [← z.val.property]
      exact z.property⟩).2)
  invFun w := ⟨⟨(w.1.val, (e.symm (⟨f w.1.val, w.1.property⟩, w.2)).val),
    (coveringChart_inverse_projection p U e he ⟨f w.1.val, w.1.property⟩ w.2).symm⟩,
    w.1.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    let d : p ⁻¹' U := ⟨z.val.val.2, by
      change p z.val.val.2 ∈ U
      rw [← z.val.property]
      exact z.property⟩
    have hd : (⟨f z.val.val.1, z.property⟩, (e d).2) = e d := by
      grind
    change (e.symm (⟨f z.val.val.1, z.property⟩, (e d).2)).val = d.val
    rw [hd, e.symm_apply_apply]
  right_inv w := by
    refine Prod.ext rfl ?_
    exact congrArg (fun v : U × F => v.2)
      (e.apply_symm_apply (⟨f w.1.val, w.1.property⟩, w.2))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coverPullbackProjection_isCoveringMap (f : C(X, Y)) (p : C(D, Y))
    (hp : IsCoveringMap p) : IsCoveringMap (coverPullbackProjection f p) := by
  intro x
  obtain ⟨hdisc, U, hx, hU, _, e, he⟩ := hp (f x)
  have h : IsEvenlyCovered (coverPullbackProjection f p) x (p ⁻¹' {f x}) := by
    refine ⟨hdisc, f ⁻¹' U, hx, hU.preimage f.continuous,
      (hU.preimage f.continuous).preimage (coverPullbackProjection f p).continuous,
      coverPullbackLocalChart f p U e he, ?_⟩
    exact fun _ => rfl
  exact h.to_isEvenlyCovered_preimage

theorem coverPullbackProjection_surjective (f : C(X, Y)) (p : C(D, Y))
    (hp : Function.Surjective p) : Function.Surjective (coverPullbackProjection f p) := by
  intro x
  obtain ⟨d, hd⟩ := hp (f x)
  exact ⟨⟨(x, d), hd.symm⟩, rfl⟩

def coverPullbackDeck (f : C(X, Y)) p
    (h : D ≃ₜ D) (hh : ∀ d, p (h d) = p d) : CoverPullback f p ≃ₜ CoverPullback f p where
  toFun z := ⟨(z.val.1, h z.val.2), z.property.trans (hh z.val.2).symm⟩
  invFun z := ⟨(z.val.1, h.symm z.val.2), z.property.trans (by
    grind [h.apply_symm_apply])⟩
  left_inv z := by
    simp
  right_inv z := by
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coverPullbackProjection_regular (f : C(X, Y)) (p : C(D, Y))
    (hp : Regular p) : Regular (coverPullbackProjection f p) := by
  intro a b hab
  have hpab :=
    a.property.symm.trans ((congrArg f hab).trans b.property)
  obtain ⟨h, hh, he⟩ := hp a.val.2 b.val.2 hpab
  refine ⟨coverPullbackDeck f p h hh, fun _ => rfl, ?_⟩
  apply Subtype.ext
  exact Prod.ext hab he

def coverPullbackIdentity (p : C(D, Y)) : CoverPullback (ContinuousMap.id Y) p ≃ₜ D where
  toFun := coverPullbackMap (ContinuousMap.id Y) p
  invFun d := ⟨(p d, d), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  right_inv _ := rfl
  continuous_toFun := (coverPullbackMap (ContinuousMap.id Y) p).continuous
  continuous_invFun := (p.continuous.prodMk continuous_id).subtype_mk _

def coverPullbackComposition {Z : Type} [TopologicalSpace Z]
    (f : C(X, Y)) g (p : C(D, Z)) :
    CoverPullback f (coverPullbackProjection g p) ≃ₜ CoverPullback (g.comp f) p where
  toFun z := ⟨(z.val.1, z.val.2.val.2),
    (congrArg g z.property).trans z.val.2.property⟩
  invFun z := ⟨(z.val.1, ⟨(f z.val.1, z.val.2), z.property⟩), rfl⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact Prod.ext z.property rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end

open scoped unitInterval Topology

section
variable {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]

/-! Pullbacks along homotopic maps are homeomorphic by covering path
transport. Pullback along a homotopy equivalence preserves the homotopy
type of the total space. All maps use actual homotopy lifts. -/

def coverPullbackHomotopyLift {f₀ f₁ : C(X, Y)} (p : C(D, Y)) (hp : IsCoveringMap p)
    (H : f₀.Homotopy f₁) : C(I × CoverPullback f₀ p, D) :=
  hp.liftHomotopy
    (H.toContinuousMap.comp ⟨fun tz => (tz.1, tz.2.val.1),
      continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))⟩)
    (coverPullbackMap f₀ p) fun z => (H.apply_zero z.val.1).trans z.property

theorem coverPullbackHomotopyLift_lifts {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    hp (H : f₀.Homotopy f₁) t z :
    p (coverPullbackHomotopyLift p hp H (t, z)) = H (t, z.val.1) :=
  congrFun (hp.liftHomotopy_lifts ..) (t, z)

@[simp] theorem coverPullbackHomotopyLift_zero {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    hp (H : f₀.Homotopy f₁) z :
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
    hp (H : f₀.Homotopy f₁) z :
    coverPullbackTransport p hp H.symm (coverPullbackTransport p hp H z) = z := by
  let z₁ := coverPullbackTransport p hp H z
  let R := fun t => coverPullbackHomotopyLift p hp H (unitInterval.symm t, z)
  let T := fun t => coverPullbackHomotopyLift p hp H.symm (t, z₁)
  have hR : Continuous R := (coverPullbackHomotopyLift p hp H).continuous.comp
    (unitInterval.continuous_symm.prodMk continuous_const)
  have hT : Continuous T := (coverPullbackHomotopyLift p hp H.symm).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hproj : p ∘ R = p ∘ T := by
    funext t
    change p (coverPullbackHomotopyLift p hp H (unitInterval.symm t, z)) =
      p (coverPullbackHomotopyLift p hp H.symm (t, z₁))
    rw [coverPullbackHomotopyLift_lifts, coverPullbackHomotopyLift_lifts]
    rfl
  have hzero : R 0 = T 0 := by
    aesop
  have he := congrFun (hp.eq_of_comp_eq hR hT hproj 0 hzero) 1
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change coverPullbackHomotopyLift p hp H.symm (1, z₁) = z.val.2
  change coverPullbackHomotopyLift p hp H (unitInterval.symm 1, z) =
    coverPullbackHomotopyLift p hp H.symm (1, z₁) at he
  simpa only [unitInterval.symm_one, coverPullbackHomotopyLift_zero] using he.symm

def coverPullbackHomotopyHomeomorph {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) : CoverPullback f₀ p ≃ₜ CoverPullback f₁ p where
  toFun := coverPullbackTransport p hp H
  invFun := coverPullbackTransport p hp H.symm
  left_inv := coverPullbackTransport_symm_apply p hp H
  right_inv z := by
    simpa using coverPullbackTransport_symm_apply p hp H.symm z
  continuous_toFun := (coverPullbackTransport p hp H).continuous
  continuous_invFun := (coverPullbackTransport p hp H.symm).continuous

def coverPullbackMapHomotopy {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    hp H :
    ContinuousMap.Homotopy (coverPullbackMap f₀ p)
      ((coverPullbackMap f₁ p).comp (coverPullbackTransport p hp H)) where
  toContinuousMap := coverPullbackHomotopyLift p hp H
  map_zero_left := coverPullbackHomotopyLift_zero p hp H
  map_one_left _ := rfl

def coverPullbackMapEquivOfHomotopicId f (p : C(D, Y))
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

end

/-! A moving constant boundary can be made stationary by an explicit square collar.
The construction uses no local contractibility or cofibration hypothesis on the target. -/

abbrev Square := Fin 2 → I

def squareOrigin : Square := fun _ => 0

theorem squareOrigin_boundary : squareOrigin ∈ Cube.boundary (Fin 2) :=
  ⟨0, Or.inl rfl⟩

/-- Distance from the nearest face of the square, in its standard coordinates. -/
def squareDepth (z : Square) :=
  min (min (z 0 : ℝ) (1 - z 0)) (min (z 1) (1 - z 1))

theorem squareDepth_nonneg z : 0 ≤ squareDepth z := le_min (le_min (z 0).2.1 (sub_nonneg.mpr (z 0).2.2))
    (le_min (z 1).2.1 (sub_nonneg.mpr (z 1).2.2))

theorem squareDepth_le_coordinate z i :
    squareDepth z ≤ (z i) := by
  fin_cases i
  · exact (min_le_left ..).trans (min_le_left ..)
  · exact (min_le_right ..).trans (min_le_left ..)

theorem squareDepth_le_complement z i :
    squareDepth z ≤ 1 - (z i) := by
  fin_cases i
  · exact (min_le_left ..).trans (min_le_right ..)
  · exact (min_le_right ..).trans (min_le_right ..)

theorem squareDepth_boundary z (hz : z ∈ Cube.boundary (Fin 2)) :
    squareDepth z = 0 := by
  apply le_antisymm _ (squareDepth_nonneg z)
  obtain ⟨i, hi | hi⟩ := hz
  · simpa only [hi, Set.Icc.coe_zero] using squareDepth_le_coordinate z i
  · simpa only [hi, Set.Icc.coe_one, sub_self] using squareDepth_le_complement z i

theorem squareDepth_coordinate z :
    ∃ i : Fin 2, squareDepth z = (z i) ∨ squareDepth z = 1 - (z i) := by
  have hmin (a b : ℝ) : min a b = a ∨ min a b = b := by
    grind
  rcases hmin (min (z 0) (1 - z 0)) (min (z 1) (1 - z 1)) with h | h
  · exact ⟨0, (hmin (z 0) (1 - z 0)).imp (h.trans ·) (h.trans ·)⟩
  · exact ⟨1, (hmin (z 1) (1 - z 1)).imp (h.trans ·) (h.trans ·)⟩

theorem squareDepth_continuous : Continuous squareDepth := by
  unfold squareDepth
  fun_prop

theorem squareCollarDenom_pos (s : I) : 0 < 1 - (s : ℝ) / 2 := by
  grind

/-- The inner square expands to the whole square; points in the collar hit its boundary. -/
def squareCollarExpand (s : I) (z : Square) := fun i =>
  Set.projIcc 0 1 zero_le_one (((z i : ℝ) - s / 4) / (1 - s / 2))

theorem squareCollarExpand_continuous :
    Continuous fun sz : I × Square => squareCollarExpand sz.1 sz.2 := by
  apply continuous_pi
  intro i
  apply continuous_projIcc.comp
  exact (((continuous_apply i).comp continuous_snd).subtype_val.sub
    (continuous_fst.subtype_val.div_const 4)).div
    (continuous_const.sub (continuous_fst.subtype_val.div_const 2))
    fun sz => ne_of_gt (squareCollarDenom_pos sz.1)

theorem squareCollarExpand_zero z : squareCollarExpand 0 z = z := by
  funext i
  simp [squareCollarExpand]

theorem squareCollarExpand_boundary (s : I) z
    (hz : squareDepth z ≤ s / 4) :
    squareCollarExpand s z ∈ Cube.boundary (Fin 2) := by
  obtain ⟨i, hi | hi⟩ := squareDepth_coordinate z
  · refine ⟨i, Or.inl ?_⟩
    apply projIcc_eq_zero.mpr
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith
    · grind
  · refine ⟨i, Or.inr ?_⟩
    apply projIcc_eq_one.mpr
    apply (le_div_iff₀ (squareCollarDenom_pos s)).mpr
    linarith

/-- Time stops at the collar, whose boundary is always at time zero. -/
def squareCollarTime (s : I) (z : Square) : I :=
  ⟨min s (4 * squareDepth z),
    le_min s.2.1 (mul_nonneg (by norm_num) (squareDepth_nonneg z)),
    (min_le_left ..).trans s.2.2⟩

theorem squareCollarTime_continuous :
    Continuous fun sz : I × Square => squareCollarTime sz.1 sz.2 :=
  (continuous_fst.subtype_val.min
    (continuous_const.mul (squareDepth_continuous.comp continuous_snd))).subtype_mk _

theorem squareCollarTime_zero z : squareCollarTime 0 z = 0 := by
  apply Subtype.ext
  exact min_eq_left (mul_nonneg (by norm_num) (squareDepth_nonneg z))

theorem squareCollarTime_boundary s z
    (hz : z ∈ Cube.boundary (Fin 2)) : squareCollarTime s z = 0 := by
  grind [squareCollarTime, squareDepth_boundary]

/-- Constant boundary values are allowed to depend on homotopy time. -/
def SquareConstantBoundary {X : Type*} [TopologicalSpace X] (f : C((Fin 2 → I), X)) :=
  ∀ z ∈ Cube.boundary (Fin 2), f z = f fun _ => 0

/-- A null homotopy with moving but constant boundary gives a based null homotopy.
The first stage inserts a collar. The second contracts the resulting radial path. -/
theorem genLoop_null_of_movingBoundary {X : Type*} [TopologicalSpace X] {x y : X}
    (p : GenLoop (Fin 2) X x)
    (H : ContinuousMap.HomotopyWith p.val (ContinuousMap.const _ y) SquareConstantBoundary) :
    GenLoop.Homotopic p GenLoop.const := by
  let z₀ := squareOrigin
  have hz₀ := squareOrigin_boundary
  let h := H.toContinuousMap.comp
    ⟨fun t => (t, z₀), continuous_id.prodMk continuous_const⟩
  have hzero : h 0 = x := (H.apply_zero z₀).trans (GenLoop.boundary p z₀ hz₀)
  let r : C((Fin 2 → I), I) :=
    ⟨squareCollarTime 1, squareCollarTime_continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  let q : GenLoop (Fin 2) X x := ⟨h.comp r, fun z hz => by
    change h (squareCollarTime 1 z) = x
    rw [squareCollarTime_boundary 1 z hz]
    exact hzero⟩
  have hfirst : GenLoop.Homotopic p q := by
    refine ⟨{
      toFun := fun sz => H (squareCollarTime sz.1 sz.2,
        squareCollarExpand sz.1 sz.2)
      continuous_toFun := H.continuous.comp
        (squareCollarTime_continuous.prodMk squareCollarExpand_continuous)
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro z
      rw [squareCollarTime_zero, squareCollarExpand_zero]
      exact H.apply_zero z
    · intro z
      change H (squareCollarTime 1 z, squareCollarExpand 1 z) =
        H (squareCollarTime 1 z, z₀)
      by_cases hd : 1 ≤ 4 * squareDepth z
      · have ht : squareCollarTime 1 z = 1 := Subtype.ext (min_eq_left hd)
        rw [ht, H.apply_one, H.apply_one]
        rfl
      · apply H.prop
        apply squareCollarExpand_boundary
        have hlt := lt_of_not_ge hd
        change squareDepth z ≤ 1 / 4
        linarith
    · intro s z hz
      change H (squareCollarTime s z, squareCollarExpand s z) = p z
      rw [squareCollarTime_boundary s z hz, H.apply_zero, GenLoop.boundary p z hz]
      exact GenLoop.boundary p _ (squareCollarExpand_boundary s z (by
        rw [squareDepth_boundary z hz]
        exact div_nonneg s.2.1 (by norm_num)))
  have hsecond : GenLoop.Homotopic q GenLoop.const := by
    refine ⟨{
      toFun := fun sz => h (unitInterval.symm sz.1 * r sz.2)
      continuous_toFun := h.continuous.comp (by
        apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp
          (unitInterval.continuous_symm.comp continuous_fst)).mul
            (continuous_subtype_val.comp (r.continuous.comp continuous_snd)))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro z
      change h (unitInterval.symm 0 * r z) = h (r z)
      simp
    · intro z
      change h (unitInterval.symm 1 * r z) = x
      simpa using hzero
    · intro s z hz
      change h (unitInterval.symm s * squareCollarTime 1 z) = h (squareCollarTime 1 z)
      rw [squareCollarTime_boundary 1 z hz, mul_zero]
  exact hfirst.trans hsecond

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! Invariance of the challenge's actual based-square zero condition under ordinary
homotopies and homotopy equivalences. Base points need not be fixed by the homotopies. -/

theorem killsPi2_precompose (f : C(X, Y)) (g : C(Y, Z)) (hg : KillsPi2 g) :
    KillsPi2 (g.comp f) := fun x p => hg (f x) (mapSquare f p)

theorem killsPi2_postcompose (f : C(X, Y)) (g : C(Y, Z)) (hf : KillsPi2 f) :
    KillsPi2 (g.comp f) := fun x p => mapSquare_homotopic g (hf x p)

/-- An ordinary homotopy preserves the vanishing of the induced second homotopy map. -/
theorem killsPi2_of_homotopic {f g : C(X, Y)} (hfg : f.Homotopic g)
    (hg : KillsPi2 g) : KillsPi2 f := by
  obtain ⟨H⟩ := hfg
  intro x p
  obtain ⟨G⟩ := hg x p
  have hz₀ : (fun _ : Fin 2 => 0) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  let F : ContinuousMap.HomotopyWith (mapSquare f p).val (mapSquare g p).val
      SquareConstantBoundary := {
    toHomotopy := H.compContinuousMap p.val
    prop' := by
      intro t z hz
      change H (t, p z) = H (t, p fun _ => 0)
      simp_all [GenLoop.boundary] }
  let G' : ContinuousMap.HomotopyWith (mapSquare g p).val
      (ContinuousMap.const _ (g x)) SquareConstantBoundary := {
    toHomotopy := G.toHomotopy
    prop' := by
      intro t z hz
      simpa [G.eq_fst t hz, G.eq_fst t hz₀] using (GenLoop.boundary (mapSquare g p) z hz).trans (GenLoop.boundary (mapSquare g p) _ hz₀).symm }
  exact genLoop_null_of_movingBoundary (mapSquare f p) (F.trans G')

theorem killsPi2_homotopic_iff {f g : C(X, Y)} (hfg : f.Homotopic g) :
    KillsPi2 f ↔ KillsPi2 g :=
  ⟨killsPi2_of_homotopic hfg.symm, killsPi2_of_homotopic hfg⟩

/-- A homotopy equivalence in the target reflects the based-square zero condition. -/
theorem killsPi2_homotopyEquiv_postcomp_iff (e : ContinuousMap.HomotopyEquiv Y Z)
    (f : C(X, Y)) : KillsPi2 (e.toFun.comp f) ↔ KillsPi2 f := by
  constructor
  · intro h
    have hk := killsPi2_postcompose (e.toFun.comp f) e.invFun h
    change KillsPi2 ((e.invFun.comp e.toFun).comp f) at hk
    have hh := e.left_inv.comp (ContinuousMap.Homotopic.refl f)
    exact (killsPi2_homotopic_iff hh).mp hk
  · exact killsPi2_postcompose f e.toFun

/-- A homotopy equivalence in the source reflects the based-square zero condition. -/
theorem killsPi2_homotopyEquiv_precomp_iff (e : ContinuousMap.HomotopyEquiv X Y)
    (f : C(Y, Z)) : KillsPi2 (f.comp e.toFun) ↔ KillsPi2 f := by
  constructor
  · intro h
    have hk := killsPi2_precompose e.invFun (f.comp e.toFun) h
    change KillsPi2 (f.comp (e.toFun.comp e.invFun)) at hk
    have hh := (ContinuousMap.Homotopic.refl f).comp e.right_inv
    exact (killsPi2_homotopic_iff hh).mp hk
  · exact killsPi2_precompose e.toFun f

/-- The zero condition is transported across a homotopy-commutative square whose
vertical maps are genuine homotopy equivalences. -/
theorem killsPi2_homotopyEquiv_square_iff {X' Y' : Type}
    [TopologicalSpace X'] [TopologicalSpace Y']
    (e : ContinuousMap.HomotopyEquiv X X') (d : ContinuousMap.HomotopyEquiv Y Y')
    f g
    (h : (g.comp e.toFun).Homotopic (d.toFun.comp f)) :
    KillsPi2 g ↔ KillsPi2 f := by
  rw [← killsPi2_homotopyEquiv_precomp_iff e g]
  rw [killsPi2_homotopic_iff h]
  exact killsPi2_homotopyEquiv_postcomp_iff d f

end Whitehead

namespace FiniteChains.PathSubdivision

open Set Topology
open scoped unitInterval

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Finite path subdivisions subordinate to open covers -/

def intervalPath (a b : unitInterval) : Path a b where
  toFun s := ⟨(1 - s) * a + s * b,by
    have hs := sub_nonneg.mpr s.property.2
    constructor
    · exact add_nonneg (mul_nonneg hs a.property.1) (mul_nonneg s.property.1 b.property.1)
    · have h1 := mul_le_mul_of_nonneg_left a.property.2 hs
      have h2 := mul_le_mul_of_nonneg_left b.property.2 s.property.1
      nlinarith⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem intervalPath_range {a b : unitInterval} (hab : a ≤ b) s :
    intervalPath a b s ∈ Set.Icc a b := by
  change a ≤ (intervalPath a b s) ∧ (intervalPath a b s) ≤ b
  change a ≤ (1 - (s : ℝ)) * a + s * b ∧
    (1 - (s : ℝ)) * a + s * b ≤ b
  have h1 := mul_nonneg s.property.1 (sub_nonneg.mpr (show a ≤ b from hab))
  have h2 := mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr (show a ≤ b from hab))
  constructor <;> nlinarith

theorem interval_simplyConnected : SimplyConnectedSpace unitInterval := by
  letI : ContractibleSpace unitInterval := (convex_Icc 0 1).contractibleSpace
    ⟨0,by simp⟩
  infer_instance

variable {X : Type u} [TopologicalSpace X] {x y : X}

def cut (p : Path x y) a b :=
  (intervalPath a b).map p.continuous

theorem cut_range (p : Path x y) {a b : unitInterval} (hab : a ≤ b) :
    Set.range (cut p a b) ⊆ p '' Set.Icc a b := by
  rintro z ⟨s,rfl⟩
  exact ⟨intervalPath a b s,intervalPath_range hab s,rfl⟩

theorem cut_trans_homotopic (p : Path x y) a b c :
    ((cut p a b).trans (cut p b c)).Homotopic (cut p a c) := by
  letI := interval_simplyConnected
  have h := (SimplyConnectedSpace.paths_homotopic
    ((intervalPath a b).trans (intervalPath b c)) (intervalPath a c)).map p.toContinuousMap
  simp_all [Path.map_trans, Path.coe_toContinuousMap, cut]

theorem cut_self_homotopic (p : Path x y) a :
    (Path.refl (p a)).Homotopic (cut p a a) := by
  letI := interval_simplyConnected
  have h := (SimplyConnectedSpace.paths_homotopic (Path.refl a) (intervalPath a a)).map p.toContinuousMap
  assumption

theorem cut_zero_one_homotopic (p : Path x y) :
    (cut p 0 1).Homotopic (p.cast p.source p.target) := by
  letI := interval_simplyConnected
  have h := (SimplyConnectedSpace.paths_homotopic (intervalPath 0 1) Path.id).map p.toContinuousMap
  assumption

def concatenateCuts (p : Path x y) (t : ℕ → unitInterval) :
    (N : ℕ) → Path (p (t 0)) (p (t N))
  | 0 => Path.refl _
  | N+1 => (concatenateCuts p t N).trans (cut p (t N) (t (N+1)))

theorem concatenateCuts_homotopic (p : Path x y) t N :
    (concatenateCuts p t N).Homotopic (cut p (t 0) (t N)) := by
  induction N with
  | zero => exact cut_self_homotopic p _
  | succ N ih =>
    exact (ih.hcomp (Path.Homotopic.refl _)).trans (cut_trans_homotopic p ..)

theorem exists_subdivision (p : Path x y) {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hp : ∀ s, ∃ i, p s ∈ U i) :
    ∃ (t : ℕ → unitInterval) (N : ℕ), t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧
      ∀ j < N, ∃ i, Set.range (cut p (t j) (t (j+1))) ⊆ U i := by
  obtain ⟨t,ht0,htm,⟨N,hN⟩,htU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hU i).preimage p.continuous)
      fun s _ => Set.mem_iUnion.mpr (hp s)
  refine ⟨t,N,ht0,hN N le_rfl,htm,?_⟩
  intro j _
  obtain ⟨i,hi⟩ := htU j
  refine ⟨i,?_⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := cut_range p (htm (Nat.le_succ j)) hz
  exact hi hs

end FiniteChains.PathSubdivision

namespace FiniteChains.OpenCoverPaths

open Set Topology CategoryTheory
open scoped unitInterval
variable {X : Type u} [TopologicalSpace X]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Induction over paths subordinate to an open cover -/

theorem property_cast_iff (P : ∀ {a b : X}, Path a b → Prop)
    {a b a' b' : X} p (ha : a' = a) (hb : b' = b) :
    P (p.cast ha hb) ↔ P p := by
  subst a'; subst b'
  rfl

theorem path_induction {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ {a b : X}, Path a b → Prop)
    (hrefl : ∀ a, P (Path.refl a))
    (htrans : ∀ {a b c} (p : Path a b) (q : Path b c), P p → P q → P (p.trans q))
    (hhomotopy : ∀ {a b} {p q : Path a b}, p.Homotopic q → P p → P q)
    (hlocal : ∀ {a b} (p : Path a b), (∃ i, Set.range p ⊆ U i) → P p)
    {a b : X} (p : Path a b) : P p := by
  obtain ⟨t,N,ht0,htN,_,ht⟩ := PathSubdivision.exists_subdivision p U hU
    fun s => hcover (p s)
  have hall : ∀ k ≤ N, P (PathSubdivision.concatenateCuts p t k) := by
    intro k
    induction k with
    | zero => intro _; exact hrefl _
    | succ k ih =>
      intro hk
      exact htrans _ _ (ih (by omega)) (hlocal _ (ht k (by omega)))
  have hend := hhomotopy (PathSubdivision.concatenateCuts_homotopic p t N) (hall N le_rfl)
  rw [ht0,htN] at hend
  have hp := hhomotopy (PathSubdivision.cut_zero_one_homotopic p) hend
  exact (property_cast_iff P p p.source p.target).mp hp

end FiniteChains.OpenCoverPaths

namespace Whitehead

open scoped Topology unitInterval

/-! Homotopy invariance of the acyclic regular covering condition in the
original statement. The covering is the concrete pullback, and its total
space is compared with the original total space by the actual projection. -/

theorem connectedSpace_of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : ConnectedSpace X := by
  let y₀ : Y := Classical.choice inferInstance
  let H := Classical.choice e.left_inv
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨e.invFun y₀, Set.eq_univ_of_forall fun x => ?_⟩
  have hi :=
    (isConnected_range e.invFun.continuous).subset_connectedComponent
      ⟨y₀, rfl⟩ ⟨e.toFun x, rfl⟩
  have hc : Continuous fun t : I => H (t, x) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  have hx :=
    (isConnected_range hc).subset_connectedComponent
      ⟨0, H.apply_zero x⟩ ⟨1, H.apply_one x⟩
  rw [connectedComponent_eq hi]
  exact hx

/-- Pull an actual connected acyclic regular covering back along a homotopy
equivalence of the bases. No local connectedness or CW structure is needed
on the total space of the given covering. -/
theorem hasAcyclicRegularCover_of_homotopyEquiv (K L : TwoComplex)
    (e : ContinuousMap.HomotopyEquiv K L) (h : HasAcyclicRegularCover L) :
    HasAcyclicRegularCover K := by
  obtain ⟨D, tD, p, hp, hsurj, hconn, hreg, hac⟩ := h
  letI := tD
  letI := hconn
  let P := CoverPullback e.toFun p
  let E := coverPullbackMapHomotopyEquiv e p hp
  refine ⟨P, inferInstance, coverPullbackProjection e.toFun p,
    coverPullbackProjection_isCoveringMap e.toFun p hp,
    coverPullbackProjection_surjective e.toFun p hsurj, ?_,
    coverPullbackProjection_regular e.toFun p hreg, ?_⟩
  · exact connectedSpace_of_homotopyEquiv E
  · exact (acyclic_iff_of_homotopyEquiv E).mpr hac

end Whitehead

namespace FiniteChains.CoveringComparison

open Topology
open scoped unitInterval
variable {Y E X : Type} [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace X]
  (r : C(Y, X)) (p : C(E, X)) (hr : IsCoveringMap r) (hp : IsCoveringMap p) (f : C(Y, E))
  (hover : ∀ y, p (f y) = r y)

/-! A continuous map over a covering projection is a homeomorphism if
its fibre map is bijective at points meeting every path component. -/

def fibreMap x : r ⁻¹' {x} → p ⁻¹' {x} :=
  fun y => ⟨f y.val, (hover y.val).trans y.property⟩

theorem fibreMap_monodromy {x x' : X} γ y :
    fibreMap r p f hover x' (hr.monodromy (Path.Homotopic.Quotient.mk γ) y) =
      hp.monodromy (Path.Homotopic.Quotient.mk γ) (fibreMap r p f hover x y) := by
  let Γ := hr.liftPath γ y.val (γ.source.trans y.property.symm)
  have hΓ : f.comp Γ = hp.liftPath γ (f y.val)
      (γ.source.trans ((hover y.val).trans y.property).symm) := by
    apply (hp.eq_liftPath_iff' _).mpr
    constructor
    · funext t
      exact (hover (Γ t)).trans
        (congrFun (hr.liftPath_lifts γ y.val (γ.source.trans y.property.symm)) t)
    · change f (Γ 0) = f y.val
      rw [hr.liftPath_zero]
  apply Subtype.ext
  exact congrArg (fun k : C(unitInterval, E) => k 1) hΓ

include hr hp in
theorem fibreMap_bijective_of_joined {x x' : X} (hxx' : Joined x x')
    (hb : Function.Bijective (fibreMap r p f hover x')) :
    Function.Bijective (fibreMap r p f hover x) := by
  let γ := hxx'.somePath
  let a := hr.monodromy (Path.Homotopic.Quotient.mk γ)
  let b := hp.monodromy (Path.Homotopic.Quotient.mk γ)
  have ha : Function.Bijective a := hr.monodromy_bijective _
  have hb' : Function.Bijective b := hp.monodromy_bijective _
  have hs : ∀ y, fibreMap r p f hover x' (a y) = b (fibreMap r p f hover x y) :=
    fibreMap_monodromy r p hr hp f hover γ
  constructor
  · intro y z hyz
    apply ha.1
    apply hb.1
    rw [hs, hs, hyz]
  · intro e
    obtain ⟨y', hy'⟩ := hb.2 (b e)
    obtain ⟨y, rfl⟩ := ha.2 y'
    refine ⟨y, hb'.1 ?_⟩
    rw [← hs, hy']

theorem bijective_of_fibrewise
    (hfib : ∀ x, Function.Bijective (fibreMap r p f hover x)) : Function.Bijective f := by
  constructor
  · intro y z hyz
    have hz := (hover z).symm.trans
      ((congrArg p hyz).symm.trans (hover y))
    exact congrArg Subtype.val ((hfib (r y)).1
      (show fibreMap r p f hover (r y) ⟨y, rfl⟩ =
        fibreMap r p f hover (r y) ⟨z, hz⟩ from Subtype.ext hyz))
  · intro e
    obtain ⟨y, hy⟩ := (hfib (p e)).2 ⟨e, rfl⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩

include hr hp hover in
theorem isLocalHomeomorph : IsLocalHomeomorph f := by
  have h : (p ∘ f : Y → X) = r := funext hover
  have hc : IsLocalHomeomorph (p ∘ f) := by simpa only [h] using hr.isLocalHomeomorph
  exact hc.of_comp hp.isLocalHomeomorph f.continuous

def homeomorphOfFibrewise
    hfib :=
  (isLocalHomeomorph r p hr hp f hover).toHomeomorphOfBijective
    (bijective_of_fibrewise r p f hover hfib)

end FiniteChains.CoveringComparison
