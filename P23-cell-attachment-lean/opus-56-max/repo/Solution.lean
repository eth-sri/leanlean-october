module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Constructions
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Tactic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Elementwise
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.ContinuousMap.Sigma
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Order.T5
@[expose] public noncomputable section
namespace CellAttachment
abbrev Disk := Subtype fun z : ℂ => ‖z‖ ≤ 1
def boundaryInclusion : C(Circle, Disk) where
  toFun z := ⟨z, le_of_eq z.norm_coe⟩
variable {X : Type u} [TopologicalSpace X] {ι : Type v} (f : ι → C(Circle, X)) (x₀) (γ : ∀ i, Path x₀ (f i 1))
variable (X ι) in
abbrev Raw := X ⊕ Σ _ : ι, Disk
inductive AttachingRel : Raw X ι → Raw X ι → Prop
  | boundary i z : AttachingRel (.inr ⟨i, boundaryInclusion z⟩) (.inl (f i z))
def Space := Quot (AttachingRel f)
instance : TopologicalSpace (Space f) :=
  inferInstanceAs (TopologicalSpace (Quot _))
def quotientMap : C(Raw X ι, Space f) :=
  ⟨Quot.mk _, continuous_quot_mk⟩
def inclusion : C(X, Space f) where
  toFun x := quotientMap f _
  continuous_toFun := (quotientMap f).continuous.comp continuous_inl
abbrev E := {e : Space f × X × C(unitInterval, Space f) // e.2.2 0 = inclusion f e.2.1 ∧ e.2.2 1 = e.1}
def inclusionPi1 : FundamentalGroup X x₀ →* FundamentalGroup (Space f) (inclusion f x₀) :=
  FundamentalGroup.map ..
def circleGenerator : Path (1 : Circle) 1 where
  toFun t := .exp (t * (2 * Real.pi))
  source' := by simp
  target' := by simp
def attachingLoop i :=
  (γ i).trans ((circleGenerator.map (f i).continuous).trans (γ i).symm)
def attachingLoopClass (i : ι) : FundamentalGroup X x₀ := .mk (attachingLoop f x₀ γ i)
def attachingNormalClosure := Subgroup.normalClosure (Set.range (attachingLoopClass f x₀ γ))
instance attachingNormalClosure_normal : (attachingNormalClosure f x₀ γ).Normal := by
  unfold attachingNormalClosure
  infer_instance
def completeStatement :=
  ∀ {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {ι : Type v}
    (f : ι → C(Circle, X)) x₀ γ,
    Function.Surjective (inclusionPi1 f x₀) ∧
    (inclusionPi1 f x₀).ker = attachingNormalClosure f x₀ γ ∧
    ∃ e : _ ⧸ attachingNormalClosure f x₀ γ ≃*
      FundamentalGroup (Space f) _,
      e.toMonoidHom.comp (QuotientGroup.mk' _) =
        inclusionPi1 ..
set_option maxHeartbeats 4000000
open CategoryTheory
theorem two_cell_attachment : completeStatement.{u,v} := by
  classical
  intro X _ _ ι f x₀ γ
  let D (x : FundamentalGroupoid X) : ⟨x₀⟩ ⟶ x := ⟦PathConnectedSpace.somePath ..⟧
  let P : FundamentalGroupoid X ⥤ SingleObj (_ ⧸ attachingNormalClosure f x₀ γ) :=
    { obj := default
      map p := QuotientGroup.mk (inv (D _) ≫ D _ ≫ p ≫ inv (D _) ≫ D _)
      map_comp p q := by
        apply congrArg
        simp }
  let Φ p (hp := by fun_prop) : _ ⧸ _ := P.map (.mk ⟨⟨p, hp⟩, rfl, rfl⟩)
  have pot {K} [TopologicalSpace K] [SimplyConnectedSpace K] (h : C(K, X)) : ∃ c : K → _, ∀ p (hp : Continuous p := by fun_prop), Φ (h <| p ·) = c (p 1) / c (p 0) := by
    let F := FundamentalGroupoid.map h ⋙ P
    use (F.map ⟦PathConnectedSpace.somePath Classical.ofNonempty ·⟧)
    intro p hp
    apply eq_div_of_mul_eq'
    apply (F.map_comp _ ⟦⟨⟨p, hp⟩, rfl, rfl⟩⟧).symm.trans
    apply congrArg
    apply Quotient.sound
    apply SimplyConnectedSpace.paths_homotopic
  have hΦ {x y} (p : Path x y) : Φ p = P.map ⟦p⟧ := by
    cases p
    aesop
  have hc x : Φ (fun _ => x) = 1 := P.map_id _
  have : ContractibleSpace unitInterval := (convex_Icc 0 1).contractibleSpace .of_subtype
  choose θ hθ using (pot <| f · |>.comp Circle.exp)
  let χ i := (quotientMap f).comp (.comp (.mk .inr) (.sigmaMk i))
  let c := ContinuousMap.mk fun x => show E f from ⟨(inclusion f x, x, .const ..), rfl, rfl⟩
  let m i := ContinuousMap.mk fun p : Disk × Circle => show E f from ⟨(χ i p.1, _, .curry (.mk fun p : _ × unitInterval => χ i ⟨AffineMap.lineMap p.1.2.1 p.1.1.1 p.2.1, ((convexOn_univ_norm.convex_le 1).lineMap_mem (by simp) ⟨trivial, p.1.1.2⟩ p.2.2).2⟩) p), by
    simp
    apply Quot.sound
    constructor⟩
  have hm i z : m i (boundaryInclusion z, z) = c (f i z) := by
    ext <;> simp [m, c, boundaryInclusion]
    all_goals
      apply Quot.sound
      constructor
  have hu : ContinuousOn _ _ᶜ := fun (z : Disk) h => (AddCircle.homeomorphCircle'.continuous.continuousAt.comp ((Complex.continuousAt_arg_coe_angle h).comp continuousAt_subtype_val)).continuousWithinAt
  let R : Space f → _ := Quot.lift (Sum.elim (c ·, 1, True, ⊥) fun w => (m w.1 (w.2, .exp w.2.1.arg), if ‖w.2.1‖ < 1 then θ w.1 w.2.1.arg else 1, w.2.1 ≠ 0, fun U : Set _ => w ∈ U ∧ ‖w.2.1‖ < 1)) ?_
  swap
  rintro _ _ ⟨⟩
  simp [← hm, boundaryInclusion]
  rfl
  let S y : E f := ⟨(y, (R y).1.1.2), by rcases y with ⟨_ | _⟩ <;> exact (R (.mk ..)).1.2⟩
  let V y := (R y).2.2.1
  have hV : IsOpen V := ⟨isOpen_univ, isOpen_sigma_iff.2 fun _ => isOpen_ne.preimage continuous_subtype_val⟩
  have hS : ContinuousOn S _ := (continuousOn_open_iff hV).2 fun U hU => ⟨isOpen_univ.inter (hU.preimage c.2), isOpen_sigma_iff.2 (m · |>.2.comp_continuousOn (continuousOn_id.prodMk hu) |>.isOpen_inter_preimage (isOpen_ne.preimage continuous_subtype_val) hU)⟩
  have hO U (hU : IsOpen U) : IsOpen (R · |>.2.2.2 U) := ⟨isOpen_empty, hU.inter (isOpen_sigma_iff.2 fun _ => isOpen_Iio.preimage continuous_subtype_val.norm)⟩
  let ρ y := (R y).2.1
  let Ψ p (hp : Continuous p := by fun_prop) := if h : ∀ s, V _ then Φ _ (hS.comp_continuous hp h).subtype_val.snd.fst else ρ (p 1) / ρ (p 0)
  let Q {y y'} p := ∃ q : Path (S y) (S y'), .mk (q.map continuous_subtype_val.fst) = Path.Homotopic.Quotient.mk p
  have hW p hp (h : ∀ s, (R (p s)).2.2.2 .univ) : Q ⟨⟨p, hp⟩, rfl, rfl⟩ ∧ Ψ p = ρ (p 1) / ρ (p 0) := by
    choose w hw using fun s => show ∃ w, p s = Quot.mk _ (.inr w) by
      specialize h s
      revert h
      rcases p s with ⟨_ | w⟩ <;> aesop
    cases funext hw
    obtain ⟨i, a, ⟨⟩⟩ := ContinuousMap.exists_lift_sigma ⟨w, continuous_def.2 fun U hU => by
      convert (hO U hU).preimage hp
      ext
      symm
      exact and_iff_left (h _).2⟩
    constructor
    use .map (.prod ⟨a, rfl, rfl⟩ (PathConnectedSpace.somePath ..)) (m i).2
    rfl
    apply dite_eq_right_iff.2
    intro h'
    obtain ⟨Γ, h2⟩ := Circle.isCoveringMap_exp.exists_path_lifts ⟨_, hu.comp_continuous a.2 h'⟩ _ rfl
    convert hθ i Γ using 2
    exact congrArg (f i ∘ ·) h2.1.symm
    all_goals
      trans
      exact ite_eq_left (h _).2
      erw [(Circle.exp_eq_exp.1 (congrFun h2.1.symm _)).choose_spec]
      apply Function.Periodic.int_mul
      intro β
      have := hθ i (· * β + 2 * Real.pi)
      have h : P.map (⟦γ i⟧ ≫ ⟦_⟧ ≫ Groupoid.inv ⟦_⟧) = 𝟙 _ := (QuotientGroup.eq_one_iff _).2 (by
        simp [-Groupoid.inv_eq_inv]
        exact Subgroup.subset_normalClosure ⟨i, rfl⟩)
      simp_all [← Category.assoc, cancel_epi_id]
      have := div_eq_one.1 ((hθ i _).symm.trans ((hΦ _).trans h))
      have := hθ i (· * β)
      simp_all
  choose O hO hy hQ hΨ using fun y => show ∃ O, IsOpen O ∧ O y ∧ (∀ {y y'} (p : Path y y'), Set.range p ⊆ O → Q p) ∧
      ∀ q : C(unitInterval × unitInterval, _), (∀ z, O (q z)) → Ψ (q ⟨·, 1⟩) * Ψ (q ⟨0, ·⟩) = Ψ (q ⟨1, ·⟩) * Ψ (q ⟨·, 0⟩) from
    if h : V y then ⟨_, hV, h, fun p h => ⟨p.map' (hS.mono h), rfl⟩, by
      intro q hq
      cases pot ⟨_, (hS.comp_continuous q.2 hq).subtype_val.snd.fst⟩
      simp_all [autoParam, Ψ, continuous_id', continuous_const, Continuous.prodMk_right]⟩
    else ⟨_, hO _ isOpen_univ, by rcases y with ⟨_ | _⟩ <;> aesop, fun p h => by
      have := hW p p.1.2 (Set.range_subset_iff.1 h)
      cases p
      aesop, by
      intros
      simp_all⟩
  have LG {y y'} (p : Path y y') : Q p := by
    have := PreconnectedSpace.induction₂' (Q <| p.subpath · ·) ?_ ⟨fun _ _ _ h h' => ⟨h.choose.trans h'.choose, by simp [h.choose_spec, h'.choose_spec]⟩⟩ 0 1
    cases p
    subst_vars
    simp_all
    intro
    filter_upwards [Set.ordConnectedComponent_mem_nhds.2 (p.continuous.continuousAt.preimage_mem_nhds ((hO _).mem_nhds (hy _)))] with t ht
    constructor <;> apply hQ <;> simpa [Set.ordConnectedComponent, Set.uIcc_comm] using ht
  suffices h : _ ∧ _ from ⟨h.1, h.2, QuotientGroup.liftEquiv _ h.1 h.2.symm, rfl⟩
  constructor
  rintro ⟨p⟩
  obtain ⟨q, h⟩ := LG p
  use ⟦q.map continuous_subtype_val.snd.fst⟧
  exact (Path.Homotopic.Quotient.eq.2 ⟨⟨.mk fun x => (q x.2).1.2.2 x.1, (q · |>.2.1), (q · |>.2.2)⟩, by
    simp
    tauto⟩).trans h
  apply le_antisymm
  rintro ⟨g⟩ hg
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 hg.symm
  obtain ⟨t, h0, hm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self (hO · |>.preimage H.continuous) fun x _ => Set.mem_iUnion_of_mem _ (hy _)
  let k m := Set.Icc.convexComb (t m) (t (m + 1))
  have key j : ∀ w : _ → _, (∀ m, w (t (m + 1)) = Ψ (H ⟨t j, k m ·⟩) * w (t m)) → w 0 = w 1 := by
    induction' j with j h <;> intro w b
    simp [h0, Ψ, hc] at b
    have := Function.Periodic.nat_mul_eq (f := w ∘ t) b n
    simp_all
    simpa using h (fun x => (Ψ (H ⟨k j ·, x⟩))⁻¹ * w x) fun m => by
      have := hΨ _ (.mk fun z => H (k j z.1, k m z.2)) fun z => (ht j m).choose_spec (by grind [Monotone])
      simp_all [k, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  obtain ⟨a, h⟩ := pot g.1
  have := key n a ?_
  have := h id
  simp_all [P]
  assumption
  intro m
  have := h (k m)
  simp_all [k]
  convert eq_mul_of_div_eq this.symm using 2
  apply dite_eq_left
  intro
  trivial
  apply Subgroup.normalClosure_le_normal
  apply Set.range_subset_iff.2
  intro i
  have : Path.Homotopic.Quotient.mk (circleGenerator.map ((inclusion f).2.comp (f i).2)) = .refl _ := Path.Homotopic.Quotient.eq.2 ⟨⟨.mk fun x => (m i (_, circleGenerator x.2)).1.2.2 x.1, fun s => (m i _).2.1, fun s => (m i _).2.2.trans (Quot.sound (.boundary ..))⟩, by
    simp_all [c]
    rfl⟩
  change Path.Homotopic.Quotient.mk _ = .refl _
  simp_all [attachingLoop, Path.map_trans, ← Path.map_symm]
