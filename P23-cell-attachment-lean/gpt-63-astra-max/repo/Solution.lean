/-
Attaching arbitrary families of two-cells, Hatcher Proposition 1.26.
Authors: Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz.
Released under Apache-2.0.
-/
module
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public noncomputable section

namespace CellAttachment
universe u v
open unitInterval Set Function Path.Homotopic Path.Homotopic.Quotient

abbrev Disk := {z : ℂ // ‖z‖ ≤ 1}

def boundaryInclusion : C(Circle, Disk) where
  toFun z := ⟨z, le_of_eq z.norm_coe⟩

abbrev Raw X ι := Sum.{u,v} X (Σ _ : ι, Disk)
variable {X : Type u} [TopologicalSpace X] {ι : Type v} (f : ι → C(Circle, X)) (b) (γ : ∀ i, Path b (f i 1))

inductive AttachingRel : Raw X ι → Raw X ι → Prop
  | boundary i z :
      AttachingRel (.inr ⟨i, boundaryInclusion z⟩) (.inl (f i z))

/-- The adjunction quotient, with the quotient topology. -/
def Space := Quot (AttachingRel f)

instance : TopologicalSpace (Space f) := inferInstanceAs (TopologicalSpace (Quot _))

def quotientMap : C(Raw X ι, Space f) := ⟨Quot.mk _, continuous_quot_mk⟩

def inclusion : C(X, Space f) := ⟨(quotientMap f <| Sum.inl ·), (quotientMap f).continuous.comp continuous_inl⟩

def inclusionPi1 : FundamentalGroup X b →* FundamentalGroup (Space f) (inclusion f b) :=
  FundamentalGroup.map _ b

def circleGenerator : Path (1 : Circle) 1 where
  toFun t := Circle.exp (t * (2 * Real.pi))
  source' := by simp
  target' := by simp


local infixr:65 " ⬝ " => Path.trans

def attachingLoop i :=
  γ i ⬝ (circleGenerator.map (f i).continuous).trans (γ i).symm

def attachingLoopClass : ι → FundamentalGroup X b := (mk <| attachingLoop f b γ ·)

def attachingNormalClosure := Subgroup.normalClosure (range (attachingLoopClass f b γ))

instance attachingNormalClosure_normal : (attachingNormalClosure f b γ).Normal := by
  unfold attachingNormalClosure
  infer_instance

/-- The full arbitrary-family two-cell attachment theorem, including compatibility
of the quotient equivalence with the actual inclusion-induced map. The index
universe and the space universe are independent. -/
def completeStatement :=
  ∀ {X} [TopologicalSpace X] [PathConnectedSpace X] {ι}
    f x₀ γ,
    Function.Surjective (@inclusionPi1.{u,v} X _ ι f x₀) ∧
    (inclusionPi1 f x₀).ker = attachingNormalClosure f x₀ γ ∧
    ∃ e : _ ≃* FundamentalGroup (Space f) (inclusion f x₀),
      e.toMonoidHom.comp (QuotientGroup.mk' (attachingNormalClosure f x₀ γ)) =
        inclusionPi1 f x₀




theorem two_cell_attachment : completeStatement.{u,v} := by
  intro X _ _ ι f b γ
  
  
  /- A choice of direction, continuous except at the center. -/
  let dir := Circle.exp ∘ Complex.arg
  
  have dir_cont {z} (h : z ≠ 0) :=
    AddCircle.homeomorphCircle'.continuous.continuousAt.comp
      (Complex.continuousAt_arg_coe_angle h)
  
  have disk_convex := (convexOn_univ_norm (E := ℂ)).convex_le 1
  simp at disk_convex
  
  let characteristic i := (quotientMap f).comp
    ⟨Sum.inr ∘ Sigma.mk i, continuous_inr.comp continuous_sigmaMk⟩
  
  /- Pair the projected point with the path from its image to the original point. -/
  let ray i :=
    ((f i).comp .snd).prodMk (.curry {
      toFun := fun x : (Disk × Circle) × I => characteristic i
        ⟨_, disk_convex.lineMap_mem x.1.2.norm_coe.le x.1.1.property x.2.property⟩ })
  
  classical
  let q := QuotientGroup.mk' (attachingNormalClosure f b γ)
  let a := Function.update (PathConnectedSpace.somePath b) b (Path.refl b)
  let w p :=
    if hp : Continuous p then
      q ⟦a _ ⬝ Path.mk ⟨p,hp⟩ rfl rfl ⬝ (a _).symm⟧ else 1
  let v i z := w (f i ∘ Circle.path 1 (dir z))
  let data : Space f → _ :=
    let d := (1, boundaryInclusion 1)
    Quot.lift (Sum.elim (fun x => (d,(· = none),x,ContinuousMap.const I (inclusion f x))) fun ⟨i,z⟩ =>
      (if ‖z.val‖ < 1 then (v i z,z) else d,
       Option.rec (z.val ≠ 0) (i = · ∧ ‖z.val‖ < 1), ray i (z,dir z)))
      (by
        rintro _ _ ⟨⟩
        ext (_|_) <;> simp +zetaDelta [boundaryInclusion]
        exact Quot.sound (.boundary ..))
  let patch k y := (data y).2.1 k
  let radial y := (data y).2.2
  obtain ⟨patch_cover,cell⟩ : (∀ y, ∃ k, patch k y) ∧ ∀ {y i}, patch (some i) y →
      let d := data y
      characteristic i d.1.2 = y ∧ d.1.1 = v i d.1.2 ∧ radial y = ray i (d.1.2,dir d.1.2) ∧
        (d.2.1 none → d.1.2.val ≠ 0) := by
    apply forall_and.mp
    rintro ⟨_|_⟩ <;> simp [patch,data,Option.exists, ← imp_iff_not_or]
    aesop

  have patch_open k : IsOpen (patch k) :=
    isOpen_sum_iff.mpr ⟨isOpen_const, isOpen_sigma_iff.mpr fun _ => by
      cases k
      · exact isOpen_ne_fun continuous_subtype_val continuous_const
      apply isOpen_const.inter
      exact isOpen_lt continuous_subtype_val.norm continuous_const⟩
  
  have charts : (∀ i, ContinuousOn (Prod.snd ∘ Prod.fst ∘ data) (patch (some i))) ∧
      ContinuousOn radial (patch none) := by
    constructor
    intro i
    all_goals
      erw [isQuotientMap_quot_mk.continuousOn_isOpen_iff (patch_open _)]
      rintro (x|w) h <;> apply ContinuousAt.continuousWithinAt
      · cases h <;> apply Topology.IsOpenEmbedding.inl.continuousAt_iff.mp <;>
        dsimp +zetaDelta <;> fun_prop
      apply (Topology.IsOpenEmbedding.inr.comp .sigmaMk).continuousAt_iff.mp
    · refine continuousAt_id.congr_of_eventuallyEq ?_
      exact (continuous_subtype_val.norm.continuousAt.eventually_lt continuousAt_const h.2).mono fun _ hw =>
        congrArg Prod.snd (ite_eq_left hw)
    exact (ray w.1).continuous.continuousAt.comp (continuousAt_id.prodMk ((dir_cont h).comp continuousAt_subtype_val))

  /- In the graph of all tracks from X to a varying point on `p`, the choices
  at the subdivision vertices can be joined. The resulting path is the desired
  homotopy (up to reparametrization). -/
  refine ⟨?onto, ?kernel, QuotientGroup.liftEquiv _ ?onto (Eq.symm ?kernel), rfl⟩
  · rintro ⟨p⟩
    have : LocallyPathConnectedSpace I := (convex_Icc _ _).locallyPathConnectedSpace
    obtain ⟨g,hg⟩ := PreconnectedSpace.induction₂ (
        JoinedIn {z | z.2.2 0 = inclusion f z.2.1 ∧ z.2.2 1 = p z.1} on fun t => (t, radial (p t))) (fun x => by
      obtain ⟨k,h⟩ := patch_cover (p x)
      filter_upwards [pathComponentIn_mem_nhds (p.continuous.continuousAt.preimage_mem_nhds ((patch_open k).mem_nhds h))] 
      rintro y ⟨⟨e,rfl,rfl⟩,sub⟩
      dsimp at sub
      have c := p.continuous.comp e.continuous
      rcases k with _ | j
      · refine ⟨Path.mk ⟨_, e.continuous.prodMk (charts.2.comp_continuous c sub)⟩ rfl rfl, fun s => ?_⟩
        simp
        rcases p (e s) with ⟨_|_⟩ <;> simp [radial,ray,data]
        · rfl
        exact ⟨Quot.sound (.boundary ..),rfl⟩
      · let z := ContinuousMap.mk _ ((charts.1 j).comp_continuous c sub)
        let u := Circle.path (dir (z 0)) (dir (z 1))

        refine ⟨Path.mk (e.prodMk ((ray j).comp (z.prodMk u))) ?_ ?_,
          ?_⟩ <;> simp [z,(cell <| sub ·),ray]
        intros
        exact Quot.sound (.boundary ..)) inferInstance 0 1
    have hg := forall_and.mp hg

    refine ⟨⟦(g.map continuous_snd.fst).cast ?_ ?_⟧, Quotient.sound ⟨Path.Homotopy.trans ?_
      (Path.Homotopy.reparam p _ g.continuous.fst ?_ ?_).symm⟩⟩
    rotate_left 2
    refine ⟨⟨⟨_, (g.continuous.snd.snd.comp continuous_snd).eval continuous_fst⟩,hg.1,hg.2⟩, ?_⟩
    all_goals simp <;> intros <;> rfl
  
  
  apply le_antisymm
  · have wp {x y} : ∀ p : Path x y,
        w p = q (mk (a x ⬝ p ⬝ (a y).symm)) :=
      by
        rintro ⟨p,rfl,rfl⟩
        exact dite_eq_left p.continuous
    
    have wm {x y z p r s} (h : (@Path.trans X _ x y z p r).Homotopic s) :
        w s = w r * w p := by
      simp [wp, ← map_mul, FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.eq.mpr h,
        ← Quotient.trans_assoc (.symm _)]
    
    have wc x := wm (trans_refl (Path.refl x))
    simp [Path.refl,ContinuousMap.const] at wc
    
    have wl := @wp b b
    simp [a] at wl
    
    have ws {x y} (p : Path x y) :=
      eq_inv_of_mul_eq_one_left <| (wm (trans_symm p)).symm.trans (wc _)
    
    let W p := if ∀ t, patch none (p t) then w (Prod.fst ∘ radial ∘ p) else (data (p 1)).1.1 / (data (p 0)).1.1
    have arc i p (hp : Continuous p) (h : ∀ t, patch (some i) (p t)) :
        W p = _ := ite_eq_right_iff.mpr fun hu => by
      have e t := cell (h t)
      let u := Path.mk ⟨_, continuous_iff_continuousAt.mpr fun t =>
        (dir_cont ((e t).2.2.2 (hu t))).comp_of_eq ((charts.1 i).comp_continuous hp h).subtype_val.continuousAt rfl⟩ rfl rfl
      simp [v,e,Function.comp_def]
      -- Compare the arc to the chosen paths via 1 on its circle.
      let A := q.comp <| (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i)).symm.toMonoidHom.comp <|
        FundamentalGroup.map (f i) 1
      let gen := FundamentalGroup.fromPath ⟦circleGenerator⟧
      let l := mk (Circle.path 1 _ ⬝ u ⬝ (Circle.path 1 _).symm)
      have h : A l = 1 := by
        let B := Circle.isAddQuotientCoveringMap_exp
        let e : Circle.exp ⁻¹' {1} := ⟨0, Circle.exp_zero⟩
        have h := B.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := gen)
        rw [B.isCoveringMap.monodromy_eq_of_map_eq (ey := ⟨_, Circle.exp_two_pi⟩)
          ⟦⟨⟨_, continuous_subtype_val.mul continuous_const⟩, zero_mul _, one_mul _⟩⟧ rfl] at h
        obtain ⟨n,hn⟩ := (B.fundamentalGroupToMulOpposite e l).unop.toAdd.property
        suffices l = gen ^ n by
          simp [this, show A gen = 1 from
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,rfl⟩)]
        apply B.fundamentalGroupToMulOpposite_injective e
        apply MulOpposite.unop_injective
        ext
        simpa [(add_zero _).symm.trans h] using hn.symm
      
      simpa only [← wl, Path.map_trans, ← Path.map_symm, wm (.refl _), ws,
        mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel, div_eq_mul_inv] using! show q (mk _) = _ from h

    have hj g : W (inclusion f <| g ·) = w g :=
      ite_eq_left fun _ => rfl
    rintro ⟨p⟩ hp
    obtain ⟨H⟩ := Quotient.exact hp
    obtain ⟨t, ht, m, ⟨n, hn⟩, h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (patch_open · |>.preimage H.continuous) fun x _ => mem_iUnion.mpr (patch_cover _)
    let e i := Icc.convexComb (t i) (t i.succ)
    let col i j := (List.range i).foldl (fun a k => W (fun u => H (e k u,t j)) * a)
      (w (p <| Icc.convexComb 0 (t j) ·))
    have step j i : col i j.succ = W (H.eval (t i) <| e j ·) * col i j := by
      induction i
      ·
        simp [col,ht,hj]
        exact wm (subpath_trans_subpath ..)
      · rename_i i ih
        obtain ⟨k, hk⟩ := h i j
        let F := H.toContinuousMap.comp {toFun := Prod.map (e i) (e j)}
        have sub z : patch k (F z) := hk (by
          clear * - m
          dsimp
          grind [Monotone])
        have sq : W (F.curry 1 ·) * W (F.curry · 0) = W (F.curry · 1) * W (F.curry 0 ·) := by
          rcases k with _ | i
          · simp [W,sub]
            let A := ContinuousMap.mk _ (charts.2.comp_continuous F.continuous sub).fst
            simpa only [wm (.refl _)] using! wm (map_trans_evalAt (f := A.curry 0) (g := A.curry 1) ⟨A, by simp, by simp⟩ .id)
          · simp (disch := first | fun_prop | simp [sub]) [arc i]
        simp [F,e,col,List.range_succ] at sq ih ⊢
        simp [ih,← mul_assoc,sq]
    have top : ∀ j, col n j = col n 0 := Nat.rec rfl fun j ih => by
      simpa [hn,hj,ih,wc] using step j n
    simpa [col,hn,ht,hj,wc,wl,q] using! top n
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    have : ContractibleSpace Disk := disk_convex.contractibleSpace ⟨0, by simp⟩
    let g := (inclusion f).comp (f i)
    have e : mk (circleGenerator.map g.continuous) = .refl _ := by
      rw [← show (characteristic i).comp boundaryInclusion = g from
        ContinuousMap.ext fun z => Quot.sound (.boundary ..), mk_map, Quotient.map_comp, Subsingleton.elim (Path.Homotopic.Quotient.map _ boundaryInclusion) (.refl _)]
      rfl
    change mk _ = .refl _
    simp [attachingLoop, ← Path.map_symm,e,g]

end CellAttachment
