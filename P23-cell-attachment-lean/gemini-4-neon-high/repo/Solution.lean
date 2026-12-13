module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Constructions
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open unitInterval Topology Set Set.Icc Metric Path.Homotopic.Quotient Circle

namespace CellAttachment

universe u v

/-! ### Challenge definitions -/

abbrev Disk := {z : ℂ // ‖z‖ ≤ 1}

def boundaryInclusion : C(Circle, Disk) where
  toFun z := ⟨z, le_of_eq (Circle.norm_coe z)⟩
  continuous_toFun := by fun_prop

abbrev Raw (X : Type u) (ι : Type v) := X ⊕ (Σ _ : ι, Disk)

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

inductive AttachingRel (f : ι → C(Circle, X)) : Raw X ι → Raw X ι → Prop
  | boundary (i : ι) (z : Circle) :
      AttachingRel f (.inr ⟨i, boundaryInclusion z⟩) (.inl (f i z))

def Space (f : ι → C(Circle, X)) := Quot (AttachingRel f)

instance (f : ι → C(Circle, X)) : TopologicalSpace (Space f) :=
  inferInstanceAs (TopologicalSpace (Quot (AttachingRel f)))

def quotientMap (f : ι → C(Circle, X)) : C(Raw X ι, Space f) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

def inclusion (f : ι → C(Circle, X)) : C(X, Space f) where
  toFun x := quotientMap f (.inl x)
  continuous_toFun := (quotientMap f).continuous.comp continuous_inl

def inclusionPi1 (f : ι → C(Circle, X)) (x₀ : X) :
    FundamentalGroup X x₀ →* FundamentalGroup (Space f) (inclusion f x₀) :=
  FundamentalGroup.map (inclusion f) x₀

def circleGenerator : Path (1 : Circle) 1 where
  toFun t := Circle.exp ((t : ℝ) * (2 * Real.pi))
  source' := by simp
  target' := by simp
  continuous_toFun := by fun_prop

def attachingLoop (f : ι → C(Circle, X)) (x₀ : X)
    (γ : ∀ i, Path x₀ (f i 1)) (i : ι) : Path x₀ x₀ :=
  (γ i).trans ((circleGenerator.map (f i).continuous).trans (γ i).symm)

def attachingLoopClass (f : ι → C(Circle, X)) (x₀ : X)
    (γ : ∀ i, Path x₀ (f i 1)) : ι → FundamentalGroup X x₀ :=
  fun i => .mk (attachingLoop f x₀ γ i)

def attachingNormalClosure (f : ι → C(Circle, X)) (x₀ : X)
    (γ : ∀ i, Path x₀ (f i 1)) : Subgroup (FundamentalGroup X x₀) :=
  Subgroup.normalClosure (Set.range (attachingLoopClass f x₀ γ))

instance attachingNormalClosure_normal (f : ι → C(Circle, X)) (x₀ : X)
    (γ : ∀ i, Path x₀ (f i 1)) : (attachingNormalClosure f x₀ γ).Normal := by
  unfold attachingNormalClosure; infer_instance

def completeStatement : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {ι : Type v}
    (f : ι → C(Circle, X)) (x₀ : X) (γ : ∀ i, Path x₀ (f i 1)),
    Function.Surjective (inclusionPi1 f x₀) ∧
    (inclusionPi1 f x₀).ker = attachingNormalClosure f x₀ γ ∧
    ∃ e : FundamentalGroup X x₀ ⧸ attachingNormalClosure f x₀ γ ≃*
      FundamentalGroup (Space f) (inclusion f x₀),
      e.toMonoidHom.comp (QuotientGroup.mk' (attachingNormalClosure f x₀ γ)) =
        inclusionPi1 f x₀

/-! ### Normal forms, open cover, and interior lifting -/

private abbrev OpenDisk := {z : ℂ // ‖z‖ < 1}

private def polar (z : ℂ) : Circle :=
  if hz : z ≠ 0 then ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by simp; field_simp)⟩ else 1

@[simp] private lemma polar_coe (z : Circle) : polar z.1 = z := by
  ext; simp [polar, coe_ne_zero z]

section
variable {f : ι → C(Circle, X)}

private lemma qm_quot : IsQuotientMap (quotientMap f) := isQuotientMap_quot_mk

@[simp] private def normalize : Raw X ι → X ⊕ (Σ _ : ι, OpenDisk)
  | .inl x => .inl x
  | .inr ⟨i, z⟩ => if h : ‖z.1‖ < 1 then .inr ⟨i, ⟨z, h⟩⟩ else .inl (f i (polar z.1))

private def normalForm : Space f → X ⊕ (Σ _ : ι, OpenDisk) :=
  Quot.lift (normalize (f := f)) fun _ _ (.boundary i z) => by simp [boundaryInclusion]

private abbrev centers : Set (Space f) := {y | ∃ i, normalForm y = .inr ⟨i, 0, by simp⟩}

private abbrev pNhbd := (centers (f := f))ᶜ

private def diskMap (i : ι) : C(Disk, Space f) :=
  ⟨fun z => quotientMap f (.inr ⟨i, z⟩),
   (quotientMap f).continuous.comp (continuous_inr.comp continuous_sigmaMk)⟩

@[simp] private lemma normalForm_mk a :
    normalForm (quotientMap f a) = normalize (f := f) a := rfl

private lemma inr_mem_centers i z :
    diskMap (f := f) i z ∈ centers ↔ z.1 = 0 := by
  simp [diskMap]; split_ifs with h <;> simp [Subtype.ext_iff]; intro; simp_all

private lemma pNhbd_isOpen : IsOpen (pNhbd (f := f)) := by
  rw [isOpen_compl_iff, ← qm_quot.isCoinducing.isClosed_preimage, isClosed_sum_iff]
  refine ⟨by simp, isClosed_sigma_iff.mpr fun i => ?_⟩
  convert isClosed_eq (X := ℂ) continuous_subtype_val continuous_const using 1
  exact Set.ext (inr_mem_centers i)

variable {Z : Type*} [TopologicalSpace Z]

private lemma continuous_pNhbd_prod (G : I → Space f → Z)
    (hX : Continuous fun p : I × X => G p.1 (inclusion f p.2))
    (hD : ∀ i (p : I × Disk), p.2.1 ≠ 0 →
      ContinuousAt (fun q => G q.1 (diskMap i q.2)) p) :
    Continuous fun p : I × pNhbd => G p.1 p.2.1 := by
  apply (qm_quot.restrictPreimage_isOpen pNhbd_isOpen).continuous_lift_prod_right
  let F (p : I × _) := G p.1 (quotientMap f p.2)
  refine continuous_iff_continuousAt.mpr fun ⟨t, a, ha⟩ => ContinuousAt.comp (g := F) ?_
    (continuousAt_id.prodMap continuousAt_subtype_val)
  rcases a with x | ⟨i, z⟩
  · exact ((IsOpenEmbedding.id.prodMap .inl).continuousAt_iff (x := (t, x))).mp hX.continuousAt
  · exact ((IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inr.comp .sigmaMk)).continuousAt_iff
      (g := F)).mp (hD i (t, z) ((inr_mem_centers i z).not.mp ha))

variable {W : Type*} [TopologicalSpace W]

private lemma continuousAt_polar {g : W → ℂ} {w}
    (hg : ContinuousAt g w) (hz : g w ≠ 0) : ContinuousAt (polar ∘ g) w :=
  IsInducing.subtypeVal.continuousAt_iff.mpr <|
    ((hg.norm.inv₀ (by positivity)).smul hg).congr <| by
      filter_upwards [hg.eventually_ne hz] with x hx
      simp [Function.comp, polar, hx]

private def retrNF : X ⊕ (Σ _ : ι, OpenDisk) → X
  | .inl x => x
  | .inr ⟨i, z⟩ => f i (polar z.1)

private def rawRad (t : I) (z : Disk) : Disk :=
  ⟨AffineMap.lineMap z.1 (polar z.1).1 t.1,
    mem_closedBall_zero_iff.mp <| (convex_closedBall 0 1).lineMap_mem
      (mem_closedBall_zero_iff.mpr z.2) (by simp) t.2⟩

/-! ### Simply-connected homotopy helpers -/

private instance : ContractibleSpace I :=
  (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩

private instance : ContractibleSpace Disk :=
  ((by ext; simp : closedBall (0 : ℂ) 1 = {z | ‖z‖ ≤ 1}) ▸ convex_closedBall 0 1).contractibleSpace
    ⟨0, by simp⟩

private instance : ContractibleSpace OpenDisk :=
  ((by ext; simp : ball (0 : ℂ) 1 = {z | ‖z‖ < 1}) ▸ convex_ball 0 1).contractibleSpace
    ⟨0, by simp⟩

private lemma homotopic_of_eq [SimplyConnectedSpace W]
    {x y a b} (F : C(W, Z)) {p₁ p₂ : Path x y} (q₁ q₂ : Path a b)
    (h1 : ∀ u, p₁ u = F (q₁ u)) (h2 : ∀ u, p₂ u = F (q₂ u) := by intro; rfl) : p₁.Homotopic p₂ := by
  cases show x = F a by simpa using h1 0
  cases show y = F b by simpa using h1 1
  convert (SimplyConnectedSpace.paths_homotopic q₁ q₂).map F <;> exact Path.ext (funext ‹_›)

private abbrev segPath (α : I → Z) a b (h : Continuous α := by fun_prop) : Path (α a) (α b) :=
  ⟨⟨α ∘ convexComb a b, by fun_prop⟩, by simp, by simp⟩

private lemma segPath_trans (α : I → Z) a b c (h : Continuous α := by fun_prop) :
    ((segPath α a b).trans (segPath α b c)).Homotopic (segPath α a c) :=
  homotopic_of_eq ⟨α, h⟩ ((segPath id a b).trans (segPath id b c)) (segPath id a c)
    (by intro; simp [Path.trans_apply]; split_ifs <;> rfl)

end

/-! ### Main theorem -/

set_option backward.isDefEq.respectTransparency false in
theorem two_cell_attachment : completeStatement.{u,v} := fun {X} _ _ {ι} f x₀ γ => by
  classical
  let interiors : Set (Space f) := {y | ∃ z, normalForm y = .inr z}
  let interiorMap i : C(OpenDisk, Space f) := ⟨fun z => diskMap i ⟨z.1, z.2.le⟩, by fun_prop⟩
  have isOpen_normalForm_inr {U} (hU : IsOpen U) :
      IsOpen {y : Space f | ∃ q ∈ U, normalForm y = .inr q} := by
    rw [← qm_quot.isCoinducing.isOpen_preimage, isOpen_sum_iff]
    refine ⟨by simp, isOpen_sigma_iff.mpr fun i => ?_⟩
    obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp <| isOpen_sigma_iff.mp hU i
    convert (hW.inter (isOpen_ball (x := 0) (ε := 1))).preimage continuous_subtype_val using 1
    ext ⟨c, _⟩; by_cases hz : ‖c‖ < 1 <;> simp [hz]
    exact Set.ext_iff.mp hWU.symm ⟨c, hz⟩
  let U | false => pNhbd | true => interiors
  have hco b : IsOpen (U b) := by
    cases b; exact pNhbd_isOpen; simpa [U, interiors] using isOpen_normalForm_inr isOpen_univ
  have hcu y : ∃ b, y ∈ U b :=
    if h : y ∈ centers then ⟨true, _, h.choose_spec⟩ else ⟨false, h⟩
  have inclusion_mem_pNhbd x : inclusion f x ∈ pNhbd := by simp [inclusion]
  have path_in_interiors (p : I → Space f) (hp : ∀ t, p t ∈ interiors)
      (hpc : Continuous p := by fun_prop) :
      ∃ i, ∃ z : C(I, OpenDisk), ∀ t, p t = interiorMap i (z t) := by
    choose g hgs using hp
    have hgc : Continuous g := continuous_def.mpr fun U hU => by
      convert (isOpen_normalForm_inr hU).preimage hpc using 1
      ext; simp [-Sigma.exists, hgs]
    have hfst t := (IsLocallyConstant.comp_continuous isOpen_sigma_fst_preimage
      hgc).apply_eq_of_preconnectedSpace t 0
    dsimp at hfst
    refine ⟨(g 0).1, ⟨Sigma.snd ∘ g, (continuous_sigma fun _ => continuous_id).comp hgc⟩, fun t => ?_⟩
    have h := hgs t
    rcases Quot.exists_rep (p t) with ⟨_ | ⟨j, w⟩, ha⟩ <;> simp [← ha, normalForm] at h
    split_ifs at h; dsimp; rw [← hfst t, ← ha, ← Sum.inr.inj h]; rfl
  let retr : Space f → X := retrNF (f := f) ∘ normalForm
  have retr_inr i z : retr (diskMap i z) = f i (polar z.1) := by
    simp [retr, diskMap]; split_ifs <;> rfl
  have retr_continuous :=
    (continuous_pNhbd_prod (fun _ => retr) continuous_snd fun i _ hz => by
      simp_rw [retr_inr]
      exact (f i).continuous.continuousAt.comp <| continuousAt_polar (by fun_prop) hz).comp
      (Continuous.prodMk_right 0)
  let rPath {y₁ y₂} (p : Path y₁ y₂) (hp : ∀ u, p u ∈ pNhbd) :=
    Path.mk ⟨retr ∘ p, retr_continuous.comp <| p.continuous.subtype_mk hp⟩
      (congrArg retr p.source) (congrArg retr p.target)
  have hsurj : Function.Surjective (inclusionPi1 f x₀) := by
    refine Quotient.ind fun α => ?_
    obtain ⟨t, ht0, htmono, ⟨n, hn⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun b => (hco b).preimage α.continuous) fun _ _ => mem_iUnion.mpr (hcu _)
    let P k := ∃ β : Path (α 0) (α (t k)),
      (∀ u, β u ∈ pNhbd) ∧ (segPath α 0 (t k)).Homotopic β
    have step {j k} : P j → ∀ {r},
        (segPath α (t j) (t k)).Homotopic r → (∀ u, r u ∈ pNhbd) → P k :=
      fun ⟨β, hβU, hβH⟩ {r} hrH hrU => ⟨β.trans r, by
        intro; rw [Path.trans_apply]; split_ifs; exacts [hβU _, hrU _],
        (segPath_trans α 0 (t j) (t k)).symm.trans <| hβH.hcomp hrH⟩
    have finish {j k} (hjk : j ≤ k) (hk : α (t k) ∈ pNhbd) (hβ : P j) :
        j = k ∨ Icc (t j) (t k) ⊆ α ⁻¹' interiors → P k
      | .inl rfl => hβ
      | .inr hV => by
        let p := segPath α (t j) (t k)
        obtain ⟨i, z, hz⟩ := path_in_interiors p
          fun _ => hV <| by simp [htmono hjk, le_convexComb, convexComb_le]
        have hz0 := p.source.symm.trans (hz 0)
        have hz1 := p.target.symm.trans (hz 1)
        have h0 := (inr_mem_centers i _).not.mp <| hz0 ▸ hβ.choose.target ▸ hβ.choose_spec.1 1
        have h1 := (inr_mem_centers i _).not.mp <| hz1 ▸ hk
        let q : Path (z 0) (z 1) :=
          ⟨⟨fun u => ⟨Complex.exp (Path.segment (Complex.log (z 0).1) (Complex.log (z 1).1) u), by
              simpa [Complex.norm_exp, AffineMap.lineMap_apply, Complex.log_re] using
                (convex_Iio (0 : ℝ)).lineMap_mem
                  (Real.log_neg (by positivity) (z 0).2) (Real.log_neg (by positivity) (z 1).2) u.2⟩,
            by fun_prop⟩,
            by ext; simp [Complex.exp_log h0], by ext; simp [Complex.exp_log h1]⟩
        exact step hβ (homotopic_of_eq (p₂ := (q.map (interiorMap i).continuous).cast hz0 hz1)
            (interiorMap i) ⟨z, rfl, rfl⟩ q hz)
          fun _ => (inr_mem_centers i _).not.mpr <| Complex.exp_ne_zero _
    obtain ⟨j, hjn, hβ, hjV⟩ := (Nat.rec ⟨0, le_rfl, ⟨segPath α 0 (t 0),
          by simpa [ht0, convexComb_eq] using inclusion_mem_pNhbd x₀, .refl _⟩, .inl rfl⟩
        (fun k ⟨j, hjk, hβ, hjV⟩ => (hcov k).elim fun
          | false, hb =>
            have hk := htmono (Nat.le_succ k)
            ⟨k + 1, le_rfl, step (finish hjk (hb ⟨le_rfl, hk⟩) hβ hjV) (.refl _)
              fun _ => hb ⟨le_convexComb hk _, convexComb_le hk _⟩, .inl rfl⟩
          | true, hb =>
            ⟨j, Nat.le_succ_of_le hjk, hβ, .inr <| hjV.elim (·.symm ▸ hb) fun hV =>
              Icc_union_Icc_eq_Icc (htmono hjk) (htmono (Nat.le_succ k)) ▸ union_subset hV hb⟩) :
      ∀ k, ∃ j ≤ k, P j ∧ (j = k ∨ Icc (t j) (t k) ⊆ α ⁻¹' interiors)) n
    have htn := hn n le_rfl
    have h1 := (htn ▸ α.target).symm
    obtain ⟨β, hβU, ⟨H⟩⟩ := finish hjn (h1 ▸ inclusion_mem_pNhbd x₀) hβ hjV
    let β' := β.cast α.source.symm h1
    let radial t : Space f → Space f :=
      Quot.map (fun | .inl x => .inl x | .inr ⟨i, z⟩ => .inr ⟨i, rawRad t z⟩)
        fun _ _ (.boundary i z) => by
          convert AttachingRel.boundary i z
          ext; simp [rawRad, boundaryInclusion]
    refine ⟨mk (rPath β' hβU), eq.mpr <| Path.Homotopic.symm <| Path.Homotopic.trans
      ⟨(H.pathCast α.source.symm h1).cast (by ext; simp [htn]) rfl⟩
      ⟨⟨⟨⟨fun s => radial s.1 (β' s.2), (continuous_pNhbd_prod radial
          ((inclusion f).continuous.comp continuous_snd) fun i p hz => by
            have : ContinuousAt (fun q => polar q.2.1) p := continuousAt_polar (by fun_prop) hz
            exact (diskMap i).continuous.continuousAt.comp <|
              ContinuousAt.codRestrict _ <| by dsimp [AffineMap.lineMap]; fun_prop).comp <|
          continuous_id.prodMap <| β'.continuous.subtype_mk hβU⟩,
        fun u => Quot.ind (β := fun y => radial 0 y = y)
          (fun | .inl _ => rfl | .inr ⟨i, z⟩ => congrArg (diskMap i) <| by ext; simp [rawRad]) (β' u),
        fun u => Quot.ind (β := fun y => radial 1 y = inclusion f (retr y)) (fun
          | .inl _ => rfl
          | .inr ⟨i, z⟩ => by
            change _ = inclusion f (retr (diskMap i z)); rw [retr_inr]
            exact (congrArg (diskMap i) <| by ext; simp [rawRad, boundaryInclusion]).trans <|
              Quot.sound (.boundary i _)) (β' u)⟩,
        by rintro _ _ (rfl | rfl) <;> simp <;> rfl⟩⟩⟩
  have hker : (inclusionPi1 f x₀).ker = attachingNormalClosure f x₀ γ := le_antisymm (by
    refine Quotient.ind fun α hg => ?_
    obtain ⟨H⟩ := eq.mp (hg : mk (α.map (inclusion f).continuous) = mk (Path.refl _))
    obtain ⟨t, ht0, htmono, ⟨n, hn⟩, hcov⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
        (fun b => (hco b).preimage H.continuous) fun _ _ => mem_iUnion.mpr (hcu _)
    let N := attachingNormalClosure f x₀ γ
    let q := QuotientGroup.mk' N
    let τNF : ∀ m, Path x₀ (retrNF (f := f) m)
      | .inl x => if h : x = x₀ then h ▸ .refl x₀ else PathConnectedSpace.somePath x₀ x
      | .inr ⟨i, z⟩ => (γ i).trans <| (PathConnectedSpace.somePath 1 (polar z.1)).map (f i).continuous
    let τ (y : Space f) := τNF (normalForm y)
    let edgeVal {y₁ y₂} (p : Path y₁ y₂) :=
      if h : ∀ u, p u ∈ pNhbd then q <| mk <| (τ y₁).trans <| (rPath p h).trans (τ y₂).symm else 1
    have hedge_ext {y₁ y₂ z₁ z₂} {p₁ : Path y₁ y₂} (p₂ : Path z₁ z₂)
        (h : ∀ u, p₁ u = p₂ u) : edgeVal p₁ = edgeVal p₂ := by
      cases show y₁ = z₁ by simpa using h 0
      cases show y₂ = z₂ by simpa using h 1
      rw [Path.ext <| funext h]
    have hq_hom {y₁ y₂} {r₁ r₂ : Path (retr y₁) (retr y₂)} (h : r₁.Homotopic r₂) :=
      congrArg q <| eq.mpr <| (Path.Homotopic.refl (τ y₁)).hcomp <| h.hcomp <| .refl (τ y₂).symm
    have hedge_mul {y₁ y₂ y₃} {p₁ : Path y₁ y₂} {p₂ : Path y₂ y₃}
        (h₁ : ∀ u, p₁ u ∈ pNhbd) (h₂ : ∀ u, p₂ u ∈ pNhbd) :
        edgeVal p₂ * edgeVal p₁ =
          q (mk ((τ y₁).trans (((rPath p₁ h₁).trans (rPath p₂ h₂)).trans (τ y₃).symm))) := by
      dsimp [edgeVal]; rw [dite_eq_left h₂, dite_eq_left h₁, ← map_mul]
      congr 1; change (mk _).trans (mk _) = _
      simp [trans_assoc]; rw [← trans_assoc (mk _).symm, symm_trans, refl_trans]
    have hedge_interiors {y₁ y₂} {p : Path y₁ y₂} (hV : ∀ u, p u ∈ interiors) :
        edgeVal p = 1 := by
      obtain ⟨i, z, hz⟩ := path_in_interiors p hV
      rw [hedge_ext ((Path.mk z rfl rfl).map (interiorMap i).continuous) hz]
      dsimp [edgeVal]; split_ifs with hU
      · let cp := Path.mk ⟨polar ∘ Subtype.val ∘ z, continuous_iff_continuousAt.mpr fun u =>
            continuousAt_polar (by fun_prop) <| (inr_mem_centers i _).not.mp (hU u)⟩ rfl rfl
        let ℓ := (PathConnectedSpace.somePath 1 (cp 0)).trans <|
          cp.trans (PathConnectedSpace.somePath 1 (cp 1)).symm
        let g₁ : FundamentalGroup Circle 1 := mk circleGenerator
        let φ := isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, exp_zero⟩
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (φ (mk ℓ)).unop.toAdd.2
        simp [q]
        let ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i)).symm.toMonoidHom.comp <|
          FundamentalGroup.map (f i) 1
        have hψ p : ψ (mk p) = mk ((γ i).trans ((p.map (f i).continuous).trans (γ i).symm)) := by
          symm; simp; rfl
        rw [show (mk _).trans _ = ψ (g₁ ^ k) by
          trans mk <| (τNF (.inr ⟨i, z 0⟩)).trans <|
            (cp.map (f i).continuous).trans (τNF (.inr ⟨i, z 1⟩)).symm
          · exact congrArg mk <| by
              ext; simp [Path.trans_apply, rPath]
              split_ifs <;> first
                | exact retr_inr i _
                | exact congrArg (τNF · _) <| dite_eq_left (z _).2
          · rw [show g₁ ^ k = mk ℓ from φ.injective <| by
                rw [map_zpow, show φ g₁ = .op (.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩) from
                  isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr <| by
                    rw [isCoveringMap_exp.monodromy_eq_of_map_eq (ey := ⟨2 * Real.pi, exp_two_pi⟩)
                      (mk ⟨⟨(·.1 * (2 * Real.pi)), by fun_prop⟩, by simp, by simp⟩) rfl]
                    exact add_zero _]
                apply MulOpposite.unop_injective; apply Multiplicative.toAdd.injective; ext
                simpa using hk, hψ]
            simp [ℓ, τNF, Path.map_trans, ← Path.map_symm, trans_assoc]; rfl,
          map_zpow, hψ]
        exact N.zpow_mem (Subgroup.subset_normalClosure ⟨i, rfl⟩) k
      · rfl
    have hedge_X (p : Path x₀ x₀) : edgeVal (p.map (inclusion f).continuous) = q (mk p) := by
      dsimp only [edgeVal]; rw [dite_eq_left]
      · congr 1; change mk ((τ (inclusion f x₀)).trans (p.trans (τ (inclusion f x₀)).symm)) = _
        simp [τ, τNF, inclusion, -mk_symm, Path.refl_symm]
      · exact fun _ => inclusion_mem_pNhbd _
    have hconst_edge {y₁ y₂} {p : Path y₁ y₂} (hp : ∀ u, p u = inclusion f x₀) :
        edgeVal p = 1 :=
      (hedge_ext ((Path.refl x₀).map (inclusion f).continuous) hp).trans <|
        (hedge_X _).trans q.map_one
    let hE a b := edgeVal <| segPath (fun u => H (t a, u)) (t b) (t (b + 1))
    let vE a b := edgeVal <| segPath (fun u => H (u, t b)) (t a) (t (a + 1))
    have hsq a b : vE a (b + 1) * hE a b = hE (a + 1) b * vE a b := by
      let B := H ∘ Prod.map (convexComb (t a) (t (a + 1))) (convexComb (t b) (t (b + 1)))
      rcases hcov a b with ⟨false | true, hcol⟩ <;> dsimp [hE, vE, U] at *
      on_goal 2 => repeat rw [hedge_interiors]
      repeat rw [hedge_mul]
      on_goal 1 =>
        refine hq_hom <| homotopic_of_eq ⟨retr ∘ B,
            retr_continuous.comp <| Continuous.subtype_mk (by fun_prop) ?_⟩
          ((segPath (0, ·) 0 1).trans (segPath (·, 1) 0 1))
          ((segPath (·, 0) 0 1).trans (segPath (1, ·) 0 1)) ?_ ?_
      all_goals first
        | exact fun _ => hcol <| by
            simp [fun k => htmono (Nat.le_succ k), le_convexComb, convexComb_le, Prod.map]
        | (intro; simp [Path.trans_apply]; split_ifs <;> simp [rPath, B])
    let P a : ℕ → _ := Nat.rec 1 fun m acc => hE a m * acc
    have hs a : ∀ m, vE a m * P a m = P (a + 1) m * vE a 0 :=
      Nat.rec (by simp [P]) fun m ih => by
        dsimp [P]; rw [← mul_assoc, hsq, mul_assoc, ih, ← mul_assoc]
    have htn := hn n le_rfl
    let sP a b := (segPath α a b).map (inclusion f).continuous
    refine (QuotientGroup.eq_one_iff _).mp <| (hedge_X α).symm.trans <|
      (hedge_ext (sP (t 0) (t n)) (by simp [sP, ht0, htn])).trans <|
      ((Nat.rec (hconst_edge (by simp [sP, ht0, convexComb_eq])).symm (fun m ih => by
        change hE 0 m * P 0 m = _; rw [ih]; dsimp [hE]
        rw [hedge_ext (sP (t m) (t (m + 1))) (by simp [sP, ht0]), hedge_mul]
        dsimp [edgeVal, sP]; rw [dite_eq_left]
        · exact hq_hom <| segPath_trans α (t 0) (t m) (t (m + 1))
        all_goals exact fun _ => inclusion_mem_pNhbd _) :
        ∀ m, P 0 m = edgeVal (sP (t 0) (t m))) n).symm.trans <|
      ((Nat.rec rfl (fun k ih => by
        have h := hs k n; dsimp [vE] at h
        rw [hconst_edge, hconst_edge] at h <;> [simpa [ih] using h; simp [ht0]; simp [htn]]) :
        ∀ k, P 0 n = P k n) n).trans <|
      (Nat.rec rfl (fun m ih => by simpa [P, ih] using hconst_edge (by simp [htn])) :
        ∀ m, P n m = 1) n)
    (Subgroup.normalClosure_le_normal <| by
      rintro _ ⟨i, rfl⟩
      change mk ((attachingLoop f x₀ γ i).map (inclusion f).continuous) = Path.Homotopic.Quotient.refl _
      simp [attachingLoop, Path.map_trans, ← Path.map_symm,
        show mk (circleGenerator.map ((inclusion f).comp (f i)).continuous) =
            Path.Homotopic.Quotient.refl _ from by
          refine eq.mpr <| homotopic_of_eq (diskMap i) (circleGenerator.map boundaryInclusion.continuous)
            (Path.refl _) ?_ ?_
          all_goals exact fun _ => (Quot.sound (.boundary i _)).symm])
  exact ⟨hsurj, hker, QuotientGroup.liftEquiv _ hsurj hker.symm, rfl⟩

end CellAttachment
end
