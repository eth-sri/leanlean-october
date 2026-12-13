module

public import RequestProject.Bundle08
public import RequestProject.Bundle04
public import RequestProject.Bundle03
public import RequestProject.Bundle01
public import RequestProject.Bundle00
public import RequestProject.Bundle02

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v

namespace FiniteChains
namespace Comb
namespace SpanningTree


variable {X Y : Complex2.{u}}

/-! ### Distance to the image of a subcomplex -/

section Extension

/-- The lengths of the edge paths from `a` to the image of `X`. -/
def imReach (h : Hom X Y) (a : Y.V) : Set ℕ :=
  {n | ∃ p, p.length = n ∧ ∃ x, IsPath Y.src Y.tgt p a (h.onV x)}

/-- The distance from a vertex of `Y` to the image of `X`. -/
def imDist (h : Hom X Y) (a : Y.V) : ℕ := sInf (imReach h a)

variable (h : Hom X Y) (hconn : IsConnected Y) (x₀ : X.V)

include hconn x₀ in
theorem imReach_nonempty a : (imReach h a).Nonempty := by
  obtain ⟨p, hp⟩ := hconn a (h.onV x₀)
  exact ⟨p.length, p, rfl, x₀, hp⟩

include hconn x₀ in
theorem imDist_mem a : imDist h a ∈ imReach h a :=
  Nat.sInf_mem (imReach_nonempty h hconn x₀ a)

theorem imDist_le {a} {p} {x}
    (hp : IsPath Y.src Y.tgt p a (h.onV x)) : imDist h a ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, x, hp⟩

theorem imDist_image x : imDist h (h.onV x) = 0 :=
  Nat.le_zero.1 (imDist_le h (p := []) (x := x) rfl)

include hconn x₀ in
theorem exists_pre {a} (hz : imDist h a = 0) : ∃ x, a = h.onV x := by
  obtain ⟨p, hlen, x, hp⟩ := imDist_mem h hconn x₀ a
  simp_all

/-- A choice of preimage of a vertex at distance zero from the image. -/
def imPre {a} (hz : imDist h a = 0) : X.V :=
  Classical.choose (exists_pre h hconn x₀ hz)

theorem imPre_spec {a} (hz : imDist h a = 0) :
    a = h.onV (imPre h hconn x₀ hz) :=
  Classical.choose_spec (exists_pre h hconn x₀ hz)

include hconn x₀ in
/-- A vertex not in the image has a neighbour one step closer to the image. -/
theorem imDist_step {a} (ha : imDist h a ≠ 0) :
    ∃ g, germSrc Y.src Y.tgt g = a ∧
      imDist h (germTgt Y.src Y.tgt g) + 1 = imDist h a := by
  obtain ⟨p, hlen, x, hp⟩ := imDist_mem h hconn x₀ a
  have hne : p ≠ [] := by grind
  obtain ⟨g, q, rfl⟩ : ∃ (g : Y.E × Bool) (q : List (Y.E × Bool)), p = g :: q := by
    cases p with
    | nil => exact absurd rfl hne
    | cons g q => simp
  obtain ⟨hgs, hq⟩ := hp
  refine ⟨g, hgs.symm, ?_⟩
  have h1 := imDist_le h hq
  have h2 : imDist h a ≤ imDist h (germTgt Y.src Y.tgt g) + 1 := by
    obtain ⟨q', hlen', x', hq'⟩ := imDist_mem h hconn x₀ (germTgt Y.src Y.tgt g)
    have hpath : IsPath Y.src Y.tgt (g :: q') a (h.onV x') := ⟨hgs, hq'⟩
    have := imDist_le h hpath
    simpa [hlen'] using this
  grind

/-- The edge towards the image chosen at a vertex outside the image. -/
def upChoice {a} (ha : imDist h a ≠ 0) : Y.E × Bool :=
  Classical.choose (imDist_step h hconn x₀ ha)

theorem upChoice_src {a} (ha : imDist h a ≠ 0) :
    germSrc Y.src Y.tgt (upChoice h hconn x₀ ha) = a :=
  (Classical.choose_spec (imDist_step h hconn x₀ ha)).1

theorem upChoice_dist {a} (ha : imDist h a ≠ 0) :
    imDist h (germTgt Y.src Y.tgt (upChoice h hconn x₀ ha)) + 1 = imDist h a :=
  (Classical.choose_spec (imDist_step h hconn x₀ ha)).2

/-! ### The extended height and the extended tree edges -/

variable (T : SpanningTree X)

/-- The height function of the extended tree: the old height on the image, and one more than
the height of the next vertex towards the image elsewhere. -/
def extHt (a : Y.V) : ℕ :=
  if hz : imDist h a = 0 then T.ht (imPre h hconn x₀ hz)
  else extHt (germTgt Y.src Y.tgt (upChoice h hconn x₀ hz)) + 1
  termination_by imDist h a
  decreasing_by
    have := upChoice_dist h hconn x₀ hz
    omega

theorem extHt_of_zero {a} (hz : imDist h a = 0) :
    extHt h hconn x₀ T a = T.ht (imPre h hconn x₀ hz) := by
  rw [extHt, dif_pos hz]

theorem extHt_of_ne {a} (hz : imDist h a ≠ 0) :
    extHt h hconn x₀ T a =
      extHt h hconn x₀ T (germTgt Y.src Y.tgt (upChoice h hconn x₀ hz)) + 1 := by
  rw [extHt]
  exact dif_neg hz

include hconn x₀ in
theorem extHt_image (hV : Function.Injective h.onV) x :
    extHt h hconn x₀ T (h.onV x) = T.ht x := by grind [extHt_of_zero, imDist_image, imPre_spec]

theorem imPre_ne_root {a} (ha : a ≠ h.onV T.root) (hz : imDist h a = 0) :
    imPre h hconn x₀ hz ≠ T.root := fun hr =>
  ha ((imPre_spec h hconn x₀ hz).trans (congrArg h.onV hr))

/-- The tree edge of the extended tree. -/
def extUp a (ha : a ≠ h.onV T.root) : Y.E × Bool :=
  if hz : imDist h a = 0 then
    (h.onE (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).1,
      (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).2)
  else upChoice h hconn x₀ hz

theorem extUp_of_zero {a} (ha : a ≠ h.onV T.root) (hz : imDist h a = 0) :
    extUp h hconn x₀ T a ha =
      (h.onE (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).1,
        (T.up (imPre h hconn x₀ hz) (imPre_ne_root h hconn x₀ T ha hz)).2) := by
  rw [extUp, dif_pos hz]

theorem extUp_of_ne {a} (ha : a ≠ h.onV T.root) (hz : imDist h a ≠ 0) :
    extUp h hconn x₀ T a ha = upChoice h hconn x₀ hz := by
  rw [extUp]
  exact dif_neg hz

/-- The extension of a spanning tree of a subcomplex to the ambient complex. -/
def extend (hV : Function.Injective h.onV) : SpanningTree Y where
  root := h.onV T.root
  ht := extHt h hconn x₀ T
  isTree := fun e => ∃ (a : Y.V) (ha : a ≠ h.onV T.root), (extUp h hconn x₀ T a ha).1 = e
  up := extUp h hconn x₀ T
  ht_root := by rw [extHt_image h hconn x₀ T hV, T.ht_root]
  ht_eq_zero := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extHt_of_zero h hconn x₀ T hz] at ha
      exact (imPre_spec h hconn x₀ hz).trans (congrArg h.onV (T.ht_eq_zero _ ha))
    · rw [extHt_of_ne h hconn x₀ T hz] at ha
      omega
  up_src := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extUp_of_zero h hconn x₀ T ha hz, germSrc_onE h, T.up_src]
      exact (imPre_spec h hconn x₀ hz).symm
    · rw [extUp_of_ne h hconn x₀ T ha hz]
      exact upChoice_src h hconn x₀ hz
  up_ht := by
    intro a ha
    by_cases hz : imDist h a = 0
    · rw [extUp_of_zero h hconn x₀ T ha hz, germTgt_onE h,
        extHt_image h hconn x₀ T hV, extHt_of_zero h hconn x₀ T hz]
      exact T.up_ht _ _
    · rw [extUp_of_ne h hconn x₀ T ha hz, extHt_of_ne h hconn x₀ T hz]
  isTree_iff := fun _ => Iff.rfl

include hconn x₀ in
/-- **A spanning tree of a subcomplex extends to a spanning tree of the ambient complex.**
The extension has the image of the old root as root, and an edge of the subcomplex is an edge
of the extension exactly when it was an edge of the old tree. -/
theorem exists_extension (hV : Function.Injective h.onV) (hE : Function.Injective h.onE) :
    ∃ T' : SpanningTree Y, T'.root = h.onV T.root ∧
      ∀ e : X.E, (T'.isTree (h.onE e) ↔ T.isTree e) := by
  refine ⟨extend h hconn x₀ T hV, rfl, ?_⟩
  intro e
  constructor
  · rintro ⟨a, ha, hae⟩
    by_cases hz : imDist h a = 0
    · rw [extUp_of_zero h hconn x₀ T ha hz] at hae
      exact (T.isTree_iff e).2 ⟨_, imPre_ne_root h hconn x₀ T ha hz, hE hae⟩
    · exfalso
      apply hz
      rw [extUp_of_ne h hconn x₀ T ha hz] at hae
      have hsrc := upChoice_src h hconn x₀ hz
      revert hae hsrc
      generalize upChoice h hconn x₀ hz = g
      obtain ⟨e', b⟩ := g
      intro hae hsrc
      simp only at hae
      subst hae
      rw [← hsrc, germSrc_onE h (e, b)]
      exact imDist_image h _
  · intro he
    obtain ⟨x, hx, hxe⟩ := (T.isTree_iff e).1 he
    have hne := fun hc => hx (hV hc)
    refine ⟨h.onV x, hne, ?_⟩
    have hz := imDist_image h x
    rw [extUp_of_zero h hconn x₀ T hne hz]
    have key : ∀ (y : X.V) (hy : y ≠ T.root), y = x → (T.up y hy).1 = e := by simp_all
    exact congrArg h.onE (key _ _ (hV (imPre_spec h hconn x₀ hz)).symm)

end Extension

/-! ### The induced inclusion of the collapsed presentations -/

section Presentation

variable {h : Hom X Y} {T : SpanningTree X} {T' : SpanningTree Y}
  (hiff : ∀ e : X.E, T'.isTree (h.onE e) ↔ T.isTree e)

/-- The generators of the collapse of `X` are generators of the collapse of `Y`, as soon as the
spanning tree of `Y` meets `X` exactly in the spanning tree of `X`. -/
def nonTreeIncl (e : NonTree T) : NonTree T' :=
  ⟨h.onE e.1, fun hc => e.2 ((hiff e.1).1 hc)⟩


theorem nonTreeIncl_injective (hE : Function.Injective h.onE) :
    Function.Injective (nonTreeIncl hiff) := by
  intro a b hab
  exact Subtype.ext (hE (congrArg Subtype.val hab))

/-- The letter spelled by an oriented edge is transported by the inclusion of generators. -/
theorem germWord_onE g :
    germWord T' (h.onE g.1, g.2) = FreeGroup.map (nonTreeIncl hiff) (germWord T g) := by
  obtain ⟨e, b⟩ := g
  by_cases hT : T.isTree e
  · simp_all [germWord]
  · have hT' : ¬ T'.isTree (h.onE e) := fun hc => hT ((hiff e).1 hc)
    cases b <;> simp [germWord, hT, hT', nonTreeIncl]

/-- **The word spelled by an edge path is transported by the inclusion of generators.** -/
theorem pathWord_mapPath l :
    pathWord T' (mapPath h l) = FreeGroup.map (nonTreeIncl hiff) (pathWord T l) := by
  induction l with
  | nil => simp [mapPath]
  | cons g l ih =>
      have hcons : mapPath h (g :: l) = (h.onE g.1, g.2) :: mapPath h l := rfl
      rw [hcons, pathWord_cons, ih, germWord_onE hiff g, pathWord_cons, map_mul]

/-- **The relators of the collapse of `X` are relators of the collapse of `Y`.**  Together with
`FiniteChains.Comb.SpanningTree.nonTreeIncl_injective` this exhibits the collapse of `X` as a
subpresentation of the collapse of `Y`, in the sense used by `FiniteChains.PresChain`. -/
theorem treeRel_onF f :
    treeRel T' (h.onF f) = FreeGroup.map (nonTreeIncl hiff) (treeRel T f) := by
  have hatt : Y.att (h.onF f) = mapPath h (X.att f) := h.att_onF f
  rw [treeRel, hatt, pathWord_mapPath hiff, treeRel]

end Presentation

end SpanningTree
end Comb

namespace Comb



variable {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α)

omit [DecidableEq α] in
theorem rel_mem_relSub j : ρ j ∈ relSub ρ :=
  Subgroup.subset_normalClosure (Set.mem_range_self j)

/-- The universal cover of the presentation complex: the cover attached to the relator
subgroup, with deck group `G = π₁(K)`. -/
abbrev univCover : Complex2.{u} :=
  coverComplex (relSub ρ) ρ (rel_mem_relSub ρ)

variable [Fintype α] [Fintype J] [DecidableEq J]

/-- **The two-cycles of the universal cover.**  A cellular two-chain of `K̃` is a cycle
exactly when its coordinate vector over `ℤ[G]` is killed by the Fox matrix of the
presentation; that is, `π₂(K) = ker ∂₂` in explicit coordinates. -/
theorem univCover_bdry2_eq_zero_iff (u : ((FreeGroup α ⧸ relSub ρ) × J) →₀ ℤ) :
    Comb.bdry2 (univCover ρ) u = 0 ↔
      ∀ i, ∑ j : J, (coords (relSub ρ) J u) j * foxMatrixPres ρ i j = 0 := by
  constructor
  · intro h
    have h' : _root_.FiniteChains.bdry2 (relSub ρ) ρ (coords (relSub ρ) J u) = 0 := by simp_all [coverComplex_bdry2, map_zero, rel_mem_relSub]
    intro i
    have := congrFun h' i
    simpa [_root_.FiniteChains.bdry2, foxMatrixPres, proj_eq_quotRingHom] using this
  · intro h
    have h' : _root_.FiniteChains.bdry2 (relSub ρ) ρ (coords (relSub ρ) J u) = 0 := by
      funext i
      simpa [_root_.FiniteChains.bdry2, foxMatrixPres, proj_eq_quotRingHom] using h i
    rw [coverComplex_bdry2 (rel_mem_relSub ρ)] at h'
    refine (coords (relSub ρ) α).injective ?_
    rw [h']
    exact (map_zero _).symm

end Comb

namespace Comb



variable {α J : Type u}
variable {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal]
variable {Q : Type u} [Group Q] {K : Type u}

/-- The same statement in Fox coordinates: the image of a coefficient vector vanishes iff
each coefficient dies in the group ring of the next stage. -/
theorem mapDomain_mapRange_eq_zero_iff (Φ : (FreeGroup α ⧸ Nsub) →* Q) (g : J → K)
    (hg : Function.Injective g) (v : J →₀ CoverRing Nsub) :
    Finsupp.mapDomain g
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v) = 0 ↔
      ∀ j, MonoidAlgebra.mapDomainRingHom ℤ Φ (v j) = 0 := by
  constructor
  · intro h j
    have h0 : Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v = 0 := by
      refine Finsupp.mapDomain_injective hg ?_
      rw [h, Finsupp.mapDomain_zero]
    have := congrArg (fun w => w j) h0
    simpa using this
  · intro h
    have h0 : Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _) v = 0 := by grind
    rw [h0, Finsupp.mapDomain_zero]

variable [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]

end Comb

section
open MonoidAlgebra
open scoped commutatorElement IsMulCommutative
variable {I J : Type u}
abbrev GenY (I : Type u) : Type u := I ⊕ (I × Bool)

/-- The index set of the cross-commutators `[y_{i,s}, y_{k,t}]`, one for each pair `i < k`
and each pair of signs. -/
abbrev CrossY (I : Type u) [LinearOrder I] : Type u := {p : I × I // p.1 < p.2} × Bool × Bool

/-- The two-cells of `Y_D`: the relators `r_j` of `D`, the new relators `x_i[a_i,b_i]⁻¹`,
and the cross-commutators. -/
abbrev CellY (I J : Type u) [LinearOrder I] : Type u := J ⊕ (I ⊕ CrossY I)

/-- The generator `x_i` of `Y_D`. -/
def xGen (i : I) : FreeGroup (GenY I) := FreeGroup.of (Sum.inl i)

/-- The generator `a_i` (`s = false`) or `b_i` (`s = true`) of `Y_D`. -/
def yGen (i : I) (s : Bool) : FreeGroup (GenY I) := FreeGroup.of (Sum.inr (i, s))

variable [LinearOrder I]

/-- The relators of `Y_D`. -/
def relY (r : J → FreeGroup I) : CellY I J → FreeGroup (GenY I)
  | Sum.inl j => FreeGroup.map Sum.inl (r j)
  | Sum.inr (Sum.inl i) => xGen i * ⁅yGen i false, yGen i true⁆⁻¹
  | Sum.inr (Sum.inr (⟨p, _⟩, s, t)) => ⁅yGen p.1 s, yGen p.2 t⁆

variable [DecidableEq I] (r : J → FreeGroup I)

/-- The fundamental group `G(Y_D)` of the complex `Y_D`. -/
abbrev GroupY : Type u := PresGroup (relY r)

/-- The image of `x_i` in `G(Y_D)`. -/
def xEl (i : I) : GroupY r := QuotientGroup.mk (xGen i)

/-- The image of `a_i`, `b_i` in `G(Y_D)`. -/
def yEl (i : I) (s : Bool) : GroupY r := QuotientGroup.mk (yGen i s)

omit [DecidableEq I] in
theorem mk_relY c : (QuotientGroup.mk (relY r c) : GroupY r) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨c, rfl⟩

omit [DecidableEq I] in
/-- The cross-commutators: generators with a smaller and a larger index commute. -/
theorem commute_yEl_of_lt {i k} (hik : i < k) s t :
    Commute (yEl r i s) (yEl r k t) := by
  have h : (QuotientGroup.mk (relY r (Sum.inr (Sum.inr (⟨(i, k), hik⟩, s, t)))) : GroupY r) = 1 :=
    mk_relY r _
  have hrel : relY r (Sum.inr (Sum.inr (⟨(i, k), hik⟩, s, t))) = ⁅yGen i s, yGen k t⁆ := rfl
  rw [hrel] at h
  have hmap : (QuotientGroup.mk ⁅yGen i s, yGen k t⁆ : GroupY r)
      = ⁅yEl r i s, yEl r k t⁆ :=
    map_commutatorElement (QuotientGroup.mk' (relSub (relY r))) _ _
  simp_all [commutatorElement_eq_one_iff_commute]

omit [DecidableEq I] in
/-- The cross-commutators: generators with different indices commute in `G(Y_D)`. -/
theorem commute_yEl_of_ne {i k} (hik : i ≠ k) s t :
    Commute (yEl r i s) (yEl r k t) := by
  rcases lt_or_gt_of_ne hik with h | h
  · exact commute_yEl_of_lt r h s t
  · grind [commute_yEl_of_lt]

omit [DecidableEq I] in
/-- The relator `x_i[a_i,b_i]⁻¹`: in `G(Y_D)` one has `x_i = [a_i, b_i]`. -/
theorem xEl_eq_commutator i : xEl r i = ⁅yEl r i false, yEl r i true⁆ := by
  have h : (QuotientGroup.mk' (relSub (relY r))) (xGen i * ⁅yGen i false, yGen i true⁆⁻¹) = 1 :=
    mk_relY r (Sum.inr (Sum.inl i))
  rw [map_mul, map_inv, map_commutatorElement] at h
  exact mul_inv_eq_one.1 h

omit [DecidableEq I] in
/-- The homomorphism `π₁(D) → G(Y_D)` induced by the inclusion, on the level of free
groups. -/
theorem lift_xEl w :
    FreeGroup.lift (fun i => xEl r i) w = (QuotientGroup.mk (FreeGroup.map Sum.inl w) : GroupY r) := by
  have h : FreeGroup.lift (fun i => xEl r i)
      = ((QuotientGroup.mk' (relSub (relY r))).comp (FreeGroup.map Sum.inl)) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp [FreeGroup.lift_apply_of, xEl, xGen]
  simp_all

/-- Surjectivity of the exponent-sum matrix of `D` — part of the acyclicity of `D`. -/
def ExpSurjective : Prop := Function.Surjective (Finsupp.linearCombination ℤ (expCol r))

variable {r}

omit [DecidableEq I] in
/-- **The elimination step of Lemma 3.1.**  If the exponent-sum matrix of `D` is surjective,
then `[a_i, b_i] = 1` in `G(Y_D)`. -/
theorem commutator_yEl_eq_one (hM : ExpSurjective r) i :
    ⁅yEl r i false, yEl r i true⁆ = 1 := by
  have hab : CrossCommuting (fun i => yEl r i false) (fun i => yEl r i true) := by
    intro i k hik
    exact ⟨commute_yEl_of_ne r hik false false, commute_yEl_of_ne r hik false true,
      commute_yEl_of_ne r hik true false, commute_yEl_of_ne r hik true true⟩
  have hu :=
    fun i k => commute_pairComm _ _ hab i k
  have hlift : FreeGroup.lift (fun i => ⁅yEl r i false, yEl r i true⁆)
      = FreeGroup.lift (fun i => xEl r i) := by
    refine congrArg _ (funext fun i => ?_)
    exact (xEl_eq_commutator r i).symm
  have hrel : ∀ j, FreeGroup.lift (fun i => ⁅yEl r i false, yEl r i true⁆) (r j) = 1 := by
    intro j
    rw [hlift, lift_xEl r]
    exact mk_relY r (Sum.inl j)
  exact eq_one_of_expCol_surjective _ hu r hrel hM i

omit [DecidableEq I] in
/-- **The inclusion `D ⊂ Y_D` kills `π₁(D)`**: every generator `x_i` of `D` becomes trivial
in `G(Y_D)`. -/
theorem xEl_eq_one (hM : ExpSurjective r) i : xEl r i = 1 := by
  rw [xEl_eq_commutator, commutator_yEl_eq_one hM]


/-- **All added generators commute** in `G(Y_D)`. -/
theorem commute_yEl (hM : ExpSurjective r) i k s t :
    Commute (yEl r i s) (yEl r k t) := by
  by_cases hik : i = k
  · subst hik
    have hc := commutatorElement_eq_one_iff_commute.mp (commutator_yEl_eq_one hM i)
    cases s <;> cases t <;>
      first
        | exact Commute.refl _
        | exact hc
        | exact hc.symm
  · exact commute_yEl_of_ne r hik s t

/-! ### The Fox matrix of `Y_D` -/

/-- The image of the group element `y_{i,s}` in the group ring `ℤ[G(Y_D)]`. -/
def yRing (i : I) (s : Bool) : MonoidAlgebra ℤ (GroupY r) :=
  MonoidAlgebra.of ℤ (GroupY r) (yEl r i s)

/-- The Fox derivative of a commutator of two free generators. -/
theorem fox_commutator_free {β : Type*} [DecidableEq β] A B g :
    fox g ⁅FreeGroup.of A, FreeGroup.of B⁆
      = (if g = A then (1 : FreeGroupRing β)
            - grp (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹) else 0)
        + (if g = B then grp (FreeGroup.of A)
            - grp ⁅FreeGroup.of A, FreeGroup.of B⁆ else 0) := by
  rcases eq_or_ne A B with rfl | hAB
  · aesop
  · show fox g (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹ * (FreeGroup.of B)⁻¹) = _
    rw [fox_mul, fox_mul, fox_mul, fox_inv, fox_inv, fox_of, fox_of]
    by_cases hA : g = A <;> by_cases hB : g = B <;>
      simp [hA, hB, hAB, hAB.symm, grp_mul, commutatorElement_def] <;> noncomm_ring

/-- The Fox derivative of a commutator of two free generators, read in a quotient in which
the two images commute. -/
theorem proj_fox_commutator {β : Type*} [DecidableEq β] (Nsub : Subgroup (FreeGroup β))
    [Nsub.Normal] (A B g : β)
    (hcomm : Commute (QuotientGroup.mk (FreeGroup.of A) : FreeGroup β ⧸ Nsub)
      (QuotientGroup.mk (FreeGroup.of B))) :
    proj Nsub (fox g ⁅FreeGroup.of A, FreeGroup.of B⁆)
      = (if g = A then 1 - qgrp Nsub (FreeGroup.of B) else 0)
        + (if g = B then qgrp Nsub (FreeGroup.of A) - 1 else 0) := by
  have hconj : (QuotientGroup.mk (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹)
      : FreeGroup β ⧸ Nsub) = QuotientGroup.mk (FreeGroup.of B) := by
    show (QuotientGroup.mk' Nsub) (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹)
      = (QuotientGroup.mk' Nsub) (FreeGroup.of B)
    rw [map_mul, map_mul, map_inv]
    simp [QuotientGroup.mk'_apply]
    rw [hcomm.eq, mul_inv_cancel_right]
  have hcom1 : (QuotientGroup.mk ⁅FreeGroup.of A, FreeGroup.of B⁆ : FreeGroup β ⧸ Nsub) = 1 := by
    show (QuotientGroup.mk' Nsub) ⁅FreeGroup.of A, FreeGroup.of B⁆ = 1
    rw [map_commutatorElement]
    simp [QuotientGroup.mk'_apply]
    exact commutatorElement_eq_one_iff_commute.2 hcomm
  have hq1 : qgrp Nsub (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹)
      = qgrp Nsub (FreeGroup.of B) :=
    congrArg (fun q => MonoidAlgebra.single q (1 : ℤ)) hconj
  have hq2 : qgrp Nsub ⁅FreeGroup.of A, FreeGroup.of B⁆ = 1 := by
    unfold qgrp
    rw [hcom1]
    rfl
  rw [fox_commutator_free, map_add, apply_ite (proj Nsub), apply_ite (proj Nsub),
    map_zero, map_sub, map_sub, map_one, proj_grp, proj_grp, proj_grp, hq1, hq2]

omit [DecidableEq I] in
theorem yRing_eq_qgrp i s :
    yRing (r := r) i s
      = qgrp (relSub (relY r)) (FreeGroup.of (Sum.inr (i, s)) : FreeGroup (GenY I)) := rfl

omit [DecidableEq I] in
/-- In `G(Y_D)` the generators `x_k` are trivial, so they are trivial in the group ring. -/
theorem qgrp_xGen (hM : ExpSurjective r) k :
    qgrp (relSub (relY r)) (FreeGroup.of (Sum.inl k) : FreeGroup (GenY I)) = 1 := by
  have h : (QuotientGroup.mk (FreeGroup.of (Sum.inl k) : FreeGroup (GenY I)) : GroupY r) = 1 :=
    xEl_eq_one hM k
  unfold qgrp
  rw [h]
  rfl

omit [DecidableEq I] in
/-- The commutator `[a_k, b_k]` is trivial in `G(Y_D)`. -/
theorem qgrp_comm_inv (hM : ExpSurjective r) k :
    qgrp (relSub (relY r)) (⁅(FreeGroup.of (Sum.inr (k, false)) : FreeGroup (GenY I)),
      FreeGroup.of (Sum.inr (k, true))⁆⁻¹) = 1 := by
  have h : (QuotientGroup.mk (⁅(FreeGroup.of (Sum.inr (k, false)) : FreeGroup (GenY I)),
      FreeGroup.of (Sum.inr (k, true))⁆⁻¹) : GroupY r) = 1 := by
    show (QuotientGroup.mk' (relSub (relY r)))
      (⁅(FreeGroup.of (Sum.inr (k, false)) : FreeGroup (GenY I)),
        FreeGroup.of (Sum.inr (k, true))⁆⁻¹) = 1
    rw [map_inv, map_commutatorElement, inv_eq_one]
    exact commutator_yEl_eq_one hM k
  unfold qgrp
  rw [h]
  rfl

/-- The Fox matrix of `Y_D` at a new generator and an old two-cell vanishes. -/
theorem foxMatrix_inr_inl i s j :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inl j) = 0 := by
  show proj (relSub (relY r)) (fox (Sum.inr (i, s)) (FreeGroup.map Sum.inl (r j))) = 0
  rw [fox_map_of_not_mem_range Sum.inl (fun k => by simp), map_zero]

/-- The Fox matrix of `Y_D` at a new generator and a cell `x_k[a_k,b_k]⁻¹`. -/
theorem foxMatrix_inr_mid (hM : ExpSurjective r) (i k : I) (s : Bool) :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inl k))
      = if k = i then (if s then -(yRing (r := r) i false - 1) else yRing (r := r) i true - 1) else 0 := by
  show proj (relSub (relY r)) (fox (Sum.inr (i, s))
    ((FreeGroup.of (Sum.inl k) : FreeGroup (GenY I)) *
      ⁅FreeGroup.of (Sum.inr (k, false)), FreeGroup.of (Sum.inr (k, true))⁆⁻¹)) = _
  have hx : proj (relSub (relY r))
      (fox (Sum.inr (i, s)) (FreeGroup.of (Sum.inl k) : FreeGroup (GenY I))) = 0 := by
    rw [fox_of, if_neg (by simp), map_zero]
  have hcomm := proj_fox_commutator (relSub (relY r)) (Sum.inr (k, false)) (Sum.inr (k, true))
    (Sum.inr (i, s)) (commute_yEl hM k k false true)
  rw [fox_mul, fox_inv, map_add, map_mul, map_neg, map_mul, hx, zero_add, proj_grp,
    qgrp_xGen hM, one_mul, proj_grp, qgrp_comm_inv hM, one_mul, hcomm]
  rw [← yRing_eq_qgrp, ← yRing_eq_qgrp]
  grind


/-- The Fox matrix of `Y_D` at a new generator and a cross-commutator. -/
theorem foxMatrix_inr_cross (hM : ExpSurjective r) (i : I) (s : Bool) (c : CrossY I) :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inr c))
      = (if (i, s) = (c.1.1.1, c.2.1) then 1 - yRing (r := r) c.1.1.2 c.2.2 else 0)
        + (if (i, s) = (c.1.1.2, c.2.2) then yRing (r := r) c.1.1.1 c.2.1 - 1 else 0) := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, v⟩ := c
  show proj (relSub (relY r)) (fox (Sum.inr (i, s))
    ⁅(FreeGroup.of (Sum.inr (p, u)) : FreeGroup (GenY I)), FreeGroup.of (Sum.inr (q, v))⁆) = _
  rw [proj_fox_commutator (relSub (relY r)) (Sum.inr (p, u)) (Sum.inr (q, v))
    (Sum.inr (i, s)) (commute_yEl hM p q u v), ← yRing_eq_qgrp, ← yRing_eq_qgrp]
  grind

/-! ### The evaluation homomorphism -/

variable (r)

/-- The homomorphism of the free group onto `⊕_i (ℤ a_i ⊕ ℤ b_i)` used in Lemma 3.1: the
generators `x_i` go to `0` and the generators `a_i, b_i` to the corresponding basis
vectors. -/
def thetaFree : FreeGroup (GenY I) →* Multiplicative (I × Bool →₀ ℤ) :=
  FreeGroup.lift fun g =>
    match g with
    | Sum.inl _ => 1
    | Sum.inr P => Multiplicative.ofAdd (Finsupp.single P (1 : ℤ))

omit [LinearOrder I] [DecidableEq I] in
theorem thetaFree_map_inl (w : FreeGroup I) :
    thetaFree (FreeGroup.map Sum.inl w) = 1 := by
  have h : thetaFree.comp (FreeGroup.map (Sum.inl : I → GenY I))
      = (1 : FreeGroup I →* Multiplicative (I × Bool →₀ ℤ)) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show thetaFree (FreeGroup.of (Sum.inl i)) = 1
    rw [thetaFree, FreeGroup.lift_apply_of]
  exact congrArg (fun f => f w) h


omit [DecidableEq I] in
theorem thetaFree_relY c : thetaFree (relY r c) = 1 := by
  match c with
  | Sum.inl j => exact thetaFree_map_inl (r j)
  | Sum.inr (Sum.inl i) =>
      show thetaFree ((FreeGroup.of (Sum.inl i) : FreeGroup (GenY I)) *
        ⁅FreeGroup.of (Sum.inr (i, false)), FreeGroup.of (Sum.inr (i, true))⁆⁻¹) = 1
      rw [map_mul, map_inv, map_commutatorElement,
        commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)]
      simp [thetaFree, FreeGroup.lift_apply_of]
  | Sum.inr (Sum.inr ⟨⟨(p, q), hpq⟩, u, v⟩) =>
      show thetaFree ⁅(FreeGroup.of (Sum.inr (p, u)) : FreeGroup (GenY I)),
        FreeGroup.of (Sum.inr (q, v))⁆ = 1
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)

/-- The homomorphism `G(Y_D) → ⊕_i (ℤ a_i ⊕ ℤ b_i)` of Lemma 3.1. -/
def thetaY : GroupY r →* Multiplicative (I × Bool →₀ ℤ) :=
  QuotientGroup.lift (relSub (relY r)) thetaFree
    (by
      have hsub : relSub (relY r) ≤ thetaFree.ker := by
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ ⟨c, rfl⟩
        exact thetaFree_relY r c
      exact fun w hw => hsub hw)

omit [DecidableEq I] in
theorem thetaY_yEl i s :
    Multiplicative.toAdd (thetaY r (yEl r i s)) = Finsupp.single (i, s) 1 := by
  show Multiplicative.toAdd (thetaFree (FreeGroup.of (Sum.inr (i, s)) : FreeGroup (GenY I)))
    = Finsupp.single (i, s) 1
  rw [thetaFree, FreeGroup.lift_apply_of]
  rfl

/-- The coordinate functional `ℤ[G(Y_D)] → ℤ` attached to a generator `y_P`: the
composition of `thetaY` with the `P`-th coordinate.  It kills products of two elements of
the augmentation ideal, which is what makes the cycle equations computable. -/
def psiY (P : I × Bool) : MonoidAlgebra ℤ (GroupY r) →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun g => (Multiplicative.toAdd (thetaY r g)) P).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

omit [DecidableEq I] in
theorem psiY_single P g n :
    psiY r P (MonoidAlgebra.single g n) = n * (Multiplicative.toAdd (thetaY r g)) P := by
  show Finsupp.linearCombination ℤ
      (fun g => (Multiplicative.toAdd (thetaY r g)) P) (Finsupp.single g n) = _
  simp_all

omit [DecidableEq I] in
/-- **The key computation.**  Evaluating `z · (g - 1)` returns the augmentation of `z`
times the `P`-th coordinate of the image of `g`; in particular products of two elements of
the augmentation ideal are killed. -/
theorem psiY_mul_group_sub_one P g
    z :
    psiY r P (z * (MonoidAlgebra.of ℤ (GroupY r) g - 1))
      = augPres (relY r) z * (Multiplicative.toAdd (thetaY r g)) P := by
  induction z using MonoidAlgebra.induction_linear with
  | single h n =>
      have hmul : (MonoidAlgebra.single h n : MonoidAlgebra ℤ (GroupY r)) *
          (MonoidAlgebra.of ℤ (GroupY r) g - 1)
          = MonoidAlgebra.single (h * g) n - MonoidAlgebra.single h n := by
        rw [mul_sub, mul_one]
        congr 1
        show MonoidAlgebra.single h n * MonoidAlgebra.single g 1 = _
        rw [MonoidAlgebra.single_mul_single, mul_one]
      simp_all [map_sub, psiY_single, augQ_single, map_mul, mul_add]


  | _ => simp_all [add_mul, map_add]
theorem psiY_mul_sub_one P Q z :
    psiY r P (z * (yRing (r := r) Q.1 Q.2 - 1)) = augPres (relY r) z * (if Q = P then 1 else 0) := by
  rw [show yRing (r := r) Q.1 Q.2 = MonoidAlgebra.of ℤ (GroupY r) (yEl r Q.1 Q.2) from rfl,
    psiY_mul_group_sub_one, thetaY_yEl]
  grind


theorem psiY_mul_one_sub P Q z :
    psiY r P (z * (1 - yRing (r := r) Q.1 Q.2)) = -(augPres (relY r) z * (if Q = P then 1 else 0)) := by
  have h : z * (1 - yRing (r := r) Q.1 Q.2) = -(z * (yRing (r := r) Q.1 Q.2 - 1)) := by noncomm_ring
  rw [h, map_neg, psiY_mul_sub_one]

/-! ### Lemma 3.1 -/

variable {r}

/-- The contribution of a cross-commutator cell to the cycle equation at a generator
`y_{i,s}`, evaluated in the coordinate `P`. -/
theorem psiY_cross_term (hM : ExpSurjective r) P i s
    c z :
    psiY r P (z * foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inr c)))
      = (if (i, s) = (c.1.1.1, c.2.1)
            then -(augPres (relY r) z * (if (c.1.1.2, c.2.2) = P then 1 else 0)) else 0)
        + (if (i, s) = (c.1.1.2, c.2.2)
            then augPres (relY r) z * (if (c.1.1.1, c.2.1) = P then 1 else 0) else 0) := by
  rw [foxMatrix_inr_cross hM, mul_add, map_add]
  congr 1
  · by_cases h : (i, s) = (c.1.1.1, c.2.1)
    · rw [if_pos h, if_pos h]
      exact psiY_mul_one_sub r P (c.1.1.2, c.2.2) z
    · grind
  · by_cases h : (i, s) = (c.1.1.2, c.2.2)
    · rw [if_pos h, if_pos h]
      exact psiY_mul_sub_one r P (c.1.1.1, c.2.1) z
    · grind

/-! ### The inclusion `D ⊂ Y_D` -/

variable (r)

variable {r}

/-! ### The fundamental group of `Y_D` -/
end

section
open List
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
theorem toWord_map (f : α → β) (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (fun p => (f p.1, p.2)) := by
  have hmk : FreeGroup.map f w = FreeGroup.mk (w.toWord.map (fun p => (f p.1, p.2))) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rfl
  have hred : FreeGroup.IsReduced (w.toWord.map (fun p => (f p.1, p.2))) :=
    isChain_map_of_isChain _ (fun a b hab hfa => hab (hf hfa))
      (FreeGroup.isReduced_toWord (x := w))
  rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]

namespace Comb


variable {α β : Type u} [DecidableEq α] [DecidableEq β] {J K : Type u}

/-- An inclusion of presentations — an injective map of generators and an injective map of
two-cells carrying a two-cell to one attached along the same word — is a cellular map of
the presentation complexes. -/
def presInclHom (f : α → β) (hf : Function.Injective f) (ρ : J → FreeGroup α)
    (σ : K → FreeGroup β) (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
    Hom (presComplex ρ) (presComplex σ) where
  onV _ := PUnit.unit
  onE := f
  onF := g
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF j := by
    show FreeGroup.toWord (σ (g j)) = (FreeGroup.toWord (ρ j)).map (fun p => (f p.1, p.2))
    rw [hg j, toWord_map f hf]



end Comb
end

namespace Comb



/-! ### The chain map induced by a cellular map -/

variable {X Y : Complex2.{u}}

/-- The one-chains carried by the image of an edge path. -/
theorem pathChain_map (p : Hom X Y) l :
    pathChain (l.map (fun eb => (p.onE eb.1, eb.2)))
      = Finsupp.mapDomain p.onE (pathChain l) := by
  induction l with
  | nil => simp
  | cons e l ih =>
      rw [List.map_cons, pathChain_cons, pathChain_cons, ih, Finsupp.mapDomain_add]
      congr 1
      by_cases hb : e.2
      · simp [hb]
      · have hneg : Finsupp.mapDomain p.onE (-Finsupp.single e.1 (1 : ℤ))
            = -Finsupp.mapDomain p.onE (Finsupp.single e.1 (1 : ℤ)) := by
          simpa using (Finsupp.lmapDomain ℤ ℤ p.onE).map_neg (Finsupp.single e.1 (1 : ℤ))
        simp [hb, hneg]

/-- The map of one-chains induced by a cellular map. -/
def chain1 (p : Hom X Y) : (X.E →₀ ℤ) →ₗ[ℤ] (Y.E →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ p.onE

/-- The map of two-chains induced by a cellular map. -/
def chain2 (p : Hom X Y) : (X.F →₀ ℤ) →ₗ[ℤ] (Y.F →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ p.onF


/-- **A cellular map is a chain map**: it commutes with the second boundary. -/
theorem bdry2_chain2 p (u : X.F →₀ ℤ) :
    bdry2 Y (chain2 p u) = chain1 p (bdry2 X u) := by
  induction u using Finsupp.induction_linear with
  | single f n =>
      show bdry2 Y (Finsupp.mapDomain p.onF (Finsupp.single f n))
        = Finsupp.mapDomain p.onE (bdry2 X (Finsupp.single f n))
      rw [Finsupp.mapDomain_single, bdry2_single, bdry2_single, p.att_onF f, pathChain_map,
        Finsupp.mapDomain_smul]

  | _ => simp_all
/-! ### The lift of an inclusion of presentations to the universal covers -/

variable {α β : Type u} [DecidableEq α] [DecidableEq β] {J K : Type u}

/-- The lift of an edge path is natural in the generating set. -/
theorem liftPath_map {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal]
    {Msub : Subgroup (FreeGroup β)} [Msub.Normal] (f : α → β)
    (Ψ : (FreeGroup α ⧸ Nsub) →* (FreeGroup β ⧸ Msub))
    (hΨ : ∀ i, Ψ (qof Nsub i) = qof Msub (f i))
    (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    liftPath (L.map (fun p => (f p.1, p.2))) (Ψ q)
      = (liftPath L q).map (fun eb => ((Ψ eb.1.1, f eb.1.2), eb.2)) := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b
      · have hq : Ψ (q * (qof Nsub i)⁻¹) = Ψ q * (qof Msub (f i))⁻¹ := by
          rw [map_mul, map_inv, hΨ]
        simp only [List.map_cons, liftPath_cons_false]
        rw [← hq, ih (q * (qof Nsub i)⁻¹)]
      · have hq : Ψ (q * qof Nsub i) = Ψ q * qof Msub (f i) := by rw [map_mul, hΨ]
        simp
        rw [← hq, ih (q * qof Nsub i)]

/-- The map of fundamental groups induced by an inclusion of presentations. -/
def presInclGroupHom (f : α → β) (ρ : J → FreeGroup α) (σ : K → FreeGroup β) (g : J → K)
    (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) : PresGroup ρ →* PresGroup σ :=
  QuotientGroup.map _ _ (FreeGroup.map f) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    refine Subgroup.mem_comap.2 ?_
    rw [← hg j]
    exact Subgroup.subset_normalClosure (Set.mem_range_self _))

@[simp] theorem presInclGroupHom_mk (f : α → β) (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
    (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) w :
    presInclGroupHom f ρ σ g hg (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map f w) := rfl

/-- **The inclusion of presentations lifts to the universal covers**: the cellular map of
the universal covers whose action on cells is `(q, c) ↦ (Ψ q, c)`. -/
def univCoverInclHom (f : α → β) (hf : Function.Injective f) (ρ : J → FreeGroup α)
    (σ : K → FreeGroup β) (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
    Hom (univCover ρ) (univCover σ) where
  onV := presInclGroupHom f ρ σ g hg
  onE := Prod.map (presInclGroupHom f ρ σ g hg) f
  onF := Prod.map (presInclGroupHom f ρ σ g hg) g
  src_onE _ := rfl
  tgt_onE e := by
    rw [map_mul]
    rfl
  base_onF _ := rfl
  att_onF c := by
    obtain ⟨q, j⟩ := c
    show liftPath (FreeGroup.toWord (σ (g j))) (presInclGroupHom f ρ σ g hg q)
      = (liftPath (FreeGroup.toWord (ρ j)) q).map
          (fun eb => ((presInclGroupHom f ρ σ g hg eb.1.1, f eb.1.2), eb.2))
    rw [hg j, toWord_map f hf]
    exact liftPath_map f (presInclGroupHom f ρ σ g hg) (fun _ => rfl) _ q


end Comb

namespace Comb


variable {X Y Z : Complex2.{u}}

/-! ### Functoriality of the universal cover -/

theorem endpt_mapPath h : ∀ (q : List (X.E × Bool)) (a : X.V),
    endpt Y (h.onV a) (mapPath h q) = h.onV (endpt X a q) := by
  intro q
  induction q with
  | nil => intro a; rfl
  | cons eb t ih =>
      intro a
      show endpt Y (germTgt Y.src Y.tgt (h.onE eb.1, eb.2)) (mapPath h t) = _
      rw [germTgt_onE h eb]
      exact ih (germTgt X.src X.tgt eb)

variable (x₀ : X.V)

/-- The image of a path from `x₀` under a cellular map. -/
def mapPathFrom (h : Hom X Y) (p : PathFrom X x₀) : PathFrom Y (h.onV x₀) :=
  ⟨mapPath h p.1, by
    rw [endpt_mapPath h p.1 x₀]
    exact isPath_mapPath h p.2⟩

theorem endpt_mapPathFrom h p :
    endpt Y (h.onV x₀) (mapPathFrom x₀ h p).1 = h.onV (endpt X x₀ p.1) :=
  endpt_mapPath h p.1 x₀

/-- The map of universal covers induced by a cellular map, on vertices. -/
def univLiftV (h : Hom X Y) (c : UV X x₀) : UV Y (h.onV x₀) :=
  Quotient.map (mapPathFrom x₀ h) (by
    intro p q hpq
    show Htpy Y (h.onV x₀) (endpt Y (h.onV x₀) (mapPathFrom x₀ h p).1)
      (mapPathFrom x₀ h p).1 (mapPathFrom x₀ h q).1
    rw [endpt_mapPathFrom]
    exact mapPath_htpy h hpq) c

@[simp] theorem univLiftV_mk (h : Hom X Y) (p : PathFrom X x₀) :
    univLiftV x₀ h (UV.mk p) = UV.mk (mapPathFrom x₀ h p) := rfl

@[simp] theorem endV_univLiftV (h : Hom X Y) (c : UV X x₀) :
    endV (univLiftV x₀ h c) = h.onV (endV c) := by
  induction c using UV.ind with
  | h p => exact endpt_mapPathFrom x₀ h p

/-- On germs issued from the endpoint, the lift commutes with extension of classes. -/
theorem univLiftV_extend (h : Hom X Y) {eb : X.E × Bool} {c : UV X x₀}
    (hc : endV c = germSrc X.src X.tgt eb) :
    univLiftV x₀ h (extend eb c) = extend (h.onE eb.1, eb.2) (univLiftV x₀ h c) := by
  induction c using UV.ind with
  | h p =>
      have hpos : endpt X x₀ p.1 = germSrc X.src X.tgt eb := hc
      have hgerm :=
        germSrc_onE h eb
      have hpos' : endpt Y (h.onV x₀) (mapPathFrom x₀ h p).1
          = germSrc Y.src Y.tgt (h.onE eb.1, eb.2) := by
        rw [endpt_mapPathFrom, hgerm, hpos]
      have hl : (mapPathFrom x₀ h (extendP eb p)).1
          = (extendP (h.onE eb.1, eb.2) (mapPathFrom x₀ h p)).1 := by
        rw [extendP_pos hpos']
        show mapPath h (extendP eb p).1 = mapPath h p.1 ++ [(h.onE eb.1, eb.2)]
        rw [extendP_pos hpos]
        simp [mapPath]
      refine Quotient.sound ?_
      show Htpy Y (h.onV x₀) (endpt Y (h.onV x₀) (mapPathFrom x₀ h (extendP eb p)).1)
        (mapPathFrom x₀ h (extendP eb p)).1 (extendP (h.onE eb.1, eb.2) (mapPathFrom x₀ h p)).1
      rw [hl]
      exact Htpy.refl _

/-- The map of universal covers induced by a cellular map, on edges. -/
def univLiftE (h : Hom X Y) (E : UE X x₀) : UE Y (h.onV x₀) :=
  ⟨(univLiftV x₀ h E.1.1, h.onE E.1.2), by
    rw [endV_univLiftV, E.2, h.src_onE]⟩

/-- The map of universal covers induced by a cellular map, on two-cells. -/
def univLiftF (h : Hom X Y) (F : UF X x₀) : UF Y (h.onV x₀) :=
  ⟨(univLiftV x₀ h F.1.1, h.onF F.1.2), by
    rw [endV_univLiftV, F.2, h.base_onF]⟩

theorem univLiftV_liftGerm (h : Hom X Y) {c : UV X x₀} {eb : X.E × Bool}
    (hc : endV c = germSrc X.src X.tgt eb)
    (hc' : endV (univLiftV x₀ h c) = germSrc Y.src Y.tgt (h.onE eb.1, eb.2)) :
    liftGerm (univLiftV x₀ h c) (h.onE eb.1, eb.2) hc'
      = (univLiftE x₀ h (liftGerm c eb hc).1, (liftGerm c eb hc).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact (univLiftV_extend x₀ h (eb := (e, false)) hc).symm

theorem uLiftPath_univLiftV (h : Hom X Y) : ∀ (q : List (X.E × Bool)) (c : UV X x₀) (w : X.V),
    IsPath X.src X.tgt q (endV c) w →
      uLiftPath (mapPath h q) (univLiftV x₀ h c)
        = (uLiftPath q c).map (fun Eb => (univLiftE x₀ h Eb.1, Eb.2)) := by
  intro q
  induction q with
  | nil => intro c w _; rfl
  | cons eb t ih =>
      intro c w hq
      have hc := hq.1
      have hc' : endV (univLiftV x₀ h c) = germSrc Y.src Y.tgt (h.onE eb.1, eb.2) := by simp_all [endV_univLiftV, germSrc_onE]
      have hnext : IsPath X.src X.tgt t (endV (extend eb c)) w := by simp_all [endV_extend]
      show uLiftPath ((h.onE eb.1, eb.2) :: mapPath h t) (univLiftV x₀ h c) = _
      rw [uLiftPath_cons hc', uLiftPath_cons hc, List.map_cons,
        univLiftV_liftGerm x₀ h hc hc', ← univLiftV_extend x₀ h hc,
        ih (extend eb c) w hnext]

variable (X) in
/-- **The lift of a cellular map to the universal covers.** -/
def univLift (h : Hom X Y) (x₀ : X.V) :
    Hom (uCover X x₀) (uCover Y (h.onV x₀)) where
  onV := univLiftV x₀ h
  onE := univLiftE x₀ h
  onF := univLiftF x₀ h
  src_onE := fun _ => rfl
  tgt_onE := by
    intro E
    exact (univLiftV_extend x₀ h (eb := (E.1.2, true)) E.2).symm
  base_onF := fun _ => rfl
  att_onF := by
    intro F
    have hbase : endV F.1.1 = X.base F.1.2 := F.2
    have hatt : IsPath X.src X.tgt (X.att F.1.2) (endV F.1.1) (X.base F.1.2) := by
      rw [hbase]; exact X.att_isLoop F.1.2
    show uLiftPath (Y.att (h.onF F.1.2)) (univLiftV x₀ h F.1.1) = _
    rw [h.att_onF F.1.2]
    exact uLiftPath_univLiftV x₀ h (X.att F.1.2) F.1.1 (X.base F.1.2) hatt

/-! ### `π₂`, the Hurewicz map and the Cockcroft property -/

variable (X) in
/-- **The second homotopy module** of a two-complex at a base vertex: the two-cycles of its
universal cover.  (A two-complex has no three-cells, so `π₂ = H₂` of the universal cover is
the kernel of `∂₂`.) -/
def Pi2 x₀ : Submodule ℤ ((uCover X x₀).F →₀ ℤ) :=
  LinearMap.ker (bdry2 (uCover X x₀))

variable (X) in
/-- **The Hurewicz map** `π₂(X) → H₂(X)`: push a two-cycle of the universal cover down to the
complex. -/
def hurewicz x₀ : ((uCover X x₀).F →₀ ℤ) →ₗ[ℤ] (X.F →₀ ℤ) :=
  chain2 (univProj X x₀)

/-- **A cellular map is zero on `π₂`**: the induced map of two-chains of the universal covers
kills every two-cycle. -/
def ZeroPi2 (h : Hom X Y) : Prop :=
  ∀ (x₀ : X.V) (c : (uCover X x₀).F →₀ ℤ), c ∈ Pi2 X x₀ → chain2 (univLift X h x₀) c = 0

/-- The lift of a cellular map carries `π₂` into `π₂`. -/
theorem mem_pi2_chain2_univLift h {x₀} {c : (uCover X x₀).F →₀ ℤ}
    (hc : c ∈ Pi2 X x₀) : chain2 (univLift X h x₀) c ∈ Pi2 Y (h.onV x₀) := by
  have hchain := bdry2_chain2 (univLift X h x₀) c
  have hzero := hc
  show bdry2 (uCover Y (h.onV x₀)) (chain2 (univLift X h x₀) c) = 0
  rw [hchain, hzero, map_zero]

end Comb

namespace Comb


/-! ### Identity and composition of cellular maps -/

/-- The identity cellular map. -/
def Hom.id (X : Complex2.{u}) : Hom X X where
  onV := _root_.id
  onE := _root_.id
  onF := _root_.id
  src_onE := fun _ => rfl
  tgt_onE := fun _ => rfl
  base_onF := fun _ => rfl
  att_onF := fun f => by simp

/-- The composition of cellular maps. -/
def Hom.comp {X Y Z : Complex2.{u}} (g : Hom Y Z) (h : Hom X Y) : Hom X Z where
  onV := g.onV ∘ h.onV
  onE := g.onE ∘ h.onE
  onF := g.onF ∘ h.onF
  src_onE := fun e => by
    show Z.src (g.onE (h.onE e)) = g.onV (h.onV (X.src e))
    rw [g.src_onE, h.src_onE]
  tgt_onE := fun e => by
    show Z.tgt (g.onE (h.onE e)) = g.onV (h.onV (X.tgt e))
    rw [g.tgt_onE, h.tgt_onE]
  base_onF := fun f => by
    show Z.base (g.onF (h.onF f)) = g.onV (h.onV (X.base f))
    rw [g.base_onF, h.base_onF]
  att_onF := fun f => by
    show Z.att (g.onF (h.onF f)) = (X.att f).map (fun eb => (g.onE (h.onE eb.1), eb.2))
    rw [g.att_onF, h.att_onF]
    simp

end Comb

section
open scoped unitInterval
namespace ContinuousEdgeWords
variable {G H : Comb.Complex2} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (h : Comb.Hom G H) (f : C(X, Y)) (v : G.V → X) (w : H.V → Y)
  (edge : ∀ e, Path (v (G.src e)) (v (G.tgt e)))
  (edge' : ∀ e, Path (w (H.src e)) (w (H.tgt e)))
  (hv : ∀ a, f (v a) = w (h.onV a))
  (he : ∀ e t, f (edge e t) = edge' (h.onE e) t)

include hv he in
theorem realize_map_apply (l : List (G.E × Bool)) {a b : G.V}
    (hl : Comb.IsPath G.src G.tgt l a b) (t : I) :
    f (realize G.src G.tgt v edge l hl t) =
      realize H.src H.tgt w edge' (Comb.mapPath h l) (Comb.isPath_mapPath h hl) t := by
  have same_start {a a' b : H.V} (m : List (H.E × Bool)) (ha : a = a')
      (h₁ : Comb.IsPath H.src H.tgt m a b) (h₂ : Comb.IsPath H.src H.tgt m a' b) (s : I) :
      realize H.src H.tgt w edge' m h₁ s = realize H.src H.tgt w edge' m h₂ s := by
    subst a'
    rfl
  induction l generalizing a t with
  | nil => exact hv a
  | cons g l ih =>
    change f (((germPath G.src G.tgt v edge g).cast _ _).trans
      (realize G.src G.tgt v edge l hl.2) t) =
      (((germPath H.src H.tgt w edge' (h.onE g.1, g.2)).cast _ _).trans
        (realize H.src H.tgt w edge' (Comb.mapPath h l) _) t)
    simp [Path.trans_apply, Path.cast_coe]
    split_ifs
    · cases g with
      | mk e o => cases o <;> exact he e _
    · apply (ih hl.2 _).trans
      exact same_start (Comb.mapPath h l) (Comb.germTgt_onE h g).symm
        (Comb.isPath_mapPath h hl.2) (Comb.isPath_mapPath h hl).2 _

end ContinuousEdgeWords

namespace ClassicalGraphModel.BoundaryWords
open RelativeAttachment
variable {V W J K : Type} [TopologicalSpace V] [TopologicalSpace W]
  {r : BoundaryFamily J (Fin 1 → ℝ) → V}
  {s : BoundaryFamily K (Fin 1 → ℝ) → W}

def map (h : Comb.Hom (graphCx r) (graphCx s)) (b : BoundaryWords r) : BoundaryWords s where
  vertex := h.onV ∘ b.vertex
  word i := Comb.mapPath h (b.word i)
  isPath i := Comb.isPath_mapPath h (b.isPath i)

theorem map_comp {Z L : Type} [TopologicalSpace Z]
    {t : BoundaryFamily L (Fin 1 → ℝ) → Z}
    (h : Comb.Hom (graphCx r) (graphCx s))
    (k : Comb.Hom (graphCx s) (graphCx t)) (b : BoundaryWords r) :
    (b.map h).map k = b.map (k.comp h) := by
  cases b
  simp only [map, Comb.mapPath, List.map_map, Comb.Hom.comp]
  rfl

theorem loopWord_map (h : Comb.Hom (graphCx r) (graphCx s)) (b : BoundaryWords r) :
    (b.map h).loopWord = Comb.mapPath h b.loopWord := by
  simp [loopWord, map, Comb.mapPath, Comb.revPath,
    List.append_eq, List.map_append, List.map_reverse, List.map_map]
  rfl

theorem boundaryMap_map (h : Comb.Hom (graphCx r) (graphCx s))
    (f : C(DiskAttachment r, DiskAttachment s))
    (hv : ∀ a, f (old r _ a) = old s _ (h.onV a))
    (he : ∀ e t, f (graphEdgePath r e t) = graphEdgePath s (h.onE e) t)
    (b : BoundaryWords r) :
    f.comp b.boundaryMap = (b.map h).boundaryMap := by
  ext x
  obtain ⟨⟨i, t⟩, hi⟩ := squareSideQuotient_surjective (unitBoundarySquareHomeomorph x)
  change f (b.squareMap (unitBoundarySquareHomeomorph x)) =
    (b.map h).squareMap (unitBoundarySquareHomeomorph x)
  erw [← hi, squareMap_side, squareMap_side]
  exact ContinuousEdgeWords.realize_map_apply h f (old r _) (old s _)
    (graphEdgePath r) (graphEdgePath s) hv he (b.word i) (b.isPath i) t

end ClassicalGraphModel.BoundaryWords
end

namespace Comb


variable {K D L : Complex2.{u}}

/-! ### Transport of edge paths along a map of graphs -/

/-- A map of graphs takes edge paths to edge paths. -/
theorem isPath_map {V E V' E' : Type*} {src tgt : E → V} {src' tgt' : E' → V'}
    (fV : V → V') (fE : E → E') (hs : ∀ e, src' (fE e) = fV (src e))
    (ht : ∀ e, tgt' (fE e) = fV (tgt e)) :
    ∀ {q : List (E × Bool)} {a b : V}, IsPath src tgt q a b →
      IsPath src' tgt' (q.map fun eb => (fE eb.1, eb.2)) (fV a) (fV b) := by
  intro q
  induction q with
  | nil => simp
  | cons eb q ih =>
      rintro a b ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · grind [germSrc]
      · obtain ⟨e, s⟩ := eb
        cases s <;> simp_all

/-! ### The cells of `L` off `D` -/

/-- The vertices of `L` which do not come from `D`. -/
def OffV (i : Hom D L) : Type u := {v : L.V // ∀ d, i.onV d ≠ v}

/-- The edges of `L` which do not come from `D`. -/
def OffE (i : Hom D L) : Type u := {e : L.E // ∀ d, i.onE d ≠ e}

/-- The two-cells of `L` which do not come from `D`. -/
def OffF (i : Hom D L) : Type u := {f : L.F // ∀ d, i.onF d ≠ f}

open Classical in
/-- The vertex map `L → E`: a vertex coming from `D` goes to its image in `K`, any other
vertex survives. -/
def pushV (p : Hom D K) (i : Hom D L) (v : L.V) : K.V ⊕ OffV i :=
  if h : ∃ d, i.onV d = v then Sum.inl (p.onV h.choose) else Sum.inr ⟨v, fun d hd => h ⟨d, hd⟩⟩

open Classical in
/-- The edge map `L → E`. -/
def pushE (p : Hom D K) (i : Hom D L) (e : L.E) : K.E ⊕ OffE i :=
  if h : ∃ d, i.onE d = e then Sum.inl (p.onE h.choose) else Sum.inr ⟨e, fun d hd => h ⟨d, hd⟩⟩

open Classical in
/-- The two-cell map `L → E`. -/
def pushF (p : Hom D K) (i : Hom D L) (f : L.F) : K.F ⊕ OffF i :=
  if h : ∃ d, i.onF d = f then Sum.inl (p.onF h.choose) else Sum.inr ⟨f, fun d hd => h ⟨d, hd⟩⟩

theorem pushV_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onV) (d : D.V) :
    pushV p i (i.onV d) = Sum.inl (p.onV d) := by
  have h : ∃ d', i.onV d' = i.onV d := ⟨d, rfl⟩
  rw [pushV, dif_pos h, hi h.choose_spec]

theorem pushE_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onE) (d : D.E) :
    pushE p i (i.onE d) = Sum.inl (p.onE d) := by
  have h : ∃ d', i.onE d' = i.onE d := ⟨d, rfl⟩
  rw [pushE, dif_pos h, hi h.choose_spec]

theorem pushF_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onF) (d : D.F) :
    pushF p i (i.onF d) = Sum.inl (p.onF d) := by
  have h : ∃ d', i.onF d' = i.onF d := ⟨d, rfl⟩
  rw [pushF, dif_pos h, hi h.choose_spec]

theorem pushV_of_off (p : Hom D K) (i : Hom D L) (v : OffV i) :
    pushV p i v.1 = Sum.inr v := by
  rw [pushV, dif_neg (by rintro ⟨d, hd⟩; exact v.2 d hd)]
  rfl

theorem pushE_of_off (p : Hom D K) (i : Hom D L) (e : OffE i) :
    pushE p i e.1 = Sum.inr e := by
  rw [pushE, dif_neg (by rintro ⟨d, hd⟩; exact e.2 d hd)]
  rfl

theorem pushF_of_off (p : Hom D K) (i : Hom D L) (f : OffF i) :
    pushF p i f.1 = Sum.inr f := by
  rw [pushF, dif_neg (by rintro ⟨d, hd⟩; exact f.2 d hd)]
  rfl

/-! ### The pushout complex -/

section

variable (p : Hom D K) (i : Hom D L)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)

def psrc : K.E ⊕ OffE i → K.V ⊕ OffV i :=
  Sum.elim (fun e => Sum.inl (K.src e)) (fun e => pushV p i (L.src e.1))

def ptgt : K.E ⊕ OffE i → K.V ⊕ OffV i :=
  Sum.elim (fun e => Sum.inl (K.tgt e)) (fun e => pushV p i (L.tgt e.1))

include hiV hiE in
theorem psrc_pushE (e : L.E) : psrc p i (pushE p i e) = pushV p i (L.src e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE d]
    show Sum.inl (K.src (p.onE d)) = _
    rw [p.src_onE, i.src_onE, pushV_of_mem p hiV]
  · have he : (⟨e, fun d hd => h ⟨d, hd⟩⟩ : OffE i).1 = e := rfl
    rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
    rfl

include hiV hiE in
theorem ptgt_pushE e : ptgt p i (pushE p i e) = pushV p i (L.tgt e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE d]
    show Sum.inl (K.tgt (p.onE d)) = _
    rw [p.tgt_onE, i.tgt_onE, pushV_of_mem p hiV]
  · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
    rfl

/-- **The cellular pushout `E = K ∪_p L`.**  Its vertices, edges and two-cells are those of
`K` together with those of `L` which do not come from `D`; a cell of `L` coming from `D` is
identified with its image under `p`. -/
def pushoutComplex : Complex2.{u} where
  V := K.V ⊕ OffV i
  E := K.E ⊕ OffE i
  F := K.F ⊕ OffF i
  src := psrc p i
  tgt := ptgt p i
  base := Sum.elim (fun f => Sum.inl (K.base f)) (fun f => pushV p i (L.base f.1))
  att := Sum.elim (fun f => (K.att f).map fun eb => (Sum.inl eb.1, eb.2))
    (fun f => (L.att f.1).map fun eb => (pushE p i eb.1, eb.2))
  att_isLoop := by
    rintro (f | f)
    · exact isPath_map (src := K.src) (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl) (fun _ => rfl)
        (K.att_isLoop f)
    · exact isPath_map (src := L.src) (tgt := L.tgt) (pushV p i) (pushE p i)
        (psrc_pushE p i hiV hiE) (ptgt_pushE p i hiV hiE) (L.att_isLoop f.1)



theorem pushoutComplex_src_pushE e :
    (pushoutComplex p i hiV hiE).src (pushE p i e) = pushV p i (L.src e) :=
  psrc_pushE p i hiV hiE e

theorem pushoutComplex_tgt_pushE e :
    (pushoutComplex p i hiV hiE).tgt (pushE p i e) = pushV p i (L.tgt e) :=
  ptgt_pushE p i hiV hiE e

/-- The inclusion `K ⊆ E`. -/
def pushoutInl : Hom K (pushoutComplex p i hiV hiE) where
  onV := Sum.inl
  onE := Sum.inl
  onF := Sum.inl
  src_onE := fun _ => rfl
  tgt_onE := fun _ => rfl
  base_onF := fun _ => rfl
  att_onF := fun _ => rfl

include hiV hiE in
theorem att_pushF (hiF : Function.Injective i.onF) f :
    (pushoutComplex p i hiV hiE).att (pushF p i f) =
      (L.att f).map fun eb => (pushE p i eb.1, eb.2) := by
  by_cases h : ∃ d, i.onF d = f
  · obtain ⟨d, rfl⟩ := h
    rw [pushF_of_mem p hiF d]
    show (K.att (p.onF d)).map (fun eb => (Sum.inl eb.1, eb.2)) = _
    rw [p.att_onF, i.att_onF]
    simp [Function.comp, pushE_of_mem p hiE]
  · rw [pushF_of_off p i ⟨f, fun d hd => h ⟨d, hd⟩⟩]
    rfl

include hiV hiE in
theorem base_pushF (hiF : Function.Injective i.onF) f :
    (pushoutComplex p i hiV hiE).base (pushF p i f) = pushV p i (L.base f) := by
  by_cases h : ∃ d, i.onF d = f
  · obtain ⟨d, rfl⟩ := h
    rw [pushF_of_mem p hiF d]
    show Sum.inl (K.base (p.onF d)) = _
    rw [p.base_onF, i.base_onF, pushV_of_mem p hiV]
  · rw [pushF_of_off p i ⟨f, fun d hd => h ⟨d, hd⟩⟩]
    rfl

/-- The cellular map `L → E`. -/
def pushoutMap (hiF : Function.Injective i.onF) :
    Hom L (pushoutComplex p i hiV hiE) where
  onV := pushV p i
  onE := pushE p i
  onF := pushF p i
  src_onE := pushoutComplex_src_pushE p i hiV hiE
  tgt_onE := pushoutComplex_tgt_pushE p i hiV hiE
  base_onF := base_pushF p i hiV hiE hiF
  att_onF := att_pushF p i hiV hiE hiF

/-- **The pushout square commutes**: a cell of `D` has the same image in `E` whether it is
pushed into `L` or mapped into `K`. -/
theorem pushout_comm hiF :
    (pushoutMap p i hiV hiE hiF).comp i = (pushoutInl p i hiV hiE).comp p := by
  have hV := pushV_of_mem p hiV
  have hE := pushE_of_mem p hiE
  have hF := pushF_of_mem p hiF
  have : ∀ (X Y : Complex2.{u}) (f g : Hom X Y), f.onV = g.onV → f.onE = g.onE →
      f.onF = g.onF → f = g := by
    rintro X Y ⟨a, b, c, _, _, _, _⟩ ⟨a', b', c', _, _, _, _⟩ h1 h2 h3
    cases h1; cases h2; cases h3; rfl
  aesop

/-! ### The universal property -/

variable {M : Complex2.{u}}

/-- The map out of the pushout induced by a compatible pair of maps. -/
def pushoutLift (f : Hom K M) (g : Hom L M)
    (hV : ∀ d, g.onV (i.onV d) = f.onV (p.onV d))
    (hE : ∀ d, g.onE (i.onE d) = f.onE (p.onE d)) : Hom (pushoutComplex p i hiV hiE) M := by
  have lV v : Sum.elim f.onV (fun w => g.onV w.1) (pushV p i v) = g.onV v := by
    by_cases h : ∃ d, i.onV d = v
    · obtain ⟨d, rfl⟩ := h; rw [pushV_of_mem p hiV d]; exact (hV d).symm
    · rw [pushV_of_off p i ⟨v, fun d hd => h ⟨d, hd⟩⟩]; rfl
  have lE e : Sum.elim f.onE (fun w => g.onE w.1) (pushE p i e) = g.onE e := by
    by_cases h : ∃ d, i.onE d = e
    · obtain ⟨d, rfl⟩ := h; rw [pushE_of_mem p hiE d]; exact (hE d).symm
    · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]; rfl
  exact
    { onV := Sum.elim f.onV (fun w => g.onV w.1)
      onE := Sum.elim f.onE (fun w => g.onE w.1)
      onF := Sum.elim f.onF (fun w => g.onF w.1)
      src_onE := by rintro (e | e); exact f.src_onE e; exact (g.src_onE e.1).trans (lV _).symm
      tgt_onE := by rintro (e | e); exact f.tgt_onE e; exact (g.tgt_onE e.1).trans (lV _).symm
      base_onF := by rintro (c | c); exact f.base_onF c; exact (g.base_onF c.1).trans (lV _).symm
      att_onF := by
        rintro (c | c)
        · simpa [pushoutComplex, Function.comp_def] using f.att_onF c
        · simpa [pushoutComplex, List.map_map, Function.comp_def, lE] using g.att_onF c.1 }




/-! ### Finiteness -/

end

/-! ### Functoriality in the term upstairs -/

section Functor

variable {L' : Complex2.{u}}

theorem functor_hV (p : Hom D K) (j : Hom D L) (j' : Hom D L') (k : Hom L L')
    (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
    (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j') (d : D.V) :
    ((pushoutMap p j' hj'V hj'E hj'F).comp k).onV (j.onV d) =
      (pushoutInl p j' hj'V hj'E).onV (p.onV d) := by
  show pushV p j' (k.onV (j.onV d)) = Sum.inl (p.onV d)
  rw [show k.onV (j.onV d) = j'.onV d from congrFun (congrArg Hom.onV hkj) d,
    pushV_of_mem p hj'V]

theorem functor_hE (p : Hom D K) (j : Hom D L) (j' : Hom D L') (k : Hom L L')
    (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
    (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j') (d : D.E) :
    ((pushoutMap p j' hj'V hj'E hj'F).comp k).onE (j.onE d) =
      (pushoutInl p j' hj'V hj'E).onE (p.onE d) := by
  show pushE p j' (k.onE (j.onE d)) = Sum.inl (p.onE d)
  rw [show k.onE (j.onE d) = j'.onE d from congrFun (congrArg Hom.onE hkj) d,
    pushE_of_mem p hj'E]

/-- The map of pushouts induced by an inclusion `L ⊆ L'` of terms over `D`. -/
def pushoutFunctor (p : Hom D K) (j : Hom D L) (j' : Hom D L') (k : Hom L L')
    (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
    (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
    (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j') :
    Hom (pushoutComplex p j hjV hjE) (pushoutComplex p j' hj'V hj'E) :=
  pushoutLift p j hjV hjE (pushoutInl p j' hj'V hj'E) ((pushoutMap p j' hj'V hj'E hj'F).comp k)
    (functor_hV p j j' k hj'V hj'E hj'F hkj) (functor_hE p j j' k hj'V hj'E hj'F hkj)

/-- A cell of `L` off `D` stays off `D` in a larger term `L'`. -/
theorem off_map_V {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkV : Function.Injective k.onV) (hkj : k.comp j = j') (w : OffV j) :
    ∀ d, j'.onV d ≠ k.onV w.1 := by
  intro d hd
  refine w.2 d (hkV ?_)
  rw [show k.onV (j.onV d) = j'.onV d from congrFun (congrArg Hom.onV hkj) d, hd]

theorem off_map_E {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkE : Function.Injective k.onE) (hkj : k.comp j = j') (w : OffE j) :
    ∀ d, j'.onE d ≠ k.onE w.1 := by
  intro d hd
  refine w.2 d (hkE ?_)
  rw [show k.onE (j.onE d) = j'.onE d from congrFun (congrArg Hom.onE hkj) d, hd]

theorem off_map_F {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkF : Function.Injective k.onF) (hkj : k.comp j = j') (w : OffF j) :
    ∀ d, j'.onF d ≠ k.onF w.1 := by
  intro d hd
  refine w.2 d (hkF ?_)
  rw [show k.onF (j.onF d) = j'.onF d from congrFun (congrArg Hom.onF hkj) d, hd]

end Functor

/-! ### Connectivity -/

section Connected

/-- **The pushout of connected complexes is connected.** -/
theorem isConnected_pushoutComplex (p : Hom D K) (i : Hom D L)
    (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
    (hK : IsConnected K) (hL : IsConnected L) (d₀ : D.V) :
    IsConnected (pushoutComplex p i hiV hiE) := by
  set E := pushoutComplex p i hiV hiE
  set b := Sum.inl (p.onV d₀)
  have key : ∀ x, (∃ q, IsPath E.src E.tgt q x b) ∧ ∃ q, IsPath E.src E.tgt q b x := by
    rintro (a | w)
    · obtain ⟨q₁, hq₁⟩ := hK a (p.onV d₀)
      obtain ⟨q₂, hq₂⟩ := hK (p.onV d₀) a
      exact ⟨⟨_, isPath_map (src := K.src) (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl)
          (fun _ => rfl) hq₁⟩,
        ⟨_, isPath_map (src := K.src) (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl)
          (fun _ => rfl) hq₂⟩⟩
    · have hw := pushV_of_off p i w
      have hd := pushV_of_mem p hiV d₀
      obtain ⟨q₁, hq₁⟩ := hL w.1 (i.onV d₀)
      obtain ⟨q₂, hq₂⟩ := hL (i.onV d₀) w.1
      have h₁ := isPath_map (src := L.src) (tgt := L.tgt) (pushV p i) (pushE p i)
        (pushoutComplex_src_pushE p i hiV hiE) (pushoutComplex_tgt_pushE p i hiV hiE) hq₁
      have h₂ := isPath_map (src := L.src) (tgt := L.tgt) (pushV p i) (pushE p i)
        (pushoutComplex_src_pushE p i hiV hiE) (pushoutComplex_tgt_pushE p i hiV hiE) hq₂
      rw [hw, hd] at h₁
      rw [hw, hd] at h₂
      exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩
  intro x y
  obtain ⟨⟨q₁, hq₁⟩, -⟩ := key x
  obtain ⟨-, ⟨q₂, hq₂⟩⟩ := key y
  exact ⟨q₁ ++ q₂, hq₁.append hq₂⟩

end Connected

end Comb

namespace Comb


variable {A X Y Z : Complex2.{u}}

/-! ### Reachable cells -/

/-- `Reach X x₀ v` : the vertex `v` is joined to `x₀` by an edge path. -/
def Reach (X : Complex2.{u}) (x₀ v : X.V) : Prop := ∃ p, IsPath X.src X.tgt p x₀ v

theorem reach_self (X : Complex2.{u}) x₀ : Reach X x₀ x₀ := ⟨[], rfl⟩

theorem Reach.trans_path {x₀ a b : X.V} (h : Reach X x₀ a) {p : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p a b) : Reach X x₀ b := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q ++ p, hq.append hp⟩

theorem Reach.tgt_of_src {x₀} {e} (h : Reach X x₀ (X.src e)) :
    Reach X x₀ (X.tgt e) :=
  h.trans_path (p := [(e, true)]) ⟨rfl, rfl⟩

theorem Reach.src_of_tgt {x₀} {e} (h : Reach X x₀ (X.tgt e)) :
    Reach X x₀ (X.src e) :=
  h.trans_path (p := [(e, false)]) ⟨rfl, rfl⟩

theorem Reach.src_of_germSrc {x₀} {eb}
    (h : Reach X x₀ (germSrc X.src X.tgt eb)) : Reach X x₀ (X.src eb.1) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => exact h
  | false => exact Reach.src_of_tgt h

theorem Reach.germSrc_of_src {x₀} {eb}
    (h : Reach X x₀ (X.src eb.1)) : Reach X x₀ (germSrc X.src X.tgt eb) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => exact h
  | false => exact Reach.tgt_of_src h

/-- Every edge of a path issued from a reachable vertex is reachable. -/
theorem reach_of_mem_path {x₀} :
    ∀ {l : List (X.E × Bool)} {a b : X.V}, IsPath X.src X.tgt l a b → Reach X x₀ a →
      ∀ eb ∈ l, Reach X x₀ (X.src eb.1)
  | [], _, _, _, _, _, hm => absurd hm List.not_mem_nil
  | eb :: t, a, b, hl, ha, eb', hm => by
      have ha' : Reach X x₀ (germSrc X.src X.tgt eb) := hl.1 ▸ ha
      have htail :=
        ha'.trans_path (p := [eb]) ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hm with h | h
      · subst h; exact ha'.src_of_germSrc
      · exact reach_of_mem_path hl.2 htail eb' h

/-! ### The cells of the component -/

variable (X) in
/-- The vertices of the component of `x₀`. -/
def CV (x₀ : X.V) : Type u := {v : X.V // Reach X x₀ v}

variable (X) in
/-- The edges of the component of `x₀`. -/
def CE (x₀ : X.V) : Type u := {e : X.E // Reach X x₀ (X.src e)}

variable (X) in
/-- The two-cells of the component of `x₀`. -/
def CF (x₀ : X.V) : Type u := {f : X.F // Reach X x₀ (X.base f)}

variable {x₀ : X.V}

/-- The initial vertex of an edge of the component. -/
def cSrc (e : CE X x₀) : CV X x₀ := ⟨X.src e.1, e.2⟩

/-- The terminal vertex of an edge of the component. -/
def cTgt (e : CE X x₀) : CV X x₀ := ⟨X.tgt e.1, e.2.tgt_of_src⟩

open Classical in
/-- The list of oriented edges of the component carried by a list of oriented edges of the
ambient complex: unreachable edges are dropped (they never occur in the lists we lift). -/
def liftGerms (X : Complex2.{u}) x₀ (l : List (X.E × Bool)) :
    List (CE X x₀ × Bool) :=
  l.filterMap fun eb => if h : Reach X x₀ (X.src eb.1) then some (⟨eb.1, h⟩, eb.2) else none


@[simp] theorem liftGerms_append (X : Complex2.{u}) x₀ l l' :
    liftGerms X x₀ (l ++ l') = liftGerms X x₀ l ++ liftGerms X x₀ l' := by
  simp [liftGerms, List.filterMap_append]

theorem liftGerms_cons {eb : X.E × Bool} (h : Reach X x₀ (X.src eb.1))
    (l : List (X.E × Bool)) :
    liftGerms X x₀ (eb :: l) = ((⟨eb.1, h⟩ : CE X x₀), eb.2) :: liftGerms X x₀ l := by simp_all [liftGerms]

/-- The forgetful map on oriented edges of the component. -/
def cForget (eb : CE X x₀ × Bool) : X.E × Bool := (eb.1.1, eb.2)

@[simp] theorem liftGerms_map_cForget L :
    liftGerms X x₀ (L.map cForget) = L := by
  induction L with
  | nil => rfl
  | cons eb L ih =>
      rw [List.map_cons, liftGerms_cons (eb := cForget eb) eb.1.2, ih]
      rfl

theorem map_cForget_liftGerms {l}
    (h : ∀ eb ∈ l, Reach X x₀ (X.src eb.1)) :
    (liftGerms X x₀ l).map cForget = l := by
  induction l with
  | nil => rfl
  | cons eb l ih =>
      rw [liftGerms_cons (h eb List.mem_cons_self), List.map_cons,
        ih fun e he => h e (List.mem_cons_of_mem _ he)]
      rfl

@[simp] theorem cGermSrc (eb : CE X x₀ × Bool) :
    germSrc cSrc cTgt eb = ⟨germSrc X.src X.tgt (cForget eb), (eb.1.2).germSrc_of_src⟩ := by
  obtain ⟨e, b⟩ := eb
  cases b <;> rfl

@[simp] theorem cGermTgt (eb : CE X x₀ × Bool) :
    germTgt cSrc cTgt eb = ⟨germTgt X.src X.tgt (cForget eb), by
      obtain ⟨e, b⟩ := eb
      cases b
      · exact e.2
      · exact e.2.tgt_of_src⟩ := by
  obtain ⟨e, b⟩ := eb
  cases b <;> rfl

/-- A path of the ambient complex issued from a reachable vertex lifts to a path of the
component. -/
theorem isPath_liftGerms :
    ∀ {l : List (X.E × Bool)} {a b : X.V} (ha : Reach X x₀ a) (hb : Reach X x₀ b),
      IsPath X.src X.tgt l a b →
        IsPath (cSrc (X := X) (x₀ := x₀)) cTgt (liftGerms X x₀ l) ⟨a, ha⟩ ⟨b, hb⟩
  | [], a, b, ha, hb, hl => by
      exact Subtype.ext hl
  | eb :: t, a, b, ha, hb, hl => by
      have hsrc := (hl.1 ▸ ha).src_of_germSrc
      have htgt :=
        (hl.1 ▸ ha).trans_path (p := [eb]) ⟨rfl, rfl⟩
      rw [liftGerms_cons hsrc]
      refine ⟨?_, ?_⟩
      · aesop
      · have := isPath_liftGerms htgt hb hl.2
        rw [cGermTgt]
        exact this

/-! ### The component -/

variable (X) in
/-- **The connected component** of a vertex: the subcomplex of all cells reachable from
`x₀`. -/
def component (x₀ : X.V) : Complex2.{u} where
  V := CV X x₀
  E := CE X x₀
  F := CF X x₀
  src := cSrc
  tgt := cTgt
  base f := ⟨X.base f.1, f.2⟩
  att f := liftGerms X x₀ (X.att f.1)
  att_isLoop f := isPath_liftGerms f.2 f.2 (X.att_isLoop f.1)


instance (x₀ : X.V) [Finite X.E] : Finite (component X x₀).E := by
  show Finite (CE X x₀); unfold CE; infer_instance

instance (x₀ : X.V) [Finite X.F] : Finite (component X x₀).F := by
  show Finite (CF X x₀); unfold CF; infer_instance

/-- The component is connected. -/
theorem component_isConnected x₀ : IsConnected (component X x₀) := by
  rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩
  refine ⟨liftGerms X x₀ (revPath p ++ q), ?_⟩
  exact isPath_liftGerms _ _ ((isPath_revPath hp).append hq)

variable (X) in
/-- The inclusion of the component into the complex. -/
def componentIncl x₀ : Hom (component X x₀) X where
  onV := Subtype.val
  onE := Subtype.val
  onF := Subtype.val
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := by
    refine (map_cForget_liftGerms ?_).symm
    exact reach_of_mem_path (X.att_isLoop f.1) f.2




theorem componentIncl_injective_onF x₀ :
    Function.Injective (componentIncl X x₀).onF := fun _ _ h => Subtype.ext h

/-! ### Corestriction of a cellular map to a component -/

/-- Two cellular maps agreeing on cells of every dimension are equal. -/
theorem Hom.ext' {f g : Hom X Y} (hV : f.onV = g.onV) (hE : f.onE = g.onE)
    (hF : f.onF = g.onF) : f = g := by
  cases f; cases g; cases hV; cases hE; cases hF; rfl

/-! ### Homotopies take place inside the component -/

/-- An elementary homotopy of the ambient complex between paths issued from a reachable
vertex lifts to the component. -/
theorem step_liftGerms {a b} ha hb
    {l l'} (hstep : Step X a b l l') :
    Htpy (component X x₀) ⟨a, ha⟩ ⟨b, hb⟩ (liftGerms X x₀ l) (liftGerms X x₀ l') := by
  obtain ⟨hl, hl', hc⟩ := hstep
  have hPl := isPath_liftGerms ha hb hl
  have hPl' := isPath_liftGerms ha hb hl'
  rcases hc with ⟨p, q, eb, hlEq, hl'Eq⟩ | ⟨p, q, f, hlEq, hl'Eq⟩
  · have hmem : eb ∈ l := by
      rw [hlEq]; exact List.mem_append_right _ List.mem_cons_self
    have hsrc := reach_of_mem_path hl ha eb hmem
    refine Htpy.of_step ⟨hPl, hPl', Or.inl ⟨liftGerms X x₀ p, liftGerms X x₀ q,
      (⟨eb.1, hsrc⟩, eb.2), ?_, ?_⟩⟩
    · rw [hlEq, liftGerms_append, liftGerms_cons hsrc,
        liftGerms_cons (eb := revGerm eb) hsrc]
      rfl
    · rw [hl'Eq, liftGerms_append]
  · by_cases hatt : X.att f = []
    · have : liftGerms X x₀ l = liftGerms X x₀ l' := by
        rw [hlEq, hl'Eq, hatt]
        simp
      rw [this]
      exact Htpy.refl _
    · obtain ⟨eb, t, hsplit⟩ : ∃ eb t, X.att f = eb :: t := by
        cases hx : X.att f with
        | nil => exact absurd hx hatt
        | cons eb t => simp
      have hmem : eb ∈ l := by simp_all
      have hsrc := reach_of_mem_path hl ha eb hmem
      have hbase : Reach X x₀ (X.base f) := by
        have hloop := X.att_isLoop f
        rw [hsplit] at hloop
        rw [hloop.1]
        exact hsrc.germSrc_of_src
      refine Htpy.of_step ⟨hPl, hPl', Or.inr ⟨liftGerms X x₀ p, liftGerms X x₀ q,
        ⟨f, hbase⟩, ?_, ?_⟩⟩
      · rw [hlEq, liftGerms_append, liftGerms_append]
        rfl
      · rw [hl'Eq, liftGerms_append]

/-- **A homotopy of the ambient complex between paths issued from a reachable vertex already
takes place inside the component.** -/
theorem htpy_liftGerms {a b} ha hb
    {l l'} (h : Htpy X a b l l') :
    Htpy (component X x₀) ⟨a, ha⟩ ⟨b, hb⟩ (liftGerms X x₀ l) (liftGerms X x₀ l') := by
  induction h with
  | refl => exact Htpy.refl _
  | tail _ hstep ih =>
      refine (ih).trans ?_
      rcases hstep with hs | hs
      · exact step_liftGerms ha hb hs
      · exact (step_liftGerms ha hb hs).symm

/-! ### The universal cover of a component -/

theorem mapPath_componentIncl x₀ l :
    mapPath (componentIncl X x₀) l = l.map cForget := rfl

/-! ### Functoriality of the lift to universal covers -/

theorem univLiftV_comp (g : Hom Y Z) (f : Hom X Y) (x₀ : X.V) (c : UV X x₀) :
    univLiftV (f.onV x₀) g (univLiftV x₀ f c) = univLiftV x₀ (g.comp f) c := by
  induction c using UV.ind with
  | h p =>
      refine Quotient.sound ?_
      have hlist : mapPath g (mapPath f p.1) = mapPath (g.comp f) p.1 := by
        simp only [mapPath, List.map_map]
        rfl
      show Htpy Z (g.onV (f.onV x₀)) _ (mapPath g (mapPath f p.1)) (mapPath (g.comp f) p.1)
      rw [hlist]
      exact Htpy.refl _

theorem univLiftF_comp (g : Hom Y Z) (f : Hom X Y) (x₀ : X.V) (F : UF X x₀) :
    univLiftF (f.onV x₀) g (univLiftF x₀ f F) = univLiftF x₀ (g.comp f) F :=
  Subtype.ext (Prod.ext (univLiftV_comp g f x₀ F.1.1) rfl)

/-! ### Zero on `π₂` passes to components -/

/-- **Precomposition preserves being zero on `π₂`.** -/
theorem zeroPi2_comp_right (g : Hom Y Z) (f : Hom X Y) (hz : ZeroPi2 g) :
    ZeroPi2 (g.comp f) := by
  intro x₀ c hc
  have hcycle :=
    mem_pi2_chain2_univLift f hc
  have hg := hz (f.onV x₀) (chain2 (univLift X f x₀) c) hcycle
  have hfun := fun F => univLiftF_comp g f x₀ F
  have : Finsupp.mapDomain (univLift X (g.comp f) x₀).onF c
      = Finsupp.mapDomain (univLift Y g (f.onV x₀)).onF
        (Finsupp.mapDomain (univLift X f x₀).onF c) := by
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun F _ => (hfun F).symm
  show Finsupp.mapDomain (univLift X (g.comp f) x₀).onF c = 0
  rw [this]
  exact hg

end Comb

namespace Comb


variable {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α)

/-! ### The vertices: homotopy classes of edge paths are elements of `G` -/

/-- The class in `G = F/R` of the word spelled by (any representative of) a vertex of the
homotopy-theoretic universal cover. -/
def uvWord : UV (presComplex ρ) PUnit.unit → PresGroup ρ :=
  Quotient.lift (fun p : PathFrom (presComplex ρ) PUnit.unit => presWord ρ p.1)
    (fun _ _ h => presWord_htpy ρ h)

@[simp] theorem uvWord_mk p :
    uvWord ρ (UV.mk p) = presWord ρ p.1 := rfl

/-- Every list of oriented edges is a path of the presentation complex. -/
def presPath (l : List (α × Bool)) : PathFrom (presComplex ρ) PUnit.unit :=
  ⟨l, isPath_of_subsingleton _ _ _ _ _⟩

theorem uvWord_surjective : Function.Surjective (uvWord ρ) := by
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      refine ⟨UV.mk (presPath ρ w.toWord), ?_⟩
      show presWord ρ w.toWord = _
      unfold presWord
      rw [FreeGroup.mk_toWord]

theorem uvWord_injective : Function.Injective (uvWord ρ) := by
  intro c d h
  induction c using UV.ind with
  | h p =>
    induction d using UV.ind with
    | h q =>
      have hl := h
      have hpi : (Pi1.mk ⟨p.1, isPath_of_subsingleton _ _ _ _ _⟩ :
            Pi1 (presComplex ρ) PUnit.unit)
          = Pi1.mk ⟨q.1, isPath_of_subsingleton _ _ _ _ _⟩ :=
        (pi1PresEquiv ρ).injective hl
      exact Quotient.sound (Quotient.exact hpi)




/-! ### Extending a class by an edge multiplies its word by a generator -/

theorem uvWord_extend_true i c :
    uvWord ρ (extend (i, true) c) = uvWord ρ c * qof (relSub ρ) i := by
  induction c using UV.ind with
  | h p =>
      have h : endpt (presComplex ρ) PUnit.unit p.1
          = germSrc (presComplex ρ).src (presComplex ρ).tgt (i, true) := Subsingleton.elim _ _
      rw [extend_mk, uvWord_mk, extendP_pos h, uvWord_mk, presWord_append]
      rfl

theorem uvWord_extend_false i c :
    uvWord ρ (extend (i, false) c) = uvWord ρ c * (qof (relSub ρ) i)⁻¹ := by
  induction c using UV.ind with
  | h p =>
      have h : endpt (presComplex ρ) PUnit.unit p.1
          = germSrc (presComplex ρ).src (presComplex ρ).tgt (i, false) := Subsingleton.elim _ _
      rw [extend_mk, uvWord_mk, extendP_pos h, uvWord_mk, presWord_append]
      congr 1

/-! ### The isomorphism of complexes -/

/-- The map of edges: an edge of the homotopy-theoretic cover is a class `c` together with a
generator, and it goes to the edge `(uvWord c, i)` of the algebraic cover. -/
def uvEdge (E : UE (presComplex ρ) PUnit.unit) : (univCover ρ).E := (uvWord ρ E.1.1, E.1.2)

/-- The map of two-cells. -/
def uvFace (F : UF (presComplex ρ) PUnit.unit) : (univCover ρ).F := (uvWord ρ F.1.1, F.1.2)

/-- **The lift of a word in the two models agree.** -/
theorem map_uLiftPath_pres : ∀ (L : List (α × Bool)) (c : UV (presComplex ρ) PUnit.unit),
    (uLiftPath L c).map (fun Eb => (uvEdge ρ Eb.1, Eb.2)) = liftPath L (uvWord ρ c) := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons eb t ih =>
      intro c
      obtain ⟨i, b⟩ := eb
      have h : endV c = germSrc (presComplex ρ).src (presComplex ρ).tgt (i, b) :=
        Subsingleton.elim _ _
      rw [uLiftPath_cons h]
      cases b
      · rw [liftPath_cons_false, List.map_cons, ih (extend (i, false) c),
          uvWord_extend_false]
        have hhead : (uvEdge ρ (liftGerm c (i, false) h).1, (liftGerm c (i, false) h).2)
            = (((uvWord ρ c * (qof (relSub ρ) i)⁻¹, i) : (univCover ρ).E), false) := by
          show ((uvWord ρ (extend (i, false) c), i), false) = _
          rw [uvWord_extend_false]
        rw [hhead]
      · rw [liftPath_cons_true, List.map_cons, ih (extend (i, true) c), uvWord_extend_true]
        rfl

/-- **The homotopy-theoretic universal cover of a presentation complex is the algebraic
one.**  The cellular map sending the class of a path to the element of `G = F/R` it spells. -/
def presUnivHom : Hom (uCover (presComplex ρ) PUnit.unit) (univCover ρ) where
  onV := uvWord ρ
  onE := uvEdge ρ
  onF := uvFace ρ
  src_onE _ := rfl
  tgt_onE E := by
    show uvWord ρ E.1.1 * qof (relSub ρ) E.1.2 = uvWord ρ (extend (E.1.2, true) E.1.1)
    rw [uvWord_extend_true]
  base_onF _ := rfl
  att_onF F := by
    show liftPath (FreeGroup.toWord (ρ F.1.2)) (uvWord ρ F.1.1)
      = (uLiftPath ((presComplex ρ).att F.1.2) F.1.1).map (fun Eb => (uvEdge ρ Eb.1, Eb.2))
    rw [map_uLiftPath_pres]

/-! ### The cellular map is an isomorphism -/

theorem uvEdge_bijective : Function.Bijective (uvEdge ρ) := by
  constructor
  · rintro ⟨⟨c, i⟩, hc⟩ ⟨⟨d, i'⟩, hd⟩ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    subst h2
    exact Subtype.ext (Prod.ext (uvWord_injective ρ h1) rfl)
  · rintro ⟨q, i⟩
    obtain ⟨c, hc⟩ := uvWord_surjective ρ q
    exact ⟨⟨(c, i), Subsingleton.elim _ _⟩, by simp [uvEdge, hc]⟩

theorem uvFace_bijective : Function.Bijective (uvFace ρ) := by
  constructor
  · rintro ⟨⟨c, j⟩, hc⟩ ⟨⟨d, j'⟩, hd⟩ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    subst h2
    exact Subtype.ext (Prod.ext (uvWord_injective ρ h1) rfl)
  · rintro ⟨q, j⟩
    obtain ⟨c, hc⟩ := uvWord_surjective ρ q
    exact ⟨⟨(c, j), Subsingleton.elim _ _⟩, by simp [uvFace, hc]⟩

/-- The two-chains of the two models are identified. -/
theorem chain2_presUnivHom_surjective :
    Function.Surjective (chain2 (presUnivHom ρ)) := by
  intro v
  obtain ⟨u, hu⟩ := Finsupp.mapDomain_surjective (M := ℤ) (uvFace_bijective ρ).2 v
  exact ⟨u, hu⟩

/-- **A two-chain of the homotopy-theoretic universal cover is a cycle exactly when its image
in the algebraic model is.** -/
theorem mem_pi2_iff_bdry2_eq_zero (u : (uCover (presComplex ρ) PUnit.unit).F →₀ ℤ) :
    u ∈ Pi2 (presComplex ρ) PUnit.unit ↔ bdry2 (univCover ρ) (chain2 (presUnivHom ρ) u) = 0 := by
  rw [bdry2_chain2]
  constructor
  · intro hu
    have := hu
    rw [this, map_zero]
  · intro hu
    have hinj : Function.Injective (chain1 (presUnivHom ρ)) :=
      Finsupp.mapDomain_injective (uvEdge_bijective ρ).1
    exact hinj (by rw [hu, map_zero])


/-! ### Naturality in an inclusion of presentations -/

section Incl

variable {β K : Type u} [DecidableEq β] {σ : K → FreeGroup β}
variable (f : α → β) (hf : Function.Injective f) (g : J → K)
  (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j))

/-- The word spelled by the image of a path is the image of the word it spells. -/
theorem uvWord_univLiftV c :
    uvWord σ (univLiftV PUnit.unit (presInclHom f hf ρ σ g hg) c)
      = presInclGroupHom f ρ σ g hg (uvWord ρ c) := by
  induction c using UV.ind with
  | h p => rfl

/-- The identification of the two models is natural: it carries the lift of an inclusion of
presentation complexes to the universal covers to the algebraic one. -/
theorem uvFace_univLiftF F :
    uvFace σ (univLiftF (x₀ := PUnit.unit) (presInclHom f hf ρ σ g hg) F)
      = (univCoverInclHom f hf ρ σ g hg).onF (uvFace ρ F) := by
  show ((uvWord σ (univLiftV PUnit.unit (presInclHom f hf ρ σ g hg) F.1.1), g F.1.2) :
      (univCover σ).F) = Prod.map (presInclGroupHom f ρ σ g hg) g (uvWord ρ F.1.1, F.1.2)
  rw [uvWord_univLiftV]
  rfl

/-- The two lifts agree on two-chains. -/
theorem chain2_presUnivHom_square (u : (uCover (presComplex ρ) PUnit.unit).F →₀ ℤ) :
    chain2 (presUnivHom σ)
        (chain2 (univLift (presComplex ρ) (presInclHom f hf ρ σ g hg) PUnit.unit) u)
      = chain2 (univCoverInclHom f hf ρ σ g hg) (chain2 (presUnivHom ρ) u) := by
  show Finsupp.mapDomain (uvFace σ)
      (Finsupp.mapDomain ((univLift (presComplex ρ) (presInclHom f hf ρ σ g hg) PUnit.unit).onF) u)
    = Finsupp.mapDomain (univCoverInclHom f hf ρ σ g hg).onF
      (Finsupp.mapDomain (uvFace ρ) u)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  refine congrArg (fun h => Finsupp.mapDomain h u) ?_
  funext F
  exact uvFace_univLiftF ρ f hf g hg F

/-- **The topological and the algebraic readings of "the inclusion is zero on `π₂`" agree.**
On the left the definition used by the interface of Theorem A (the induced map of two-chains of
the homotopy-theoretic universal covers kills every two-cycle); on the right the condition
carried by `FiniteChains.PresChain`, stated in the algebraic model whose chain complex is the
Fox complex. -/
theorem zeroPi2_presInclHom_iff :
    ZeroPi2 (presInclHom f hf ρ σ g hg) ↔
      ∀ v, bdry2 (univCover ρ) v = 0 →
        chain2 (univCoverInclHom f hf ρ σ g hg) v = 0 := by
  constructor
  · intro hzero v hv
    obtain ⟨u, rfl⟩ := chain2_presUnivHom_surjective ρ v
    have hu := (mem_pi2_iff_bdry2_eq_zero ρ u).2 hv
    rw [← chain2_presUnivHom_square ρ f hf g hg u, hzero PUnit.unit u hu, map_zero]
  · intro hzero x₀ u hu
    have hinj : Function.Injective (chain2 (presUnivHom σ)) :=
      Finsupp.mapDomain_injective (uvFace_bijective σ).1
    refine hinj ?_
    rw [map_zero, chain2_presUnivHom_square ρ f hf g hg u]
    exact hzero _ ((mem_pi2_iff_bdry2_eq_zero ρ u).1 hu)

/-! ### The same for the fundamental group -/

/-- The word spelled by the image of an edge path. -/
theorem presWord_mapPath l :
    presWord σ (mapPath (presInclHom f hf ρ σ g hg) l)
      = presInclGroupHom f ρ σ g hg (presWord ρ l) := rfl

/-- An edge loop of a presentation complex spelling the trivial element of the presented group
is null-homotopic. -/
theorem htpy_of_presWord_eq_one {l} (h : presWord σ l = 1) :
    Htpy (presComplex σ) PUnit.unit PUnit.unit l [] := by
  have hone :
      (Pi1.mk ⟨l, isPath_of_subsingleton _ _ _ _ _⟩ : Pi1 (presComplex σ) PUnit.unit) = 1 := by
    refine (pi1PresEquiv σ).injective ?_
    rw [map_one]
    exact h
  exact Quotient.exact hone

/-- **The topological and the algebraic readings of "the inclusion kills `π₁`" agree.**  The
inclusion of presentation complexes is trivial on fundamental groups exactly when the induced
homomorphism of presented groups is trivial. -/
theorem pi1Trivial_presInclHom_iff :
    Pi1Trivial (presInclHom f hf ρ σ g hg) ↔
      ∀ w, presInclGroupHom f ρ σ g hg w = 1 := by
  constructor
  · intro hpi w
    induction w using QuotientGroup.induction_on with
    | H x =>
        have hht := hpi PUnit.unit x.toWord (isPath_of_subsingleton _ _ _ _ _)
        have hw := presWord_htpy σ hht
        rw [presWord_mapPath, presWord_nil] at hw
        rw [← hw]
        congr 1
        show (QuotientGroup.mk x : PresGroup ρ) = QuotientGroup.mk (FreeGroup.mk x.toWord)
        rw [FreeGroup.mk_toWord]
  · intro hw _ p _
    refine htpy_of_presWord_eq_one (σ := σ) ?_
    rw [presWord_mapPath]
    exact hw _

end Incl

end Comb

namespace Comb



variable {α J : Type u} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α)

/-- **The augmentation of the coordinates is the pushforward to the base.**  Summing the
coefficients of a cellular two-chain of the cover over a fibre is the same as augmenting its
coordinate vector. -/
theorem augQ_coords (v : ((FreeGroup α ⧸ relSub ρ) × J) →₀ ℤ) j :
    augQ (relSub ρ) (coords (relSub ρ) J v j) = Finsupp.mapDomain Prod.snd v j := by
  induction v using Finsupp.induction_linear with
  | single qj n =>
      obtain ⟨q, j₀⟩ := qj
      rw [coords_single, Finsupp.mapDomain_single]
      by_cases h : j = j₀
      · simp_all
      · simp_all

  | _ => simp_all [map_add, Finsupp.mapDomain_add]
end Comb

section
variable {S : Type u} {α : S → Type u} {J : S → Type u} (ρ : ∀ s, J s → FreeGroup (α s))
def sigmaWedgeRel : (Σ s, J s) → FreeGroup (Σ s, α s) :=
  fun p => FreeGroup.map (Sigma.mk p.1) (ρ p.1 p.2)

@[simp] theorem sigmaWedgeRel_mk s j :
    sigmaWedgeRel ρ ⟨s, j⟩ = FreeGroup.map (Sigma.mk s) (ρ s j) := rfl

variable [DecidableEq S]

/-- The retraction of the ambient free group onto the `s`-th factor: it kills the generators
of all the other factors. -/
def killOther s : FreeGroup (Σ t, α t) →* FreeGroup (α s) :=
  FreeGroup.lift fun p => if h : p.1 = s then FreeGroup.of (h ▸ p.2) else 1

@[simp] theorem killOther_map_self s w :
    killOther (α := α) s (FreeGroup.map (Sigma.mk s) w) = w := by
  have h : ((killOther (α := α) s).comp (FreeGroup.map (Sigma.mk s))
      : FreeGroup (α s) →* FreeGroup (α s)) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun a => by
      simp [killOther]
  exact congrArg (fun F => F w) h

@[simp] theorem killOther_map_other {s t} (hst : t ≠ s) w :
    killOther (α := α) s (FreeGroup.map (Sigma.mk t) w) = 1 := by
  have h : ((killOther (α := α) s).comp (FreeGroup.map (Sigma.mk t))
      : FreeGroup (α t) →* FreeGroup (α s)) = 1 :=
    FreeGroup.ext_hom _ _ fun a => by
      simp [killOther, hst]
  exact congrArg (fun F => F w) h

variable [∀ s, DecidableEq (α s)]

/-- **Every factor is a retract block of the wedge.** -/
theorem isBlock_sigmaWedge s :
    IsBlock (ρ s) (sigmaWedgeRel ρ) (Sigma.mk s) (Sigma.mk s) (killOther s) where
  gen_injective := sigma_mk_injective
  cell_injective := sigma_mk_injective
  rel_eq _ := rfl
  fox_outside i l hl := by
    obtain ⟨t, j⟩ := l
    have hts : t ≠ s := by simp_all
    rw [sigmaWedgeRel_mk]
    refine fox_map_of_not_mem_range (Sigma.mk t) ?_ (ρ t j)
    intro a hcontra
    exact hts (congrArg Sigma.fst hcontra).symm
  retract_map w := killOther_map_self s w
  retract_rel l := by
    obtain ⟨t, j⟩ := l
    by_cases hts : t = s
    · subst hts
      rw [sigmaWedgeRel_mk, killOther_map_self]
      exact Subgroup.subset_normalClosure (Set.mem_range_self _)
    · simp_all

variable [Fintype S] [∀ s, Fintype (α s)] [∀ s, Fintype (J s)]
end

section
variable {γ δ Mc Ex : Type u} [DecidableEq γ] [DecidableEq δ]
def corePres (core : Mc → FreeGroup γ) (extra : Ex → FreeGroup (γ ⊕ δ)) :
    Mc ⊕ Ex → FreeGroup (γ ⊕ δ) :=
  Sum.elim (fun m => FreeGroup.map Sum.inl (core m)) extra



/-- The exponent sum of a core generator in a word of the core does not change when the word is
read in the larger free group. -/
theorem expSum_map_inl i w :
    Multiplicative.toAdd (expSum (Sum.inl i : γ ⊕ δ) (FreeGroup.map (Sum.inl : γ → γ ⊕ δ) w))
      = Multiplicative.toAdd (expSum i w) := by
  have h : (expSum (Sum.inl i : γ ⊕ δ)).comp (FreeGroup.map (Sum.inl : γ → γ ⊕ δ))
      = expSum i := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    have h1 : FreeGroup.map (Sum.inl : γ → γ ⊕ δ) (FreeGroup.of k)
        = FreeGroup.of (Sum.inl k) := by simp
    have h2 : Multiplicative.toAdd (expSum (Sum.inl i : γ ⊕ δ) (FreeGroup.of (Sum.inl k)))
        = Multiplicative.toAdd (expSum i (FreeGroup.of k)) := by
      rw [expSum_of, expSum_of]
      simp
    exact Multiplicative.toAdd.injective (by simp [h1, h2])
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)
end

end FiniteChains

namespace FiniteChains.RelatorReindex

variable {A J K : Type u} [DecidableEq A]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup A) (e : J ≃ K)
  (hrel : ∀ j, τ (e j) = ρ j)

/-- The generators are fixed; only the names of relators change. -/
def groupMap : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.lift _ (QuotientGroup.mk' (relSub τ)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨e j, hrel j⟩)

def coefficientMap : MonoidAlgebra ℤ (PresGroup ρ) →+* MonoidAlgebra ℤ (PresGroup τ) :=
  MonoidAlgebra.mapDomainRingHom ℤ (groupMap ρ τ e hrel)

omit [DecidableEq A] in
theorem coefficientMap_quot x :
    coefficientMap ρ τ e hrel (quotRingHom ℤ (relSub ρ) x) =
      quotRingHom ℤ (relSub τ) x := by
  induction x using MonoidAlgebra.induction_linear with
  | single g n =>
      change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ (MonoidAlgebra.single g n)) =
        MonoidAlgebra.mapDomain _ (MonoidAlgebra.single g n)
      simp [MonoidAlgebra.mapDomain_single]
      rfl

  | _ => simp_all
theorem coefficientMap_matrix a j :
    coefficientMap ρ τ e hrel (foxMatrixPres ρ a j) = foxMatrixPres τ a (e j) := by
  change coefficientMap ρ τ e hrel (quotRingHom ℤ (relSub ρ) (fox a (ρ j))) =
    quotRingHom ℤ (relSub τ) (fox a (τ (e j)))
  rw [coefficientMap_quot, hrel]

end FiniteChains.RelatorReindex

/-! The upstairs fundamental group embeds in the actual cellular pushout.
The retraction is read from actual edge labels and path homotopies. Thus
copies used in spherical descent really are universal covers of L.
No van Kampen or factor-injection hypothesis is introduced. Unverified. -/



namespace FiniteChains.Comb
variable {D K L : Complex2.{u}}

namespace RootPaths
def relative (i : Hom D L) (hi : Function.Injective i.onV)
    (hD : IsConnected D) (hL : IsConnected L) d₀ : RootPaths L (i.onV d₀) where
  path v := if h : ∃ d, i.onV d = v then
    mapPath i ((choose hD d₀).path h.choose) else (choose hL (i.onV d₀)).path v
  valid v := by
    split
    · rename_i h
      simpa only [h.choose_spec] using isPath_mapPath i ((choose hD d₀).valid h.choose)
    · exact (choose hL (i.onV d₀)).valid v
  at_root := by
    have h : ∃ d, i.onV d = i.onV d₀ := ⟨d₀, rfl⟩
    rw [dif_pos h, hi h.choose_spec, (choose hD d₀).at_root, mapPath_nil]

theorem relative_path (i : Hom D L) (hi : Function.Injective i.onV)
    (hD : IsConnected D) (hL : IsConnected L) (d₀ d : D.V) :
    (relative i hi hD hL d₀).path (i.onV d) = mapPath i ((choose hD d₀).path d) := by
  have h : ∃ d', i.onV d' = i.onV d := ⟨d, rfl⟩
  simp [relative, hi h.choose_spec]

theorem relative_edge_core (i : Hom D L) (hi : Function.Injective i.onV)
    (hD : IsConnected D) (hL : IsConnected L) (d₀ : D.V) (ht : Pi1Trivial i) (e : D.E) :
    (relative i hi hD hL d₀).edge (i.onE e) = 1 := by
  apply Quotient.sound
  change Htpy L (i.onV d₀) (i.onV d₀)
    ((relative i hi hD hL d₀).path (L.src (i.onE e)) ++ [(i.onE e, true)] ++
      revPath ((relative i hi hD hL d₀).path (L.tgt (i.onE e)))) []
  rw [i.src_onE, i.tgt_onE, relative_path, relative_path]
  have h := ht d₀ ((choose hD d₀).conjugate [(e, true)] (D.src e) (D.tgt e))
    ((choose hD d₀).conjugate_valid (isPath_single (e, true)))
  simpa [conjugate, mapPath, revPath, revGerm, List.map_map, Function.comp_def] using h
end RootPaths

namespace PushoutFundamental
variable (p : Hom D K) (i : Hom D L)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hD : IsConnected D) (hL : IsConnected L)
  (d₀ : D.V) (ht : Pi1Trivial i)

def labels : (pushoutComplex p i hiV hiE).E → Pi1 L (i.onV d₀)
  | Sum.inl _ => 1
  | Sum.inr e => (RootPaths.relative i hiV hD hL d₀).edge e.val

include ht in
theorem labels_pushE e : labels p i hiV hiE hD hL d₀ (pushE p i e) =
    (RootPaths.relative i hiV hD hL d₀).edge e := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE]
    exact (RootPaths.relative_edge_core i hiV hD hL d₀ ht d).symm
  · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
    rfl

include ht in
theorem read_pushPath l :
    EdgeLabels.read (labels p i hiV hiE hD hL d₀)
      (l.map (fun e => (pushE p i e.1, e.2))) =
      EdgeLabels.read (RootPaths.relative i hiV hD hL d₀).edge l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp_all [EdgeLabels.germ, labels_pushE]

include ht in
theorem labels_rel f :
    EdgeLabels.read (labels p i hiV hiE hD hL d₀) ((pushoutComplex p i hiV hiE).att f) = 1 := by
  cases f with
  | inl f =>
      have h : ∀ l : List (K.E × Bool), EdgeLabels.read (labels p i hiV hiE hD hL d₀)
          (l.map (fun e => (Sum.inl e.1, e.2))) = 1 := by
        intro l
        induction l with
        | nil => rfl
        | cons e l ih => simp [EdgeLabels.read_cons, EdgeLabels.germ, labels, ih]
      exact h _
  | inr f =>
      erw [read_pushPath p i hiV hiE hD hL d₀ ht]
      exact (RootPaths.relative i hiV hD hL d₀).edge_rel f.val

/-- The actual pushout group retracts onto the group of L. -/
def retraction :
    Pi1 (pushoutComplex p i hiV hiE) ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀)) →*
      Pi1 L (i.onV d₀) :=
  EdgeLabels.monodromy (labels p i hiV hiE hD hL d₀)
    (labels_rel p i hiV hiE hD hL d₀ ht) _

theorem retraction_leftInverse : Function.LeftInverse
    (retraction p i hiV hiE hiF hD hL d₀ ht)
    (pi1Map (pushoutMap p i hiV hiE hiF) (i.onV d₀)) := by
  intro z
  induction z using Quotient.inductionOn with
  | h l =>
      change EdgeLabels.read (labels p i hiV hiE hD hL d₀)
        (l.val.map (fun e => (pushE p i e.1, e.2))) = Pi1.mk l
      rw [read_pushPath p i hiV hiE hD hL d₀ ht]
      exact (RootPaths.relative i hiV hD hL d₀).read_loop l

include hD hL ht in
/-- The factor map is injective for the genuine cellular pushout. -/
theorem pi1_pushoutMap_injective : Function.Injective
    (pi1Map (pushoutMap p i hiV hiE hiF) (i.onV d₀)) :=
  (retraction_leftInverse p i hiV hiE hiF hD hL d₀ ht).injective

end PushoutFundamental
end FiniteChains.Comb

namespace FiniteChains.BlockMor
theorem mapDomainRingHom_comp' {G H K : Type*} [Group G] [Group H] [Group K]
    (g : H →* K) (f : G →* H) x :
    MonoidAlgebra.mapDomainRingHom ℤ g (MonoidAlgebra.mapDomainRingHom ℤ f x)
      = MonoidAlgebra.mapDomainRingHom ℤ (g.comp f) x := by simp

end FiniteChains.BlockMor

namespace FiniteChains
namespace BlockFamily



variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}

/-- The generators used by the block substituted at the entry `s`: the old generators
together with the copy `Zt s` of the internal generators belonging to `s`. -/
def genEmb s : α ⊕ Zt s → α ⊕ (Σ s : Sx, Zt s) :=
  Sum.map id (fun z => ⟨s, z⟩)


@[simp] theorem genEmb_inr (s : Sx) (z : Zt s) :
    genEmb (α := α) s (Sum.inr z) = Sum.inr ⟨s, z⟩ := rfl

theorem genEmb_injective (s : Sx) : Function.Injective (genEmb (α := α) (Zt := Zt) s) := by
  rintro (i | z) (i' | z') h
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · tauto
  · tauto
  · simp_all

/-- A generator belonging to another block, or an internal generator of a different entry,
is outside the range of `genEmb s`. -/
theorem inr_ne_genEmb {s s' : Sx} (hs : s ≠ s') (z : Zt s') (x : α ⊕ Zt s) :
    (Sum.inr ⟨s', z⟩ : α ⊕ (Σ s : Sx, Zt s)) ≠ genEmb s x := by
  cases x with
  | inl i => simp [genEmb]
  | inr w => aesop

variable (ρ : Jr ⊕ Sx → FreeGroup α) (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))

/-- **The simultaneous substitution (3.4).**  The retained relators, read in the free group
on the old generators and all the new internal generators, together with the relators of the
blocks substituted at the entries of `Sx`. -/
def substPresF : Jr ⊕ (Σ s : Sx, Mt s) → FreeGroup (α ⊕ (Σ s : Sx, Zt s)) :=
  Sum.elim (fun j => FreeGroup.map Sum.inl (ρ (Sum.inl j)))
    (fun p => FreeGroup.map (genEmb p.1) (bsub p.1 p.2))

@[simp] theorem substPresF_inl j :
    substPresF ρ bsub (Sum.inl j) = FreeGroup.map Sum.inl (ρ (Sum.inl j)) := rfl

@[simp] theorem substPresF_inr p :
    substPresF ρ bsub (Sum.inr p) = FreeGroup.map (genEmb p.1) (bsub p.1 p.2) := rfl

/-- The hypothesis supplied by the chosen fillings of (B1): every replaced relator is a
consequence of the relators of the substituted presentation. -/
abbrev FilledF : Prop := ∀ s,
  FreeGroup.map (Sum.inl (β := Σ s : Sx, Zt s)) (ρ (Sum.inr s))
    ∈ Subgroup.normalClosure (Set.range (substPresF ρ bsub))

/-- **The structural map on fundamental groups** of the simultaneous substitution. -/
def substHomF (hfill : FilledF ρ bsub) : PresGroup ρ →* PresGroup (substPresF ρ bsub) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (substPresF ρ bsub))).comp
      (FreeGroup.map (Sum.inl (β := Σ s : Sx, Zt s))))
    (by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨k, rfl⟩
      show ((QuotientGroup.mk' (relSub (substPresF ρ bsub))).comp
        (FreeGroup.map (Sum.inl (β := Σ s : Sx, Zt s)))) (ρ k) = 1
      cases k with
      | inl j =>
          exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩)
      | inr s => exact (QuotientGroup.eq_one_iff _).2 (hfill s))

variable (hfill : FilledF ρ bsub)

@[simp] theorem substHomF_mk w :
    substHomF ρ bsub hfill (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map (Sum.inl (β := Σ s : Sx, Zt s)) w) := rfl

/-- The coefficient homomorphism of the structural map. -/
def coeffF : MonoidAlgebra ℤ (PresGroup ρ) →+*
    MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub)) :=
  MonoidAlgebra.mapDomainRingHom ℤ (substHomF ρ bsub hfill)

section Fox

variable [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr]
  [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)]

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)] in
theorem coeffF_quotRingHom x :
    coeffF ρ bsub hfill (quotRingHom ℤ (relSub ρ) x)
      = quotRingHom ℤ (relSub (substPresF ρ bsub))
          (freeRingMap (Sum.inl (β := Σ s : Sx, Zt s)) x) := by
  show MonoidAlgebra.mapDomainRingHom ℤ (substHomF ρ bsub hfill)
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub ρ)) x)
    = MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (substPresF ρ bsub)))
        (MonoidAlgebra.mapDomainRingHom ℤ
          (FreeGroup.map (Sum.inl (β := Σ s : Sx, Zt s))) x)
  rw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp']
  congr 1

omit [Fintype α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [∀ s, Fintype (Zt s)]
  [∀ s, Fintype (Mt s)] in
/-- **A retained relator contributes the old Fox matrix.** -/
theorem foxMatrix_inl_inl i j :
    foxMatrixPres (substPresF ρ bsub) (Sum.inl i) (Sum.inl j)
      = coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inl j)) := by
  show quotRingHom ℤ (relSub (substPresF ρ bsub))
      (fox (Sum.inl i) (substPresF ρ bsub (Sum.inl j)))
    = coeffF ρ bsub hfill (quotRingHom ℤ (relSub ρ) (fox i (ρ (Sum.inl j))))
  rw [coeffF_quotRingHom, substPresF_inl, fox_map Sum.inl Sum.inl_injective]

omit [Fintype α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [∀ s, Fintype (Zt s)]
  [∀ s, Fintype (Mt s)] in
/-- **A retained relator has no derivative in an internal generator.** -/
theorem foxMatrix_inr_inl w j :
    foxMatrixPres (substPresF ρ bsub) (Sum.inr w) (Sum.inl j) = 0 := by
  show quotRingHom ℤ (relSub (substPresF ρ bsub))
      (fox (Sum.inr w) (substPresF ρ bsub (Sum.inl j))) = 0
  rw [substPresF_inl, fox_map_of_not_mem_range Sum.inl (fun i => Sum.inr_ne_inl), map_zero]

omit [Fintype α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [∀ s, Fintype (Zt s)]
  [∀ s, Fintype (Mt s)] in
/-- **A block relator has no derivative in the internal generators of another block.**  This
is what makes the simultaneous replacement of a whole family behave like a single one: the
blocks do not interfere. -/
theorem foxMatrix_inr_inr_of_ne {s s'} (hs : s ≠ s') z m :
    foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s', z⟩) (Sum.inr ⟨s, m⟩) = 0 := by
  show quotRingHom ℤ (relSub (substPresF ρ bsub))
      (fox (Sum.inr ⟨s', z⟩) (substPresF ρ bsub (Sum.inr ⟨s, m⟩))) = 0
  rw [substPresF_inr,
    fox_map_of_not_mem_range (genEmb s) (inr_ne_genEmb hs z), map_zero]

/-! ### The structural map on two-chains -/

variable (c : ∀ s : Sx, Mt s → MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub)))

/-- The map on two-chains induced by the simultaneous substitution: a retained two-cell keeps
its coefficient, the coefficient of the two-cell replaced at `s` is spread over the block at
`s` along the filling chain `c s`. -/
def cellsF (y : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ)) :
    Jr ⊕ (Σ s : Sx, Mt s) → MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub)) :=
  Sum.elim (fun j => coeffF ρ bsub hfill (y (Sum.inl j)))
    (fun p => coeffF ρ bsub hfill (y (Sum.inr p.1)) * c p.1 p.2)

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)] in
@[simp] theorem cellsF_inl (y : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ)) j :
    cellsF ρ bsub hfill c y (Sum.inl j) = coeffF ρ bsub hfill (y (Sum.inl j)) := rfl

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)] in
@[simp] theorem cellsF_inr (y : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ))
    p :
    cellsF ρ bsub hfill c y (Sum.inr p)
      = coeffF ρ bsub hfill (y (Sum.inr p.1)) * c p.1 p.2 := rfl

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)] in
theorem cellsF_add (y y' : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ)) :
    cellsF ρ bsub hfill c (y + y') = cellsF ρ bsub hfill c y + cellsF ρ bsub hfill c y' := by
  funext k
  cases k with
  | inl j => simp
  | inr p => aesop

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)] in
theorem cellsF_smul x
    (y : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ)) :
    cellsF ρ bsub hfill c (x • y)
      = coeffF ρ bsub hfill x • cellsF ρ bsub hfill c y := by
  funext k
  cases k with
  | inl j => simp
  | inr p => simp [map_mul, mul_assoc]


variable {ρ bsub hfill c}




omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)] in
/-- **The simultaneous substitution preserves zero augmentations** (naturality of the
Hurewicz map). -/
theorem augPres_cellsF_eq_zero {y : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ)}
    (hy : ∀ k, augPres ρ (y k) = 0) k :
    augPres (substPresF ρ bsub) (cellsF ρ bsub hfill c y k) = 0 := by
  have haug : ∀ x,
      augPres (substPresF ρ bsub) (coeffF ρ bsub hfill x) = augPres ρ x :=
    fun x => augQ_mapDomain (substHomF ρ bsub hfill) x
  cases k <;> simp_all

end Fox

end BlockFamily

section
open MonoidAlgebra
section Trivial

variable {α J α' J' : Type u}
variable {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'}

/-- If a homomorphism of fundamental groups is trivial, then pushing coefficients along it is
the augmentation: the group ring acts on the target through `ℤ`. -/
theorem mapDomainRingHom_eq_single_augPres (h : PresGroup ρ →* PresGroup ρ')
    (htriv : ∀ g, h g = 1) c :
    MonoidAlgebra.mapDomainRingHom ℤ h c = MonoidAlgebra.single 1 (augPres ρ c) := by
  induction c using MonoidAlgebra.induction_linear with
  | single g m => simp_all

  | _ => simp_all [map_add, MonoidAlgebra.single_add]
/-- A homomorphism out of a presented group is trivial as soon as it kills the generators. -/
theorem hom_eq_one_of_gens {H : Type u} [Group H] (h : PresGroup ρ →* H)
    (hgen : ∀ a, h (QuotientGroup.mk (FreeGroup.of a)) = 1) x : h x = 1 := by
  have hcomp : (h.comp (QuotientGroup.mk' (relSub ρ)) : FreeGroup α →* H) = 1 :=
    FreeGroup.ext_hom _ _ fun a => hgen a
  induction x using QuotientGroup.induction_on with
  | H w => exact congrArg (fun F => F w) hcomp

end Trivial

/-! ### The terminal extension: adjoining individual relators -/

section AddRels

variable {α J L : Type u} [DecidableEq α]
variable (ρ : J → FreeGroup α) (ν : L → FreeGroup α)

/-- **The terminal extension on presentations**: the relators `ν` (in the paper the letters
`a_z` and `b_z`) are adjoined as further individual relators, the generators being
unchanged. -/
def addRels : J ⊕ L → FreeGroup α := Sum.elim ρ ν



theorem relSub_le_relSub_addRels : relSub ρ ≤ relSub (addRels ρ ν) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨j, rfl⟩
  exact Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩

/-- The homomorphism of fundamental groups induced by the terminal extension. -/
def addRelsHom : PresGroup ρ →* PresGroup (addRels ρ ν) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    intro w hw
    exact Subgroup.mem_comap.2 (relSub_le_relSub_addRels ρ ν hw))

@[simp] theorem addRelsHom_mk w :
    addRelsHom ρ ν (QuotientGroup.mk w) = QuotientGroup.mk w := rfl

/-- The induced map of group rings. -/
def addRelsRingHom :
    MonoidAlgebra ℤ (PresGroup ρ) →+* MonoidAlgebra ℤ (PresGroup (addRels ρ ν)) :=
  MonoidAlgebra.mapDomainRingHom ℤ (addRelsHom ρ ν)

/-- Reading an element of `ℤ[F]` in the group ring of the enlarged presentation agrees with
pushing it forward from the group ring of the old one. -/
theorem quot_addRelsRingHom x :
    quotRingHom ℤ (relSub (addRels ρ ν)) x = addRelsRingHom ρ ν (quotRingHom ℤ (relSub ρ) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | single w m =>
      rw [quotRingHom_single]
      show _ = MonoidAlgebra.mapDomain (addRelsHom ρ ν) (quotRingHom ℤ (relSub ρ) (single w m))
      rw [quotRingHom_single, MonoidAlgebra.mapDomain_single, addRelsHom_mk]

  | _ => simp_all
/-- On the old two-cells the Fox matrix of the enlarged presentation is the image of the old
Fox matrix. -/
theorem foxMatrix_addRels_inl i j :
    foxMatrixPres (addRels ρ ν) i (Sum.inl j) = addRelsRingHom ρ ν (foxMatrixPres ρ i j) :=
  quot_addRelsRingHom ρ ν (fox i (ρ j))

/-- The augmentation is unchanged by the terminal extension. -/
theorem augPres_addRelsRingHom z :
    augPres (addRels ρ ν) (addRelsRingHom ρ ν z) = augPres ρ z :=
  augQ_mapDomain (addRelsHom ρ ν) z



end AddRels
end

namespace BlockFamily


variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}

/-- **The data of the one-way comparison.**  A homomorphism `j` out of the source presentation
group and, for every replaced entry, a homomorphism of the free group on the generators of the
substituted block which is marked by `j` on the old generators and kills the block relators. -/
structure BlockMaps (ρ : Jr ⊕ Sx → FreeGroup α) (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))
    {H : Type v} [Group H] (j : PresGroup ρ →* H) where
  /-- The homomorphism carried by the block substituted at the entry `s`. -/
  b : ∀ s : Sx, FreeGroup (α ⊕ Zt s) →* H
  /-- On an old generator the block map is the marking given by `j`. -/
  mark : ∀ (s : Sx) (a : α),
    b s (FreeGroup.of (Sum.inl a)) = j (QuotientGroup.mk (FreeGroup.of a))
  /-- Every relator of the substituted block dies. -/
  rel : ∀ (s : Sx) (m : Mt s), b s (bsub s m) = 1

namespace BlockMaps

variable {ρ : Jr ⊕ Sx → FreeGroup α} {bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s)}
  {H : Type v} [Group H] {j : PresGroup ρ →* H} (B : BlockMaps ρ bsub j)

/-- The assignment of the generators of the substituted presentation: an old generator goes to
its image under `j`, an internal generator of the block at `s` to its image under `b s`. -/
def gen : α ⊕ (Σ s : Sx, Zt s) → H :=
  Sum.elim (fun a => j (QuotientGroup.mk (FreeGroup.of a)))
    (fun p => B.b p.1 (FreeGroup.of (Sum.inr p.2)))


@[simp] theorem gen_inr s z :
    B.gen (Sum.inr ⟨s, z⟩) = B.b s (FreeGroup.of (Sum.inr z)) := rfl

/-- On the old generators the lift of `gen` is `j`. -/
theorem lift_gen_map_inl w :
    FreeGroup.lift B.gen (FreeGroup.map (Sum.inl (β := Σ s : Sx, Zt s)) w)
      = j (QuotientGroup.mk w) := by
  have key : (FreeGroup.lift B.gen).comp (FreeGroup.map (Sum.inl (β := Σ s : Sx, Zt s)))
      = j.comp (QuotientGroup.mk' (relSub ρ)) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    simp [gen]
  exact DFunLike.congr_fun key w

/-- On the generators of the block at `s` the lift of `gen` is `b s`. -/
theorem lift_gen_map_genEmb (s : Sx) (w : FreeGroup (α ⊕ Zt s)) :
    FreeGroup.lift B.gen (FreeGroup.map (genEmb (Zt := Zt) s) w) = B.b s w := by
  have key : (FreeGroup.lift B.gen).comp (FreeGroup.map (genEmb (Zt := Zt) s)) = B.b s := by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (a | z)
    · simpa [gen, genEmb] using (B.mark s a).symm
    · simp [gen]
  exact DFunLike.congr_fun key w

/-- Every relator of the substituted presentation dies under the lift of `gen`. -/
theorem lift_gen_relator k :
    FreeGroup.lift B.gen (substPresF ρ bsub k) = 1 := by
  cases k with
  | inl i =>
      rw [substPresF_inl, lift_gen_map_inl]
      have h1 : (QuotientGroup.mk (ρ (Sum.inl i)) : PresGroup ρ) = 1 :=
        (QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨Sum.inl i, rfl⟩))
      rw [h1, map_one]
  | inr p =>
      rw [substPresF_inr, lift_gen_map_genEmb]
      exact B.rel p.1 p.2

/-- **The homomorphism `ψ` out of the substituted presentation group** produced by the
universal property.  No injectivity or surjectivity of `ψ` is claimed. -/
def psi : PresGroup (substPresF ρ bsub) →* H :=
  QuotientGroup.lift _ (FreeGroup.lift B.gen) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    exact B.lift_gen_relator k)

@[simp] theorem psi_mk w :
    B.psi (QuotientGroup.mk w) = FreeGroup.lift B.gen w := rfl

/-- **The comparison triangle.**  The composite of the structural map of the substitution with
`ψ` is the given homomorphism `j`. -/
theorem psi_comp_substHomF hfill :
    B.psi.comp (substHomF ρ bsub hfill) = j := by
  refine MonoidHom.ext ?_
  intro x
  induction x using QuotientGroup.induction_on with
  | _ w => simp [substHomF_mk, psi_mk, lift_gen_map_inl]

include B in
/-- **The one-way comparison proves `hinj`.**  If the marked block maps exist over an injective
`j`, the structural homomorphism of the simultaneous substitution is injective. -/
theorem injective_substHomF hfill (hj : Function.Injective j) :
    Function.Injective (substHomF ρ bsub hfill) := by
  intro x y hxy
  refine hj ?_
  have hx :=
    DFunLike.congr_fun (B.psi_comp_substHomF hfill) x
  have hy :=
    DFunLike.congr_fun (B.psi_comp_substHomF hfill) y
  simp_all

end BlockMaps

/-! ### The marked form: the block with its own distinguished generators -/

section Marked

variable {Su : Sx → Type u}

/-- The substitution which reads the distinguished generators of the block at `s` as the
prescribed words in the old generators, and is the identity on the internal generators. -/
def blockSubst (u : ∀ s, Su s → FreeGroup α) s :
    FreeGroup (Su s ⊕ Zt s) →* FreeGroup (α ⊕ Zt s) :=
  FreeGroup.lift (Sum.elim (fun x => FreeGroup.map Sum.inl (u s x))
    (fun z => FreeGroup.of (Sum.inr z)))

@[simp] theorem blockSubst_of_inl (u : ∀ s, Su s → FreeGroup α) s x :
    blockSubst (Zt := Zt) u s (FreeGroup.of (Sum.inl x)) = FreeGroup.map Sum.inl (u s x) := by
  simp [blockSubst]

@[simp] theorem blockSubst_of_inr (u : ∀ s, Su s → FreeGroup α) s z :
    blockSubst (Zt := Zt) u s (FreeGroup.of (Sum.inr z)) = FreeGroup.of (Sum.inr z) := by
  simp [blockSubst]

/-- **The one-way comparison in the marked form of the article.**  The block at `s` is given by
its own presentation with distinguished generators `Su s` and internal generators `Zt s`, and
the substituted relators are `β_m(u, Z)`.  The input is a homomorphism `bq s` out of the free
group on the generators of the block which kills the block relators and whose value on a
distinguished generator is the image under `j` of the prescribed old word (the two marking
equalities `b [s_h] = j [u_h]`, `b [t_h] = j [v_h]` of the article).  The conclusion is the
injectivity of the actual structural homomorphism of the substitution. -/
theorem injective_substHomF_of_markedBlock {H : Type v} [Group H]
    {ρ : Jr ⊕ Sx → FreeGroup α} (u : ∀ s, Su s → FreeGroup α)
    (beta : ∀ s, Mt s → FreeGroup (Su s ⊕ Zt s))
    (hfill : FilledF ρ (fun s m => blockSubst u s (beta s m)))
    (j : PresGroup ρ →* H) (hj : Function.Injective j)
    (bq : ∀ s, FreeGroup (Su s ⊕ Zt s) →* H)
    (hmark : ∀ (s : Sx) (x : Su s),
      bq s (FreeGroup.of (Sum.inl x)) = j (QuotientGroup.mk (u s x)))
    (hrel : ∀ (s : Sx) (m : Mt s), bq s (beta s m) = 1) :
    Function.Injective (substHomF ρ (fun s m => blockSubst u s (beta s m)) hfill) := by
  -- the block map on the substituted generators: old generators go to their `j`-images,
  -- internal generators to their images under the marked block map
  set bb := fun s => FreeGroup.lift (Sum.elim
      (fun a => j (QuotientGroup.mk (FreeGroup.of a)))
      (fun z => bq s (FreeGroup.of (Sum.inr z)))) with hbb
  -- the block map factors the substitution: both sides agree on the generators of the block
  have key : ∀ s, (bb s).comp (blockSubst (Zt := Zt) u s) = bq s := by
    intro s
    refine FreeGroup.ext_hom _ _ ?_
    rintro (x | z)
    · rw [MonoidHom.comp_apply, blockSubst_of_inl, hmark s x]
      have hcomp : (bb s).comp (FreeGroup.map (Sum.inl (β := Zt s)))
          = j.comp (QuotientGroup.mk' (relSub ρ)) := by
        refine FreeGroup.ext_hom _ _ fun a => ?_
        simp [hbb]
      exact DFunLike.congr_fun hcomp (u s x)
    · simp [hbb]
  have hmark' : ∀ (s : Sx) (a : α),
      bb s (FreeGroup.of (Sum.inl a)) = j (QuotientGroup.mk (FreeGroup.of a)) := by
    intro s a
    simp [hbb]
  have hrel' : ∀ (s : Sx) (m : Mt s), bb s (blockSubst (Zt := Zt) u s (beta s m)) = 1 := by
    intro s m
    rw [← MonoidHom.comp_apply, key s]
    exact hrel s m
  have hmaps : BlockMaps ρ (fun s m => blockSubst u s (beta s m)) j :=
    { b := bb, mark := hmark', rel := hrel' }
  exact BlockMaps.injective_substHomF hmaps hfill hj

end Marked

end BlockFamily

namespace Davis

open RACG Comb BlockFamily


variable {V : Type u} [DecidableEq V] {A : CommRel V}

/-- The retained cubes of `C(L)` form a poset: the face order of the cubes. -/
instance : PartialOrder (QOld A) := Subtype.partialOrder _

/-! ### The cut surface inside the block -/

/-- The cube `(σ, 0)` of a nonempty simplex `σ`: a cell of the cut surface, that is, of the part
of the block which is glued to the copy of the base. -/
def posQCube (σ : NeSpx A) : QOld A :=
  ⟨⟨σ.1, 0, σ.2.2, fun _ _ => rfl⟩, fun h => (Finset.nonempty_iff_ne_empty.mp σ.2.1) h.1⟩

theorem posQCube_monotone : Monotone (posQCube (A := A)) := fun _ _ h => ⟨h, fun _ _ => rfl⟩

/-- The cut surface as a cellular map into the block. -/
def surfCx (A : CommRel V) : Hom (orderCx (NeSpx A)) (orderCx (QOld A)) :=
  orderCxMap posQCube posQCube_monotone

section Block

variable {X : Type u} [Preorder X] {att : NeSpx A →o X}

/-- The block inside the quotient `Q`: a retained cube is a cell of `Q`. -/
def qOldIncl (c : QOld A) : Qpos A X att := qOld c.1 c.2

theorem qOldIncl_monotone : Monotone (qOldIncl (X := X) (att := att)) := fun _ _ h => h

/-- The block as a cellular map into the quotient. -/
def blockCx (A : CommRel V) (X : Type u) [Preorder X] (att : NeSpx A →o X) :
    Hom (orderCx (QOld A)) (orderCx (Qpos A X att)) :=
  orderCxMap qOldIncl qOldIncl_monotone

/-- **The defining relation of the cylinder**: the image of a cell of the cut surface under the
attaching map lies below that cell. -/
theorem qNew_att_le_qOldIncl (σ : NeSpx A) :
    (qNew (A := A) (att := att) (att σ)) ≤ qOldIncl (posQCube σ) :=
  ⟨rfl, σ.2.1, le_refl _⟩

end Block

end Davis

namespace Davis

open RACG Comb


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- Being joined by an edge path in the block. -/
def ConnQ (a b : QOld A) : Prop :=
  ∃ p, IsPath (orderCx (QOld A)).src (orderCx (QOld A)).tgt p a b

namespace ConnQ

theorem refl (a : QOld A) : ConnQ a a := ⟨[], rfl⟩

theorem symm {a b : QOld A} (h : ConnQ a b) : ConnQ b a :=
  ⟨revPath h.choose, isPath_revPath h.choose_spec⟩

theorem trans {a b c : QOld A} (h : ConnQ a b) (h' : ConnQ b c) : ConnQ a c :=
  ⟨h.choose ++ h'.choose, h.choose_spec.append h'.choose_spec⟩

omit [Fintype V] in
theorem of_le {a b : QOld A} (h : a ≤ b) : ConnQ a b := ⟨[ordPos h], isPath_ordPos h⟩

omit [Fintype V] in
theorem of_ge {a b : QOld A} (h : b ≤ a) : ConnQ a b := ⟨[ordNeg h], isPath_ordNeg h⟩

end ConnQ

/-- **A vertex cube**: the cube `(∅, ξ)` of a nonzero sign vector. -/
def vtxCube (ξ : V → ZMod 2) (hξ : ξ ≠ 0) : QOld A :=
  ⟨⟨∅, ξ, isSimplex_empty (A := A), fun v hv => absurd hv (Finset.notMem_empty v)⟩,
    fun h => hξ h.2⟩

/-- **An edge cube**: the cube `({v}, ξ)` with the sign at `v` normalised away. -/
def oneCube (v : V) (ξ : V → ZMod 2) : QOld A :=
  ⟨⟨{v}, Function.update ξ v 0, isSimplex_singleton (A := A) v, fun w hw => by
      rw [Finset.mem_singleton] at hw
      subst hw
      simp⟩,
    fun h => by simpa using congrArg (fun s => v ∈ s) h.1⟩

theorem vtxCube_le_oneCube {ξ : V → ZMod 2} (hξ : ξ ≠ 0) v :
    (vtxCube ξ hξ : QOld A) ≤ oneCube v ξ := by
  refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
  have hwv : w ≠ v := fun h => hw (by rw [h]; exact Finset.mem_singleton_self v)
  simp [oneCube, vtxCube, hwv]

theorem vtxCube_update_le_oneCube {ξ : V → ZMod 2} v a
    (h : Function.update ξ v a ≠ 0) :
    (vtxCube (Function.update ξ v a) h : QOld A) ≤ oneCube v ξ := by
  refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
  have hwv : w ≠ v := fun h' => hw (by rw [h']; exact Finset.mem_singleton_self v)
  simp [oneCube, vtxCube, hwv]

/-- The support of a sign vector. -/
def sgnSupport (ξ : V → ZMod 2) : Finset V :=
  Finset.univ.filter (fun v => ξ v ≠ 0)

theorem mem_sgnSupport {ξ : V → ZMod 2} {v} : v ∈ sgnSupport ξ ↔ ξ v ≠ 0 := by
  simp [sgnSupport]

/-- The distinguished sign vector: `1` at `v₀` and `0` elsewhere. -/
def unitSgn (v₀ : V) : V → ZMod 2 := fun w => if w = v₀ then 1 else 0

theorem unitSgn_ne_zero (v₀ : V) : unitSgn (V := V) v₀ ≠ 0 := by
  intro h
  simpa [unitSgn] using congrFun h v₀

/-- **Every vertex cube whose sign at `v₀` is `1` is joined to the distinguished one.** -/
theorem connQ_vtxCube_unit (v₀ : V) :
    ∀ (n : ℕ) (ξ : V → ZMod 2) (hξ : ξ ≠ 0), ξ v₀ = 1 → (sgnSupport ξ).card = n →
      ConnQ (vtxCube ξ hξ : QOld A) (vtxCube (unitSgn v₀) (unitSgn_ne_zero v₀)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ξ hξ hv₀ hcard
    by_cases hsupp : ∀ w, ξ w ≠ 0 → w = v₀
    · -- the support is `{v₀}`, so `ξ` is the distinguished vector
      have hxi : ξ = unitSgn v₀ := by
        funext w
        by_cases hw : w = v₀
        · simp_all [unitSgn]
        · have : ξ w = 0 := by
            by_contra hne
            exact hw (hsupp w hne)
          simp [unitSgn, hw, this]
      subst hxi
      exact ConnQ.refl _
    · push_neg at hsupp
      obtain ⟨w, hw, hwv⟩ := hsupp
      set ξ' := Function.update ξ w 0 with hξ'
      have hξ'v₀ : ξ' v₀ = 1 := by grind
      have hξ'ne : ξ' ≠ 0 := by aesop
      -- the two vertex cubes are both faces of the edge cube at `w`
      have hstep : ConnQ (vtxCube ξ hξ : QOld A) (vtxCube ξ' hξ'ne) :=
        (ConnQ.of_le (vtxCube_le_oneCube hξ w)).trans
          (ConnQ.of_ge (vtxCube_update_le_oneCube (ξ := ξ) w 0 hξ'ne))
      -- the support has become smaller
      have hsub : sgnSupport ξ' ⊂ sgnSupport ξ := by
        constructor
        · intro x hx
          rw [mem_sgnSupport] at hx ⊢
          by_cases hxw : x = w
          · simp_all
          · simp_all
        · intro hle
          have := hle (mem_sgnSupport.2 hw)
          rw [mem_sgnSupport, hξ'] at this
          simp at this
      have hlt : (sgnSupport ξ').card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      exact hstep.trans (ih _ hlt ξ' hξ'ne hξ'v₀ rfl)

/-- **Every cell of the block is joined to a vertex cube.** -/
theorem connQ_to_vtxCube (c : QOld A) :
    ∃ (ξ : V → ZMod 2) (hξ : ξ ≠ 0), ConnQ c (vtxCube ξ hξ) := by
  by_cases hs : c.1.spx = ∅
  · have hne := fun h => c.2 ⟨hs, h⟩
    refine ⟨c.1.sgn, hne, ?_⟩
    have hEq : c = vtxCube c.1.sgn hne := by
      apply Subtype.ext
      exact QCube.ext' (by simpa [vtxCube] using hs) (fun v _ => rfl)
    exact ConnQ.of_le (le_of_eq hEq)
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hs
    refine ⟨Function.update c.1.sgn v 1, ?_, ?_⟩
    · intro h
      simpa using congrFun h v
    · refine ConnQ.of_ge ⟨Finset.empty_subset _, fun w hw => ?_⟩
      have hwv : w ≠ v := fun h => hw (h ▸ hv)
      simp [vtxCube, hwv]

/-- **The block is connected.** -/
theorem isConnected_orderCx_qOld [Nonempty V] : IsConnected (orderCx (QOld A)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have key : ∀ c : QOld A, ConnQ c (vtxCube (unitSgn v₀) (unitSgn_ne_zero v₀)) := by
    intro c
    obtain ⟨ξ, hξ, hc⟩ := connQ_to_vtxCube c
    refine hc.trans ?_
    -- first make the sign at `v₀` equal to `1`, then reduce the support
    set ξ₁ := Function.update ξ v₀ 1 with hξ₁
    have hξ₁v₀ : ξ₁ v₀ = 1 := by simp [hξ₁]
    have hξ₁ne : ξ₁ ≠ 0 := by
      intro h
      simpa [hξ₁v₀] using congrFun h v₀
    have hfirst : ConnQ (vtxCube ξ hξ : QOld A) (vtxCube ξ₁ hξ₁ne) :=
      (ConnQ.of_le (vtxCube_le_oneCube hξ v₀)).trans
        (ConnQ.of_ge (vtxCube_update_le_oneCube (ξ := ξ) v₀ 1 hξ₁ne))
    exact hfirst.trans (connQ_vtxCube_unit v₀ _ ξ₁ hξ₁ne hξ₁v₀ rfl)
  intro a b
  exact ((key a).trans (key b).symm)

/-- **The block carries a spanning tree with any prescribed root**, in particular one rooted at a
cell of the cut surface. -/
theorem exists_spanningTree_qOld [Nonempty V] r :
    ∃ T : SpanningTree (orderCx (QOld A)), T.root = r :=
  SpanningTree.exists_of_isConnected isConnected_orderCx_qOld r

end Davis

namespace Davis

open Mirror PresModel


/-! ### The cycle graph -/




/-! ### The labels -/

section Labels

variable {α : Type u}

/-- The label of the vertex at the position `p` of the cycle: even positions are corners of the
word and carry the base vertex of the rose, odd positions are midpoints of letters and carry the
midpoint of the loop of the corresponding generator. -/
def vertLab (l : List (α × Bool)) (p : ℕ) : Rose α :=
  if p % 2 = 0 then Rose.base
  else
    match l[p / 2]? with
    | some q => Rose.mid q.1
    | none => Rose.base

/-- The label of the edge joining the positions `p` and `p+1` of the cycle: the first half of the
letter `p/2` for even `p`, its second half for odd `p`, the halves being taken in the order
prescribed by the sign of the letter. -/
def edgeLab (l : List (α × Bool)) (p : ℕ) : Rose α :=
  match l[p / 2]? with
  | some q => Rose.edg q.1 (if p % 2 = 0 then !q.2 else q.2)
  | none => Rose.base

@[simp] theorem vertLab_of_even {l : List (α × Bool)} {p : ℕ} (hp : p % 2 = 0) :
    vertLab l p = Rose.base := if_pos hp

theorem vertLab_of_odd {l : List (α × Bool)} {p : ℕ} {q : α × Bool} (hp : p % 2 = 1)
    (hq : l[p / 2]? = some q) : vertLab l p = Rose.mid q.1 := by simp_all [vertLab]

theorem edgeLab_eq {l : List (α × Bool)} {p : ℕ} {q : α × Bool} (hq : l[p / 2]? = some q) :
    edgeLab l p = Rose.edg q.1 (if p % 2 = 0 then !q.2 else q.2) := by
  simp [edgeLab, hq]

theorem getElem?_half {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    ∃ q, l[p / 2]? = some q :=
  ⟨l[p / 2]'(by omega), List.getElem?_eq_getElem (by omega)⟩

/-- The vertex at a position lies under the edge that starts at it. -/
theorem vertLab_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    vertLab l p ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half hp
  rcases Nat.even_or_odd p with he | ho
  · simp_all [vertLab_of_even, edgeLab_eq, Nat.even_iff]
  · simp_all [vertLab_of_odd, edgeLab_eq, Nat.odd_iff, Rose.mid_le_edg]

/-- The vertex at the next position lies under the same edge. -/
theorem vertLab_succ_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p + 1 < 2 * l.length) :
    vertLab l (p + 1) ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half (Nat.lt_of_succ_lt hp)
  rcases Nat.even_or_odd p with he | ho
  · have h0 := Nat.even_iff.1 he
    have hhalf : (p + 1) / 2 = p / 2 := by omega
    rw [vertLab_of_odd (q := q) (by omega) (by rw [hhalf]; exact hq), edgeLab_eq hq,
      if_pos h0]
    exact Rose.mid_le_edg _ _
  · grind [vertLab_of_even, edgeLab_eq, Rose.base_le_edg]

/-- Every edge of the cycle carries a one-cell of the rose, so the base vertex lies under it. -/
theorem base_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    (Rose.base : Rose α) ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half hp
  simp_all [edgeLab_eq, Rose.base_le_edg]

/-! ### The label of a simplex -/







end Labels

/-! ### The attaching map -/


end Davis

namespace Davis

open RACG Comb BlockFamily


/-! ### Products of commutators -/

/-- The product of the commutators `[f x, f y]` over a list of pairs `(x, y)`. -/
def commWord {ι : Type*} {G : Type*} [Group G] (f : ι → G) (ps : List (ι × ι)) : G :=
  (ps.map fun p => f p.1 * f p.2 * (f p.1)⁻¹ * (f p.2)⁻¹).prod

@[simp] theorem commWord_nil {ι : Type*} {G : Type*} [Group G] (f : ι → G) :
    commWord f [] = 1 := rfl

theorem commWord_cons {ι : Type*} {G : Type*} [Group G] (f : ι → G) p
    ps :
    commWord f (p :: ps) = (f p.1 * f p.2 * (f p.1)⁻¹ * (f p.2)⁻¹) * commWord f ps := by
  simp [commWord]

/-- A homomorphism carries the product of commutators to the product of commutators of the
images. -/
theorem map_commWord {ι : Type*} {G H : Type*} [Group G] [Group H] (φ : G →* H) (f : ι → G)
    ps : φ (commWord f ps) = commWord (fun i => φ (f i)) ps := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp_all [commWord_cons, map_mul]

theorem commWord_congr {ι : Type*} {G : Type*} [Group G] {f g : ι → G} (h : ∀ i, f i = g i)
    ps : commWord f ps = commWord g ps := by simp_all [commWord]

/-! ### Two general facts about normal closures -/

/-- A homomorphism carries a normal closure into any normal closure containing the images of the
generators. -/
theorem map_mem_normalClosure {G H : Type*} [Group G] [Group H] (φ : G →* H) {S}
    {N} (hS : ∀ g ∈ S, φ g ∈ Subgroup.normalClosure N) {x}
    (hx : x ∈ Subgroup.normalClosure S) : φ x ∈ Subgroup.normalClosure N := by
  have hle : Subgroup.normalClosure S ≤ (Subgroup.normalClosure N).comap φ :=
    Subgroup.normalClosure_le_normal (fun g hg => hS g hg)
  exact hle hx

/-! ### The surface word is a consequence of the block relators -/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The hypothesis (B1), derived -/

/-! ### The application -/

end Davis

namespace Davis

open RACG Mirror Comb


/-! ### A cancellation rule for homotopies -/

section PathCalc

variable {X : Complex2.{u}}

/-- Two paths with the same endpoints are homotopic as soon as the loop obtained by following
the first and coming back along the second is null-homotopic. -/
theorem htpy_of_loop_nil {a b} {p q}
    (hp : IsPath X.src X.tgt p a b) (hq : IsPath X.src X.tgt q a b)
    (h : Htpy X a a (p ++ revPath q) []) : Htpy X a b p q := by
  have hrq := isPath_revPath hq
  have h1 : Htpy X a b (p ++ (revPath q ++ q)) q := by
    simpa using h.congr_append (r := ([] : List (X.E × Bool))) (s := q) rfl hq
  have h2 :=
    Htpy.append_congr hp (isPath_append_iff.mpr ⟨a, hrq, hq⟩) (Htpy.refl p)
      (htpy_revPath_append hq)
  simpa using h2.symm.trans h1

/-- Appending a fixed path on the right of a homotopy. -/
theorem htpy_append_right {a b c} {p q r}
    (hp : IsPath X.src X.tgt p a b) (hr : IsPath X.src X.tgt r b c) (h : Htpy X a b p q) :
    Htpy X a c (p ++ r) (q ++ r) :=
  Htpy.append_congr hp hr h (Htpy.refl r)

/-- Appending a fixed path on the left of a homotopy. -/
theorem htpy_append_left {a b c} {p q r}
    (hr : IsPath X.src X.tgt r a b) (hp : IsPath X.src X.tgt p b c) (h : Htpy X b c p q) :
    Htpy X a c (r ++ p) (r ++ q) :=
  Htpy.append_congr hr hp (Htpy.refl r) h

end PathCalc

section CmpNerve

variable {P : Type u} [PartialOrder P] [DecidableEq P]

/-- **The comparability graph of a partial order**: two distinct comparable cells are joined. -/
def cmpRel (P : Type u) [PartialOrder P] : CommRel P where
  rel x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  rel_symm := by
    rintro a b ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩
  rel_irrefl := by
    rintro a ⟨h, -⟩
    exact h rfl

/-- **The simplices of the comparability graph are the chains.** -/
theorem isSimplex_cmpRel_iff {σ : Finset P} :
    IsSimplex (cmpRel P) σ ↔ ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x := by
  constructor
  · intro h x hx y hy
    by_cases hxy : x = y
    · simp_all
    · exact (h x hx y hy hxy).2
  · tauto

/-- The chain with one element: a vertex of the barycentric subdivision. -/
def spx1 (x : P) : NeSpx (cmpRel P) :=
  ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, isSimplex_singleton x⟩

@[simp] theorem spx1_val (x : P) : (spx1 x).1 = {x} := rfl

/-- The chain with (at most) two elements: an edge of the barycentric subdivision. -/
def spx2 {x y : P} (h : x ≤ y) : NeSpx (cmpRel P) :=
  ⟨{x, y}, ⟨x, by simp⟩, by
    refine isSimplex_cmpRel_iff.2 ?_
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [Or.inl le_rfl, Or.inl h, Or.inr h, Or.inl le_rfl]⟩

@[simp] theorem spx2_val {x y : P} (h : x ≤ y) : (spx2 h).1 = {x, y} := rfl

theorem spx1_le_spx2_left {x y : P} (h : x ≤ y) : spx1 x ≤ spx2 h := by
  intro a ha
  simp_all

theorem spx1_le_spx2_right {x y : P} (h : x ≤ y) : spx1 y ≤ spx2 h := by
  intro a ha
  simp_all

/-! ### Paths crossing a chain -/

/-- The two-edge path of the order complex of the chains which goes from the face `a` of the
chain `c` up to `c` and down to its face `b`. -/
def hop {a b c : NeSpx (cmpRel P)} (ha : a ≤ c) (hb : b ≤ c) :
    List ((orderCx (NeSpx (cmpRel P))).E × Bool) :=
  [ordPos ha, ordNeg hb]

theorem isPath_hop {a b c : NeSpx (cmpRel P)} (ha : a ≤ c) (hb : b ≤ c) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (hop ha hb) a b :=
  ⟨rfl, rfl, rfl⟩

/-- The two-edge path which crosses the edge `{x, y}` of the subdivision from `x` to `y`. -/
def edgeHop {x y : P} (h : x ≤ y) : List ((orderCx (NeSpx (cmpRel P))).E × Bool) :=
  hop (spx1_le_spx2_left h) (spx1_le_spx2_right h)

theorem isPath_edgeHop {x y : P} (h : x ≤ y) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (edgeHop h)
      (spx1 x) (spx1 y) :=
  isPath_hop _ _

/-- The same edge crossed from `y` to `x`. -/
def edgeHopRev {x y : P} (h : x ≤ y) : List ((orderCx (NeSpx (cmpRel P))).E × Bool) :=
  hop (spx1_le_spx2_right h) (spx1_le_spx2_left h)

theorem isPath_edgeHopRev {x y : P} (h : x ≤ y) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (edgeHopRev h)
      (spx1 y) (spx1 x) :=
  isPath_hop _ _

theorem revPath_edgeHop {x y : P} (h : x ≤ y) : revPath (edgeHop h) = edgeHopRev h := rfl

theorem revPath_edgeHopRev {x y : P} (h : x ≤ y) : revPath (edgeHopRev h) = edgeHop h := rfl

/-! ### The star of a cell -/

/-- The chains all of whose elements are faces of the cell `t`: the closed star of `t` in the
barycentric subdivision. -/
def StarCh (t : P) (σ : NeSpx (cmpRel P)) : Prop := ∀ x ∈ σ.1, x ≤ t

theorem starCh_spx1 {t x : P} (h : x ≤ t) : StarCh t (spx1 x) := by
  intro a ha
  simp_all

theorem starCh_spx2 {t x y : P} (hxy : x ≤ y) (hx : x ≤ t) (hy : y ≤ t) :
    StarCh t (spx2 hxy) := by
  intro a ha
  aesop

/-- The chain obtained by adding the cell `t` to a chain of its star. -/
def insCh t (σ : NeSpx (cmpRel P)) (hσ : StarCh t σ) : NeSpx (cmpRel P) :=
  ⟨insert t σ.1, ⟨t, Finset.mem_insert_self _ _⟩, by
    refine isSimplex_cmpRel_iff.2 ?_
    intro a ha b hb
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact Or.inl le_rfl
      · exact Or.inr (hσ b hb)
    · rcases hb with rfl | hb
      · exact Or.inl (hσ a ha)
      · exact isSimplex_cmpRel_iff.1 σ.2.2 a ha b hb⟩


/-- **The filling tool.**  A loop of the subdivision all of whose chains consist of faces of one
fixed cell `t` is null-homotopic: the closed star of a cell is a cone. -/
theorem htpy_nil_of_star (t : P) {v : NeSpx (cmpRel P)} (hv : StarCh t v)
    {l : List ((orderCx (NeSpx (cmpRel P))).E × Bool)}
    (hp : IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt l v v)
    (hl : PathIn (StarCh t) l) :
    Htpy (orderCx (NeSpx (cmpRel P))) v v l [] := by
  refine htpy_nil_of_pathIn_cone (fun σ => insCh t σ.1 σ.2) ?_ ?_ (spx1 t) ?_ hv hp hl
  · rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ (h : σ.1 ⊆ τ.1)
    exact Finset.insert_subset_insert _ h
  · rintro ⟨σ, hσ⟩
    exact Finset.subset_insert t σ.1
  · rintro ⟨σ, hσ⟩ a ha
    simp at ha
    subst ha
    exact Finset.mem_insert_self _ _

/-- A two-edge path inside the star of `t`. -/
theorem pathIn_hop {t : P} {a b c : NeSpx (cmpRel P)} (ha : a ≤ c) (hb : b ≤ c)
    (hc : StarCh t c) : PathIn (StarCh t) (hop ha hb) := by
  have hA := fun x hx => hc x (ha hx)
  have hB := fun x hx => hc x (hb hx)
  intro e he
  simp [hop, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  exacts [⟨hA, hc⟩, ⟨hB, hc⟩]

/-- The path crossing an edge of the subdivision stays in the star of any cell dominating the
two endpoints. -/
theorem pathIn_edgeHop {t x y : P} (hxy : x ≤ y) (hx : x ≤ t) (hy : y ≤ t) :
    PathIn (StarCh t) (edgeHop hxy) :=
  pathIn_hop _ _ (starCh_spx2 hxy hx hy)

theorem pathIn_edgeHopRev {t x y : P} (hxy : x ≤ y) (hx : x ≤ t) (hy : y ≤ t) :
    PathIn (StarCh t) (edgeHopRev hxy) :=
  pathIn_hop _ _ (starCh_spx2 hxy hx hy)

theorem pathIn_append' {A : NeSpx (cmpRel P) → Prop} {l l'}
    (h : PathIn A l) (h' : PathIn A l') : PathIn A (l ++ l') := by
  intro e he
  rcases List.mem_append.1 he with hh | hh
  exacts [h e hh, h' e hh]

/-! ### The largest element of a chain -/

theorem exists_greatest_chain {σ : Finset P} (hne : σ.Nonempty)
    (hch : ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x) : ∃ m, m ∈ σ ∧ ∀ x ∈ σ, x ≤ m := by
  induction σ using Finset.induction_on with
  | empty => simp_all
  | insert a s ha ih => grind

/-- **The largest cell of a nonempty chain.** -/
def chainMax (σ : NeSpx (cmpRel P)) : P :=
  Classical.choose (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))

theorem chainMax_mem (σ : NeSpx (cmpRel P)) : chainMax σ ∈ σ.1 :=
  (Classical.choose_spec (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))).1

theorem le_chainMax (σ : NeSpx (cmpRel P)) {x} (hx : x ∈ σ.1) : x ≤ chainMax σ :=
  (Classical.choose_spec (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))).2 x hx

theorem chainMax_monotone : Monotone (chainMax (P := P)) := by
  intro σ τ h
  exact le_chainMax τ (h (chainMax_mem σ))

@[simp] theorem chainMax_spx1 (x : P) : chainMax (spx1 x) = x := by
  simpa using chainMax_mem (spx1 x)

@[simp] theorem chainMax_spx2 {x y : P} (h : x ≤ y) : chainMax (spx2 h) = y := by
  have hmem := chainMax_mem (spx2 h)
  have hy : y ≤ chainMax (spx2 h) := le_chainMax (spx2 h) (by simp)
  simp at hmem
  rcases hmem with hx | hy'
  · grind
  · exact hy'

/-- **The attaching map induced by a monotone labelling of the cells.** -/
def nerveAtt {X : Type v} [Preorder X] (g : P →o X) : NeSpx (cmpRel P) →o X :=
  ⟨fun σ => g (chainMax σ), g.monotone.comp chainMax_monotone⟩

@[simp] theorem nerveAtt_spx1 {X : Type v} [Preorder X] (g : P →o X) (x : P) :
    nerveAtt g (spx1 x) = g x := by simp [nerveAtt]

@[simp] theorem nerveAtt_spx2 {X : Type v} [Preorder X] (g : P →o X) {x y : P} (h : x ≤ y) :
    nerveAtt g (spx2 h) = g y := by simp [nerveAtt]

end CmpNerve

end Davis

section
variable {α β : Type*}
theorem groupRingMap_grp (φ : FreeGroup α →* FreeGroup β) w :
    MonoidAlgebra.mapDomainRingHom ℤ φ (grp w) = grp (φ w) := by
  exact MonoidAlgebra.mapDomain_single

/-- A coordinate of a Fox derivative is preserved when the substituted
generators have the corresponding Kronecker derivatives. -/
theorem fox_subst_coordinate [DecidableEq α] [DecidableEq β]
    (φ : FreeGroup α →* FreeGroup β) a b
    (h : ∀ i, fox b (φ (FreeGroup.of i)) = if a = i then 1 else 0)
    w :
    fox b (φ w) = MonoidAlgebra.mapDomainRingHom ℤ φ (fox a w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp_all
  | inv_of i ih => grind [fox_inv, groupRingMap_grp]
  | mul u v hu hv => grind [fox_mul, groupRingMap_grp]

namespace BlockFamily
variable {A S : Type u} {I Z : S → Type u}
  [DecidableEq A] [∀ s, DecidableEq (I s)] [∀ s, DecidableEq (Z s)]

/-- Substituting arbitrary old words for the markings retains every internal
Fox coordinate, before taking a quotient or an augmentation. -/
theorem fox_blockSubst_internal (u : ∀ s, I s → FreeGroup A) (s : S)
    (z : Z s) (w : FreeGroup (I s ⊕ Z s)) :
    fox (Sum.inr z) (blockSubst u s w) =
      MonoidAlgebra.mapDomainRingHom ℤ (blockSubst u s) (fox (Sum.inr z) w) := by
  apply fox_subst_coordinate
  rintro (i | z')
  · simp [blockSubst_of_inl, fox_map_of_not_mem_range]
  · simp

end BlockFamily
end

namespace Davis

open RACG Comb PresModel


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- **The comparison of the source presentation with the quotient**, over the model built on the
prescribed relator words. -/
def baseToQuotientW {α J : Type u} (ρ : J → FreeGroup α)
    w (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    att :
    PresGroup ρ →*
      Comb.Pi1 (orderCx (Qpos A (PresPos w) att)) (qNew (A := A) (att := att) (ptBase w)) :=
  (Comb.pi1Map (orderCxMap (qNew (A := A) (X := PresPos w) (att := att)) qNew_monotone)
      (ptBase w)).comp (alphaHomW ρ w hw)

/-- **The comparison is injective.** -/
theorem baseToQuotientW_injective {α J : Type u} (ρ : J → FreeGroup α)
    (w : J → List (α × Bool)) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    (att : NeSpx A →o PresPos w) :
    Function.Injective (baseToQuotientW (A := A) ρ w hw att) := by
  intro x y h
  exact alphaHomW_injective ρ w hw
    (pi1Map_qNew_injective (A := A) (att := att) (ptBase w) h)

end Davis

end FiniteChains

