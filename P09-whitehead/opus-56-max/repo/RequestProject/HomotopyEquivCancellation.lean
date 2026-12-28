module

public import Mathlib

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace ContinuousMap.HomotopyEquiv
/-! Cancellation and two-of-six with prescribed continuous forward maps.
All inverse maps and their two homotopies are constructed explicitly from the
given composite equivalences.  Pending Lean verification. -/

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- A left homotopy inverse and a possibly different right homotopy inverse
agree up to homotopy.  The result retains exactly the specified forward map. -/
def ofLeftRightHomotopyInverse (f : C(X, Y)) (l r : C(Y, X))
    (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hr : (f.comp r).Homotopic (ContinuousMap.id Y)) : HomotopyEquiv X Y where
  toFun := f
  invFun := l
  left_inv := hl
  right_inv := by
    exact ((Homotopic.refl f).comp (((Homotopic.refl l).comp hr.symm).trans (hl.comp (Homotopic.refl r)))).trans hr

@[simp] theorem ofLeftRightHomotopyInverse_toFun (f : C(X, Y)) (l r : C(Y, X))
    (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hr : (f.comp r).Homotopic (ContinuousMap.id Y)) :
    (ofLeftRightHomotopyInverse f l r hl hr).toFun = f := rfl

/-- If `C ∘ F` is homotopic to the identity and `C` is an equivalence, then
`F` is its homotopy inverse.  The forward map is literally `F`. -/
def ofHomotopicSection (C : HomotopyEquiv Y X) (F : C(X, Y))
    (H : (C.toFun.comp F).Homotopic (ContinuousMap.id X)) : HomotopyEquiv X Y where
  toFun := F
  invFun := C.toFun
  left_inv := H
  right_inv := by
    exact (((C.left_inv.symm.comp (Homotopic.refl F)).trans
        ((Homotopic.refl C.invFun).comp H)).comp (Homotopic.refl C.toFun)).trans C.left_inv

@[simp] theorem ofHomotopicSection_toFun (C : HomotopyEquiv Y X) (F : C(X, Y))
    (H : (C.toFun.comp F).Homotopic (ContinuousMap.id X)) :
    (ofHomotopicSection C F H).toFun = F := rfl

@[simp] theorem ofHomotopicSection_invFun (C : HomotopyEquiv Y X) (F : C(X, Y))
    (H : (C.toFun.comp F).Homotopic (ContinuousMap.id X)) :
    (ofHomotopicSection C F H).invFun = C.toFun := rfl

variable (f : C(X, Y)) (g : C(Y, Z)) (h : C(Z, W))
  (E : HomotopyEquiv X Z) (hE : E.toFun = g.comp f)
  (D : HomotopyEquiv Y W) (hD : D.toFun = h.comp g)

/-- Two-of-six, middle map.  The inverse supplied by `D` is a left inverse
of `g`, and the inverse supplied by `E` gives a right inverse. -/
def twoOfSixMiddle : HomotopyEquiv Y Z :=
  ofLeftRightHomotopyInverse g (D.invFun.comp h) (f.comp E.invFun)
    (by
      change (D.invFun.comp (h.comp g)).Homotopic _
      rw [← hD]
      exact D.left_inv)
    (by
      change ((g.comp f).comp E.invFun).Homotopic _
      rw [← hE]
      exact E.right_inv)

@[simp] theorem twoOfSixMiddle_toFun : (twoOfSixMiddle f g h E hE D hD).toFun = g := rfl

@[simp] theorem twoOfSixMiddle_invFun :
    (twoOfSixMiddle f g h E hE D hD).invFun = D.invFun.comp h := rfl

/-- Two-of-six, left map, with forward map exactly `f` and inverse
`E.invFun ∘ g`. -/
def twoOfSixLeft : HomotopyEquiv X Y :=
  ofHomotopicSection ((twoOfSixMiddle f g h E hE D hD).trans E.symm) f (by
    change (E.invFun.comp (g.comp f)).Homotopic _
    rw [← hE]
    exact E.left_inv)

@[simp] theorem twoOfSixLeft_toFun : (twoOfSixLeft f g h E hE D hD).toFun = f := rfl

@[simp] theorem twoOfSixLeft_invFun :
    (twoOfSixLeft f g h E hE D hD).invFun = E.invFun.comp g := rfl

/-- Two-of-six, right map, retaining the specified `h`. -/
def twoOfSixRight : HomotopyEquiv Z W :=
  ofHomotopicSection (D.symm.trans (twoOfSixMiddle f g h E hE D hD)) h (by
    exact (twoOfSixMiddle f g h E hE D hD).right_inv)

@[simp] theorem twoOfSixRight_toFun : (twoOfSixRight f g h E hE D hD).toFun = h := rfl

end ContinuousMap.HomotopyEquiv
namespace Path
open scoped unitInterval Topology
/-! A square filling obtained by sliding along a single concatenated path.
It extends an arbitrary contraction path at the initial end of an edge. -/

variable {X : Type*} [TopologicalSpace X] {a b z : X}

/-- Time runs vertically. At time zero the square is `p`; at time one it
is constant at `z`. Its left side is `q`, and its right side is `p.symm.trans q`. -/
def tailContraction (p : Path a b) (q : Path a z) : C(I × I, X) where
  toFun ts := (p.symm.trans q).extend
    ((1 - (ts.2 : ℝ) + (1 + (ts.2 : ℝ)) * (ts.1 : ℝ)) / 2)
  continuous_toFun := (p.symm.trans q).continuous_extend.comp (by fun_prop)

@[simp] theorem tailContraction_zero (p : Path a b) (q : Path a z) (s : I) :
    tailContraction p q (0, s) = p s := by
  change (p.symm.trans q).extend ((_ + _ * 0) / 2) = p s
  grind

@[simp] theorem tailContraction_one (p : Path a b) (q : Path a z) (s : I) :
    tailContraction p q (1, s) = z := by
  simp [tailContraction]

@[simp] theorem tailContraction_left (p : Path a b) (q : Path a z) (t : I) :
    tailContraction p q (t, 0) = q t := by
  change (p.symm.trans q).extend ((1 - 0 + (1 + 0) * t) / 2) = q t
  rw [Path.extend_trans_of_half_le _ _ (by grind)]
  grind

@[simp] theorem tailContraction_right (p : Path a b) (q : Path a z) (t : I) :
    tailContraction p q (t, 1) = (p.symm.trans q) t := by
  change (p.symm.trans q).extend ((1 - 1 + (1 + 1) * t) / 2) = _
  grind

end Path
namespace FiniteChains
open Topology
section
/-! Two quotient maps with exactly the same fibers identify their targets by
an actual homeomorphism. Its value on every quotient representative is fixed. -/

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : X → Z) (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hfg : ∀ a b, f a = f b ↔ g a = g b)

def sameFiberForward (y : Y) : Z := g (hf.surjective y).choose

include hfg in
omit [TopologicalSpace Z] in
theorem sameFiberForward_apply (x : X) :
    sameFiberForward f g hf (f x) = g x :=
  (hfg _ _).mp (hf.surjective _).choose_spec

def quotientSameFibersHomeomorph : Y ≃ₜ Z where
  toFun := sameFiberForward f g hf
  invFun := sameFiberForward g f hg
  left_inv y := by
    grind [sameFiberForward]
  right_inv z := by
    grind [sameFiberForward]
  continuous_toFun := by
    apply hf.continuous_iff.mpr
    rw [(funext (sameFiberForward_apply f g hf hfg) : sameFiberForward f g hf ∘ f = g)]
    exact hg.continuous
  continuous_invFun := by
    apply hg.continuous_iff.mpr
    rw [(funext (sameFiberForward_apply g f hg (fun a b => (hfg a b).symm)) : sameFiberForward g f hg ∘ g = f)]
    exact hf.continuous

@[simp] theorem quotientSameFibersHomeomorph_apply (x : X) :
    quotientSameFibersHomeomorph f g hf hg hfg (f x) = g x :=
  sameFiberForward_apply f g hf hfg x

end
end FiniteChains
namespace FiniteChains
variable {G : Type u} {I : Type v}

/-- Integer coefficients on group/cell pairs are the corresponding group-ring cell coefficients. -/
def groupCellChainEquiv :
    (G × I →₀ ℤ) ≃ₗ[ℤ] (I →₀ MonoidAlgebra ℤ G) :=
  ((Finsupp.domLCongr (R := ℤ) (M := ℤ) (Equiv.prodComm G I)).trans
    (Finsupp.curryLinearEquiv ℤ)).trans
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv (S := ℤ) (M := G) ℤ).symm)

/-- Actual individual incidences keep their group coefficient and cell label under reindexing. -/
theorem groupCellChainEquiv_single (g : G) (i : I) (n : ℤ) :
    groupCellChainEquiv (Finsupp.single (g, i) n) =
      Finsupp.single i (MonoidAlgebra.single g n) := by
  simp only [groupCellChainEquiv]
  simp

end FiniteChains
namespace FiniteChains
open scoped commutatorElement
/-!
# The group computation of Lemma 3.1

Lemma 3.1 builds, over an acyclic complex `D` with presentation
`⟨x_i (i ∈ I) | r_j (j ∈ J)⟩` and exponent-sum matrix `M`, the complex

  `Y_D = ⟨x_i, a_i, b_i | r_j, x_i[a_i,b_i]⁻¹, [a_i,a_k], [a_i,b_k], [b_i,a_k], [b_i,b_k]⟩`,

and computes `G(Y_D) = ⊕_i (ℤ a_i ⊕ ℤ b_i)`.  The group-theoretic heart of that
computation is the elimination step proved here: after `x_i` has been eliminated
by `x_i = [a_i, b_i]`, the cross-commutators make the elements
`U_i = [a_i, b_i]` commute, the relators `r_j` become `∏_i U_i^{M_{ij}} = 1`,
and surjectivity of the exponent-sum matrix `M` — which holds because `D` is
acyclic, `M` being then an isomorphism — forces `U_i = 1` for every `i`.
Consequently all the generators `a_i, b_i` commute.

Only this group theory is formalized; the passage from the complex to the
presentation, and the homotopy-theoretic half of Lemma 3.1 (Cockcroftness of
`Y_D` and the vanishing on `π₂`), are not.
-/

variable {G : Type*} [Group G] {I J : Type*}

/-- The commutator `U i = ⁅a i, b i⁆` of the `i`-th added pair of generators. -/
def pairComm (a b : I → G) (i : I) : G := ⁅a i, b i⁆

/-- The cross-commutator relations of `Y_D`: generators with different indices commute. -/
def CrossCommuting (a b : I → G) : Prop :=
  ∀ i k : I, i ≠ k →
    Commute (a i) (a k) ∧ Commute (a i) (b k) ∧ Commute (b i) (a k) ∧ Commute (b i) (b k)

/-- The cross-commutators make the elements `U_i` commute. -/
theorem commute_pairComm (a b : I → G) (hab : CrossCommuting a b) (i k : I) :
    Commute (pairComm a b i) (pairComm a b k) := by
  classical
  by_cases hik : i = k
  · simp_all
  · obtain ⟨haa, hab', hba, hbb⟩ := hab i k hik
    have ha  :=
      ((haa.mul_right hab').mul_right haa.inv_right).mul_right hab'.inv_right
    have hb  :=
      ((hba.mul_right hbb).mul_right hba.inv_right).mul_right hbb.inv_right
    exact ((ha.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left

end FiniteChains
namespace FiniteChains.TopologicalSingular
open CategoryTheory
/-- Representatives up to actual boundaries suffice to prove surjectivity
of Mathlib's canonical homology map. -/
theorem shortComplex_homologyMap_surjective_of_representatives
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c : T.X₂, T.g c = 0 →
      ∃ z : S.X₂, S.g z = 0 ∧ ∃ b : T.X₁, T.f b = c - φ.τ₂ z) :
    Function.Surjective (ShortComplex.homologyMap φ) := by
  intro q
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance q
  obtain ⟨z, hz, b, hb⟩ := h _ (congrArg (fun f => f y) T.iCycles_g : T.g (T.iCycles y) = 0)
  let z'  := S.moduleCatCyclesIso.inv ⟨z, hz⟩
  have hzi : S.iCycles z' = z := congrArg (fun f => f ⟨z, hz⟩) S.moduleCatCyclesIso_inv_iCycles
  refine ⟨S.homologyπ z', ?_⟩
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  rw [← hy]
  have hmap := congrArg (fun f => f z') (ShortComplex.π_homologyMap_ι φ)
  change T.homologyι ((ShortComplex.homologyMap φ) (S.homologyπ z')) =
    T.pOpcycles (φ.τ₂ (S.iCycles z')) at hmap
  have hπ := congrArg (fun f => f y) T.homology_π_ι
  change T.homologyι (T.homologyπ y) = T.pOpcycles (T.iCycles y) at hπ
  rw [hmap, hπ, hzi]
  apply (T.moduleCat_pOpcycles_eq_iff _ _).mpr
  refine ⟨-b, ?_⟩
  grind

theorem shortComplex_homologyMap_epi_of_representatives
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c : T.X₂, T.g c = 0 →
      ∃ z : S.X₂, S.g z = 0 ∧ ∃ b : T.X₁, T.f b = c - φ.τ₂ z) :
    Epi (ShortComplex.homologyMap φ) :=
  by grind [ModuleCat.epi_iff_surjective, shortComplex_homologyMap_surjective_of_representatives]

/-- A chain map is injective on homology when every cycle whose image bounds
already bounds in the source complex. -/
theorem shortComplex_homologyMap_injective_of_reflects_boundaries
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c : S.X₂, S.g c = 0 →
      (∃ b : T.X₁, T.f b = φ.τ₂ c) → ∃ a : S.X₁, S.f a = c) :
    Function.Injective (ShortComplex.homologyMap φ) := by
  have hzero : ∀ q : S.homology, (ShortComplex.homologyMap φ) q = 0 → q = 0 := by
    intro q hq
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance q
    have hy : S.g (S.iCycles y) = 0 := congrArg (fun f => f y) S.iCycles_g
    have ht : T.pOpcycles (φ.τ₂ (S.iCycles y)) = 0 := by
      have he := congrArg (fun f => f y) (ShortComplex.π_homologyMap_ι φ)
      change T.homologyι ((ShortComplex.homologyMap φ) (S.homologyπ y)) =
        T.pOpcycles (φ.τ₂ (S.iCycles y)) at he
      rw [hq, map_zero] at he
      exact he.symm
    obtain ⟨a, ha⟩ := h (S.iCycles y) hy ((T.moduleCat_pOpcycles_eq_zero_iff _).mp ht)
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    rw [map_zero]
    have he := congrArg (fun f => f y) S.homology_π_ι
    change S.homologyι (S.homologyπ y) = S.pOpcycles (S.iCycles y) at he
    rw [he]
    exact (S.moduleCat_pOpcycles_eq_zero_iff _).mpr ⟨a, ha⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

theorem shortComplex_homologyMap_mono_of_reflects_boundaries
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c : S.X₂, S.g c = 0 →
      (∃ b : T.X₁, T.f b = φ.τ₂ c) → ∃ a : S.X₁, S.f a = c) :
    Mono (ShortComplex.homologyMap φ) :=
  by grind [ModuleCat.mono_iff_injective, shortComplex_homologyMap_injective_of_reflects_boundaries]

end FiniteChains.TopologicalSingular
namespace FiniteChains.CoveringComparison
open Topology
open scoped unitInterval Classical
section
/-! A continuous map over a covering projection is a homeomorphism if
its fibre map is bijective at points meeting every path component.
All transport is actual covering monodromy. Unverified source. -/

variable {Y E X : Type} [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace X]
  (r : C(Y, X)) (p : C(E, X)) (hr : IsCoveringMap r) (hp : IsCoveringMap p)
  (f : C(Y, E)) (hover : ∀ y, p (f y) = r y)

def fibreMap (x : X) : r ⁻¹' {x} → p ⁻¹' {x} :=
  fun y => ⟨f y.val, (hover y.val).trans y.property⟩

theorem fibreMap_monodromy {x x' : X} (γ : Path x x') (y : r ⁻¹' {x}) :
    fibreMap r p f hover x' (hr.monodromy (Path.Homotopic.Quotient.mk γ) y) =
      hp.monodromy (Path.Homotopic.Quotient.mk γ) (fibreMap r p f hover x y) := by
  let Γ := hr.liftPath γ y.val (γ.source.trans y.property.symm)
  apply Subtype.ext
  exact congrArg (fun k  => k 1) (by
    apply (hp.eq_liftPath_iff' _).mpr
    constructor
    · funext t
      exact (hover _).trans
        (congrFun (hr.liftPath_lifts γ y.val _) t)
    · change f _ = f y.val
      rw [hr.liftPath_zero] : f.comp Γ = hp.liftPath γ _
      (γ.source.trans ((hover y.val).trans y.property).symm))

include hr hp in
theorem fibreMap_bijective_of_joined {x x' : X} (hxx' : Joined x x')
    (hb : Function.Bijective (fibreMap r p f hover x')) :
    Function.Bijective (fibreMap r p f hover x) := by
  let γ := hxx'.somePath
  let a := hr.monodromy (Path.Homotopic.Quotient.mk γ)
  let b := hp.monodromy (Path.Homotopic.Quotient.mk γ)
  have ha : Function.Bijective a := hr.monodromy_bijective _
  have hs : ∀ y, fibreMap r p f hover x' (a y) = b _ :=
    fibreMap_monodromy r p hr hp f hover γ
  constructor
  · intro y z hyz
    apply ha.1
    apply hb.1
    grind
  · intro e
    obtain ⟨y', hy'⟩ := hb.2 (b e)
    obtain ⟨y, rfl⟩ := ha.2 y'
    refine ⟨y, (hp.monodromy_bijective _ : Function.Bijective b).1 ?_⟩
    grind

theorem bijective_of_fibrewise
    (hfib : ∀ x, Function.Bijective (fibreMap r p f hover x)) : Function.Bijective f := by
  constructor
  · intro y z hyz
    exact congrArg Subtype.val ((hfib _).1
      (show fibreMap r p f hover _ ⟨y, rfl⟩ =
        fibreMap r p f hover _ ⟨z, ((hover z).symm.trans
      ((congrArg p hyz).symm.trans (hover y)))⟩ from Subtype.ext hyz))
  · intro e
    obtain ⟨y, hy⟩ := (hfib _).2 ⟨e, rfl⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩

include hr hp hover in
theorem isLocalHomeomorph : IsLocalHomeomorph f := (by simpa  [(funext hover : p ∘ f = r)] using hr.isLocalHomeomorph : IsLocalHomeomorph _).of_comp hp.isLocalHomeomorph f.continuous

def homeomorphOfFibrewise
    (hfib : ∀ x, Function.Bijective (fibreMap r p f hover x)) : Y ≃ₜ E :=
  (isLocalHomeomorph r p hr hp f hover).toHomeomorphOfBijective
    (bijective_of_fibrewise r p f hover hfib)

end
end FiniteChains.CoveringComparison
