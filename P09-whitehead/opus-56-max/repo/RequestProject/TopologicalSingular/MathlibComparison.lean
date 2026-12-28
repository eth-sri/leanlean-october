module

public import RequestProject.FreeSingularChainComparison
public import RequestProject.CombCoveringLift
public import RequestProject.NerveSupport
public import RequestProject.TopologicalSingular.SimplexCoordinates
public import RequestProject.Statement

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 800000
universe u v w
namespace FiniteChains.SingularPrism
open Set Topology TopologicalSingular CategoryTheory
section
/-! A homotopy of continuous maps gives a simplicial homotopy of singular sets, hence a chain
homotopy: the prism operator. -/

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)

def cut (i : ℕ) {m : ℕ} (j : Fin m) : Fin 2 := if j.val ≤ i then 0 else 1

/-- The singular simplex cut out of the homotopy by two maps of vertices. -/
def cell {m n : ℕ} (σ : Simplex X n) (c : Fin (m + 1) → Fin 2)
    (d : Fin (m + 1) → Fin (n + 1)) : Simplex Y m :=
  H.toContinuousMap.comp (.prodMk ⟨fun z => stdSimplexHomeomorphUnitInterval (stdSimplex.map c z),
    stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map _)⟩
    (σ.comp ⟨stdSimplex.map d, stdSimplex.continuous_map _⟩))

theorem cell_comp {k m n : ℕ} {σ : Simplex X n} {c : Fin (m + 1) → Fin 2}
    {d : Fin (m + 1) → Fin (n + 1)} {a : Fin (k + 1) → Fin (m + 1)} {c' : Fin (k + 1) → Fin 2}
    {d' : Fin (k + 1) → Fin (n + 1)} (h : ∀ i, c (a i) = c' i) (h' : ∀ i, d (a i) = d' i) :
    (cell H σ c d).comp ⟨stdSimplex.map a, stdSimplex.continuous_map _⟩ = cell H σ c' d' := by
  obtain rfl : c ∘ a = c' := funext h
  obtain rfl : d ∘ a = d' := funext h'
  ext z
  simp [cell, stdSimplex.map_comp_apply]

theorem cell_map {k m n : ℕ} {σ : Simplex X n} {c : Fin (m + 1) → Fin 2}
    {d : Fin (m + 1) → Fin (k + 1)} {b : Fin (k + 1) → Fin (n + 1)} :
    cell H σ c (b ∘ d) = cell H (σ.comp ⟨stdSimplex.map b, stdSimplex.continuous_map _⟩) c d := by
  ext z
  simp [cell, stdSimplex.map_comp_apply]

theorem cell_const {n : ℕ} (σ : Simplex X n) (b : Fin 2) (z : Domain n) :
    cell H σ (fun _ => b) id z = H (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex b), σ z) := by
  have : stdSimplex.map (fun _ : Fin (n + 1) => b) z = stdSimplex.vertex b := by
    classical
    apply Subtype.ext
    funext j
    simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
    aesop
  simp [cell, this]

def simplex {n : ℕ} (σ : Simplex X n) (i : Fin (n + 1)) : Simplex Y (n + 1) :=
  cell H σ (cut i.val) i.predAbove

def simplicial : SimplicialObject.Homotopy (simplicesMap f) (simplicesMap g) where
  h i := TypeCat.ofHom fun σ => simplex H σ i
  h_zero_comp_δ_zero n := by
    ext σ
    exact (cell_comp H (a := Fin.succAbove 0) (fun k => rfl) (fun k => by simp)).trans
      (ContinuousMap.ext fun z => (cell_const H σ 1 z).trans (by simp; rfl))
  h_last_comp_δ_last n := by
    ext σ
    exact (cell_comp H (a := (Fin.last (n + 1)).succAbove) (fun k => by simp [cut]; omega)
      (fun k => by simp)).trans
      (ContinuousMap.ext fun z => (cell_const H σ 0 z).trans (by simp; rfl))
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    ext σ
    exact (cell_comp H (a := i.castSucc.succAbove) (fun k => by grind [cut, Fin.succAbove])
      (ConcreteCategory.congr_hom (SimplexCategory.δ_comp_σ_of_le hij))).trans (cell_map H)
  h_succ_comp_δ_castSucc_succ j := by
    ext σ
    have h (i : Fin _) hi hd := cell_comp H (σ := σ) (c := cut i.val) (d := i.predAbove)
      (a := j.castSucc.succ.succAbove) (c' := cut j.val) (d' := id) hi hd
    exact (h j.succ (fun k => by grind [cut, Fin.succAbove])
      (ConcreteCategory.congr_hom SimplexCategory.δ_comp_σ_self)).trans
      (h j.castSucc (fun k => by grind [cut, Fin.succAbove])
      (ConcreteCategory.congr_hom SimplexCategory.δ_comp_σ_succ)).symm
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    ext σ
    exact (cell_comp H (a := i.succ.succAbove) (fun k => by grind [cut, Fin.succAbove])
      (ConcreteCategory.congr_hom (SimplexCategory.δ_comp_σ_of_gt hji))).trans (cell_map H)
  h_comp_σ_castSucc_of_le i j hij := by
    ext σ
    exact (cell_comp H (a := i.castSucc.predAbove) (fun k => by
      unfold Fin.predAbove
      split <;> simp only [cut, Fin.val_pred, Fin.coe_castPred] <;> grind)
      (ConcreteCategory.congr_hom (SimplexCategory.σ_comp_σ hij))).trans (cell_map H)
  h_comp_σ_succ_of_lt i j hji := by
    ext σ
    exact (cell_comp H (a := i.succ.predAbove) (fun k => by
      unfold Fin.predAbove
      split <;> simp only [cut, Fin.val_pred, Fin.coe_castPred] <;> grind)
      (fun k => (ConcreteCategory.congr_hom (SimplexCategory.σ_comp_σ hji) k).symm)).trans
      (cell_map H)

def prism (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y (n + 1) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • Finsupp.lmapDomain ℤ ℤ (fun σ => simplex H σ i)

theorem prism_single (n : ℕ) (σ : Simplex X n) (r : ℤ) :
    prism H n (Finsupp.single σ r) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • Finsupp.single (simplex H σ i) r := by
  simp [prism]

/-- The prism operator, up to sign, as a homotopy of the explicit chain complexes. -/
def chainHomotopy : _root_.Homotopy (chainMap f) (chainMap g) :=
  ((simplicial H).whiskerRight freeZ).toChainHomotopy

theorem chainHomotopy_hom (n : ℕ) :
    (chainHomotopy H).hom n (n + 1) = -ModuleCat.ofHom (prism H n) := by
  refine (SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ n).trans (congrArg _ ?_)
  ext1
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  rfl

theorem prism_identity_succ (n : ℕ) (c : Chain X (n + 1)) :
    boundary (n + 1) (prism H (n + 1) c) + prism H n (boundary n c) =
      TopologicalSingular.map g (n + 1) c - TopologicalSingular.map f (n + 1) c := by
  have := (chainHomotopy H).comm (n + 1)
  rw [_root_.Homotopy.dNext_succ_chainComplex, _root_.Homotopy.prevD_chainComplex,
    chainHomotopy_hom, chainHomotopy_hom, complex_d, complex_d, chainMap_f, chainMap_f] at this
  have : TopologicalSingular.map f (n + 1) c = -prism H n (boundary n c) +
    boundary (n + 1) (-prism H (n + 1) c) + TopologicalSingular.map g (n + 1) c :=
      congrArg (fun f => f.hom c) this
  rw [this, map_neg]
  abel

end
end FiniteChains.SingularPrism
namespace FiniteChains.SingularPrism
open TopologicalSingular
open scoped unitInterval
variable {A B X : Type u}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  {f g : C(A, X)} {f' g' : C(B, X)}

/-- A prism depends only on the homotopy restricted to its input simplex. -/
theorem prism_single_congr (H : f.Homotopy g) (K : f'.Homotopy g')
    {n : ℕ} (tau : Simplex A n) (eta : Simplex B n)
    (h : ∀ (t : I) (z : Domain n), H (t, tau z) = K (t, eta z)) (r : ℤ) :
    prism H n (Finsupp.single tau r) = prism K n (Finsupp.single eta r) := by
  have he i : simplex H tau i = simplex K eta i := by
    ext z
    exact h _ _
  rw [prism_single, prism_single]
  grind

end FiniteChains.SingularPrism
namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Continuous homotopies induce actual chain homotopies

The prism operator is packaged in Mathlib's `Homotopy`, on the singular
complex already defined in this project. Consequently homotopic maps have
equal maps on homology. No homology comparison or exactness is assumed.
-/

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def chainHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    _root_.HomotopyEquiv (complex X) (complex Y) where
  hom := chainMap e.toFun
  inv := chainMap e.invFun
  homotopyHomInvId := by
    rw [← chainMap_comp, ← chainMap_id]
    exact SingularPrism.chainHomotopy e.left_inv.some
  homotopyInvHomId := by
    rw [← chainMap_comp, ← chainMap_id]
    exact SingularPrism.chainHomotopy e.right_inv.some

def homologyIsoOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (complex X).homology n ≅ (complex Y).homology n :=
  (chainHomotopyEquiv e).toHomologyIso n

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
/-! An explicit retraction of a simplex prism onto its bottom and its sides.
The radial projection is taken from height two above the barycentre. Its
denominator is bounded below by one half, including at the barycentre. -/

def simplexMin {n : ℕ} (z : Domain n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty z.val

theorem simplexMin_nonneg {n : ℕ} (z : Domain n) : 0 ≤ simplexMin z :=
  Finset.le_inf' _ _ (fun i _ => z.property.1 i)

theorem simplexMin_le {n : ℕ} (z : Domain n) (i : Fin (n + 1)) : simplexMin z ≤ z.val i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem simplexMin_attained {n : ℕ} (z : Domain n) : ∃ i, simplexMin z = z.val i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z.val <;> aesop

theorem simplexMin_continuous (n : ℕ) : Continuous (simplexMin (n := n)) := Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ => (continuous_apply i).comp continuous_subtype_val)

def simplexBoundary (n : ℕ) : Set (Domain n) := {z | ∃ i, z.val i = 0}

theorem simplexMin_eq_zero_iff {n : ℕ} (z : Domain n) :
    simplexMin z = 0 ↔ z ∈ simplexBoundary n := by
  constructor
  · obtain ⟨i, hi⟩ := simplexMin_attained z <;> grind [simplexBoundary]
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ simplexMin_le z i) (simplexMin_nonneg z)

theorem simplexBoundary_isClosed (n : ℕ) : IsClosed (simplexBoundary n) := by
  rw [(by
    grind [simplexMin_eq_zero_iff] : simplexBoundary n = {z | simplexMin z = 0})]
  exact isClosed_eq (simplexMin_continuous n) continuous_const

def prismDenom {n : ℕ} (w : I × Domain n) : ℝ :=
  max (1 - (w.1 : ℝ) / 2) (1 - (n + 1 : ℝ) * simplexMin w.2)

theorem prismDenom_pos {n : ℕ} (w : I × Domain n) : 0 < prismDenom w := by
  grind [prismDenom]

theorem prismDenom_le_one {n : ℕ} (w : I × Domain n) : prismDenom w ≤ 1 := by
  apply max_le
  · grind
  · have hp : 0 ≤ (n + 1) * simplexMin w.2 := mul_nonneg (by positivity) (simplexMin_nonneg _)
    linarith

theorem prismDenom_continuous (n : ℕ) : Continuous (prismDenom (n := n)) := (continuous_const.sub (continuous_fst.subtype_val.div_const 2)).max
    (continuous_const.sub (continuous_const.mul ((simplexMin_continuous n).comp continuous_snd)))

def prismRetractTime {n : ℕ} (w : I × Domain n) : I :=
  ⟨2 + ((w.1 : ℝ) - 2) / prismDenom w, by
    have hd := prismDenom_pos w
    have htime : 1 - w.1 / 2 ≤ prismDenom w := le_max_left _ _
    have hu := prismDenom_le_one w
    constructor
    · have he : (-2) ≤ (w.1 - 2) / prismDenom w :=
        (le_div_iff₀ hd).mpr (by linarith)
      linarith
    · have he : (w.1 - 2) / prismDenom w ≤ -1 :=
        (div_le_iff₀ hd).mpr (by grind)
      linarith⟩

def prismRetractPoint {n : ℕ} (w : I × Domain n) : Domain n :=
  ⟨fun i => (w.2.val i - (1 - prismDenom w) / (n + 1 : ℝ)) / prismDenom w, by
    have hd := prismDenom_pos w
    constructor
    · intro i
      apply div_nonneg _ hd.le
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity)).mpr
      have hspace : _ ≤ prismDenom w := le_max_right _ _
      have hm := simplexMin_le w.2 i
      nlinarith
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, w.2.property.2]
      simp  
      grind⟩

def simplexPrismSide (n : ℕ) : Set (I × Domain n) :=
  {w | w.1 = 0 ∨ w.2 ∈ simplexBoundary n}

theorem prismRetract_mem {n : ℕ} (w : I × Domain n) :
    (prismRetractTime w, prismRetractPoint w) ∈ simplexPrismSide n := by
  have hk : (n + 1 : ℝ) ≠ 0 := by positivity
  rcases le_total (1 - (w.1 : ℝ) / 2) (1 - (n + 1) * simplexMin w.2) with h | h
  · right
    obtain ⟨i, hi⟩ := simplexMin_attained w.2
    refine ⟨i, ?_⟩
    simp_all [prismDenom, prismRetractPoint]
  · left
    apply Subtype.ext
    change 2 + _ = 0
    have he : prismDenom w = _ := max_eq_left h
    grind

/-- Radial retraction onto the bottom and all boundary faces of a prism. -/
def simplexPrismRetraction (n : ℕ) : C(I × Domain n, simplexPrismSide n) where
  toFun w := ⟨(prismRetractTime w, prismRetractPoint w), prismRetract_mem w⟩
  continuous_toFun := (by
    apply Continuous.subtype_mk
    exact continuous_const.add ((continuous_fst.subtype_val.sub continuous_const).div
      (prismDenom_continuous n) (fun w => ne_of_gt (prismDenom_pos w))) : Continuous (prismRetractTime (n := n))).prodMk
    (by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (((continuous_apply i).comp continuous_snd.subtype_val).sub
        ((continuous_const.sub (prismDenom_continuous n)).div_const _)).div
          (prismDenom_continuous n) (fun w => ne_of_gt (prismDenom_pos w))) |>.subtype_mk _

theorem simplexPrismRetraction_fixes {n : ℕ} (w : I × Domain n) (hw : w ∈ simplexPrismSide n) :
    (simplexPrismRetraction n w).val = w := by
  have hd := by
    apply le_antisymm (prismDenom_le_one w)
    rcases hw with hw | hw
    · simp_all [prismDenom]
    grind [simplexMin_eq_zero_iff, prismDenom]
  apply Prod.ext
  · apply Subtype.ext
    change 2 + _ = _
    grind
  · apply Subtype.ext
    funext i
    change _ / prismDenom w = w.2.val i
    grind

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ}

/-- Coordinatewise straight-line interpolation stays in the standard simplex. -/
def simplexLinearHomotopy (f g : C(Y, Domain n)) : f.Homotopy g where
  toFun w := ⟨fun i => (1 - (w.1 : ℝ)) * (f w.2).val i + (w.1 : ℝ) * (g w.2).val i, by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr w.1.property.2) ((f w.2).property.1 i))
        (mul_nonneg w.1.property.1 ((g w.2).property.1 i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (f w.2).property.2, (g w.2).property.2]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_fst.subtype_val).mul
      ((continuous_apply i).comp (f.continuous.comp continuous_snd).subtype_val)).add
      (continuous_fst.subtype_val.mul
        ((continuous_apply i).comp (g.continuous.comp continuous_snd).subtype_val))
  map_zero_left z := by
    simp
  map_one_left z := by
    simp

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open CategoryTheory
def shortComplexCycleClass (S : ShortComplex (ModuleCat.{u} ℤ))
    (c : S.X₂) (hc : S.g c = 0) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv ⟨c, hc⟩)

theorem shortComplexCycleClass_i (S : ShortComplex (ModuleCat.{u} ℤ))
    (c : S.X₂) (hc : S.g c = 0) :
    S.homologyι (shortComplexCycleClass S c hc) = S.pOpcycles c := by
  have he := congrArg (fun f => f (S.moduleCatCyclesIso.inv ⟨c, hc⟩)) S.homology_π_ι
  change S.homologyι (shortComplexCycleClass S c hc) =
    S.pOpcycles (S.iCycles _) at he
  have hi : S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩) = c :=
    congrArg (fun f => f ⟨c, hc⟩) S.moduleCatCyclesIso_inv_iCycles
  grind

theorem shortComplexCycleClass_eq_iff (S : ShortComplex (ModuleCat.{u} ℤ))
    (c d : S.X₂) (hc : S.g c = 0) (hd : S.g d = 0) :
    shortComplexCycleClass S c hc = shortComplexCycleClass S d hd ↔
      c - d ∈ LinearMap.range S.f.hom := by
  constructor
  · intro h
    apply (S.moduleCat_pOpcycles_eq_iff c d).mp
    simpa  [shortComplexCycleClass_i] using congrArg S.homologyι h
  · intro h
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    rw [shortComplexCycleClass_i, shortComplexCycleClass_i]
    exact (S.moduleCat_pOpcycles_eq_iff c d).mpr h

theorem shortComplexCycleClass_zero (S : ShortComplex (ModuleCat.{u} ℤ)) :
    shortComplexCycleClass S 0 (map_zero S.g.hom) = 0 := by
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  grind [shortComplexCycleClass_i]

theorem shortComplexCycleClass_add (S : ShortComplex (ModuleCat.{u} ℤ))
    (c d : S.X₂) (hc : S.g c = 0) (hd : S.g d = 0) :
    shortComplexCycleClass S (c + d) (by rw [map_add, hc, hd, add_zero]) =
      shortComplexCycleClass S c hc + shortComplexCycleClass S d hd := by
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  simp only [map_add, shortComplexCycleClass_i]

theorem shortComplexCycleClass_natural {S T : ShortComplex (ModuleCat.{u} ℤ)}
    (φ : S ⟶ T) (c : S.X₂) (hc : S.g c = 0) (ht : T.g (φ.τ₂ c) = 0) :
    (ShortComplex.homologyMap φ) (shortComplexCycleClass S c hc) =
      shortComplexCycleClass T (φ.τ₂ c) ht := by
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  rw [shortComplexCycleClass_i]
  have he := congrArg (fun f => f (S.moduleCatCyclesIso.inv ⟨c, hc⟩))
    (ShortComplex.π_homologyMap_ι φ)
  change T.homologyι ((ShortComplex.homologyMap φ) (shortComplexCycleClass S c hc)) =
    T.pOpcycles (φ.τ₂ (S.iCycles _)) at he
  have hi : S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩) = c :=
    congrArg (fun f => f ⟨c, hc⟩) S.moduleCatCyclesIso_inv_iCycles
  grind

variable {X : Type u} [TopologicalSpace X]

theorem singularCycle_condition (n : ℕ) {c : Chain X (n + 1)} (hc : boundary n c = 0) :
    ((complex X).sc (n + 1)).g c = 0 := by
  change (complex X).d _ _ c = 0
  rwa [ChainComplex.next_nat_succ, complex_d]

/-- The actual Mathlib homology class of an explicit positive-degree cycle. -/
def singularCycleClass (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    (complex X).homology (n + 1) :=
  shortComplexCycleClass ((complex X).sc (n + 1)) c (singularCycle_condition n hc)

theorem singularCycleClass_eq_iff (n : ℕ) (c d : Chain X (n + 1))
    (hc : boundary n c = 0) (hd : boundary n d = 0) :
    singularCycleClass n c hc = singularCycleClass n d hd ↔
      c - d ∈ LinearMap.range (boundary (n + 1)) := by
  rw [singularCycleClass, singularCycleClass, shortComplexCycleClass_eq_iff]
  change c - d ∈ LinearMap.range
    ((complex X).d _ _).hom ↔ _
  rw [ChainComplex.prev, complex_d]
  rfl

theorem singularCycleClass_zero (n : ℕ) : singularCycleClass (X := X) n 0 (map_zero _) = 0 :=
  shortComplexCycleClass_zero _

theorem singularCycleClass_add (n : ℕ) (c d : Chain X (n + 1))
    (hc : boundary n c = 0) (hd : boundary n d = 0) :
    singularCycleClass n (c + d) (by rw [map_add, hc, hd, add_zero]) =
      singularCycleClass n c hc + singularCycleClass n d hd :=
  shortComplexCycleClass_add _ _ _ _ _

theorem singularCycleClass_natural {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    (HomologicalComplex.homologyMap (chainMap f) (n + 1)) (singularCycleClass n c hc) =
      singularCycleClass n (map f (n + 1) c) (by rw [← map_boundary, hc, map_zero]) := by
  exact shortComplexCycleClass_natural
    _ c (singularCycle_condition n hc) _

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open CategoryTheory

theorem shortComplexCycleClass_surjective (S : ShortComplex (ModuleCat.{u} ℤ))
    (q : S.homology) : ∃ (c : S.X₂) (hc : S.g c = 0), shortComplexCycleClass S c hc = q := by
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance q
  refine ⟨S.iCycles y, (congrArg (fun f => f y) S.iCycles_g), ?_⟩
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  rw [shortComplexCycleClass_i, ← hy]
  exact (congrArg (fun f => f y) S.homology_π_ι).symm

variable {X : Type u} [TopologicalSpace X]

theorem singularCycleClass_smul (n : ℕ) (r : ℤ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    singularCycleClass n (r • c) (by simp_all) =
      r • singularCycleClass n c hc := (by
        apply (ModuleCat.mono_iff_injective (HomologicalComplex.sc (complex X) (n + 1)).homologyι).mp inferInstance
        simp only [map_zsmul, shortComplexCycleClass_i] : shortComplexCycleClass (HomologicalComplex.sc (complex X) (n + 1)) (r • c) (by rw [map_zsmul, (singularCycle_condition n hc), zsmul_zero]) =
      r • shortComplexCycleClass (HomologicalComplex.sc (complex X) (n + 1)) c (singularCycle_condition n hc))

/-- Taking a homology class is linear on the actual kernel of the boundary. -/
def singularCycleClassLinear (n : ℕ) :
    LinearMap.ker (boundary (X := X) n) →ₗ[ℤ] (complex X).homology (n + 1) where
  toFun c := singularCycleClass n c.val c.property
  map_add' c d := singularCycleClass_add n c.val d.val c.property d.property
  map_smul' r c := by
    exact (singularCycleClass_smul n r c.val c.property).trans
      (int_smul_eq_zsmul inferInstance r _).symm

theorem singularCycleClass_representative (n : ℕ) (q : (complex X).homology (n + 1)) :
    ∃ (c : Chain X (n + 1)) (hc : boundary n c = 0), singularCycleClass n c hc = q := by
  obtain ⟨c, hc, hq⟩ := shortComplexCycleClass_surjective _ q
  have hz  := by
    change (complex X).d _ _ c = 0 at hc
    rw [ChainComplex.next_nat_succ, complex_d] at hc
    exact hc
  aesop

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open Set Topology SingularPrism
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Exact singular chains in all positive degrees for contractible spaces

The proof uses the actual prism and an explicit cone on constant chains.
In particular no higher exactness or homotopy invariance is postulated.
-/

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def constantCone (y : Y) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun _ => ContinuousMap.const (Domain (n + 1)) y)

theorem constantCone_single (y : Y) (n : ℕ) (σ : Simplex X n) (r : ℤ) :
    constantCone y n (Finsupp.single σ r) = Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r :=
  Finsupp.mapDomain_single

theorem face_constant {n : ℕ} (y : Y) (i : Fin (n + 2)) :
    face i (ContinuousMap.const (Domain (n + 1)) y) = ContinuousMap.const (Domain n) y := rfl

theorem constantCone_identity_single (y : Y) (n : ℕ) (σ : Simplex X (n + 1)) (r : ℤ) :
    boundary (n + 1) (constantCone y (n + 1) (Finsupp.single σ r)) +
      constantCone y n (boundary n (Finsupp.single σ r)) =
        map (ContinuousMap.const X y) (n + 1) (Finsupp.single σ r) := by
  simp only [constantCone_single, boundary_single, face_constant, map_sum, map_zsmul, map_single]
  rw [Fin.sum_univ_succ]
  simp [pow_succ]
  rfl

theorem constantCone_identity (y : Y) (n : ℕ) (c : Chain X (n + 1)) :
    boundary (n + 1) (constantCone y (n + 1) c) + constantCone y n (boundary n c) =
      map (ContinuousMap.const X y) (n + 1) c := DFunLike.congr_fun (by
    apply Finsupp.lhom_ext
    exact constantCone_identity_single y n : (boundary _).comp (constantCone y _) +
      (constantCone y n).comp (boundary n) = map (ContinuousMap.const X y) _) c

theorem nullhomotopic_cycle_bounds (f : C(X, Y)) (hf : f.Nullhomotopic)
    (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    map f (n + 1) c ∈ LinearMap.range (boundary (n + 1)) := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  have hm := (LinearMap.range _).sub_mem (by
    refine ⟨constantCone y _ c, ?_⟩
    grind [constantCone_identity] : map (ContinuousMap.const X y) (n + 1) c ∈ LinearMap.range (boundary (n + 1))) (by
      refine ⟨prism H _ c, ?_⟩
      grind [prism_identity_succ] : TopologicalSingular.map (ContinuousMap.const X y) (n + 1) c - TopologicalSingular.map f (n + 1) c ∈
      LinearMap.range (boundary (n + 1)))
  simp_all

theorem contractible_ker_boundary_eq_range [ContractibleSpace X] (n : ℕ) :
    LinearMap.ker (boundary (X := X) n) = LinearMap.range (boundary (n + 1)) := by
  apply le_antisymm
  · intro c hc
    simpa  [map_id] using (nullhomotopic_cycle_bounds _ (id_nullhomotopic X) n c hc)
  · rintro c ⟨b, rfl⟩
    exact boundary_boundary n b

theorem contractible_cycle_bounds [ContractibleSpace X] (n : ℕ) (c : Chain X (n + 1))
    (hc : boundary n c = 0) : ∃ b : Chain X (n + 2), boundary (n + 1) b = c := by
  have hm : c ∈ LinearMap.ker _ := hc
  rw [contractible_ker_boundary_eq_range] at hm
  exact hm

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open Set Topology
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Exactness of the augmented singular complex in degree zero

Paths give actual singular one-simplices. A chosen path from the root to
each point constructs the required bounding chain explicitly.
-/

variable {X : Type u} [TopologicalSpace X]

def pathSimplex {a b : X} (γ : Path a b) : Simplex X 1 :=
  ⟨fun z => γ (stdSimplexHomeomorphUnitInterval z),
    γ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩

@[simp] theorem face_pathSimplex_zero {a b : X} (γ : Path a b) :
    face (0 : Fin 2) (pathSimplex γ) = ContinuousMap.const _ b := by
  letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  ext z
  rw [show z = stdSimplex.vertex 0 from Subsingleton.elim _ _, face_apply, stdSimplex.map_vertex]
  exact γ.target

@[simp] theorem face_pathSimplex_one {a b : X} (γ : Path a b) :
    face (1 : Fin 2) (pathSimplex γ) = ContinuousMap.const _ a := by
  letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  ext z
  rw [show z = stdSimplex.vertex 0 from Subsingleton.elim _ _, face_apply, stdSimplex.map_vertex]
  exact γ.source

theorem boundary_pathSimplex {a b : X} (γ : Path a b) (r : ℤ) :
    boundary 0 (Finsupp.single (pathSimplex γ) r) =
      Finsupp.single (ContinuousMap.const _ b) r - Finsupp.single (ContinuousMap.const _ a) r := by
  rw [boundary_single, Fin.sum_univ_two]
  aesop

def pathCone [PathConnectedSpace X] (root : X) : Chain X 0 →ₗ[ℤ] Chain X 1 :=
  Finsupp.linearCombination ℤ (fun σ : Simplex X 0 =>
    Finsupp.single (pathSimplex (PathConnectedSpace.somePath root (zeroSimplexEquiv σ))) 1)

theorem pathCone_single [PathConnectedSpace X] (root : X) (σ : Simplex X 0) (a : ℤ) :
    pathCone root (Finsupp.single σ a) =
      Finsupp.single (pathSimplex (PathConnectedSpace.somePath root (zeroSimplexEquiv σ))) a := by
  simp [pathCone]

theorem boundary_pathCone [PathConnectedSpace X] (root : X) (c : Chain X 0) :
    boundary 0 (pathCone root c) = c - augmentation c • Finsupp.single (ContinuousMap.const _ root) 1 := DFunLike.congr_fun (by
    ext σ a
    simp  [pathCone_single, boundary_pathSimplex]
    grind [zeroSimplexEquiv] : (boundary 0).comp _ = LinearMap.id -
      augmentation.smulRight _) c

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Relative singular chains of an actual topological pair

These are quotients by chains of the subspace, not an assumed cellular
chain complex. The short exact sequence and the relative differential
are constructed directly. No excision or homotopy comparison is assumed.
-/

def inclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem map_inclusion_injective (A : Set X) (n : ℕ) : Function.Injective (map (inclusion A) n) := Finsupp.mapDomain_injective (by
  intro σ τ he
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact DFunLike.congr_fun he z)

def subChains (A : Set X) (n : ℕ) : Submodule ℤ (Chain X n) :=
  LinearMap.range (map (inclusion A) n)

theorem boundary_mem_subChains (A : Set X) (n : ℕ) {c : Chain X (n + 1)}
    (hc : c ∈ subChains A (n + 1)) : boundary n c ∈ subChains A n := by
  obtain ⟨b, rfl⟩ := hc
  exact ⟨boundary n b, map_boundary _ n b⟩

theorem subChains_mono {A B : Set X} (h : A ⊆ B) (n : ℕ) : subChains A n ≤ subChains B n := by
  let j : C(A, B) := ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩
  rintro _ ⟨c, rfl⟩
  refine ⟨map j n c, ?_⟩
  have he : (inclusion B).comp j = inclusion A := rfl
  have hm := DFunLike.congr_fun (map_comp j (inclusion B) n) c
  simp_all

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Explicit triangle coordinates for singular path relations -/

def coordinate (n : ℕ) (i : Fin (n + 1)) : C(Domain n, unitInterval) :=
  ⟨fun z => ⟨z.val i, mem_Icc_of_mem_stdSimplex z.property i⟩,
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩

theorem triangle_face_zero (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z).val = ![0, z.val 0, z.val 1] := by
  funext j
  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (0 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> norm_num [Fin.ext_iff]

theorem triangle_face_one (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) z).val = ![z.val 0, 0, z.val 1] := by
  funext j
  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (1 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> norm_num [Fin.ext_iff]

theorem triangle_face_two (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z).val = ![z.val 0, z.val 1, 0] := by
  funext j
  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (2 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter]
  fin_cases j <;> norm_num [Fin.succAbove]

def squareTriangle0 : C(Domain 2, unitInterval × unitInterval) :=
  ⟨fun z => (coordinate 2 2 z, unitInterval.symm (coordinate 2 0 z)),
    (coordinate 2 2).continuous.prodMk (unitInterval.continuous_symm.comp (coordinate 2 0).continuous)⟩

def squareTriangle1 : C(Domain 2, unitInterval × unitInterval) :=
  ⟨fun z => (unitInterval.symm (coordinate 2 0 z), coordinate 2 2 z),
    (unitInterval.continuous_symm.comp (coordinate 2 0).continuous).prodMk (coordinate 2 2).continuous⟩

theorem squareTriangle0_faces (z : Domain 1) :
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z) =
        (stdSimplexHomeomorphUnitInterval z, 1) ∧
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) z) =
        (stdSimplexHomeomorphUnitInterval z, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z) =
        (0, stdSimplexHomeomorphUnitInterval z) := by
  have hz := z.property.2
  rw [Fin.sum_univ_two] at hz
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply Prod.ext <;> apply Subtype.ext <;>
      change _ = _ <;>
      simp only [squareTriangle0, ContinuousMap.coe_mk, coordinate, unitInterval.coe_symm_eq,
        triangle_face_zero, triangle_face_one, triangle_face_two,
        stdSimplexHomeomorphUnitInterval] <;>
      (dsimp 
       all_goals linarith))

theorem squareTriangle1_faces (z : Domain 1) :
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z) =
        (1, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) z) =
        (stdSimplexHomeomorphUnitInterval z, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z) =
        (stdSimplexHomeomorphUnitInterval z, 0) := by
  have hz := z.property.2
  rw [Fin.sum_univ_two] at hz
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply Prod.ext <;> apply Subtype.ext <;>
      change _ = _ <;>
      simp only [squareTriangle1, ContinuousMap.coe_mk, coordinate, unitInterval.coe_symm_eq,
        triangle_face_zero, triangle_face_one, triangle_face_two,
        stdSimplexHomeomorphUnitInterval] <;>
      (dsimp 
       all_goals linarith))

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # A path homotopy gives an explicit bounding singular two-chain -/

theorem boundary_two_single (σ : Simplex X 2) (r : ℤ) :
    boundary 1 (Finsupp.single σ r) =
      Finsupp.single (face 0 σ) r - Finsupp.single (face 1 σ) r + Finsupp.single (face 2 σ) r := by
  rw [boundary_single, Fin.sum_univ_three]
  aesop

theorem boundary_constant_two (x : X) (r : ℤ) :
    boundary 1 (Finsupp.single (ContinuousMap.const (Domain 2) x) r) =
      Finsupp.single (ContinuousMap.const (Domain 1) x) r := by
  rw [boundary_two_single]
  change Finsupp.single (ContinuousMap.const _ x) r -
    Finsupp.single (ContinuousMap.const _ x) r +
    Finsupp.single (ContinuousMap.const _ x) r = _
  simp

variable {a b : X} {p q : Path a b}

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open Set Topology
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Functorial relative singular chains for maps of topological pairs -/

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem single_mem_subChains (A : Set X) (n : ℕ) (σ : Simplex X n) (r : ℤ)
    (hσ : ∀ z, σ z ∈ A) : Finsupp.single σ r ∈ subChains A n := by
  let τ : Simplex A n := ⟨fun z => ⟨σ z, hσ z⟩, σ.continuous.subtype_mk _⟩
  refine ⟨Finsupp.single τ r, ?_⟩
  aesop

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
/-- Coordinate identification used by the actual `GenLoop (Fin 2)` model. -/
def squareCoordinates : C(I × I, Fin 2 → I) where
  toFun z := ![z.1, z.2]
  continuous_toFun := by
    all_goals fun_prop

def cubeTriangle0 : Simplex (Fin 2 → I) 2 := squareCoordinates.comp squareTriangle0
def cubeTriangle1 : Simplex (Fin 2 → I) 2 := squareCoordinates.comp squareTriangle1

def cubeEdge (i : Fin 2) (v : I) : Simplex (Fin 2 → I) 1 :=
  ⟨fun z => Whitehead.squareEdge i v (stdSimplexHomeomorphUnitInterval z),
    (Whitehead.squareEdge_continuous i v).comp stdSimplexHomeomorphUnitInterval.continuous⟩

theorem cubeEdge_boundary (i : Fin 2) (v : I) (hv : v = 0 ∨ v = 1) (z : Domain 1) :
    cubeEdge i v z ∈ Cube.boundary (Fin 2) := by
  refine ⟨i, ?_⟩
  simp_all [cubeEdge, Whitehead.squareEdge]

theorem cubeTriangle_faces :
    face 0 cubeTriangle0 = cubeEdge 1 1 ∧ face 2 cubeTriangle0 = cubeEdge 0 0 ∧
    face 0 cubeTriangle1 = cubeEdge 0 1 ∧ face 2 cubeTriangle1 = cubeEdge 1 0 ∧
    face 1 cubeTriangle0 = face 1 cubeTriangle1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z)) = _
    rw [(squareTriangle0_faces z).1]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z)) = _
    rw [(squareTriangle0_faces z).2.2]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z)) = _
    rw [(squareTriangle1_faces z).1]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z)) = _
    rw [(squareTriangle1_faces z).2.2]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ 1) z)) =
      squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ 1) z))
    rw [(squareTriangle0_faces z).2.1, (squareTriangle1_faces z).2.1]

/-- The two oriented triangles making up the parameter square. -/
def squareFundamentalChain : Chain (Fin 2 → I) 2 :=
  Finsupp.single cubeTriangle1 1 - Finsupp.single cubeTriangle0 1

theorem squareFundamentalChain_boundary : boundary 1 squareFundamentalChain =
    Finsupp.single (cubeEdge 0 1) 1 + Finsupp.single (cubeEdge 1 0) 1 -
      Finsupp.single (cubeEdge 1 1) 1 - Finsupp.single (cubeEdge 0 0) 1 := by
  simp  [squareFundamentalChain, boundary_two_single,
    cubeTriangle_faces.1, cubeTriangle_faces.2.1, cubeTriangle_faces.2.2.1,
    cubeTriangle_faces.2.2.2.1, cubeTriangle_faces.2.2.2.2]
  abel

variable {X : Type u} [TopologicalSpace X] {x : X}

def squareCycle (p : GenLoop (Fin 2) X x) : Chain X 2 :=
  map p.val 2 squareFundamentalChain

theorem squareCycle_boundary (p : GenLoop (Fin 2) X x) : boundary 1 (squareCycle p) = 0 := by
  have he i v (hv : v = 0 ∨ v = 1) :
      simplexMap p.val 1 (cubeEdge i v) = ContinuousMap.const _ x := by
    ext z
    exact GenLoop.boundary p _ (cubeEdge_boundary i v hv z)
  rw [squareCycle, ← map_boundary, squareFundamentalChain_boundary, map_sub, map_sub, map_add,
    map_single, map_single, map_single, map_single,
    he 0 1 (Or.inr rfl), he 1 0 (Or.inl rfl), he 1 1 (Or.inr rfl), he 0 0 (Or.inl rfl)]
  abel

/-- A zero barycentric coordinate identifies an actual point of that face. -/
theorem domain_zero_coordinate_face {n : ℕ} (z : Domain (n + 1)) (i : Fin (n + 2))
    (hi : z.val i = 0) : ∃ w : Domain n, stdSimplex.map (SimplexCategory.δ i) w = z := by
  let w : Domain n := ⟨fun j => _, fun j => z.property.1 _, by
    have hs := z.property.2
    rw [Fin.sum_univ_succAbove _ i, hi, zero_add] at hs
    exact hs⟩
  refine ⟨w, ?_⟩
  apply Subtype.ext
  funext k
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove w.val) k = z.val k
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hk : k = i
  · simp_all
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [w, Finset.sum_filter]

/-- Collapse the upper triangle of the square onto an edge of the standard
triangle. On the lower triangle this map is exactly the identity simplex. -/
def squareToTriangle : C((Fin 2 → I), Domain 2) where
  toFun z := ⟨![1 - (z 0 : ℝ), max ((z 0 : ℝ) - z 1) 0, min (z 0 : ℝ) (z 1 : ℝ)], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr (z 0).property.2
      · simp
      · exact le_min (z 0).property.1 (z 1).property.1
    · rw [Fin.sum_univ_three]
      change 1 - z 0 + max _ 0 + min _ (z 1 : ℝ) = 1
      all_goals grind⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    all_goals fun_prop

theorem squareToTriangle_triangle1 (z : Domain 2) : squareToTriangle (cubeTriangle1 z) = z := by
  have hs : z.val 0 + z.val 1 + z.val 2 = 1 := (Fin.sum_univ_three z.val).symm.trans z.property.2
  have h : z.val 2 ≤ 1 - z.val 0 := by linarith [z.property.1 1]
  apply Subtype.ext
  change ![1 - (1 - z.val 0), max ((1 - z.val 0) - z.val 2) 0,
    min (1 - z.val 0) (z.val 2)] = z.val
  funext i
  fin_cases i
  · simp
  · change max _ 0 = z.val 1
    grind
  simp_all

theorem squareToTriangle_triangle0_zero (z : Domain 2) :
    (squareToTriangle (cubeTriangle0 z)).val 1 = 0 := by
  have hs : z.val 0 + z.val 1 + z.val 2 = 1 := (Fin.sum_univ_three z.val).symm.trans z.property.2
  change max (z.val 2 - (1 - z.val 0)) 0 = 0
  apply max_eq_right
  linarith [z.property.1 1]

theorem squareToTriangle_boundary (z : Fin 2 → I) (hz : z ∈ Cube.boundary (Fin 2)) :
    ∃ i : Fin 3, (squareToTriangle z).val i = 0 := by
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  · rcases hi with hi | hi
    · refine ⟨2, ?_⟩
      change z 0 = 0 at hi
      change min _ _ = 0
      rw [hi]
      exact min_eq_left (z 1).property.1
    · refine ⟨0, ?_⟩
      simp_all [squareToTriangle]
  · rcases hi with hi | hi
    · refine ⟨2, ?_⟩
      change z 1 = 0 at hi
      change min _ _ = 0
      rw [hi]
      exact min_eq_right (z 0).property.1
    · refine ⟨1, ?_⟩
      change z 1 = 1 at hi
      change max _ 0 = 0
      rw [hi]
      exact max_eq_right (sub_nonpos.mpr (z 0).property.2)

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {n : ℕ}

theorem simplex_face_coordinate_zero (i : Fin (n + 2)) (z : Domain n) :
    (stdSimplex.map (SimplexCategory.δ i) z).val i = 0 := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove z.val) i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp

/-- Simultaneously extend prescribed compatible homotopies on all faces of a simplex: glue them with
the initial map over the bottom and the sides of the prism, and retract the prism onto these. -/
theorem simplex_face_homotopy_extension (f : C(Domain (n + 1), X))
    (H : Fin (n + 2) → C(I × Domain n, X))
    (hH : ∀ (i j : Fin (n + 2)) (t : I) (z w : Domain n),
      stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w →
        H i (t, z) = H j (t, w))
    (h0 : ∀ (i : Fin (n + 2)) (z : Domain n), H i (0, z) = face i f z) :
    ∃ g : C(Domain (n + 1), X), ∃ F : f.Homotopy g,
      ∀ (i : Fin (n + 2)) (t : I) (z : Domain n),
        F (t, stdSimplex.map (SimplexCategory.δ i) z) = H i (t, z) := by
  let q₀ : Domain (n + 1) ⊕ (Σ _ : Fin (n + 2), I × Domain n) → I × Domain (n + 1) :=
    Sum.elim (fun z => (0, z)) fun w => (w.2.1, stdSimplex.map (SimplexCategory.δ w.1) w.2.2)
  have hi (i : Fin (n + 2)) : Continuous fun w : I × Domain n =>
      (w.1, stdSimplex.map (SimplexCategory.δ i) w.2) :=
    continuous_fst.prodMk ((stdSimplex.continuous_map _).comp continuous_snd)
  have hc : Continuous q₀ := (Continuous.prodMk_right 0).sumElim (continuous_sigma hi)
  have hm a : q₀ a ∈ simplexPrismSide (n + 1) := by
    obtain z | w := a
    exacts [.inl rfl, .inr ⟨w.1, simplex_face_coordinate_zero w.1 w.2.2⟩]
  let q : C(Domain (n + 1) ⊕ (Σ _ : Fin (n + 2), I × Domain n), simplexPrismSide (n + 1)) :=
    ⟨fun a => ⟨q₀ a, hm a⟩, hc.subtype_mk hm⟩
  have hq : Function.Surjective q := by
    rintro ⟨⟨t, z⟩, h | ⟨i, hi⟩⟩
    · exact ⟨.inl z, Subtype.ext (Prod.ext h.symm rfl)⟩
    · obtain ⟨w, rfl⟩ := domain_zero_coordinate_face z i hi
      exact ⟨.inr ⟨i, t, w⟩, rfl⟩
  let G : C(Domain (n + 1) ⊕ (Σ _ : Fin (n + 2), I × Domain n), X) :=
    ⟨Sum.elim f fun w => H w.1 w.2, f.continuous.sumElim (continuous_sigma fun i => (H i).continuous)⟩
  have hG a b (h : q a = q b) : G a = G b := by
    have h1 := congrArg (fun x => x.1.1) h
    have h2 := congrArg (fun x => x.1.2) h
    obtain z | ⟨i, t, z⟩ := a <;> obtain w | ⟨j, s, w⟩ := b
    · exact congrArg f h2
    · obtain rfl : 0 = s := h1
      exact (congrArg f h2).trans (h0 j w).symm
    · obtain rfl : t = 0 := h1
      exact (h0 i z).trans (congrArg f h2)
    · obtain rfl : t = s := h1
      exact hH i j t z w h2
  let Q := Topology.IsQuotientMap.of_surjective_continuous hq q.continuous
  let K : C(I × Domain (n + 1), X) := (Q.lift G hG).comp (simplexPrismRetraction (n + 1))
  have hK a : K (q a).1 = G a := (congrArg (Q.lift G hG) (Subtype.ext
    (simplexPrismRetraction_fixes _ (q a).2))).trans (DFunLike.congr_fun (Q.lift_comp G hG) a)
  exact ⟨K.comp (.prodMk (.const _ 1) (.id _)), ⟨K, fun z => hK (.inl z), fun _ => rfl⟩,
    fun i t z => hK (.inr ⟨i, t, z⟩)⟩

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X]

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- Choose paths to the basepoint, choosing the constant path at the basepoint. -/
def stationaryPath (x a : X) : Path a x := by
  classical
  exact if h : a = x then h.symm ▸ Path.refl x else PathConnectedSpace.somePath a x

@[simp] theorem stationaryPath_self (x : X) : stationaryPath x x = Path.refl x := by
  simp [stationaryPath]

def stationaryVertexPath (x a : X) : Path a x :=
  (stationaryPath x a).trans (Path.refl x)

@[simp] theorem stationaryVertexPath_self (x : X) (t : I) :
    stationaryVertexPath x x t = x := by
  simp [stationaryVertexPath]

def stationaryVertexHomotopy (x : X) (tau : Simplex X 0) :
    tau.Homotopy (ContinuousMap.const (Domain 0) x) where
  toFun w := stationaryPath x (tau (stdSimplex.vertex 0)) w.1
  continuous_toFun := (stationaryPath _ _).continuous.comp continuous_fst
  map_zero_left z := by
    rw [Path.source]
    apply congrArg tau
    apply Subtype.ext
    funext i
    simpa [show i = 0 by omega] using z.property.2.symm
  map_one_left _ := Path.target _

theorem stationaryVertexHomotopy_apply (x : X) (tau : Simplex X 0) (t : I) (z : Domain 0) :
    stationaryVertexHomotopy x tau (t, z) = stationaryPath x (tau z) t := by
  have hz : stdSimplex.vertex 0 = z :=
    by
      apply Subtype.ext
      funext i
      simpa [show i = 0 by omega] using z.property.2.symm
  aesop

/-- Coherent edge contractions can be chosen stationary on the constant edge. -/
theorem stationaryEdgeHomotopy_exists (x : X) (tau : Simplex X 1) :
    ∃ F : tau.Homotopy (ContinuousMap.const (Domain 1) x),
      (∀ (t : I) (z : Domain 1), z ∈ simplexBoundary 1 →
        F (t, z) = stationaryVertexPath x (tau z) t) ∧
      (tau = ContinuousMap.const (Domain 1) x → ∀ (t : I) (z : Domain 1), F (t, z) = x) := by
  classical
  by_cases htau : tau = ContinuousMap.const (Domain 1) x
  · subst tau
    refine ⟨ContinuousMap.Homotopy.refl _, ?_, ?_⟩
    · intro t z _
      exact (stationaryVertexPath_self x t).symm
    · intro _ t z
      rfl
  obtain ⟨g, F, hF⟩ := (by
    obtain ⟨g, F, hF⟩ := simplex_face_homotopy_extension tau
      (fun i => (stationaryVertexHomotopy x (face i tau)).toContinuousMap)
      (by
        intro i j t z w h
        simp  [stationaryVertexHomotopy_apply]
        exact congrArg (fun a  => stationaryPath x a t) (congrArg tau h))
      (fun i z => (stationaryVertexHomotopy x (face i tau)).apply_zero z)
    refine ⟨g, F, ?_⟩
    rintro t z ⟨i, hi⟩
    obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
    rw [← hw, hF]
    exact stationaryVertexHomotopy_apply x _ t w : ∃ g : Simplex X 1, ∃ F : tau.Homotopy g,
      ∀ (t : I) (z : Domain 1), z ∈ simplexBoundary 1 →
        F (t, z) = stationaryPath x (tau z) t)
  have hg (i : Fin 2) : g (stdSimplex.vertex i) = x := by
    have h := hF 1 (stdSimplex.vertex i) (by
      fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩)
    rw [F.apply_one, Path.target] at h
    exact h
  obtain ⟨G⟩ := (by
    let p : Path x x := {
      toFun := fun t => g _
      continuous_toFun := g.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
      source' := (congrArg g (stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr
        stdSimplexHomeomorphUnitInterval_zero.symm)).trans (hg 0)
      target' := (congrArg g (stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr
        stdSimplexHomeomorphUnitInterval_one.symm)).trans (hg 1) }
    obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl x)
    refine ⟨{
      toFun := fun w => G (w.1, stdSimplexHomeomorphUnitInterval w.2)
      continuous_toFun := G.continuous.comp (continuous_fst.prodMk
        (stdSimplexHomeomorphUnitInterval.continuous.comp continuous_snd))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · aesop
    · simp
    · intro t z hz
      rcases (by
        have hs : z.val 0 + z.val 1 = 1 := (Fin.sum_univ_two z.val).symm.trans z.property.2
        obtain ⟨i, hi⟩ := hz
        fin_cases i
        · right
          aesop
        · left
          exact Subtype.ext hi : stdSimplexHomeomorphUnitInterval z = 0 ∨ stdSimplexHomeomorphUnitInterval z = 1) with he | he
      · have hv  := stdSimplexHomeomorphUnitInterval.injective
          (he.trans stdSimplexHomeomorphUnitInterval_zero.symm)
        simp_all
      · have hv  := stdSimplexHomeomorphUnitInterval.injective
          (he.trans stdSimplexHomeomorphUnitInterval_one.symm)
        simp_all : Nonempty (ContinuousMap.HomotopyRel g (ContinuousMap.const (Domain 1) x) (simplexBoundary 1)))
  refine ⟨F.trans G.toHomotopy, ?_, ?_⟩
  · intro t z hz
    rw [ContinuousMap.Homotopy.trans_apply, stationaryVertexPath, Path.trans_apply]
    split_ifs
    · exact hF _ z hz
    · exact G.eq_snd _ hz
  · exact fun h => (htau h).elim

def stationaryEdgeHomotopy (x : X) (tau : Simplex X 1) :
    tau.Homotopy (ContinuousMap.const (Domain 1) x) :=
  (stationaryEdgeHomotopy_exists x tau).choose

theorem stationaryEdgeHomotopy_boundary (x : X) (tau : Simplex X 1) (t : I)
    (z : Domain 1) (hz : z ∈ simplexBoundary 1) :
    stationaryEdgeHomotopy x tau (t, z) = stationaryVertexPath x (tau z) t :=
  (stationaryEdgeHomotopy_exists x tau).choose_spec.1 t z hz

@[simp] theorem stationaryEdgeHomotopy_constant (x : X) (t : I) (z : Domain 1) :
    stationaryEdgeHomotopy x (ContinuousMap.const (Domain 1) x) (t, z) = x :=
  (stationaryEdgeHomotopy_exists x _).choose_spec.2 rfl t z

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {n : ℕ}

theorem simplex_face_coordinate_succAbove (i : Fin (n + 2)) (z : Domain n) (j : Fin (n + 1)) :
    (stdSimplex.map (SimplexCategory.δ i) z).val (i.succAbove j) = z.val j := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove z.val) _ = z.val j
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter]

theorem simplex_face_injective (i : Fin (n + 2)) :
    Function.Injective (stdSimplex.map (SimplexCategory.δ i) : Domain n → Domain (n + 1)) := by
  intro z w h
  apply Subtype.ext
  funext j
  have he := congrArg (fun v  => v.val (i.succAbove j)) h
  grind [simplex_face_coordinate_succAbove]

/-- A point common to two different faces is on the boundary of each face. -/
theorem simplex_face_intersection_boundary (i j : Fin (n + 2)) (hij : i ≠ j)
    (z w : Domain n)
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    z ∈ simplexBoundary n ∧ w ∈ simplexBoundary n := by
  have one i j (hij : i ≠ j) z w
      (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
      z ∈ simplexBoundary n := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    refine ⟨k, ?_⟩
    rw [← simplex_face_coordinate_succAbove i z k, hk, h]
    exact simplex_face_coordinate_zero j w
  grind

/-- The two orders of inserting the missing coordinates give the same face. -/
theorem simplex_double_face_swap (i : Fin (n + 3)) (k : Fin (n + 2)) (q : Domain n) :
    stdSimplex.map (SimplexCategory.δ i) (stdSimplex.map (SimplexCategory.δ k) q) =
      stdSimplex.map (SimplexCategory.δ (i.succAbove k))
        (stdSimplex.map (SimplexCategory.δ (k.predAbove i)) q) := by
  change stdSimplex.map i.succAbove (stdSimplex.map k.succAbove q) =
    stdSimplex.map (i.succAbove k).succAbove (stdSimplex.map (k.predAbove i).succAbove q)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  have he : i.succAbove ∘ k.succAbove =
      (i.succAbove k).succAbove ∘ (k.predAbove i).succAbove := by
    funext a
    exact (Fin.succAbove_succAbove_succAbove_predAbove i k a).symm
  grind

/-- A point in two different faces comes from one common codimension-two face,
with a single parameter in the lower-dimensional simplex. -/
theorem simplex_face_intersection_factor (i j : Fin (n + 3)) (hij : i ≠ j)
    (z w : Domain (n + 1))
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    ∃ (k l : Fin (n + 2)) (q : Domain n),
      z = stdSimplex.map (SimplexCategory.δ k) q ∧
      w = stdSimplex.map (SimplexCategory.δ l) q ∧
      ∀ a : Domain n,
        stdSimplex.map (SimplexCategory.δ i) (stdSimplex.map (SimplexCategory.δ k) a) =
          stdSimplex.map (SimplexCategory.δ j) (stdSimplex.map (SimplexCategory.δ l) a) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨q, hq⟩ := domain_zero_coordinate_face z k (by
    rw [← simplex_face_coordinate_succAbove i z k, hk, h]
    exact simplex_face_coordinate_zero j w)
  have he a := simplex_double_face_swap i k a
  rw [hk] at he
  refine ⟨k, k.predAbove i, q, hq.symm, ?_, he⟩
  apply simplex_face_injective j
  grind

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval
section
variable {X : Type} [TopologicalSpace X]

def simplexHomotopyPrism {n : ℕ} {f g : Simplex X n} (H : f.Homotopy g) :
    Chain X (n + 1) :=
  SingularPrism.prism H n (Finsupp.single (ContinuousMap.id (Domain n)) 1)

def homotopyFamilyPrism (n : ℕ) (g : Simplex X n → Simplex X n)
    (H : ∀ tau : Simplex X n, tau.Homotopy (g tau)) : Chain X n →ₗ[ℤ] Chain X (n + 1) :=
  Finsupp.linearCombination ℤ (fun tau => simplexHomotopyPrism (H tau))

theorem homotopyFamilyPrism_single (n : ℕ) (g : Simplex X n → Simplex X n)
    (H : ∀ tau : Simplex X n, tau.Homotopy (g tau)) (tau : Simplex X n) (r : ℤ) :
    homotopyFamilyPrism n g H (Finsupp.single tau r) = r • simplexHomotopyPrism (H tau) :=
  Finsupp.linearCombination_single ℤ r tau

def simplexFamilyMap (n : ℕ) (g : Simplex X n → Simplex X n) :
    Chain X n →ₗ[ℤ] Chain X n := Finsupp.lmapDomain ℤ ℤ g

theorem simplexFamilyMap_single (n : ℕ) (g : Simplex X n → Simplex X n)
    (tau : Simplex X n) (r : ℤ) : simplexFamilyMap n g (Finsupp.single tau r) =
      Finsupp.single (g tau) r := Finsupp.mapDomain_single

variable (n : ℕ) (lo : Simplex X n → Simplex X n)
  (hi : Simplex X (n + 1) → Simplex X (n + 1))
  (L : ∀ tau : Simplex X n, tau.Homotopy (lo tau))
  (H : ∀ tau : Simplex X (n + 1), tau.Homotopy (hi tau))
  (compat : ∀ (tau : Simplex X (n + 1)) (i : Fin (n + 2)) (t : I) (z : Domain n),
    H tau (t, stdSimplex.map (SimplexCategory.δ i) z) = L (face i tau) (t, z))

include compat

theorem coherentPrism_boundary_single (tau : Simplex X (n + 1)) :
    SingularPrism.prism (H tau) n
      (boundary n (Finsupp.single (ContinuousMap.id (Domain (n + 1))) 1)) =
        homotopyFamilyPrism n lo L (boundary n (Finsupp.single tau 1)) := by
  simp only [boundary_single, map_sum, map_zsmul, homotopyFamilyPrism_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg _
  exact SingularPrism.prism_single_congr _ _
    _ _
    (compat tau i) 1

/-- The prism formula remains valid when each singular simplex has its own
homotopy, provided those homotopies agree on every face. -/
theorem coherentPrism_identity (c : Chain X (n + 1)) :
    boundary (n + 1) (homotopyFamilyPrism (n + 1) hi H c) +
      homotopyFamilyPrism n lo L (boundary n c) = simplexFamilyMap (n + 1) hi c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp  
    linear_combination (norm := abel) ha + hb
  | single tau r =>
    rw [(by simp : Finsupp.single tau r = r • Finsupp.single tau 1)]
    simpa only [map_smul, homotopyFamilyPrism_single, one_smul, simplexFamilyMap_single,
      smul_add, smul_sub] using
      congrArg (fun b  => r • b) (by
        have he := SingularPrism.prism_identity_succ (H tau) n
          (Finsupp.single (ContinuousMap.id _) 1)
        rw [coherentPrism_boundary_single n lo hi L H compat] at he
        simpa [simplexHomotopyPrism, simplexMap] using he : boundary (n + 1) (simplexHomotopyPrism (H tau)) +
      homotopyFamilyPrism n lo L (boundary n (Finsupp.single tau 1)) =
        Finsupp.single (hi tau) 1 - Finsupp.single tau 1)

theorem coherentPrism_cycle_difference_bounds (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    simplexFamilyMap (n + 1) hi c - c ∈ LinearMap.range (boundary (n + 1)) := by
  refine ⟨homotopyFamilyPrism _ hi H c, ?_⟩
  simpa  [hc] using coherentPrism_identity n lo hi L H compat c

theorem coherentPrism_preserves_cycles (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    boundary n (simplexFamilyMap (n + 1) hi c) = 0 := by
  obtain ⟨b, hb⟩ := coherentPrism_cycle_difference_bounds n lo hi L H compat c hc
  have he := boundary_boundary n b
  simp_all

end
open scoped Topology
section
variable {X : Type u} [TopologicalSpace X] {n : ℕ}

variable (lo : Simplex X n → Simplex X n)
  (hi : Simplex X (n + 1) → Simplex X (n + 1))
  (L : ∀ tau : Simplex X n, tau.Homotopy (lo tau))
  (H : ∀ tau : Simplex X (n + 1), tau.Homotopy (hi tau))
  (compat : ∀ (tau : Simplex X (n + 1)) (i : Fin (n + 2)) (t : I) (z : Domain n),
    H tau (t, stdSimplex.map (SimplexCategory.δ i) z) = L (face i tau) (t, z))

include compat

/-- Facewise homotopies that agree with one fixed lower-dimensional family
agree on all intersections, including higher-codimension intersections. -/
theorem compatibleFaceHomotopies_coherent (tau : Simplex X (n + 2))
    (i j : Fin (n + 3)) (t : I) (z w : Domain (n + 1))
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    H (face i tau) (t, z) = H (face j tau) (t, w) := by
  by_cases hij : i = j
  · subst j
    rw [simplex_face_injective i h]
  · obtain ⟨k, l, q, hz, hw, he⟩ := simplex_face_intersection_factor i j hij z w h
    have hf : face k (face i tau) = face l (face j tau) := by
      ext a
      simp  [face_apply, he a]
    grind

/-- A coherent family through dimension `n+1` extends over every simplex of
dimension `n+2`, while preserving the chosen homotopies on its faces exactly. -/
theorem compatibleSimplexHomotopyExtension_exists (tau : Simplex X (n + 2)) :
    ∃ g : Simplex X (n + 2), ∃ F : tau.Homotopy g,
      ∀ (i : Fin (n + 3)) (t : I) (z : Domain (n + 1)),
        F (t, stdSimplex.map (SimplexCategory.δ i) z) = H (face i tau) (t, z) :=
  simplex_face_homotopy_extension tau _
    (compatibleFaceHomotopies_coherent lo hi L H compat tau)
    (fun i z => (H _).apply_zero z)

end
end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
variable {X : Type u} [TopologicalSpace X]

/-- Exactness in a contractible subspace gives a filling that stays in it. -/
theorem contractible_supported_cycle_bounds (A : Set X) [ContractibleSpace A]
    (n : ℕ) (c : Chain X (n + 1)) (hc : c ∈ subChains A (n + 1))
    (hz : boundary n c = 0) :
    ∃ b : Chain X (n + 2), b ∈ subChains A (n + 2) ∧ boundary (n + 1) b = c := by
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨b, hb⟩ := contractible_cycle_bounds n a (by
    apply map_inclusion_injective A n
    rw [map_boundary, hz, map_zero])
  refine ⟨_, ⟨b, rfl⟩, ?_⟩
  rw [← map_boundary, hb]

/-- The same support control holds in augmented degree zero. -/
theorem connected_supported_zero_bounds (A : Set X) [PathConnectedSpace A]
    (c : Chain X 0) (hc : c ∈ subChains A 0) (hz : augmentation c = 0) :
    ∃ b : Chain X 1, b ∈ subChains A 1 ∧ boundary 0 b = c := by
  obtain ⟨a, rfl⟩ := hc
  have ha : a ∈ LinearMap.ker augmentation := by
    simpa  [augmentation_map] using hz
  rw [(by
    apply le_antisymm
    · intro c hc
      let root  := Classical.arbitrary ↑A
      refine ⟨pathCone root c, ?_⟩
      rw [boundary_pathCone, hc, zero_smul, sub_zero]
    · rintro c ⟨d, rfl⟩
      exact augmentation_boundary d : LinearMap.ker (augmentation (X := ↑A)) = LinearMap.range (boundary 0))] at ha
  obtain ⟨b, hb⟩ := ha
  refine ⟨_, ⟨b, rfl⟩, ?_⟩
  rw [← map_boundary, hb]

end FiniteChains.TopologicalSingular
section
open scoped ContinuousMap

namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology

/-- Removing the universe lift from singular simplices is a simplicial
isomorphism, not merely a degreewise bijection. -/
def simplicesMathlibIso (X : TopCat.{0}) :
    simplices X ≅ TopCat.toSSet.obj X :=
  NatIso.ofComponents (fun n => (((simplexCoordinates n.unop.len).symm.arrowCongr (Homeomorph.refl X)).toEquiv.trans
      (TopCat.toSSetObjEquiv X n).symm).toIso) (by
    intro n m a
    ext σ
    change Simplex X n.unop.len at σ
    apply (TopCat.toSSetObjEquiv X m).injective
    ext z
    exact congrArg σ (simplexCoordinates_map a.unop z).symm)

/-- The explicit integral chains agree with Mathlib's free singular chains. -/
def freeComplexMathlibIso (X : TopCat.{0}) :
    complex X ≅ AlternatingFaceMapComplex.obj (TopCat.toSSet.obj X ⋙ ModuleCat.free ℤ) :=
  (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).mapIso
    (Functor.isoWhiskerRight (simplicesMathlibIso X) (ModuleCat.free ℤ))

theorem freeComplexMathlibIso_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    chainMap f.hom ≫ (freeComplexMathlibIso Y).hom =
      (freeComplexMathlibIso X).hom ≫ AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro σ r
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ _)
  aesop

/-- The actual explicit singular chain complex computes the coefficients and
singular-homology functor occurring in `Whitehead.Acyclic`. -/
def complexMathlibIso (X : TopCat.{0}) :
    complex X ≅ ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj X :=
  freeComplexMathlibIso X ≪≫ FiniteChains.freeSingularChainComplexIso X

theorem complexMathlibIso_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    chainMap f.hom ≫ (complexMathlibIso Y).hom =
      (complexMathlibIso X).hom ≫ ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map f := by
  dsimp  [complexMathlibIso]
  rw [← Category.assoc, freeComplexMathlibIso_natural, Category.assoc,
    FiniteChains.freeSingularChainComplexIso_natural, Category.assoc]

def homologyMathlibIso (X : TopCat.{0}) (n : ℕ) :
    (complex X).homology n ≅ ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj X :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (complexMathlibIso X)

/-- Homotopy equivalent spaces have isomorphic actual integral singular homology. -/
def mathlibHomologyIsoOfHomotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y) :=
  (homologyMathlibIso (TopCat.of X) n).symm ≪≫ homologyIsoOfHomotopyEquiv e n ≪≫
    homologyMathlibIso (TopCat.of Y) n

end FiniteChains.TopologicalSingular

namespace Whitehead
open CategoryTheory

/-- Acyclicity in the original statement is invariant under homotopy equivalence. -/
theorem acyclic_iff_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : Acyclic X ↔ Acyclic Y := by
  constructor
  · intro h n hn
    exact (h n hn).of_iso
      (FiniteChains.TopologicalSingular.mathlibHomologyIsoOfHomotopyEquiv e n).symm
  · intro h n hn
    exact (h n hn).of_iso
      (FiniteChains.TopologicalSingular.mathlibHomologyIsoOfHomotopyEquiv e n)

end Whitehead

end
section
namespace FiniteChains.SingularPrism
open TopologicalSingular
open scoped unitInterval
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)

theorem prism_one_single_eq_zero_of_constant (tau : Simplex X 1) (r : ℤ) (y : Y)
    (h : ∀ t : I, ∀ z, H (t, tau z) = y) : prism H 1 (Finsupp.single tau r) = 0 := by
  have hs i : simplex H tau i = ContinuousMap.const _ y := by
    ext z
    exact h _ _
  simp_all [prism]

theorem prism_one_eq_zero_of_constant_on (A : Set X) (y : Y)
    (hH : ∀ t : I, ∀ a ∈ A, H (t, a) = y) {c : Chain X 1} (hc : c ∈ subChains A 1) :
    prism H 1 c = 0 := by
  obtain ⟨b, rfl⟩ := hc
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b c hb hc => grind
  | single tau r =>
    rw [TopologicalSingular.map_single]
    exact prism_one_single_eq_zero_of_constant H _ r y (fun t z => hH t _ (tau z).property)

end FiniteChains.SingularPrism

namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X] {x : X}

/-- An actual homotopy relative to the square boundary gives an explicit
singular three-chain between the associated two-cycles. -/
theorem squareCycle_homotopic_difference_bounds {p q : GenLoop (Fin 2) X x}
    (h : GenLoop.Homotopic p q) :
    squareCycle q - squareCycle p ∈ LinearMap.range (boundary 2) := by
  obtain ⟨H⟩ := h
  refine ⟨SingularPrism.prism H.toHomotopy 2 squareFundamentalChain, ?_⟩
  have he := SingularPrism.prism_identity_succ H.toHomotopy 1 squareFundamentalChain
  rw [(SingularPrism.prism_one_eq_zero_of_constant_on H.toHomotopy
    _ x
    (fun t a ha => (H.eq_fst t ha).trans (GenLoop.boundary p a ha))
    (by
      rw [squareFundamentalChain_boundary]
      apply Submodule.sub_mem
      · apply Submodule.sub_mem
        · apply Submodule.add_mem
          · exact single_mem_subChains _ 1 _ 1 (cubeEdge_boundary 0 1 (Or.inr rfl))
          · exact single_mem_subChains _ 1 _ 1 (cubeEdge_boundary 1 0 (Or.inl rfl))
        · exact single_mem_subChains _ 1 _ 1 (cubeEdge_boundary 1 1 (Or.inr rfl))
      · exact single_mem_subChains _ 1 _ 1 (cubeEdge_boundary 0 0 (Or.inl rfl)))), add_zero] at he
  exact he

theorem squareCycle_map {Y : Type} [TopologicalSpace Y] {X : Type} [TopologicalSpace X]
    (f : C(X, Y)) {x : X} (p : GenLoop (Fin 2) X x) :
    squareCycle (Whitehead.mapSquare f p) = map f 2 (squareCycle p) := by
  change map (f.comp p.val) 2 squareFundamentalChain = _
  rw [map_comp]
  rfl

end FiniteChains.TopologicalSingular

end
namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homology class obtained from an actual based square. The relative
homotopy proof supplies the required three-dimensional singular filling. -/
def pi2CycleClass (x : X) : HomotopyGroup (Fin 2) X x → (complex X).homology 2 :=
  Quotient.lift (fun p => singularCycleClass 1 (squareCycle p) (squareCycle_boundary p))
    (fun _ _ h => (singularCycleClass_eq_iff 1 _ _ _ _).mpr
      (squareCycle_homotopic_difference_bounds h.symm))

theorem pi2CycleClass_mk (x : X) (p : GenLoop (Fin 2) X x) :
    pi2CycleClass x (Quotient.mk _ p) = singularCycleClass 1 (squareCycle p) (squareCycle_boundary p) := rfl

theorem pi2CycleClass_one (x : X) : pi2CycleClass x 1 = 0 := by
  change singularCycleClass 1 (squareCycle (GenLoop.const )) (squareCycle_boundary _) = 0
  simp  [(by
    rw [squareCycle, squareFundamentalChain, map_sub, map_single, map_single]
    exact sub_self _ : squareCycle (GenLoop.const (N := Fin 2) (x := x)) = 0), singularCycleClass_zero]

theorem pi2CycleClass_natural (f : C(X, Y)) (x : X) (z : HomotopyGroup (Fin 2) X x) :
    (HomologicalComplex.homologyMap (chainMap f) 2) (pi2CycleClass x z) =
      pi2CycleClass (f x) (Whitehead.pi2Map f x z) := by
  induction z using Quotient.inductionOn with
  | h p =>
    change (HomologicalComplex.homologyMap (chainMap f) 2)
      (singularCycleClass 1 _ (squareCycle_boundary p)) = singularCycleClass 1
        _ (squareCycle_boundary _)
    simpa  [squareCycle_map] using
      (singularCycleClass_natural f 1 _ _)

/-- The canonical degree-two Hurewicz function lands in the exact integral
singular homology functor used by Whitehead's statement. Additivity and the
simply-connected isomorphism theorem are separate obligations. -/
def singularHurewicz2 (x : X) : HomotopyGroup (Fin 2) X x →
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  fun z => (homologyMathlibIso (TopCat.of X) 2).hom (pi2CycleClass x z)

theorem singularHurewicz2_one (x : X) : singularHurewicz2 x 1 = 0 := by
  simp [singularHurewicz2, pi2CycleClass_one]

theorem singularHurewicz2_natural (f : C(X, Y)) (x : X) (z : HomotopyGroup (Fin 2) X x) :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (singularHurewicz2 x z)) =
        singularHurewicz2 (f x) (Whitehead.pi2Map f x z) := by
  have he := congrArg (fun g => g (pi2CycleClass x z))
    (by
      change (HomologicalComplex.homologyFunctor _ _ 2).map _ ≫
          (HomologicalComplex.homologyFunctor _ _ 2).map _ =
        (HomologicalComplex.homologyFunctor _ _ 2).map _ ≫
          (HomologicalComplex.homologyFunctor _ _ 2).map _
      grind [complexMathlibIso_natural] : HomologicalComplex.homologyMap (chainMap (TopCat.ofHom f).hom) 2 ≫ (homologyMathlibIso ↧Y 2).hom =
      (homologyMathlibIso ↧X 2).hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f))
  simp_all [pi2CycleClass_natural, singularHurewicz2]

theorem singularHurewicz2_pushdown_zero_of_killsPi2 (f : C(X, Y)) (hf : Whitehead.KillsPi2 f)
    (x : X) (z : HomotopyGroup (Fin 2) X x) :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (singularHurewicz2 x z)) = 0 := by
  rw [singularHurewicz2_natural, (Whitehead.killsPi2_iff f).mp hf x z, singularHurewicz2_one]

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
def squareHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩

def leftRectangle (a : I) : C((Fin 2 → I), Fin 2 → I) where
  toFun z := ![a * z 0, z 1]
  continuous_toFun := by
    all_goals fun_prop

def rightRectangle (a : I) : C((Fin 2 → I), Fin 2 → I) where
  toFun z := ![unitInterval.symm (unitInterval.symm a * unitInterval.symm (z 0)), z 1]
  continuous_toFun := by
    all_goals fun_prop

def leftRectangleSweep : ContinuousMap.Homotopy (leftRectangle 0) (leftRectangle squareHalf) where
  toFun w := leftRectangle (w.1 * squareHalf) w.2
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_fst.subtype_val.mul continuous_const).mul
        (((continuous_apply 0).comp continuous_snd).subtype_val)).subtype_mk _
    · change Continuous (fun w : I × (Fin 2 → I) => w.2 1)
      fun_prop
  map_zero_left z := by simp
  map_one_left z := by simp

def rightRectangleSweep : ContinuousMap.Homotopy (rightRectangle 0) (rightRectangle squareHalf) where
  toFun w := rightRectangle (w.1 * squareHalf) w.2
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact unitInterval.continuous_symm.comp
        (((unitInterval.continuous_symm.comp
          ((continuous_fst.subtype_val.mul continuous_const).subtype_mk _)).subtype_val.mul
            ((unitInterval.continuous_symm.comp
              ((continuous_apply 0).comp continuous_snd)).subtype_val)).subtype_mk _)
    · change Continuous (fun w : I × (Fin 2 → I) => w.2 1)
      fun_prop
  map_zero_left z := by simp
  map_one_left z := by simp

theorem rectangle_common_edge (a : I) (z : Domain 1) :
    leftRectangle a (cubeEdge 0 1 z) = rightRectangle a (cubeEdge 0 0 z) := by
  simp [leftRectangle, rightRectangle, cubeEdge, Whitehead.squareEdge]

theorem leftRectangle_horizontal_boundary (a v : I) (hv : v = 0 ∨ v = 1) (z : Domain 1) :
    leftRectangle a (cubeEdge 1 v z) ∈ Cube.boundary (Fin 2) := by
  refine ⟨1, ?_⟩
  aesop

theorem rightRectangle_horizontal_boundary (a v : I) (hv : v = 0 ∨ v = 1) (z : Domain 1) :
    rightRectangle a (cubeEdge 1 v z) ∈ Cube.boundary (Fin 2) := by
  refine ⟨1, ?_⟩
  aesop

variable {X : Type} [TopologicalSpace X] {x : X}

def leftSquareSweep (p : GenLoop (Fin 2) X x) :
    ContinuousMap.Homotopy (p.val.comp (leftRectangle 0)) (p.val.comp (leftRectangle squareHalf)) :=
  (ContinuousMap.Homotopy.refl p.val).comp leftRectangleSweep

def rightSquareSweep (p : GenLoop (Fin 2) X x) :
    ContinuousMap.Homotopy (p.val.comp (rightRectangle 0)) (p.val.comp (rightRectangle squareHalf)) :=
  (ContinuousMap.Homotopy.refl p.val).comp rightRectangleSweep

theorem squareSweep_common_prism (p : GenLoop (Fin 2) X x) :
    SingularPrism.prism (leftSquareSweep p) 1 (Finsupp.single (cubeEdge 0 1) 1) =
      SingularPrism.prism (rightSquareSweep p) 1 (Finsupp.single (cubeEdge 0 0) 1) := by
  rw [SingularPrism.prism_single, SingularPrism.prism_single]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  ext z
  exact congrArg p (rectangle_common_edge _ _)

theorem squareSweep_left_start (p : GenLoop (Fin 2) X x) :
    map (p.val.comp (leftRectangle 0)) 2 squareFundamentalChain = 0 := by
  rw [(by
    ext z
    exact GenLoop.boundary p _ ⟨0, Or.inl (by simp [leftRectangle])⟩ : p.val.comp _ = ContinuousMap.const _ x), squareFundamentalChain, map_sub, map_single, map_single]
  exact sub_self _

/-- Splitting the parameter square into two rectangles changes its pushed
fundamental chain by an explicit singular boundary. -/
theorem squareCycle_rectangle_sum_difference_bounds (p : GenLoop (Fin 2) X x) :
    map (p.val.comp (leftRectangle squareHalf)) 2 squareFundamentalChain +
      map (p.val.comp (rightRectangle squareHalf)) 2 squareFundamentalChain - squareCycle p ∈
        LinearMap.range (boundary 2) := by
  refine ⟨SingularPrism.prism (leftSquareSweep p) 2 squareFundamentalChain +
    SingularPrism.prism (rightSquareSweep p) 2 squareFundamentalChain, ?_⟩
  have hl := SingularPrism.prism_identity_succ (leftSquareSweep p) 1 squareFundamentalChain
  have hr := SingularPrism.prism_identity_succ (rightSquareSweep p) 1 squareFundamentalChain
  rw [squareSweep_left_start, sub_zero] at hl
  conv_rhs at hr => rw [(by
    apply ContinuousMap.ext
    intro z
    funext i
    fin_cases i <;> simp [rightRectangle] : rightRectangle 0 = ContinuousMap.id (Fin 2 → I)), ContinuousMap.comp_id]
  rw [map_add]
  change _ = _ - map p.val 2 squareFundamentalChain
  linear_combination (norm := abel) hl + hr - ((by
    have hlh v hv :
        SingularPrism.prism (leftSquareSweep p) 1 _ = 0 :=
      SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
        (fun t z => GenLoop.boundary p _ (leftRectangle_horizontal_boundary _ v hv z))
    have hrh v hv :
        SingularPrism.prism (rightSquareSweep p) 1 _ = 0 :=
      SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
        (fun t z => GenLoop.boundary p _ (rightRectangle_horizontal_boundary _ v hv z))
    simp  [squareFundamentalChain_boundary, hlh 0 _, hlh 1 _, hrh 0 _, hrh 1 _, (SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
        (fun t z => GenLoop.boundary p _ (⟨0, Or.inl (by simp [leftRectangle, cubeEdge, Whitehead.squareEdge])⟩ : leftRectangle ((t, (cubeEdge 0 0) z).1 * squareHalf) (cubeEdge 0 0 z) ∈ Cube.boundary (Fin 2))) : SingularPrism.prism (leftSquareSweep p) 1 _ = 0), (SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
        (fun t z => GenLoop.boundary p _ (⟨0, Or.inr (by simp [rightRectangle, cubeEdge, Whitehead.squareEdge])⟩ : rightRectangle ((t, (cubeEdge 0 1) z).1 * squareHalf) (cubeEdge 0 1 z) ∈ Cube.boundary (Fin 2))) : SingularPrism.prism (rightSquareSweep p) 1 _ = 0)]
    rw [squareSweep_common_prism]
    abel : SingularPrism.prism (leftSquareSweep p) 1 (boundary 1 squareFundamentalChain) +
      SingularPrism.prism (rightSquareSweep p) 1 (boundary 1 squareFundamentalChain) = 0))

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {x : X}

theorem transAt_leftRectangle (p q : GenLoop (Fin 2) X x) :
    (GenLoop.transAt 0 p q).val.comp (leftRectangle squareHalf) = p.val := by
  ext z
  change (if (_ : ℝ) ≤ 1 / 2
    then p (Function.update _ 0
      (Set.projIcc 0 1 zero_le_one (2 * _)))
    else q (Function.update _ 0
      (Set.projIcc 0 1 zero_le_one (2 * _ - 1)))) = p z
  rw [if_pos (by
    change 1 / 2 * _ ≤ 1 / 2
    grind)]
  apply congrArg p
  funext i
  fin_cases i
  all_goals simp [leftRectangle, squareHalf]

theorem rightRectangle_half_coordinate (z : Fin 2 → I) :
    ((rightRectangle squareHalf z) 0 : ℝ) = (1 + (z 0 : ℝ)) / 2 := by
  change 1 - ((1 - 1 / 2) * (1 - _)) = _
  ring

theorem transAt_rightRectangle (p q : GenLoop (Fin 2) X x) :
    (GenLoop.transAt 0 p q).val.comp (rightRectangle squareHalf) = q.val := by
  ext z
  change (if (_ : ℝ) ≤ 1 / 2
    then p (Function.update _ 0
      (Set.projIcc 0 1 zero_le_one (2 * _)))
    else q (Function.update _ 0
      (Set.projIcc 0 1 zero_le_one (2 * _ - 1)))) = q z
  split_ifs with h
  · have hz : z 0 = 0 := by
      apply Subtype.ext
      have hr := rightRectangle_half_coordinate z
      change _ = 0
      grind
    have he : 2 * ((rightRectangle squareHalf z) 0 : ℝ) = 1 := by
      simp_all [rightRectangle, squareHalf]
    calc
      _ = x := GenLoop.boundary p _ ⟨0, Or.inr (by
        simp_all )⟩
      _ = q z := (GenLoop.boundary q z ⟨0, Or.inl hz⟩).symm
  · apply congrArg q
    funext i
    fin_cases i
    · have he : 2 * (rightRectangle squareHalf z) 0 - 1 = (z 0 : ℝ) := by
        grind [rightRectangle_half_coordinate]
      simp_all
    rfl

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
open scoped Topology
variable {X : Type} [TopologicalSpace X] {x : X}

theorem squareCycleClass_transAt (p q : GenLoop (Fin 2) X x) :
    singularCycleClass 1 (squareCycle (GenLoop.transAt 0 p q)) (squareCycle_boundary _) =
      singularCycleClass 1 (squareCycle p) (squareCycle_boundary p) +
        singularCycleClass 1 (squareCycle q) (squareCycle_boundary q) := by
  rw [← singularCycleClass_add]
  apply Eq.symm
  exact (singularCycleClass_eq_iff 1 _ _ _ _).mpr (by
    have he := squareCycle_rectangle_sum_difference_bounds (GenLoop.transAt 0 p q)
    rwa [transAt_leftRectangle, transAt_rightRectangle] at he)

theorem pi2CycleClass_mul (x : X) (a b : HomotopyGroup (Fin 2) X x) :
    pi2CycleClass x (a * b) = pi2CycleClass x a + pi2CycleClass x b := by
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      calc
        _ = _ :=
          congrArg _ (HomotopyGroup.mul_spec   )
        _ = _ := by
          rw [pi2CycleClass_mk, pi2CycleClass_mk, pi2CycleClass_mk, squareCycleClass_transAt, add_comm]

/-- Vanishing of the genuine Hurewicz image is exactly the existence of an
integral singular filling of the square's fundamental cycle. -/
theorem singularHurewicz2_mk_eq_zero_iff (p : GenLoop (Fin 2) X x) :
    singularHurewicz2 x (Quotient.mk _ p) = 0 ↔
      ∃ b : Chain X 3, boundary 2 b = squareCycle p := by
  rw [(by
    constructor
    · intro h
      apply ((ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono (homologyMathlibIso (TopCat.of X) 2).hom))
      rwa [map_zero]
    · intro h
      change (homologyMathlibIso (TopCat.of X) 2).hom
        (singularCycleClass 1 _ (squareCycle_boundary p)) = 0
      simp_all : singularHurewicz2 x _ = 0 ↔
      singularCycleClass 1 _ (squareCycle_boundary p) = 0)]
  constructor
  · intro h
    have hc := (singularCycleClass_eq_iff 1 _ 0 _ _).mp
      (h.trans (singularCycleClass_zero 1).symm)
    simp_all
  · intro h
    exact ((singularCycleClass_eq_iff 1 _ 0 _ _).mpr
      (by simp_all)).trans (singularCycleClass_zero 1)

end FiniteChains.TopologicalSingular
section
end
namespace FiniteChains.Comb
section Inverse

/-- The two-sided inverse supplied by `Function.surjInv` for a bijection. -/
theorem surjInv_apply_apply {α β : Type u} {f : α → β} (hf : Function.Bijective f)
    (x : α) : Function.surjInv hf.2 (f x) = x :=
  hf.1 (Function.surjInv_eq hf.2 _)

variable {L E : Complex2.{u}} (ι : Hom L E)
variable (hV : Function.Bijective ι.onV) (hE : Function.Bijective ι.onE)
  (hF : Function.Bijective ι.onF)

theorem map_surjInv_map (q : List (L.E × Bool)) :
    ((q.map fun eb => (ι.onE eb.1, eb.2)).map
      fun eb => (Function.surjInv hE.2 eb.1, eb.2)) = q := by
  induction q <;> simp_all [surjInv_apply_apply]

/-- The inverse of a cellular map which is bijective on cells. -/
def homInv : Hom E L where
  onV := Function.surjInv hV.2
  onE := Function.surjInv hE.2
  onF := Function.surjInv hF.2
  src_onE := by
    intro e
    obtain ⟨e', rfl⟩ := hE.2 e
    rw [surjInv_apply_apply hE, ι.src_onE, surjInv_apply_apply hV]
  tgt_onE := by
    intro e
    obtain ⟨e', rfl⟩ := hE.2 e
    rw [surjInv_apply_apply hE, ι.tgt_onE, surjInv_apply_apply hV]
  base_onF := by
    intro f
    obtain ⟨f', rfl⟩ := hF.2 f
    rw [surjInv_apply_apply hF, ι.base_onF, surjInv_apply_apply hV]
  att_onF := by
    intro f
    obtain ⟨f', rfl⟩ := hF.2 f
    rw [surjInv_apply_apply hF, ι.att_onF]
    grind [map_surjInv_map]

@[simp] theorem homInv_onV_apply (y : E.V) : ι.onV ((homInv ι hV hE hF).onV y) = y :=
  Function.surjInv_eq hV.2 y

@[simp] theorem homInv_onE_apply (e : E.E) : ι.onE ((homInv ι hV hE hF).onE e) = e :=
  Function.surjInv_eq hE.2 e

@[simp] theorem homInv_onF_apply (f : E.F) : ι.onF ((homInv ι hV hE hF).onF f) = f :=
  Function.surjInv_eq hF.2 f

@[simp] theorem homInv_onV_comp (x : L.V) : (homInv ι hV hE hF).onV (ι.onV x) = x :=
  surjInv_apply_apply hV x

@[simp] theorem homInv_onE_comp (e : L.E) : (homInv ι hV hE hF).onE (ι.onE e) = e :=
  surjInv_apply_apply hE e

@[simp] theorem homInv_onF_comp (f : L.F) : (homInv ι hV hE hF).onF (ι.onF f) = f :=
  surjInv_apply_apply hF f

theorem mapPath_homInv (q : List (L.E × Bool)) :
    mapPath (homInv ι hV hE hF) (mapPath ι q) = q :=
  map_surjInv_map ι hE q

end Inverse

/-! Path-class identities for comparing covers with chosen reference paths. -/
variable {X : Complex2.{u}} {o a b : X.V}

/-- Path extension commutes with every actual deck transformation. -/
theorem extendList_deckV (g : Pi1 X o) (p : List (X.E × Bool)) (v : UV X o) :
    extendList p (deckV g v) = deckV g (extendList p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons e p ih => rw [extendList_cons, extend_deckV, ih, extendList_cons]

/-- A loop acting on the base cover vertex is its actual lifted endpoint. -/
theorem deckV_loop_base (l : Loop X o) :
    deckV (Pi1.mk l) (UV.base X o) = extendList l.1 (UV.base X o) := by
  let r : PathFrom X o := ⟨l.1, by rw [endpt_eq_of_isPath l.2]; exact l.2⟩
  have h : extendList l.1 (UV.base X o) = UV.mk r :=
    extendList_mk   l.2 rfl
  rw [h]
  apply Quotient.sound
  change Htpy X o _ (l.1 ++ []) l.1
  grind [Htpy]

/-- The endpoint after a path is the translated reference endpoint at its target. -/
theorem extendList_reference_gauge
    {r p s : List (X.E × Bool)}
    (hr : IsPath X.src X.tgt r o a) (hp : IsPath X.src X.tgt p a b)
    (hs : IsPath X.src X.tgt s o b) :
    extendList p (extendList r (UV.base X o)) =
      deckV (Pi1.mk ⟨r ++ p ++ revPath s, (hr.append hp).append (isPath_revPath hs)⟩)
        (extendList s (UV.base X o)) := by
  rw [← extendList_deckV, deckV_loop_base, ← extendList_append, ← extendList_append]
  exact extendList_htpy (hr.append hp) (by
    simpa using (Htpy.append_congr (hr.append hp)
      ((isPath_revPath hs).append hs) (Htpy.refl _) (htpy_revPath_append hs)).symm)

end FiniteChains.Comb
namespace FiniteChains.Nerve
/-! A three-leg order contraction supplies actual augmented nerve fillings. -/
variable {P : Type u} [Preorder P]

theorem exists_bdry_eq_of_cycle_threeLeg (r g : P → P) (d : P)
    (hr : Monotone r) (hg : Monotone g) (hri : ∀ p, r p ≤ p)
    (hrg : ∀ p, r p ≤ g p) (hdg : ∀ p, d ≤ g p)
    (c : Ch P) (hc : c ∈ Inc P) (hcyc : bdry c = 0) :
    ∃ y ∈ Inc P, bdry y = c := by
  have h₁ := bdry_prism_add_prism_bdry r id c
  have h₂ := bdry_prism_add_prism_bdry r g c
  have h₃ := bdry_prism_add_prism_bdry (fun _ => d) g c
  rw [hcyc, map_zero, add_zero, cmap_id] at h₁
  have h₄ : bdry (consMap d (cmap (fun _ => d) c)) = cmap (fun _ => d) c := by
    have he : bdry (consMap d (cmap (fun _ => d) c)) +
        consMap d (cmap (fun _ => d) (bdry c)) = cmap (fun _ => d) c := by
      rw [bdry_consMap, cmap_bdry]
      abel
    grind
  refine ⟨prism r id c - prism r g c + prism (fun _ => d) g c +
    consMap d (cmap (fun _ => d) c), ?_, ?_⟩
  · exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _
        (AddSubgroup.sub_mem _ (prism_mem_inc hr monotone_id hri hc)
          (prism_mem_inc hr hg hrg hc))
        (prism_mem_inc monotone_const hg hdg hc)) (cone_const_mem_inc d c)
  grind

end FiniteChains.Nerve
