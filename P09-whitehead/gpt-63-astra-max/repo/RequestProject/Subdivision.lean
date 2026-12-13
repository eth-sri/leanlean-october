module

public import Mathlib

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped Classical

namespace FiniteChains.TopologicalSingular

open Set Topology CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Explicit integral singular chains of actual topological spaces -/

abbrev Domain n := stdSimplex ℝ (Fin (n + 1))

abbrev Simplex X [TopologicalSpace X] n := C(Domain n, X)

abbrev Chain X [TopologicalSpace X] n := Simplex X n →₀ ℤ

def simplices X [TopologicalSpace X] : SimplicialObject (Type u) where
  obj n := Simplex X n.unop.len
  map f := TypeCat.ofHom fun σ => σ.comp ⟨stdSimplex.map f.unop, stdSimplex.continuous_map _⟩
  map_id n := by
    aesop
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    ext z
    exact congrArg σ (stdSimplex.map_comp_apply g.unop f.unop z).symm

def freeZ : Type u ⥤ ModuleCat ℤ where
  obj A := ModuleCat.of ℤ (A →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ f.hom)
  map_id A := by
    apply ModuleCat.hom_ext
    exact Finsupp.lmapDomain_id ℤ ℤ
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact Finsupp.lmapDomain_comp ℤ ℤ f.hom g.hom

def modules X [TopologicalSpace X] :=
  simplices X ⋙ freeZ

def complex X [TopologicalSpace X] :=
  AlternatingFaceMapComplex.obj (modules X)

variable {X : Type u} [TopologicalSpace X]

def face {n : ℕ} (i : Fin (n + 2)) (σ : Simplex X (n + 1)) : Simplex X n :=
  (simplices X).δ i σ

theorem face_apply {n : ℕ} i (σ : Simplex X (n + 1)) z :
    face i σ z = σ (stdSimplex.map (SimplexCategory.δ i) z) := rfl

def boundary n : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  (AlternatingFaceMapComplex.objD (modules X) n).hom

theorem boundary_eq_sum n :
    boundary (X := X) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain ℤ ℤ (face i) := by
  simp only [boundary, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  rfl

theorem boundary_single n (σ : Simplex X (n + 1)) a :
    boundary n (Finsupp.single σ a) =
      ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) • Finsupp.single (face i σ) a := by
  rw [boundary_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

theorem boundary_squared n :
    (boundary (X := X) n).comp (boundary (n + 1)) = 0 := congrArg ModuleCat.Hom.hom (AlternatingFaceMapComplex.d_squared (modules X) n)

theorem boundary_boundary n (c : Chain X (n + 2)) : boundary n (boundary (n + 1) c) = 0 :=
  DFunLike.congr_fun (boundary_squared n) c

theorem complex_d n : (complex X).d (n + 1) n = ModuleCat.ofHom (boundary n) := AlternatingFaceMapComplex.obj_d_eq (modules X) n

def augmentation :=
  Finsupp.linearCombination ℤ fun _ : Simplex X 0 => (1 : ℤ)

@[simp] theorem augmentation_single (σ : Simplex X 0) a :
    augmentation (Finsupp.single σ a) = a := by
  simp [augmentation]

theorem augmentation_boundary (c : Chain X 1) : augmentation (boundary 0 c) = 0 := by
  have he : augmentation.comp (boundary (X := X) 0) = 0 := by
    apply Finsupp.lhom_ext
    intro σ a
    change augmentation (boundary 0 (Finsupp.single σ a)) = 0
    rw [boundary_single]
    rw [Fin.sum_univ_two]
    change augmentation (1 • Finsupp.single (face 0 σ) a +
      (-1) • Finsupp.single (face 1 σ) a) = 0
    rw [one_smul, neg_smul, one_smul, map_add, map_neg,
      augmentation_single, augmentation_single, add_neg_cancel]
  exact DFunLike.congr_fun he c

def zeroSimplexEquiv : Simplex X 0 ≃ X where
  toFun σ := σ (stdSimplex.vertex 0)
  invFun x := ContinuousMap.const _ x
  left_inv σ := by
    letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    ext z
    exact congrArg σ (Subsingleton.elim ..)
  right_inv x := rfl

end FiniteChains.TopologicalSingular

namespace FiniteChains.VertexChains

section

open CategoryTheory AlgebraicTopology

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Integral chains of ordered vertex lists -/

abbrev Vertices (V : Type u) n := Fin (n + 1) → V

abbrev Chain V n := Vertices V n →₀ ℤ

def simplices (V : Type u) : SimplicialObject (Type u) where
  obj n := Vertices V n.unop.len
  map f := TypeCat.ofHom fun v => v ∘ f.unop.toOrderHom

def modules V := simplices V ⋙ TopologicalSingular.freeZ

variable {V : Type u} {W : Type v}

theorem linearMap_ext_basis {ι M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : (ι →₀ ℤ) →ₗ[ℤ] M} (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) : f = g := by
  aesop

def face {n : ℕ} (i : Fin (n + 2)) (v : Vertices V (n + 1)) :=
  v ∘ i.succAbove

def boundary n : Chain V (n + 1) →ₗ[ℤ] Chain V n :=
  (AlternatingFaceMapComplex.objD (modules V) n).hom

theorem boundary_eq_sum n :
    boundary (V := V) n = ∑ i : Fin (n + 2), (-1) ^ i.val • Finsupp.lmapDomain ℤ ℤ (face i) := by
  simp only [boundary, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  rfl

theorem boundary_single n (v : Vertices V (n + 1)) r :
    boundary n (Finsupp.single v r) =
      ∑ i : Fin (n + 2), (-1) ^ i.val • Finsupp.single (face i v) r := by
  rw [boundary_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

theorem boundary_boundary n (c : Chain V (n + 2)) : boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg ModuleCat.Hom.hom (AlternatingFaceMapComplex.d_squared (modules V) n)
  exact DFunLike.congr_fun h c

def augmentation : Chain V 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ : Vertices V 0 => 1

@[simp] theorem augmentation_single (v : Vertices V 0) r :
    augmentation (Finsupp.single v r) = r := by simp [augmentation]

theorem augmentation_boundary (c : Chain V 1) : augmentation (boundary 0 c) = 0 := by
  have he : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply Finsupp.lhom_ext
    intro v r
    change augmentation (boundary 0 (Finsupp.single v r)) = 0
    rw [boundary_single, Fin.sum_univ_two]
    simp
  exact DFunLike.congr_fun he c

def map (f : V → W) n : Chain V n →ₗ[ℤ] Chain W n :=
  Finsupp.lmapDomain ℤ ℤ fun v => f ∘ v

@[simp] theorem map_single (f : V → W) n v r :
    map f n (Finsupp.single v r) = Finsupp.single (f ∘ v) r := Finsupp.mapDomain_single

theorem map_boundary (f : V → W) n c :
    map f n (boundary n c) = boundary n (map f (n + 1) c) := by
  have he : (map f n).comp (boundary n) = (boundary n).comp (map f (n + 1)) := by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, boundary_single, map_single, map_sum, map_zsmul]
    rfl
  exact DFunLike.congr_fun he c

def cone (p : V) n : Chain V n →ₗ[ℤ] Chain V (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ fun v : Vertices V n => Fin.cons p v

@[simp] theorem cone_single (p : V) n v r :
    cone p n (Finsupp.single v r) = Finsupp.single (Fin.cons p v) r := Finsupp.mapDomain_single

theorem face_cone_zero p {n : ℕ} (v : Vertices V n) : face 0 (Fin.cons p v) = v := rfl

theorem face_cone_succ (p : V) {n : ℕ} v (i : Fin (n + 2)) :
    face i.succ (Fin.cons p v) = Fin.cons p (face i v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [face]
  · simp [face]

theorem face_cone_one p (v : Vertices V 0) :
    face 1 (Fin.cons p v) = fun _ => p := by
  funext j
  have hj : j = 0 := by omega
  subst j
  rfl

theorem boundary_cone_zero_single (p : V) v r :
    boundary 0 (cone p 0 (Finsupp.single v r)) =
      Finsupp.single v r - r • Finsupp.single (fun _ : Fin 1 => p) 1 := by
  rw [cone_single, boundary_single, Fin.sum_univ_two, face_cone_zero, face_cone_one]
  simp [sub_eq_add_neg]

theorem boundary_cone_zero (p : V) c :
    boundary 0 (cone p 0 c) = c - augmentation c • Finsupp.single (fun _ : Fin 1 => p) 1 := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add v r c _ _ ih =>
    rw [map_add, map_add, boundary_cone_zero_single, ih, map_add, augmentation_single, add_smul]
    abel

theorem boundary_cone_single (p : V) n v r :
    boundary (n + 1) (cone p (n + 1) (Finsupp.single v r)) =
      Finsupp.single v r - cone p n (boundary n (Finsupp.single v r)) := by
  rw [cone_single, boundary_single, Fin.sum_univ_succ, face_cone_zero, boundary_single]
  simp only [Fin.val_zero, pow_zero, one_smul, face_cone_succ, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, map_sum, map_zsmul, cone_single, sub_eq_add_neg]

theorem boundary_cone (p : V) n c :
    boundary (n + 1) (cone p (n + 1) c) = c - cone p n (boundary n c) := by
  have he : (boundary (n + 1)).comp (cone p (n + 1)) =
      LinearMap.id - (cone p n).comp (boundary n) := by
    apply Finsupp.lhom_ext
    exact boundary_cone_single p n
  exact DFunLike.congr_fun he c

theorem map_cone (f : V → W) p n c :
    map f (n + 1) (cone p n c) = cone (f p) n (map f n c) := by
  have he : (map f (n + 1)).comp (cone p n) = (cone (f p) n).comp (map f n) := by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, cone_single, map_single]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun he c

end

variable {V : Type u}

section
variable {W : Type v} (center : ∀ n, Vertices V n → V)

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Recursive subdivision of vertex chains -/

def subdivide : (n : ℕ) → Chain V n →ₗ[ℤ] Chain V n
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination ℤ fun v : Vertices V (n + 1) =>
      cone (center (n + 1) v) n (subdivide n (boundary n (Finsupp.single v 1)))

theorem subdivide_zero c : subdivide center 0 c = c := rfl

theorem subdivide_succ_single n v r :
    subdivide center (n + 1) (Finsupp.single v r) =
      r • cone (center (n + 1) v) n (subdivide center n (boundary n (Finsupp.single v 1))) := by
  simp [subdivide]

theorem boundary_subdivide n :
    (boundary n).comp (subdivide center (n + 1)) = (subdivide center n).comp (boundary n) := by
  induction n with
  | zero =>
    apply linearMap_ext_basis
    intro v
    simp only [LinearMap.comp_apply, subdivide_succ_single, one_smul, subdivide_zero]
    rw [boundary_cone_zero, augmentation_boundary, zero_smul, sub_zero]
  | succ n ih =>
    apply linearMap_ext_basis
    intro v
    simp only [LinearMap.comp_apply, subdivide_succ_single, one_smul]
    rw [boundary_cone]
    have hz : boundary n (subdivide center (n + 1)
        (boundary (n + 1) (Finsupp.single v 1))) = 0 := by
      rw [← LinearMap.comp_apply, ih, LinearMap.comp_apply, boundary_boundary, map_zero]
    rw [hz, map_zero, sub_zero]

theorem subdivide_boundary n c :
    subdivide center n (boundary n c) = boundary n (subdivide center (n + 1) c) :=
  (DFunLike.congr_fun (boundary_subdivide center n) c).symm

theorem subdivide_naturality other (f : V → W)
    (hf : ∀ n v, f (center n v) = other n (f ∘ v)) n :
    (map f n).comp (subdivide center n) = (subdivide other n).comp (map f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply linearMap_ext_basis
    intro v
    simp only [LinearMap.comp_apply, subdivide_succ_single, one_smul, map_single]
    rw [map_cone, hf]
    have he := DFunLike.congr_fun ih (boundary n (Finsupp.single v 1))
    dsimp only [LinearMap.comp_apply] at he
    rw [he, map_boundary, map_single]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### The explicit chain homotopy for recursive vertex subdivision -/

def subdivideHomotopy : (n : ℕ) → Chain V n →ₗ[ℤ] Chain V (n + 1)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ fun v : Vertices V (n + 1) =>
      cone (v 0) (n + 1) (subdivide center (n + 1) (Finsupp.single v 1) -
        Finsupp.single v 1 - subdivideHomotopy n (boundary n (Finsupp.single v 1)))

theorem subdivideHomotopy_zero c : subdivideHomotopy center 0 c = 0 := rfl

theorem subdivideHomotopy_succ_single n v r :
    subdivideHomotopy center (n + 1) (Finsupp.single v r) =
      r • cone (v 0) (n + 1) (subdivide center (n + 1) (Finsupp.single v 1) -
        Finsupp.single v 1 - subdivideHomotopy center n (boundary n (Finsupp.single v 1))) := by
  simp [subdivideHomotopy]

theorem subdivideHomotopy_identity_zero c :
    boundary 0 (subdivideHomotopy center 0 c) = subdivide center 0 c - c := by
  simp [subdivideHomotopy_zero, subdivide_zero]

theorem subdivideHomotopy_step n
    (h : ∀ c : Chain V (n + 1), boundary n (subdivideHomotopy center n (boundary n c)) =
      subdivide center n (boundary n c) - boundary n c) :
    (boundary (n + 1)).comp (subdivideHomotopy center (n + 1)) +
      (subdivideHomotopy center n).comp (boundary n) = subdivide center (n + 1) - LinearMap.id := by
  apply linearMap_ext_basis
  intro v
  change boundary (n + 1) (subdivideHomotopy center (n + 1) (Finsupp.single v 1)) +
    subdivideHomotopy center n (boundary n (Finsupp.single v 1)) =
    subdivide center (n + 1) (Finsupp.single v 1) - Finsupp.single v 1
  rw [subdivideHomotopy_succ_single, one_smul, boundary_cone]
  have hz : boundary n (subdivide center (n + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
      subdivideHomotopy center n (boundary n (Finsupp.single v 1))) = 0 := by
    rw [map_sub, map_sub, ← subdivide_boundary, h, sub_self]
  rw [hz, map_zero, sub_zero]
  abel

theorem subdivideHomotopy_identity n :
    (boundary (n + 1)).comp (subdivideHomotopy center (n + 1)) +
      (subdivideHomotopy center n).comp (boundary n) = subdivide center (n + 1) - LinearMap.id := by
  induction n with
  | zero =>
    apply subdivideHomotopy_step
    intro c
    exact subdivideHomotopy_identity_zero center (boundary 0 c)
  | succ n ih =>
    apply subdivideHomotopy_step
    intro c
    have he := DFunLike.congr_fun ih (boundary (n + 1) c)
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, boundary_boundary, map_zero, add_zero] using he

theorem subdivideHomotopy_identity_succ n c :
    boundary (n + 1) (subdivideHomotopy center (n + 1) c) +
      subdivideHomotopy center n (boundary n c) = subdivide center (n + 1) c - c :=
  DFunLike.congr_fun (subdivideHomotopy_identity center n) c

theorem subdivideHomotopy_naturality other (f : V → W)
    (hf : ∀ n v, f (center n v) = other n (f ∘ v)) n :
    (map f (n + 1)).comp (subdivideHomotopy center n) =
      (subdivideHomotopy other n).comp (map f n) := by
  induction n with
  | zero => ext c; simp only [LinearMap.comp_apply, subdivideHomotopy_zero, map_zero]
  | succ n ih =>
    apply linearMap_ext_basis
    intro v
    simp only [LinearMap.comp_apply, subdivideHomotopy_succ_single, one_smul, map_single]
    rw [map_cone]
    simp only [map_sub]
    have hs := DFunLike.congr_fun (subdivide_naturality center other f hf (n + 1)) (Finsupp.single v 1)
    have ht := DFunLike.congr_fun ih (boundary n (Finsupp.single v 1))
    dsimp only [LinearMap.comp_apply] at hs ht
    rw [hs, ht, map_boundary, map_single]
    rfl

end

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Carrier control for subdivision and its homotopy -/

theorem map_mem_of_supported {ι M : Type*} [AddCommGroup M] [Module ℤ M]
    S (T : Submodule ℤ M) (L : (ι →₀ ℤ) →ₗ[ℤ] M)
    (hL : ∀ v ∈ S, L (Finsupp.single v 1) ∈ T)
    {c : ι →₀ ℤ} (hc : c ∈ Finsupp.supported ℤ ℤ S) : L c ∈ T := by
  have he : Finsupp.supported ℤ ℤ S ≤ T.comap L := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩ <;> simp_all
  exact he hc

def carried (S : Set V) n : Submodule ℤ (Chain V n) :=
  Finsupp.supported ℤ ℤ {v | ∀ i, v i ∈ S}

theorem single_mem_carried (S : Set V) {n : ℕ} v r (hv : ∀ i, v i ∈ S) :
    Finsupp.single v r ∈ carried S n := Finsupp.single_mem_supported ℤ r hv

theorem boundary_mem_carried S n {c : Chain V (n + 1)}
    (hc : c ∈ carried S (n + 1)) : boundary n c ∈ carried S n := by
  apply map_mem_of_supported _ _ (boundary n) ?_ hc
  intro v hv
  rw [boundary_single]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact single_mem_carried S _ 1 fun j => hv (i.succAbove j)

theorem cone_mem_carried S p (hp : p ∈ S) n {c : Chain V n}
    (hc : c ∈ carried S n) : cone p n c ∈ carried S (n + 1) := by
  apply map_mem_of_supported _ _ (cone p n) ?_ hc
  intro v hv
  rw [cone_single]
  apply single_mem_carried
  intro i
  exact Fin.cases hp (fun j => hv j) i

variable (center : ∀ n, Vertices V n → V) (S : Set V)
  (hcenter : ∀ n v, (∀ i, v i ∈ S) → center n v ∈ S) in
include hcenter in
theorem subdivide_mem_carried n {c : Chain V n} (hc : c ∈ carried S n) :
    subdivide center n c ∈ carried S n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    apply map_mem_of_supported _ _ (subdivide center (n + 1)) ?_ hc
    intro v hv
    rw [subdivide_succ_single, one_smul]
    apply cone_mem_carried S _ (hcenter _ _ hv)
    apply ih
    exact boundary_mem_carried S n (single_mem_carried S v 1 hv)

end FiniteChains.VertexChains

namespace FiniteChains.TopologicalSingular

open Set Topology
variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Functorial maps on the explicit singular chain groups -/

def simplexMap (f : C(X, Y)) n (σ : Simplex X n) := f.comp σ

theorem face_simplexMap (f : C(X, Y)) {n : ℕ} i σ :
    face i (simplexMap f (n + 1) σ) = simplexMap f n (face i σ) := rfl

def map (f : C(X, Y)) n : Chain X n →ₗ[ℤ] Chain Y n :=
  Finsupp.lmapDomain ℤ ℤ (simplexMap f n)

@[simp] theorem map_single (f : C(X, Y)) n σ a :
    map f n (Finsupp.single σ a) = Finsupp.single (simplexMap f n σ) a :=
  Finsupp.mapDomain_single

theorem map_id n : map (ContinuousMap.id X) n = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro σ a
  rw [map_single]
  rfl

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) n :
    map (g.comp f) n = (map g n).comp (map f n) := by
  aesop

theorem map_boundary (f : C(X, Y)) n c :
    map f n (boundary n c) = boundary n (map f (n + 1) c) := by
  have he : (map f n).comp (boundary n) = (boundary n).comp (map f (n + 1)) := by
    apply Finsupp.lhom_ext
    intro σ a
    simp only [LinearMap.comp_apply, boundary_single, map_single, map_sum, map_smul,
      face_simplexMap]
  exact DFunLike.congr_fun he c

theorem augmentation_map (f : C(X, Y)) c : augmentation (map f 0 c) = augmentation c := by
  have he : augmentation.comp (map f 0) = augmentation := by
    aesop
  exact DFunLike.congr_fun he c

end FiniteChains.TopologicalSingular

namespace FiniteChains.AffineVertexChains

open Set Topology VertexChains
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A : Set E} {B : Set F} (hA : Convex ℝ A) (hB : Convex ℝ B)

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Realization of vertex chains as affine singular simplices -/

def affineEval {n : ℕ} (v : Vertices A n) : TopologicalSingular.Simplex A n :=
  ⟨fun z => ⟨∑ i, z.val i • (v i).val,
    hA.sum_mem (fun i _ => z.property.1 i) z.property.2 fun i _ => (v i).property⟩, by
    apply Continuous.subtype_mk
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

theorem affineEval_apply {n : ℕ} v (z : TopologicalSingular.Domain n) :
    (affineEval hA v z).val = ∑ i, z.val i • (v i).val := rfl

theorem affineEval_reindex {m n : ℕ} f
    (v : Vertices A n) (z : TopologicalSingular.Domain m) :
    affineEval hA (v ∘ f) z = affineEval hA v (stdSimplex.map f z) := by
  apply Subtype.ext
  change (∑ i, z.val i • (v (f i)).val) = ∑ j, (stdSimplex.map f z).val j • (v j).val
  symm
  calc
    _ = ∑ j, ∑ i ∈ Finset.univ.filter fun i => f i = j, z.val i • (v (f i)).val := by
      apply Finset.sum_congr rfl
      intro j _
      change (FunOnFinite.linearMap ℝ ℝ f z.val) j • (v j).val = _
      rw [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
      apply Finset.sum_congr rfl <;> simp_all
    _ = _ := Finset.sum_fiberwise Finset.univ f fun i => z.val i • (v (f i)).val

theorem face_affineEval {n : ℕ} (i : Fin (n + 2)) v :
    TopologicalSingular.face i (affineEval hA v) = affineEval hA (face i v) := by
  apply ContinuousMap.ext
  intro z
  exact (affineEval_reindex hA i.succAbove v z).symm

def realize n : VertexChains.Chain A n →ₗ[ℤ] TopologicalSingular.Chain A n :=
  Finsupp.lmapDomain ℤ ℤ (affineEval hA)

@[simp] theorem realize_single n v r :
    realize hA n (Finsupp.single v r) = Finsupp.single (affineEval hA v) r :=
  Finsupp.mapDomain_single

theorem realize_boundary n c :
    realize hA n (VertexChains.boundary n c) = TopologicalSingular.boundary n (realize hA (n + 1) c) := by
  have he : (realize hA n).comp (VertexChains.boundary n) =
      (TopologicalSingular.boundary n).comp (realize hA (n + 1)) := by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, VertexChains.boundary_single, realize_single,
      TopologicalSingular.boundary_single, map_sum, map_zsmul, face_affineEval]
  exact DFunLike.congr_fun he c

def center n (v : Vertices A n) := affineEval hA v stdSimplex.barycenter

theorem center_val n v :
    (center hA n v).val = ∑ i, ((n + 1 : ℕ) : ℝ)⁻¹ • (v i).val := by
  simp [center, affineEval_apply, stdSimplex.barycenter_apply, Fintype.card_fin]

def restriction (f : E →L[ℝ] F) (hf : MapsTo f A B) : C(A, B) :=
  ⟨fun a => ⟨f a.val, hf a.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem affineEval_naturality f hf {n : ℕ} v :
    TopologicalSingular.simplexMap (restriction f hf) n (affineEval hA v) =
      affineEval hB (restriction f hf ∘ v) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change f (∑ i, z.val i • (v i).val) = ∑ i, z.val i • f (v i).val
  simp only [map_sum, map_smul]

theorem center_naturality f hf n v :
    restriction f hf (center hA n v) = center hB n (restriction f hf ∘ v) :=
  DFunLike.congr_fun (affineEval_naturality hA hB f hf v) stdSimplex.barycenter

theorem realize_naturality f hf n
    c :
    TopologicalSingular.map (restriction f hf) n (realize hA n c) =
      realize hB n (VertexChains.map (restriction f hf) n c) := by
  have he : (TopologicalSingular.map (restriction f hf) n).comp (realize hA n) =
      (realize hB n).comp (VertexChains.map (restriction f hf) n) := by
    apply Finsupp.lhom_ext <;> simp_all [realize_single, TopologicalSingular.map_single, VertexChains.map_single, affineEval_naturality]
  exact DFunLike.congr_fun he c

def standardVertices d : Vertices (TopologicalSingular.Domain d) d :=
  fun i => stdSimplex.vertex i

theorem affineEval_standardVertices d :
    affineEval (convex_stdSimplex ℝ (Fin (d + 1))) (standardVertices d) =
      ContinuousMap.id (TopologicalSingular.Domain d) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  funext j
  simp [affineEval, standardVertices, Finset.sum_apply, Pi.single_apply]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Naturality of affine subdivision and its homotopy -/

theorem realize_subdivide_naturality f hf n
    c :
    TopologicalSingular.map (restriction f hf) n (realize hA n (subdivide (center hA) n c)) =
      realize hB n (subdivide (center hB) n (VertexChains.map (restriction f hf) n c)) := by
  rw [realize_naturality hA hB]
  have he := DFunLike.congr_fun
    (subdivide_naturality (center hA) (center hB) (restriction f hf)
      (center_naturality hA hB f hf) n) c
  simp_all

theorem realize_subdivideHomotopy_naturality f hf n
    c :
    TopologicalSingular.map (restriction f hf) (n + 1)
        (realize hA (n + 1) (subdivideHomotopy (center hA) n c)) =
      realize hB (n + 1) (subdivideHomotopy (center hB) n (VertexChains.map (restriction f hf) n c)) := by
  rw [realize_naturality hA hB]
  have he := DFunLike.congr_fun
    (subdivideHomotopy_naturality (center hA) (center hB) (restriction f hf)
      (center_naturality hA hB f hf) n) c
  simp_all

def standardMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    C(TopologicalSingular.Domain m, TopologicalSingular.Domain n) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

def standardLinearMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ⟨FunOnFinite.linearMap ℝ ℝ f, FunOnFinite.continuous_linearMap ℝ ℝ f⟩

theorem standardLinearMap_mapsTo {m n : ℕ} f :
    MapsTo (standardLinearMap f) (TopologicalSingular.Domain m) (TopologicalSingular.Domain n) := fun z hz => (stdSimplex.map f ⟨z, hz⟩).property

theorem standardMap_vertices {m n : ℕ} f :
    standardMap f ∘ standardVertices m = standardVertices n ∘ f := by
  funext i
  exact stdSimplex.map_vertex f i

theorem realize_standard_subdivide_naturality {d e k : ℕ}
    f c :
    TopologicalSingular.map (standardMap f) k
        (realize (convex_stdSimplex ℝ (Fin (d + 1))) k
          (subdivide (center (convex_stdSimplex ℝ (Fin (d + 1)))) k c)) =
      realize (convex_stdSimplex ℝ (Fin (e + 1))) k
        (subdivide (center (convex_stdSimplex ℝ (Fin (e + 1)))) k
          (VertexChains.map (standardMap f) k c)) :=
  realize_subdivide_naturality _ _ (standardLinearMap f) (standardLinearMap_mapsTo f) k c

theorem realize_standard_homotopy_naturality {d e k : ℕ}
    f c :
    TopologicalSingular.map (standardMap f) (k + 1)
        (realize (convex_stdSimplex ℝ (Fin (d + 1))) (k + 1)
          (subdivideHomotopy (center (convex_stdSimplex ℝ (Fin (d + 1)))) k c)) =
      realize (convex_stdSimplex ℝ (Fin (e + 1))) (k + 1)
        (subdivideHomotopy (center (convex_stdSimplex ℝ (Fin (e + 1)))) k
          (VertexChains.map (standardMap f) k c)) :=
  realize_subdivideHomotopy_naturality _ _ (standardLinearMap f) (standardLinearMap_mapsTo f) k c

end FiniteChains.AffineVertexChains

namespace FiniteChains.SingularSubdivision

section

open AffineVertexChains

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### The universal singular chains for barycentric subdivision -/

def generator n : VertexChains.Chain (TopologicalSingular.Domain n) n :=
  Finsupp.single (standardVertices n) 1

def model n :=
  realize (convex_stdSimplex ℝ (Fin (n + 1))) n
    (VertexChains.subdivide (center (convex_stdSimplex ℝ (Fin (n + 1)))) n (generator n))

def homotopyModel n :=
  realize (convex_stdSimplex ℝ (Fin (n + 1))) (n + 1)
    (VertexChains.subdivideHomotopy (center (convex_stdSimplex ℝ (Fin (n + 1)))) n (generator n))

theorem boundary_model n :
    TopologicalSingular.boundary n (model (n + 1)) =
      ∑ i : Fin (n + 2), (-1) ^ i.val •
        TopologicalSingular.map (standardMap i.succAbove) n (model n) := by
  rw [model, ← realize_boundary, ← VertexChains.subdivide_boundary, generator,
    VertexChains.boundary_single]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact by
    simpa only [VertexChains.map_single, standardMap_vertices, VertexChains.face, model, generator]
      using (realize_standard_subdivide_naturality i.succAbove
        (Finsupp.single (standardVertices n) 1)).symm

theorem homotopy_on_boundary n :
    realize (convex_stdSimplex ℝ (Fin (n + 2))) (n + 1)
        (VertexChains.subdivideHomotopy (center (convex_stdSimplex ℝ (Fin (n + 2)))) n
          (VertexChains.boundary n (generator (n + 1)))) =
      ∑ i : Fin (n + 2), (-1) ^ i.val •
        TopologicalSingular.map (standardMap i.succAbove) (n + 1) (homotopyModel n) := by
  rw [generator, VertexChains.boundary_single]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact by
    simpa only [VertexChains.map_single, standardMap_vertices, VertexChains.face, homotopyModel, generator]
      using (realize_standard_homotopy_naturality i.succAbove
        (Finsupp.single (standardVertices n) 1)).symm

theorem homotopyModel_identity n :
    TopologicalSingular.boundary (n + 1) (homotopyModel (n + 1)) +
      (∑ i : Fin (n + 2), (-1) ^ i.val •
        TopologicalSingular.map (standardMap i.succAbove) (n + 1) (homotopyModel n)) =
      model (n + 1) - Finsupp.single (ContinuousMap.id (TopologicalSingular.Domain (n + 1))) 1 := by
  have he := congrArg (realize (convex_stdSimplex ℝ (Fin (n + 2))) (n + 1))
    (VertexChains.subdivideHomotopy_identity_succ
      (center (convex_stdSimplex ℝ (Fin (n + 2)))) n (generator (n + 1)))
  rw [map_add, map_sub, realize_boundary, homotopy_on_boundary] at he
  simp_all [homotopyModel, model, generator, realize_single, affineEval_standardVertices]

end

open TopologicalSingular AffineVertexChains
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Barycentric subdivision of actual singular chains -/

def fromModel {k l : ℕ} m :=
  Finsupp.linearCombination ℤ fun σ : Simplex X k => TopologicalSingular.map σ l m

theorem fromModel_single {k l : ℕ} m (σ : Simplex X k) r :
    fromModel m (Finsupp.single σ r) = r • TopologicalSingular.map σ l m :=
  Finsupp.linearCombination_single ℤ r σ

theorem fromModel_naturality {k l : ℕ} m (f : C(X, Y)) c :
    TopologicalSingular.map f l (fromModel m c) = fromModel m (TopologicalSingular.map f k c) := by
  have he : (TopologicalSingular.map f l).comp (fromModel m) =
      (fromModel m).comp (TopologicalSingular.map f k) := by
    apply VertexChains.linearMap_ext_basis
    intro σ
    simp only [LinearMap.comp_apply, fromModel_single, one_smul, map_single]
    exact (DFunLike.congr_fun (map_comp σ f l) m).symm
  exact DFunLike.congr_fun he c

def subdivide n : Chain X n →ₗ[ℤ] Chain X n := fromModel (model n)

def homotopy n : Chain X n →ₗ[ℤ] Chain X (n + 1) := fromModel (homotopyModel n)

theorem subdivide_single n (σ : Simplex X n) r :
    subdivide n (Finsupp.single σ r) = r • TopologicalSingular.map σ n (model n) := fromModel_single ..

theorem homotopy_single n (σ : Simplex X n) r :
    homotopy n (Finsupp.single σ r) = r • TopologicalSingular.map σ (n + 1) (homotopyModel n) :=
  fromModel_single ..

theorem push_face {n k : ℕ} (σ : Simplex X (n + 1)) i c :
    TopologicalSingular.map σ k (TopologicalSingular.map (standardMap i.succAbove) k c) =
      TopologicalSingular.map (face i σ) k c :=
  (DFunLike.congr_fun (map_comp (standardMap i.succAbove) σ k) c).symm

theorem subdivide_boundary n (c : Chain X (n + 1)) :
    subdivide n (boundary n c) = boundary n (subdivide (n + 1) c) := by
  have he : (subdivide n).comp (boundary n) = (boundary n).comp (subdivide (X := X) (n + 1)) := by
    apply VertexChains.linearMap_ext_basis
    intro σ
    simp only [LinearMap.comp_apply, boundary_single, map_sum, map_zsmul, subdivide_single, one_smul]
    rw [← map_boundary, boundary_model]
    simp only [map_sum, map_zsmul, push_face]
  exact DFunLike.congr_fun he c

theorem homotopy_identity_succ n (c : Chain X (n + 1)) :
    boundary (n + 1) (homotopy (n + 1) c) + homotopy n (boundary n c) = subdivide (n + 1) c - c := by
  have he : (boundary (n + 1)).comp (homotopy (X := X) (n + 1)) +
      (homotopy n).comp (boundary n) = subdivide (n + 1) - LinearMap.id := by
    apply VertexChains.linearMap_ext_basis
    intro σ
    have hm := congrArg (TopologicalSingular.map σ (n + 1)) (homotopyModel_identity n)
    simp only [map_add, map_sub, map_sum, map_zsmul, map_boundary, push_face, map_single] at hm
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      simplexMap, ContinuousMap.comp_id, homotopy_single, subdivide_single, boundary_single, map_sum, map_zsmul, one_smul] using hm
  exact DFunLike.congr_fun he c

theorem subdivide_naturality (f : C(X, Y)) n c :
    TopologicalSingular.map f n (subdivide n c) = subdivide n (TopologicalSingular.map f n c) :=
  fromModel_naturality (model n) f c

end FiniteChains.SingularSubdivision

namespace FiniteChains.AffineVertexChains

open Set Topology VertexChains
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} (hA : Convex ℝ A)

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Iterated subdivision agrees with the explicit affine models -/

def simplexLinearMap {n : ℕ} (v : Vertices A n) : (Fin (n + 1) → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i).val

theorem simplexLinearMap_apply {n : ℕ} (v : Vertices A n) z :
    simplexLinearMap v z = ∑ i, z i • (v i).val := by
  simp [simplexLinearMap]

include hA in
theorem simplexLinearMap_mapsTo {n : ℕ} (v : Vertices A n) :
    MapsTo (simplexLinearMap v) (TopologicalSingular.Domain n) A := by
  intro z hz
  rw [simplexLinearMap_apply]
  exact (affineEval hA v ⟨z, hz⟩).property

theorem restriction_simplexLinearMap {n : ℕ} (v : Vertices A n) :
    restriction (simplexLinearMap v) (simplexLinearMap_mapsTo hA v) = affineEval hA v := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact simplexLinearMap_apply v z.val

theorem affineEval_vertex {n : ℕ} (v : Vertices A n) i :
    affineEval hA v (stdSimplex.vertex i) = v i := by
  simp [affineEval]

theorem affineEval_vertices {n : ℕ} v : affineEval hA v ∘ standardVertices n = v := by
  funext i
  exact affineEval_vertex hA v i

theorem subdivide_realize n c :
    SingularSubdivision.subdivide n (realize hA n c) = realize hA n (subdivide (center hA) n c) := by
  have he : (SingularSubdivision.subdivide n).comp (realize hA n) =
      (realize hA n).comp (subdivide (center hA) n) := by
    apply VertexChains.linearMap_ext_basis
    intro v
    simp only [LinearMap.comp_apply, realize_single, SingularSubdivision.subdivide_single, one_smul]
    have hn := realize_subdivide_naturality (convex_stdSimplex ℝ (Fin (n + 1))) hA
      (simplexLinearMap v) (simplexLinearMap_mapsTo hA v) n (Finsupp.single (standardVertices n) 1)
    rw [restriction_simplexLinearMap, VertexChains.map_single, affineEval_vertices] at hn
    exact hn
  exact DFunLike.congr_fun he c

theorem iterated_subdivide_realize k n c :
    ((SingularSubdivision.subdivide n)^[k]) (realize hA n c) =
      realize hA n (((subdivide (center hA) n)^[k]) c) := by
  induction k <;> simp_all [Function.iterate_succ_apply', subdivide_realize]

end FiniteChains.AffineVertexChains

namespace FiniteChains.SingularSubdivision

open TopologicalSingular AffineVertexChains
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem iterated_subdivide_naturality (f : C(X, Y)) k n c :
    TopologicalSingular.map f n (((subdivide n)^[k]) c) =
      ((subdivide n)^[k]) (TopologicalSingular.map f n c) := by
  induction k <;> simp_all [Function.iterate_succ_apply', subdivide_naturality]

theorem iterated_subdivide_single_model k n (σ : Simplex X n) :
    ((subdivide n)^[k]) (Finsupp.single σ 1) =
      TopologicalSingular.map σ n
        (realize (convex_stdSimplex ℝ (Fin (n + 1))) n
          (((VertexChains.subdivide (center (convex_stdSimplex ℝ (Fin (n + 1)))) n)^[k]) (generator n))) := by
  have hg : Finsupp.single σ 1 =
      TopologicalSingular.map σ n (realize (convex_stdSimplex ℝ (Fin (n + 1))) n (generator n)) := by
    rw [generator, realize_single, affineEval_standardVertices, map_single]
    rfl
  conv_lhs => rw [hg]
  rw [← iterated_subdivide_naturality, iterated_subdivide_realize]

end FiniteChains.SingularSubdivision

namespace FiniteChains.AffineVertexChains

open Set Topology VertexChains
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} (hA : Convex ℝ A)

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Convex carriers and barycenter distance estimates -/

theorem affineEval_mem_of_vertices {S : Set E} (hS : Convex ℝ S) {n : ℕ}
    v (hv : ∀ i, (v i).val ∈ S) (z : TopologicalSingular.Domain n) :
    (affineEval hA v z).val ∈ S :=
  hS.sum_mem (fun i _ => z.property.1 i) z.property.2 fun i _ => hv i

theorem center_mem_of_vertices {S : Set E} (hS : Convex ℝ S) n
    v (hv : ∀ i, (v i).val ∈ S) : (center hA n v).val ∈ S :=
  affineEval_mem_of_vertices hA hS v hv stdSimplex.barycenter

theorem subdivide_mem_convex_carrier {S : Set E} (hS : Convex ℝ S) n
    {c : VertexChains.Chain A n} (hc : c ∈ carried {x : A | x.val ∈ S} n) :
    subdivide (center hA) n c ∈ carried {x : A | x.val ∈ S} n :=
  subdivide_mem_carried (center hA) _ (fun n v hv => center_mem_of_vertices hA hS n v hv) n hc

theorem subdivide_vertices_mem_convexHull {n : ℕ} v
    {w : Vertices A n} (hw : w ∈ (subdivide (center hA) n (Finsupp.single v 1)).support) i :
    (w i).val ∈ convexHull ℝ (Set.range fun j => (v j).val) := by
  have hc := subdivide_mem_convex_carrier hA (convex_convexHull ℝ _) n
    (single_mem_carried {x : A | x.val ∈ convexHull ℝ (Set.range fun j => (v j).val)} v 1
      fun j => subset_convexHull ℝ _ ⟨j, rfl⟩)
  exact hc hw i

def shrink (n : ℕ) := (n : ℝ) / (n + 1)

theorem shrink_nonneg n : 0 ≤ shrink n := by unfold shrink; positivity

theorem shrink_lt_one n : shrink n < 1 := (div_lt_one (by positivity)).mpr (by linarith)

theorem center_dist_vertex_le {n : ℕ} v D
    (hD : ∀ i j, dist (v i).val (v j).val ≤ D) j :
    dist (center hA n v).val (v j).val ≤ shrink n * D := by
  let a : ℝ := (n + 1 : ℕ)⁻¹
  have ha : 0 ≤ a := by positivity
  have hsum : ∑ i : Fin (n + 1), a = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a]
    exact mul_inv_cancel₀ (by positivity)
  have hv : (center hA n v).val - (v j).val = ∑ i, a • ((v i).val - (v j).val) := by
    rw [center_val]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    rfl
  have hd : (∑ i : Fin (n + 1), dist (v i).val (v j).val) ≤ n * D := by
    calc
      _ = ∑ i ∈ Finset.univ.erase j, dist (v i).val (v j).val := by
        simp
      _ ≤ ∑ _i ∈ Finset.univ.erase j, D := Finset.sum_le_sum fun i _ => hD i j
      _ = _ := by simp
  rw [dist_eq_norm, hv]
  calc
    _ ≤ ∑ i, ‖a • ((v i).val - (v j).val)‖ := norm_sum_le ..
    _ = a * ∑ i, dist (v i).val (v j).val := by
      simp_all [norm_smul, Real.norm_eq_abs, abs_of_nonneg, dist_eq_norm, Finset.mul_sum]
    _ ≤ a * (n * D) := mul_le_mul_of_nonneg_left hd ha
    _ = shrink n * D := by simp only [a, shrink, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; ring

theorem center_dist_convexHull_le {n : ℕ} v D
    (hD : ∀ i j, dist (v i).val (v j).val ≤ D) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range fun j => (v j).val)) :
    dist (center hA n v).val x ≤ shrink n * D := by
  obtain ⟨y, ⟨j, rfl⟩, hj⟩ := convexHull_exists_dist_ge hx (center hA n v).val
  rw [dist_comm] at hj
  exact hj.trans (by simpa only [dist_comm] using center_dist_vertex_le hA v D hD j)

theorem affineEval_dist_le {n : ℕ} v D
    (hD : ∀ i j, dist (v i).val (v j).val ≤ D) (z w : TopologicalSingular.Domain n) :
    dist (affineEval hA v z).val (affineEval hA v w).val ≤ D := by
  have hm t :=
    affineEval_mem_of_vertices hA (convex_convexHull ℝ (Set.range fun j => (v j).val)) v
      (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩) t
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := convexHull_exists_dist_ge2 (hm z) (hm w)
  grind

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Barycentric subdivision strictly decreases mesh -/

def MeshBound {n : ℕ} (v : Vertices A n) D :=
  ∀ i j, dist (v i).val (v j).val ≤ D

def meshChains n (D : ℝ) : Submodule ℤ (VertexChains.Chain A n) :=
  Finsupp.supported ℤ ℤ {v | MeshBound v D}

theorem shrink_le_succ n : shrink n ≤ shrink (n + 1) := by
  simp only [shrink, Nat.cast_add, Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem subdivide_single_mem_mesh n v D (hD₀ : 0 ≤ D)
    (hD : MeshBound v D) :
    subdivide (center hA) n (Finsupp.single v 1) ∈ meshChains n (shrink n * D) := by
  induction n generalizing D with
  | zero =>
    rw [subdivide_zero]
    refine Finsupp.single_mem_supported ℤ 1 ?_
    intro i j
    have hij : i = j := by omega
    rw [hij, dist_self]
    simp [shrink]
  | succ n ih =>
    rw [subdivide_succ_single, one_smul, VertexChains.boundary_single]
    simp only [map_sum, map_zsmul]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply map_mem_of_supported
      {w : Vertices A n | (∀ j, (w j).val ∈ convexHull ℝ (Set.range fun j => (v j).val)) ∧
        MeshBound w (shrink n * D)} _ (cone (center hA (n + 1) v) n) ?_ ?_
    · intro w hw
      rw [cone_single]
      refine Finsupp.single_mem_supported ℤ 1 ?_
      intro a b
      refine Fin.cases ?_ (fun a => ?_) a
      · refine Fin.cases ?_ (fun b => ?_) b
        · simpa only [dist_self] using mul_nonneg (shrink_nonneg (n + 1)) hD₀
        · exact center_dist_convexHull_le hA v D hD (hw.1 b)
      · refine Fin.cases ?_ (fun b => ?_) b
        · rw [dist_comm]
          exact center_dist_convexHull_le hA v D hD (hw.1 a)
        · exact (hw.2 a b).trans (mul_le_mul_of_nonneg_right (shrink_le_succ n) hD₀)
    · intro w hw
      refine ⟨?_, (ih (face i v) D hD₀ fun a b => hD (i.succAbove a) (i.succAbove b)) hw⟩
      intro j
      apply convexHull_mono ?_ (subdivide_vertices_mem_convexHull hA (face i v) hw j)
      rintro x ⟨k, rfl⟩
      exact ⟨i.succAbove k, rfl⟩

theorem subdivide_mem_mesh n D (hD₀ : 0 ≤ D) {c : VertexChains.Chain A n}
    (hc : c ∈ meshChains n D) : subdivide (center hA) n c ∈ meshChains n (shrink n * D) :=
  map_mem_of_supported _ _ (subdivide (center hA) n)
    (fun v hv => subdivide_single_mem_mesh hA n v D hD₀ hv) hc

theorem iterated_subdivide_mem_mesh k n D (hD₀ : 0 ≤ D) {c : VertexChains.Chain A n}
    (hc : c ∈ meshChains n D) :
    ((subdivide (center hA) n)^[k]) c ∈ meshChains n ((shrink n) ^ k * D) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have he := subdivide_mem_mesh hA n ((shrink n) ^ k * D)
      (mul_nonneg (pow_nonneg (shrink_nonneg n) k) hD₀) ih
    grind

end FiniteChains.AffineVertexChains

namespace FiniteChains.SingularSubdivision

section

open Set Topology TopologicalSingular AffineVertexChains
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Sufficient subdivision makes every singular chain small -/

def smallChains (U : ι → Set X) n : Submodule ℤ (Chain X n) :=
  Finsupp.supported ℤ ℤ {σ | ∃ i, ∀ z, σ z ∈ U i}

theorem single_mem_small (U : ι → Set X) n σ r
    (hσ : ∃ i, ∀ z, σ z ∈ U i) : Finsupp.single σ r ∈ smallChains U n :=
  Finsupp.single_mem_supported ℤ r hσ

theorem boundary_mem_small (U : ι → Set X) n {c : Chain X (n + 1)}
    (hc : c ∈ smallChains U (n + 1)) : boundary n c ∈ smallChains U n := by
  apply VertexChains.map_mem_of_supported _ _ (boundary n) ?_ hc
  rintro σ ⟨j, hj⟩
  rw [boundary_single]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact single_mem_small U n _ 1 ⟨j, fun z => hj _⟩

theorem push_mem_small (U : ι → Set X) {k : ℕ} (σ : Simplex X k)
    (hσ : ∃ i, ∀ z, σ z ∈ U i) l c :
    TopologicalSingular.map σ l c ∈ smallChains U l := by
  obtain ⟨j, hj⟩ := hσ
  induction c using Finsupp.induction with
  | zero => simp
  | single_add τ r c _ _ ih =>
    simpa using Submodule.add_mem _ (single_mem_small U l _ r ⟨j, fun z => hj (τ z)⟩) ih

theorem fromModel_mem_small (U : ι → Set X) {k l : ℕ} m
    {c : Chain X k} (hc : c ∈ smallChains U k) : fromModel m c ∈ smallChains U l := by
  apply VertexChains.map_mem_of_supported _ _ (fromModel m) ?_ hc
  intro σ hσ
  simpa [fromModel_single] using push_mem_small U σ hσ l m

theorem subdivide_mem_small (U : ι → Set X) n {c : Chain X n}
    (hc : c ∈ smallChains U n) : subdivide n c ∈ smallChains U n :=
  fromModel_mem_small U (model n) hc

theorem homotopy_mem_small (U : ι → Set X) n {c : Chain X n}
    (hc : c ∈ smallChains U n) : homotopy n c ∈ smallChains U (n + 1) :=
  fromModel_mem_small U (homotopyModel n) hc

theorem iterated_subdivide_mem_small (U : ι → Set X) k n {c : Chain X n}
    (hc : c ∈ smallChains U n) : ((subdivide n)^[k]) c ∈ smallChains U n := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact subdivide_mem_small U n ih

theorem iterated_subdivide_small_of_le (U : ι → Set X) {k l : ℕ} (hkl : k ≤ l)
    n {c : Chain X n} (hc : ((subdivide n)^[k]) c ∈ smallChains U n) :
    ((subdivide n)^[l]) c ∈ smallChains U n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact iterated_subdivide_mem_small U a n hc

theorem standardVertices_mesh n : MeshBound (standardVertices n) 1 := fun i j => (Metric.dist_le_diam_of_mem (bounded_stdSimplex (Fin (n + 1)))
    (standardVertices n i).property (standardVertices n j).property).trans diam_stdSimplex_le

theorem exists_subdivision_small_single (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    n σ (hcover : ∀ z, ∃ i, σ z ∈ U i) :
    ∃ k, ((subdivide n)^[k]) (Finsupp.single σ 1) ∈ smallChains U n := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    isCompact_univ
    (fun i => (hU i).preimage σ.continuous)
    (by
      intro z _
      obtain ⟨i, hi⟩ := hcover z
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one n)
  refine ⟨k, ?_⟩
  rw [iterated_subdivide_single_model]
  apply VertexChains.map_mem_of_supported {v | MeshBound v ((shrink n) ^ k * 1)} (smallChains U n)
    ((TopologicalSingular.map σ n).comp (realize (convex_stdSimplex ℝ (Fin (n + 1))) n)) ?_ ?_
  · intro v hv
    rw [LinearMap.comp_apply, realize_single, map_single]
    obtain ⟨i, hi⟩ := hball (affineEval (convex_stdSimplex ℝ (Fin (n + 1))) v (stdSimplex.vertex 0))
      (Set.mem_univ _)
    apply single_mem_small
    refine ⟨i, fun z => hi ?_⟩
    change dist (affineEval (convex_stdSimplex ℝ (Fin (n + 1))) v z)
      (affineEval (convex_stdSimplex ℝ (Fin (n + 1))) v (stdSimplex.vertex 0)) < δ
    exact (affineEval_dist_le _ v _ hv z (stdSimplex.vertex 0)).trans_lt (by simpa using hk)
  · exact iterated_subdivide_mem_mesh (convex_stdSimplex ℝ (Fin (n + 1))) k n 1 zero_le_one
      (Finsupp.single_mem_supported ℤ 1 (standardVertices_mesh n))

theorem exists_subdivision_small (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n c :
    ∃ k, ((subdivide n)^[k]) c ∈ smallChains U n := by
  choose K hK using fun σ : Simplex X n => exists_subdivision_small_single U hU n σ fun z => hcover (σ z)
  let N := c.support.sup K
  refine ⟨N, ?_⟩
  rw [← Module.End.pow_apply]
  apply VertexChains.map_mem_of_supported c.support (smallChains U n)
    ((subdivide n) ^ N) ?_ fun _ h => h
  intro σ hσ
  rw [Module.End.pow_apply]
  exact iterated_subdivide_small_of_le U (Finset.le_sup hσ) n (hK σ)

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSingular Set
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### The small singular subcomplex and its quotient -/

def smallBoundary (U : ι → Set X) n :=
  ((boundary n).comp (smallChains U (n + 1)).subtype).codRestrict _
    fun c => boundary_mem_small U n c.property

theorem smallBoundary_squared (U : ι → Set X) n :
    (smallBoundary U n).comp (smallBoundary U (n + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact boundary_boundary n c.val

end

open Set Topology TopologicalSingular
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Small representatives and small fillings of singular cycles -/

theorem iterated_subdivide_zero k n : ((subdivide (X := X) n)^[k]) 0 = 0 := by
  simp

theorem iterated_subdivide_boundary k n (c : Chain X (n + 1)) :
    ((subdivide n)^[k]) (boundary n c) = boundary n (((subdivide (n + 1))^[k]) c) := by
  induction k <;> simp_all [Function.iterate_succ_apply', subdivide_boundary]

def iteratedHomotopy n : ℕ → Chain X n →ₗ[ℤ] Chain X (n + 1)
  | 0 => 0
  | k + 1 => (homotopy n).comp ((subdivide n) ^ k) + iteratedHomotopy n k

theorem iteratedHomotopy_zero n (c : Chain X n) : iteratedHomotopy n 0 c = 0 := rfl

theorem iteratedHomotopy_succ n k (c : Chain X n) :
    iteratedHomotopy n (k + 1) c = homotopy n (((subdivide n)^[k]) c) + iteratedHomotopy n k c := by
  simp [iteratedHomotopy, Module.End.pow_apply]

theorem iteratedHomotopy_identity_succ k n (c : Chain X (n + 1)) :
    boundary (n + 1) (iteratedHomotopy (n + 1) k c) + iteratedHomotopy n k (boundary n c) =
      ((subdivide (n + 1))^[k]) c - c := by
  induction k with
  | zero => simp [iteratedHomotopy_zero, Function.iterate_zero_apply]
  | succ k ih =>
    rw [iteratedHomotopy_succ, iteratedHomotopy_succ, map_add, iterated_subdivide_boundary]
    calc
      _ = (boundary (n + 1) (homotopy (n + 1) (((subdivide (n + 1))^[k]) c)) +
            homotopy n (boundary n (((subdivide (n + 1))^[k]) c))) +
          (boundary (n + 1) (iteratedHomotopy (n + 1) k c) +
            iteratedHomotopy n k (boundary n c)) := by abel
      _ = (subdivide (n + 1) (((subdivide (n + 1))^[k]) c) - ((subdivide (n + 1))^[k]) c) +
          (((subdivide (n + 1))^[k]) c - c) := by simp_all [homotopy_identity_succ]
      _ = _ := by rw [Function.iterate_succ_apply']; abel

theorem iteratedHomotopy_mem_small (U : ι → Set X) k n {c : Chain X n}
    (hc : c ∈ smallChains U n) : iteratedHomotopy n k c ∈ smallChains U (n + 1) := by
  induction k with
  | zero => exact Submodule.zero_mem _
  | succ k ih =>
    rw [iteratedHomotopy_succ]
    exact Submodule.add_mem _ (homotopy_mem_small U n (iterated_subdivide_mem_small U k n hc)) ih

variable (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) in
include hU hcover in
theorem exists_small_cycle_representative n c (hc : boundary n c = 0) :
    ∃ d : Chain X (n + 1), d ∈ smallChains U (n + 1) ∧ boundary n d = 0 ∧
      d - c ∈ LinearMap.range (boundary (n + 1)) := by
  obtain ⟨k, hk⟩ := exists_subdivision_small U hU hcover (n + 1) c
  refine ⟨_, hk, ?_, iteratedHomotopy (n + 1) k c, ?_⟩
  · rw [← iterated_subdivide_boundary, hc, iterated_subdivide_zero]
  · simpa only [hc, map_zero, add_zero] using iteratedHomotopy_identity_succ k n c

end FiniteChains.SingularSubdivision

namespace FiniteChains.TopologicalSingular

section

open Set Topology
variable {X : Type u}

section
variable [TopologicalSpace X]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Relative singular chains of an actual topological pair -/

def inclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem simplexMap_inclusion_injective (A : Set X) n :
    Function.Injective (simplexMap (inclusion A) n) := by
  intro σ τ he
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact DFunLike.congr_fun he z

theorem map_inclusion_injective (A : Set X) n : Function.Injective (map (inclusion A) n) := Finsupp.mapDomain_injective (simplexMap_inclusion_injective A n)

def subChains (A : Set X) n :=
  LinearMap.range (map (inclusion A) n)

theorem boundary_mem_subChains A n {c : Chain X (n + 1)}
    (hc : c ∈ subChains A (n + 1)) : boundary n c ∈ subChains A n := by
  obtain ⟨b, rfl⟩ := hc
  exact ⟨boundary n b, map_boundary (inclusion A) n b⟩

theorem subChains_mono {A B : Set X} (h : A ⊆ B) n : subChains A n ≤ subChains B n := by
  let j : C(A, B) := ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩
  rintro _ ⟨c, rfl⟩
  refine ⟨map j n c, ?_⟩
  have he : (inclusion B).comp j = inclusion A := rfl
  have hm := DFunLike.congr_fun (map_comp j (inclusion B) n) c
  simp_all

end

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Functorial relative singular chains for maps of topological pairs -/

variable {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
theorem single_mem_subChains (A : Set X) n σ r
    (hσ : ∀ z, σ z ∈ A) : Finsupp.single σ r ∈ subChains A n := by
  let τ : Simplex A n := ⟨fun z => ⟨σ z, hσ z⟩, σ.continuous.subtype_mk _⟩
  refine ⟨Finsupp.single τ r, ?_⟩
  rw [map_single]
  rfl

end

variable {X : Type u} [TopologicalSpace X]

/-- Subspace chains are precisely chains whose basis simplices stay in the subspace. -/
theorem subChains_eq_supported A n :
    subChains A n = Finsupp.supported ℤ ℤ {σ : Simplex X n | ∀ z, σ z ∈ A} := by
  apply le_antisymm
  · rintro c ⟨b, rfl⟩
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b c hb hc => simpa using Submodule.add_mem _ hb hc
    | single σ r =>
      rw [map_single]
      exact Finsupp.single_mem_supported ℤ r fun z => (σ z).property
  · intro c hc
    have he := VertexChains.map_mem_of_supported
      {σ : Simplex X n | ∀ z, σ z ∈ A} (subChains A n) LinearMap.id 
      (fun σ hσ => single_mem_subChains A n σ 1 hσ) hc
    exact he

theorem single_mem_range_subChains {n : ℕ} (σ : Simplex X n) r :
    Finsupp.single σ r ∈ subChains (Set.range σ) n :=
  single_mem_subChains _ _ _ _ fun z => ⟨z, rfl⟩

/-- A map carried by each basis simplex preserves every subspace chain module. -/
theorem carried_linearMap_mem_subChains {n k : ℕ} (f : Chain X n →ₗ[ℤ] Chain X k)
    (hf : ∀ σ : Simplex X n, f (Finsupp.single σ 1) ∈ subChains (Set.range σ) k)
    A {c : Chain X n} (hc : c ∈ subChains A n) : f c ∈ subChains A k := by
  rw [subChains_eq_supported] at hc
  apply VertexChains.map_mem_of_supported _ _ f ?_ hc
  intro σ hσ
  exact subChains_mono (by rintro _ ⟨z, rfl⟩; exact hσ z) k (hf σ)

end FiniteChains.TopologicalSingular

namespace FiniteChains.SingularSubdivision

open TopologicalSingular
variable {X : Type u} [TopologicalSpace X]

theorem fromModel_mem_subChains A {k l : ℕ} m
    {c : Chain X k} (hc : c ∈ subChains A k) : fromModel m c ∈ subChains A l := by
  obtain ⟨b, rfl⟩ := hc
  exact ⟨fromModel m b, fromModel_naturality m (inclusion A) b⟩

theorem iterated_subdivide_mem_subChains A k n
    {c : Chain X n} (hc : c ∈ subChains A n) :
    ((subdivide n)^[k]) c ∈ subChains A n := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fromModel_mem_subChains A (model n) ih

theorem iteratedHomotopy_mem_subChains A k n
    {c : Chain X n} (hc : c ∈ subChains A n) :
    iteratedHomotopy n k c ∈ subChains A (n + 1) := by
  induction k with
  | zero => exact Submodule.zero_mem _
  | succ k ih =>
    rw [iteratedHomotopy_succ]
    exact Submodule.add_mem _
      (fromModel_mem_subChains A (homotopyModel n) (iterated_subdivide_mem_subChains A k n hc)) ih

variable {ι : Type v}

structure SmallRefinementStage (U : ι → Set X) (n : ℕ) where
  smallMap : Chain X n →ₗ[ℤ] Chain X n
  homotopyMap : Chain X n →ₗ[ℤ] Chain X (n + 1)
  small : ∀ c, smallMap c ∈ smallChains U n
  small_support : ∀ σ : Simplex X n,
    smallMap (Finsupp.single σ 1) ∈ subChains (Set.range σ) n
  homotopy_support : ∀ σ : Simplex X n,
    homotopyMap (Finsupp.single σ 1) ∈ subChains (Set.range σ) (n + 1)
  on_boundary : ∀ c : Chain X (n + 1),
    boundary n (homotopyMap (boundary n c)) = boundary n c - smallMap (boundary n c)

theorem all_zero_chains_small (U : ι → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    c : c ∈ smallChains U 0 := by
  induction c using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add c d hc hd => exact Submodule.add_mem _ hc hd
  | single σ r =>
    obtain ⟨i, hi⟩ := hcover (σ (stdSimplex.vertex 0))
    apply single_mem_small U 0 σ r
    refine ⟨i, fun z => ?_⟩
    letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    rwa [show z = stdSimplex.vertex 0 from Subsingleton.elim ..]

def smallRefinementStageZero (U : ι → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) :
    SmallRefinementStage U 0 where
  smallMap := LinearMap.id
  homotopyMap := 0
  small := all_zero_chains_small U hcover
  small_support σ := single_mem_range_subChains σ 1
  homotopy_support _ := Submodule.zero_mem _
  on_boundary _ := by simp

/-- Correct the boundary first, then subdivide. The correction and homotopy stay
inside the image of the original simplex. -/
theorem smallRefinementStep_exists (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n : ℕ} (s : SmallRefinementStage U n)
    (σ : Simplex X (n + 1)) :
    ∃ d : Chain X (n + 1), ∃ h : Chain X (n + 2),
      d ∈ smallChains U (n + 1) ∧ d ∈ subChains (Set.range σ) (n + 1) ∧
      h ∈ subChains (Set.range σ) (n + 2) ∧
      boundary (n + 1) h = Finsupp.single σ 1 - d - s.homotopyMap (boundary n (Finsupp.single σ 1)) := by
  let c := Finsupp.single σ 1 - s.homotopyMap (boundary n (Finsupp.single σ 1))
  have hc :=
    Submodule.sub_mem _ (single_mem_range_subChains σ 1)
      (carried_linearMap_mem_subChains s.homotopyMap s.homotopy_support _
        (boundary_mem_subChains _ n (single_mem_range_subChains σ 1)))
  have hbc : boundary n c = s.smallMap (boundary n (Finsupp.single σ 1)) := by
    dsimp only [c]
    rw [map_sub, s.on_boundary]
    abel
  have hsmallbc : boundary n c ∈ smallChains U n := by
    rw [hbc]
    exact s.small _
  obtain ⟨k, hk⟩ := exists_subdivision_small U hU hcover (n + 1) c
  refine ⟨((subdivide (n + 1))^[k]) c - iteratedHomotopy n k (boundary n c),
    -iteratedHomotopy (n + 1) k c,
    Submodule.sub_mem _ hk (iteratedHomotopy_mem_small U k n hsmallbc),
    Submodule.sub_mem _ (iterated_subdivide_mem_subChains _ k (n + 1) hc)
      (iteratedHomotopy_mem_subChains _ k n (boundary_mem_subChains _ n hc)),
    Submodule.neg_mem _ (iteratedHomotopy_mem_subChains _ k (n + 1) hc), ?_⟩
  have he := eq_sub_of_add_eq (iteratedHomotopy_identity_succ k n c)
  rw [map_neg, he]
  dsimp only [c]
  abel

def smallRefinementNextMap (U : ι → Set X) hU
    hcover {n : ℕ} (s : SmallRefinementStage U n) :=
  Finsupp.linearCombination ℤ fun σ => (smallRefinementStep_exists U hU hcover s σ).choose

def smallRefinementNextHomotopy (U : ι → Set X) hU
    hcover {n : ℕ} (s : SmallRefinementStage U n) :=
  Finsupp.linearCombination ℤ
    fun σ => (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose

theorem smallRefinementNextHomotopy_identity (U : ι → Set X) hU
    hcover {n : ℕ} s
    c :
    boundary (n + 1) (smallRefinementNextHomotopy U hU hcover s c) =
      c - smallRefinementNextMap U hU hcover s c - s.homotopyMap (boundary n c) := by
  have he : (boundary (n + 1)).comp (smallRefinementNextHomotopy U hU hcover s) =
      LinearMap.id - smallRefinementNextMap U hU hcover s -
        s.homotopyMap.comp (boundary n) := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      smallRefinementNextHomotopy, smallRefinementNextMap,
      Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
    exact (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.2.2.2
  exact DFunLike.congr_fun he c

def smallRefinementStageNext (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n : ℕ} (s : SmallRefinementStage U n) :
    SmallRefinementStage U (n + 1) where
  smallMap := smallRefinementNextMap U hU hcover s
  homotopyMap := smallRefinementNextHomotopy U hU hcover s
  small c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simpa using Submodule.add_mem _ hc hd
    | single σ r =>
      simpa [smallRefinementNextMap] using Submodule.smul_mem _ r (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.1
  small_support σ := by
    simpa [smallRefinementNextMap] using (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.2.1
  homotopy_support σ := by
    simpa [smallRefinementNextHomotopy] using (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.2.2.1
  on_boundary c := by
    simp [smallRefinementNextHomotopy_identity, boundary_boundary]

def smallRefinementStage (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) : (n : ℕ) → SmallRefinementStage U n
  | 0 => smallRefinementStageZero U hcover
  | n + 1 => smallRefinementStageNext U hU hcover (smallRefinementStage U hU hcover n)

def smallRefinement (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n :=
  (smallRefinementStage U hU hcover n).smallMap

def smallRefinementHomotopy (U : ι → Set X) hU
    hcover n :=
  (smallRefinementStage U hU hcover n).homotopyMap

theorem smallRefinementHomotopy_identity (U : ι → Set X) hU
    hcover n c :
    boundary (n + 1) (smallRefinementHomotopy U hU hcover (n + 1) c) =
      c - smallRefinement U hU hcover (n + 1) c -
        smallRefinementHomotopy U hU hcover n (boundary n c) :=
  smallRefinementNextHomotopy_identity U hU hcover (smallRefinementStage U hU hcover n) c

theorem smallRefinement_boundary (U : ι → Set X) hU
    hcover n c :
    boundary n (smallRefinement U hU hcover (n + 1) c) =
      smallRefinement U hU hcover n (boundary n c) := by
  have he := congrArg (boundary n) (smallRefinementHomotopy_identity U hU hcover n c)
  rw [boundary_boundary, map_sub, map_sub, smallRefinementHomotopy,
    (smallRefinementStage U hU hcover n).on_boundary] at he
  change 0 = boundary n c - boundary n (smallRefinement U hU hcover (n + 1) c) -
    (boundary n c - smallRefinement U hU hcover n (boundary n c)) at he
  linear_combination (norm := abel) he

theorem smallRefinement_mem_small (U : ι → Set X) hU
    hcover n c :
    smallRefinement U hU hcover n c ∈ smallChains U n :=
  (smallRefinementStage U hU hcover n).small c

/-- Refinement preserves every subspace, even though the subdivision count may
depend on the individual simplex. -/
theorem smallRefinement_support (U : ι → Set X) hU
    hcover n A {c : Chain X n}
    (hc : c ∈ subChains A n) : smallRefinement U hU hcover n c ∈ subChains A n :=
  carried_linearMap_mem_subChains _ (smallRefinementStage U hU hcover n).small_support A hc

end FiniteChains.SingularSubdivision
