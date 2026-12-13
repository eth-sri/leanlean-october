module

public import RequestProject.SurfaceComplex

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
universe u
open scoped Classical

namespace FiniteChains.Davis

section

open RACG Mirror Comb
variable {V : Type} [DecidableEq V]

section
variable {A : CommRel V}

/-! Actual oriented edge subdivisions of quotient cubes. -/

def cubePositiveVertex (c : QCube A) : QCube A :=
  ⟨∅, c.sgn, by simp [IsSimplex], fun _ h => by simp at h⟩

def cubeNegativeVertex (c : QCube A) (v : V) : QCube A :=
  ⟨∅, Function.update c.sgn v 1, by simp [IsSimplex],
    fun _ h => by simp at h⟩

theorem cubePositiveVertex_lt (c : QCube A) v (hv : v ∈ c.spx) :
    cubePositiveVertex c < c := by
  refine lt_of_le_of_ne ⟨Finset.empty_subset _, fun _ _ => rfl⟩ ?_
  intro h
  have hs : c.spx = ∅ := (congrArg QCube.spx h).symm
  simp_all

theorem cubeNegativeVertex_lt (c : QCube A) v (hv : v ∈ c.spx) :
    cubeNegativeVertex c v < c := by
  refine lt_of_le_of_ne ⟨Finset.empty_subset _, ?_⟩ ?_
  · intro w hw
    have hne : w ≠ v := fun h => hw (h.symm ▸ hv)
    exact Function.update_of_ne hne ..
  · intro h
    have hs : c.spx = ∅ := (congrArg QCube.spx h).symm
    simp_all

/-- The two strict radial half-edges in the chosen free direction. -/
def cubeEdgeSubdivision (c : QCube A) v (hv : v ∈ c.spx) :
    (strictOrderCx (QCube A)).E →₀ ℤ :=
  Finsupp.single ⟨(cubeNegativeVertex c v, c), cubeNegativeVertex_lt c v hv⟩ 1 -
    Finsupp.single ⟨(cubePositiveVertex c, c), cubePositiveVertex_lt c v hv⟩ 1

/-- This actual subdivision has the positive endpoint minus the negative endpoint as boundary. -/
theorem cubeEdgeSubdivision_boundary c v hv :
    Comb.bdry1 (strictOrderCx (QCube A)) (cubeEdgeSubdivision c v hv) =
      Finsupp.single (cubePositiveVertex c) 1 - Finsupp.single (cubeNegativeVertex c v) 1 := by
  simp only [cubeEdgeSubdivision, map_sub, Comb.bdry1_single, one_smul]
  simp [strictOrderCx]

theorem cubeEndpoints_ne (c : QCube A) v (hv : v ∈ c.spx) :
    cubeNegativeVertex c v ≠ cubePositiveVertex c := by
  intro h
  have he := congrArg (fun d : QCube A => d.sgn v) h
  have hv0 := c.sgn_eq_zero v hv
  simp_all [cubeNegativeVertex, cubePositiveVertex]

/-- For a genuine one-dimensional cube these are its actual oriented subdivided edges. -/
def oneCubeSubdivision (c : QCube A) v (hs : c.spx = {v}) :=
  cubeEdgeSubdivision c v (by simp_all)

theorem oneCubeSubdivision_boundary c v hs :
    Comb.bdry1 (strictOrderCx (QCube A)) (oneCubeSubdivision c v hs) =
      Finsupp.single (cubePositiveVertex c) 1 - Finsupp.single (cubeNegativeVertex c v) 1 :=
  cubeEdgeSubdivision_boundary c v _

theorem cubeEdgeSubdivision_ne_zero (c : QCube A) v hv :
    cubeEdgeSubdivision c v hv ≠ 0 := by
  intro h
  have hb := congrArg (Comb.bdry1 (strictOrderCx (QCube A))) h
  rw [cubeEdgeSubdivision_boundary, map_zero] at hb
  have he := congrArg (fun z : QCube A →₀ ℤ => z (cubePositiveVertex c)) hb
  simp [cubeEndpoints_ne c v hv, Ne.symm] at he

theorem cubeEdgeSubdivision_filter_tgt d c v hv :
    (cubeEdgeSubdivision d v hv).filter
      fun e : (strictOrderCx (QCube A)).E => e.1.2 = c =
      if d = c then cubeEdgeSubdivision d v hv else 0 := by
  by_cases h : d = c <;> simp_all [cubeEdgeSubdivision, Finsupp.filter_single_of_pos, Finsupp.filter_single_of_neg]

/-! Faithful subdivision of finite chains on actual one-dimensional quotient cubes. -/

abbrev QEdge (A : CommRel V) := {c : QCube A // c.spx.card = 1}

def qEdgeDirection (c : QEdge A) :=
  Classical.choose (Finset.card_eq_one.mp c.2)

section

omit [DecidableEq V]

theorem qEdge_free_direction (c : QEdge A) : c.1.spx = {qEdgeDirection c} :=
  Classical.choose_spec (Finset.card_eq_one.mp c.2)

theorem qEdge_direction_unique (c : QEdge A) v (hs : c.1.spx = {v}) :
    qEdgeDirection c = v :=
  Finset.singleton_inj.mp ((qEdge_free_direction c).symm.trans hs)

end

def qEdgeSubdivision (c : QEdge A) :=
  oneCubeSubdivision c.1 (qEdgeDirection c) (qEdge_free_direction c)

theorem qEdgeSubdivision_eq (c : QEdge A) v hs :
    qEdgeSubdivision c = oneCubeSubdivision c.1 v hs := by
  have he := qEdge_direction_unique c v hs
  subst v
  rfl

def qEdgeChainSubdivision : (QEdge A →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx (QCube A)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ qEdgeSubdivision

theorem qEdgeSubdivision_ne_zero (c : QEdge A) : qEdgeSubdivision c ≠ 0 :=
  cubeEdgeSubdivision_ne_zero c.1 (qEdgeDirection c) (by simp [qEdge_free_direction])

theorem qEdgeChainSubdivision_filter_top r c :
    (qEdgeChainSubdivision r).filter
      fun e : (strictOrderCx (QCube A)).E => e.1.2 = c.1 = r c • qEdgeSubdivision c := by
  induction r using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add r s hr hs => rw [map_add, Finsupp.filter_add, hr, hs, Finsupp.add_apply, add_smul]
  | single d n =>
      rw [qEdgeChainSubdivision, Finsupp.linearCombination_single, Finsupp.filter_smul]
      change n • (cubeEdgeSubdivision d.1 (qEdgeDirection d)
        (by rw [qEdge_free_direction]; simp)).filter _ = _
      rw [cubeEdgeSubdivision_filter_tgt]
      by_cases hd : d = c
      · subst d
        simp [qEdgeSubdivision, oneCubeSubdivision]
      · have hdc : d.1 ≠ c.1 := fun h => hd (Subtype.ext h)
        simp [hd, hdc]

theorem qEdgeChainSubdivision_injective : Function.Injective (qEdgeChainSubdivision (A := A)) := by
  intro r s h
  have hz : qEdgeChainSubdivision (r - s) = 0 := by simp_all
  have hr : r - s = 0 := by
    ext c
    have he := congrArg (Finsupp.filter
      fun e : (strictOrderCx (QCube A)).E => e.1.2 = c.1) hz
    rw [qEdgeChainSubdivision_filter_top, Finsupp.filter_zero] at he
    exact (smul_eq_zero.mp he).resolve_right (qEdgeSubdivision_ne_zero c)
  exact sub_eq_zero.mp hr

end

/-! Existence of decreasing actual coordinate frames for three-dimensional cubes. -/

variable [LinearOrder V] {A : CommRel V} in
theorem qCube_three_ordered_frame (c : QCube A) (hc : c.spx.card = 3) :
    ∃ u v w : V, v < u ∧ w < v ∧ c.spx = {u, v, w} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp hc
  have perm a b d (hp : ∀ t : V, t = x ∨ t = y ∨ t = z ↔
      t = a ∨ t = b ∨ t = d) : c.spx = {a, b, d} := by
    aesop
  rcases lt_or_gt_of_ne hxy with hxy | hxy <;>
    rcases lt_or_gt_of_ne hxz with hxz | hxz <;>
    rcases lt_or_gt_of_ne hyz with hyz | hyz
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind

end

/-! Integral coefficient calculation for the six oriented faces of an ordered three-cube.
The separate geometric comparison must identify this matrix with actual cube edge cells. -/

def fixedCoordinateSign (s : ZMod 2) := if s = 0 then 1 else -1

def threeFacetBoundaryColumn (i : Fin 3 × ZMod 2) :
    (Fin 3 × ZMod 2 × ZMod 2) →₀ ℤ :=
  if i.1 = 0 then
    -Finsupp.single (0, i.2, 0) 1 + Finsupp.single (0, i.2, 1) 1 +
      Finsupp.single (1, i.2, 0) 1 - Finsupp.single (1, i.2, 1) 1
  else if i.1 = 1 then
    -Finsupp.single (0, 0, i.2) 1 + Finsupp.single (0, 1, i.2) 1 +
      Finsupp.single (2, i.2, 0) 1 - Finsupp.single (2, i.2, 1) 1
  else
    -Finsupp.single (1, 0, i.2) 1 + Finsupp.single (1, 1, i.2) 1 +
      Finsupp.single (2, 0, i.2) 1 - Finsupp.single (2, 1, i.2) 1

def threeFacetBoundaryMatrix :=
  Finsupp.linearCombination ℤ threeFacetBoundaryColumn

theorem threeFacetBoundaryMatrix_row0 r s t :
    threeFacetBoundaryMatrix r (0, s, t) =
      -fixedCoordinateSign t * r (0, s) - fixedCoordinateSign s * r (1, t) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r q hr hq => simp only [map_add, Finsupp.add_apply, hr, hq]; ring
  | single i n =>
      obtain ⟨e, u⟩ := i
      fin_cases e <;> fin_cases u <;> fin_cases s <;> fin_cases t <;>
        norm_num [threeFacetBoundaryMatrix, threeFacetBoundaryColumn, fixedCoordinateSign,
          Finsupp.single_apply, Prod.mk.injEq]

theorem threeFacetBoundaryMatrix_row1 r s t :
    threeFacetBoundaryMatrix r (1, s, t) =
      fixedCoordinateSign t * r (0, s) - fixedCoordinateSign s * r (2, t) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r q hr hq => simp only [map_add, Finsupp.add_apply, hr, hq]; ring
  | single i n =>
      obtain ⟨e, u⟩ := i
      fin_cases e <;> fin_cases u <;> fin_cases s <;> fin_cases t <;>
        norm_num [threeFacetBoundaryMatrix, threeFacetBoundaryColumn, fixedCoordinateSign,
          Finsupp.single_apply, Prod.mk.injEq]

def threeFacetOrientation (i : Fin 3 × ZMod 2) :=
  (if i.1 = 1 then -1 else 1) * fixedCoordinateSign i.2

theorem threeFacetBoundaryMatrix_kernel r
    (hr : threeFacetBoundaryMatrix r = 0) :
    ∀ i, r i = r (0, 0) * threeFacetOrientation i := by
  have h00 := congrArg (fun z : (Fin 3 × ZMod 2 × ZMod 2) →₀ ℤ => z (0, 0, 0)) hr
  have h10 := congrArg (fun z : (Fin 3 × ZMod 2 × ZMod 2) →₀ ℤ => z (1, 0, 0)) hr
  have h01 := congrArg (fun z : (Fin 3 × ZMod 2 × ZMod 2) →₀ ℤ => z (0, 1, 0)) hr
  have h02 := congrArg (fun z : (Fin 3 × ZMod 2 × ZMod 2) →₀ ℤ => z (0, 0, 1)) hr
  have h12 := congrArg (fun z : (Fin 3 × ZMod 2 × ZMod 2) →₀ ℤ => z (1, 0, 1)) hr
  simp only [threeFacetBoundaryMatrix_row0, threeFacetBoundaryMatrix_row1,
    Finsupp.zero_apply] at h00 h10 h01 h02 h12
  norm_num [fixedCoordinateSign] at h00 h10 h01 h02 h12
  rintro ⟨e, s⟩
  fin_cases e
  · fin_cases s
    · change r (0, 0) = r (0, 0) * 1
      norm_num
    · change r (0, 1) = r (0, 0) * (-1)
      norm_num
      omega
  · fin_cases s
    · change r (1, 0) = r (0, 0) * (-1)
      norm_num
      omega
    · change r (1, 1) = r (0, 0) * 1
      norm_num
      omega
  · fin_cases s
    · change r (2, 0) = r (0, 0) * 1
      norm_num
      omega
    · change r (2, 1) = r (0, 0) * (-1)
      norm_num
      omega

/-! The genuine finite oriented six-face boundary chain. -/

def threeOrientedFaces : (Fin 3 × ZMod 2) →₀ ℤ :=
  Finsupp.single (0, 0) 1 - Finsupp.single (0, 1) 1 -
  Finsupp.single (1, 0) 1 + Finsupp.single (1, 1) 1 +
  Finsupp.single (2, 0) 1 - Finsupp.single (2, 1) 1

theorem threeOrientedFaces_apply i :
    threeOrientedFaces i = threeFacetOrientation i := by
  obtain ⟨e, s⟩ := i
  fin_cases e <;> fin_cases s <;>
    norm_num [threeOrientedFaces, threeFacetOrientation, fixedCoordinateSign, Fin.ext_iff,
      Finsupp.single_apply, Prod.mk.injEq]

end FiniteChains.Davis

namespace FiniteChains

section
variable {V : Type u}

/-! ### Abstract simplicial complexes, flagness, and barycentric subdivisions -/

/-- An abstract simplicial complex on the vertex type `V`: a downward closed family of
finite subsets of `V` containing the empty face. -/
structure ASC (V : Type u) where
  /-- The family of faces. -/
  faces : Set (Finset V)
  /-- The empty simplex is a face. -/
  empty_mem : (∅ : Finset V) ∈ faces
  /-- Faces are closed under passing to subsets. -/
  down_closed : ∀ {s t : Finset V}, s ∈ faces → t ⊆ s → t ∈ faces

namespace ASC

/-- The order complex of a preorder: its faces are the finite chains. -/
def orderComplex P [Preorder P] : ASC P where
  faces := {s : Finset P | IsChain (· ≤ ·) (s : Set P)}
  empty_mem := by simp
  down_closed := by
    intro s t hs hts
    exact hs.mono (by exact_mod_cast hts)

@[simp] theorem mem_orderComplex {P : Type u} [Preorder P] {s : Finset P} :
    s ∈ (orderComplex P).faces ↔ IsChain (· ≤ ·) (s : Set P) := Iff.rfl

end ASC

end

/-! ### The cube complex `C(L)` and the fundamental cycle of Lemma 3.2 (i), (iii) -/

open Finset in
/-- The state of one coordinate of a cube of `C(L)`: either free, or fixed at `+1`, or
fixed at `-1`. -/
inductive CubeCoord
  | free : CubeCoord
  | pos : CubeCoord
  | neg : CubeCoord
  deriving DecidableEq

end FiniteChains

namespace FiniteChains.CubeCoord

open Finset in
/-- The sign of a fixed coordinate; free coordinates get the value `0`. -/
def sgn : CubeCoord → ℤ
  | .free => 0
  | .pos => 1
  | .neg => -1

end FiniteChains.CubeCoord

namespace FiniteChains

open Finset
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- A cube of the moment-angle complex: an assignment of a state to each coordinate. -/
abbrev Cube (V : Type) := V → CubeCoord

/-- The set of free coordinates of a cube; its cardinality is the dimension of the cube. -/
def freeSet (f : Cube V) := univ.filter fun v => f v = CubeCoord.free

omit [DecidableEq V] [LinearOrder V] in
@[simp] theorem mem_freeSet {f : Cube V} {v : V} : v ∈ freeSet f ↔ f v = CubeCoord.free := by
  simp [freeSet]

/-! ### The cubical boundary and the fundamental cycle -/

/-- The incidence number of the cube obtained from `g` by freeing the coordinate `j`
(which must be fixed in `g`) with its face `g`: the sign `(-1)^k·δ`, where `k` is the
position of `j` among the free coordinates of the bigger cube and `δ` is the sign at which
the coordinate `j` is fixed. -/
def incid (g : Cube V) j :=
  (-1) ^ ((freeSet g).filter fun i => i < j).card * (g j).sgn

/-- The cubical boundary operator, written on coefficient functions: the coefficient of the
cube `g` in `∂c`. -/
def bdry (c : Cube V → ℤ) := fun g =>
  ∑ j ∈ univ.filter fun j => g j ≠ CubeCoord.free,
    incid g j * c (Function.update g j CubeCoord.free)

/-- The simplicial boundary of a chain of `n`-simplices, written on coefficient functions:
the coefficient of the face `τ` in `∂o`. -/
def simpBdry (o : Finset V → ℤ) := fun τ =>
  ∑ j ∈ univ.filter fun j => j ∉ τ,
    (-1) ^ (τ.filter fun i => i < j).card * o (insert j τ)

/-- The cubical chain attached to a simplicial chain `o`: the cube with free set `σ` and
signs `ε` off `σ` gets the coefficient `o(σ)·∏_{h ∉ σ} ε_h`. -/
def cubeChain (o : Finset V → ℤ) := fun f =>
  o (freeSet f) * ∏ h ∈ univ \ freeSet f, (f h).sgn

/-- **The signed cubical chains of the moment-angle complex form a chain map**:
`∂(c_o) = c_{∂o}`.  This is the computation "every square meets exactly two three-cubes …
the two incidences at each square cancel" of Lemma 3.2, in the form valid in every degree
and for an arbitrary coefficient function. -/
theorem bdry_cubeChain (o : Finset V → ℤ) :
    bdry (cubeChain o) = cubeChain (simpBdry o) := by
  funext g
  have hindex : (univ.filter fun j => g j ≠ CubeCoord.free)
      = univ.filter fun j => j ∉ freeSet g := by
    simp
  rw [bdry, hindex, cubeChain, simpBdry, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjτ : j ∉ freeSet g := by simpa using hj
  -- the free set of the bigger cube
  have hfree : freeSet (Function.update g j CubeCoord.free) = insert j (freeSet g) := by
    ext i
    by_cases hij : i = j <;> simp [hij]
  -- the sign product over the complement of the bigger cube
  have hprodeq : ∏ h ∈ univ \ insert j (freeSet g),
      (Function.update g j CubeCoord.free h).sgn
      = ∏ h ∈ univ \ insert j (freeSet g), (g h).sgn := by
    refine Finset.prod_congr rfl ?_
    intro h hh
    have hhj : h ≠ j := by
      intro hhj; subst hhj
      simp at hh
    simp [hhj]
  -- split off the `j`-th factor
  have hsplit : ∏ h ∈ univ \ freeSet g, (g h).sgn
      = (g j).sgn * ∏ h ∈ univ \ insert j (freeSet g), (g h).sgn := by
    have hmem : j ∈ univ \ freeSet g := by simp [hjτ]
    rw [← Finset.prod_erase_mul _ _ hmem, mul_comm]
    congr 2
    ext i
    by_cases hij : i = j <;> simp [hij, hjτ]
  rw [cubeChain, hfree, hprodeq, incid, hsplit]
  ring

/-! ### Incidences: every square lies in exactly two three-cubes -/

/-- The cubes of `C(L)` having `g` as a codimension one face: those obtained from `g` by
making one further coordinate free. -/
def cofaces (L : ASC V) g :=
  ((univ.filter fun j => g j ≠ CubeCoord.free).filter
      fun j => insert j (freeSet g) ∈ L.faces).image
    fun j => Function.update g j CubeCoord.free

section

omit [LinearOrder V]

theorem mem_cofaces {L : ASC V} {g f : Cube V} :
    f ∈ cofaces L g ↔ ∃ j, g j ≠ CubeCoord.free ∧ insert j (freeSet g) ∈ L.faces ∧
      f = Function.update g j CubeCoord.free := by
  simp only [cofaces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- **Counting the cubes above a given face.**  The number of cubes of `C(L)` having `g` as
a codimension one face is the number of ways of enlarging the free set of `g` by one vertex
inside `L`. -/
theorem card_cofaces L (g : Cube V) :
    (cofaces L g).card
      = ((univ.filter fun j => j ∉ freeSet g).filter
          fun j => insert j (freeSet g) ∈ L.faces).card := by
  rw [cofaces, Finset.card_image_of_injOn]
  · simp
  · intro j hj k hk hjk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    by_contra hne
    have hval := congrFun hjk j
    simp_all

/-! ### The cubical boundary is a differential -/

theorem freeSet_update_free g (j : V) :
    freeSet (Function.update g j CubeCoord.free) = insert j (freeSet g) := by
  ext i
  by_cases hij : i = j <;> simp_all

end

/-- **A simplicial cycle gives a cubical cycle.**  For a triangulated closed oriented
surface `L` with orientation coefficients `o` the hypothesis says that `Σ_σ o(σ)·σ` is a
cycle; the conclusion is that the corresponding signed sum of top-dimensional cubes of
`C(L)` is a cycle, which is the chain used in the proof of Lemma 3.2. -/
theorem cubeChain_cycle {o : Finset V → ℤ} (ho : simpBdry o = 0) :
    bdry (cubeChain o) = 0 := by
  rw [bdry_cubeChain, ho]
  funext f
  simp [cubeChain]

/-! ### The truncated complex `M_q` and Lemma 3.2 (iii) -/

/-- The cube with free set `σ` all of whose remaining coordinates are `+1`; it is the unique
cube of `C(L)` with free set `σ` that is truncated along the cut cell `Δ_σ`. -/
def posCube (σ : Finset V) := fun v => if v ∈ σ then CubeCoord.free else CubeCoord.pos

omit [LinearOrder V] in
@[simp] theorem freeSet_posCube (σ : Finset V) : freeSet (posCube σ) = σ := by
  ext v
  simp [posCube]

omit [Fintype V] [LinearOrder V] in
theorem update_posCube σ (j : V) :
    Function.update (posCube σ) j CubeCoord.free = posCube (insert j σ) := by
  grind [posCube, Function.update_apply]

omit [LinearOrder V] in
@[simp] theorem cubeChain_posCube o (σ : Finset V) :
    cubeChain o (posCube σ) = o σ := by
  have : ∏ h ∈ univ \ σ, ((posCube σ) h).sgn = 1 := by
    refine Finset.prod_eq_one ?_
    simp_all [posCube, CubeCoord.sgn]
  simp_all [cubeChain]

/-- The sign with which the cut cell `Δ_σ` occurs in the boundary of the truncated cube
with free set `σ` and remaining coordinates `+1`. -/
def cutSign (σ : Finset V) := (-1) ^ σ.card

/-- A chain of the truncated complex: coefficients on the cubes and on the cut cells. -/
abbrev TChain V := (Cube V → ℤ) × (Finset V → ℤ)

/-- The boundary operator of the truncated complex. -/
def bdryT (x : TChain V) :=
  (bdry x.1, fun τ => cutSign τ * x.1 (posCube τ) + simpBdry x.2 τ)

/-- The cubical boundary of the cube `posCube τ`, written out. -/
theorem bdry_posCube c (τ : Finset V) :
    bdry c (posCube τ)
      = ∑ j ∈ univ.filter fun j => j ∉ τ,
          (-1) ^ (τ.filter fun i => i < j).card * c (posCube (insert j τ)) := by
  have hidx : (univ.filter fun j => (posCube τ) j ≠ CubeCoord.free)
      = univ.filter fun j => j ∉ τ := by
    simp [posCube]
  rw [bdry, hidx]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjτ : j ∉ τ := by simpa using hj
  rw [update_posCube, incid, freeSet_posCube]
  simp [posCube, hjτ, CubeCoord.sgn]

/-- **Lemma 3.2 (iii): the cut surface bounds.**  Let `o` be the fundamental cycle of an
oriented triangulated closed surface `L` (a simplicial cycle supported on the triangles).
Then the signed sum of the three-cubes of `C(L)`, viewed in the truncated complex, has
boundary equal to the fundamental cycle of the cut copy of `L`, up to sign.  In particular
the class of the cut surface vanishes in `H₂(M)`. -/
theorem cutSurface_isBoundary {o : Finset V → ℤ} (hcyc : simpBdry o = 0)
    (hsupp : ∀ σ : Finset V, σ.card ≠ 3 → o σ = 0) :
    bdryT (cubeChain o, 0) = (0, -o) := by
  refine Prod.ext ?_ ?_
  · exact cubeChain_cycle hcyc
  · funext τ
    show cutSign τ * cubeChain o (posCube τ) + simpBdry 0 τ = -o τ
    have hzero : simpBdry 0 τ = 0 := by simp [simpBdry]
    rw [hzero, add_zero, cubeChain_posCube]
    by_cases h3 : τ.card = 3
    · simp [cutSign, h3]
    · simp [hsupp τ h3]

end FiniteChains

namespace FiniteChains.Davis

section

open RACG Mirror
variable {V : Type} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! The quotient cube cells are the actual coordinate cubes used in the geometric collapse. -/

/-- Zero parity is the positive corner, consistently with the corner removed in `QOld`. -/
def qCubeToCoordinate (c : QCube A) := fun v =>
  if v ∈ c.spx then CubeCoord.free else if c.sgn v = 0 then CubeCoord.pos else CubeCoord.neg

@[simp] theorem freeSet_qCubeToCoordinate (c : QCube A) :
    freeSet (qCubeToCoordinate c) = c.spx := by
  ext v
  by_cases hv : v ∈ c.spx <;> by_cases hs : c.sgn v = 0 <;>
    simp [qCubeToCoordinate, hv, hs]

/-- The same admissible cells as the cube-poset quotient, expressed in coordinates. -/
def CoordinateCube A := {c : Cube V // IsSimplex A (freeSet c)}

def coordinateToQCube (c : CoordinateCube A) : QCube A where
  spx := freeSet c.1
  sgn v := match c.1 v with
    | CubeCoord.neg => 1
    | _ => 0
  isSimplex := c.2
  sgn_eq_zero v hv := by
    rw [mem_freeSet] at hv
    simp [hv]

@[simp] theorem coordinateToQCube_toCoordinate (c : CoordinateCube A) :
    qCubeToCoordinate (coordinateToQCube c) = c.1 := by
  funext v
  cases h : c.1 v <;> simp_all [qCubeToCoordinate, coordinateToQCube, mem_freeSet]

/-- The coordinate identification is an actual equivalence of cell sets. -/
def qCubeCoordinateEquiv : QCube A ≃ CoordinateCube A where
  toFun c := ⟨qCubeToCoordinate c, by simpa using c.isSimplex⟩
  invFun := coordinateToQCube
  left_inv c := by
    apply QCube.ext'
    · exact freeSet_qCubeToCoordinate c
    · intro v hv
      change (match qCubeToCoordinate c v with | CubeCoord.neg => 1 | _ => 0) = c.sgn v
      have hz : c.sgn v = 0 ∨ c.sgn v = 1 := by
        generalize c.sgn v = z
        revert z
        decide
      rcases hz with hz | hz <;> simp [qCubeToCoordinate, hv, hz]
  right_inv c := Subtype.ext (coordinateToQCube_toCoordinate c)

omit [Fintype V] in
/-- The positive corner cubes of the quotient are precisely the cubes meeting the cut. -/
theorem qCubeToCoordinate_sgn_zero (c : QCube A) (hc : c.sgn = 0) :
    qCubeToCoordinate c = posCube c.spx := by
  funext v
  simp_all [qCubeToCoordinate, posCube]

/-- Recover the parity sign from the actual fixed coordinate. -/
theorem qCubeToCoordinate_parity (c : QCube A) v :
    (match qCubeToCoordinate c v with | CubeCoord.neg => 1 | _ => 0) =
      c.sgn v := congrArg (fun d : QCube A => d.sgn v) (qCubeCoordinateEquiv.left_inv c)

/-- A coordinate cube is a face of another when each coordinate of the larger cube is
 free or agrees with the smaller cube. -/
def CoordinateFace (c d : Cube V) := ∀ v, d v = CubeCoord.free ∨ c v = d v

/-- The poset used in the full Davis nerve is exactly the coordinate-cube face poset. -/
theorem qCubeToCoordinate_face_iff (c d : QCube A) :
    c ≤ d ↔ CoordinateFace (qCubeToCoordinate c) (qCubeToCoordinate d) := by
  constructor
  · intro h v
    by_cases hv : v ∈ d.spx
    · simp_all [qCubeToCoordinate]
    · right
      have hvc : v ∉ c.spx := fun hc => hv (h.1 hc)
      simp [qCubeToCoordinate, hv, hvc, h.2]
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv
      have hc : qCubeToCoordinate c v = CubeCoord.free := by
        simp_all [qCubeToCoordinate]
      have hd : qCubeToCoordinate d v = CubeCoord.free := by
        rcases h v with hd | hd
        · exact hd
        · exact hd.symm.trans hc
      have hm := mem_freeSet.mpr hd
      simpa using hm
    · intro v hv
      have hd : qCubeToCoordinate d v ≠ CubeCoord.free := by
        intro he
        have hm := mem_freeSet.mpr he
        simp_all
      have he := (h v).resolve_left hd
      rw [← qCubeToCoordinate_parity, ← qCubeToCoordinate_parity, he]

end

open RACG Mirror Comb
variable {V : Type} [DecidableEq V]

section
variable {A : CommRel V}

/-! Actual coordinate facets of quotient cubes. -/

def qCubeFacet (c : QCube A) (v : V) (s : ZMod 2) : QCube A where
  spx := c.spx.erase v
  sgn := Function.update c.sgn v s
  isSimplex := isSimplex_subset A (Finset.erase_subset ..) c.isSimplex
  sgn_eq_zero w hw := by
    have h := Finset.mem_erase.mp hw
    rw [Function.update_of_ne h.1]
    exact c.sgn_eq_zero w h.2

theorem qCubeFacet_le (c : QCube A) v s (hv : v ∈ c.spx) :
    qCubeFacet c v s ≤ c := by
  refine ⟨Finset.erase_subset .., ?_⟩
  intro w hw
  have hne : w ≠ v := fun h => hw (h.symm ▸ hv)
  exact Function.update_of_ne hne ..

theorem qCubeFacet_lt (c : QCube A) v s (hv : v ∈ c.spx) :
    qCubeFacet c v s < c := by
  apply lt_of_le_of_ne (qCubeFacet_le c v s hv)
  intro h
  have hs : c.spx.erase v = c.spx := congrArg QCube.spx h
  simp_all

@[simp] theorem qCubeFacet_sgn_self (c : QCube A) v s :
    (qCubeFacet c v s).sgn v = s := Function.update_self ..

/-- Fixing two distinct directions gives the same actual face in either order. -/
theorem qCubeFacet_comm (c : QCube A) {v w : V} (hne : v ≠ w) s t :
    qCubeFacet (qCubeFacet c v s) w t = qCubeFacet (qCubeFacet c w t) v s := by
  apply QCube.ext'
  · change (c.spx.erase v).erase w = (c.spx.erase w).erase v
    grind
  · intro x _
    change Function.update (Function.update c.sgn v s) w t x =
      Function.update (Function.update c.sgn w t) v s x
    by_cases hxv : x = v
    · simp_all
    · grind

theorem qCubeFacet_zero_of_singleton (c : QCube A) v (hs : c.spx = {v}) :
    qCubeFacet c v 0 = cubePositiveVertex c := by
  apply QCube.ext'
  · simp_all [qCubeFacet, cubePositiveVertex]
  · intro w _
    change Function.update c.sgn v 0 w = c.sgn w
    by_cases h : w = v
    · subst w
      simpa using (c.sgn_eq_zero v (by rw [hs]; simp)).symm
    · exact Function.update_of_ne h ..

theorem qCubeFacet_one_of_singleton (c : QCube A) v (hs : c.spx = {v}) :
    qCubeFacet c v 1 = cubeNegativeVertex c v := by
  simp_all [qCubeFacet, cubeNegativeVertex]

/-- The strict one-cell subdivision agrees with the actual oriented cubical facets. -/
theorem oneCubeSubdivision_facet_boundary c v hs :
    Comb.bdry1 (strictOrderCx (QCube A)) (oneCubeSubdivision c v hs) =
      Finsupp.single (qCubeFacet c v 0) 1 - Finsupp.single (qCubeFacet c v 1) 1 := by
  simp_all [oneCubeSubdivision_boundary, qCubeFacet_zero_of_singleton, qCubeFacet_one_of_singleton]

/-- Positive facets are exactly the positive coordinate fixes used by the collapse. -/
theorem qCubeFacet_coordinate_zero (c : QCube A) v :
    qCubeToCoordinate (qCubeFacet c v 0) =
      Function.update (qCubeToCoordinate c) v CubeCoord.pos := by
  funext w
  by_cases h : w = v <;> simp_all [qCubeToCoordinate, qCubeFacet]

/-- Negative facets are exactly the negative coordinate fixes used by the collapse. -/
theorem qCubeFacet_coordinate_one (c : QCube A) v :
    qCubeToCoordinate (qCubeFacet c v 1) =
      Function.update (qCubeToCoordinate c) v CubeCoord.neg := by
  funext w
  by_cases h : w = v <;> simp_all [qCubeToCoordinate, qCubeFacet]

/-! The actual oriented edge cycle of a two-dimensional quotient cube. -/

theorem squareFacet_v_spx (c : QCube A) {v w : V} (hne : v ≠ w)
    (hs : c.spx = {v, w}) s : (qCubeFacet c w s).spx = {v} := by
  grind [qCubeFacet]

theorem squareFacet_w_spx (c : QCube A) {v w : V} (hne : v ≠ w)
    (hs : c.spx = {v, w}) s : (qCubeFacet c v s).spx = {w} := by
  simp_all [qCubeFacet]

/-- The oriented cubical boundary in the direction frame `(v, w)`.
For `w < v`, this agrees with the coordinate incidence convention in `MomentAngle`. -/
def cubeSquareEdgeBoundary (c : QCube A) v w hne
    hs :=
  oneCubeSubdivision (qCubeFacet c w 0) v (squareFacet_v_spx c hne hs 0) -
  oneCubeSubdivision (qCubeFacet c w 1) v (squareFacet_v_spx c hne hs 1) -
  oneCubeSubdivision (qCubeFacet c v 0) w (squareFacet_w_spx c hne hs 0) +
  oneCubeSubdivision (qCubeFacet c v 1) w (squareFacet_w_spx c hne hs 1)

/-- Every actual oriented subdivided square boundary is a strict cellular edge cycle. -/
theorem cubeSquareEdgeBoundary_cycle c v w hne
    hs :
    Comb.bdry1 (strictOrderCx (QCube A)) (cubeSquareEdgeBoundary c v w hne hs) = 0 := by
  rw [cubeSquareEdgeBoundary, map_add, map_sub, map_sub,
    oneCubeSubdivision_facet_boundary, oneCubeSubdivision_facet_boundary,
    oneCubeSubdivision_facet_boundary, oneCubeSubdivision_facet_boundary]
  rw [qCubeFacet_comm c (Ne.symm hne) 0 0, qCubeFacet_comm c (Ne.symm hne) 0 1,
    qCubeFacet_comm c (Ne.symm hne) 1 0, qCubeFacet_comm c (Ne.symm hne) 1 1]
  abel

/-! The four actual corners of a square, with their faithful coordinate index. -/

def squareCorner (c : QCube A) a b (s t : ZMod 2) :=
  qCubeFacet (qCubeFacet c a s) b t

@[simp] theorem squareCorner_sgn_left (c : QCube A) a b (hne : a ≠ b)
    s t : (squareCorner c a b s t).sgn a = s := by
  simp_all [squareCorner, qCubeFacet]

@[simp] theorem squareCorner_sgn_right (c : QCube A) a b
    s t : (squareCorner c a b s t).sgn b = t := by
  simp [squareCorner]

theorem squareCorner_spx (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) s t : (squareCorner c a b s t).spx = ∅ := by
  change (c.spx.erase a).erase b = ∅
  simp_all

theorem squareCorner_lt (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) s t : squareCorner c a b s t < c :=
  (qCubeFacet_lt _ b t (by rw [squareFacet_w_spx c hne hs s]; simp)).trans
    (qCubeFacet_lt c a s (by simp_all))

theorem squareCorner_injective (c : QCube A) a b (hne : a ≠ b) :
    Function.Injective fun i : ZMod 2 × ZMod 2 => squareCorner c a b i.1 i.2 := by
  intro ⟨s, t⟩ ⟨u, v⟩ h
  grind [squareCorner_sgn_left, squareCorner_sgn_right]

theorem squareCorner_positive (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) s :
    squareCorner c a b s 0 = cubePositiveVertex (qCubeFacet c a s) :=
  qCubeFacet_zero_of_singleton _ b (squareFacet_w_spx c hne hs s)

theorem squareCorner_negative (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) s :
    squareCorner c a b s 1 = cubeNegativeVertex (qCubeFacet c a s) b :=
  qCubeFacet_one_of_singleton _ b (squareFacet_w_spx c hne hs s)

theorem squareCorner_swap (c : QCube A) a b (hne : a ≠ b) s t :
    squareCorner c a b s t = squareCorner c b a t s :=
  qCubeFacet_comm c hne s t

/-! Faithful indexing of the eight internal radial edges of a square subdivision. -/

def squareFacetIndex (c : QCube A) a b (i : Bool × ZMod 2) :=
  if i.1 then qCubeFacet c a i.2 else qCubeFacet c b i.2

theorem squareFacetIndex_spx (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) i :
    (squareFacetIndex c a b i).spx = if i.1 then {b} else {a} := by
  obtain ⟨e, s⟩ := i
  cases e
  · exact squareFacet_v_spx c hne hs s
  · exact squareFacet_w_spx c hne hs s

theorem squareFacetIndex_lt (c : QCube A) a b (hs : c.spx = {a, b})
    i : squareFacetIndex c a b i < c := by
  obtain ⟨e, s⟩ := i
  cases e
  · exact qCubeFacet_lt c b s (by simp_all)
  · exact qCubeFacet_lt c a s (by simp_all)

theorem squareFacetIndex_injective (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) : Function.Injective (squareFacetIndex c a b) := by
  intro ⟨e, s⟩ ⟨f, t⟩ h
  have hf := congrArg QCube.spx h
  rw [squareFacetIndex_spx c a b hne hs, squareFacetIndex_spx c a b hne hs] at hf
  cases e <;> cases f
  · have he := congrArg (fun d : QCube A => d.sgn b) h
    have hst : s = t := by simpa [squareFacetIndex] using he
    exact Prod.ext rfl hst
  · simp_all
  · simp_all
  · have he := congrArg (fun d : QCube A => d.sgn a) h
    have hst : s = t := by simpa [squareFacetIndex] using he
    exact Prod.ext rfl hst

abbrev SquareRadialIndex := (Bool × ZMod 2) ⊕ (ZMod 2 × ZMod 2)

def squareRadialCell (c : QCube A) (a b : V) : SquareRadialIndex → QCube A
  | .inl i => squareFacetIndex c a b i
  | .inr i => squareCorner c a b i.1 i.2

theorem squareRadialCell_injective (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) : Function.Injective (squareRadialCell c a b) := by
  intro i j h
  have hf := congrArg (fun d : QCube A => d.spx.card) h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (squareFacetIndex_injective c a b hne hs h)
    | inr j =>
      grind [squareRadialCell, squareFacetIndex_spx, squareCorner_spx, Finset.card_empty]
  | inr i =>
    cases j with
    | inl j =>
      grind [squareRadialCell, squareFacetIndex_spx, squareCorner_spx, Finset.card_empty]
    | inr j => exact congrArg Sum.inr (squareCorner_injective c a b hne h)

def squareRadialEdge (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : SquareRadialIndex) : (strictOrderCx (QCube A)).E :=
  ⟨(squareRadialCell c a b i, c), by
    cases i with
    | inl i => exact squareFacetIndex_lt c a b hs i
    | inr i => exact squareCorner_lt c a b hne hs i.1 i.2⟩

theorem squareRadialEdge_injective (c : QCube A) a b hne
    hs : Function.Injective (squareRadialEdge c a b hne hs) := fun i j h => squareRadialCell_injective c a b hne hs
    (congrArg (fun e : (strictOrderCx (QCube A)).E => e.1.1) h)

/-! Actual codimension-two faces and their coordinate signs. -/

def qCubeDoubleFacet (c : QCube A) a b (s t : ZMod 2) :=
  qCubeFacet (qCubeFacet c a s) b t

@[simp] theorem qCubeDoubleFacet_sgn_first (c : QCube A) a b (hne : a ≠ b)
    s t : (qCubeDoubleFacet c a b s t).sgn a = s := by
  simp_all [qCubeDoubleFacet, qCubeFacet]

@[simp] theorem qCubeDoubleFacet_sgn_second (c : QCube A) a b
    s t : (qCubeDoubleFacet c a b s t).sgn b = t := by
  simp [qCubeDoubleFacet]

theorem qCubeDoubleFacet_signs_injective (c : QCube A) a b (hne : a ≠ b) :
    Function.Injective fun i : ZMod 2 × ZMod 2 => qCubeDoubleFacet c a b i.1 i.2 := by
  intro ⟨s, t⟩ ⟨u, v⟩ h
  grind [qCubeDoubleFacet_sgn_first, qCubeDoubleFacet_sgn_second]

theorem qCubeDoubleFacet_spx (c : QCube A) a b s t :
    (qCubeDoubleFacet c a b s t).spx = (c.spx.erase a).erase b := rfl

def qThreeEdgeCell (c : QCube A) u v w (i : Fin 3 × ZMod 2 × ZMod 2) :=
  if i.1 = 0 then qCubeDoubleFacet c u v i.2.1 i.2.2
  else if i.1 = 1 then qCubeDoubleFacet c u w i.2.1 i.2.2
  else qCubeDoubleFacet c v w i.2.1 i.2.2

theorem qThreeEdgeCell_spx (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w})
    i :
    (qThreeEdgeCell c u v w i).spx = if i.1 = 0 then {w} else if i.1 = 1 then {v} else {u} := by
  grind [qThreeEdgeCell, qCubeDoubleFacet_spx]

theorem qThreeEdgeCell_injective (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    Function.Injective (qThreeEdgeCell c u v w) := by
  intro ⟨e, s, t⟩ ⟨f, a, b⟩ h
  have he := congrArg QCube.spx h
  rw [qThreeEdgeCell_spx c u v w huv huw hvw hs,
    qThreeEdgeCell_spx c u v w huv huw hvw hs] at he
  have h21 : 2 ≠ 1 := by decide
  fin_cases e <;> fin_cases f
  · simpa using qCubeDoubleFacet_signs_injective c u v huv h
  · simp_all
  · simp_all
  · simp_all
  · simpa using qCubeDoubleFacet_signs_injective c u w huw h
  · simp_all
  · simp_all
  · simp_all
  · have hp := qCubeDoubleFacet_signs_injective c v w hvw
      (by simpa)
    exact Prod.ext rfl hp

/-- Each indexed codimension-two face is an actual edge cube. -/
def qThreeEdge (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w})
    (i : Fin 3 × ZMod 2 × ZMod 2) : QEdge A :=
  ⟨qThreeEdgeCell c u v w i, by
    grind [qThreeEdgeCell_spx]⟩

theorem qThreeEdge_injective (c : QCube A) u v w
    huv huw hvw hs :
    Function.Injective (qThreeEdge c u v w huv huw hvw hs) := fun i j h => qThreeEdgeCell_injective c u v w huv huw hvw hs (congrArg Subtype.val h)

end

variable [Fintype V] [LinearOrder V] {A : CommRel V}

/-! Actual quotient facets have the cubical collapse's coordinate incidence signs. -/

theorem qCubeFacet_incidence_zero (c : QCube A) v :
    incid (qCubeToCoordinate (qCubeFacet c v 0)) v =
      (-1) ^ ((c.spx.erase v).filter fun i => i < v).card := by
  simp [incid, freeSet_qCubeToCoordinate, qCubeToCoordinate, qCubeFacet, CubeCoord.sgn]

theorem qCubeFacet_incidence_one (c : QCube A) v :
    incid (qCubeToCoordinate (qCubeFacet c v 1)) v =
      -((-1) ^ ((c.spx.erase v).filter fun i => i < v).card) := by
  simp [incid, freeSet_qCubeToCoordinate, qCubeToCoordinate, qCubeFacet, CubeCoord.sgn]

/-- The six signs of an actual three-cube in decreasing coordinate order. -/
theorem threeFacet_incidence_zero (c : QCube A) {u v w : V}
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) :
    incid (qCubeToCoordinate (qCubeFacet c w 0)) w = 1 ∧
    incid (qCubeToCoordinate (qCubeFacet c v 0)) v = -1 ∧
    incid (qCubeToCoordinate (qCubeFacet c u 0)) u = 1 := by
  have huw := hvw.trans huv
  have he : ({v, w} : Finset V).erase u = {v, w} :=
    Finset.erase_eq_of_notMem (by simp [Ne.symm huv.ne, Ne.symm huw.ne])
  simp [qCubeFacet_incidence_zero, hs, Finset.filter_erase, Finset.filter_insert, Finset.filter_singleton,
    huv, hvw, huw, not_lt_of_ge huv.le, not_lt_of_ge hvw.le, not_lt_of_ge huw.le,
    he, Ne.symm hvw.ne]

theorem threeFacet_incidence_one (c : QCube A) {u v w : V}
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) :
    incid (qCubeToCoordinate (qCubeFacet c w 1)) w = -1 ∧
    incid (qCubeToCoordinate (qCubeFacet c v 1)) v = 1 ∧
    incid (qCubeToCoordinate (qCubeFacet c u 1)) u = -1 := by
  obtain ⟨hw, hv, hu⟩ := threeFacet_incidence_zero c huv hvw hs
  grind [qCubeFacet_incidence_zero, qCubeFacet_incidence_one]

end FiniteChains.Davis

namespace FiniteChains

open Finset
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-! ### Connectivity of the adjacency graph of the three-cubes of `C(L)` -/

/-- A triangle of `L`: a face with three vertices. -/
def IsTri (L : ASC V) σ := σ ∈ L.faces ∧ σ.card = 3

/-- Adjacency of triangles in the dual graph of `L`: they share an edge. -/
def TriAdj (L : ASC V) σ σ' :=
  IsTri L σ ∧ IsTri L σ' ∧ (σ ∩ σ').card = 2

/-- The vertices at which a cube has the sign `-1`. -/
def negSet (f : Cube V) := univ.filter fun v => f v = CubeCoord.neg

omit [DecidableEq V] [LinearOrder V] in
@[simp] theorem mem_negSet {f : Cube V} {v : V} : v ∈ negSet f ↔ f v = CubeCoord.neg := by
  simp [negSet]

omit [LinearOrder V] in
theorem eq_posCube_of_negSet_empty {f : Cube V} (h : negSet f = ∅) :
    f = posCube (freeSet f) := by
  funext v
  by_cases hv : f v = CubeCoord.free
  · simp_all [posCube]
  · have hvn : f v ≠ CubeCoord.neg := by
      intro hn
      have : v ∈ negSet f := by simpa using hn
      simp_all
    have hvp : f v = CubeCoord.pos := by
      cases hfv : f v <;> simp_all
    simp_all [posCube]

/-- An elementary move of the adjacency graph: free the coordinate `c'` and fix the
coordinate `c`, leaving the other coordinates untouched.  Both cubes are required to lie in
`C(L)`. -/
def Move (L : ASC V) f g :=
  ∃ c c' : V, c ≠ c' ∧ f c = CubeCoord.free ∧ f c' ≠ CubeCoord.free ∧
    g c ≠ CubeCoord.free ∧ g c' = CubeCoord.free ∧
    (∀ v, v ≠ c → v ≠ c' → f v = g v) ∧ freeSet f ∈ L.faces ∧ freeSet g ∈ L.faces

section

omit [LinearOrder V]

omit [DecidableEq V] in
theorem Move.symm {L : ASC V} {f g : Cube V} (h : Move L f g) : Move L g f := by
  obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', hagree, hfL, hgL⟩ := h
  exact ⟨c', c, hcc.symm, hgc', hgc, hfc', hfc, fun v hv hv' => (hagree v hv' hv).symm, hgL, hfL⟩

/-- Two cubes joined by a move share a codimension one face: the cube obtained by fixing
the coordinate `c` as in `g` and the coordinate `c'` as in `f`. -/
theorem Move.shares_square {L : ASC V} {f g : Cube V} (h : Move L f g) :
    ∃ s : Cube V, (∃ j, s j ≠ CubeCoord.free ∧ f = Function.update s j CubeCoord.free) ∧
      (∃ j, s j ≠ CubeCoord.free ∧ g = Function.update s j CubeCoord.free) := by
  obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', hagree, -, -⟩ := h
  refine ⟨fun v => if v = c then g c else if v = c' then f c' else f v, ⟨c, ?_, ?_⟩,
    ⟨c', ?_, ?_⟩⟩
  · simpa using hgc
  · funext v
    by_cases hv : v = c
    · subst hv; simp [hfc]
    · by_cases hv' : v = c'
      · subst hv'; simp [hv]
      · simp [hv, hv']
  · simp [hcc.symm, hfc']
  · funext v
    by_cases hv : v = c'
    · subst hv; simp [hgc']
    · by_cases hvc : v = c
      · subst hvc; simp [hv]
      · simp [hv, hvc, hagree]

end

/-- The result of a single move which frees `c'` and gives the sign `+1` to `c`. -/
def moveTo (f : Cube V) c c' := fun v =>
  if v = c then CubeCoord.pos else if v = c' then CubeCoord.free else f v

section

omit [LinearOrder V]

theorem freeSet_moveTo {f : Cube V} {c c' : V} (hcc : c ≠ c') (hfc : f c = CubeCoord.free) :
    freeSet (moveTo f c c') = insert c' ((freeSet f).erase c) := by
  ext v
  by_cases hv : v = c
  · simp_all [moveTo]
  · by_cases hv' : v = c' <;> simp_all [moveTo, hv']

theorem negSet_moveTo_subset f (c c' : V) : negSet (moveTo f c c') ⊆ negSet f := by
  intro v hv
  simp only [mem_negSet, moveTo] at hv ⊢
  by_cases hvc : v = c
  · simp_all
  · grind

/-- An elementary move along an edge of the dual graph of `L`. -/
theorem move_moveTo {L : ASC V} {f : Cube V} {c c' : V} (hcc : c ≠ c')
    (hfc : f c = CubeCoord.free) (hfc' : f c' ≠ CubeCoord.free) (hfL : freeSet f ∈ L.faces)
    (hgL : freeSet (moveTo f c c') ∈ L.faces) : Move L f (moveTo f c c') := by
  refine ⟨c, c', hcc, hfc, hfc', ?_, ?_, ?_, hfL, hgL⟩
  · simp [moveTo]
  · simp [moveTo, hcc.symm]
  · intro v hv hv'
    simp_all [moveTo, hv']

end

omit [Fintype V] [LinearOrder V] in
/-- Two triangles sharing an edge differ in exactly one vertex each. -/
theorem exists_pair_of_triAdj {L : ASC V} {σ σ' : Finset V} (h : TriAdj L σ σ') :
    ∃ c c', c ≠ c' ∧ c ∈ σ ∧ c ∉ σ' ∧ c' ∈ σ' ∧ c' ∉ σ ∧ σ' = insert c' (σ.erase c) := by
  obtain ⟨⟨-, hcard⟩, ⟨-, hcard'⟩, hint⟩ := h
  have hdiff : (σ \ σ').card = 1 := by
    have := Finset.card_sdiff_add_card_inter σ σ'
    omega
  have hdiff' : (σ' \ σ).card = 1 := by
    have := Finset.card_sdiff_add_card_inter σ' σ
    rw [Finset.inter_comm] at this
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hdiff
  obtain ⟨c', hc'⟩ := Finset.card_eq_one.1 hdiff'
  have hcmem : c ∈ σ \ σ' := by rw [hc]; simp
  have hc'mem : c' ∈ σ' \ σ := by rw [hc']; simp
  simp only [Finset.mem_sdiff] at hcmem hc'mem
  refine ⟨c, c', ?_, hcmem.1, hcmem.2, hc'mem.1, hc'mem.2, ?_⟩
  · rintro rfl
    exact hcmem.2 hc'mem.1
  · apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hzc' : z = c'
      · exact Or.inl hzc'
      · refine Or.inr ⟨?_, ?_⟩
        · rintro rfl
          exact hcmem.2 hz
        · by_contra hzσ
          have := Finset.mem_sdiff.2 ⟨hz, hzσ⟩
          rw [hc'] at this
          exact hzc' (Finset.mem_singleton.1 this)
    · have h1 : (insert c' (σ.erase c)).card ≤ (σ.erase c).card + 1 := Finset.card_insert_le ..
      have h2 := Finset.card_erase_of_mem hcmem.1
      omega

omit [LinearOrder V]

/-- **Moving along a path in the dual graph of `L`.**  A cube over the triangle `σ` can be
driven to a cube over any triangle joined to `σ` in the dual graph, and the moves never
create new `-1` signs. -/
theorem exists_move_path {L : ASC V} {σ σ' : Finset V}
    (hpath : Relation.ReflTransGen (TriAdj L) σ σ') :
    ∀ f : Cube V, freeSet f = σ → ∃ g : Cube V, freeSet g = σ' ∧ negSet g ⊆ negSet f ∧
      Relation.ReflTransGen (Move L) f g := by
  induction hpath with
  | refl => exact fun f hf => ⟨f, hf, Finset.Subset.refl _, Relation.ReflTransGen.refl⟩
  | @tail τ τ' hchain hstep ih =>
      intro f hf
      obtain ⟨g, hgfree, hgneg, hgpath⟩ := ih f hf
      obtain ⟨c, c', hcc, hcτ, hcτ', hc'τ', hc'τ, hτ'⟩ := exists_pair_of_triAdj hstep
      have hgc : g c = CubeCoord.free := by
        have : c ∈ freeSet g := by rw [hgfree]; exact hcτ
        simpa using this
      have hgc' : g c' ≠ CubeCoord.free := by
        intro hcon
        have : c' ∈ freeSet g := by simpa using hcon
        rw [hgfree] at this
        exact hc'τ this
      have hfreeNew : freeSet (moveTo g c c') = τ' := by
        rw [freeSet_moveTo hcc hgc, hgfree, hτ']
      refine ⟨moveTo g c c', hfreeNew, (negSet_moveTo_subset g c c').trans hgneg, ?_⟩
      refine hgpath.tail (move_moveTo hcc hgc hgc' ?_ ?_)
      · rw [hgfree]; exact hstep.1.1
      · rw [hfreeNew]; exact hstep.2.1.1

/-- Every cube of `C(L)` over a triangle can be driven to the all-`+1` cube over a fixed
triangle. -/
theorem reflTransGen_move_posCube {L : ASC V} (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' →
      Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ) {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∀ n f, IsTri L (freeSet f) → (negSet f).card ≤ n →
      Relation.ReflTransGen (Move L) f (posCube σ₀)
  | 0, f, hf, hn => by
      have hempty := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
      obtain ⟨g, hgfree, hgneg, hgpath⟩ :=
        exists_move_path (hdual _ _ hf hσ₀) f rfl
      have hgempty := Finset.subset_empty.1 (hempty ▸ hgneg)
      have : g = posCube σ₀ := by
        rw [eq_posCube_of_negSet_empty hgempty, hgfree]
      rwa [this] at hgpath
  | n + 1, f, hf, hn => by
      rcases (negSet f).eq_empty_or_nonempty with hempty | ⟨v, hv⟩
      · exact reflTransGen_move_posCube hdual hcover hσ₀ 0 f hf (by simp [hempty])
      · obtain ⟨τ, hτ, hvτ⟩ := hcover v
        obtain ⟨g, hgfree, hgneg, hgpath⟩ := exists_move_path (hdual _ _ hf hτ) f rfl
        have hvg : v ∉ negSet g := by
          aesop
        have hstrict :=
          Finset.card_lt_card ⟨hgneg, fun hcon => hvg (hcon hv)⟩
        have hgtri : IsTri L (freeSet g) := by rw [hgfree]; exact hτ
        have : (negSet g).card ≤ n := by omega
        exact hgpath.trans (reflTransGen_move_posCube hdual hcover hσ₀ n g hgtri this)

/-- **The adjacency graph of the three-cubes of `C(L)` is connected.**  The hypotheses are
the two combinatorial properties of a triangulated closed surface that the paper uses: the
dual graph of `L` is connected, and every vertex of `L` lies in a triangle. -/
theorem reflTransGen_move {L : ASC V} (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' →
      Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ) {f g : Cube V}
    (hf : IsTri L (freeSet f)) (hg : IsTri L (freeSet g)) :
    Relation.ReflTransGen (Move L) f g := by
  have hfp := reflTransGen_move_posCube hdual hcover hf (negSet f).card f hf le_rfl
  have hgp := reflTransGen_move_posCube hdual hcover hf (negSet g).card g hg le_rfl
  have hgp_rev : Relation.ReflTransGen (Move L) (posCube (freeSet f)) g := by
    exact Relation.ReflTransGen.mono (fun _ _ step => step.symm) _ _
      (Relation.ReflTransGen.swap _ _ hgp)
  exact hfp.trans hgp_rev

end FiniteChains

namespace FiniteChains.Davis

section
variable {V : Type} [DecidableEq V]

/-! Coordinate maps used to contract a cube boundary after deletion of one facet. -/

def coordinateFix (j : V) z (c : Cube V) :=
  Function.update c j z

/-- Open the selected coordinate, except on the opposite facet, which stays fixed. -/
def coordinateOpen (j : V) z (c : Cube V) :=
  if c j = z then c else Function.update c j CubeCoord.free

theorem coordinateFix_face_mono j z {c d : Cube V}
    (h : CoordinateFace c d) : CoordinateFace (coordinateFix j z c) (coordinateFix j z d) := by
  intro v
  by_cases hv : v = j
  · simp_all [coordinateFix, Function.update_self]
  · simpa only [coordinateFix, Function.update_of_ne hv] using h v

theorem coordinateOpen_face_mono j z (hz : z ≠ CubeCoord.free)
    {c d : Cube V} (h : CoordinateFace c d) :
    CoordinateFace (coordinateOpen j z c) (coordinateOpen j z d) := by
  intro v
  by_cases hv : v = j
  · subst v
    by_cases hd : d j = z
    · have hc : c j = z := by
        rcases h j with hf | he
        · simp_all
        · exact he.trans hd
      simp_all [coordinateOpen]
    · simp_all [coordinateOpen, Function.update_self]
  · have hc : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      grind
    have hd : coordinateOpen j z d v = d v := by
      unfold coordinateOpen
      grind
    rw [hc, hd]
    exact h v

theorem coordinate_face_open (j : V) z c :
    CoordinateFace c (coordinateOpen j z c) := by
  intro v
  unfold coordinateOpen
  split
  · exact Or.inr rfl
  · grind

theorem coordinate_fix_face_open (j : V) z c :
    CoordinateFace (coordinateFix j z c) (coordinateOpen j z c) := by
  intro v
  by_cases hv : v = j
  · subst v
    by_cases hc : c j = z <;> simp_all [coordinateFix, coordinateOpen, Function.update_self]
  · have ho : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      grind
    simp_all [coordinateFix, Function.update_of_ne]

theorem coordinateFix_face_opposite_facet j z
    {c t : Cube V} (h : CoordinateFace c t) :
    CoordinateFace (coordinateFix j z c) (coordinateFix j z t) :=
  coordinateFix_face_mono j z h

theorem coordinateOpen_face_top j z
    {c t : Cube V} (ht : t j = CubeCoord.free) (h : CoordinateFace c t) :
    CoordinateFace (coordinateOpen j z c) t := by
  intro v
  by_cases hv : v = j
  · simp_all
  · have ho : coordinateOpen j z c v = c v := by
      unfold coordinateOpen
      grind
    rw [ho]
    exact h v

theorem cubeCoord_cases_of_opposite b z (hb : b ≠ CubeCoord.free)
    (hz : z ≠ CubeCoord.free) (hbz : b ≠ z) s :
    s = CubeCoord.free ∨ s = b ∨ s = z := by
  cases b <;> cases z <;> cases s <;> simp_all

theorem coordinateOpen_ne_top j b z
    (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free) (hbz : b ≠ z)
    {c t : Cube V} (ht : t j = CubeCoord.free) (hct : c ≠ t)
    (hcf : c ≠ coordinateFix j b t) : coordinateOpen j z c ≠ t := by
  intro he
  by_cases hc : c j = z
  · exact hct (by simpa [coordinateOpen, hc] using he)
  · have hrest : ∀ v, v ≠ j → c v = t v := by
      intro v hv
      have hh := congrFun he v
      simpa only [coordinateOpen, if_neg hc, Function.update_of_ne hv] using hh
    rcases cubeCoord_cases_of_opposite b z hb hz hbz (c j) with hfree | hval | hval
    · grind
    · apply hcf
      funext v
      by_cases hv : v = j <;> simp_all [coordinateFix, Function.update_self, Function.update_of_ne]
    · exact hc hval

theorem coordinateFix_ne_top j z (hz : z ≠ CubeCoord.free)
    {c t : Cube V} (ht : t j = CubeCoord.free) : coordinateFix j z c ≠ t := by
  intro he
  have hh := congrFun he j
  simp_all [coordinateFix, Function.update_self]

theorem coordinateFix_ne_facet (j : V) b z (hbz : b ≠ z)
    c t : coordinateFix j z c ≠ coordinateFix j b t := by
  intro he
  have hh := congrFun he j
  simp_all [coordinateFix, Function.update_self]

theorem coordinateOpen_ne_facet (j : V) b z
    (hb : b ≠ CubeCoord.free) (hbz : b ≠ z) c t :
    coordinateOpen j z c ≠ coordinateFix j b t := by
  intro he
  have hh := congrFun he j
  by_cases hc : c j = z <;> simp_all [coordinateOpen, coordinateFix, Function.update_self]

end

section

open Comb

section
variable {V : Type} [DecidableEq V]

/-! The actual proper face poset of an ordinary cube, with one facet deleted, contracts
onto the opposite facet by an explicit zigzag of monotone coordinate maps. -/

def PuncturedCubeFace t j b :=
  {c : Cube V // CoordinateFace c t ∧ c ≠ t ∧ c ≠ coordinateFix j b t}

instance (t : Cube V) j b : PartialOrder (PuncturedCubeFace t j b) where
  le c d := CoordinateFace c.1 d.1
  le_refl c v := Or.inr rfl
  le_trans c d e hcd hde v := by
    rcases hde v with he | he
    · exact Or.inl he
    · rcases hcd v with hd | hd
      · exact Or.inl (he.symm.trans hd)
      · exact Or.inr (hd.trans he)
  le_antisymm c d hcd hdc := by
    apply Subtype.ext
    funext v
    rcases hcd v with hd | hd
    · rcases hdc v with hc | hc
      · exact hc.trans hd.symm
      · exact hc.symm
    · exact hd

omit [DecidableEq V] in
theorem face_trans {c d e : Cube V} (hcd : CoordinateFace c d)
    (hde : CoordinateFace d e) : CoordinateFace c e := by
  intro v
  rcases hde v with he | he
  · exact Or.inl he
  · rcases hcd v with hd | hd
    · exact Or.inl (he.symm.trans hd)
    · exact Or.inr (hd.trans he)

variable (t : Cube V) (j : V) (b z : CubeCoord) (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free)
  (hbz : b ≠ z) (ht : t j = CubeCoord.free)

def punctureProject (c : PuncturedCubeFace t j b) : PuncturedCubeFace t j b :=
  ⟨coordinateFix j z c.1,
    face_trans (coordinate_fix_face_open j z c.1)
      (coordinateOpen_face_top j z ht c.2.1),
    coordinateFix_ne_top j z hz ht, coordinateFix_ne_facet j b z hbz c.1 t⟩

def punctureOpen (c : PuncturedCubeFace t j b) : PuncturedCubeFace t j b :=
  ⟨coordinateOpen j z c.1,
    coordinateOpen_face_top j z ht c.2.1,
    coordinateOpen_ne_top j b z hb hz hbz ht c.2.2.1 c.2.2.2,
    coordinateOpen_ne_facet j b z hb hbz c.1 t⟩

def punctureOpposite : PuncturedCubeFace t j b :=
  ⟨coordinateFix j z t,
    face_trans (coordinate_fix_face_open j z t)
      (coordinateOpen_face_top j z ht fun _ => Or.inr rfl),
    coordinateFix_ne_top j z hz ht, coordinateFix_ne_facet j b z hbz t t⟩

theorem punctureProject_monotone : Monotone (punctureProject t j b z hz hbz ht) := fun c d h => coordinateFix_face_mono j z h

theorem punctureOpen_monotone : Monotone (punctureOpen t j b z hb hz hbz ht) := fun c d h => coordinateOpen_face_mono j z hz h

section

include z hb hz hbz ht

/-- Every based edge loop of the ordinary punctured cube boundary is null homotopic. -/
theorem puncturedCubeBoundary_simplyConnected :
    SimplyConnected (orderCx (PuncturedCubeFace t j b)) := by
  apply simplyConnected_orderCx_of_zigzag
    (punctureProject_monotone t j b z hz hbz ht)
    (punctureOpen_monotone t j b z hb hz hbz ht)
    (fun c => coordinate_face_open j z c.1)
    (fun c => coordinate_fix_face_open j z c.1)
    (punctureOpposite t j b z hz hbz ht)
  intro c
  exact coordinateFix_face_opposite_facet j z c.2.1

theorem puncturedCubeBoundary_isConnected :
    IsConnected (orderCx (PuncturedCubeFace t j b)) := by
  apply isConnected_orderCx_of_zigzag
    (f := punctureProject t j b z hz hbz ht)
    (g := punctureOpen t j b z hb hz hbz ht)
    (fun c => coordinate_face_open j z c.1)
    (fun c => coordinate_fix_face_open j z c.1)
    (punctureOpposite t j b z hz hbz ht)
  intro c
  exact coordinateFix_face_opposite_facet j z c.2.1

end

/-- Every genuine facet puncture is connected; no contraction data are assumed. -/
theorem ordinary_puncturedCubeBoundary_connected t (j : V) b
    (hb : b ≠ CubeCoord.free) (ht : t j = CubeCoord.free) :
    IsConnected (orderCx (PuncturedCubeFace t j b)) := by
  cases b with
  | free => exact False.elim (hb rfl)
  | pos => exact puncturedCubeBoundary_isConnected t j .pos .neg hb (by decide) (by decide) ht
  | neg => exact puncturedCubeBoundary_isConnected t j .neg .pos hb (by decide) (by decide) ht

/-- Every genuine facet puncture is simply connected; no homotopy property is assumed. -/
theorem ordinary_puncturedCubeBoundary_simplyConnected t (j : V) b
    (hb : b ≠ CubeCoord.free) (ht : t j = CubeCoord.free) :
    SimplyConnected (orderCx (PuncturedCubeFace t j b)) := by
  cases b with
  | free => exact False.elim (hb rfl)
  | pos => exact puncturedCubeBoundary_simplyConnected t j .pos .neg hb (by decide) (by decide) ht
  | neg => exact puncturedCubeBoundary_simplyConnected t j .neg .pos hb (by decide) (by decide) ht

end

/-! Coordinate regions of the proper three-cube boundary with its positive vertex removed. -/

def VertexPuncturedCube :=
  {c : Cube (Fin 3) // c ≠ (fun _ => CubeCoord.free) ∧ c ≠ (fun _ => CubeCoord.pos)}

instance : PartialOrder VertexPuncturedCube where
  le c d := CoordinateFace c.1 d.1
  le_refl c v := Or.inr rfl
  le_trans c d e hcd hde v := by
    rcases hde v with he | he
    · exact Or.inl he
    · rcases hcd v with hd | hd
      · exact Or.inl (he.symm.trans hd)
      · exact Or.inr (hd.trans he)
  le_antisymm c d hcd hdc := by
    apply Subtype.ext
    funext v
    rcases hcd v with hd | hd
    · rcases hdc v with hc | hc
      · exact hc.trans hd.symm
      · exact hc.symm
    · exact hd

def vertexPunctureRight (c : VertexPuncturedCube) := c.1 0 ≠ CubeCoord.pos

def vertexPunctureRightPole : {c : VertexPuncturedCube // vertexPunctureRight c} :=
  ⟨⟨coordinateFix 0 CubeCoord.neg fun _ => CubeCoord.free, by
      constructor
      · simp [coordinateFix]
      · intro h
        tauto⟩, by
    change coordinateFix 0 CubeCoord.neg (fun _ : Fin 3 => CubeCoord.free) 0 ≠ CubeCoord.pos
    decide⟩

def vertexPunctureRightProjection (c : {c : VertexPuncturedCube // vertexPunctureRight c}) :
    {c : VertexPuncturedCube // vertexPunctureRight c} :=
  ⟨⟨coordinateFix 0 CubeCoord.neg c.1.1, by
      constructor
      · intro h
        have hh := congrFun h 0
        simp_all [coordinateFix, Function.update_self]
      · intro h
        have hh := congrFun h 0
        simp_all [coordinateFix, Function.update_self]⟩, by
    change coordinateFix 0 CubeCoord.neg c.1.1 0 ≠ CubeCoord.pos
    simp [coordinateFix, Function.update_self]⟩

theorem vertexPunctureRightProjection_le
    c :
    vertexPunctureRightProjection c ≤ c := by
  intro v
  by_cases hv : v = 0
  · subst v
    have hc : c.1.1 0 ≠ CubeCoord.pos := c.2
    cases he : c.1.1 0 <;> simp_all [vertexPunctureRightProjection, coordinateFix, Function.update_self]
  · right
    exact Function.update_of_ne hv ..

theorem vertexPunctureRightProjection_le_pole
    c :
    vertexPunctureRightProjection c ≤ vertexPunctureRightPole :=
  coordinateFix_face_mono 0 CubeCoord.neg fun _ => Or.inl rfl

theorem vertexPunctureRightProjection_monotone : Monotone vertexPunctureRightProjection := fun c d h => coordinateFix_face_mono 0 CubeCoord.neg h

theorem vertexPunctureRight_simplyConnected :
    SimplyConnected (orderCx {c : VertexPuncturedCube // vertexPunctureRight c}) :=
  simplyConnected_orderCx vertexPunctureRightPole vertexPunctureRightProjection
    vertexPunctureRightProjection_le vertexPunctureRightProjection_le_pole
    fun h => vertexPunctureRightProjection_monotone h

theorem vertexPunctureRight_connected :
    IsConnected (orderCx {c : VertexPuncturedCube // vertexPunctureRight c}) :=
  isConnected_orderCx vertexPunctureRightPole vertexPunctureRightProjection
    vertexPunctureRightProjection_le vertexPunctureRightProjection_le_pole

def vertexPunctureCornerEdge : Cube (Fin 3) := coordinateFix 0 CubeCoord.free fun _ => CubeCoord.pos

def vertexPunctureLeft (c : VertexPuncturedCube) :=
  c.1 0 ≠ CubeCoord.neg ∧ c.1 ≠ vertexPunctureCornerEdge

theorem vertexPunctureLeftProjection_ne_vertex
    (c : {c : VertexPuncturedCube // vertexPunctureLeft c}) :
    coordinateFix 0 CubeCoord.pos c.1.1 ≠ (fun _ => CubeCoord.pos) := by
  intro h
  have hrest v (hv : v ≠ 0) : c.1.1 v = CubeCoord.pos := by
    have hh := congrFun h v
    simpa only [coordinateFix, Function.update_of_ne hv] using hh
  cases he : c.1.1 0 with
  | neg => exact c.2.1 he
  | pos =>
    grind
  | free =>
    apply c.2.2
    funext v
    by_cases hv : v = 0 <;> simp_all [vertexPunctureCornerEdge, coordinateFix, Function.update_self, Function.update_of_ne]

def vertexPunctureLeftPole : {c : VertexPuncturedCube // vertexPunctureLeft c} :=
  ⟨⟨coordinateFix 0 CubeCoord.pos fun _ => CubeCoord.free, by
      decide⟩, by
    constructor
    · decide
    · intro h
      tauto⟩

def vertexPunctureLeftProjection (c : {c : VertexPuncturedCube // vertexPunctureLeft c}) :
    {c : VertexPuncturedCube // vertexPunctureLeft c} :=
  ⟨⟨coordinateFix 0 CubeCoord.pos c.1.1, by
      constructor
      · intro h
        have hh := congrFun h 0
        simp_all [coordinateFix, Function.update_self]
      · exact vertexPunctureLeftProjection_ne_vertex c⟩, by
    constructor
    · simp [coordinateFix]
    · intro h
      have hh := congrFun h 0
      simp_all [vertexPunctureCornerEdge, coordinateFix, Function.update_self]⟩

theorem vertexPunctureLeftProjection_le
    c :
    vertexPunctureLeftProjection c ≤ c := by
  intro v
  by_cases hv : v = 0
  · subst v
    cases he : c.1.1 0 with
    | free => exact Or.inl rfl
    | neg => exact False.elim (c.2.1 he)
    | pos =>
      simp [vertexPunctureLeftProjection, coordinateFix, Function.update_self]
  · right
    exact Function.update_of_ne hv ..

theorem vertexPunctureLeftProjection_le_pole
    c :
    vertexPunctureLeftProjection c ≤ vertexPunctureLeftPole :=
  coordinateFix_face_mono 0 CubeCoord.pos fun _ => Or.inl rfl

theorem vertexPunctureLeftProjection_monotone : Monotone vertexPunctureLeftProjection := fun c d h => coordinateFix_face_mono 0 CubeCoord.pos h

theorem vertexPunctureLeft_simplyConnected :
    SimplyConnected (orderCx {c : VertexPuncturedCube // vertexPunctureLeft c}) :=
  simplyConnected_orderCx vertexPunctureLeftPole vertexPunctureLeftProjection
    vertexPunctureLeftProjection_le vertexPunctureLeftProjection_le_pole
    fun h => vertexPunctureLeftProjection_monotone h

theorem vertexPunctureLeft_connected :
    IsConnected (orderCx {c : VertexPuncturedCube // vertexPunctureLeft c}) :=
  isConnected_orderCx vertexPunctureLeftPole vertexPunctureLeftProjection
    vertexPunctureLeftProjection_le vertexPunctureLeftProjection_le_pole

theorem vertexPuncture_positive_mem_left c
    (hc : c.1 0 = CubeCoord.pos) : vertexPunctureLeft c := by
  constructor
  · simp_all
  · intro h
    simp_all [vertexPunctureCornerEdge, coordinateFix, Function.update_self]

theorem vertexPuncture_cover c :
    vertexPunctureLeft c ∨ vertexPunctureRight c := by
  by_cases hc : c.1 0 = CubeCoord.pos
  · exact Or.inl (vertexPuncture_positive_mem_left c hc)
  · exact Or.inr hc

theorem vertexPuncture_positive_not_below_edge (c : VertexPuncturedCube)
    (hc : c.1 0 = CubeCoord.pos) : ¬ CoordinateFace c.1 vertexPunctureCornerEdge := by
  intro h
  apply c.2.2
  funext v
  by_cases hv : v = 0
  · simp_all
  · have he : vertexPunctureCornerEdge v = CubeCoord.pos := by
      simp_all [vertexPunctureCornerEdge, coordinateFix, Function.update_of_ne]
    have hh := h v
    simp_all

theorem vertexPuncture_unmixed c d (h : c ≤ d) :
    (vertexPunctureLeft c ∧ vertexPunctureLeft d) ∨
      (vertexPunctureRight c ∧ vertexPunctureRight d) := by
  cases hd : d.1 0 with
  | pos =>
    have hc : c.1 0 = CubeCoord.pos := by
      have hh := h 0
      simp_all
    exact Or.inl ⟨vertexPuncture_positive_mem_left c hc, vertexPuncture_positive_mem_left d hd⟩
  | neg =>
    have hc : c.1 0 = CubeCoord.neg := by
      have hh := h 0
      simp_all
    right
    constructor <;> change _ ≠ CubeCoord.pos
    · simp_all
    · simp_all
  | free =>
    have hdr : vertexPunctureRight d := by
      change d.1 0 ≠ CubeCoord.pos
      rw [hd]
      decide
    by_cases hcr : vertexPunctureRight c
    · simp_all
    · have hc := not_ne_iff.mp hcr
      left
      refine ⟨vertexPuncture_positive_mem_left c hc, ?_⟩
      constructor
      · simp_all
      · intro he
        exact vertexPuncture_positive_not_below_edge c hc (he ▸ h)

theorem vertexPuncture_intersection_iff c :
    vertexPunctureLeft c ∧ vertexPunctureRight c ↔
      c.1 0 = CubeCoord.free ∧ c.1 ≠ vertexPunctureCornerEdge := by
  constructor
  · rintro ⟨⟨hn, he⟩, hp⟩
    refine ⟨?_, he⟩
    cases hc : c.1 0 with
    | free => rfl
    | pos => exact False.elim (hp hc)
    | neg => simp_all
  · rintro ⟨hf, he⟩
    constructor
    · refine ⟨?_, he⟩
      rw [hf]
      decide
    · change c.1 0 ≠ CubeCoord.pos
      rw [hf]
      decide

end

section

open RACG Mirror
variable {V : Type} [DecidableEq V] {A : CommRel V}

/-! Face incidences of the truncated complex, including its new cut cells. -/

/-- A new cut cell has dimension `σ.card - 1` and requires a nonempty simplex. -/
def CutCell A := {σ : Finset V // σ.Nonempty ∧ IsSimplex A σ}

/-- Retained (possibly truncated) cubes and the new simplicial cut cells. -/
abbrev TruncatedCell (A : CommRel V) := QOld A ⊕ CutCell A

def TruncatedFace : TruncatedCell A → TruncatedCell A → Prop
  | .inl c, .inl d => c.1 ≤ d.1
  | .inr σ, .inr τ => σ.1 ⊆ τ.1
  | .inr σ, .inl c => σ.1 ⊆ c.1.spx ∧ c.1.sgn = 0
  | .inl _, .inr _ => False

theorem qCube_sgn_zero_of_face {c d : QCube A} (h : c ≤ d) (hc : c.sgn = 0) :
    d.sgn = 0 := by
  funext v
  by_cases hv : v ∈ d.spx
  · exact d.sgn_eq_zero v hv
  · exact (h.2 v hv).symm.trans (congrFun hc v)

instance : PartialOrder (TruncatedCell A) where
  le := TruncatedFace
  le_refl c := by
    cases c with
    | inl c => exact le_refl c.1
    | inr c => exact Finset.Subset.refl c.1
  le_trans c d e hcd hde := by
    cases c with
    | inl c =>
      cases d with
      | inl d =>
        cases e with
        | inl e => exact le_trans hcd hde
        | inr e => exact False.elim hde
      | inr d => exact False.elim hcd
    | inr c =>
      cases d with
      | inl d =>
        cases e with
        | inl e => exact ⟨hcd.1.trans hde.1, qCube_sgn_zero_of_face hde hcd.2⟩
        | inr e => exact False.elim hde
      | inr d =>
        cases e with
        | inl e => exact ⟨hcd.trans hde.1, hde.2⟩
        | inr e => exact hcd.trans hde
  le_antisymm c d hcd hdc := by
    cases c with
    | inl c =>
      cases d with
      | inl d => exact congrArg Sum.inl (Subtype.ext (le_antisymm hcd hdc))
      | inr d => exact False.elim hcd
    | inr c =>
      cases d with
      | inl d => exact False.elim hdc
      | inr d => exact congrArg Sum.inr (Subtype.ext (Finset.Subset.antisymm hcd hdc))

/-- A cut cell meets precisely the positive cubes whose directions contain its simplex. -/
theorem cut_le_old_iff σ c :
    (Sum.inr σ : TruncatedCell A) ≤ Sum.inl c ↔
      σ.1 ⊆ c.1.spx ∧ c.1.sgn = 0 := Iff.rfl

/-- Retained cubes embed as their actual truncated cells. -/
def oldCellIncl : QOld A → TruncatedCell A := Sum.inl

theorem oldCellIncl_monotone : Monotone (oldCellIncl (A := A)) := fun _ _ h => h

/-- Project a cut simplex to the positive cube containing it; retained cubes are fixed.
This supplies the comparison with the older cube-poset block model. -/
def truncatedCellRetraction : TruncatedCell A → QOld A
  | .inl c => c
  | .inr σ => posQCube ⟨σ.1, σ.2⟩

theorem truncatedCellRetraction_monotone : Monotone (truncatedCellRetraction (A := A)) := by
  intro c d h
  cases c with
  | inl c =>
    cases d with
    | inl d => exact h
    | inr d => exact False.elim h
  | inr σ =>
    cases d with
    | inl d =>
      refine ⟨h.1, ?_⟩
      intro v _
      change 0 = d.1.sgn v
      simp [h.2]
    | inr τ => exact posQCube_monotone h

/-- Every cell is a face of its retained-cube image. Thus the section and retraction
have a pointwise order homotopy, including the cut cells. -/
theorem truncatedCell_le_retraction (c : TruncatedCell A) :
    c ≤ oldCellIncl (truncatedCellRetraction c) := by
  cases c with
  | inl c => exact le_refl _
  | inr σ => exact ⟨Finset.Subset.refl _, rfl⟩

variable [Fintype V] in
/-- The cut incidence can also be read directly from the coordinates used by the collapse. -/
theorem cut_le_old_coordinate_iff σ c :
    (Sum.inr σ : TruncatedCell A) ≤ Sum.inl c ↔
      σ.1 ⊆ freeSet (qCubeToCoordinate c.1) ∧
        qCubeToCoordinate c.1 = posCube c.1.spx := by
  rw [cut_le_old_iff, freeSet_qCubeToCoordinate]
  constructor
  · rintro ⟨hs, hz⟩
    exact ⟨hs, qCubeToCoordinate_sgn_zero c.1 hz⟩
  · rintro ⟨hs, hz⟩
    refine ⟨hs, ?_⟩
    funext v
    by_cases hv : v ∈ c.1.spx
    · exact c.1.sgn_eq_zero v hv
    · rw [← qCubeToCoordinate_parity, hz]
      simp [posCube, hv]

/-! Dimension and coordinate indices of the actual truncated-cell incidence model. -/

def truncatedCellDimension : TruncatedCell A → ℕ
  | .inl c => c.1.spx.card
  | .inr σ => σ.1.card - 1

/-- Every proper face has strictly smaller dimension, including the new cut faces. -/
theorem truncatedCellDimension_strictMono : StrictMono (truncatedCellDimension (A := A)) := by
  intro c d hcd
  have hle := hcd.le
  have hne := hcd.ne
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      change c.1.spx.card < d.1.spx.card
      change c.1 ≤ d.1 at hle
      have hc := Finset.card_le_card hle.1
      by_contra hnot
      have hs :=
        Finset.eq_of_subset_of_card_le hle.1 (by omega)
      exact hne (congrArg Sum.inl (Subtype.ext (QCube.ext' hs hle.2)))
    | inr σ => exact False.elim hle
  | inr σ =>
    cases d with
    | inl d =>
      change σ.1.card - 1 < d.1.spx.card
      change σ.1 ⊆ d.1.spx ∧ d.1.sgn = 0 at hle
      have hc := Finset.card_le_card hle.1
      have hp := Finset.card_pos.mpr σ.2.1
      omega
    | inr τ =>
      change σ.1.card - 1 < τ.1.card - 1
      change σ.1 ⊆ τ.1 at hle
      have hc := Finset.card_le_card hle
      have hσ := Finset.card_pos.mpr σ.2.1
      have hτ := Finset.card_pos.mpr τ.2.1
      by_contra hnot
      have hs := Finset.eq_of_subset_of_card_le hle (by omega)
      exact hne (congrArg Sum.inr (Subtype.ext hs))

theorem truncatedCellDimension_monotone : Monotone (truncatedCellDimension (A := A)) :=
  truncatedCellDimension_strictMono.monotone

theorem truncatedCell_eq_of_le_of_dimension_eq {c d : TruncatedCell A}
    (hcd : c ≤ d) (hd : truncatedCellDimension c = truncatedCellDimension d) : c = d := by
  by_contra hne
  have hlt := truncatedCellDimension_strictMono (lt_of_le_of_ne hcd hne)
  omega

/-- The same indices as the geometric and oriented collapse routines. -/
def truncatedFaceIndex : TruncatedCell A → Cube V ⊕ Finset V
  | .inl c => .inl (qCubeToCoordinate c.1)
  | .inr σ => .inr σ.1

variable [Fintype V] in
theorem truncatedFaceIndex_injective : Function.Injective (truncatedFaceIndex (A := A)) := by
  intro c d he
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      have hcoord := Sum.inl.inj he
      have hcube := qCubeCoordinateEquiv.injective (Subtype.ext hcoord)
      exact congrArg Sum.inl (Subtype.ext hcube)
    | inr σ => cases he
  | inr σ =>
    cases d with
    | inl d => cases he
    | inr τ => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))

end

section

open RACG Mirror Comb

section
variable {V : Type} [DecidableEq V] {A : CommRel V}

/-! Retraction of the actual boundary with its cut facet deleted onto retained proper faces. -/

def fullCutCell (t : QOld A) (hne : t.1.spx.Nonempty) : CutCell A :=
  ⟨t.1.spx, hne, t.1.isSimplex⟩

def CutPuncturedBoundary t hne :=
  {c : TruncatedCell A // c < Sum.inl t ∧ c ≠ Sum.inr (fullCutCell t hne)}

def RetainedProperBoundary t := {c : QOld A // c < t}

instance (t : QOld A) hne :
    PartialOrder (CutPuncturedBoundary t hne) := Subtype.partialOrder _

instance (t : QOld A) : PartialOrder (RetainedProperBoundary t) := Subtype.partialOrder _

def cutBoundaryRetraction (t : QOld A) hne
    (c : CutPuncturedBoundary t hne) : RetainedProperBoundary t := by
  have hle :=
    truncatedCellRetraction_monotone c.2.1.le
  refine ⟨truncatedCellRetraction c.1, lt_of_le_of_ne hle ?_⟩
  intro he
  rcases c with ⟨c, hc⟩
  cases c with
  | inl d => exact hc.1.ne (congrArg Sum.inl he)
  | inr σ =>
    have hs := congrArg (fun d : QOld A => d.1.spx) he
    exact hc.2 (congrArg Sum.inr (Subtype.ext hs))

def cutBoundarySection (t : QOld A) hne
    (c : RetainedProperBoundary t) : CutPuncturedBoundary t hne :=
  ⟨Sum.inl c.1, lt_of_le_of_ne c.2.le fun h => c.2.ne (Sum.inl.inj h), by simp⟩

theorem cutBoundaryRetraction_monotone (t : QOld A) hne :
    Monotone (cutBoundaryRetraction t hne) := fun c d h => truncatedCellRetraction_monotone h

theorem cutBoundarySection_monotone (t : QOld A) hne :
    Monotone (cutBoundarySection t hne) := fun _ _ h => h

theorem cutBoundary_le_section_retraction (t : QOld A) hne
    c :
    c ≤ cutBoundarySection t hne (cutBoundaryRetraction t hne c) :=
  truncatedCell_le_retraction c.1

/-- The remaining simple-connectedness problem is exactly the retained proper-face boundary.
The retraction and its order homotopy are constructed, not assumed. -/
theorem cutPuncturedBoundary_simplyConnected_of_retained (t : QOld A)
    hne (hsc : SimplyConnected (orderCx (RetainedProperBoundary t))) :
    SimplyConnected (orderCx (CutPuncturedBoundary t hne)) := by
  intro a p hp
  let r := cutBoundaryRetraction t hne
  let s := cutBoundarySection t hne
  have hr := cutBoundaryRetraction_monotone t hne
  have hs := cutBoundarySection_monotone t hne
  have hn := hsc (r a) (mapPath (orderCxMap r hr) p) (isPath_mapPath (orderCxMap r hr) hp)
  have hpush := mapPath_htpy (orderCxMap s hs) hn
  have hnil : Htpy (orderCx (CutPuncturedBoundary t hne)) (s (r a)) (s (r a))
      (mapPath (orderCxMap (s ∘ r) (hs.comp hr)) p) [] := by
    simpa [mapPath, orderCxMap, List.map_map, Function.comp_def] using hpush
  have hid := (htpy_nil_mapPath_le_iff monotone_id (hs.comp hr)
    (cutBoundary_le_section_retraction t hne) hp).mpr hnil
  simpa [mapPath, orderCxMap] using hid

theorem cutPuncturedBoundary_connected_of_retained (t : QOld A)
    hne (hconn : IsConnected (orderCx (RetainedProperBoundary t))) :
    IsConnected (orderCx (CutPuncturedBoundary t hne)) := by
  intro a b
  obtain ⟨p, hp⟩ := hconn (cutBoundaryRetraction t hne a) (cutBoundaryRetraction t hne b)
  have hs := isPath_mapPath (orderCxMap (cutBoundarySection t hne)
    (cutBoundarySection_monotone t hne)) hp
  exact ⟨[ordPos (cutBoundary_le_section_retraction t hne a)] ++
      mapPath (orderCxMap (cutBoundarySection t hne) (cutBoundarySection_monotone t hne)) p ++
      [ordNeg (cutBoundary_le_section_retraction t hne b)],
    ((isPath_ordPos (cutBoundary_le_section_retraction t hne a)).append hs).append
      (isPath_ordNeg (cutBoundary_le_section_retraction t hne b))⟩

/-! Based path comparison for the actual truncated face poset, before collapse. -/

def truncatedRetractionHom :
    Hom (orderCx (TruncatedCell A)) (orderCx (QOld A)) :=
  orderCxMap truncatedCellRetraction truncatedCellRetraction_monotone

def truncatedSectionHom :
    Hom (orderCx (QOld A)) (orderCx (TruncatedCell A)) :=
  orderCxMap oldCellIncl oldCellIncl_monotone

/-- The retraction also reflects null homotopies at a new cut-cell basepoint. -/
theorem truncatedRetraction_pi1_injective_at (a : TruncatedCell A) :
    Function.Injective (pi1Map truncatedRetractionHom a) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨p⟩ hp
  let g : TruncatedCell A → TruncatedCell A := fun c =>
    oldCellIncl (truncatedCellRetraction c)
  have hg : Monotone g := oldCellIncl_monotone.comp truncatedCellRetraction_monotone
  have hnat := htpy_loop_mapPath_le monotone_id hg
    truncatedCell_le_retraction p.2
  have hnull :=
    Quotient.exact hp
  have hsec := mapPath_htpy truncatedSectionHom hnull
  have hgnil : Htpy (orderCx (TruncatedCell A)) (g a) (g a)
      (mapPath (orderCxMap g hg) p.1) [] := by
    simpa [g, truncatedSectionHom, truncatedRetractionHom, mapPath, orderCxMap,
      List.map_map, Function.comp_def] using hsec
  have hconj : Htpy (orderCx (TruncatedCell A)) (g a) (g a)
      ([ordNeg (truncatedCell_le_retraction a)] ++ p.1 ++
        [ordPos (truncatedCell_le_retraction a)]) [] := by
    simpa [mapPath, orderCxMap] using hnat.symm.trans hgnil
  have hstep := hconj.congr_append (isPath_ordPos (truncatedCell_le_retraction a))
    (isPath_ordNeg (truncatedCell_le_retraction a))
  have hc := htpy_ordPos_ordNeg (truncatedCell_le_retraction a)
  have hA := hc.congr_append (isPath_nil' a)
    (p.2.append (show IsPath (orderCx (TruncatedCell A)).src
      (orderCx (TruncatedCell A)).tgt
      [ordPos (truncatedCell_le_retraction a), ordNeg (truncatedCell_le_retraction a)]
      a a from ⟨rfl, rfl, rfl⟩))
  have hB := hc.congr_append p.2 (isPath_nil' a)
  have hstrip : Htpy (orderCx (TruncatedCell A)) a a
      ([ordPos (truncatedCell_le_retraction a)] ++
        ([ordNeg (truncatedCell_le_retraction a)] ++ p.1 ++
          [ordPos (truncatedCell_le_retraction a)]) ++
        [ordNeg (truncatedCell_le_retraction a)]) p.1 := by
    simpa [List.append_assoc] using hA.trans (by simpa using hB)
  have hkill : Htpy (orderCx (TruncatedCell A)) a a
      ([ordPos (truncatedCell_le_retraction a)] ++
        ([ordNeg (truncatedCell_le_retraction a)] ++ p.1 ++
          [ordPos (truncatedCell_le_retraction a)]) ++
        [ordNeg (truncatedCell_le_retraction a)]) [] := by
    exact hstep.trans (by simpa using hc)
  exact Quotient.sound (hstrip.symm.trans hkill)

theorem truncatedRetraction_pi1_surjective_at (a : TruncatedCell A) :
    Function.Surjective (pi1Map truncatedRetractionHom a) := by
  rintro ⟨p⟩
  let e := truncatedCell_le_retraction a
  let lp : Loop (orderCx (TruncatedCell A)) a :=
    ⟨[ordPos e] ++ mapPath truncatedSectionHom p.1 ++ [ordNeg e],
      ((isPath_ordPos e).append (isPath_mapPath truncatedSectionHom p.2)).append
        (isPath_ordNeg e)⟩
  refine ⟨Pi1.mk lp, Quotient.sound ?_⟩
  change Htpy (orderCx (QOld A)) (truncatedCellRetraction a) (truncatedCellRetraction a)
    (mapPath truncatedRetractionHom lp.val) p.val
  have hs := htpy_ordSelf_nil (truncatedCellRetraction a)
  have hn := htpy_revPath (isPath_ordPos (le_refl (truncatedCellRetraction a))) hs
  have hA := hs.congr_append (isPath_nil' (truncatedCellRetraction a))
    (p.2.append (isPath_ordNeg (le_refl (truncatedCellRetraction a))))
  have hB := hn.congr_append p.2 (isPath_nil' (truncatedCellRetraction a))
  simp only [List.nil_append, List.append_nil, revPath_nil] at hA hB
  have hh := hA.trans hB
  simpa [truncatedCellRetraction, oldCellIncl, loopSetoid, ordPos, ordNeg, lp, e, truncatedRetractionHom, truncatedSectionHom, mapPath, orderCxMap,
    List.map_map, Function.comp_def, revPath, revGerm] using hh

end

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The block is connected, so it carries a spanning tree -/

/-- Being joined by an edge path in the block. -/
def ConnQ a b :=
  ∃ p, IsPath (orderCx (QOld A)).src (orderCx (QOld A)).tgt p a b

namespace ConnQ

omit [Fintype V]

theorem refl (a : QOld A) : ConnQ a a := ⟨[], rfl⟩

theorem symm {a b : QOld A} (h : ConnQ a b) : ConnQ b a :=
  ⟨revPath h.choose, isPath_revPath h.choose_spec⟩

theorem trans {a b c : QOld A} (h : ConnQ a b) (h' : ConnQ b c) : ConnQ a c :=
  ⟨h.choose ++ h'.choose, h.choose_spec.append h'.choose_spec⟩

theorem of_le {a b : QOld A} (h : a ≤ b) : ConnQ a b := ⟨[ordPos h], isPath_ordPos h⟩

theorem of_ge {a b : QOld A} (h : b ≤ a) : ConnQ a b := ⟨[ordNeg h], isPath_ordNeg h⟩

end ConnQ

/-- **A vertex cube**: the cube `(∅, ξ)` of a nonzero sign vector. -/
def vtxCube (ξ : V → ZMod 2) (hξ : ξ ≠ 0) : QOld A :=
  ⟨⟨∅, ξ, isSimplex_empty, fun v hv => absurd hv (Finset.notMem_empty v)⟩,
    fun h => hξ h.2⟩

/-- **An edge cube**: the cube `({v}, ξ)` with the sign at `v` normalised away. -/
def oneCube (v : V) (ξ : V → ZMod 2) : QOld A :=
  ⟨⟨{v}, Function.update ξ v 0, isSimplex_singleton v, fun w hw => by
      simp_all⟩,
    fun h => by simp_all⟩

section

omit [Fintype V]

theorem vtxCube_le_oneCube {ξ : V → ZMod 2} hξ v :
    (vtxCube ξ hξ : QOld A) ≤ oneCube v ξ := by
  refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
  simp_all [oneCube, vtxCube]

theorem vtxCube_update_le_oneCube {ξ : V → ZMod 2} v a
    h :
    (vtxCube (Function.update ξ v a) h : QOld A) ≤ oneCube v ξ := by
  refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
  simp_all [oneCube, vtxCube]

end

/-- The support of a sign vector. -/
def sgnSupport (ξ : V → ZMod 2) :=
  Finset.univ.filter fun v => ξ v ≠ 0

omit [DecidableEq V] in
theorem mem_sgnSupport {ξ : V → ZMod 2} {v : V} : v ∈ sgnSupport ξ ↔ ξ v ≠ 0 := by
  simp [sgnSupport]

/-- The distinguished sign vector: `1` at `v₀` and `0` elsewhere. -/
def unitSgn (v₀ : V) : V → ZMod 2 := fun w => if w = v₀ then 1 else 0

omit [Fintype V] in
theorem unitSgn_ne_zero v₀ : unitSgn (V := V) v₀ ≠ 0 := by
  intro h
  simpa [unitSgn] using congrFun h v₀

/-- **Every vertex cube whose sign at `v₀` is `1` is joined to the distinguished one.** -/
theorem connQ_vtxCube_unit v₀ :
    ∀ n ξ hξ, ξ v₀ = 1 → (sgnSupport ξ).card = n →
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
        · subst hw
          simp [unitSgn, hv₀]
        · have : ξ w = 0 := by
            by_contra hne
            exact hw (hsupp w hne)
          simp [unitSgn, hw, this]
      subst hxi
      exact ConnQ.refl _
    · push_neg at hsupp
      obtain ⟨w, hw, hwv⟩ := hsupp
      set ξ' := Function.update ξ w 0 with hξ'
      have hξ'v₀ : ξ' v₀ = 1 := by
        rw [hξ', Function.update_apply, if_neg (Ne.symm hwv), hv₀]
      have hξ'ne : ξ' ≠ 0 := by
        intro h
        simpa [hξ'v₀] using congrFun h v₀
      -- the two vertex cubes are both faces of the edge cube at `w`
      have hstep : ConnQ (vtxCube ξ hξ : QOld A) (vtxCube ξ' hξ'ne) :=
        (ConnQ.of_le (vtxCube_le_oneCube hξ w)).trans
          (ConnQ.of_ge (vtxCube_update_le_oneCube w 0 hξ'ne))
      -- the support has become smaller
      have hsub : sgnSupport ξ' ⊂ sgnSupport ξ := by
        constructor
        · intro x hx
          rw [mem_sgnSupport] at hx ⊢
          by_cases hxw : x = w
          · subst hxw
            simp [hξ'] at hx
          · rwa [hξ', Function.update_apply, if_neg] at hx
        · intro hle
          have := hle (mem_sgnSupport.2 hw)
          rw [mem_sgnSupport, hξ'] at this
          simp at this
      have hlt : (sgnSupport ξ').card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      exact hstep.trans (ih _ hlt ξ' hξ'ne hξ'v₀ rfl)

omit [Fintype V] in
/-- **Every cell of the block is joined to a vertex cube.** -/
theorem connQ_to_vtxCube (c : QOld A) :
    ∃ (ξ : V → ZMod 2) (hξ : ξ ≠ 0), ConnQ c (vtxCube ξ hξ) := by
  by_cases hs : c.1.spx = ∅
  · have hne := fun h => c.2 ⟨hs, h⟩
    refine ⟨c.1.sgn, hne, ?_⟩
    have hEq : c = vtxCube c.1.sgn hne := by
      apply Subtype.ext
      exact QCube.ext' (hs) fun v _ => rfl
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
        (ConnQ.of_ge (vtxCube_update_le_oneCube v₀ 1 hξ₁ne))
    exact hfirst.trans (connQ_vtxCube_unit v₀ _ ξ₁ hξ₁ne hξ₁v₀ rfl)
  intro a b
  exact (key a).trans (key b).symm

/-- **The block carries a spanning tree with any prescribed root**, in particular one rooted at a
cell of the cut surface. -/
theorem exists_spanningTree_qOld [Nonempty V] r :
    ∃ T : SpanningTree (orderCx (QOld A)), T.root = r :=
  SpanningTree.exists_of_isConnected isConnected_orderCx_qOld r

end

section

open RACG Mirror Comb Nerve
variable {V P : Type} [DecidableEq V] [PartialOrder P] {A : CommRel V} (f : P → QOld A)

/-! Pulling a genuine old-cell covering back to the actual truncated block. -/

abbrev TruncatedCover := PosetCoverPullback f truncatedCellRetraction

abbrev truncatedCoverProjection :=
  posetPullbackProjection f truncatedCellRetraction

abbrev truncatedCoverRetraction :=
  posetPullbackOriginal f truncatedCellRetraction

theorem truncatedCoverProjection_isPosetCover (hf : IsPosetCover f) :
    IsPosetCover (truncatedCoverProjection f) :=
  hf.pullback truncatedCellRetraction truncatedCellRetraction_monotone

def truncatedCoverSection (p : P) : TruncatedCover f :=
  ⟨(p, oldCellIncl (f p)), rfl⟩

theorem truncatedCoverSection_monotone (hf : Monotone f) :
    Monotone (truncatedCoverSection f) := fun _ _ h => ⟨h, oldCellIncl_monotone (hf h)⟩

theorem truncatedCover_le_section_retraction p :
    p ≤ truncatedCoverSection f (truncatedCoverRetraction f p) := by
  refine ⟨le_refl _, ?_⟩
  change p.1.2 ≤ oldCellIncl (f p.1.1)
  rw [p.2]
  exact truncatedCell_le_retraction p.1.2

/-- Actual filling reflection in every old-cell covering, without a homology hypothesis. -/
theorem truncatedCoverRetraction_reflects_boundaries (hf : Monotone f)
    c (hc : c ∈ Inc (TruncatedCover f))
    (hcyc : Nerve.bdry c = 0)
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y = cmap (truncatedCoverRetraction f) c) :
    ∃ y ∈ Inc (TruncatedCover f), Nerve.bdry y = c :=
  boundary_reflection_of_upper_section (truncatedCoverRetraction f) (truncatedCoverSection f)
    (posetPullbackOriginal_monotone f _) (truncatedCoverSection_monotone f hf)
    (truncatedCover_le_section_retraction f) c hc hcyc hbound

end

open RACG Mirror Comb
variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-! Concrete fillings of the cut-surface loops in the full cube quotient. -/

/-- Restore the deleted all-positive corner of the cube quotient. -/
def positiveCorner : QCube A :=
  ⟨∅, 0, by simp [IsSimplex], fun _ _ => rfl⟩

/-- The actual surface inclusion in the full cube quotient. -/
def surfaceFullCube (σ : NeSpx A) := (posQCube σ).val

theorem surfaceFullCube_monotone : Monotone (surfaceFullCube A) :=
  posQCube_monotone

theorem positiveCorner_le_surface σ :
    positiveCorner A ≤ surfaceFullCube A σ :=
  ⟨Finset.empty_subset _, fun _ _ => rfl⟩

/-- Every actual surface loop contracts through the restored positive corner. -/
theorem surfaceFullCube_loop_null {σ : NeSpx A}
    {p : List ((orderCx (NeSpx A)).E × Bool)}
    (hp : IsPath (orderCx (NeSpx A)).src (orderCx (NeSpx A)).tgt p σ σ) :
    Htpy (orderCx (QCube A)) (surfaceFullCube A σ) (surfaceFullCube A σ)
      (mapPath (orderCxMap (surfaceFullCube A) (surfaceFullCube_monotone A)) p) [] :=
  htpy_nil_mapPath_of_const_le (surfaceFullCube_monotone A) (surfaceFullCube_monotone A)
    (fun _ => le_refl _) (positiveCorner A) (positiveCorner_le_surface A) hp

end FiniteChains.Davis
