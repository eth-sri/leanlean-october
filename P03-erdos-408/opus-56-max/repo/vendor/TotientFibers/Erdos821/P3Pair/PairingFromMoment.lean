module

public import Erdos821.S2.GhostTasks
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.CategoryTheory.Countable
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic

@[expose] public noncomputable section

set_option maxHeartbeats 1000000

open Filter

open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

private theorem spectral_holder {E } [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsPositive) (R : ℕ) (hR : 1 ≤ R) (x) :
    (inner ℂ x (T x)).re ≤
      (‖x‖ ^ 2) ^ (1 - (R : ℝ)⁻¹) *
        (inner ℂ x ((T ^ R) x)).re ^ (R : ℝ)⁻¹ := by
  classical
  let hS := hT.isSymmetric
  let n := Module.finrank ℂ E
  let b := hS.eigenvectorBasis rfl
  let c : Fin n → ℂ := (b.repr x).ofLp
  let lam : Fin n → ℝ := hS.eigenvalues rfl
  have hlam (i : Fin n) : 0 ≤ lam i := by
    exact hT.nonneg_eigenvalues rfl i
  have hcoord (k : ℕ) (i : Fin n) :
      (b.repr ((T ^ k) x)).ofLp i = (lam i : ℝ) ^ k * c i := by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [pow_succ' T k, Module.End.mul_apply]
      calc
        (b.repr (T _)).ofLp i =
            lam i * (b.repr ((T ^ k) x)).ofLp i := by
          simpa [b, lam] using hS.eigenvectorBasis_apply_self_apply rfl ((T ^ k) x) i
        _ = _ := by grind
  have hquad (k : ℕ) :
      (inner ℂ x ((T ^ k) x)).re =
        ∑ i : Fin n, lam i ^ k * ‖c i‖ ^ 2 := by
    have hterm (i : Fin n) :
        star (c i) * (((lam i : ℝ) : ℂ) ^ k * c i) =
          ((lam i ^ k * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      calc
        _ = ((lam i : ℝ) : ℂ) ^ k * (star (c i) * c i) := by ring
        _ = ((lam i : ℝ) : ℂ) ^ k * (‖c i‖ : ℂ) ^ 2 :=
          congrArg (fun z : ℂ => (lam i : ℝ) ^ k * z) (Complex.conj_mul' (c i))
        _ = _ := by norm_cast
    have hinner : inner ℂ x ((T ^ k) x) =
        ∑ i : Fin n, ((lam i ^ k * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← b.repr.inner_map_map x ((T ^ k) x), PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [RCLike.inner_apply', hcoord]
      simpa [c] using hterm i
    simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hinner
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, ‖c i‖ ^ 2 := by
    calc
      _ = _ := by simp
      _ = _ := EuclideanSpace.norm_sq_eq (b.repr x)
      _ = _ := by rfl
  have hw (i : Fin n) : 0 ≤ ‖c i‖ ^ 2 := sq_nonneg _
  have := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := (R : ℝ)) (by exact_mod_cast hR)
      (fun i => ‖c i‖ ^ 2) lam hw hlam
  calc
    (inner ℂ x (T x)).re = ∑ i : Fin n, ‖c i‖ ^ 2 * lam i := by
      simpa [mul_comm] using hquad 1
    _ ≤ (∑ i : Fin n, ‖c i‖ ^ 2) ^ (1 - (R : ℝ)⁻¹) *
        (∑ i : Fin n, ‖c i‖ ^ 2 * lam i ^ R) ^ (R : ℝ)⁻¹ := by
      simpa [mul_comm] using this
    _ = (‖x‖ ^ 2) ^ (1 - (R : ℝ)⁻¹) *
        (inner ℂ x ((T ^ R) x)).re ^ (R : ℝ)⁻¹ := by rw [hnorm, hquad R]; simp [mul_comm]

private theorem pattern_D_le_sup_pow {P : PrimeGroups} {J ell m }
    (ν : Pattern P J ell m) (a) (u) :
    ν.D a u ≤ P.allPrimes.sup id ^ (J * P.count) := by
  classical
  let S := P.allPrimes.sup id
  have hval (g : P.Group) (i : Fin J) :
      (if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val) ≤ S := by
    split_ifs with hi
    · exact Finset.le_sup (s := P.allPrimes) (f := id) (b := (u g i).val)
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (u g i).property⟩)
    · exact Finset.le_sup (s := P.allPrimes) (f := id) (b := (a g (ν.slot i)).val)
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (a g (ν.slot i)).property⟩)
  calc
    ν.D a u = ∏ z ∈ (Finset.univ : Finset P.Group).product (Finset.univ : Finset (Fin J)),
        if z.2 ∈ ν.changed z.1 then (u z.1 z.2).val else (a z.1 _).val := by
      simpa [Pattern.D] using
        (Finset.prod_product' (Finset.univ : Finset P.Group) (Finset.univ : Finset (Fin J))
          (fun g i => if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val)).symm
    _ ≤ S ^ ((Finset.univ : Finset P.Group).product (Finset.univ : Finset (Fin J))).card :=
      Finset.prod_le_pow_card _ _ S (by
        grind)
    _ = S ^ (J * P.count) := by simp [mul_comm]

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

private theorem displacement_mem_neighbors (a b : A.State) (ν : Pattern P J F.ell m)
    (labels) (u)
    (htrans : b.1 = a.1 + A.k * (ν.D labels u : ℤ)) :
    b ∈ A.neighbors a.1 := by
  have hD := pattern_D_le_sup_pow ν labels u
  have hcast : Int.natAbs (A.k * ν.D labels u) ≤ A.stepBound := by
    exact_mod_cast show Int.natAbs (A.k * ν.D labels u) ≤ A.k.natAbs * P.allPrimes.sup id ^ (J * P.count) by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        gcongr
  have hdisp := abs_le.mp (show |A.k * (ν.D labels u)| ≤ A.stepBound by grind)
  simp [Model.neighbors, show b.1 ∈ Finset.Icc (a.1 - A.stepBound) (a.1 + A.stepBound) by grind]

section
variable (z z' : A.State)

private theorem physicalKernel_false_zero_of_not_neighbor
    (hz : z' ∉ A.neighbors z.1) : A.physicalKernel false z z' = 0 := by
  classical
  have hraw (π τ : P.Permutations (J + F.ell)) :
      A.physicalRaw false (z.1, P.act π z.2) (z'.1, P.act τ z'.2) = 0 := by
    unfold Model.physicalRaw
    by_cases hphys : P.physical (J + F.ell) z.1 (P.act π z.2) ∧
        P.physical (J + F.ell) z'.1 (P.act τ z'.2)
    · simp only [ite_eq_left hphys]
      apply Finset.sum_eq_zero
      intro v hv
      apply Finset.sum_eq_zero
      grind [displacement_mem_neighbors]
    grind
  simp [Model.physicalKernel, hraw]

private theorem neighbors_symm :
    z' ∈ A.neighbors z.1 ↔ z ∈ A.neighbors z'.1 := by
  simp [Model.neighbors]
  omega

private theorem adjointKernel_zero_of_not_neighbor
    (hz : z' ∉ A.neighbors z.1) : A.adjointKernel z z' = 0 := by
  simp [Model.adjointKernel, physicalKernel_false_zero_of_not_neighbor A z' z (by grind [neighbors_symm])]

end

private theorem kernelComp_eq_sum_neighbors (a b) :
    kernelComp (A.physicalKernel false) A.adjointKernel a b =
      ∑ z ∈ A.neighbors a.1,
        A.physicalKernel false a z * A.adjointKernel z b := by
  unfold kernelComp
  apply tsum_eq_sum
  intro z hz
  simp [physicalKernel_false_zero_of_not_neighbor A a z hz]

def twoNeighbors (a : A.State)  :=
  (A.neighbors a.1).biUnion fun z => A.neighbors z.1

private theorem kernelComp_zero_of_not_twoNeighbors (a b)
    (h : b ∉ twoNeighbors A a) : kernelComp (A.physicalKernel false)
      A.adjointKernel a b = 0 := by
  rw [kernelComp_eq_sum_neighbors]
  apply Finset.sum_eq_zero
  intro z hz
  have hbz : b ∉ A.neighbors z.1 := by
    intro hbz
    exact h (Finset.mem_biUnion.mpr ⟨z, hz, hbz⟩)
  simp [adjointKernel_zero_of_not_neighbor A z b hbz]

private theorem kernelComp_eq_twoNeighbors (f) (a b) :
    kernelComp (kernelComp (A.physicalKernel false) A.adjointKernel) f a b =
      ∑ z ∈ twoNeighbors A a,
        kernelComp (A.physicalKernel false) A.adjointKernel a z * f z b := by
  apply tsum_eq_sum
  intro z hz
  simp [kernelComp_zero_of_not_twoNeighbors A a z hz]

end

def twoReach {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (s : Finset A.State) : ℕ → Finset A.State
  | 0 => s
  | n + 1 => twoReach A s n ∪ (twoReach A s n).biUnion (twoNeighbors A)

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (s : Finset A.State)

private theorem twoReach_mono (n : ℕ) :
    twoReach A s n ⊆ twoReach A s (n + 1) := by
  intro z hz
  simp only [twoReach, Finset.mem_union]
  exact Or.inl hz

private theorem twoReach_subset {n r : ℕ} (h : n ≤ r) :
    twoReach A s n ⊆ twoReach A s r := by
  induction r with
  | zero =>
    grind
  | succ r ih =>
    grind [twoReach_mono]

private theorem twoHop_mem_reach_succ (n : ℕ)
    {a z : A.State} (ha : a ∈ twoReach A s n) (hz : z ∈ twoNeighbors A a) :
    z ∈ twoReach A s (n + 1) := by
  simp only [twoReach, Finset.mem_union]
  grind

end

private def finiteKernelPower {α : Type*} (B : α → α → ℂ) (S : Finset α) :
    ℕ → α → α → ℂ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, b => ∑ z ∈ S, B a z * finiteKernelPower B S n z b

private theorem kernelPower_eq_finite {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (s : Finset A.State) (R n k : ℕ)
    (hk : k + n ≤ R) (a b : A.State)
    (ha : a ∈ twoReach A s k) :
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) n a b =
      finiteKernelPower (kernelComp (A.physicalKernel false) A.adjointKernel)
        (twoReach A s R) n a b := by
  induction n generalizing k a with
  | zero => rfl
  | succ n ih =>
    rw [kernelPower, kernelComp_eq_twoNeighbors]
    calc
      _ =
          ∑ z ∈ twoNeighbors A a,
            kernelComp (A.physicalKernel false) A.adjointKernel a z *
              finiteKernelPower (kernelComp (A.physicalKernel false) A.adjointKernel)
                (twoReach A s R) n z b := by
            apply Finset.sum_congr rfl
            intro z hz
            have hz' := twoHop_mem_reach_succ A s k ha hz
            grind
      _ = _ := by
            refine Finset.sum_subset (show twoNeighbors A a ⊆ twoReach A s R by
                intro z hz
                exact (twoReach_subset A s (by omega))
                  (twoHop_mem_reach_succ A s k ha hz)) ?_
            intro z hz hnot
            simp [kernelComp_zero_of_not_twoNeighbors A a z hnot]

private def finiteKernelMatrix {α } [DecidableEq α] (S : Finset α)
    (B : α → α → ℂ) : Matrix {x : α // x ∈ S} {x : α // x ∈ S} ℂ :=
  fun i j => B i.1 j.1

private theorem matrix_pow_apply_eq_finiteKernelPower {α : Type*} [DecidableEq α]
    (S : Finset α) [Fintype {x : α // x ∈ S}] [DecidableEq {x : α // x ∈ S}]
    (B : α → α → ℂ) :
    ∀ (n : ℕ) (i j : {x : α // x ∈ S}),
      (finiteKernelMatrix S B ^ n) i j = finiteKernelPower B S n i.1 j.1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro i j
    by_cases hij : i = j
    · subst j
      simp [finiteKernelPower]
    · simp [finiteKernelPower, hij, show i.1 ≠ j.1 by grind]
  | succ n ih =>
    intro i j
    rw [pow_succ' (finiteKernelMatrix S B) n, Matrix.mul_apply]
    simp_rw [ih]
    symm
    exact Finset.sum_subtype S (by simp) _

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (S : Finset A.State)

def neighborUnion  :=
  S.biUnion fun z => A.neighbors z.1

private theorem neighbors_subset_neighborUnion
    {a } (ha : a ∈ S) : A.neighbors a.1 ⊆ neighborUnion A S := by
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨a, ha, hz⟩

section
variable (T : Finset A.State)

private def finitePhysicalMatrix :
    Matrix {z // z ∈ S} {z // z ∈ T} ℂ :=
  fun x y => A.physicalKernel false x.1 y.1

private theorem kernelComp_eq_matrix_gram
    (hST : ∀ a ∈ S, A.neighbors a.1 ⊆ T)
    (a b) (ha : a ∈ S) (hb : b ∈ S) :
    kernelComp (A.physicalKernel false) A.adjointKernel a b =
      (finitePhysicalMatrix A S T * Matrix.conjTranspose (finitePhysicalMatrix A S T))
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  let C : Matrix {z // z ∈ S} {z // z ∈ T} ℂ := finitePhysicalMatrix A S T
  calc
    kernelComp (A.physicalKernel false) A.adjointKernel a b =
        _ :=
      kernelComp_eq_sum_neighbors A a b
    _ = ∑ z ∈ T, A.physicalKernel false a z * star (A.physicalKernel false b z) := by
      refine Finset.sum_subset (hST a ha) ?_
      intro z hz hnot
      simp [physicalKernel_false_zero_of_not_neighbor A a z hnot]
    _ = ∑ z : {z // z ∈ T},
          A.physicalKernel false a z.1 * star (A.physicalKernel false b z.1) :=
      Finset.sum_subtype T (by simp) _
    _ = _ := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, finitePhysicalMatrix]

end

end

private theorem gram_toEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (C : Matrix ι κ ℂ) :
    (C * Matrix.conjTranspose C).toEuclideanLin =
      C.toEuclideanLin.comp C.toEuclideanLin.adjoint := by
  calc
    (C * Matrix.conjTranspose C).toEuclideanLin =
        C.toEuclideanLin.comp (Matrix.conjTranspose C).toEuclideanLin := by
      simp
    _ = C.toEuclideanLin.comp C.toEuclideanLin.adjoint := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private theorem matrix_toEuclideanLin_mul {m n o : Type*} [Fintype n] [DecidableEq n]
    [Fintype o] [DecidableEq o] (A : Matrix m n ℂ) (B : Matrix n o ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  simp [Matrix.toEuclideanLin]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)

private theorem matrix_pow_toEuclideanLin (R) :
    (G ^ R).toEuclideanLin = G.toEuclideanLin ^ R := by
  simp

private theorem posSemidef_quadratic_le_trace (hG : G.PosSemidef) (x) :
    (inner ℂ x (G.toEuclideanLin x)).re ≤ G.trace.re * ‖x‖ ^ 2 := by
  classical
  let T := G.toEuclideanLin
  have hT : T.IsPositive := by
    change G.toEuclideanLin.IsPositive
    exact (Matrix.isPositive_toEuclideanLin_iff (A := G)).2 hG
  let hS := hT.isSymmetric
  let n := Module.finrank ℂ (EuclideanSpace ℂ ι)
  let b := hS.eigenvectorBasis rfl
  let c : Fin n → ℂ := fun i => (b.repr x).ofLp i
  let lam : Fin n → ℝ := hS.eigenvalues rfl
  have hlam (i : Fin n) : 0 ≤ lam i := hT.nonneg_eigenvalues rfl i
  have hcoord (k : ℕ) (i : Fin n) :
      (b.repr ((T ^ k) x)).ofLp i = (lam i : ℝ) ^ k * c i := by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [pow_succ' T k, Module.End.mul_apply]
      calc
        (b.repr (T _)).ofLp i =
            lam i * (b.repr ((T ^ k) x)).ofLp i := by
          simpa [b, lam] using hS.eigenvectorBasis_apply_self_apply rfl ((T ^ k) x) i
        _ = _ := by rw [ih]; ring
  have hquad (k : ℕ) :
      (inner ℂ x ((T ^ k) x)).re =
        ∑ i : Fin n, lam i ^ k * ‖c i‖ ^ 2 := by
    have hterm (i : Fin n) :
        star (c i) * (((lam i : ℝ) : ℂ) ^ k * c i) =
          (lam i ^ k * ‖c i‖ ^ 2 : ℂ) := by
      calc
        _ = ((lam i : ℝ) : ℂ) ^ k * (star (c i) * c i) := by ring
        _ = _ :=
          congrArg (fun z => ((lam i : ℝ) : ℂ) ^ k * z) (Complex.conj_mul' (c i))
        _ = _ := by norm_cast
    have hinner : inner ℂ x ((T ^ k) x) =
        ∑ i : Fin n, ((lam i ^ k * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← b.repr.inner_map_map x ((T ^ k) x), PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [RCLike.inner_apply', hcoord]
      simpa [c] using hterm i
    have hre := congrArg Complex.re hinner
    simpa only [Complex.re_sum, Complex.ofReal_re] using hre
  have hLamBound (i : Fin n) : lam i ≤ ∑ j : Fin n, lam j :=
    Finset.single_le_sum (fun j hj => hlam j) (Finset.mem_univ i)
  calc
    (inner ℂ x (T x)).re = ∑ i : Fin n, lam i * ‖c i‖ ^ 2 := by
      simpa using hquad 1
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, lam j) * ‖c i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hLamBound i) (sq_nonneg _)
    _ = (∑ j : Fin n, lam j) * ∑ i : Fin n, ‖c i‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = G.trace.re * ‖x‖ ^ 2 := by rw [show ∑ i : Fin n, lam i = G.trace.re by
        rw [← show T.trace ℂ (EuclideanSpace ℂ ι) = G.trace by
            change (Matrix.toEuclideanLin G).trace ℂ (EuclideanSpace ℂ ι) = G.trace
            simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
              Matrix.trace_toLin_eq G (EuclideanSpace.basisFun ι ℂ).toBasis]
        exact (hS.re_trace_eq_sum_eigenvalues rfl).symm, show ‖x‖ ^ 2 = ∑ i : Fin n, ‖c i‖ ^ 2 by
            calc
              _ = _ := by rw [← b.repr.norm_map]
              _ = _ := EuclideanSpace.norm_sq_eq (b.repr x)
              _ = _ := by rfl]

end

section
variable {S T I : Type*} [Fintype S] [Fintype T] [Fintype I] [DecidableEq S] [DecidableEq T] [DecidableEq I] (C : Matrix S T ℂ) (U : Matrix S I ℂ) (R : ℕ) (hR : 1 ≤ R) (c : EuclideanSpace ℂ I) (g : EuclideanSpace ℂ T)
include hR

private theorem finite_matrix_pairing_sq_bound :
    ‖inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin g)‖ ^ 2 ≤
      ‖g‖ ^ 2 * (‖U.toEuclideanLin c‖ ^ 2) ^ (1 - (R : ℝ)⁻¹) *
        ((Matrix.conjTranspose U * (C * Matrix.conjTranspose C) ^ R * U).trace.re * ‖c‖ ^ 2) ^ (R : ℝ)⁻¹ := by
  classical
  let G : Matrix S S ℂ := C * Matrix.conjTranspose C
  let B : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S := G.toEuclideanLin
  let H : Matrix I I ℂ := Matrix.conjTranspose U * G ^ R * U
  let Um : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ S := U.toEuclideanLin
  let Cm : EuclideanSpace ℂ T →ₗ[ℂ] EuclideanSpace ℂ S := C.toEuclideanLin
  have hBdecomp : B = Cm.comp Cm.adjoint := by
    exact gram_toEuclideanLin C
  have hGpos : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
  have hHpos : H.PosSemidef := (hGpos.pow R).conjTranspose_mul_mul_same U
  let F : EuclideanSpace ℂ S := Um c
  have hQ : inner ℂ c (H.toEuclideanLin c) = inner ℂ F ((B ^ R) F) := by
    rw [show H.toEuclideanLin = Um.adjoint.comp ((B ^ R).comp Um) by
        dsimp [H, Um, B]
        rw [matrix_toEuclideanLin_mul, matrix_toEuclideanLin_mul,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, matrix_pow_toEuclideanLin]
        simp only [LinearMap.comp_assoc]]
    simpa [F, LinearMap.comp_apply] using
      LinearMap.adjoint_inner_right Um c ((B ^ R) (Um c))
  have hQle : (inner ℂ F ((B ^ R) F)).re ≤ H.trace.re * ‖c‖ ^ 2 := by
    rw [← hQ]
    exact posSemidef_quadratic_le_trace H hHpos c
  have hQnonneg : 0 ≤ (inner ℂ F ((B ^ R) F)).re := by
    rw [← hQ]
    exact (show (inner ℂ c (H.toEuclideanLin c)).re = (star c ⬝ᵥ H *ᵥ c).re by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro i hi
        ring).symm ▸ (Complex.nonneg_iff.mp (hHpos.dotProduct_mulVec_nonneg c)).1
  have hCSsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (show ‖inner ℂ F (Cm g)‖ ≤ ‖Cm.adjoint F‖ * ‖g‖ by
      calc
        _ = _ := by
          rw [← LinearMap.adjoint_inner_left Cm g F]
        _ ≤ _ := norm_inner_le_norm _ _)
  calc
    _ ≤ _ := hCSsq
    _ = ‖g‖ ^ 2 * ‖Cm.adjoint F‖ ^ 2 := by ring
    _ ≤ _ := by
      simpa [F, Um, H, G, mul_assoc] using
        mul_le_mul_of_nonneg_left (by
            calc
              _ = _ := show ‖Cm.adjoint F‖ ^ 2 = (inner ℂ F (B F)).re by
                  calc
                    _ =
                        _ := by
                          simp [pow_two]
                    _ = _ :=
                      congrArg Complex.re (LinearMap.adjoint_inner_left Cm (Cm.adjoint F) F)
                    _ = _ := by
                      simp [hBdecomp, LinearMap.comp_apply]
              _ ≤ _ := spectral_holder B (by
                      rw [hBdecomp]
                      exact LinearMap.isPositive_self_comp_adjoint Cm) R hR F
              _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr) (by positivity)) (sq_nonneg (‖g‖))

private theorem finite_matrix_pairing_bound
    (hd : 0 ≤ (Matrix.conjTranspose U * (C * Matrix.conjTranspose C) ^ R * U).trace.re * ‖c‖ ^ 2) :
    ‖inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin g)‖ ≤
      ‖g‖ * Real.sqrt ((‖U.toEuclideanLin c‖ ^ 2) ^ (1 - (R : ℝ)⁻¹)) *
        Real.sqrt (((Matrix.conjTranspose U * (C * Matrix.conjTranspose C) ^ R * U).trace.re *
          ‖c‖ ^ 2) ^ (R : ℝ)⁻¹) := by
  let d : ℝ := (Matrix.conjTranspose U * (C * Matrix.conjTranspose C) ^ R * U).trace.re *
      ‖c‖ ^ 2
  let A : ℝ := ‖g‖ * Real.sqrt ((‖U.toEuclideanLin c‖ ^ 2) ^ (1 - (R : ℝ)⁻¹)) *
    Real.sqrt (d ^ (R : ℝ)⁻¹)
  have hd' : 0 ≤ d := hd
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      calc
        _ ≤ _ := finite_matrix_pairing_sq_bound C U R hR c g
        _ = _ := (show A ^ 2 = ‖g‖ ^ 2 * (‖U.toEuclideanLin c‖ ^ 2) ^ (1 - (R : ℝ)⁻¹) * d ^ (R : ℝ)⁻¹ by
            dsimp [A]
            rw [mul_pow, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (sq_nonneg _) _),
              Real.sq_sqrt (Real.rpow_nonneg hd' _)]).symm)

end

private theorem physical_act_iff {P : PrimeGroups} {M }
    (π) (n) (a) :
    P.physical M n (P.act π a) ↔ P.physical M n a := by
  constructor
  · intro h g
    obtain ⟨hi, hd⟩ := h g
    constructor
    · intro i j hij
      have h' : (P.act π a) g ((π g).symm i) = (P.act π a) g ((π g).symm j) := by
        simpa [PrimeGroups.act] using hij
      simpa using congrArg (π g) (hi h')
    · intro i
      simpa [PrimeGroups.act] using hd ((π g).symm i)
  · intro h g
    obtain ⟨hi, hd⟩ := h g
    constructor
    · intro i j hij
      exact (π g).injective (hi (by simpa [PrimeGroups.act] using hij))
    · intro i
      simpa [PrimeGroups.act] using hd _

section
variable {F : FixedData} {P : PrimeGroups}

section
variable {J m : ℕ} (A : Model F P J m) (z z' : A.State)

private theorem physicalKernel_false_zero_of_invalid_left
    (hz : ¬ P.physical (J + F.ell) z.1 z.2) :
    A.physicalKernel false z z' = 0 := by
  classical
  unfold Model.physicalKernel
  have hraw (π τ : P.Permutations (J + F.ell)) :
      A.physicalRaw false (z.1, P.act π z.2) (z'.1, P.act τ z'.2) = 0 := by
    unfold Model.physicalRaw
    grind [physical_act_iff]
  simp [hraw]

private theorem physicalKernel_false_zero_of_invalid_right
    (hz : ¬ P.physical (J + F.ell) z'.1 z'.2) :
    A.physicalKernel false z z' = 0 := by
  classical
  unfold Model.physicalKernel
  have hraw (π τ : P.Permutations (J + F.ell)) :
      A.physicalRaw false (z.1, P.act π z.2) (z'.1, P.act τ z'.2) = 0 := by
    unfold Model.physicalRaw
    grind [physical_act_iff]
  simp [hraw]

end

private theorem markMass_nonneg_of_admissible {x }
    (hP : P.Admissible F x) (M) : 0 ≤ P.markMass M := by
  rcases hP with ⟨_, _, _, _, hV, _⟩
  unfold PrimeGroups.markMass
  apply Finset.prod_nonneg
  intro g hg
  have hv : 0 < P.V g := lt_of_lt_of_le F.vMin_pos (hV g).1
  positivity

section
variable {J m : ℕ} (A : Model F P J m)

private theorem stateMass_nonneg_of_admissible {x } (hP : P.Admissible F x) (z) :
    0 ≤ A.stateMass z := by
  unfold Model.stateMass
  split_ifs
  · exact markMass_nonneg_of_admissible hP _
  · exact le_rfl

section
variable (n : ℤ) (a : A.Labels)

private theorem stateMass_eq_markMass_of_physical
    (h : P.physical (J + F.ell) n a) :
    A.stateMass (n, a) = P.markMass (J + F.ell) := by
  simp [Model.stateMass, h]

private theorem stateMass_eq_zero_of_not_physical
    (h : ¬ P.physical (J + F.ell) n a) : A.stateMass (n, a) = 0 := by
  simp [Model.stateMass, h]

end

end

end

section
variable {α : Type*} [Countable α] (K H : α → α → ℂ) (a b : α)

private theorem kernelComp_zero_of_left_zero (h : ∀ z, K a z = 0) :
    kernelComp K H a b = 0 := by
  unfold kernelComp
  rw [show (fun z => K a z * H z b) = 0 by
      funext z
      simp [h z]]
  exact tsum_zero

private theorem kernelComp_zero_of_right_zero (h : ∀ z, H z b = 0) :
    kernelComp K H a b = 0 := by
  unfold kernelComp
  rw [show (fun z => K a z * H z b) = 0 by
      funext z
      simp [h z]]
  exact tsum_zero

end

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

section
variable (a b : A.State)

private theorem physicalKernelComp_zero_of_invalid_left
    (ha : ¬ P.physical (J + F.ell) a.1 a.2) :
    kernelComp (A.physicalKernel false) A.adjointKernel a b = 0 := by
  apply kernelComp_zero_of_left_zero
  intro z
  exact physicalKernel_false_zero_of_invalid_left A a z ha

private theorem physicalKernelComp_zero_of_invalid_right
    (hb : ¬ P.physical (J + F.ell) b.1 b.2) :
    kernelComp (A.physicalKernel false) A.adjointKernel a b = 0 := by
  apply kernelComp_zero_of_right_zero
  intro z
  change star (A.physicalKernel false b z) = 0
  rw [physicalKernel_false_zero_of_invalid_left A b z hb]
  simp

end

private theorem kernelComp_invalid_left (H)
    (a b) (ha : ¬ P.physical (J + F.ell) a.1 a.2) :
    kernelComp (kernelComp (A.physicalKernel false) A.adjointKernel) H a b = 0 := by
  apply kernelComp_zero_of_left_zero
  intro z
  exact physicalKernelComp_zero_of_invalid_left A a z ha

private theorem kernelComp_invalid_right (K)
    (a b) (hb : ∀ z, K z b = 0) :
    kernelComp (kernelComp (A.physicalKernel false) A.adjointKernel) K a b = 0 := by
  apply kernelComp_zero_of_right_zero
  exact hb

end

private theorem kernelPower_one {α : Type*} [Countable α] (K : α → α → ℂ)
    (a b : α) : kernelPower K 1 a b = K a b := by
  rw [kernelPower]
  unfold kernelComp
  change ∑' z, K a z * (if z = b then 1 else 0) = K a b
  simp

private theorem kernelPower_zero_of_invalid_left {F } {P : PrimeGroups}
    {J m } (A : Model F P J m) (R) (hR : 1 ≤ R) (a b)
    (ha : ¬ P.physical (J + F.ell) a.1 a.2) :
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R a b = 0 := by
  cases R with
  | zero => omega
  | succ R =>
    cases R with
    | zero => rw [kernelPower_one]; exact physicalKernelComp_zero_of_invalid_left A a b ha
    | succ R =>
      rw [kernelPower]
      grind [kernelComp_invalid_left]

private theorem kernelPower_zero_of_invalid_right {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (R : ℕ) (hR : 1 ≤ R) (a b : A.State)
    (hb : ¬ P.physical (J + F.ell) b.1 b.2) :
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R a b = 0 := by
  cases R with
  | zero => omega
  | succ R =>
    cases R with
    | zero =>
      rw [kernelPower_one]
      exact physicalKernelComp_zero_of_invalid_right A a b hb
    | succ R =>
      rw [kernelPower]
      apply kernelComp_invalid_right A
      intro z
      exact kernelPower_zero_of_invalid_right A _ (by omega) z b hb

private theorem kernelPower_eq_matrix_entry {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (base : Finset A.State) (R : ℕ)
    {a b : A.State} (ha : a ∈ base) (hb : b ∈ base) :
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R a b =
      ((finitePhysicalMatrix A (twoReach A base R) (neighborUnion A (twoReach A base R)) *
        Matrix.conjTranspose (finitePhysicalMatrix A (twoReach A base R)
          (neighborUnion A (twoReach A base R)))) ^ R)
        ⟨a, (twoReach_subset A base (Nat.zero_le R) (by simpa [twoReach] using ha))⟩
        ⟨b, (twoReach_subset A base (Nat.zero_le R) (by simpa [twoReach] using hb))⟩ := by
  classical
  let S := twoReach A base R
  let T := neighborUnion A S
  let C := finitePhysicalMatrix A S T
  let D : A.State → A.State → ℂ := kernelComp (A.physicalKernel false) A.adjointKernel
  let G : Matrix {z // z ∈ S} {z // z ∈ S} ℂ := fun x y => D x.1 y.1
  have haS : a ∈ S := twoReach_subset A base (Nat.zero_le R) (by simpa [twoReach] using ha)
  have hbS : b ∈ S := twoReach_subset A base (Nat.zero_le R) (by simpa [twoReach] using hb)
  have hG : G = C * Matrix.conjTranspose C := by
    ext x y
    simpa [G, C, D] using kernelComp_eq_matrix_gram A S T (fun x hx => neighbors_subset_neighborUnion A S hx) x.1 y.1 x.2 y.2
  have hM : finiteKernelMatrix S D = G := by
    ext x y
    rfl
  calc
    _ = _ := (kernelPower_eq_finite A base R R 0 (by omega) a b (by simpa [twoReach] using ha))
    _ = _ := (matrix_pow_apply_eq_finiteKernelPower S D R
          ⟨a, haS⟩ ⟨b, hbS⟩).symm
    _ = (G ^ R) ⟨a, haS⟩ ⟨b, hbS⟩ := by grind
    _ = ((C * Matrix.conjTranspose C) ^ R) ⟨a, haS⟩ ⟨b, hbS⟩ := by grind

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

section
variable (I : Finset ℤ)

private def blockStates : Finset A.State := I.product Finset.univ

private theorem sum_blockStates {R } [AddCommMonoid R]
    (f : A.State → R) :
    ∑ z ∈ blockStates A I, f z = ∑ n ∈ I, ∑ a : A.Labels, f (n, a) := by
  classical
  simpa [blockStates] using
    Finset.sum_product I Finset.univ f

end

private def rootMatrix (S : Finset A.State) (I : Finset ℤ) :
    Matrix {z // z ∈ S} {n // n ∈ I} ℂ :=
  fun z n => if z.1.1 = n.1 then Real.sqrt (A.stateMass z.1) else 0

private theorem sum_subtype_states_at_time (I) (S)
    (hbase : blockStates A I ⊆ S) (n) (hn : n ∈ I)
    (f : A.State → ℂ) :
    (∑ z : {z // z ∈ S}, if z.1.1 = n then f z.1 else 0) =
      ∑ a : A.Labels, f (n, a) := by
  classical
  let e : A.Labels → A.State := fun a => (n, a)
  have hfilter : S.filter (fun z => z.1 = n) = Finset.univ.image e := by
    ext z
    constructor
    · grind
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨a, -, hza⟩
      subst z
      change (n, a) ∈ S.filter (fun z => z.1 = n)
      apply Finset.mem_filter.mpr
      constructor
      · exact hbase (by simp [blockStates, hn])
      · rfl
  calc
    _ = _ := by
        symm
        exact Finset.sum_subtype S (by simp)
          (fun z => if z.1 = n then f z else 0)
    _ = ∑ z ∈ S.filter (fun z => z.1 = n), f z := by
      rw [Finset.sum_filter]
    _ = ∑ z ∈ Finset.univ.image e, f z := by grind
    _ = _ := by
      rw [Finset.sum_image (by
        intro a ha b hb hab
        injection hab)]

end

private theorem rootMatrix_column_pairing {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (I : Finset ℤ) (S : Finset A.State)
    (hbase : blockStates A I ⊆ S) (n : ℤ) (hn : n ∈ I)
    (f : {z // z ∈ S} → ℂ) :
    (∑ z : {z // z ∈ S},
      star (rootMatrix A S I z ⟨n, hn⟩) * f z) =
      ∑ a : A.Labels,
        (Real.sqrt (A.stateMass (n, a)) : ℂ) *
          f ⟨(n, a), hbase (by simp [blockStates, hn])⟩ := by
  classical
  have hroot (a : A.Labels) : (n, a) ∈ S := hbase (by simp [blockStates, hn])
  let r (a : A.Labels) : {z // z ∈ S} := ⟨(n, a), hroot a⟩
  have hstar (z : {z // z ∈ S}) :
      star (rootMatrix A S I z ⟨n, hn⟩) =
        if z.1.1 = n then (Real.sqrt (A.stateMass z.1) : ℂ) else 0 := by
    by_cases hz : z.1.1 = n <;> simp [rootMatrix, hz]
  let q (z : A.State) : ℂ := (Real.sqrt (A.stateMass z)) * f (r z.2)
  calc
    _ = _ := by
      grind
    _ = _ :=
      sum_subtype_states_at_time A I S hbase n hn q
    _ = _ := by rfl

private theorem rootMatrix_quadratic_expansion {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (I : Finset ℤ) (S : Finset A.State)
    (hbase : blockStates A I ⊆ S) (M : Matrix {z // z ∈ S} {z // z ∈ S} ℂ)
    (n : ℤ) (hn : n ∈ I) :
    ((Matrix.conjTranspose (rootMatrix A S I) * M * rootMatrix A S I)
      ⟨n, hn⟩ ⟨n, hn⟩) =
      ∑ a : A.Labels, ∑ b : A.Labels,
        (Real.sqrt (A.stateMass (n, a)) : ℂ) *
          M ⟨(n, a), hbase (by simp [blockStates, hn])⟩
            ⟨(n, b), hbase (by simp [blockStates, hn])⟩ *
          (Real.sqrt (A.stateMass (n, b)) : ℂ) := by
  classical
  let U := rootMatrix A S I
  let r (a : A.Labels) : {z // z ∈ S} := ⟨(n, a), hbase (by simp [blockStates, hn])⟩
  let q (j : {z // z ∈ S}) (z : A.State) : ℂ :=
    (Real.sqrt (A.stateMass (n, z.2)) : ℂ) * M (r z.2) j
  have hstarU (i : {z // z ∈ S}) :
      star (U i ⟨n, hn⟩) =
        if i.1.1 = n then (Real.sqrt (A.stateMass i.1) : ℂ) else 0 := by
    by_cases hit : i.1.1 = n <;> simp [U, rootMatrix, hit]
  have hinner (j : {z // z ∈ S}) :
      (∑ i : {z // z ∈ S}, star (U i ⟨n, hn⟩) * M i j) =
        ∑ a : A.Labels, (Real.sqrt (A.stateMass (n, a)) : ℂ) * M (r a) j := by
    calc
      _ = ∑ i : {z // z ∈ S}, if i.1.1 = n then q j i.1 else 0 := by
            grind
      _ = _ :=
        sum_subtype_states_at_time A I S hbase n hn _
      _ = _ := by rfl
  have : DecidableEq {z // z ∈ S} := Classical.decEq _
  let x (j : {z // z ∈ S}) : ℂ :=
    ∑ a : A.Labels, (Real.sqrt (A.stateMass (n, a)) : ℂ) * M (r a) j
  have hUrow (j : {z // z ∈ S}) :
      U j ⟨n, hn⟩ =
        if j.1.1 = n then (Real.sqrt (A.stateMass j.1) : ℂ) else 0 := by
    rfl
  calc
    ((Matrix.conjTranspose U * M * U) ⟨n, hn⟩ ⟨n, hn⟩) =
        ∑ j : {z // z ∈ S}, x j * U j _ := by
          change (∑ j : {z // z ∈ S},
            (∑ i : {z // z ∈ S}, star (U i _) * M i j) * U j _) = _
          apply Finset.sum_congr rfl
          intro j hj
          rw [hinner j]
    _ = ∑ j : {z // z ∈ S},
        if j.1.1 = n then x j * (Real.sqrt (A.stateMass j.1) : ℂ) else 0 := by
          grind
    _ = ∑ b : A.Labels,
        (∑ a : A.Labels, (Real.sqrt (A.stateMass (n, a)) : ℂ) *
          M (r a) _) * (Real.sqrt (A.stateMass (n, b))) := by
          let v (z : A.State) : ℂ :=
            x ⟨(n, z.2), hbase (by simp [blockStates, hn])⟩ *
              (Real.sqrt (A.stateMass (n, z.2)))
          calc
            _ = _ := by
              grind
            _ = _ :=
              sum_subtype_states_at_time A I S hbase n hn v
            _ = _ := by rfl
    _ = _ := by
          calc
            _ = ∑ b : A.Labels, ∑ a : A.Labels,
                ((Real.sqrt (A.stateMass (n, a)) : ℂ) * M (r a) _) *
                  (Real.sqrt (A.stateMass (n, b))) := by
                  apply Finset.sum_congr rfl
                  intro b hb
                  rw [Finset.sum_mul]
            _ = _ := Finset.sum_comm

private theorem euclidean_matrix_pairing_expansion {S T I }
    [Fintype S] [Fintype T] [Fintype I]
    [DecidableEq S] [DecidableEq T] [DecidableEq I]
    (C : Matrix S T ℂ) (U : Matrix S I ℂ)
    (c : EuclideanSpace ℂ I) (g : EuclideanSpace ℂ T) :
    inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin g) =
      ∑ s : S, star (∑ i : I, U s i * c i) * ∑ t : T, C s t * g t := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
    Matrix.mulVec, dotProduct]
  grind

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x)
include x hP

private theorem root_weighted_power_eq
    (R) (hR : 1 ≤ R) (n) (a b) :
    Real.sqrt (A.stateMass (n, a)) *
        kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R
          (n, a) (n, b) *
        Real.sqrt (A.stateMass (n, b)) =
      A.stateMass (n, a) *
        kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R
          (n, a) (n, b) := by
  by_cases ha : P.physical (J + F.ell) n a
  · by_cases hb : P.physical (J + F.ell) n b
    · rw [stateMass_eq_markMass_of_physical A n a ha,
        stateMass_eq_markMass_of_physical A n b hb]
      have hsqrt : Real.sqrt (P.markMass (J + F.ell)) ^ 2 =
          (P.markMass (J + F.ell) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (markMass_nonneg_of_admissible hP (J + F.ell))
      grind
    grind [kernelPower_zero_of_invalid_right]
  grind [kernelPower_zero_of_invalid_left]

private theorem root_weighted_kernel_eq
    (n) (a) (z) :
    Real.sqrt (A.stateMass (n, a)) * A.physicalKernel false (n, a) z *
        Real.sqrt (A.stateMass z) =
      A.stateMass (n, a) * A.physicalKernel false (n, a) z := by
  by_cases ha : P.physical (J + F.ell) n a
  · by_cases hz : P.physical (J + F.ell) z.1 z.2
    · rw [stateMass_eq_markMass_of_physical A n a ha,
        stateMass_eq_markMass_of_physical A z.1 z.2 hz]
      have hsqrt : Real.sqrt (P.markMass (J + F.ell)) ^ 2 =
          (P.markMass (J + F.ell) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (markMass_nonneg_of_admissible hP (J + F.ell))
      grind
    grind [physicalKernel_false_zero_of_invalid_right]
  grind [physicalKernel_false_zero_of_invalid_left]

end

private theorem sum_supported_kernel_restrict {α } [DecidableEq α]
    (T t) (K : α → α → ℂ) (a) (w : α → ℂ)
    (hK : ∀ z, z ∉ T → K a z = 0) :
    ∑ z ∈ T, K a z * (if z ∈ t then w z else 0) =
      ∑ z ∈ t, K a z * w z := by
  classical
  calc
    _ =
        ∑ z ∈ T.filter (fun z => z ∈ t), K a z * w z := by
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_filter]
    _ = _ := by
      refine Finset.sum_subset (show T.filter (fun z => z ∈ t) ⊆ t by grind) ?_
      grind

private theorem block_pairing_eq_matrix {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x)
    (I : Finset ℤ) (t : Finset A.State) (f : ℤ → ℂ)
    (g : A.State → ℂ) (R : ℕ) :
    let B := blockStates A I
    let S := twoReach A B R
    let T := neighborUnion A S
    let C := finitePhysicalMatrix A S T
    let U := rootMatrix A S I
    let c : EuclideanSpace ℂ {n // n ∈ I} :=
      WithLp.toLp 2 (fun n : {n // n ∈ I} => f n.1)
    let v : EuclideanSpace ℂ {z // z ∈ T} :=
      WithLp.toLp 2 (fun z : {z // z ∈ T} =>
        if z.1 ∈ t then (Real.sqrt (A.stateMass z.1) : ℂ) * g z.1 else 0)
    (∑ n : {n // n ∈ I}, ∑ a : A.Labels, ∑ z ∈ t,
        (A.stateMass (n.1, a) : ℂ) * star (f n.1) *
          A.physicalKernel false (n.1, a) z * g z) =
      inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin v) := by
  classical
  let B := blockStates A I
  let S := twoReach A B R
  let T := neighborUnion A S
  let C := finitePhysicalMatrix A S T
  let U := rootMatrix A S I
  let c : EuclideanSpace ℂ {n // n ∈ I} :=
    WithLp.toLp 2 (fun n : {n // n ∈ I} => f n.1)
  let v : EuclideanSpace ℂ {z // z ∈ T} :=
    WithLp.toLp 2 (fun z : {z // z ∈ T} =>
      if z.1 ∈ t then (Real.sqrt (A.stateMass z.1) : ℂ) * g z.1 else 0)
  let action (s : {z // z ∈ S}) : ℂ := ∑ z : {z // z ∈ T}, C s z * v z
  have hbase : B ⊆ S := by exact twoReach_subset A B (Nat.zero_le R)
  change blockStates A I ⊆ S at hbase
  have hroot (n : {n // n ∈ I}) (a : A.Labels) : (n.1, a) ∈ S :=
    hbase (by simp [blockStates, n.2])
  let r (n : {n // n ∈ I}) (a : A.Labels) : {z // z ∈ S} :=
    ⟨(n.1, a), hroot n a⟩
  have haction (n : {n // n ∈ I}) (a : A.Labels) :
      action (r n a) =
        ∑ z ∈ t, A.physicalKernel false (n.1, a) z *
          ((Real.sqrt (A.stateMass z)) * g z) := by
    have hK (z : A.State) (hz : z ∉ T) : A.physicalKernel false (n.1, a) z = 0 := by
      apply physicalKernel_false_zero_of_not_neighbor A (n.1, a) z
      intro hnbr
      exact hz (neighbors_subset_neighborUnion A S
        (hroot n a) hnbr)
    calc
      action (r n a) =
          _ := by
              change (∑ z : {z // z ∈ T}, C (r n a) z * v z) = _
              simpa only [C, finitePhysicalMatrix, v, WithLp.ofLp_toLp] using
                (Finset.sum_subtype T (by simp)
                  (fun z => A.physicalKernel false (n.1, a) z *
                    (if z ∈ t then (Real.sqrt (A.stateMass z)) * g z else 0))).symm
      _ = _ :=
              sum_supported_kernel_restrict T t _ (n.1, a)
                (fun z => (Real.sqrt (A.stateMass z) : ℂ) * g z) hK
  have hmatrix : inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin v) =
      ∑ n : {n // n ∈ I}, ∑ s : {z // z ∈ S},
        star (c n) * star (U s n) * action s := by
    calc
      _ = ∑ s : {z // z ∈ S},
          star (∑ n : {n // n ∈ I}, U s n * c n) * action s := by
            exact euclidean_matrix_pairing_expansion C U c v
      _ = ∑ n : {n // n ∈ I}, ∑ s : {z // z ∈ S},
          star (c n) * star (U s n) * action s := by
            calc
              _ = ∑ s : {z // z ∈ S}, ∑ n : {n // n ∈ I},
                  star (c n) * star (U s n) * action s := by
                    apply Finset.sum_congr rfl
                    intro s hs
                    calc
                      _ = ∑ n : {n // n ∈ I}, star (U s n * c n) * action s := by
                        have hs : star (∑ n : {n // n ∈ I}, U s n * c n) =
                            ∑ n : {n // n ∈ I}, star (U s n * c n) := by
                          simp
                        rw [hs]
                        simpa using (Finset.sum_mul (Finset.univ : Finset {n // n ∈ I})
                          (fun n => star (U s n * c n)) (action s))
                      _ = _ := by
                        apply Finset.sum_congr rfl
                        intro n hn
                        rw [star_mul]
              _ = _ := Finset.sum_comm
  have hmatrix' : inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin v) =
      ∑ n : {n // n ∈ I}, ∑ a : A.Labels,
        star (c n) * ((Real.sqrt (A.stateMass (n.1, a))) * action (r n a)) := by
    calc
      _ = ∑ n : {n // n ∈ I}, ∑ s : {z // z ∈ S},
          star (U s n) * (star (c n) * action s) := by
            rw [hmatrix]
            apply Finset.sum_congr rfl
            intro n hn
            ring
      _ = ∑ n : {n // n ∈ I}, ∑ a : A.Labels,
          (Real.sqrt (A.stateMass (n.1, a)) : ℂ) *
            (star (c n) * action (r n a)) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact rootMatrix_column_pairing A I S hbase n.1 n.2
          _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.sum_congr rfl
        intro a ha
        ring
  have htarget (n : {n // n ∈ I}) (a : A.Labels) :
      (∑ z ∈ t, (A.stateMass (n.1, a)) * star (f n.1) *
        A.physicalKernel false (n.1, a) z * g z) =
        star (f n.1) * ((Real.sqrt (A.stateMass (n.1, a))) *
          ∑ z ∈ t, A.physicalKernel false (n.1, a) z *
            ((Real.sqrt (A.stateMass z)) * g z)) := by
    calc
      _ = ∑ z ∈ t, star (f n.1) *
          ((Real.sqrt (A.stateMass (n.1, a)) : ℂ) *
            (A.physicalKernel false (n.1, a) z *
              ((Real.sqrt (A.stateMass z) : ℂ) * g z))) := by
            apply Finset.sum_congr rfl
            intro z hz
            have hweight := root_weighted_kernel_eq A hP n.1 a z
            calc
              _ =
                star (f n.1) *
                  ((Real.sqrt (A.stateMass (n.1, a)) : ℂ) *
                    (A.physicalKernel false (n.1, a) z *
                      ((Real.sqrt (A.stateMass z) : ℂ) * g z))) := by
                        calc
                          _ = star (f n.1) *
                              ((A.stateMass (n.1, a) : ℂ) *
                                A.physicalKernel false (n.1, a) z * g z) := by ring
                          _ = star (f n.1) *
                              ((Real.sqrt (A.stateMass (n.1, a)) : ℂ) *
                                A.physicalKernel false (n.1, a) z *
                                (Real.sqrt (A.stateMass z) : ℂ) * g z) := by
                                  rw [← hweight]
                          _ = _ := by ring
              _ = _ := by ring
      _ = star (f n.1) *
          (∑ z ∈ t, (Real.sqrt (A.stateMass (n.1, a)) : ℂ) *
            (A.physicalKernel false (n.1, a) z *
              ((Real.sqrt (A.stateMass z) : ℂ) * g z))) :=
            (Finset.mul_sum t _ _).symm
      _ = _ := by
            congr 1
            exact (Finset.mul_sum t
              (fun z => A.physicalKernel false (n.1, a) z *
                ((Real.sqrt (A.stateMass z)) * g z))
              (Real.sqrt (A.stateMass (n.1, a)))).symm
  calc
    (∑ n : {n // n ∈ I}, ∑ a : A.Labels, ∑ z ∈ t,
        (A.stateMass (n.1, a)) * star (f n.1) *
          A.physicalKernel false (n.1, a) z * g z) =
      ∑ n : {n // n ∈ I}, ∑ a : A.Labels,
        star (c n) * ((Real.sqrt (A.stateMass (n.1, a))) * action _) := by
          apply Finset.sum_congr rfl
          intro n hn
          apply Finset.sum_congr rfl
          intro a ha
          rw [htarget n a, haction n a]
    _ = _ := hmatrix'.symm

private def chunkIndex (lo) (B : ℕ) (n)  := (n - lo) / (B : ℤ)

private theorem sum_by_chunk {α β γ } [DecidableEq β] [AddCommMonoid γ]
    (s : Finset α) (q : α → β) (f : α → γ) :
    ∑ a ∈ s, f a = ∑ b ∈ s.image q, ∑ a ∈ s with q a = b, f a := by
  classical
  exact (Finset.sum_fiberwise_of_maps_to
    (fun a ha => Finset.mem_image_of_mem q ha) f).symm

private theorem dyad_card_bounds {X } (hX : 1 ≤ X) :
    0 < ((dyad X).card : ℝ) ∧ (dyad X).card ≤ 2 * X := by
  have hceilOrder : Int.ceil X ≤ Int.ceil (2 * X) := Int.ceil_mono (by linarith)
  have hcard : (dyad X).card = (Int.ceil (2 * X) : ℝ) - Int.ceil X := by
    unfold dyad
    exact_mod_cast Int.card_Ico_of_le (a := Int.ceil X) (b := Int.ceil (2 * X)) hceilOrder
  have hceilXLower : X ≤ Int.ceil X := Int.le_ceil X
  have hceil2Upper : (Int.ceil (2 * X) : ℝ) < 2 * X + 1 := Int.ceil_lt_add_one _
  constructor
  · exact_mod_cast by
      apply Finset.card_pos.mpr
      refine ⟨Int.ceil X, ?_⟩
      simp only [dyad, Finset.mem_Ico]
      constructor
      · exact le_rfl
      · apply Int.lt_ceil.mpr
        calc
          _ < X + 1 := Int.ceil_lt_add_one _
          _ ≤ 2 * X := by linarith
  linarith

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

private theorem allPrimes_sup_le_two_exp (_A : Model F P J m) {x } (hP : P.Admissible F x)
    (hy : 1 ≤ L x) :
    P.allPrimes.sup id ≤ 2 * Real.exp (L x ^ F.d) := by
  classical
  let y := L x
  have hprimeUpper (p : ℕ) (hp : p ∈ P.allPrimes) :
      p ≤ Real.exp (y ^ F.d) := by
    rcases Finset.mem_biUnion.mp hp with ⟨g, hg, hpGroup⟩
    have hprime := hP.2.2.2.2.2 g p hpGroup
    by_cases hbig : P.big g
    · grind
    · simp [hbig] at hprime
      calc
        p ≤ Real.exp (y ^ F.b) := hprime.2
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          exact Real.rpow_le_rpow_of_exponent_le hy (le_of_lt (lt_trans F.bc F.cd))
  let Z : ℝ := Real.exp (y ^ F.d)
  have hsup : P.allPrimes.sup id ≤ Nat.ceil Z := by
    apply Finset.sup_le_iff.mpr
    intro p hp
    have hcast : p ≤ (Nat.ceil Z : ℝ) :=
      (hprimeUpper p hp).trans (Nat.le_ceil Z)
    exact_mod_cast hcast
  have hsupCast : P.allPrimes.sup id ≤ (Nat.ceil Z : ℝ) := by
    exact_mod_cast hsup
  have hceil : (Nat.ceil Z : ℝ) ≤ Z + 1 := by
    have hcf : Nat.ceil Z ≤ (Nat.floor Z : ℝ) + 1 := by
      exact_mod_cast Nat.ceil_le_floor_add_one Z
    have hfloor : (Nat.floor Z : ℝ) ≤ Z := Nat.floor_le (le_of_lt (Real.exp_pos _))
    linarith
  have hZ : 1 ≤ Z := Real.one_le_exp_iff.mpr (Real.rpow_nonneg (by positivity) _)
  linarith

section
variable (A : Model F P J m) {x C₂ : ℝ} (hP : P.Admissible F x) (hy : 1 ≤ L x)
include hP hy

private theorem model_stepBound_exp_bound
    (hkBound : |(A.k : ℝ)| ≤ L x ^ C₂) :
    A.stepBound ≤
      Real.exp (C₂ * Real.log (L x) + J *
        (2 * F.C₀ * Real.log (L x)) * (Real.log 2 + L x ^ F.d)) := by
  classical
  let y := L x
  let S := P.allPrimes.sup id
  let Q := 2 * Real.exp (y ^ F.d)
  have hS : S ≤ Q := allPrimes_sup_le_two_exp A hP hy
  have hsmall : P.smallGroups.card ≤ F.C₀ * Real.log y := by
    simpa [T, y] using hP.2.1
  have hbig : P.bigGroups.card ≤ F.C₀ * Real.log y := by
    simpa [T, y] using hP.2.2.2.1
  have hcount : P.count ≤ 2 * F.C₀ * Real.log y := by
    have hcast : P.count =
        P.smallGroups.card + (P.bigGroups.card : ℝ) := by exact_mod_cast (show P.smallGroups.card + P.bigGroups.card = P.count by
            calc
              _ = (Finset.univ.filter (fun g : P.Group => ¬ P.big g = true)).card +
                    (Finset.univ.filter (fun g : P.Group => P.big g = true)).card := by
                simp only [PrimeGroups.smallGroups, PrimeGroups.bigGroups, show Finset.univ.filter (fun g => P.big g = false) = Finset.univ.filter (fun g => ¬ P.big g = true) by
                    ext g
                    simp]
              _ = (Finset.univ : Finset P.Group).card := by
                rw [Nat.add_comm]
                exact Finset.card_filter_add_card_filter_not
                  (p := fun g : P.Group => P.big g = true)
              _ = P.count := by simp).symm
    linarith
  let n : ℕ := J * P.count
  have hn : n ≤ J * (2 * F.C₀ * Real.log y) := by
    rw [Nat.cast_mul]
    gcongr
  have hpow : S ^ n ≤ Q ^ n := by
    gcongr
  have hpowEq : Q ^ n = Real.exp (n * (Real.log 2 + y ^ F.d)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), show Real.log Q = Real.log 2 + y ^ F.d by
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]]
    congr 1
    ring
  have hyRpow : y ^ C₂ = Real.exp (C₂ * Real.log y) := by
    rw [Real.rpow_def_of_pos (show 0 < y by linarith)]
    congr 1
    ring
  calc
    A.stepBound = A.k.natAbs * (S : ℝ) ^ n := by
      simp [Model.stepBound, S, n, Nat.cast_mul, Nat.cast_pow]
    _ ≤ y ^ C₂ * Q ^ n := by
      rw [show A.k.natAbs = |(A.k : ℝ)| by simp]
      gcongr
    _ = Real.exp (C₂ * Real.log y) *
          Real.exp (n * (Real.log 2 + y ^ F.d)) := by grind
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (show Real.exp (n * (Real.log 2 + y ^ F.d)) ≤ Real.exp (J * (2 * F.C₀ * Real.log y) * (Real.log 2 + y ^ F.d)) by
            apply Real.exp_le_exp.mpr
            have hlogQ0 : 0 ≤ Real.log 2 + y ^ F.d := by
              positivity
            gcongr) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]

private theorem blockLength_exp_bound (hC₂ : 0 < C₂)
    (hkBound : |(A.k : ℝ)| ≤ L x ^ C₂)
    (hlarge : 64 + 100 * C₂ + 600 * J * F.C₀ ≤ L x ^ ((3 : ℝ) / 100)) :
    let R := Nat.ceil (L x ^ ((52 : ℝ) / 100))
    let B := 2 * ((2 * R + 1) * A.stepBound) + 1
    B ≤ Real.exp (L x ^ ((51 : ℝ) / 100)) := by
  classical
  let y := L x
  let R : ℕ := Nat.ceil (y ^ ((52 : ℝ) / 100))
  let B : ℕ := 2 * ((2 * R + 1) * A.stepBound) + 1
  let H : ℝ := C₂ * Real.log y + (J : ℝ) *
    (2 * F.C₀ * Real.log y) * (Real.log 2 + y ^ F.d)
  let Q : ℝ := 10 * y ^ ((52 : ℝ) / 100) * Real.exp H
  have hypos : 0 < y := by linarith
  have hyPowOne : 1 ≤ y ^ ((52 : ℝ) / 100) := by
    calc
      1 = (1 : ℝ) ^ ((52 : ℝ) / 100) := by simp
      _ ≤ y ^ ((52 : ℝ) / 100) :=
        Real.rpow_le_rpow (by norm_num) hy (by norm_num)
  have hceil : (R : ℝ) ≤ y ^ ((52 : ℝ) / 100) + 1 := by
    have hcf : Nat.ceil (y ^ ((52 : ℝ) / 100)) ≤
        Nat.floor (y ^ ((52 : ℝ) / 100)) + 1 :=
      Nat.ceil_le_floor_add_one _
    have hfloor : (Nat.floor (y ^ ((52 : ℝ) / 100)) : ℝ) ≤
        y ^ ((52 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hcast : (R : ℝ) ≤
        (Nat.floor (y ^ ((52 : ℝ) / 100)) : ℝ) + 1 := by exact_mod_cast hcf
    linarith
  have hRlen : 2 * (R : ℝ) + 1 ≤ 5 * y ^ ((52 : ℝ) / 100) := by
    linarith
  have hlogSmall : Real.log y ≤ 100 * y ^ ((1 : ℝ) / 100) := by
    have hlog := Real.log_le_rpow_div (le_of_lt hypos) (by norm_num : 0 < (1 : ℝ) / 100)
    grind
  have hlognonneg : 0 ≤ Real.log y := Real.log_nonneg hy
  have hy01_le48 : y ^ ((1 : ℝ) / 100) ≤ y ^ ((48 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have hyd_le47 : y ^ F.d ≤ y ^ ((47 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le hy F.d_lt.le
  have hy48one : 1 ≤ y ^ ((48 : ℝ) / 100) := by
    calc
      1 = (1 : ℝ) ^ ((48 : ℝ) / 100) := by simp
      _ ≤ y ^ ((48 : ℝ) / 100) :=
        Real.rpow_le_rpow (by norm_num) hy (by norm_num)
  have hlogy48 : Real.log y ≤ 100 * y ^ ((48 : ℝ) / 100) :=
    by grind
  have hlogD : Real.log y * y ^ F.d ≤ 100 * y ^ ((48 : ℝ) / 100) := by
    have hprod : y ^ ((1 : ℝ) / 100) * y ^ ((47 : ℝ) / 100) =
        y ^ ((48 : ℝ) / 100) := by
      rw [← Real.rpow_add hypos]
      congr 1
      norm_num
    calc
      Real.log y * y ^ F.d ≤
          100 * y ^ ((1 : ℝ) / 100) * y ^ ((47 : ℝ) / 100) :=
        mul_le_mul hlogSmall hyd_le47 (by positivity) (by positivity)
      _ = 100 * y ^ ((48 : ℝ) / 100) := by
        grind
  have hlog2 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 2 :=
    ⟨Real.log_nonneg (by norm_num), Real.log_le_self (by norm_num)⟩
  have hlogPart : Real.log y * (Real.log 2 + y ^ F.d) ≤
      300 * y ^ ((48 : ℝ) / 100) := by
    have hfirst : Real.log y * Real.log 2 ≤ 200 * y ^ ((48 : ℝ) / 100) := by
      calc
        _ ≤ Real.log y * 2 := mul_le_mul_of_nonneg_left hlog2.2 hlognonneg
        _ = 2 * Real.log y := by ring
        _ ≤ 200 * y ^ ((48 : ℝ) / 100) := by nlinarith
    grind
  have hHbound : H ≤ (100 * C₂ + 600 * (J : ℝ) * F.C₀) *
      y ^ ((48 : ℝ) / 100) := by
    dsimp [H]
    calc
      _ = C₂ * Real.log y + (J : ℝ) * (2 * F.C₀) *
            (Real.log y * (Real.log 2 + y ^ F.d)) := by ring
      _ ≤ C₂ * (100 * y ^ ((48 : ℝ) / 100)) +
            (J : ℝ) * (2 * F.C₀) *
              (300 * y ^ ((48 : ℝ) / 100)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hlogy48 (le_of_lt hC₂))
          (mul_le_mul_of_nonneg_left hlogPart
            (mul_nonneg (by positivity)
              (mul_nonneg (by norm_num) (le_of_lt F.C₀_pos))))
      _ = _ := by ring
  have hHnonneg : 0 ≤ H := by
    dsimp [H]
    have hcoef : 0 ≤ 2 * F.C₀ * Real.log y :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt F.C₀_pos)) hlognonneg
    positivity
  have hExpHone : 1 ≤ Real.exp H := Real.one_le_exp_iff.mpr hHnonneg
  have hQone : 1 ≤ Q := by
    dsimp [Q]
    calc
      1 ≤ 10 * 1 * 1 := by norm_num
      _ ≤ 10 * y ^ ((52 : ℝ) / 100) * Real.exp H := by gcongr
  have hstep := model_stepBound_exp_bound A hP hy hkBound
  have hBbound : (B : ℝ) ≤ Q + 1 := by
    dsimp [B, Q]
    push_cast
    have hprod : (2 * (R : ℝ) + 1) * (A.stepBound : ℝ) ≤
        5 * y ^ ((52 : ℝ) / 100) * Real.exp H :=
      by gcongr
    grind
  have hBtwice : (B : ℝ) ≤ 2 * Q := by grind
  have hQpos : 0 < Q := by linarith
  have hlogQ : Real.log Q = Real.log 10 +
      (52 : ℝ) / 100 * Real.log y + H := by
    dsimp [Q]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by norm_num) (by positivity), Real.log_rpow hypos, Real.log_exp]
  have hlogB : Real.log (B : ℝ) ≤
      (64 + 100 * C₂ + 600 * (J : ℝ) * F.C₀) * y ^ ((48 : ℝ) / 100) := by
    have hBpos : 0 < (B : ℝ) := by positivity
    calc
      Real.log (B : ℝ) ≤ Real.log (2 * Q) := Real.log_le_log hBpos hBtwice
      _ = Real.log 2 + Real.log Q := by rw [Real.log_mul (by norm_num) (ne_of_gt hQpos)]
      _ = Real.log 2 + Real.log 10 + (52 : ℝ) / 100 * Real.log y + H := by
        grind
      _ ≤ _ := by
        have hLogSmall : (52 : ℝ) / 100 * Real.log y ≤
            52 * y ^ ((48 : ℝ) / 100) := by grind
        nlinarith [hlog2.2, Real.log_le_self (by norm_num : 0 ≤ (10 : ℝ)), hLogSmall,
          hHbound, hy48one]
  have hLogBsmall : Real.log (B : ℝ) ≤ y ^ ((51 : ℝ) / 100) := by
    calc
      _ ≤
          _ := hlogB
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg (le_of_lt hypos) _)
      _ = _ := by
        rw [← Real.rpow_add hypos]
        congr 1
        norm_num
  have hBexp : (B : ℝ) ≤ Real.exp (y ^ ((51 : ℝ) / 100)) :=
    (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp (by simpa using hLogBsmall)
  omega

end

end

private theorem packet_scalar_cleanup (E C₃ Cf X y) (R B : ℕ)
    (t s r) (hy : 1 ≤ y) (hX : 1 ≤ X) (hR : 2 ≤ R)
    (hRlow : y ^ ((52 : ℝ) / 100) ≤ (R : ℝ))
    (hB : B ≤ Real.exp (y ^ ((51 : ℝ) / 100)))
    (ht : t ≤ X * y ^ (2 * C₃))
    (hs0 : 0 ≤ s) (hs : s ≤ X * y ^ (2 * C₃))
    (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * X * y ^ (-2 * (E + 1) * (R : ℝ))) :
    Real.sqrt (2 * t * s ^ (1 - (R : ℝ)⁻¹) *
      (B * Real.exp (2 * Cf * Real.sqrt y) * r) ^ (R : ℝ)⁻¹) ≤
        Real.exp (10 + |Cf| + 2 * |C₃|) * X * y ^ (-E + 2 * C₃) := by
  classical
  let α : ℝ := 1 - (R : ℝ)⁻¹
  let β : ℝ := (R : ℝ)⁻¹
  let U : ℝ := X * y ^ (2 * C₃)
  let V : ℝ := Real.exp (y ^ ((51 : ℝ) / 100)) *
    Real.exp (2 * Cf * Real.sqrt y) *
      (2 * X * y ^ (-2 * (E + 1) * (R : ℝ)))
  let W : ℝ := (B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) * r
  let Upper : ℝ := 2 * U * U ^ α * V ^ β
  let K : ℝ := Real.exp (10 + |Cf| + 2 * |C₃|)
  have hypos : 0 < y := by linarith
  have hXpos : 0 < X := by linarith
  have hRpos : 0 < (R : ℝ) := by positivity
  have hβ0 := (show 0 < β by positivity).le
  have hβ1 : β ≤ 1 := (inv_le_one₀ hRpos).2 (by exact_mod_cast by omega)
  have hβR : β * (R : ℝ) = 1 := by
    grind
  have hβpow : β * y ^ ((51 : ℝ) / 100) ≤ 1 := by
    calc
      β * y ^ ((51 : ℝ) / 100) ≤ β * (R : ℝ) := mul_le_mul_of_nonneg_left (by
          calc
            _ ≤ _ :=
              Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
            _ ≤ _ := hRlow) hβ0
      _ = 1 := hβR
  have hlognonneg : 0 ≤ Real.log y := Real.log_nonneg hy
  have hUpos : 0 < U := by positivity
  have hRpowSource : s ^ α ≤ U ^ α := by gcongr
  have hRpowMoment : W ^ β ≤ V ^ β := Real.rpow_le_rpow (by positivity) (by
      dsimp [W, V]
      have hbExp : (B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) ≤
          Real.exp (y ^ ((51 : ℝ) / 100)) * Real.exp (2 * Cf * Real.sqrt y) :=
        by gcongr
      gcongr) hβ0
  have hlogU : Real.log U = Real.log X + 2 * C₃ * Real.log y := by
    rw [Real.log_mul (ne_of_gt hXpos) (ne_of_gt (Real.rpow_pos_of_pos hypos _)),
      Real.log_rpow hypos]
  have hlogV : Real.log V = y ^ ((51 : ℝ) / 100) +
      2 * Cf * Real.sqrt y + Real.log 2 + Real.log X +
        -2 * (E + 1) * (R : ℝ) * Real.log y := by
    rw [Real.log_mul (by positivity) (ne_of_gt (by positivity)),
      Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp, show Real.log (2 * X * y ^ (-2 * (E + 1) * (R : ℝ))) = Real.log 2 + Real.log X + -2 * (E + 1) * (R : ℝ) * Real.log y by
          rw [Real.log_mul (ne_of_gt (mul_pos (by norm_num) hXpos))
              (ne_of_gt (Real.rpow_pos_of_pos hypos _)),
            Real.log_mul (by norm_num) (ne_of_gt hXpos), Real.log_rpow hypos]]
    ring
  have hlogUpper : Real.log Upper = Real.log 2 + Real.log U +
      α * Real.log U + β * Real.log V := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow (show 0 < V by positivity)]
    rw [Real.log_mul (by norm_num) (ne_of_gt hUpos)]
    rw [Real.log_rpow hUpos]
  have hβlogV : β * Real.log V =
      β * y ^ ((51 : ℝ) / 100) + 2 * Cf * β * Real.sqrt y +
        β * Real.log 2 + β * Real.log X + -2 * (E + 1) * Real.log y := by
    grind
  have hlogUpperSimplified : Real.log Upper =
      2 * Real.log X +
        (4 * C₃ - 2 * C₃ * β - 2 * (E + 1)) * Real.log y +
        (1 + β) * Real.log 2 + β * y ^ ((51 : ℝ) / 100) +
        2 * Cf * β * Real.sqrt y := by
    grind
  have hrad_le_target :
      2 * t * s ^ α * W ^ β ≤ (K * X * y ^ (-E + 2 * C₃)) ^ 2 :=
    (show 2 * t * s ^ α * W ^ β ≤ Upper by
        calc
          _ ≤ 2 * U * s ^ α * W ^ β := by
            apply mul_le_mul_of_nonneg_right
            · gcongr
            positivity
          _ ≤ 2 * U * U ^ α * W ^ β := by
            apply mul_le_mul_of_nonneg_right
            · gcongr
            positivity
          _ ≤ 2 * U * U ^ α * V ^ β := by
            exact mul_le_mul_of_nonneg_left hRpowMoment
              (mul_nonneg (mul_nonneg (by norm_num) hUpos.le)
                (Real.rpow_nonneg (le_of_lt hUpos) _))).trans ((Real.log_le_log_iff (by positivity) (by positivity)).mp (by
                    rw [hlogUpperSimplified, show Real.log ((K * X * y ^ (-E + 2 * C₃)) ^ 2) = 2 * (10 + |Cf| + 2 * |C₃| + Real.log X + (-E + 2 * C₃) * Real.log y) by
                        rw [Real.log_pow, Real.log_mul (ne_of_gt (mul_pos (Real.exp_pos _) hXpos))
                          (ne_of_gt (Real.rpow_pos_of_pos hypos _)), Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hXpos)]
                        rw [Real.log_exp, Real.log_rpow hypos]
                        ring]
                    have hCfTerm : 2 * Cf * (R : ℝ)⁻¹ * Real.sqrt y ≤ 2 * |Cf| := by
                      calc
                        _ = 2 * Cf * ((R : ℝ)⁻¹ * Real.sqrt y) := by ring
                        _ ≤ 2 * |Cf| * ((R : ℝ)⁻¹ * Real.sqrt y) :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (le_abs_self Cf) (by norm_num)) (by positivity)
                        _ ≤ 2 * |Cf| := by
                          calc
                            2 * |Cf| * ((R : ℝ)⁻¹ * Real.sqrt y) ≤ _ :=
                              mul_le_mul_of_nonneg_left (by
                                  calc
                                    _ ≤ β * (R : ℝ) := mul_le_mul_of_nonneg_left (by
                                        calc
                                          _ = _ := Real.sqrt_eq_rpow y
                                          _ ≤ _ :=
                                            Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
                                          _ ≤ _ := hRlow) hβ0
                                    _ = 1 := hβR) (by positivity)
                            _ = 2 * |Cf| := by ring
                    have hC₃Term : -2 * C₃ * (R : ℝ)⁻¹ * Real.log y ≤ 4 * |C₃| := by
                      calc
                        _ =
                            2 * -C₃ * ((R : ℝ)⁻¹ * Real.log y) := by ring
                        _ ≤ 2 * |C₃| * ((R : ℝ)⁻¹ * Real.log y) :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (neg_le_abs C₃) (by norm_num)) (by positivity)
                        _ ≤ 4 * |C₃| := by
                          calc
                            2 * |C₃| * ((R : ℝ)⁻¹ * Real.log y) ≤ _ :=
                              mul_le_mul_of_nonneg_left (by
                                  calc
                                    _ = Real.log y / (R : ℝ) := by ring
                                    _ ≤ 2 := (div_le_iff₀ hRpos).2 (by
                                        have hlog := Real.log_le_rpow_div (le_of_lt hypos)
                                          (by norm_num : 0 < (52 : ℝ) / 100)
                                        grind)) (by positivity)
                            _ = 4 * |C₃| := by ring
                    have hlog2le : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
                    have hlog2part' : (1 + (R : ℝ)⁻¹) * Real.log 2 ≤ 4 := by
                      calc
                        _ ≤ _ := mul_le_mul_of_nonneg_right (show 1 + (R : ℝ)⁻¹ ≤ 2 by linarith) (by positivity)
                        _ ≤ 4 := by grind
                    grind))
  have htarget_nonneg : 0 ≤ K * X * y ^ (-E + 2 * C₃) := by positivity
  rw [Real.sqrt_le_iff]
  grind

section
variable {B : ℕ} (hB : 0 < B) (lo : ℤ)
include hB

private theorem chunk_fiber_card_le (D : Finset ℤ)
    (j) :
    (D.filter (fun n => chunkIndex lo B n = j)).card ≤ B := by
  classical
  let I := D.filter (fun n => chunkIndex lo B n = j)
  let rem (n : ℤ) : ℕ := ((n - lo) % B).toNat
  have hBz : (0 : ℤ) < B := by exact_mod_cast hB
  have hmod_nonneg (n : ℤ) : 0 ≤ (n - lo) % B :=
    Int.emod_nonneg _ (ne_of_gt hBz)
  have hmod_lt (n : ℤ) : (n - lo) % B < B := by
    have h := Int.emod_lt_abs (n - lo) (ne_of_gt hBz)
    grind
  have hcard := Finset.card_le_card_of_injOn rem (show ∀ n ∈ I, rem n ∈ Finset.range B by
      intro n hn
      simp only [I, Finset.mem_filter] at hn
      simp only [Finset.mem_range]
      change ((n - lo) % (B : ℤ)).toNat < B
      exact (Int.toNat_lt (hmod_nonneg n)).2 (hmod_lt n)) (by
      intro n hn m hm hnm
      change n ∈ I at hn
      change m ∈ I at hm
      simp only [I, Finset.mem_filter] at hn hm
      have hremn := hmod_nonneg n
      have hremm := hmod_nonneg m
      have heq : (n - lo) % B = (m - lo) % B := by
        grind
      have hdiv : (n - lo) / B = (m - lo) / B := by simpa [chunkIndex] using hn.2.trans hm.2.symm
      have hdecompN : n - lo = (n - lo) % B + B * ((n - lo) / B) :=
        (Int.emod_add_mul_ediv (n - lo) B).symm
      have hdecompM : m - lo = (m - lo) % B + B * ((m - lo) / B) :=
        (Int.emod_add_mul_ediv (m - lo) B).symm
      grind)
  grind

private theorem chunkIndex_close (n m M : ℤ)
    (hBM : 2 * M < B) (hclose : |n - m| ≤ 2 * M) :
    |chunkIndex lo B n - chunkIndex lo B m| ≤ 1 := by
  have hBz : (0 : ℤ) < B := by exact_mod_cast hB
  have hmodn0 : 0 ≤ (n - lo) % (B : ℤ) := Int.emod_nonneg _ (ne_of_gt hBz)
  have hmodm0 : 0 ≤ (m - lo) % (B : ℤ) := Int.emod_nonneg _ (ne_of_gt hBz)
  have hmodnlt : (n - lo) % (B : ℤ) < B := by
    simpa [abs_of_pos hBz] using Int.emod_lt_abs (n - lo) (ne_of_gt hBz)
  have hmodmlt : (m - lo) % (B : ℤ) < B := by
    simpa [abs_of_pos hBz] using Int.emod_lt_abs (m - lo) (ne_of_gt hBz)
  have hdecompN : n - lo = (n - lo) % B + B * ((n - lo) / B) :=
    (Int.emod_add_mul_ediv (n - lo) B).symm
  have hdecompM : m - lo = (m - lo) % B + B * ((m - lo) / B) :=
    (Int.emod_add_mul_ediv (m - lo) B).symm
  by_contra hnot
  have hnotQ : ¬ |(n - lo) / B - (m - lo) / B| ≤ 1 := by
    simpa [chunkIndex] using hnot
  have hdiff :
      (n - lo) / B + 2 ≤ (m - lo) / B ∨
        (m - lo) / (B : ℤ) + 2 ≤ (n - lo) / (B : ℤ) := by
    grind
  rcases hdiff with hdiff | hdiff
  · have hmul := mul_le_mul_of_nonneg_left hdiff (le_of_lt hBz)
    grind
  · have hmul := mul_le_mul_of_nonneg_left hdiff (le_of_lt hBz)
    grind

end

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

section
variable (a z : A.State)

private theorem neighbors_time_span (hz : z ∈ A.neighbors a.1) :
    |z.1 - a.1| ≤ A.stepBound := by
  have hz' : z ∈ Finset.Icc (a.1 - A.stepBound) (a.1 + A.stepBound) ×ˢ Finset.univ := by
    simpa [Model.neighbors] using hz
  grind

private theorem twoNeighbors_time_span (hz : z ∈ twoNeighbors A a) :
    |z.1 - a.1| ≤ 2 * A.stepBound := by
  classical
  rcases Finset.mem_biUnion.mp hz with ⟨w, hwa, hwz⟩
  have h1 := neighbors_time_span A a w hwa
  have h2 := neighbors_time_span A w z hwz
  grind

end

section
variable (base : Finset A.State)

private theorem twoReach_time_span :
    ∀ (R : ℕ) (z : A.State), z ∈ twoReach A base R →
      ∃ a ∈ base, |z.1 - a.1| ≤ 2 * (R : ℤ) * (A.stepBound : ℤ) := by
  intro R
  induction R with
  | zero =>
      intro z hz
      simp only [twoReach] at hz
      exact ⟨z, hz, by simp⟩
  | succ R ih =>
      intro z hz
      simp only [twoReach, Finset.mem_union, Finset.mem_biUnion] at hz
      rcases hz with hz | ⟨w, hw, hwz⟩
      · obtain ⟨a, ha, hspan⟩ := ih z hz
        refine ⟨a, ha, ?_⟩
        have hstep : 0 ≤ (A.stepBound : ℤ) := Nat.cast_nonneg _
        have hR : (R : ℤ) ≤ (R + 1 : ℤ) := by omega
        have hmono : 2 * (R : ℤ) * (A.stepBound : ℤ) ≤
            2 * (R + 1 : ℤ) * (A.stepBound : ℤ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR (by norm_num)) hstep
        exact hspan.trans hmono
      · obtain ⟨a, ha, hspan⟩ := ih w hw
        have hstep := twoNeighbors_time_span A w z hwz
        refine ⟨a, ha, ?_⟩
        calc
          |z.1 - a.1| ≤ |z.1 - w.1| + |w.1 - a.1| := abs_sub_le _ _ _
          _ ≤ 2 * (A.stepBound : ℤ) + 2 * (R : ℤ) * (A.stepBound : ℤ) :=
            add_le_add hstep hspan
          _ = 2 * ((R + 1 : ℕ) : ℤ) * (A.stepBound : ℤ) := by
            simp only [Nat.cast_add, Nat.cast_one]
            ring

private theorem neighborUnion_time_span (R : ℕ)
    (z : A.State) (hz : z ∈ neighborUnion A (twoReach A base R)) :
    ∃ a ∈ base,
      |z.1 - a.1| ≤ (2 * (R : ℤ) + 1) * (A.stepBound : ℤ) := by
  classical
  rcases Finset.mem_biUnion.mp hz with ⟨w, hw, hwz⟩
  obtain ⟨a, ha, hspan⟩ := twoReach_time_span A base R w hw
  have hstep := neighbors_time_span A w z hwz
  refine ⟨a, ha, ?_⟩
  calc
    |z.1 - a.1| ≤ |z.1 - w.1| + |w.1 - a.1| := abs_sub_le _ _ _
    _ ≤ (A.stepBound : ℤ) + 2 * (R : ℤ) * (A.stepBound : ℤ) := add_le_add hstep hspan
    _ = (2 * (R : ℤ) + 1) * (A.stepBound : ℤ) := by ring

end

private theorem block_target_time_span (I : Finset ℤ) (R : ℕ)
    (z : A.State)
    (hz : z ∈ neighborUnion A (twoReach A (blockStates A I) R)) :
    ∃ n ∈ I, |z.1 - n| ≤ (2 * (R : ℤ) + 1) * (A.stepBound : ℤ) := by
  obtain ⟨a, ha, hspan⟩ := neighborUnion_time_span A _ R z hz
  have ha' : a.1 ∈ I := by simpa [blockStates] using ha
  grind

end

private theorem chunk_target_overlap {α } (D : Finset ℤ) (lo)
    {B : ℕ} (hB : 0 < B) (M : ℤ) (hBM : 2 * M < B)
    (time : α → ℤ) (Tgt : ℤ → Finset α)
    (hspan : ∀ j ∈ D.image (chunkIndex lo B), ∀ z,
      z ∈ Tgt j → ∃ n ∈ D, chunkIndex lo B n = j ∧ |time z - n| ≤ M)
    (z) :
    ((D.image (chunkIndex lo B)).filter (fun j => z ∈ Tgt j)).card ≤ 2 := by
  classical
  let U := (D.image (chunkIndex lo B)).filter (fun j => z ∈ Tgt j)
  have hpair (j k : ℤ) (hj : j ∈ U) (hk : k ∈ U) : |j - k| ≤ 1 := by
    have hj' := Finset.mem_filter.mp hj
    have hk' := Finset.mem_filter.mp hk
    obtain ⟨n, hn, hqN, hN⟩ := hspan j hj'.1 z hj'.2
    obtain ⟨m, hm, hqM, hM⟩ := hspan k hk'.1 z hk'.2
    have hclose : |n - m| ≤ 2 * M := by
      calc
        |n - m| ≤ |n - time z| + |time z - m| := abs_sub_le _ _ _
        _ = |time z - n| + |time z - m| := by
          congr 1
          rw [show n - time z = -(time z - n) by ring, abs_neg]
        _ ≤ M + M := add_le_add hN hM
        _ = 2 * M := by ring
    have hqclose := chunkIndex_close hB lo n m M hBM hclose
    rw [hqN, hqM] at hqclose
    exact hqclose
  by_cases hne : U.Nonempty
  · let j₀ := U.min' hne
    have hj₀ : j₀ ∈ U := Finset.min'_mem U hne
    have hlo (j : ℤ) (hj : j ∈ U) : j₀ ≤ j := Finset.min'_le U j hj
    have hhi (j : ℤ) (hj : j ∈ U) : j ≤ j₀ + 1 := by
      have h := hpair j j₀ hj hj₀
      have hh := abs_le.mp h
      omega
    have hsub : U ⊆ Finset.Icc j₀ (j₀ + 1) := by
      intro j hj
      simp only [Finset.mem_Icc]
      exact ⟨hlo j hj, hhi j hj⟩
    have hcard : (Finset.Icc j₀ (j₀ + 1)).card = 2 := by
      simp only [Int.card_Icc]
      rw [show j₀ + 1 + 1 - j₀ = (2 : ℤ) by ring]
      rfl
    calc
      U.card ≤ (Finset.Icc j₀ (j₀ + 1)).card := Finset.card_le_card hsub
      _ = 2 := hcard
  · have hU : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [U, hU]

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

private theorem model_chunk_target_overlap (D : Finset ℤ) (lo : ℤ)
    {B : ℕ} (hB : 0 < B) (R : ℕ)
    (hBM : 2 * ((2 * (R : ℤ) + 1) * (A.stepBound : ℤ)) < B) :
    ∀ z : A.State,
      ((D.image (chunkIndex lo B)).filter (fun j => z ∈
        (fun j => neighborUnion A (twoReach A
          (blockStates A (D.filter (fun n => chunkIndex lo B n = j))) R)) j)).card ≤ 2 := by
  intro z
  let Tgt : ℤ → Finset A.State := fun j => neighborUnion A (twoReach A
    (blockStates A (D.filter (fun n => chunkIndex lo B n = j))) R)
  simpa [Tgt] using (chunk_target_overlap (D := D) (lo := lo) (B := B) hB
    _ hBM
    (fun z => z.1) Tgt
    (by
      grind [block_target_time_span]) z)

section
variable (I : Finset ℤ) (S : Finset A.State)

private theorem rootMatrix_mul_coordinate
    (f : ℤ → ℂ) (s : {z // z ∈ S}) :
    ((rootMatrix A S I).toEuclideanLin
      (WithLp.toLp 2 (fun n : {n // n ∈ I} => f n.1))).ofLp s =
      if s.1.1 ∈ I then
        (Real.sqrt (A.stateMass s.1) : ℂ) * f s.1.1 else 0 := by
  classical
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, rootMatrix, WithLp.ofLp_toLp]
  by_cases htime : s.1.1 ∈ I
  · rw [ite_eq_left htime]
    change (∑ i ∈ I.attach,
        if s.1.1 = i.1 then (Real.sqrt (A.stateMass s.1) : ℂ) * f i.1 else 0) =
      (Real.sqrt (A.stateMass s.1) : ℂ) * f s.1.1
    let i₀ : {n // n ∈ I} := ⟨s.1.1, htime⟩
    calc
      _ = (Real.sqrt (A.stateMass s.1) : ℂ) * f i₀.1 := by
        calc
          _ = if s.1.1 = i₀.1 then
                (Real.sqrt (A.stateMass s.1) : ℂ) * f i₀.1 else 0 :=
                  Finset.sum_eq_single (s := I.attach) i₀
                    (by
                      grind)
                    (by
                      simp)
          _ = (Real.sqrt (A.stateMass s.1) : ℂ) * f i₀.1 := by grind
      _ = _ := by ring
  · rw [ite_eq_right htime]
    have hzero (i : {n // n ∈ I}) (hi : i ∈ I.attach) : s.1.1 ≠ i.1 := by
      grind
    change (∑ i ∈ I.attach,
        if s.1.1 = i.1 then (Real.sqrt (A.stateMass s.1) : ℂ) * f i.1 else 0) = 0
    apply Finset.sum_eq_zero
    grind

private theorem blockStates_filter_eq
    (hbase : blockStates A I ⊆ S) :
    S.filter (fun z => z.1 ∈ I) = blockStates A I := by
  classical
  ext z
  constructor
  · intro hz
    rcases Finset.mem_filter.mp hz with ⟨_, htime⟩
    exact Finset.mem_product.mpr ⟨htime, Finset.mem_univ _⟩
  · intro hz
    have htime := (Finset.mem_product.mp (show z ∈ I.product Finset.univ by simpa [blockStates] using hz)).1
    grind

end

section
variable {x : ℝ} (hP : P.Admissible F x)
include x hP

private theorem rootMatrix_mul_norm_sq
    (I) (S) (hbase : blockStates A I ⊆ S)
    (f : ℤ → ℂ) :
    ‖(rootMatrix A S I).toEuclideanLin
        (WithLp.toLp 2 (fun n : {n // n ∈ I} => f n.1))‖ ^ 2 =
      ∑ n ∈ I, ∑ a : A.Labels,
        A.stateMass (n, a) * ‖f n‖ ^ 2 := by
  classical
  let c : EuclideanSpace ℂ {n // n ∈ I} :=
    WithLp.toLp 2 (fun n => f n.1)
  let U := rootMatrix A S I
  have hnorm : ‖U.toEuclideanLin c‖ ^ 2 =
      ∑ z : {z // z ∈ S}, ‖(U.toEuclideanLin c).ofLp z‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (U.toEuclideanLin c)
  have hcoord (z : {z // z ∈ S}) :
      (U.toEuclideanLin c).ofLp z =
        if z.1.1 ∈ I then
          Real.sqrt (A.stateMass z.1) * f z.1.1 else 0 := rootMatrix_mul_coordinate A I S f z
  let w (z : A.State) : ℝ :=
    if z.1 ∈ I then A.stateMass z * ‖f z.1‖ ^ 2 else 0
  have hsum :
      ∑ z : {z // z ∈ S}, ‖(U.toEuclideanLin c).ofLp z‖ ^ 2 =
        ∑ n ∈ I, ∑ a : A.Labels,
          A.stateMass (n, a) * ‖f n‖ ^ 2 := by
    calc
      _ = _ := by
          calc
            _ = ∑ z : {z // z ∈ S}, w z.1 := by
                  apply Finset.sum_congr rfl
                  intro z hz
                  rw [hcoord]
                  by_cases htime : z.1.1 ∈ I
                  · simp only [ite_eq_left htime]
                    have hmass := stateMass_nonneg_of_admissible A hP z.1
                    calc
                      _ =
                          ‖(Real.sqrt (A.stateMass z.1) : ℂ)‖ ^ 2 * ‖f z.1.1‖ ^ 2 := by
                            rw [norm_mul]
                            ring
                      _ = w z.1 := by
                            simp [w, htime, Complex.norm_real, Real.sq_sqrt hmass]
                  · simp [w, htime]
            _ = _ :=
              (Finset.sum_subtype S (by simp) w).symm
      _ = _ := show ∑ z ∈ S, w z = ∑ z ∈ S.filter (fun z => z.1 ∈ I), A.stateMass z * ‖f z.1‖ ^ 2 by
              rw [Finset.sum_filter]
      _ = _ := by
        rw [blockStates_filter_eq A I S hbase]
      _ = _ := show ∑ z ∈ blockStates A I, A.stateMass z * ‖f z.1‖ ^ 2 = ∑ n ∈ I, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2 by grind [sum_blockStates]
  grind

private theorem targetVector_norm_sq_eq
    (T t : Finset A.State) (g : A.State → ℂ) :
    ‖WithLp.toLp 2 (fun z : {z // z ∈ T} =>
        if z.1 ∈ t then (Real.sqrt (A.stateMass z.1) : ℂ) * g z.1 else 0)‖ ^ 2 =
      ∑ z ∈ T.filter (fun z => z ∈ t), A.stateMass z * ‖g z‖ ^ 2 := by
  classical
  let v : EuclideanSpace ℂ {z // z ∈ T} := WithLp.toLp 2 (fun z =>
    if z.1 ∈ t then Real.sqrt (A.stateMass z.1) * g z.1 else 0)
  have hnorm : ‖v‖ ^ 2 = ∑ z : {z // z ∈ T}, ‖v.ofLp z‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq v
  have hsum :
      ∑ z : {z // z ∈ T}, ‖v.ofLp z‖ ^ 2 =
        ∑ z ∈ T, if z ∈ t then A.stateMass z * ‖g z‖ ^ 2 else 0 := by
    calc
      _ = ∑ z : {z // z ∈ T},
          if z.1 ∈ t then A.stateMass z.1 * ‖g z.1‖ ^ 2 else 0 := by
            apply Finset.sum_congr rfl
            intro z hz
            simp only [v]
            by_cases hzt : z.1 ∈ t
            · simp only [ite_eq_left hzt]
              have hmass := stateMass_nonneg_of_admissible A hP z.1
              calc
                _ =
                    ‖(Real.sqrt (A.stateMass z.1) : ℂ)‖ ^ 2 * ‖g z.1‖ ^ 2 := by
                      rw [norm_mul]
                      ring
                _ = A.stateMass z.1 * ‖g z.1‖ ^ 2 := by
                      simp [Complex.norm_real, Real.sq_sqrt hmass]
            · simp [hzt]
      _ = ∑ z ∈ T, if z ∈ t then A.stateMass z * ‖g z‖ ^ 2 else 0 := by
            exact (Finset.sum_subtype T (by simp)
              (fun z => if z ∈ t then A.stateMass z * ‖g z‖ ^ 2 else 0)).symm
  have hfilter :
      (∑ z ∈ T, if z ∈ t then A.stateMass z * ‖g z‖ ^ 2 else 0) =
        ∑ z ∈ T.filter (fun z => z ∈ t), A.stateMass z * ‖g z‖ ^ 2 := by
    rw [Finset.sum_filter]
  grind

end

end

private theorem sourceVector_norm_sq (I : Finset ℤ) (f : ℤ → ℂ) :
    ‖WithLp.toLp 2 (fun n : {n // n ∈ I} => f n.1)‖ ^ 2 =
      ∑ n ∈ I, ‖f n‖ ^ 2 := by
  classical
  let c : EuclideanSpace ℂ {n // n ∈ I} :=
    WithLp.toLp 2 (fun n => f n.1)
  calc
    _ = _ := EuclideanSpace.norm_sq_eq c
    _ = _ := by
      exact (Finset.sum_subtype I (p := fun n => n ∈ I)
        (by simp) (fun n => ‖f n‖ ^ 2)).symm

private theorem rootMoment_eq_matrix_quadratic {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x)
    (I : Finset ℤ) (S : Finset A.State) (hbase : blockStates A I ⊆ S)
    (M : Matrix {z // z ∈ S} {z // z ∈ S} ℂ) (R : ℕ) (hR : 1 ≤ R)
    (n : ℤ) (hn : n ∈ I)
    (hM : ∀ a b : A.Labels,
      M ⟨(n, a), hbase (by simp [blockStates, hn])⟩
          ⟨(n, b), hbase (by simp [blockStates, hn])⟩ =
        kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R
          (n, a) (n, b)) :
    A.rootMoment R n =
      ((Matrix.conjTranspose (rootMatrix A S I) * M * rootMatrix A S I)
        ⟨n, hn⟩ ⟨n, hn⟩).re := by
  have hsum :
      ∑ a : A.Labels, ∑ b : A.Labels,
          (Real.sqrt (A.stateMass (n, a)) : ℂ) *
            M ⟨(n, a), hbase (by simp [blockStates, hn])⟩
              ⟨(n, b), hbase (by simp [blockStates, hn])⟩ *
            (Real.sqrt (A.stateMass (n, b))) =
        ∑ a : A.Labels, ∑ b : A.Labels,
          (A.stateMass (n, a)) *
            kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R
              (n, a) (n, b) := by
    apply Finset.sum_congr rfl
    grind [root_weighted_power_eq]
  rw [rootMatrix_quadratic_expansion A I S hbase M n hn]
  unfold Model.rootMoment
  grind

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x)
include x hP

private theorem block_root_trace
    (I : Finset ℤ) (R : ℕ) (hR : 1 ≤ R) :
    (Matrix.conjTranspose
        (rootMatrix A (twoReach A (blockStates A I) R) I) *
      ((finitePhysicalMatrix A (twoReach A (blockStates A I) R)
          (neighborUnion A (twoReach A (blockStates A I) R)) *
        Matrix.conjTranspose (finitePhysicalMatrix A (twoReach A (blockStates A I) R)
          (neighborUnion A (twoReach A (blockStates A I) R)))) ^ R) *
      rootMatrix A (twoReach A (blockStates A I) R) I).trace.re =
        ∑ n ∈ I, A.rootMoment R n := by
  classical
  let B := blockStates A I
  let S := twoReach A B R
  let T := neighborUnion A S
  let C := finitePhysicalMatrix A S T
  let U := rootMatrix A S I
  let M : Matrix {z // z ∈ S} {z // z ∈ S} ℂ := (C * Matrix.conjTranspose C) ^ R
  let H : Matrix {n // n ∈ I} {n // n ∈ I} ℂ := Matrix.conjTranspose U * M * U
  have hbase : B ⊆ S := by
    exact twoReach_subset A B (Nat.zero_le R)
  have hM (n : ℤ) (hn : n ∈ I) (a b : A.Labels) :
      M ⟨(n, a), hbase (by simp [B, blockStates, hn])⟩
          ⟨(n, b), hbase (by simp [B, blockStates, hn])⟩ =
        kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R
          (n, a) (n, b) := by
    exact (kernelPower_eq_matrix_entry A (blockStates A I) R
      (by simp [blockStates, hn]) (by simp [blockStates, hn])).symm
  have hdiag (n : ℤ) (hn : n ∈ I) : A.rootMoment R n = (H ⟨n, hn⟩ ⟨n, hn⟩).re := by
    exact rootMoment_eq_matrix_quadratic A hP I S hbase M R hR n hn
      (hM n hn)
  have htrace : H.trace.re = ∑ n : {n // n ∈ I}, A.rootMoment R n := by
    rw [Matrix.trace, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact (hdiag n.1 n.2).symm
  calc
    H.trace.re = _ := htrace
    _ = _ :=
      (Finset.sum_subtype I (by simp) (A.rootMoment R)).symm

private theorem rootMoment_nonneg
    (n : ℤ) (R : ℕ) (hR : 1 ≤ R) : 0 ≤ A.rootMoment R n := by
  classical
  let I : Finset ℤ := {n}
  let B := blockStates A I
  let S := twoReach A B R
  let T := neighborUnion A S
  let C := finitePhysicalMatrix A S T
  let U := rootMatrix A S I
  let G : Matrix {z // z ∈ S} {z // z ∈ S} ℂ := C * Matrix.conjTranspose C
  let H : Matrix {n // n ∈ I} {n // n ∈ I} ℂ := Matrix.conjTranspose U * (G ^ R) * U
  have hEq : H.trace.re = A.rootMoment R n := by
    simpa [I, B, S, T, C, U, G, H] using (block_root_trace A hP I R hR)
  linarith [(Complex.nonneg_iff.mp (show H.PosSemidef by exact (show G.PosSemidef by exact Matrix.posSemidef_self_mul_conjTranspose C).pow R |>.conjTranspose_mul_mul_same U).trace_nonneg).1]

end

private theorem sum_three_factors_le {ι } (s)
    (b u d : ι → ℝ) (R : ℕ) (hR : 2 ≤ R)
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, 0 ≤ u i) (hd : ∀ i, 0 ≤ d i) :
    ∑ i ∈ s, b i * Real.sqrt (u i ^ (1 - (R : ℝ)⁻¹)) *
        Real.sqrt (d i ^ (R : ℝ)⁻¹) ≤
      Real.sqrt ((∑ i ∈ s, b i ^ 2) *
        (∑ i ∈ s, u i) ^ (1 - (R : ℝ)⁻¹) *
        (∑ i ∈ s, d i) ^ (R : ℝ)⁻¹) := by
  classical
  let α : ℝ := 1 - (R : ℝ)⁻¹
  let β : ℝ := R⁻¹
  have hα : 0 < α := by
    have hi : (R : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).2 (by exact_mod_cast by omega)
    linarith
  have hβ : 0 < β := by positivity
  have hαβ : α + β = 1 := by ring
  let q : ι → ℝ := fun i => Real.sqrt (u i ^ α) * Real.sqrt (d i ^ β)
  have hq2 (i) : q i ^ 2 = u i ^ α * d i ^ β := by
    rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg (hu i) _),
      Real.sq_sqrt (Real.rpow_nonneg (hd i) _)]
  have hqSum :
      ∑ i ∈ s, q i ^ 2 ≤
        (∑ i ∈ s, u i) ^ α * (∑ i ∈ s, d i) ^ β := by
    calc
      _ = ∑ i ∈ s, u i ^ α * d i ^ β := by
        apply Finset.sum_congr rfl
        grind
      _ ≤ _ := by
        have hHolderSum := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg s
                (f := fun i => u i ^ α) (g := fun i => d i ^ β)
                (p := α⁻¹) (q := β⁻¹) (r := 1) (by
                    refine ⟨?_, inv_pos.mpr hα, inv_pos.mpr hβ⟩
                    grind)
                (by intro i hi; exact Real.rpow_nonneg (hu i) _)
                (by intro i hi; exact Real.rpow_nonneg (hd i) _)
        rw [show ∑ i ∈ s, (u i ^ α) ^ α⁻¹ = ∑ i ∈ s, u i by
            apply Finset.sum_congr rfl
            intro i hi
            exact Real.rpow_rpow_inv (hu i) hα.ne', show ∑ i ∈ s, (d i ^ β) ^ β⁻¹ = ∑ i ∈ s, d i by
            apply Finset.sum_congr rfl
            intro i hi
            exact Real.rpow_rpow_inv (hd i) hβ.ne'] at hHolderSum
        simpa  using hHolderSum
  simpa [q, α, β, mul_assoc] using Real.le_sqrt_of_sq_le (by
          calc
            _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq s b q
            _ ≤ _ := mul_le_mul_of_nonneg_left hqSum (Finset.sum_nonneg fun i hi => sq_nonneg _))

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x)
include x hP

section
variable (I : Finset ℤ) (t : Finset A.State) (f : ℤ → ℂ) (g : A.State → ℂ) (R : ℕ) (hR : 1 ≤ R)
include hR

private theorem block_matrix_pairing_spectral :
    let B := blockStates A I
    let S := twoReach A B R
    let T := neighborUnion A S
    let C := finitePhysicalMatrix A S T
    let U := rootMatrix A S I
    let c : EuclideanSpace ℂ {n // n ∈ I} :=
      WithLp.toLp 2 (fun n : {n // n ∈ I} => f n.1)
    let v : EuclideanSpace ℂ {z // z ∈ T} :=
      WithLp.toLp 2 (fun z : {z // z ∈ T} =>
        if z.1 ∈ t then (Real.sqrt (A.stateMass z.1) : ℂ) * g z.1 else 0)
    ‖∑ n : {n // n ∈ I}, ∑ a : A.Labels, ∑ z ∈ t,
        (A.stateMass (n.1, a) : ℂ) * star (f n.1) *
          A.physicalKernel false (n.1, a) z * g z‖ ≤
      ‖v‖ * Real.sqrt ((‖U.toEuclideanLin c‖ ^ 2) ^ (1 - (R : ℝ)⁻¹)) *
        Real.sqrt ((((Matrix.conjTranspose U *
          ((C * Matrix.conjTranspose C) ^ R) * U).trace.re) * ‖c‖ ^ 2) ^
          (R : ℝ)⁻¹) := by
  classical
  let B := blockStates A I
  let S := twoReach A B R
  let T := neighborUnion A S
  let C := finitePhysicalMatrix A S T
  let U := rootMatrix A S I
  let c : EuclideanSpace ℂ {n // n ∈ I} :=
    WithLp.toLp 2 (fun n => f n.1)
  let v : EuclideanSpace ℂ {z // z ∈ T} :=
    WithLp.toLp 2 (fun z =>
      if z.1 ∈ t then (Real.sqrt (A.stateMass z.1)) * g z.1 else 0)
  let G : Matrix {z // z ∈ S} {z // z ∈ S} ℂ := C * Matrix.conjTranspose C
  let H : Matrix {n // n ∈ I} {n // n ∈ I} ℂ := Matrix.conjTranspose U * (G ^ R) * U
  calc
    _ = ‖inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin v)‖ := by
      congr 1
      exact block_pairing_eq_matrix A hP I t f g R
    _ ≤ _ := by
      simpa [B, S, T, C, U, c, v, G, H, mul_assoc] using
        finite_matrix_pairing_bound C U R hR c v (mul_nonneg (Complex.nonneg_iff.mp (show H.PosSemidef by exact ((show G.PosSemidef by exact Matrix.posSemidef_self_mul_conjTranspose C).pow R).conjTranspose_mul_mul_same U).trace_nonneg).1 (sq_nonneg _))

private theorem block_pairing_factored :
    let B := blockStates A I
    let S := twoReach A B R
    let T := neighborUnion A S
    let _ : EuclideanSpace ℂ {n // n ∈ I} :=
      WithLp.toLp 2 (fun n : {n // n ∈ I} => f n.1)
    let v : EuclideanSpace ℂ {z // z ∈ T} :=
      WithLp.toLp 2 (fun z : {z // z ∈ T} =>
        if z.1 ∈ t then (Real.sqrt (A.stateMass z.1) : ℂ) * g z.1 else 0)
    ‖∑ n ∈ I, ∑ a : A.Labels, ∑ z ∈ t,
        (A.stateMass (n, a) : ℂ) * star (f n) *
          A.physicalKernel false (n, a) z * g z‖ ≤
      ‖v‖ * Real.sqrt ((∑ n ∈ I, ∑ a : A.Labels,
        A.stateMass (n, a) * ‖f n‖ ^ 2) ^ (1 - (R : ℝ)⁻¹)) *
        Real.sqrt (((∑ n ∈ I, A.rootMoment R n) *
          (∑ n ∈ I, ‖f n‖ ^ 2)) ^ (R : ℝ)⁻¹) := by
  classical
  let B := blockStates A I
  let S := twoReach A B R
  let T := neighborUnion A S
  let C := finitePhysicalMatrix A S T
  let U := rootMatrix A S I
  let c : EuclideanSpace ℂ {n // n ∈ I} :=
    WithLp.toLp 2 (fun n : {n // n ∈ I} => f n.1)
  let v : EuclideanSpace ℂ {z // z ∈ T} :=
    WithLp.toLp 2 (fun z : {z // z ∈ T} =>
      if z.1 ∈ t then (Real.sqrt (A.stateMass z.1) : ℂ) * g z.1 else 0)
  have hbase : blockStates A I ⊆ S := twoReach_subset A B (Nat.zero_le R)
  have hsubtype :
      (∑ n : {n // n ∈ I}, ∑ a : A.Labels, ∑ z ∈ t,
        (A.stateMass (n.1, a)) * star (f n.1) *
          A.physicalKernel false (n.1, a) z * g z) =
        ∑ n ∈ I, ∑ a : A.Labels, ∑ z ∈ t,
          (A.stateMass (n, a)) * star (f n) *
            A.physicalKernel false (n, a) z * g z := (Finset.sum_subtype I (p := fun n => n ∈ I) (by simp)
      (fun n => ∑ a : A.Labels, ∑ z ∈ t,
        (A.stateMass (n, a)) * star (f n) *
          A.physicalKernel false (n, a) z * g z)).symm
  have hspec := block_matrix_pairing_spectral A hP I t f g R hR
  have hsource := rootMatrix_mul_norm_sq A hP I S hbase f
  have htrace := block_root_trace A hP I R hR
  dsimp only [U, c, S, B, T, C] at hsource htrace
  rw [← hsubtype]
  dsimp only [B, S, T, C, U, c, v] at hspec ⊢
  simpa only [hsource, htrace, sourceVector_norm_sq I f] using hspec

end

private theorem dyad_chunk_pairing_bound
    (D : Finset ℤ) (lo : ℤ) (B R : ℕ) (hB : 0 < B)
    (hBM : 2 * ((2 * (R : ℤ) + 1) * (A.stepBound : ℤ)) < B)
    (hR : 2 ≤ R) (t : Finset A.State) (f : ℤ → ℂ) (g : A.State → ℂ)
    (Cf : ℝ) (hf : ∀ n ∈ D, ‖f n‖ ≤ Real.exp (Cf * Real.sqrt (L x))) :
    ‖∑ n ∈ D, ∑ a : A.Labels, ∑ z ∈ t,
        (A.stateMass (n, a) : ℂ) * star (f n) *
          A.physicalKernel false (n, a) z * g z‖ ≤
      Real.sqrt ((2 * (∑ z ∈ t, A.stateMass z * ‖g z‖ ^ 2)) *
        (∑ n ∈ D, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2) ^
          (1 - (R : ℝ)⁻¹) *
        ((B : ℝ) * Real.exp (2 * Cf * Real.sqrt (L x)) *
          (∑ n ∈ D, A.rootMoment R n)) ^ (R : ℝ)⁻¹) := by
  classical
  let q : ℤ → ℤ := chunkIndex lo B
  let chunks := D.image q
  let I (j : ℤ) := D.filter (fun n => q n = j)
  let Tgt (j : ℤ) := neighborUnion A (twoReach A (blockStates A (I j)) R)
  let v (j : ℤ) : EuclideanSpace ℂ {z // z ∈ Tgt j} :=
    WithLp.toLp 2 (fun z =>
      if z.1 ∈ t then (Real.sqrt (A.stateMass z.1)) * g z.1 else 0)
  let b (j : ℤ) := ‖v j‖
  let u (j : ℤ) := ∑ n ∈ I j, ∑ a : A.Labels,
    A.stateMass (n, a) * ‖f n‖ ^ 2
  let r (j : ℤ) := ∑ n ∈ I j, A.rootMoment R n
  let c (j : ℤ) := ∑ n ∈ I j, ‖f n‖ ^ 2
  let d (j : ℤ) := r j * c j
  let blockPair (j : ℤ) := ∑ n ∈ I j, ∑ a : A.Labels, ∑ z ∈ t,
    (A.stateMass (n, a)) * star (f n) * A.physicalKernel false (n, a) z * g z
  have hlocal (j : ℤ) (hj : j ∈ chunks) :
      ‖blockPair j‖ ≤ b j *
        Real.sqrt (u j ^ (1 - (R : ℝ)⁻¹)) * Real.sqrt (d j ^ (R : ℝ)⁻¹) := by
    have h := block_pairing_factored A hP (I j) t f g R (by omega)
    omega
  have hb : ∀ j, 0 ≤ b j := fun j => norm_nonneg _
  have hu : ∀ j, 0 ≤ u j := by
    intro j
    apply Finset.sum_nonneg
    intro n hn
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (stateMass_nonneg_of_admissible A hP (n, a)) (sq_nonneg _)
  have hr : ∀ j, 0 ≤ r j := by
    intro j
    apply Finset.sum_nonneg
    intro n hn
    exact rootMoment_nonneg A hP n R (by omega)
  have hc : ∀ j, 0 ≤ c j := by
    intro j
    positivity
  have hd : ∀ j, 0 ≤ d j := by
    intro j
    exact mul_nonneg (hr j) (hc j)
  let w (z : A.State) := A.stateMass z * ‖g z‖ ^ 2
  have hw : ∀ z, 0 ≤ w z := by
    intro z
    exact mul_nonneg (stateMass_nonneg_of_admissible A hP z) (sq_nonneg _)
  have hoverlap : ∀ z, (chunks.filter (fun j => z ∈ Tgt j)).card ≤ 2 := by
    intro z
    simpa [chunks, Tgt, I, q] using
      (model_chunk_target_overlap A D lo hB R hBM z)
  have huEq :
      (∑ j ∈ chunks, u j) =
        ∑ n ∈ D, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2 := by
    simpa [chunks, u, I, q] using
      (sum_by_chunk D q (fun n => ∑ a : A.Labels,
        A.stateMass (n, a) * ‖f n‖ ^ 2)).symm
  have hcBound (j : ℤ) : c j ≤ (B : ℝ) * Real.exp (2 * Cf * Real.sqrt (L x)) := by
    have hterms : ∀ n ∈ I j, ‖f n‖ ^ 2 ≤ Real.exp (2 * Cf * Real.sqrt (L x)) := by
      intro n hn
      have hfn := hf n (by grind)
      calc
        _ ≤ _ :=
          (sq_le_sq₀ (norm_nonneg _) (le_of_lt (Real.exp_pos _))).2 hfn
        _ = _ := by
          rw [← Real.exp_nat_mul (Cf * Real.sqrt (L x)) 2]
          ring_nf
    calc
      _ ≤ ∑ n ∈ I j, Real.exp (2 * Cf * Real.sqrt (L x)) := by
        apply Finset.sum_le_sum
        grind
      _ = ((I j).card : ℝ) * Real.exp (2 * Cf * Real.sqrt (L x)) := by
        simp
      _ ≤ (B : ℝ) * Real.exp (2 * Cf * Real.sqrt (L x)) := by
        gcongr
        exact chunk_fiber_card_le hB lo D j
  have hsumLocal :
      ‖∑ j ∈ chunks, blockPair j‖ ≤
        Real.sqrt ((∑ j ∈ chunks, b j ^ 2) *
          (∑ j ∈ chunks, u j) ^ (1 - (R : ℝ)⁻¹) *
          (∑ j ∈ chunks, d j) ^ (R : ℝ)⁻¹) := by
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        exact hlocal j hj
      _ ≤ _ := sum_three_factors_le chunks b u d R hR hb hu hd
  rw [show (∑ n ∈ D, ∑ a : A.Labels, ∑ z ∈ t, (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) z * g z) = ∑ j ∈ chunks, blockPair j by grind [sum_by_chunk]]
  exact hsumLocal.trans (by
      apply Real.sqrt_le_sqrt
      have hsource0 : 0 ≤ ∑ n ∈ D, ∑ a : A.Labels,
          A.stateMass (n, a) * ‖f n‖ ^ 2 := by
        rw [← huEq]
        exact Finset.sum_nonneg fun j hj => hu j
      have htarget0 : 0 ≤ ∑ z ∈ t, w z :=
        Finset.sum_nonneg fun z hz => hw z
      have hβ : 0 ≤ (R : ℝ)⁻¹ := by positivity
      have hsourcePow : 0 ≤
          (∑ n ∈ D, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2) ^
            (1 - (R : ℝ)⁻¹) := Real.rpow_nonneg hsource0 _
      calc
        _ = _ := by rw [huEq]
        _ ≤ _ := by
          calc
            _ = _ := by ring
            _ ≤ _ :=
                mul_le_mul_of_nonneg_right (by
                    calc
                      _ = ∑ j ∈ chunks, ‖v j‖ ^ 2 := by
                        ring
                      _ ≤ ∑ j ∈ chunks, ∑ z ∈ (Tgt j).filter (fun z => z ∈ t), w z := by
                        apply Finset.sum_le_sum
                        intro j hj
                        have hv := targetVector_norm_sq_eq A hP (Tgt j) t g
                        linarith
                      _ = ∑ j ∈ chunks, ∑ z ∈ t.filter (fun z => z ∈ Tgt j), w z := by
                        apply Finset.sum_congr rfl
                        intro j hj
                        apply Finset.sum_congr
                        · ext z
                          simp [and_comm]
                        simp
                      _ = ∑ j ∈ chunks, ∑ z ∈ t, if z ∈ Tgt j then w z else 0 := by
                        apply Finset.sum_congr rfl
                        intro j hj
                        rw [Finset.sum_filter]
                      _ = ∑ z ∈ t, ∑ j ∈ chunks, if z ∈ Tgt j then w z else 0 :=
                        Finset.sum_comm
                      _ = ∑ z ∈ t, ((chunks.filter (fun j => z ∈ Tgt j)).card : ℝ) * w z := by
                        apply Finset.sum_congr rfl
                        intro z hz
                        rw [← Finset.sum_filter]
                        simp
                      _ ≤ ∑ z ∈ t, (2 : ℝ) * w z := by
                        apply Finset.sum_le_sum
                        intro z hz
                        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hoverlap z) (hw z)
                      _ = 2 * (∑ z ∈ t, w z) := by rw [Finset.mul_sum]) (mul_nonneg hsourcePow (Real.rpow_nonneg (Finset.sum_nonneg fun j hj => hd j) _))
            _ = _ := by ring
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun j hj => hd j) (by
                calc
                  _ = ∑ j ∈ chunks, r j * c j := by rfl
                  _ ≤ ∑ j ∈ chunks, r j *
                      ((B : ℝ) * Real.exp (2 * Cf * Real.sqrt (L x))) := by
                    apply Finset.sum_le_sum
                    intro j hj
                    exact mul_le_mul_of_nonneg_left (hcBound j) (hr j)
                  _ = (B : ℝ) * Real.exp (2 * Cf * Real.sqrt (L x)) *
                      (∑ j ∈ chunks, r j) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
                  _ = _ := by rw [show (∑ j ∈ chunks, r j) = ∑ n ∈ D, A.rootMoment R n by
                      simpa [chunks, r, I, q] using
                        (sum_by_chunk D q _).symm]) hβ) (mul_nonneg (by positivity) hsourcePow))

end

theorem PairingFromMomentTask_proof : PairingFromMomentTask := by
  intro _habs htrans
  unfold TransferencePairing
  intro F E hE
  obtain ⟨Eid, hEid, htransF⟩ := htrans F (E + 1) (by linarith)
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨J₀, htransJ⟩ := htransF m C₁
  refine ⟨J₀, ?_⟩
  intro J hJ γ C₂ C₃ Cf hγ hC₂
  let K : ℝ := Real.exp (10 + |Cf| + 2 * |C₃|)
  let Cblock : ℝ := 64 + 100 * C₂ + 600 * (J : ℝ) * F.C₀
  have hKpos : 0 < K := by positivity
  refine ⟨K, hKpos, ?_⟩
  have hMomentEv := htransJ J hJ γ C₂ hγ hC₂
  have hLlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
    simpa [L] using Real.tendsto_log_atTop.eventually_ge_atTop 1
  have hBlockCoeff : ∀ᶠ x : ℝ in atTop,
      Cblock ≤ L x ^ ((3 : ℝ) / 100) := by
    have hpow :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 100)).eventually_ge_atTop Cblock
    simpa [L] using Real.tendsto_log_atTop.eventually hpow
  filter_upwards [hMomentEv, hLlarge, hBlockCoeff, eventually_gt_atTop (1 : ℝ)]
    with x hMoment hy hCblock hx
  intro P A X t f g hP hmass hk hkBound hNorm hXlo hXhi hf hSourceNorm hTargetNorm
  let y : ℝ := L x
  let R : ℕ := Nat.ceil (y ^ ((52 : ℝ) / 100))
  let B : ℕ := 2 * ((2 * R + 1) * A.stepBound) + 1
  let D : Finset ℤ := dyad X
  have hypos : 0 < y := by positivity
  have hCblock64 : 64 ≤ Cblock := by dsimp [Cblock]; nlinarith [F.C₀_pos]
  have hy03 : 64 ≤ y ^ ((3 : ℝ) / 100) := by
    linarith
  have hy52 : 1 < y ^ ((52 : ℝ) / 100) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hy (by norm_num :
      (3 : ℝ) / 100 ≤ (52 : ℝ) / 100)
    linarith
  have hR2 : 2 ≤ R := by
    dsimp [R]
    rw [Nat.add_one_le_ceil_iff]
    exact_mod_cast hy52
  have hRlow : y ^ ((52 : ℝ) / 100) ≤ (R : ℝ) := by
    dsimp [R]
    exact Nat.le_ceil _
  have hBpos : 0 < B := by omega
  have hBM : 2 * ((2 * (R : ℤ) + 1) * (A.stepBound : ℤ)) < (B : ℤ) := by
    grind
  have hBexp : (B : ℝ) ≤ Real.exp (y ^ ((51 : ℝ) / 100)) := by
    simpa [B, R, y, Cblock] using
      blockLength_exp_bound A hP hy hC₂ hkBound hCblock
  have hxpow : 1 < x ^ γ := Real.one_lt_rpow hx hγ
  have hX : 1 ≤ X := le_trans hxpow.le hXlo
  have hDcard : 0 < (D.card : ℝ) ∧ (D.card : ℝ) ≤ 2 * X := by
    simpa [D, dyad] using dyad_card_bounds hX
  have hMoment : A.averagedMoment R X ≤
      y ^ (-(E + 1) * (2 * (R : ℝ))) := by
    have h := hMoment P A hP hmass hk hkBound hNorm X hXlo hXhi
    have hRceil : R = Nat.ceil (L x ^ (0.52 : ℝ)) := by
      dsimp [R, y]
      congr 1
      norm_num
    grind
  have hrootSum0 : 0 ≤ ∑ n ∈ D, A.rootMoment R n := by
    apply Finset.sum_nonneg
    intro n hn
    exact rootMoment_nonneg A hP n R (by omega)
  have hrootSum : ∑ n ∈ D, A.rootMoment R n ≤
      2 * X * y ^ (-2 * (E + 1) * (R : ℝ)) := by
    have havg : (∑ n ∈ D, A.rootMoment R n) / (D.card : ℝ) ≤
        y ^ (-(E + 1) * (2 * (R : ℝ))) := by
      simpa [Model.averagedMoment, D, dyad] using hMoment
    have hdiv := (div_le_iff₀ hDcard.1).mp havg
    have hpowEq : y ^ (-(E + 1) * (2 * (R : ℝ))) =
        y ^ (-2 * (E + 1) * (R : ℝ)) := by
      congr 1
      ring
    calc
      _ ≤ y ^ (-(E + 1) * (2 * (R : ℝ))) * (D.card : ℝ) := hdiv
      _ ≤ y ^ (-(E + 1) * (2 * (R : ℝ))) * (2 * X) :=
        mul_le_mul_of_nonneg_left hDcard.2 (Real.rpow_nonneg (le_of_lt hypos) _)
      _ = 2 * X * y ^ (-(E + 1) * (2 * (R : ℝ))) := by ring
      _ = 2 * X * y ^ (-2 * (E + 1) * (R : ℝ)) := by ring
  let sourceSq : ℝ := ∑ n ∈ D, ∑ a : A.Labels,
    A.stateMass (n, a) * ‖f n‖ ^ 2
  let targetSq : ℝ := ∑ z ∈ t, A.stateMass z * ‖g z‖ ^ 2
  have hSourceRaw0 : 0 ≤ ∑ z ∈ D.product Finset.univ,
      A.stateMass z * ‖f z.1‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro z hz
    exact mul_nonneg (stateMass_nonneg_of_admissible A hP z) (sq_nonneg _)
  have hSourceNormSq :
      A.normOn (D.product Finset.univ) (fun z => f z.1) ^ 2 = sourceSq := by
    unfold Model.normOn
    rw [Real.sq_sqrt hSourceRaw0]
    simpa [sourceSq, blockStates] using
      sum_blockStates A D (fun z => A.stateMass z * ‖f z.1‖ ^ 2)
  have hTargetRaw0 : 0 ≤ targetSq := by
    dsimp [targetSq]
    apply Finset.sum_nonneg
    intro z hz
    exact mul_nonneg (stateMass_nonneg_of_admissible A hP z) (sq_nonneg _)
  have hTargetNormSq : A.normOn t g ^ 2 = targetSq := by
    unfold Model.normOn
    rw [Real.sq_sqrt hTargetRaw0]
  have hSourceHyp :
      A.normOn (D.product Finset.univ) (fun z => f z.1) ≤
        Real.sqrt X * y ^ C₃ := by
    simpa [D, dyad, y, L] using hSourceNorm
  have hTargetHyp : A.normOn t g ≤ Real.sqrt X * y ^ C₃ := by
    omega
  have hSourceSqBound : sourceSq ≤ X * y ^ (2 * C₃) := by
    have hpowSq : (y ^ C₃) ^ 2 = y ^ (2 * C₃) := by
      calc
        (y ^ C₃) ^ 2 = (y ^ C₃) ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
        _ = y ^ (C₃ * 2) := (Real.rpow_mul (le_of_lt hypos) C₃ 2).symm
        _ = y ^ (2 * C₃) := by ring
    calc
      sourceSq = A.normOn (D.product Finset.univ) (fun z => f z.1) ^ 2 := hSourceNormSq.symm
      _ ≤ (Real.sqrt X * y ^ C₃) ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 hSourceHyp
      _ = X * y ^ (2 * C₃) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hpowSq]
  have hTargetSqBound : targetSq ≤ X * y ^ (2 * C₃) := by
    have hpowSq : (y ^ C₃) ^ 2 = y ^ (2 * C₃) := by
      calc
        (y ^ C₃) ^ 2 = (y ^ C₃) ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
        _ = y ^ (C₃ * 2) := (Real.rpow_mul (le_of_lt hypos) C₃ 2).symm
        _ = y ^ (2 * C₃) := by ring
    calc
      targetSq = A.normOn t g ^ 2 := hTargetNormSq.symm
      _ ≤ (Real.sqrt X * y ^ C₃) ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 hTargetHyp
      _ = X * y ^ (2 * C₃) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hpowSq]
  have hPair := dyad_chunk_pairing_bound A hP D (Int.ceil X) B R hBpos hBM hR2
    t f g Cf (by simpa [D, dyad] using hf)
  have hPair' : ‖A.pairing X t f g‖ ≤
      Real.sqrt (2 * targetSq * sourceSq ^ (1 - (R : ℝ)⁻¹) *
        ((B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) *
          ∑ n ∈ D, A.rootMoment R n) ^ (R : ℝ)⁻¹) := by
    simpa [Model.pairing, targetSq, sourceSq, D, dyad, y, L] using hPair
  have hClean := packet_scalar_cleanup E C₃ Cf X y R B targetSq sourceSq
    (∑ n ∈ D, A.rootMoment R n) hy hX hR2 hRlow hBexp
    hTargetSqBound (by
      dsimp [sourceSq]
      exact Finset.sum_nonneg fun n hn =>
        Finset.sum_nonneg fun a ha =>
          mul_nonneg (stateMass_nonneg_of_admissible A hP (n, a)) (sq_nonneg _))
    hSourceSqBound hrootSum0 hrootSum
  grind
