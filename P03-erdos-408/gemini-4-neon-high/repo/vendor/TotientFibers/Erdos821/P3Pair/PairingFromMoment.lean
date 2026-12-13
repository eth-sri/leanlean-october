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

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter InnerProductSpace Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

/-! ### Spectral inequalities and finite matrix pairing -/

private lemma isPositive_quad_spectral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsPositive) (x : E) :
    let hS := hT.isSymmetric
    let b := hS.eigenvectorBasis rfl
    let lam := hS.eigenvalues rfl
    (∀ k : ℕ, (inner ℂ x ((T ^ k) x)).re = ∑ i, lam i ^ k * ‖(b.repr x).ofLp i‖ ^ 2) ∧
      ‖x‖ ^ 2 = ∑ i, ‖(b.repr x).ofLp i‖ ^ 2 := by
  intro hS b lam
  have hcoord (k : ℕ) (i) : (b.repr ((T ^ k) x)).ofLp i = ((lam i : ℝ) ^ k : ℂ) * (b.repr x).ofLp i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' T k, Module.End.mul_apply,
        show (b.repr (T ((T ^ k) x))).ofLp i = (lam i : ℂ) * (b.repr ((T ^ k) x)).ofLp i by
          simpa [b, lam] using hS.eigenvectorBasis_apply_self_apply rfl ((T ^ k) x) i, ih]
      simp only [pow_succ]; ring
  refine ⟨fun k => ?_, by rw [← b.repr.norm_map]; exact EuclideanSpace.norm_sq_eq (b.repr x)⟩
  have hinner : inner ℂ x ((T ^ k) x) = ∑ i, ((lam i ^ k * ‖(b.repr x).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.repr.inner_map_map x ((T ^ k) x), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply', hcoord]
    have hterm : star ((b.repr x).ofLp i) * (((lam i : ℝ) : ℂ) ^ k * (b.repr x).ofLp i) =
        ((lam i ^ k * ‖(b.repr x).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star ((b.repr x).ofLp i) * (((lam i : ℝ) : ℂ) ^ k * (b.repr x).ofLp i) =
        (((lam i : ℝ) : ℂ) ^ k) * (star ((b.repr x).ofLp i) * (b.repr x).ofLp i) by ring,
        Complex.star_def, Complex.conj_mul']; push_cast; rfl
    exact hterm
  simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hinner

private lemma spectral_holder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsPositive) (R : ℕ) (hR : 1 ≤ R) (x : E) :
    (inner ℂ x (T x)).re ≤ (‖x‖ ^ 2) ^ (1 - (R : ℝ)⁻¹) * (inner ℂ x ((T ^ R) x)).re ^ (R : ℝ)⁻¹ := by
  obtain ⟨hquad, hnorm⟩ := isPositive_quad_spectral T hT x
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := (R : ℝ)) (by exact_mod_cast hR)
    (fun i => ‖(hT.isSymmetric.eigenvectorBasis rfl |>.repr x).ofLp i‖ ^ 2)
    (hT.isSymmetric.eigenvalues rfl) (fun _ => sq_nonneg _) (hT.nonneg_eigenvalues rfl)
  rw [show (inner ℂ x (T x)).re = _ by simpa using hquad 1, hquad R, hnorm]
  simpa [mul_comm, Real.rpow_natCast] using h

private lemma posSemidef_quadratic_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (x : EuclideanSpace ℂ ι) :
    (inner ℂ x (G.toEuclideanLin x)).re ≤ G.trace.re * ‖x‖ ^ 2 := by
  have hT : G.toEuclideanLin.IsPositive := (Matrix.isPositive_toEuclideanLin_iff (A := G)).2 hG
  obtain ⟨hquad, hnorm⟩ := isPositive_quad_spectral G.toEuclideanLin hT x
  have htr : (∑ i, hT.isSymmetric.eigenvalues rfl i) = G.trace.re := by
    have htrG : LinearMap.trace ℂ (EuclideanSpace ℂ ι) G.toEuclideanLin = G.trace := by
      simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
        Matrix.trace_toLin_eq G (EuclideanSpace.basisFun ι ℂ).toBasis
    rw [← hT.isSymmetric.re_trace_eq_sum_eigenvalues rfl, htrG]; rfl
  have hq1 : (inner ℂ x (G.toEuclideanLin x)).re =
      ∑ i, hT.isSymmetric.eigenvalues rfl i * ‖((hT.isSymmetric.eigenvectorBasis rfl).repr x).ofLp i‖ ^ 2 := by
    simpa using hquad 1
  rw [hq1, ← htr, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hT.nonneg_eigenvalues rfl j) (Finset.mem_univ i)) (sq_nonneg _)

private lemma finite_matrix_pairing_bound {S T I : Type*} [Fintype S] [Fintype T] [Fintype I]
    [DecidableEq S] [DecidableEq T] [DecidableEq I]
    (C : Matrix S T ℂ) (U : Matrix S I ℂ) (R : ℕ) (hR : 1 ≤ R)
    (c : EuclideanSpace ℂ I) (g : EuclideanSpace ℂ T) :
    ‖inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin g)‖ ≤
      ‖g‖ * Real.sqrt ((‖U.toEuclideanLin c‖ ^ 2) ^ (1 - (R : ℝ)⁻¹)) *
        Real.sqrt (((Matrix.conjTranspose U * ((C * Matrix.conjTranspose C) ^ R) * U).trace.re *
          ‖c‖ ^ 2) ^ (R : ℝ)⁻¹) := by
  let G := C * Matrix.conjTranspose C
  let B := G.toEuclideanLin
  let H := Matrix.conjTranspose U * (G ^ R) * U
  let F := U.toEuclideanLin c
  have hBdec : B = C.toEuclideanLin.comp C.toEuclideanLin.adjoint := by
    simp [B, G, Matrix.toEuclideanLin, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hB : B.IsPositive := hBdec ▸ LinearMap.isPositive_self_comp_adjoint C.toEuclideanLin
  have hHpos : H.PosSemidef := ((Matrix.posSemidef_self_mul_conjTranspose C).pow R).conjTranspose_mul_mul_same U
  have hHmap : H.toEuclideanLin = U.toEuclideanLin.adjoint.comp ((B ^ R).comp U.toEuclideanLin) := by
    simp [H, B, Matrix.toEuclideanLin, Matrix.toLpLin_pow, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_assoc]
  have hQ : inner ℂ c (H.toEuclideanLin c) = inner ℂ F ((B ^ R) F) := by
    rw [hHmap]; simpa [F, LinearMap.comp_apply] using LinearMap.adjoint_inner_right U.toEuclideanLin c ((B ^ R) F)
  have hQ0 : 0 ≤ (inner ℂ F ((B ^ R) F)).re := by
    rw [← hQ]
    have hEq : (inner ℂ c (H.toEuclideanLin c)).re = (star (fun i => c i) ⬝ᵥ (H *ᵥ fun i => c i)).re := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact hEq.symm ▸ (Complex.nonneg_iff.mp (hHpos.dotProduct_mulVec_nonneg (fun i => c i))).1
  have hQle : (inner ℂ F ((B ^ R) F)).re ≤ H.trace.re * ‖c‖ ^ 2 := hQ ▸ posSemidef_quadratic_le_trace H hHpos c
  have hd0 : 0 ≤ H.trace.re * ‖c‖ ^ 2 := mul_nonneg (Complex.nonneg_iff.mp hHpos.trace_nonneg).1 (sq_nonneg _)
  have hnormAdj : ‖C.toEuclideanLin.adjoint F‖ ^ 2 = (inner ℂ F (B F)).re := by
    rw [show ‖C.toEuclideanLin.adjoint F‖ ^ 2 = (inner ℂ (C.toEuclideanLin.adjoint F) (C.toEuclideanLin.adjoint F)).re by simp [pow_two],
      LinearMap.adjoint_inner_left C.toEuclideanLin]; simp [hBdec]
  have hCS : ‖inner ℂ F (C.toEuclideanLin g)‖ ≤ ‖C.toEuclideanLin.adjoint F‖ * ‖g‖ := by
    rw [← LinearMap.adjoint_inner_left C.toEuclideanLin g F]; exact norm_inner_le_norm _ _
  have hsq : ‖inner ℂ F (C.toEuclideanLin g)‖ ^ 2 ≤
      (‖g‖ * Real.sqrt ((‖F‖ ^ 2) ^ (1 - (R : ℝ)⁻¹)) * Real.sqrt ((H.trace.re * ‖c‖ ^ 2) ^ (R : ℝ)⁻¹)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (sq_nonneg _) _), Real.sq_sqrt (Real.rpow_nonneg hd0 _)]
    have h1 : ‖inner ℂ F (C.toEuclideanLin g)‖ ^ 2 ≤ ‖g‖ ^ 2 * ‖C.toEuclideanLin.adjoint F‖ ^ 2 :=
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hCS).trans_eq (by ring)
    have h2 := (hnormAdj ▸ spectral_holder B hB R hR F).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hQ0 hQle (by positivity)) (by positivity))
    exact h1.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖g‖))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### Graph support, finite-matrix representation, and root moments -/

private def twoNeighbors {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (a : A.State) : Finset A.State :=
  (A.neighbors a.1).biUnion fun z => A.neighbors z.1

private def twoReach {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (s : Finset A.State) : ℕ → Finset A.State
  | 0 => s
  | n + 1 => twoReach A s n ∪ (twoReach A s n).biUnion (twoNeighbors A)

private def neighborUnion {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (S : Finset A.State) : Finset A.State :=
  S.biUnion fun z => A.neighbors z.1

private def blockStates {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (I : Finset ℤ) : Finset A.State :=
  I.product Finset.univ

private def finitePhysicalMatrix {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (S T : Finset A.State) :
    Matrix {z // z ∈ S} {z // z ∈ T} ℂ := fun x y => A.physicalKernel false x.1 y.1

private def rootMatrix {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (S : Finset A.State) (I : Finset ℤ) :
    Matrix {z // z ∈ S} {n // n ∈ I} ℂ :=
  fun z n => if z.1.1 = n.1 then (Real.sqrt (A.stateMass z.1) : ℂ) else 0

private lemma twoReach_subset {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (s : Finset A.State) {n r : ℕ} (h : n ≤ r) : twoReach A s n ⊆ twoReach A s r := by
  induction r with
  | zero =>
    have : n = 0 := by omega
    subst this; exact Finset.Subset.rfl
  | succ r ih =>
    by_cases hn : n ≤ r
    · exact (ih hn).trans Finset.subset_union_left
    · have : n = r + 1 := by omega
      subst this; exact Finset.Subset.rfl

private lemma physicalKernel_false_zero_of_not_neighbor {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (z z' : A.State) (hz : z' ∉ A.neighbors z.1) : A.physicalKernel false z z' = 0 := by
  have hD (ν : Pattern P J F.ell m) (a : P.Labels (J + F.ell)) (u : P.Aux J) :
      ν.D a u ≤ P.allPrimes.sup id ^ (J * P.count) := by
    have hv (g : P.Group) (i : Fin J) : (if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val) ≤ P.allPrimes.sup id := by
      split_ifs
      · exact Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, (u g i).2⟩)
      · exact Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, (a g (ν.slot i)).2⟩)
    rw [Pattern.D, ← Finset.prod_product']
    exact (Finset.prod_le_pow_card _ _ _ fun x _ => hv x.1 x.2).trans_eq (by simp [mul_comm])
  have hraw (π τ : P.Permutations (J + F.ell)) : A.physicalRaw false (z.1, P.act π z.2) (z'.1, P.act τ z'.2) = 0 := by
    unfold Model.physicalRaw
    by_cases hphys : P.physical (J + F.ell) z.1 (P.act π z.2) ∧ P.physical (J + F.ell) z'.1 (P.act τ z'.2)
    · simp only [ite_eq_left hphys]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => ?_
      by_cases hc : (A.pattern v).compatible (P.act π z.2) (P.act τ z'.2) ∧
          (A.pattern v).ban (P.act π z.2) (P.act τ z'.2) u ∧ z'.1 = z.1 + A.k * ((A.pattern v).D (P.act π z.2) u : ℤ)
      · have hn : Int.natAbs (A.k * ((A.pattern v).D (P.act π z.2) u : ℤ)) ≤ A.stepBound := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (hD _ _ _)
        have habs : |A.k * ((A.pattern v).D (P.act π z.2) u : ℤ)| ≤ (A.stepBound : ℤ) := by
          simpa only [Int.natCast_natAbs] using (show (Int.natAbs _ : ℤ) ≤ A.stepBound by exact_mod_cast hn)
        have hdisp := abs_le.mp habs
        exact (hz (by simp [Model.neighbors]; omega)).elim
      · simp [hc]
    · simp [hphys]
  simp [Model.physicalKernel, hraw]

private lemma physicalKernel_false_zero_of_invalid {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (z z' : A.State)
    (h : ¬ P.physical (J + F.ell) z.1 z.2 ∨ ¬ P.physical (J + F.ell) z'.1 z'.2) :
    A.physicalKernel false z z' = 0 := by
  have hact {M : ℕ} (π : P.Permutations M) (n : ℤ) (a : P.Labels M) :
      P.physical M n (P.act π a) ↔ P.physical M n a :=
    ⟨fun h g => ⟨fun i j hij => by
        have h' : (P.act π a) g ((π g).symm i) = (P.act π a) g ((π g).symm j) := by simpa [PrimeGroups.act] using hij
        simpa using congrArg (π g) ((h g).1 h'),
      fun i => by simpa [PrimeGroups.act] using (h g).2 ((π g).symm i)⟩,
     fun h g => ⟨fun i j hij => (π g).injective ((h g).1 (by simpa [PrimeGroups.act] using hij)),
      fun i => by simpa [PrimeGroups.act] using (h g).2 (π g i)⟩⟩
  have hraw (π τ : P.Permutations (J + F.ell)) : A.physicalRaw false (z.1, P.act π z.2) (z'.1, P.act τ z'.2) = 0 := by
    unfold Model.physicalRaw
    rcases h with hz | hz'
    · simp [hact, hz]
    · simp [hact, hz']
  simp [Model.physicalKernel, hraw]

private lemma kernelComp_eq_sum_neighbors {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (a b : A.State) :
    kernelComp (A.physicalKernel false) A.adjointKernel a b =
      ∑ z ∈ A.neighbors a.1, A.physicalKernel false a z * A.adjointKernel z b :=
  tsum_eq_sum fun z hz => by simp [physicalKernel_false_zero_of_not_neighbor A a z hz]

private lemma kernelComp_zero_of_not_twoNeighbors {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (a b : A.State) (h : b ∉ twoNeighbors A a) :
    kernelComp (A.physicalKernel false) A.adjointKernel a b = 0 := by
  rw [kernelComp_eq_sum_neighbors]
  refine Finset.sum_eq_zero fun z hz => ?_
  have hrev : z ∉ A.neighbors b.1 := fun hzb => h (Finset.mem_biUnion.mpr ⟨z, hz, by simp [Model.neighbors] at hzb ⊢; omega⟩)
  simp [Model.adjointKernel, physicalKernel_false_zero_of_not_neighbor A b z hrev]

private lemma kernelPower_eq_matrix_entry {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (base : Finset A.State) (R : ℕ) {a b : A.State} (ha : a ∈ base) (hb : b ∈ base) :
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R a b =
      ((finitePhysicalMatrix A (twoReach A base R) (neighborUnion A (twoReach A base R)) *
        Matrix.conjTranspose (finitePhysicalMatrix A (twoReach A base R) (neighborUnion A (twoReach A base R)))) ^ R)
        ⟨a, twoReach_subset A base (Nat.zero_le R) ha⟩
        ⟨b, twoReach_subset A base (Nat.zero_le R) hb⟩ := by
  let S := twoReach A base R
  let T := neighborUnion A S
  let D := kernelComp (A.physicalKernel false) A.adjointKernel
  let G : Matrix {z // z ∈ S} {z // z ∈ S} ℂ := fun x y => D x.1 y.1
  have hG : G = finitePhysicalMatrix A S T * Matrix.conjTranspose (finitePhysicalMatrix A S T) := by
    ext x y
    rw [show G x y = ∑ z ∈ A.neighbors x.1.1, A.physicalKernel false x.1 z * A.adjointKernel z y.1 from kernelComp_eq_sum_neighbors A x.1 y.1,
      show (∑ z ∈ A.neighbors x.1.1, A.physicalKernel false x.1 z * A.adjointKernel z y.1) =
        ∑ z ∈ T, A.physicalKernel false x.1 z * star (A.physicalKernel false y.1 z) from
          Finset.sum_subset (fun z hz => Finset.mem_biUnion.mpr ⟨x.1, x.2, hz⟩) fun z _ hnot => by
            simp [Model.adjointKernel, physicalKernel_false_zero_of_not_neighbor A x.1 z hnot],
      ← Finset.sum_coe_sort T (fun z => A.physicalKernel false x.1 z * star (A.physicalKernel false y.1 z))]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, finitePhysicalMatrix]
  have hpow (n k : ℕ) (hk : k + n ≤ R) (x : A.State) (hx : x ∈ twoReach A base k) (y : {z // z ∈ S}) :
      kernelPower D n x y.1 = (G ^ n) ⟨x, twoReach_subset A base (by omega) hx⟩ y := by
    induction n generalizing k x with
    | zero =>
      by_cases hxy : (⟨x, twoReach_subset A base (by omega) hx⟩ : {z // z ∈ S}) = y
      · subst hxy; simp [kernelPower]
      · have hne : x ≠ y.1 := fun h => hxy (Subtype.ext h)
        simp [kernelPower, hxy, hne]
    | succ n ih =>
      rw [kernelPower, pow_succ' G n, Matrix.mul_apply]
      have htsum : kernelComp D (kernelPower D n) x y.1 = ∑ z ∈ twoNeighbors A x, D x z * kernelPower D n z y.1 :=
        tsum_eq_sum fun z hz => by simp [D, kernelComp_zero_of_not_twoNeighbors A x z hz]
      have hsub : twoNeighbors A x ⊆ S := fun z hz =>
        twoReach_subset A base (by omega : k + 1 ≤ R) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hz⟩))
      rw [htsum, show (∑ z ∈ twoNeighbors A x, D x z * kernelPower D n z y.1) =
          ∑ z ∈ twoNeighbors A x, if hz : z ∈ S then D x z * (G ^ n) ⟨z, hz⟩ y else 0 from
        Finset.sum_congr rfl fun z hz => by
          rw [dite_eq_left (hsub hz), ih (k + 1) (by omega) z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hz⟩))],
        Finset.sum_subset hsub (fun z _ hnot => by
          by_cases hz : z ∈ S
          · simp [hz, D, kernelComp_zero_of_not_twoNeighbors A x z hnot]
          · simp [hz])]
      exact (Finset.sum_coe_sort S (fun z => if hz : z ∈ S then D x z * (G ^ n) ⟨z, hz⟩ y else 0)).symm.trans
        (Finset.sum_congr rfl fun z _ => by simp [G, z.2])
  simpa [hG] using hpow R 0 (by omega) a ha ⟨b, twoReach_subset A base (Nat.zero_le R) hb⟩

private lemma stateMass_nonneg {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x) (z : A.State) : 0 ≤ A.stateMass z := by
  unfold Model.stateMass; split_ifs
  · exact Finset.prod_nonneg fun g _ => by have := lt_of_lt_of_le F.vMin_pos (hP.2.2.2.2.1 g).1; positivity
  · exact le_rfl

private lemma root_weighted_eq {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x) (K : A.State → A.State → ℂ)
    (hK : ∀ a b, (¬ P.physical (J + F.ell) a.1 a.2 ∨ ¬ P.physical (J + F.ell) b.1 b.2) → K a b = 0)
    (a b : A.State) :
    (Real.sqrt (A.stateMass a) : ℂ) * K a b * (Real.sqrt (A.stateMass b) : ℂ) = (A.stateMass a : ℂ) * K a b := by
  by_cases ha : P.physical (J + F.ell) a.1 a.2
  · by_cases hb : P.physical (J + F.ell) b.1 b.2
    · have hμ : 0 ≤ P.markMass (J + F.ell) := by simpa [Model.stateMass, ha] using stateMass_nonneg A hP a
      have hsq : (Real.sqrt (P.markMass (J + F.ell)) : ℂ) ^ 2 = (P.markMass (J + F.ell) : ℂ) := by exact_mod_cast Real.sq_sqrt hμ
      simp only [Model.stateMass, ha, hb, ↓reduceIte]
      calc (Real.sqrt (P.markMass (J + F.ell)) : ℂ) * K a b * (Real.sqrt (P.markMass (J + F.ell)) : ℂ)
          = (Real.sqrt (P.markMass (J + F.ell)) : ℂ) ^ 2 * K a b := by ring
        _ = _ := by rw [hsq]
    · simp [Model.stateMass, ha, hb, hK a b (Or.inr hb)]
  · simp [Model.stateMass, ha, hK a b (Or.inl ha)]

private lemma kernelPower_zero_of_invalid {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (R : ℕ) (hR : 1 ≤ R) (a b : A.State)
    (h : ¬ P.physical (J + F.ell) a.1 a.2 ∨ ¬ P.physical (J + F.ell) b.1 b.2) :
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R a b = 0 := by
  have h1 (x y : A.State) (hxy : ¬ P.physical (J + F.ell) x.1 x.2 ∨ ¬ P.physical (J + F.ell) y.1 y.2) :
      kernelComp (A.physicalKernel false) A.adjointKernel x y = 0 := by
    unfold kernelComp
    rcases hxy with hx | hy
    · simp [physicalKernel_false_zero_of_invalid A x _ (Or.inl hx)]
    · simp [Model.adjointKernel, physicalKernel_false_zero_of_invalid A y _ (Or.inl hy)]
  induction R generalizing a with
  | zero => omega
  | succ R ih =>
    cases R with
    | zero =>
      rw [kernelPower]
      change (∑' z, kernelComp (A.physicalKernel false) A.adjointKernel a z *
        kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) 0 z b) = 0
      rw [tsum_eq_single b (fun z hz => by simp [kernelPower, hz]),
        show kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) 0 b b = 1 by simp [kernelPower], mul_one]
      exact h1 a b h
    | succ R =>
      rw [kernelPower]
      change (∑' z, kernelComp (A.physicalKernel false) A.adjointKernel a z *
        kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) (R + 1) z b) = 0
      rcases h with ha | hb
      · rw [show (fun z => kernelComp (A.physicalKernel false) A.adjointKernel a z *
            kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) (R + 1) z b) = fun _ => 0 by
          funext z; simp [h1 a z (Or.inl ha)], tsum_zero]
      · rw [show (fun z => kernelComp (A.physicalKernel false) A.adjointKernel a z *
            kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) (R + 1) z b) = fun _ => 0 by
          funext z; simp [ih (by omega) z (Or.inr hb)], tsum_zero]

private lemma sum_subtype_at_time {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (I : Finset ℤ) (S : Finset A.State) (hbase : blockStates A I ⊆ S)
    (n : ℤ) (hn : n ∈ I) (f : A.State → ℂ) :
    (∑ z : {z // z ∈ S}, if z.1.1 = n then f z.1 else 0) = ∑ a : A.Labels, f (n, a) := by
  rw [(Finset.sum_subtype S (fun _ => by simp) (fun z => if z.1 = n then f z else 0)).symm, ← Finset.sum_filter,
    show S.filter (fun z : A.State => z.1 = n) = Finset.univ.image (fun a : A.Labels => (n, a)) by
      ext ⟨k, a⟩; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨_, hk⟩ => ⟨a, hk.symm, rfl⟩, fun ⟨a', hk, ha⟩ => ⟨hk ▸ ha ▸ hbase (by simp [blockStates, hn]), hk.symm⟩⟩,
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]

private lemma rootMatrix_col_sum {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (I : Finset ℤ) (S : Finset A.State) (hbase : blockStates A I ⊆ S)
    (n : ℤ) (hn : n ∈ I) (f : {z // z ∈ S} → ℂ) :
    (∑ z : {z // z ∈ S}, star (rootMatrix A S I z ⟨n, hn⟩) * f z) =
      ∑ a : A.Labels, (Real.sqrt (A.stateMass (n, a)) : ℂ) * f ⟨(n, a), hbase (by simp [blockStates, hn])⟩ := by
  let r (a : A.Labels) : {z // z ∈ S} := ⟨(n, a), hbase (by simp [blockStates, hn])⟩
  have h1 : (∑ z : {z // z ∈ S}, star (rootMatrix A S I z ⟨n, hn⟩) * f z) =
      ∑ z : {z // z ∈ S}, if z.1.1 = n then (Real.sqrt (A.stateMass z.1) : ℂ) * f (r z.1.2) else 0 :=
    Finset.sum_congr rfl fun z _ => by
      by_cases ht : z.1.1 = n
      · have hrow : z = r z.1.2 := Subtype.ext (Prod.ext ht rfl)
        simp only [rootMatrix, ite_eq_left ht, Complex.star_def, Complex.conj_ofReal]; rw [hrow]
      · simp [rootMatrix, ht]
  exact h1.trans (sum_subtype_at_time A I S hbase n hn (fun z => (Real.sqrt (A.stateMass z) : ℂ) * f (r z.2)))

private lemma block_root_trace {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x) (I : Finset ℤ) (R : ℕ) (hR : 1 ≤ R) :
    (Matrix.conjTranspose (rootMatrix A (twoReach A (blockStates A I) R) I) *
      ((finitePhysicalMatrix A (twoReach A (blockStates A I) R) (neighborUnion A (twoReach A (blockStates A I) R)) *
        Matrix.conjTranspose (finitePhysicalMatrix A (twoReach A (blockStates A I) R) (neighborUnion A (twoReach A (blockStates A I) R)))) ^ R) *
      rootMatrix A (twoReach A (blockStates A I) R) I).trace.re = ∑ n ∈ I, A.rootMoment R n := by
  let S := twoReach A (blockStates A I) R
  let T := neighborUnion A S
  let M : Matrix {z // z ∈ S} {z // z ∈ S} ℂ := (finitePhysicalMatrix A S T * Matrix.conjTranspose (finitePhysicalMatrix A S T)) ^ R
  let U := rootMatrix A S I
  have hbase : blockStates A I ⊆ S := twoReach_subset A (blockStates A I) (Nat.zero_le R)
  have hdiag (n : {n // n ∈ I}) : ((Matrix.conjTranspose U * M * U) n n).re = A.rootMoment R n.1 := by
    let r (a : A.Labels) : {z // z ∈ S} := ⟨(n.1, a), hbase (by simp [blockStates, n.2])⟩
    have hexp : (Matrix.conjTranspose U * M * U) n n =
        ∑ a : A.Labels, ∑ b : A.Labels, (Real.sqrt (A.stateMass (n.1, a)) : ℂ) * M (r a) (r b) * (Real.sqrt (A.stateMass (n.1, b)) : ℂ) := by
      have h1 : (Matrix.conjTranspose U * M * U) n n =
          ∑ j : {z // z ∈ S}, (∑ a : A.Labels, (Real.sqrt (A.stateMass (n.1, a)) : ℂ) * M (r a) j) * U j n := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact Finset.sum_congr rfl fun j _ => congrArg (· * U j n) (rootMatrix_col_sum A I S hbase n.1 n.2 (fun i => M i j))
      let q (z : A.State) : ℂ := (∑ a : A.Labels, (Real.sqrt (A.stateMass (n.1, a)) : ℂ) * M (r a) (r z.2)) * (Real.sqrt (A.stateMass (n.1, z.2)) : ℂ)
      rw [h1, show (∑ j : {z // z ∈ S}, (∑ a : A.Labels, (Real.sqrt (A.stateMass (n.1, a)) : ℂ) * M (r a) j) * U j n) =
          ∑ j : {z // z ∈ S}, if j.1.1 = n.1 then q j.1 else 0 by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases ht : j.1.1 = n.1
        · have hrow : j = r j.1.2 := Subtype.ext (Prod.ext ht rfl)
          rw [hrow]; simp [U, rootMatrix, q, r]
        · simp [U, rootMatrix, ht],
        sum_subtype_at_time A I S hbase n.1 n.2 q]
      simp_rw [q, Finset.sum_mul]; exact Finset.sum_comm
    rw [hexp]; unfold Model.rootMoment; congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hMab : M (r a) (r b) = kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) R (n.1, a) (n.1, b) :=
      (kernelPower_eq_matrix_entry A (blockStates A I) R (by simp [blockStates, n.2]) (by simp [blockStates, n.2])).symm
    rw [hMab]; exact root_weighted_eq A hP _ (kernelPower_zero_of_invalid A R hR) (n.1, a) (n.1, b)
  change (Matrix.conjTranspose U * M * U).trace.re = _
  rw [Matrix.trace, Complex.re_sum, Finset.sum_congr rfl fun n _ => by simpa [Matrix.diag_apply] using hdiag n]
  exact (Finset.sum_subtype I (fun _ => by simp) (fun n => A.rootMoment R n)).symm

private lemma rootMoment_nonneg {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x) (n : ℤ) (R : ℕ) (hR : 1 ≤ R) : 0 ≤ A.rootMoment R n := by
  let S := twoReach A (blockStates A {n}) R
  let T := neighborUnion A S
  have hH : (Matrix.conjTranspose (rootMatrix A S {n}) *
      ((finitePhysicalMatrix A S T * Matrix.conjTranspose (finitePhysicalMatrix A S T)) ^ R) *
      rootMatrix A S {n}).PosSemidef :=
    ((Matrix.posSemidef_self_mul_conjTranspose _).pow R).conjTranspose_mul_mul_same _
  have htr := block_root_trace A hP {n} R hR
  simp only [Finset.sum_singleton] at htr
  rw [← htr]; exact (Complex.nonneg_iff.mp hH.trace_nonneg).1

private lemma block_pairing_factored {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) {x : ℝ} (hP : P.Admissible F x) (I : Finset ℤ) (t : Finset A.State)
    (f : ℤ → ℂ) (g : A.State → ℂ) (R : ℕ) (hR : 1 ≤ R) :
    ‖∑ n ∈ I, ∑ a : A.Labels, ∑ z ∈ t,
        (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) z * g z‖ ≤
      Real.sqrt (∑ z ∈ (neighborUnion A (twoReach A (blockStates A I) R)).filter (· ∈ t), A.stateMass z * ‖g z‖ ^ 2) *
        Real.sqrt ((∑ n ∈ I, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2) ^ (1 - (R : ℝ)⁻¹)) *
        Real.sqrt (((∑ n ∈ I, A.rootMoment R n) * (∑ n ∈ I, ‖f n‖ ^ 2)) ^ (R : ℝ)⁻¹) := by
  let S := twoReach A (blockStates A I) R
  let T := neighborUnion A S
  let C := finitePhysicalMatrix A S T
  let U := rootMatrix A S I
  let c : EuclideanSpace ℂ {n // n ∈ I} := WithLp.toLp 2 (fun n => f n.1)
  let v : EuclideanSpace ℂ {z // z ∈ T} := WithLp.toLp 2 (fun z => if z.1 ∈ t then (Real.sqrt (A.stateMass z.1) : ℂ) * g z.1 else 0)
  have hbase : blockStates A I ⊆ S := twoReach_subset A (blockStates A I) (Nat.zero_le R)
  have hpair : (∑ n ∈ I, ∑ a : A.Labels, ∑ z ∈ t,
      (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) z * g z) =
      inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin v) := by
    rw [← Finset.sum_coe_sort I (fun n => ∑ a : A.Labels, ∑ z ∈ t,
      (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) z * g z)]
    have hmat : inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin v) =
        ∑ n : {n // n ∈ I}, ∑ a : A.Labels,
          star (f n.1) * ((Real.sqrt (A.stateMass (n.1, a)) : ℂ) *
            ∑ z : {z // z ∈ T}, C ⟨(n.1, a), hbase (by simp [blockStates, n.2])⟩ z * v z) := by
      have h1 : inner ℂ (U.toEuclideanLin c) (C.toEuclideanLin v) =
          ∑ n : {n // n ∈ I}, ∑ s : {z // z ∈ S}, star (U s n) * (star (f n.1) * ∑ z : {z // z ∈ T}, C s z * v z) := by
        rw [PiLp.inner_apply]
        have h2 : ∀ s : {z // z ∈ S}, inner ℂ ((U.toEuclideanLin c).ofLp s) ((C.toEuclideanLin v).ofLp s) =
            ∑ n : {n // n ∈ I}, star (U s n) * (star (f n.1) * ∑ z : {z // z ∈ T}, C s z * v z) := fun s => by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, c, RCLike.inner_apply',
            map_sum, map_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by simp only [Complex.star_def]; ring
        rw [Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_comm]
      rw [h1]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [rootMatrix_col_sum A I S hbase n.1 n.2]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hmat]; refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
    have hact : (∑ z : {z // z ∈ T}, C ⟨(n.1, a), hbase (by simp [blockStates, n.2])⟩ z * v z) =
        ∑ z ∈ t, A.physicalKernel false (n.1, a) z * ((Real.sqrt (A.stateMass z) : ℂ) * g z) := by
      rw [show (∑ z : {z // z ∈ T}, C ⟨(n.1, a), hbase (by simp [blockStates, n.2])⟩ z * v z) =
          ∑ z ∈ T, A.physicalKernel false (n.1, a) z * (if z ∈ t then (Real.sqrt (A.stateMass z) : ℂ) * g z else 0) by
        simpa only [C, finitePhysicalMatrix, v, WithLp.ofLp_toLp] using
          (Finset.sum_subtype T (fun _ => by simp) (fun z => A.physicalKernel false (n.1, a) z *
            (if z ∈ t then (Real.sqrt (A.stateMass z) : ℂ) * g z else 0))).symm]
      simp_rw [mul_ite, mul_zero]; rw [← Finset.sum_filter]
      exact Finset.sum_subset (fun z hz => (Finset.mem_filter.mp hz).2) fun z hzt hnot => by
        have hzT : z ∉ T := fun hzT => hnot (Finset.mem_filter.mpr ⟨hzT, hzt⟩)
        have hnbr : z ∉ A.neighbors n.1 := fun h => hzT (Finset.mem_biUnion.mpr ⟨(n.1, a), hbase (by simp [blockStates, n.2]), h⟩)
        simp [physicalKernel_false_zero_of_not_neighbor A (n.1, a) z hnbr]
    rw [hact, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hw := root_weighted_eq A hP _ (physicalKernel_false_zero_of_invalid A) (n.1, a) z
    calc (A.stateMass (n.1, a) : ℂ) * star (f n.1) * A.physicalKernel false (n.1, a) z * g z
        = star (f n.1) * ((A.stateMass (n.1, a) : ℂ) * A.physicalKernel false (n.1, a) z) * g z := by ring
      _ = _ := by rw [← hw]; ring
  have hvnorm : ‖v‖ = Real.sqrt (∑ z ∈ T.filter (· ∈ t), A.stateMass z * ‖g z‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]
    congr 1
    rw [show (∑ z : {z // z ∈ T}, ‖v.ofLp z‖ ^ 2) = ∑ z : {z // z ∈ T}, if z.1 ∈ t then A.stateMass z.1 * ‖g z.1‖ ^ 2 else 0 from
      Finset.sum_congr rfl fun z _ => by
        dsimp [v]; split_ifs with hzt
        · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (stateMass_nonneg A hP z.1)]
        · simp,
      (Finset.sum_subtype T (fun _ => by simp) (fun z => if z ∈ t then A.stateMass z * ‖g z‖ ^ 2 else 0)).symm, ← Finset.sum_filter]
  have hUnorm : ‖U.toEuclideanLin c‖ ^ 2 = ∑ n ∈ I, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (s : {z // z ∈ S}) : ‖(U.toEuclideanLin c).ofLp s‖ ^ 2 = if s.1.1 ∈ I then A.stateMass s.1 * ‖f s.1.1‖ ^ 2 else 0 := by
      have hval : (U.toEuclideanLin c).ofLp s = if s.1.1 ∈ I then (Real.sqrt (A.stateMass s.1) : ℂ) * f s.1.1 else 0 := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, U, rootMatrix, c, WithLp.ofLp_toLp,
          ite_mul, zero_mul]
        by_cases ht : s.1.1 ∈ I
        · rw [ite_eq_left ht, Finset.sum_eq_single ⟨s.1.1, ht⟩ (fun i _ hne => by
            have : s.1.1 ≠ i.1 := fun h => hne (Subtype.ext h.symm); simp [this]) (by simp)]; simp
        · rw [ite_eq_right ht]; exact Finset.sum_eq_zero fun i _ => by have : s.1.1 ≠ i.1 := fun h => ht (h ▸ i.2); simp [this]
      rw [hval]; split_ifs with ht
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (stateMass_nonneg A hP s.1)]
      · simp
    rw [Finset.sum_congr rfl fun s _ => hcoord s,
      (Finset.sum_subtype S (fun _ => by simp) (fun z => if z.1 ∈ I then A.stateMass z * ‖f z.1‖ ^ 2 else 0)).symm,
      ← Finset.sum_filter, show S.filter (fun z => z.1 ∈ I) = blockStates A I by
        ext z; simp [blockStates]; exact fun h => hbase (by simp [blockStates, h])]
    exact Finset.sum_product I Finset.univ _
  have hcnorm : ‖c‖ ^ 2 = ∑ n ∈ I, ‖f n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact (Finset.sum_subtype I (fun _ => by simp) (fun n => ‖f n‖ ^ 2)).symm
  rw [hpair]
  have hbnd := finite_matrix_pairing_bound C U R hR c v
  rw [hvnorm, hUnorm, hcnorm] at hbnd
  have htr : (Matrix.conjTranspose U * ((C * Matrix.conjTranspose C) ^ R) * U).trace.re = ∑ n ∈ I, A.rootMoment R n :=
    block_root_trace A hP I R hR
  simpa only [htr] using hbnd

/-! ### Chunk decomposition, overlap, and scalar cleanup -/

private def chunkIndex (lo : ℤ) (B : ℕ) (n : ℤ) : ℤ := (n - lo) / (B : ℤ)

private lemma chunk_fiber_card_le {B : ℕ} (hB : 0 < B) (lo : ℤ) (D : Finset ℤ) (j : ℤ) :
    (D.filter (fun n => chunkIndex lo B n = j)).card ≤ B := by
  have hBz : (0 : ℤ) < B := by exact_mod_cast hB
  refine (Finset.card_le_card_of_injOn (fun n => ((n - lo) % (B : ℤ)).toNat)
    (fun n _ => Finset.mem_range.mpr ((Int.toNat_lt (Int.emod_nonneg _ hBz.ne')).2
      (by simpa [abs_of_pos hBz] using Int.emod_lt_abs (n - lo) hBz.ne')))
    (fun n hn m hm hnm => by
      have h1 : (n - lo) % (B : ℤ) = (m - lo) % (B : ℤ) := by
        simpa [Int.toNat_of_nonneg (Int.emod_nonneg _ hBz.ne')] using congrArg (fun k : ℕ => (k : ℤ)) hnm
      have h2 : (n - lo) / (B : ℤ) = (m - lo) / (B : ℤ) := (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm
      have hsub : n - lo = m - lo := by
        rw [← Int.emod_add_mul_ediv (n - lo) (B : ℤ), ← Int.emod_add_mul_ediv (m - lo) (B : ℤ), h1, h2]
      omega)).trans_eq (by simp)

private lemma model_chunk_target_overlap {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (D : Finset ℤ) (lo : ℤ) {B : ℕ} (hB : 0 < B) (R : ℕ)
    (hBM : 2 * ((2 * (R : ℤ) + 1) * (A.stepBound : ℤ)) < B) (z : A.State) :
    ((D.image (chunkIndex lo B)).filter (fun j => z ∈ neighborUnion A (twoReach A
      (blockStates A (D.filter (fun n => chunkIndex lo B n = j))) R))).card ≤ 2 := by
  have hnbr (a w : A.State) (hw : w ∈ A.neighbors a.1) : |w.1 - a.1| ≤ (A.stepBound : ℤ) := by
    simp [Model.neighbors] at hw; exact abs_le.mpr ⟨by omega, by omega⟩
  have hreach (base : Finset A.State) : ∀ k w, w ∈ twoReach A base k → ∃ a ∈ base, |w.1 - a.1| ≤ 2 * (k : ℤ) * (A.stepBound : ℤ) := by
    intro k; induction k with
    | zero => intro w hw; exact ⟨w, hw, by simp⟩
    | succ k ih =>
      intro w hw; simp only [twoReach, Finset.mem_union, Finset.mem_biUnion] at hw
      rcases hw with hw | ⟨u, hu, huw⟩
      · obtain ⟨a, ha, hspan⟩ := ih w hw
        exact ⟨a, ha, hspan.trans (mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _))⟩
      · obtain ⟨a, ha, hspan⟩ := ih u hu
        rcases Finset.mem_biUnion.mp huw with ⟨v, huv, hvw⟩
        have h1 := hnbr u v huv; have h2 := hnbr v w hvw
        refine ⟨a, ha, ?_⟩
        have := abs_sub_le w.1 v.1 u.1; have := abs_sub_le w.1 u.1 a.1
        push_cast; linarith
  have hspan (j : ℤ) (hz : z ∈ neighborUnion A (twoReach A (blockStates A (D.filter (fun n => chunkIndex lo B n = j))) R)) :
      ∃ n ∈ D, chunkIndex lo B n = j ∧ |z.1 - n| ≤ (2 * (R : ℤ) + 1) * (A.stepBound : ℤ) := by
    rcases Finset.mem_biUnion.mp hz with ⟨w, hw, hwz⟩
    obtain ⟨a, ha, hs⟩ := hreach _ R w hw
    have ha' : a.1 ∈ D ∧ chunkIndex lo B a.1 = j := by simpa [blockStates] using ha
    have := hnbr w z hwz; have := abs_sub_le z.1 w.1 a.1
    exact ⟨a.1, ha'.1, ha'.2, by linarith⟩
  let U := (D.image (chunkIndex lo B)).filter (fun j => z ∈ neighborUnion A (twoReach A
    (blockStates A (D.filter (fun n => chunkIndex lo B n = j))) R))
  have hBz : (0 : ℤ) < B := by exact_mod_cast hB
  have hpair (j k : ℤ) (hj : j ∈ U) (hk : k ∈ U) : |j - k| ≤ 1 := by
    obtain ⟨n, _, rfl, hN⟩ := hspan j (Finset.mem_filter.mp hj).2
    obtain ⟨m, _, rfl, hM⟩ := hspan k (Finset.mem_filter.mp hk).2
    have hclose : |n - m| ≤ 2 * ((2 * (R : ℤ) + 1) * (A.stepBound : ℤ)) := by
      have := abs_sub_le n z.1 m; rw [abs_sub_comm n z.1] at this; linarith
    have hdn := Int.emod_add_mul_ediv (n - lo) (B : ℤ)
    have hdm := Int.emod_add_mul_ediv (m - lo) (B : ℤ)
    have hrn0 := Int.emod_nonneg (n - lo) hBz.ne'; have hrm0 := Int.emod_nonneg (m - lo) hBz.ne'
    have hrn1 : (n - lo) % (B : ℤ) < B := by simpa [abs_of_pos hBz] using Int.emod_lt_abs (n - lo) hBz.ne'
    have hrm1 : (m - lo) % (B : ℤ) < B := by simpa [abs_of_pos hBz] using Int.emod_lt_abs (m - lo) hBz.ne'
    have hcl := abs_le.mp hclose
    by_contra hnot; dsimp [chunkIndex] at hnot
    have hgap : (n - lo) / (B : ℤ) + 2 ≤ (m - lo) / (B : ℤ) ∨ (m - lo) / (B : ℤ) + 2 ≤ (n - lo) / (B : ℤ) := by
      rw [abs_le] at hnot; omega
    rcases hgap with h | h <;> nlinarith [mul_le_mul_of_nonneg_left h hBz.le]
  by_cases hne : U.Nonempty
  · let j₀ := U.min' hne
    have hsub : U ⊆ Finset.Icc j₀ (j₀ + 1) := fun j hj => Finset.mem_Icc.mpr
      ⟨Finset.min'_le U j hj, by have := abs_le.mp (hpair j j₀ hj (Finset.min'_mem U hne)); omega⟩
    exact (Finset.card_le_card hsub).trans_eq (by simp [Int.card_Icc]; omega)
  · change U.card ≤ 2; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma blockLength_exp_bound {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) {x C₂ : ℝ} (hP : P.Admissible F x) (hy : 1 ≤ L x) (hC₂ : 0 < C₂)
    (hkBound : |(A.k : ℝ)| ≤ (L x) ^ C₂) (hlarge : 64 + 100 * C₂ + 600 * (J : ℝ) * F.C₀ ≤ (L x) ^ ((3 : ℝ) / 100)) :
    ((2 * ((2 * Nat.ceil ((L x) ^ ((52 : ℝ) / 100)) + 1) * A.stepBound) + 1 : ℕ) : ℝ) ≤
      Real.exp ((L x) ^ ((51 : ℝ) / 100)) := by
  let y := L x; let R := Nat.ceil (y ^ ((52 : ℝ) / 100))
  let B := 2 * ((2 * R + 1) * A.stepBound) + 1
  let H := C₂ * Real.log y + (J : ℝ) * (2 * F.C₀ * Real.log y) * (Real.log 2 + y ^ F.d)
  have hypos : 0 < y := by linarith only [hy]
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog2 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 2 := ⟨Real.log_nonneg (by norm_num), Real.log_le_self (by norm_num)⟩
  have hsup : ((P.allPrimes.sup id : ℕ) : ℝ) ≤ 2 * Real.exp (y ^ F.d) := by
    have hpu (p : ℕ) (hp : p ∈ P.allPrimes) : (p : ℝ) ≤ Real.exp (y ^ F.d) := by
      rcases Finset.mem_biUnion.mp hp with ⟨g, _, hpg⟩
      have hpr := hP.2.2.2.2.2 g p hpg
      cases hb : P.big g <;> simp [hb] at hpr
      · exact hpr.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hy (F.bc.trans F.cd).le))
      · exact hpr.2
    have hs : P.allPrimes.sup id ≤ Nat.ceil (Real.exp (y ^ F.d)) :=
      Finset.sup_le_iff.mpr fun p hp => by exact_mod_cast (hpu p hp).trans (Nat.le_ceil _)
    have h1 : ((P.allPrimes.sup id : ℕ) : ℝ) ≤ Nat.ceil (Real.exp (y ^ F.d)) := by exact_mod_cast hs
    have h2 : (Nat.ceil (Real.exp (y ^ F.d)) : ℝ) < Real.exp (y ^ F.d) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : 1 ≤ Real.exp (y ^ F.d) := Real.one_le_exp (by positivity)
    linarith only [h1, h2, h3]
  have hcnt : (P.count : ℝ) ≤ 2 * F.C₀ * Real.log y := by
    have hc : P.smallGroups.card + P.bigGroups.card = P.count := by
      simpa [PrimeGroups.smallGroups, PrimeGroups.bigGroups] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P.Group)) (p := fun g => P.big g = false)
    have hR : (P.smallGroups.card : ℝ) + P.bigGroups.card = P.count := by exact_mod_cast hc
    linarith only [hR, show (P.smallGroups.card : ℝ) ≤ F.C₀ * Real.log y from hP.2.1,
      show (P.bigGroups.card : ℝ) ≤ F.C₀ * Real.log y from hP.2.2.2.1]
  have hstep : (A.stepBound : ℝ) ≤ Real.exp H := by
    have hnat : (A.k.natAbs : ℝ) = |(A.k : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hQpos : 0 < 2 * Real.exp (y ^ F.d) := by positivity
    have hpow : (2 * Real.exp (y ^ F.d)) ^ (J * P.count) = Real.exp (((J * P.count : ℕ) : ℝ) * (Real.log 2 + y ^ F.d)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQpos, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]; congr 1; ring
    have hexp : (((J * P.count : ℕ) : ℝ) * (Real.log 2 + y ^ F.d)) ≤ (J : ℝ) * (2 * F.C₀ * Real.log y) * (Real.log 2 + y ^ F.d) := by
      push_cast; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcnt (by positivity)) (by positivity)
    have h1 : (A.stepBound : ℝ) ≤ y ^ C₂ * (2 * Real.exp (y ^ F.d)) ^ (J * P.count) := by
      simp only [Model.stepBound, Nat.cast_mul, Nat.cast_pow, hnat]
      exact mul_le_mul hkBound (pow_le_pow_left₀ (by positivity) hsup _) (by positivity) (by positivity)
    rw [show y ^ C₂ = Real.exp (C₂ * Real.log y) by rw [Real.rpow_def_of_pos hypos, mul_comm], hpow] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)
  have hy52 : 1 ≤ y ^ ((52 : ℝ) / 100) := by simpa using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (0 : ℝ) ≤ 52 / 100)
  have hy48 : 1 ≤ y ^ ((48 : ℝ) / 100) := by simpa using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (0 : ℝ) ≤ 48 / 100)
  have hlog01 : Real.log y ≤ 100 * y ^ ((1 : ℝ) / 100) := by
    have := Real.log_le_rpow_div hypos.le (by norm_num : (0 : ℝ) < 1 / 100); linarith only [this]
  have hlogy48 : Real.log y ≤ 100 * y ^ ((48 : ℝ) / 100) :=
    hlog01.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)) (by norm_num))
  have hlogD : Real.log y * y ^ F.d ≤ 100 * y ^ ((48 : ℝ) / 100) := by
    have h1 := mul_le_mul hlog01 (Real.rpow_le_rpow_of_exponent_le hy F.d_lt.le) (by positivity) (by positivity)
    exact h1.trans_eq (by rw [mul_assoc, ← Real.rpow_add hypos]; norm_num)
  have hHle : H ≤ (100 * C₂ + 600 * (J : ℝ) * F.C₀) * y ^ ((48 : ℝ) / 100) := by
    have hlp : Real.log y * (Real.log 2 + y ^ F.d) ≤ 300 * y ^ ((48 : ℝ) / 100) := by
      have := mul_le_mul_of_nonneg_left hlog2.2 hlog0; nlinarith only [this, hlogy48, hlogD]
    have h1 := mul_le_mul_of_nonneg_left hlogy48 hC₂.le
    have h2 := mul_le_mul_of_nonneg_left hlp (show 0 ≤ (J : ℝ) * (2 * F.C₀) by positivity [F.C₀_pos])
    dsimp [H]; nlinarith only [h1, h2]
  have hRlen : 2 * (R : ℝ) + 1 ≤ 5 * y ^ ((52 : ℝ) / 100) := by
    have : (R : ℝ) < y ^ ((52 : ℝ) / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [this, hy52]
  have hBle : (B : ℝ) ≤ 2 * (10 * y ^ ((52 : ℝ) / 100) * Real.exp H) := by
    have hH0 : 0 ≤ H := by dsimp [H]; positivity [hC₂, F.C₀_pos, hlog0, hlog2.1]
    have h1 : 1 ≤ 10 * y ^ ((52 : ℝ) / 100) * Real.exp H := by nlinarith only [hy52, Real.one_le_exp hH0]
    have h2 := mul_le_mul hRlen hstep (by positivity) (by positivity)
    dsimp [B]; push_cast; linarith only [h1, h2]
  have hlogB : Real.log (B : ℝ) ≤ y ^ ((51 : ℝ) / 100) := by
    have h1 : Real.log (B : ℝ) ≤ Real.log 2 + Real.log 10 + ((52 : ℝ) / 100) * Real.log y + H := by
      refine (Real.log_le_log (by positivity) hBle).trans_eq ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_mul (by norm_num) (by positivity), Real.log_rpow hypos, Real.log_exp]; ring
    have h2 : Real.log (B : ℝ) ≤ (64 + 100 * C₂ + 600 * (J : ℝ) * F.C₀) * y ^ ((48 : ℝ) / 100) := by
      have h10 : Real.log 10 ≤ 10 := Real.log_le_self (by norm_num)
      nlinarith only [h1, hlog2.2, h10, hlogy48, hHle, hy48]
    exact h2.trans ((mul_le_mul_of_nonneg_right hlarge (by positivity)).trans_eq (by rw [← Real.rpow_add hypos]; norm_num))
  exact (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp (by simpa [B, R, y] using hlogB)

private lemma packet_scalar_cleanup (E C₃ Cf X y : ℝ) (R B : ℕ) (t s r : ℝ)
    (hy : 1 ≤ y) (hX : 1 ≤ X) (hR : 2 ≤ R) (hRlow : y ^ ((52 : ℝ) / 100) ≤ (R : ℝ))
    (hB : (B : ℝ) ≤ Real.exp (y ^ ((51 : ℝ) / 100))) (ht : t ≤ X * y ^ (2 * C₃))
    (hs0 : 0 ≤ s) (hs : s ≤ X * y ^ (2 * C₃)) (hr0 : 0 ≤ r) (hr : r ≤ 2 * X * y ^ (-2 * (E + 1) * (R : ℝ))) :
    Real.sqrt (2 * t * s ^ (1 - (R : ℝ)⁻¹) * ((B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) * r) ^ (R : ℝ)⁻¹) ≤
      Real.exp (10 + |Cf| + 2 * |C₃|) * X * y ^ (-E + 2 * C₃) := by
  let α : ℝ := 1 - (R : ℝ)⁻¹; let β : ℝ := (R : ℝ)⁻¹
  let U : ℝ := X * y ^ (2 * C₃)
  let V : ℝ := Real.exp (y ^ ((51 : ℝ) / 100)) * Real.exp (2 * Cf * Real.sqrt y) * (2 * X * y ^ (-2 * (E + 1) * (R : ℝ)))
  have hypos : 0 < y := by linarith only [hy]
  have hXpos : 0 < X := by linarith only [hX]
  have hRpos : 0 < (R : ℝ) := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := (inv_le_one₀ hRpos).2 (by exact_mod_cast (by omega : 1 ≤ R))
  have hα0 : 0 ≤ α := by dsimp [α]; linarith only [hβ1]
  have hβR : β * (R : ℝ) = 1 := inv_mul_cancel₀ hRpos.ne'
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hβsqrt : β * Real.sqrt y ≤ 1 := by
    have hsr : Real.sqrt y ≤ (R : ℝ) := by rw [Real.sqrt_eq_rpow]; exact (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)).trans hRlow
    exact (mul_le_mul_of_nonneg_left hsr hβ0).trans_eq hβR
  have hβpow : β * y ^ ((51 : ℝ) / 100) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hy (by norm_num)).trans hRlow) hβ0).trans_eq hβR
  have hβlog : β * Real.log y ≤ 2 := by
    have h1 := Real.log_le_rpow_div hypos.le (by norm_num : (0 : ℝ) < 52 / 100)
    have h2 : Real.log y ≤ 2 * (R : ℝ) := by linarith only [h1, hRlow, Real.rpow_nonneg hypos.le ((52 : ℝ) / 100)]
    exact (mul_le_mul_of_nonneg_left h2 hβ0).trans_eq (by rw [← mul_assoc, mul_comm β, mul_assoc, hβR, mul_one])
  have hWleV : (B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) * r ≤ V :=
    mul_le_mul (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le) hr hr0 (by positivity)
  have hRad : 2 * t * s ^ α * ((B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) * r) ^ β ≤ 2 * U * U ^ α * V ^ β :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) (Real.rpow_le_rpow hs0 hs hα0)
      (Real.rpow_nonneg hs0 _) (by positivity)) (Real.rpow_le_rpow (by positivity) hWleV hβ0) (by positivity) (by positivity)
  have hlogUpper : Real.log (2 * U * U ^ α * V ^ β) =
      2 * Real.log X + (4 * C₃ - 2 * C₃ * β - 2 * (E + 1)) * Real.log y +
      (1 + β) * Real.log 2 + β * y ^ ((51 : ℝ) / 100) + 2 * Cf * (β * Real.sqrt y) := by
    have hUpos : 0 < U := by positivity
    have hVpos : 0 < V := by positivity
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hUpos.ne', Real.log_rpow hUpos, Real.log_rpow hVpos]
    rw [show Real.log U = Real.log X + 2 * C₃ * Real.log y by
        dsimp [U]; rw [Real.log_mul hXpos.ne' (by positivity), Real.log_rpow hypos],
      show Real.log V = y ^ ((51 : ℝ) / 100) + 2 * Cf * Real.sqrt y + Real.log 2 + Real.log X + (-2 * (E + 1) * (R : ℝ)) * Real.log y by
        dsimp [V]; rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hXpos.ne',
          Real.log_exp, Real.log_exp, Real.log_rpow hypos]; ring]
    have hcancel : β * ((-2 * (E + 1) * (R : ℝ)) * Real.log y) = -2 * (E + 1) * Real.log y := by
      rw [show β * ((-2 * (E + 1) * (R : ℝ)) * Real.log y) = -2 * (E + 1) * (β * (R : ℝ)) * Real.log y by ring, hβR]; ring
    dsimp [α]; linarith only [hcancel]
  have hlogTgt : Real.log ((Real.exp (10 + |Cf| + 2 * |C₃|) * X * y ^ (-E + 2 * C₃)) ^ 2) =
      2 * ((10 + |Cf| + 2 * |C₃|) + Real.log X + (-E + 2 * C₃) * Real.log y) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_ne_zero _) hXpos.ne',
      Real.log_exp, Real.log_rpow hypos]; ring
  have hlogLe : Real.log (2 * U * U ^ α * V ^ β) ≤ Real.log ((Real.exp (10 + |Cf| + 2 * |C₃|) * X * y ^ (-E + 2 * C₃)) ^ 2) := by
    rw [hlogUpper, hlogTgt]
    have hCf : 2 * Cf * (β * Real.sqrt y) ≤ 2 * |Cf| :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self Cf) (by norm_num)) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hβsqrt (by positivity)).trans_eq (mul_one _))
    have hC3 : -2 * C₃ * β * Real.log y ≤ 4 * |C₃| := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_abs C₃) (by norm_num : (0 : ℝ) ≤ 2)) (mul_nonneg hβ0 hlog0)
      have h2 := mul_le_mul_of_nonneg_left hβlog (by positivity : 0 ≤ 2 * |C₃|)
      linarith only [h1, h2]
    have hl2 : (1 + β) * Real.log 2 ≤ 4 := by
      have h2a := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); have h2b := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [hβ1, h2a, h2b]
    have hexpEq : (4 * C₃ - 2 * C₃ * β - 2 * (E + 1)) * Real.log y =
        4 * C₃ * Real.log y + (-2 * C₃ * β * Real.log y) - 2 * E * Real.log y - 2 * Real.log y := by ring
    have htgtEq : 2 * ((10 + |Cf| + 2 * |C₃|) + Real.log X + (-E + 2 * C₃) * Real.log y) =
        20 + 2 * |Cf| + 4 * |C₃| + 2 * Real.log X - 2 * E * Real.log y + 4 * C₃ * Real.log y := by ring
    linarith only [hβpow, hCf, hC3, hl2, hlog0, hexpEq, htgtEq]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hRad.trans ((Real.log_le_log_iff (by positivity) (by positivity)).mp hlogLe)⟩

private lemma sum_three_factors_le {ι : Type*} (s : Finset ι) (b u d : ι → ℝ) (R : ℕ) (hR : 2 ≤ R)
    (_hb : ∀ i, 0 ≤ b i) (hu : ∀ i, 0 ≤ u i) (hd : ∀ i, 0 ≤ d i) :
    (∑ i ∈ s, b i * Real.sqrt (u i ^ (1 - (R : ℝ)⁻¹)) * Real.sqrt (d i ^ (R : ℝ)⁻¹)) ≤
      Real.sqrt ((∑ i ∈ s, b i ^ 2) * (∑ i ∈ s, u i) ^ (1 - (R : ℝ)⁻¹) * (∑ i ∈ s, d i) ^ (R : ℝ)⁻¹) := by
  let α : ℝ := 1 - (R : ℝ)⁻¹; let β : ℝ := (R : ℝ)⁻¹
  have hα : 0 < α := by have : (R : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).2 (by exact_mod_cast (by omega : 1 < R)); dsimp [α]; linarith
  have hβ : 0 < β := by positivity
  let q i := Real.sqrt (u i ^ α) * Real.sqrt (d i ^ β)
  have hq2 i : q i ^ 2 = u i ^ α * d i ^ β := by
    rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg (hu i) _), Real.sq_sqrt (Real.rpow_nonneg (hd i) _)]
  have hH := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg s (f := fun i => u i ^ α) (g := fun i => d i ^ β)
    (p := α⁻¹) (q := β⁻¹) (r := 1) ⟨by simp [α, β], inv_pos.mpr hα, inv_pos.mpr hβ⟩
    (fun i _ => Real.rpow_nonneg (hu i) _) (fun i _ => Real.rpow_nonneg (hd i) _)
  simp_rw [Real.rpow_rpow_inv (hu _) hα.ne', Real.rpow_rpow_inv (hd _) hβ.ne', Real.rpow_one, div_inv_eq_mul, one_mul] at hH
  have hCS := (Finset.sum_mul_sq_le_sq_mul_sq s b q).trans
    (mul_le_mul_of_nonneg_left (by simpa [hq2] using hH) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simpa [q, α, β, mul_assoc] using Real.le_sqrt_of_sq_le hCS

/-! ### Main pairing-from-moment theorem -/

theorem PairingFromMomentTask_proof : PairingFromMomentTask := by
  intro _ htrans F E hE
  obtain ⟨Eid, hEid, htransF⟩ := htrans F (E + 1) (by linarith)
  refine ⟨Eid, hEid, fun m C₁ => ?_⟩
  obtain ⟨J₀, htransJ⟩ := htransF m C₁
  refine ⟨J₀, fun J hJ γ C₂ C₃ Cf hγ hC₂ => ⟨Real.exp (10 + |Cf| + 2 * |C₃|), by positivity, ?_⟩⟩
  let Cblock : ℝ := 64 + 100 * C₂ + 600 * (J : ℝ) * F.C₀
  filter_upwards [htransJ J hJ γ C₂ hγ hC₂, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).eventually_ge_atTop Cblock),
    eventually_gt_atTop (1 : ℝ)] with x hMoment hy hCblock hx
  intro P A X t f g hP hmass hk hkBound hNorm hXlo hXhi hf hSourceNorm hTargetNorm
  let y := L x; let R := Nat.ceil (y ^ ((52 : ℝ) / 100))
  let B := 2 * ((2 * R + 1) * A.stepBound) + 1; let D := dyad X
  change 1 ≤ y at hy; change Cblock ≤ y ^ ((3 : ℝ) / 100) at hCblock
  have hypos : 0 < y := by linarith only [hy]
  have hRlow : y ^ ((52 : ℝ) / 100) ≤ (R : ℝ) := Nat.le_ceil _
  have hR2 : 2 ≤ R := by
    have h64 : 64 ≤ y ^ ((3 : ℝ) / 100) := le_trans (by dsimp [Cblock]; nlinarith only [hC₂, F.C₀_pos]) hCblock
    have h52 : 1 < y ^ ((52 : ℝ) / 100) := by linarith only [h64, Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (3 : ℝ) / 100 ≤ 52 / 100)]
    exact Nat.add_one_le_ceil_iff.mpr (by exact_mod_cast h52)
  have hBpos : 0 < B := by dsimp [B]; omega
  have hBM : 2 * ((2 * (R : ℤ) + 1) * (A.stepBound : ℤ)) < (B : ℤ) := by dsimp [B]; omega
  have hX : 1 ≤ X := (Real.one_lt_rpow hx hγ).le.trans hXlo
  have hDcard : 0 < (D.card : ℝ) ∧ (D.card : ℝ) ≤ 2 * X := by
    have hcard : (D.card : ℝ) = (⌈2 * X⌉ : ℝ) - ⌈X⌉ := by exact_mod_cast Int.card_Ico_of_le (⌈X⌉ : ℤ) ⌈2 * X⌉ (Int.ceil_mono (by linarith only [hX]))
    have h1 : X ≤ (⌈X⌉ : ℝ) := Int.le_ceil X; have h2 : (⌈X⌉ : ℝ) < X + 1 := Int.ceil_lt_add_one X
    have h3 : (⌈2 * X⌉ : ℝ) < 2 * X + 1 := Int.ceil_lt_add_one (2 * X)
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨⌈X⌉, Finset.mem_Ico.mpr ⟨le_rfl, Int.lt_ceil.mpr (by linarith only [h2, hX])⟩⟩
    exact ⟨by exact_mod_cast hpos, by linarith only [hcard, h1, h3, hX]⟩
  have hroot0 : 0 ≤ ∑ n ∈ D, A.rootMoment R n := Finset.sum_nonneg fun n _ => rootMoment_nonneg A hP n R (by omega)
  have hrootSum : ∑ n ∈ D, A.rootMoment R n ≤ 2 * X * y ^ (-2 * (E + 1) * (R : ℝ)) := by
    have hR' : R = Nat.ceil (L x ^ (0.52 : ℝ)) := by dsimp [R, y]; congr 1; norm_num
    have hM : (∑ n ∈ D, A.rootMoment R n) / (D.card : ℝ) ≤ y ^ (-(E + 1) * (2 * (R : ℝ))) := by
      have h0 := hMoment P A hP hmass hk hkBound hNorm X hXlo hXhi
      rw [← hR'] at h0; exact h0
    exact ((div_le_iff₀ hDcard.1).mp hM).trans ((mul_le_mul_of_nonneg_left hDcard.2 (by positivity)).trans_eq
      (by rw [mul_comm]; congr 2; ring))
  -- Chunk decomposition of A.pairing
  let q := chunkIndex ⌈X⌉ B; let chunks := D.image q; let I j := D.filter (fun n => q n = j)
  let Tgt j := neighborUnion A (twoReach A (blockStates A (I j)) R)
  let b j := Real.sqrt (∑ z ∈ (Tgt j).filter (· ∈ t), A.stateMass z * ‖g z‖ ^ 2)
  let u j := ∑ n ∈ I j, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2
  let r j := ∑ n ∈ I j, A.rootMoment R n
  let c j := ∑ n ∈ I j, ‖f n‖ ^ 2
  have hsplit (F' : ℤ → ℝ) : (∑ j ∈ chunks, ∑ n ∈ I j, F' n) = ∑ n ∈ D, F' n :=
    Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem q hn) F'
  have hsplitC (F' : ℤ → ℂ) : (∑ j ∈ chunks, ∑ n ∈ I j, F' n) = ∑ n ∈ D, F' n :=
    Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem q hn) F'
  have hb0 (j : ℤ) : 0 ≤ b j := Real.sqrt_nonneg _
  have hu0 (j : ℤ) : 0 ≤ u j := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ => mul_nonneg (stateMass_nonneg A hP _) (sq_nonneg _)
  have hr0 (j : ℤ) : 0 ≤ r j := Finset.sum_nonneg fun n _ => rootMoment_nonneg A hP n R (by omega)
  have hd0 (j : ℤ) : 0 ≤ r j * c j := mul_nonneg (hr0 j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbsq : (∑ j ∈ chunks, b j ^ 2) ≤ 2 * ∑ z ∈ t, A.stateMass z * ‖g z‖ ^ 2 := by
    have h1 : (∑ j ∈ chunks, b j ^ 2) = ∑ j ∈ chunks, ∑ z ∈ t, if z ∈ Tgt j then A.stateMass z * ‖g z‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ => by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun z _ => mul_nonneg (stateMass_nonneg A hP z) (sq_nonneg _)),
          show (Tgt j).filter (· ∈ t) = t.filter (· ∈ Tgt j) by ext z; simp [and_comm], Finset.sum_filter]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast model_chunk_target_overlap A D ⌈X⌉ hBpos R hBM z)
      (mul_nonneg (stateMass_nonneg A hP z) (sq_nonneg _))
  have hdSum : (∑ j ∈ chunks, r j * c j) ≤ (B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) * ∑ n ∈ D, A.rootMoment R n := by
    have hcB (j : ℤ) : c j ≤ (B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) :=
      (Finset.sum_le_sum fun n hn => ((sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).2 (hf n (Finset.mem_filter.mp hn).1)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; dsimp [y]; ring)).trans
        ((by simp [Finset.sum_const] : (∑ _ ∈ I j, Real.exp (2 * Cf * Real.sqrt y)) = (I j).card * Real.exp (2 * Cf * Real.sqrt y)).le.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast chunk_fiber_card_le hBpos ⌈X⌉ D j) (Real.exp_pos _).le))
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcB j) (hr0 j)).trans_eq ?_
    rw [← Finset.sum_mul, hsplit (A.rootMoment R), mul_comm]
  have hPair : ‖A.pairing X t f g‖ ≤ Real.sqrt ((2 * ∑ z ∈ t, A.stateMass z * ‖g z‖ ^ 2) *
      (∑ n ∈ D, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2) ^ (1 - (R : ℝ)⁻¹) *
      ((B : ℝ) * Real.exp (2 * Cf * Real.sqrt y) * ∑ n ∈ D, A.rootMoment R n) ^ (R : ℝ)⁻¹) := by
    change ‖∑ n ∈ D, ∑ a : A.Labels, ∑ z ∈ t, (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) z * g z‖ ≤ _
    rw [← hsplitC]
    refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => block_pairing_factored A hP (I j) t f g R (by omega)).trans
      (sum_three_factors_le chunks b u (fun j => r j * c j) R hR2 hb0 hu0 hd0))).trans (Real.sqrt_le_sqrt ?_)
    rw [hsplit (fun n => ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2)]
    have huTot0 : 0 ≤ ∑ n ∈ D, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ => mul_nonneg (stateMass_nonneg A hP _) (sq_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hbsq (Real.rpow_nonneg huTot0 _))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hd0 j) hdSum (by positivity))
      (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => hd0 j) _)
      (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => mul_nonneg (stateMass_nonneg A hP z) (sq_nonneg _)))
        (Real.rpow_nonneg huTot0 _))
  have hsqBound {S' : Finset A.State} {w : A.State → ℂ} (hnorm : A.normOn S' w ≤ Real.sqrt X * y ^ C₃) :
      (∑ z ∈ S', A.stateMass z * ‖w z‖ ^ 2) ≤ X * y ^ (2 * C₃) := by
    have h0 : 0 ≤ ∑ z ∈ S', A.stateMass z * ‖w z‖ ^ 2 := Finset.sum_nonneg fun z _ => mul_nonneg (stateMass_nonneg A hP z) (sq_nonneg _)
    have h1 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 hnorm
    rw [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hypos.le,
      show C₃ * (2 : ℕ) = 2 * C₃ by push_cast; ring] at h1
    exact h1
  have hSsq : (∑ n ∈ D, ∑ a : A.Labels, A.stateMass (n, a) * ‖f n‖ ^ 2) ≤ X * y ^ (2 * C₃) := by
    simpa [Finset.sum_product] using hsqBound (S' := D.product Finset.univ) (w := fun z => f z.1) hSourceNorm
  have hTsq : (∑ z ∈ t, A.stateMass z * ‖g z‖ ^ 2) ≤ X * y ^ (2 * C₃) := hsqBound hTargetNorm
  exact hPair.trans (packet_scalar_cleanup E C₃ Cf X y R B _ _ _ hy hX hR2 hRlow
    (blockLength_exp_bound A hP hy hC₂ hkBound hCblock) hTsq
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (stateMass_nonneg A hP _) (sq_nonneg _))
    hSsq hroot0 hrootSum)

end Erdos821.S2Core
