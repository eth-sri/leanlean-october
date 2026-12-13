module

public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Character.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Rev
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic

public section

@[expose] section

namespace OAI.MatrixMultiplication.AuxiliarySeparation

noncomputable section

open Matrix Polynomial Module Algebra Filter Real Finset
open scoped BigOperators Classical Topology

private def cycProj (L : ℕ) : AdjoinRoot (cyclotomic L ℤ) →ₗ[ℤ] ℤ :=
  (lcoeff ℤ 0).comp (AdjoinRoot.modByMonicHom (cyclotomic.monic L ℤ))

private lemma cycProj_algebraMap {L : ℕ} (hL : 0 < L) (r : ℤ) :
    cycProj L (algebraMap ℤ (AdjoinRoot (cyclotomic L ℤ)) r) = r := by
  have hf := cyclotomic.monic L ℤ
  have hdeg : (C r).degree < (cyclotomic L ℤ).degree := degree_C_le.trans_lt <|
    natDegree_pos_iff_degree_pos.mp (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr hL)
  change (AdjoinRoot.modByMonicHom hf (AdjoinRoot.mk _ (C r))).coeff 0 = r
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr hdeg, coeff_C_zero]

private lemma cyclotomic_fourier {L : ℕ} (hL : 0 < L) {e : ℕ} (he1 : 0 < e) (he2 : e < 2 * L) :
    (∑ r : Fin L, (AdjoinRoot.root (cyclotomic L ℤ) ^ e) ^ r.1) =
      if e = L then (L : AdjoinRoot (cyclotomic L ℤ)) else 0 := by
  have : NeZero L := ⟨by omega⟩
  have hdeg : 0 < (cyclotomic L ℤ).natDegree := by rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr hL
  have : IsDomain (AdjoinRoot (cyclotomic L ℤ)) := AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hL).prime
  have : CharZero (AdjoinRoot (cyclotomic L ℤ)) := charZero_of_injective_algebraMap (R := ℤ)
    (AdjoinRoot.of.injective_of_monic_of_degree_pos (cyclotomic.monic L ℤ) (natDegree_pos_iff_degree_pos.mp hdeg))
  have hζ : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic L ℤ)) L := (isRoot_cyclotomic_iff_charZero hL).mp <| by
    rw [← map_cyclotomic_int L (AdjoinRoot (cyclotomic L ℤ))]; exact AdjoinRoot.isRoot_root _
  by_cases h : e = L
  · simp [h, hζ.pow_eq_one]
  · have hne : AdjoinRoot.root (cyclotomic L ℤ) ^ e ≠ 1 := fun h1 => h <| by
      obtain ⟨k, rfl⟩ := (hζ.pow_eq_one_iff_dvd e).mp h1; simp [show k = 1 by nlinarith]
    simp only [h, ↓reduceIte]; rw [Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp (by rw [mul_neg_geom_sum, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self])).resolve_left
      (sub_ne_zero.mpr hne.symm)

private lemma project_mul_mul {R E ι : Type*} [CommRing R] [CommRing E] [Algebra R E] [Fintype ι]
    (b : Module.Basis ι R E) (pr : E →ₗ[R] R) (v w t : E) :
    pr (v * w * t) = ∑ i, ∑ j, b.repr v i * b.repr w j * pr (b i * b j * t) := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [sum_mul, mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private lemma restrict_directSum {R X Y Z U V W ι : Type*} [CommSemiring R]
    [Fintype U] [Fintype V] [Fintype W] [Fintype ι] [DecidableEq ι]
    (T : ι → Tensor R U V W) (A : ι → X → U → R) (B : ι → Y → V → R) (C : ι → Z → W → R) :
    Tensor.restrict (fun x q => A q.1 x q.2) (fun y q => B q.1 y q.2) (fun z q => C q.1 z q.2)
      (Tensor.directSum T) = fun x y z => ∑ i, Tensor.restrict (A i) (B i) (C i) (T i) x y z := by
  funext x y z; simp [Tensor.restrict, Tensor.directSum, Fintype.sum_prod_type, ite_and]

private lemma sum_comm_three {R U V W ι : Type*} [AddCommMonoid R]
    [Fintype U] [Fintype V] [Fintype W] [Fintype ι] (f : ι → U → V → W → R) :
    (∑ u, ∑ v, ∑ w, ∑ i, f i u v w) = ∑ i, ∑ u, ∑ v, ∑ w, f i u v w := by
  simp_rw [sum_comm (s := univ (α := W)), sum_comm (s := univ (α := V)), sum_comm (s := univ (α := U))]

private lemma lin_prod_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a * n + 1) * (b * n + 1) ≤ (a + 1) * (b + 1) * ((n : ℝ) + 1) ^ (2 : ℝ) := by
  rw [show ((n : ℝ) + 1) ^ (2 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) by norm_cast; ring]
  nlinarith [mul_le_mul (show a * n + 1 ≤ (a + 1) * ((n : ℝ) + 1) by nlinarith)
    (show b * n + 1 ≤ (b + 1) * ((n : ℝ) + 1) by nlinarith) (by positivity) (by positivity)]

private def shiftedCoeff {R : Type*} [CommSemiring R] (p : R[X]) (h shift : ℕ) : R :=
  if shift ≤ h then p.coeff (h - shift) else 0

private structure PolynomialRestrictionDegeneration {F X Y Z X' Y' Z' : Type*} [CommRing F]
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor F X Y Z) (U : Tensor F X' Y' Z') (k Lx Ly : ℕ) where
  leftMap : X' → X → F[X]
  middleMap : Y' → Y → F[X]
  rightMap : Z' → Z → F[X]
  left_degree : ∀ x' x, (leftMap x' x).natDegree ≤ Lx
  middle_degree : ∀ y' y, (middleMap y' y).natDegree ≤ Ly
  vanishes : ∀ x' y' z' j, j < k →
    (Tensor.restrict leftMap middleMap rightMap (fun x y z => C (T x y z)) x' y' z').coeff j = 0
  leading : ∀ x' y' z',
    (Tensor.restrict leftMap middleMap rightMap (fun x y z => C (T x y z)) x' y' z').coeff k = U x' y' z'

namespace PolynomialRestrictionDegeneration

variable {R X Y Z X' Y' Z' : Type*} [CommRing R] [Fintype X] [Fintype Y] [Fintype Z]
variable {T : Tensor R X Y Z} {U : Tensor R X' Y' Z'} {k Lx Ly : ℕ}

private lemma degree_prod_le {R A B : Type*} [CommRing R] {n : ℕ}
    (f : A → B → R[X]) (d : ℕ) (hf : ∀ a b, (f a b).natDegree ≤ d) (a : Fin n → A) (b : Fin n → B) :
    (∏ i, f (a i) (b i)).natDegree ≤ d * n :=
  (natDegree_prod_le _ _).trans <| (sum_le_sum fun i _ => hf _ _).trans (by simp [mul_comm])

private def power (L : PolynomialRestrictionDegeneration T U k Lx Ly) (n : ℕ) :
    PolynomialRestrictionDegeneration (Tensor.power T n) (Tensor.power U n) (k * n) (Lx * n) (Ly * n) := by
  let base := Tensor.restrict L.leftMap L.middleMap L.rightMap (fun x y z => C (T x y z))
  let N : Tensor R[X] X' Y' Z' := fun x y z => Classical.choose (X_pow_dvd_iff.mpr (L.vanishes x y z))
  have hN (x y z) : base x y z = Polynomial.X ^ k * N x y z := Classical.choose_spec (X_pow_dvd_iff.mpr (L.vanishes x y z))
  have hN0 (x y z) : (N x y z).coeff 0 = U x y z := by
    have h := L.leading x y z; change (base x y z).coeff k = _ at h
    rw [hN] at h; simpa [coeff_X_pow_mul'] using h
  have hbase : Tensor.restrict (fun x u => ∏ i : Fin n, L.leftMap (x i) (u i))
      (fun y v => ∏ i : Fin n, L.middleMap (y i) (v i)) (fun z w => ∏ i : Fin n, L.rightMap (z i) (w i))
      (fun u v w => C (Tensor.power T n u v w)) = Tensor.power base n := by
    funext x y z; simp only [Tensor.restrict, Tensor.power, base, map_prod, Fintype.prod_sum, prod_mul_distrib]
  have hprod (x y z) : Tensor.power base n x y z = Polynomial.X ^ (k * n) * Tensor.power N n x y z := by
    simp [Tensor.power, hN, prod_mul_distrib, ← pow_mul]
  exact ⟨fun x u => ∏ i : Fin n, L.leftMap (x i) (u i), fun y v => ∏ i : Fin n, L.middleMap (y i) (v i),
    fun z w => ∏ i : Fin n, L.rightMap (z i) (w i), degree_prod_le L.leftMap Lx L.left_degree, degree_prod_le L.middleMap Ly L.middle_degree,
    fun x y z j hj => by rw [hbase, hprod, coeff_X_pow_mul']; simp [Nat.not_le_of_lt hj],
    fun x y z => by rw [hbase, hprod, coeff_X_pow_mul']; simp [Tensor.power, coeff_zero_prod, hN0]⟩

private theorem extract (L : PolynomialRestrictionDegeneration T U k Lx Ly) :
    U = Tensor.restrict
      (fun x (q : (Fin (Lx + 1) × Fin (Ly + 1)) × X) => (L.leftMap x q.2).coeff q.1.1)
      (fun y (q : (Fin (Lx + 1) × Fin (Ly + 1)) × Y) => (L.middleMap y q.2).coeff q.1.2)
      (fun z (q : (Fin (Lx + 1) × Fin (Ly + 1)) × Z) => shiftedCoeff (L.rightMap z q.2) k (q.1.1.val + q.1.2.val))
      (Tensor.directSum (fun _ : Fin (Lx + 1) × Fin (Ly + 1) => T)) := by
  have ep (u : R[X]) {d : ℕ} (hu : u.natDegree ≤ d) : u = ∑ i : Fin (d + 1), monomial i.1 (u.coeff i) :=
    (u.as_sum_range' _ (Nat.lt_succ_of_le hu)).trans (Fin.sum_univ_eq_sum_range _ _).symm
  have hmul (p q t : R[X]) (hp : p.natDegree ≤ Lx) (hq : q.natDegree ≤ Ly) :
      (p * q * t).coeff k = ∑ i : Fin (Lx + 1), ∑ j : Fin (Ly + 1),
        p.coeff i * q.coeff j * shiftedCoeff t k (i.1 + j.1) := by
    conv_lhs => rw [ep p hp, ep q hq]
    simp only [sum_mul, mul_sum, finsetSum_coeff, monomial_mul_monomial]
    simp only [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    exact sum_comm
  rw [restrict_directSum (fun _ : Fin (Lx + 1) × Fin (Ly + 1) => T)
    (fun q x u => (L.leftMap x u).coeff q.1) (fun q y v => (L.middleMap y v).coeff q.2)
    (fun q z w => shiftedCoeff (L.rightMap z w) k (q.1.1 + q.2.1))]
  funext x y z
  rw [← L.leading x y z]; simp only [Tensor.restrict, finsetSum_coeff, coeff_mul_C]
  rw [← sum_comm_three]; refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [hmul _ _ _ (L.left_degree x _) (L.middle_degree y _), Fintype.sum_prod_type]; simp only [sum_mul]

end PolynomialRestrictionDegeneration

private theorem value_polynomialRestrictionDegeneration_le_ring (χ : Character)
    {X Y Z X' Y' Z' : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor ℤ X Y Z} {U : Tensor ℤ X' Y' Z'} {k Lx Ly : ℕ}
    (L : PolynomialRestrictionDegeneration T U k Lx Ly) :
    χ.value U ≤ χ.value T := by
  apply le_of_eventually_pow_le_rpow (C := ((Lx + 1 : ℝ) * (Ly + 1))) (α := 2) (χ.nonneg T) (by norm_num)
  refine Eventually.of_forall fun n => ?_
  rw [← χ.value_power, (L.power n).extract]
  refine (χ.monotone _ _ _ _).trans ?_
  rw [χ.map_directSum]
  simp only [χ.value_power, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (lin_prod_le_sq (Nat.cast_nonneg Lx) (Nat.cast_nonneg Ly) n) (pow_nonneg (χ.nonneg T) n)

private lemma sum_fin_castLE {R : Type*} [AddCommMonoid R] {L L' : ℕ} (h : L ≤ L') (f : Fin L' → R)
    (hf : ∀ r : Fin L', ¬ r.1 < L → f r = 0) : (∑ r : Fin L', f r) = ∑ r : Fin L, f (Fin.castLE h r) := by
  rw [← sum_subset (subset_univ (univ.image (Fin.castLE h))) fun r _ hr =>
    hf r fun hlt => hr (mem_image.mpr ⟨⟨r.1, hlt⟩, mem_univ _, Fin.ext rfl⟩),
    sum_image fun _ _ _ _ e => Fin.castLE_injective h e]

private theorem value_le_of_coprime_degeneration (χ : Character)
    {X Y Z X' Y' Z' : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor ℤ X Y Z} {U : Tensor ℤ X' Y' Z'} {k Lx Ly L₀ : ℕ} (hL₀ : 0 < L₀)
    (hdeg : ∀ L, L₀ ≤ L → L ≤ L₀ + 1 →
      PolynomialRestrictionDegeneration
        (fun x y z => algebraMap ℤ (AdjoinRoot (cyclotomic L ℤ)) (T x y z))
        (fun x y z => algebraMap ℤ (AdjoinRoot (cyclotomic L ℤ)) ((L : ℤ) * U x y z)) k Lx Ly) :
    χ.value U ≤ χ.value T := by
  let Ext (n : ℕ) := Fin (Lx * n + 1) × Fin (Ly * n + 1)
  let Tn (n : ℕ) := Tensor.directSum (fun _ : Ext n => Tensor.power T n)
  let ι (L : ℕ) := Fin (cyclotomic L ℤ).natDegree × Fin (cyclotomic L ℤ).natDegree
  have hper (L : ℕ) (hL : L₀ ≤ L) (hL' : L ≤ L₀ + 1) (n : ℕ) :
      ∃ (A : ι L → (Fin n → X') → Ext n × (Fin n → X) → ℤ)
        (C : ι L → (Fin n → Y') → Ext n × (Fin n → Y) → ℤ)
        (D : ι L → (Fin n → Z') → Ext n × (Fin n → Z) → ℤ),
        ∀ x y z, (∑ i, Tensor.restrict (A i) (C i) (D i) (Tn n) x y z) =
          (L : ℤ) ^ n * Tensor.power U n x y z := by
    let E := AdjoinRoot (cyclotomic L ℤ)
    let Deg := hdeg L hL hL'
    let Sn := fun x y z => (L : ℤ) ^ n * Tensor.power U n x y z
    let A_E x (q : Ext n × (Fin n → X)) := ((Deg.power n).leftMap x q.2).coeff q.1.1
    let B_E y (q : Ext n × (Fin n → Y)) := ((Deg.power n).middleMap y q.2).coeff q.1.2
    let C_E z (q : Ext n × (Fin n → Z)) := shiftedCoeff ((Deg.power n).rightMap z q.2) (k * n) (q.1.1.val + q.1.2.val)
    have heq : Tensor.restrict A_E B_E C_E (fun x y z => algebraMap ℤ E (Tn n x y z)) =
        fun x y z => algebraMap ℤ E (Sn x y z) := by
      have hs : (fun x y z => algebraMap ℤ E (Tn n x y z)) = Tensor.directSum (fun _ : Ext n =>
          Tensor.power (fun x y z => algebraMap ℤ E (T x y z)) n) := by
        funext x y z; simp only [Tn, Tensor.directSum, Tensor.power]; split_ifs <;> simp [map_prod]
      have ht : Tensor.power (fun x y z => algebraMap ℤ E ((L : ℤ) * U x y z)) n =
          fun x y z => algebraMap ℤ E (Sn x y z) := by
        funext x y z; simp [Tensor.power, Sn, map_mul, map_pow, map_prod, prod_mul_distrib]
      rw [hs, ← ht]; exact (Deg.power n).extract.symm
    let b := AdjoinRoot.powerBasisAux' (cyclotomic.monic L ℤ); let pr := cycProj L
    refine ⟨fun q x u => b.repr (A_E x u) q.1, fun q y v => b.repr (B_E y v) q.2,
      fun q z w => pr (b q.1 * b q.2 * C_E z w), fun x y z => ?_⟩
    have hm (v : E) (r : ℤ) : pr (v * algebraMap ℤ E r) = pr v * r := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    change _ = Sn x y z
    rw [← show pr (Tensor.restrict A_E B_E C_E (fun u v w => algebraMap ℤ E (Tn n u v w)) x y z) = Sn x y z by
      rw [heq]; exact cycProj_algebraMap (by omega) _]
    symm; simp only [Tensor.restrict, map_sum, hm]
    rw [← sum_comm_three]; refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [project_mul_mul b pr, Fintype.sum_prod_type]; simp only [sum_mul]
  set d₁ : ℝ := ((cyclotomic L₀ ℤ).natDegree : ℝ) ^ 2
  set d₂ : ℝ := ((cyclotomic (L₀ + 1) ℤ).natDegree : ℝ) ^ 2
  apply le_of_eventually_pow_le_rpow (C := (d₁ + d₂) * ((Lx + 1 : ℝ) * (Ly + 1))) (α := 2) (χ.nonneg T) (by norm_num)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨A₁, B₁, C₁, h₁⟩ := hper L₀ le_rfl (Nat.le_succ _) n
  obtain ⟨A₂, B₂, C₂, h₂⟩ := hper (L₀ + 1) (Nat.le_succ _) le_rfl n
  obtain ⟨u, v, huv⟩ := (show IsCoprime (L₀ : ℤ) (L₀ + 1) from ⟨-1, 1, by ring⟩).pow (m := n) (n := n)
  have hpatch : Tensor.restrict (fun x q => Sum.elim (fun i x w => u * A₁ i x w) (fun i x w => v * A₂ i x w) q.1 x q.2)
      (fun y q => Sum.elim B₁ B₂ q.1 y q.2) (fun z q => Sum.elim C₁ C₂ q.1 z q.2)
      (Tensor.directSum (fun _ : ι L₀ ⊕ ι (L₀ + 1) => Tn n)) = Tensor.power U n := by
    rw [restrict_directSum (fun _ : ι L₀ ⊕ ι (L₀ + 1) => Tn n)]
    funext x y z
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hsc (r : ℤ) (A : _ → _ → ℤ) (C D) :
        Tensor.restrict (fun x w => r * A x w) C D (Tn n) x y z = r * Tensor.restrict A C D (Tn n) x y z := by
      simp only [Tensor.restrict, mul_sum, mul_assoc]
    simp_rw [hsc, ← mul_sum]; rw [h₁, h₂]; push_cast; linear_combination Tensor.power U n x y z * huv
  rw [← χ.value_power, ← hpatch]
  refine (χ.monotone (Tensor.directSum (fun _ : ι L₀ ⊕ ι (L₀ + 1) => Tn n)) _ _ _).trans ?_
  simp only [Tn, Ext, ι, χ.map_directSum, χ.value_power, sum_const, card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hquad := lin_prod_le_sq (Nat.cast_nonneg Lx) (Nat.cast_nonneg Ly) n
  have := χ.nonneg T
  calc _ = (d₁ + d₂) * (((Lx : ℝ) * n + 1) * ((Ly : ℝ) * n + 1)) * χ.value T ^ n := by dsimp [d₁, d₂]; ring
    _ ≤ (d₁ + d₂) * (((Lx : ℝ) + 1) * ((Ly : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 : ℝ)) * χ.value T ^ n := by gcongr
    _ = _ := by ring

private theorem finiteSeparation_bound_int {M : ℕ} {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z] (χ : Character) (hM : 0 < M) (B : Fin M → Tensor ℤ X Y Z) :
    (∑ i, χ.value (B i)) * (M : ℝ) ^ χ.pX ≤ 6 * (M : ℝ) * χ.value (sharedFirstTensor B) := by
  let sepTarget := Tensor.directSum (fun h => Tensor.product (B h)
    (Tensor.cyclic (Tensor.cyclic (Tensor.dotPairing (Fin M)))))
  set L₀ := 3 * M
  let Tbase := Tensor.directSum (fun _ : Fin (L₀ + 1) => sharedFirstTensor B)
  have hbound : χ.value sepTarget ≤ χ.value Tbase := by
    refine value_le_of_coprime_degeneration χ (k := 2 * M ^ 2) (Lx := M ^ 2) (Ly := 2 * M ^ 2) (L₀ := L₀) (by dsimp [L₀]; omega) fun L hL hL' => ?_
    let E := AdjoinRoot (cyclotomic L ℤ)
    let ζ : E := AdjoinRoot.root (cyclotomic L ℤ)
    let ld (g : Fin M) : ℕ := g.1 ^ 2
    let md (h u : Fin M) : ℕ := M ^ 2 + h.1 * u.1 - h.1 ^ 2
    let rd (h v : Fin M) : ℕ := M ^ 2 - h.1 * v.1
    let ph (g h u v : Fin M) : ℕ := 2 * g.1 + (M + u.1 - h.1) + (L - M - v.1 - h.1)
    have hcast (g h u v : Fin M) (hp : ph g h u v = L) :
        ((ld g + md h u + rd h v : ℕ) : ℤ) = 2 * (M : ℤ) ^ 2 + ((g.1 : ℤ) - h.1) ^ 2 := by
      have hm1 : h.1 ^ 2 ≤ M ^ 2 + h.1 * u.1 := by nlinarith [h.isLt]
      have hm2 : h.1 * v.1 ≤ M ^ 2 := by nlinarith [h.isLt, v.isLt]
      have huv : (u.1 : ℤ) - v.1 = 2 * ((h.1 : ℤ) - g.1) := by
        dsimp [ph] at hp; have := g.2; have := h.2; have := u.2; have := v.2; omega
      dsimp [ld, md, rd]; push_cast [hm1, hm2]; linear_combination (h.1 : ℤ) * huv
    let lMap : (Fin M × (X × Unit)) → (Fin (L₀ + 1) × X) → Polynomial E := fun x r =>
      if r.2 = x.2.1 ∧ r.1.1 < L then monomial (ld x.1) (ζ ^ (r.1.1 * (2 * x.1.1))) else 0
    let mMap : (Fin M × (Y × Fin M)) → (Fin (L₀ + 1) × (Fin M × Y)) → Polynomial E := fun y r =>
      if r.2 = (y.1, y.2.1) then monomial (md y.1 y.2.2) (ζ ^ (r.1.1 * (M + y.2.2.1 - y.1.1))) else 0
    let rMap : (Fin M × (Z × Fin M)) → (Fin (L₀ + 1) × (Fin M × Z)) → Polynomial E := fun z r =>
      if r.2 = (z.1, z.2.1) then monomial (rd z.1 z.2.2) (ζ ^ (r.1.1 * (L - M - z.2.2.1 - z.1.1))) else 0
    have hbase (x : Fin M × (X × Unit)) (y : Fin M × (Y × Fin M)) (z : Fin M × (Z × Fin M)) :
        Tensor.restrict lMap mMap rMap (fun u v w => C (algebraMap ℤ E (Tbase u v w))) x y z =
        if y.1 = z.1 ∧ ph x.1 y.1 y.2.2 z.2.2 = L then
          monomial (ld x.1 + md y.1 y.2.2 + rd y.1 z.2.2) ((L : E) * algebraMap ℤ E (B y.1 x.2.1 y.2.1 z.2.1))
        else 0 := by
      trans (∑ r : Fin (L₀ + 1), lMap x (r, x.2.1) * mMap y (r, (y.1, y.2.1)) * rMap z (r, (z.1, z.2.1))) *
          C (algebraMap ℤ E (sharedFirstTensor B x.2.1 (y.1, y.2.1) (z.1, z.2.1)))
      · simp [Tensor.restrict, Tbase, Tensor.directSum, lMap, mMap, rMap, Fintype.sum_prod_type, apply_ite, map_zero, ite_mul, ite_and, sum_mul]
      rw [sum_fin_castLE hL' _ fun r hr => by simp [lMap, hr]]
      by_cases hyz : y.1 = z.1
      · have hterm (r : Fin L) : lMap x (Fin.castLE hL' r, x.2.1) * mMap y (Fin.castLE hL' r, (y.1, y.2.1)) * rMap z (Fin.castLE hL' r, (z.1, z.2.1)) =
            monomial (ld x.1 + md y.1 y.2.2 + rd y.1 z.2.2) ((ζ ^ ph x.1 y.1 y.2.2 z.2.2) ^ r.1) := by
          simp only [lMap, mMap, rMap, Fin.val_castLE, r.2, and_self, ↓reduceIte, hyz, monomial_mul_monomial]
          congr 1; rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; dsimp [ph]; ring
        simp_rw [hterm]
        have := x.1.2; have := y.1.2; have := y.2.2.2; have := z.2.2.2
        rw [← map_sum, cyclotomic_fourier (by omega) (by dsimp [ph]; omega) (by dsimp [ph]; omega), sharedFirstTensor]
        simp only [hyz, ↓reduceIte, true_and]
        split_ifs
        · rw [monomial_mul_C]
        · simp
      · simp [sharedFirstTensor, hyz]
    exact {
      leftMap := lMap, middleMap := mMap, rightMap := rMap
      left_degree := fun x r => by
        dsimp [lMap]; split_ifs
        · exact (natDegree_monomial_le _).trans (by dsimp [ld]; nlinarith [x.1.isLt])
        · simp
      middle_degree := fun y r => by
        dsimp [mMap]; split_ifs
        · exact (natDegree_monomial_le _).trans ((Nat.sub_le _ _).trans (by nlinarith [y.1.isLt, y.2.2.isLt]))
        · simp
      vanishes := fun x y z j hj => by
        rw [hbase]; split_ifs with h
        · refine coeff_monomial_of_ne _ fun heq => ?_
          have hc := hcast x.1 y.1 y.2.2 z.2.2 h.2; rw [← heq] at hc
          nlinarith [sq_nonneg ((x.1.1 : ℤ) - y.1.1), show (j : ℤ) < 2 * (M : ℤ) ^ 2 by exact_mod_cast hj]
        · simp
      leading := fun x y z => by
        rw [hbase]; dsimp [sepTarget, Tensor.directSum, Tensor.product, Tensor.cyclic, Tensor.dotPairing]
        split_ifs with h1 h2 h3 h2 h3
        · rw [show ld x.1 + md y.1 y.2.2 + rd y.1 z.2.2 = 2 * M ^ 2 by
            have hc := hcast x.1 y.1 y.2.2 z.2.2 h1.2; simp [h2.1] at hc ⊢; exact_mod_cast hc]; simp [h2.1]
        · simp only [mul_zero, map_zero]; refine coeff_monomial_of_ne _ fun heq => h3 ?_
          have hc := hcast x.1 y.1 y.2.2 z.2.2 h1.2; rw [← heq] at hc; push_cast at hc
          dsimp [ph] at h1; have := x.1.2; have := y.1.2; have := y.2.2.2; have := z.2.2.2
          exact Fin.ext (by have := congrArg Fin.val h2.1; omega)
        · simp only [mul_zero, map_zero]; refine coeff_monomial_of_ne _ fun heq => h2 ?_
          have hc := hcast x.1 y.1 y.2.2 z.2.2 h1.2; rw [← heq] at hc; push_cast at hc
          have hgh : (x.1.1 : ℤ) = y.1.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
          exact ⟨Fin.ext (by omega), (Fin.ext (by omega)).trans h1.1⟩
        · exfalso; exact h1 ⟨h2.1.symm.trans h2.2, by dsimp [ph]; have := y.1.2; have := z.2.2.2; grind⟩
        · simp
        · simp }
  simp only [sepTarget, Tbase, χ.map_directSum, χ.map_product, χ.value_cyclic_cyclic_dotPairing hM, ← sum_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (χ.nonneg _))
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  dsimp [L₀]; push_cast; linarith

private abbrev ExactWords {s : ℕ} (n : ℕ) (c : Fin s → ℕ) := {w : Fin n → Fin s // ∀ a, Fintype.card {i // w i = a} = c a}

private lemma exactWords_card_lower {s n : ℕ} {c : Fin s → ℕ} (hsum : ∑ a, c a = n) :
    (n : ℝ) ^ n ≤ (exp 1 * (n + 1 : ℝ)) ^ s * (Fintype.card (ExactWords n c) : ℝ) * ∏ a, (c a : ℝ) ^ c a := by
  have hcm : Fintype.card (ExactWords n c) * ∏ a, (c a).factorial = n.factorial := by
    let e : Fin n ≃ Σ a, Fin (c a) := Fintype.equivOfCardEq (by simp [hsum])
    let w₀ : ExactWords n c := ⟨Sigma.fst ∘ e, fun a => by
      dsimp only [Function.comp_apply]
      rw [Fintype.card_congr (Equiv.subtypeEquiv e (q := fun p => p.1 = a) fun _ => Iff.rfl),
        Fintype.card_congr (⟨fun ⟨⟨_, j⟩, h⟩ => h ▸ j, fun j => ⟨⟨a, j⟩, rfl⟩,
          fun ⟨⟨_, _⟩, h⟩ => by cases h; rfl, fun _ => rfl⟩ : {b : Σ a, Fin (c a) // b.1 = a} ≃ Fin (c a)), Fintype.card_fin]⟩
    let Φ : Equiv.Perm (Fin n) → ExactWords n c := fun σ =>
      ⟨w₀.1 ∘ σ, fun a => (Fintype.card_congr (Equiv.subtypeEquiv σ fun _ => Iff.rfl)).trans (w₀.2 a)⟩
    have hfib (w : ExactWords n c) : Fintype.card {σ // Φ σ = w} = ∏ a, (c a).factorial := by
      let e₁ : {σ // Φ σ = w} ≃ ∀ a, {i // w.1 i = a} ≃ {i // w₀.1 i = a} :=
        ⟨fun ⟨σ, hσ⟩ a => Equiv.subtypeEquiv σ fun i => by rw [← congrFun (congrArg Subtype.val hσ) i]; rfl,
         fun f => ⟨Equiv.ofFiberEquiv f, Subtype.ext (funext (Equiv.ofFiberEquiv_map f))⟩,
         fun ⟨_, _⟩ => Subtype.ext (Equiv.ext fun _ => rfl),
         fun _ => funext fun _ => Equiv.ext fun ⟨_, hi⟩ => by subst hi; ext; rfl⟩
      rw [Fintype.card_congr e₁, Fintype.card_pi]
      exact prod_congr rfl fun a _ => by
        rw [Fintype.card_equiv (Fintype.equivOfCardEq ((w.2 a).trans (w₀.2 a).symm))]; exact congrArg Nat.factorial (w.2 a)
    have hsum' := card_eq_sum_card_fiberwise (f := Φ) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    simp only [card_univ, Fintype.card_perm, Fintype.card_fin, ← Fintype.card_subtype, hfib, sum_const, smul_eq_mul] at hsum'
    exact hsum'.symm
  have hfac (k : ℕ) : (k.factorial : ℝ) ≤ exp 1 * (k + 1) * ((k : ℝ) / exp 1) ^ k := by
    cases k with
    | zero => simp
    | succ m =>
      have h : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
      rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one, div_le_iff₀ (by positivity), Real.sqrt_mul (by norm_num)] at h
      have h' : ((m + 1).factorial : ℝ) ≤ exp 1 * √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
        have : (0 : ℝ) < √2 := by positivity
        convert h using 1; field_simp
      exact h'.trans <| by
        have hsq : √((m + 1 : ℕ) : ℝ) ≤ (m + 1 : ℕ) + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        gcongr
  have hnat : (n.factorial : ℝ) = (Fintype.card (ExactWords n c) : ℝ) * ∏ a, ((c a).factorial : ℝ) := by
    exact_mod_cast hcm.symm
  calc (n : ℝ) ^ n ≤ exp n * ((Fintype.card (ExactWords n c) : ℝ) * ∏ a, ((c a).factorial : ℝ)) := by
        rw [← hnat]; exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
    _ ≤ exp n * ((Fintype.card (ExactWords n c) : ℝ) * ∏ a, (exp 1 * (n + 1 : ℝ) * ((c a : ℝ) / exp 1) ^ c a)) := by
        gcongr with a _
        exact (hfac (c a)).trans (by gcongr; exact_mod_cast (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq hsum)
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        simp only [div_pow, prod_div_distrib, ← exp_nat_mul, mul_one, ← exp_sum, ← Nat.cast_sum, hsum]; field_simp

private theorem sharedFirst_tag {s : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (χ : Character)
    (d : Fin s → ℕ) (hD : 0 < ∑ a, d a) (B : Fin s → Tensor ℤ X Y Z) :
    (((∑ a, d a : ℕ) : ℝ) ^ (∑ a, d a) / ∏ a, (d a : ℝ) ^ d a) ^ χ.pX * ∏ a, χ.value (B a) ^ d a ≤
      χ.value (sharedFirstTensor B) ^ (∑ a, d a) := by
  set T := sharedFirstTensor B; set v := χ.value T; set D := ∑ a, d a; set P := ∏ a, χ.value (B a) ^ d a
  have hpX : 0 ≤ χ.pX := div_nonneg (log_nonneg (χ.cyclicCharacter.cyclicCharacter.one_le_value_of_coefficient_one
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, (), by simp [Tensor.dotPairing]⟩)) (log_nonneg (by norm_num))
  set α := (s : ℝ) * χ.pX
  have hpow_pos {k : ℕ} : 0 < (k : ℝ) ^ k := by cases k with | zero => simp | succ m => exact pow_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) _
  have hdpos : 0 < ∏ a, (d a : ℝ) ^ d a := prod_pos fun _ _ => hpow_pos
  set Q := (D : ℝ) ^ D / ∏ a, (d a : ℝ) ^ d a
  have hQpos : 0 < Q := div_pos (pow_pos (Nat.cast_pos.mpr hD) D) hdpos
  apply le_of_eventually_pow_le_rpow (C := 6 * (exp 1 * D) ^ α) (α := α) (pow_nonneg (χ.nonneg T) D) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with t ht
  let c : Fin s → ℕ := fun a => t * d a; set n := t * D
  have hcSum : ∑ a, c a = n := by simp [c, n, D, ← mul_sum]
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hratio : Q ^ t = (n : ℝ) ^ n / ∏ a, (c a : ℝ) ^ c a := by
    have htne : (t : ℝ) ^ n ≠ 0 := pow_ne_zero n htR.ne'
    simp only [Q, c, n, Nat.cast_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum, D,
      div_pow, ← prod_pow, ← pow_mul, mul_comm (d _) t, mul_comm D t]
    exact (mul_div_mul_left _ _ htne).symm
  let M := Fintype.card (ExactWords n c)
  have hent : Q ^ t ≤ (exp 1 * (n + 1 : ℝ)) ^ s * M := by
    rw [hratio, div_le_iff₀ (prod_pos fun _ _ => hpow_pos)]; exact exactWords_card_lower hcSum
  have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by simp [M, h0] at hent; linarith [pow_pos hQpos t]
  have hpow_ent := rpow_le_rpow (pow_nonneg hQpos.le t) hent hpX
  rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast (exp 1 * (n + 1 : ℝ)), ← rpow_mul (by positivity)] at hpow_ent
  let e : Fin M ≃ ExactWords n c := (Fintype.equivFin _).symm
  let W : Fin M → Tensor ℤ (Fin n → X) (Fin n → Y) (Fin n → Z) := fun h x y z => ∏ i, B ((e h).1 i) (x i) (y i) (z i)
  have hval (h : Fin M) : χ.value (W h) = P ^ t := by
    dsimp only [W]
    rw [χ.value_pi (fun i => B ((e h).1 i)), ← Fintype.prod_fiberwise' (e h).1 (fun a => χ.value (B a)), ← prod_pow]
    exact prod_congr rfl fun a _ => by
      rw [prod_const, card_univ, show Fintype.card {i // (e h).1 i = a} = c a from (e h).2 a]
      dsimp [c]; rw [← pow_mul, mul_comm]
  have hpull : Tensor.pullback id (fun y : Fin M × (Fin n → Y) => fun i => ((e y.1).1 i, y.2 i))
      (fun z : Fin M × (Fin n → Z) => fun i => ((e z.1).1 i, z.2 i)) (Tensor.power T n) = sharedFirstTensor W := by
    funext x y z
    by_cases h : y.1 = z.1
    · simp [Tensor.pullback, Tensor.power, T, sharedFirstTensor, W, h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp fun heq => h (e.injective (Subtype.ext heq))
      simp only [Tensor.pullback, Tensor.power, T, sharedFirstTensor, h, ↓reduceIte, id_eq]
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  have hsrc : χ.value (sharedFirstTensor W) ≤ v ^ n := by rw [← hpull, ← χ.value_power]; exact χ.value_pullback_le _ _ _ _
  have hint : (M : ℝ) ^ χ.pX * P ^ t ≤ 6 * v ^ n := by
    have hfin := finiteSeparation_bound_int χ hM W
    simp only [hval, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hfin
    exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left hsrc (by positivity : (0 : ℝ) ≤ 6 * M)])
      (Nat.cast_pos.mpr hM)
  have htd : (exp 1 * (n + 1 : ℝ)) ^ α ≤ (exp 1 * D) ^ α * ((t : ℝ) + 1) ^ α := by
    rw [← mul_rpow (by positivity) (by positivity)]
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    exact rpow_le_rpow (by positivity) (by dsimp [n]; push_cast; nlinarith [exp_pos (1 : ℝ)]) (by positivity)
  have hPnn : 0 ≤ P := prod_nonneg fun a _ => pow_nonneg (χ.nonneg _) _
  calc (Q ^ χ.pX * P) ^ t = (Q ^ t) ^ χ.pX * P ^ t := by rw [mul_pow, rpow_pow_comm hQpos.le]
    _ ≤ ((exp 1 * (n + 1 : ℝ)) ^ α * (M : ℝ) ^ χ.pX) * P ^ t := by gcongr
    _ ≤ (exp 1 * (n + 1 : ℝ)) ^ α * (6 * v ^ n) := by rw [mul_assoc]; gcongr
    _ ≤ ((exp 1 * D) ^ α * ((t : ℝ) + 1) ^ α) * (6 * v ^ n) := by have := χ.nonneg T; gcongr
    _ = 6 * (exp 1 * D) ^ α * ((t : ℝ) + 1) ^ α * (v ^ D) ^ t := by rw [← pow_mul, mul_comm D t]; ring

private def convolution (a b : ℕ) : Tensor ℤ (Fin a) (Fin b) (Fin (a + b - 1)) :=
  fun i j k => if i.1 + j.1 = k.1 then 1 else 0

private lemma value_convolution_pos (χ : Character) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < χ.value (convolution a b) :=
  χ.value_pos_of_coefficient_one ⟨0, ha⟩ ⟨0, hb⟩ ⟨0, by omega⟩ (by simp [convolution])

private theorem scalar_profile_exponent_le_three_quarters {t : ℝ} (ht : 0 < t)
    (P : ℕ → ℕ → ℝ)
    (hpos : ∀ a b, 1 ≤ a → 1 ≤ b → 0 < P a b)
    (hsym : ∀ a b, 1 ≤ a → 1 ≤ b → P a b = P b a)
    (hbnd : ∀ b, 1 ≤ b → P 1 b = b)
    (hconc : ∀ a h, 1 ≤ a → 2 ≤ h → P a (h - 1) + P a (h + 1) ≤ 2 * P a h)
    (htrip : ∀ a h, 1 ≤ a → 1 ≤ h → 3 * P a h ≤ P a (3 * h + a - 1))
    (hrank : ∀ n, 1 ≤ n → P n n ≤ (2 * (n : ℝ)) ^ (1 / t)) :
    t ≤ 3 / 4 := by
  let g (a : ℕ) : ℝ := ⨅ n : ℕ, P a (n + 2) - P a (n + 1)
  have hanti (a : ℕ) (ha : 1 ≤ a) : Antitone (fun n => P a (n + 2) - P a (n + 1)) :=
    antitone_nat_of_succ_le fun n => by
      have hc := hconc a (n + 2) ha (by omega); rw [show n + 2 - 1 = n + 1 by omega] at hc; linarith
  have haff (a : ℕ) (ha : 1 ≤ a) (m k : ℕ) :
      P a (m + 1 + k) ≤ P a (m + 1) + (k : ℝ) * (P a (m + 2) - P a (m + 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hanti a ha (Nat.le_add_right m k)
      rw [show m + 1 + (k + 1) = m + k + 2 by omega, Nat.cast_succ]
      rw [show m + 1 + k = m + k + 1 by omega] at ih; nlinarith
  have hinc_nn (a : ℕ) (ha : 1 ≤ a) (m : ℕ) : 0 ≤ P a (m + 2) - P a (m + 1) := by
    by_contra hlt; push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (P a (m + 1) / -(P a (m + 2) - P a (m + 1)))
    linarith [(div_lt_iff₀ (neg_pos.mpr hlt)).mp hk, haff a ha m k, hpos a (m + 1 + k) ha (by omega)]
  have hgle (a m : ℕ) (ha : 1 ≤ a) : g a ≤ P a (m + 2) - P a (m + 1) :=
    ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact hinc_nn a ha n⟩ m
  have hupper (a : ℕ) (ha : 1 ≤ a) : P a a ≤ ((3 * (a : ℝ) - 1) / 2) * g a := by
    set c : ℝ := (3 * (a : ℝ) - 1) / 2
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hcpos : 0 < c := by dsimp [c]; linarith
    let s : ℕ → ℕ := Nat.rec a fun _ x => 3 * x + (a - 1)
    have hs_ge (j : ℕ) : a + j ≤ s j := by induction j with | zero => dsimp [s]; omega | succ j ih => dsimp [s] at ih ⊢; omega
    have hs_cast (j : ℕ) : (Nat.cast (s j) : ℝ) + ((a : ℝ) - 1) / 2 = (3 : ℝ) ^ j * c := by
      induction j with
      | zero => dsimp [s, c]; ring
      | succ j ih => change ((3 * s j + (a - 1) : ℕ) : ℝ) + _ = _; push_cast [Nat.cast_sub ha]; rw [pow_succ]; linarith
    have hs_val (j : ℕ) : (3 : ℝ) ^ j * P a a ≤ P a (s j) := by
      induction j with
      | zero => simp [s]
      | succ j ih =>
        have hstep := htrip a (s j) ha (by have := hs_ge j; omega)
        rw [show 3 * s j + a - 1 = s (j + 1) by change _ = 3 * s j + (a - 1); omega] at hstep
        rw [pow_succ]; nlinarith
    have hbound (n : ℕ) : P a a / c ≤ P a (n + 2) - P a (n + 1) := by
      rw [div_le_iff₀ hcpos]; by_contra hlt; push Not at hlt
      set Δ := P a (n + 2) - P a (n + 1)
      obtain ⟨N, hN⟩ := exists_nat_gt (P a (n + 1) / (P a a - Δ * c))
      let j := max N (n + 1)
      have h3j : (N : ℝ) ≤ (3 : ℝ) ^ j := by
        exact_mod_cast (le_max_left N (n + 1)).trans (Nat.lt_pow_self (by decide : 1 < 3)).le
      have ha1 := haff a ha n (s j - (n + 1))
      rw [Nat.add_sub_of_le (by have := hs_ge j; omega : n + 1 ≤ s j)] at ha1
      have hsub : ((s j - (n + 1) : ℕ) : ℝ) ≤ (3 : ℝ) ^ j * c := by
        linarith [hs_cast j, (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le (s j) (n + 1))]
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hN, hs_val j, mul_le_mul_of_nonneg_right hsub (hinc_nn a ha n)]
    rw [mul_comm]; exact (div_le_iff₀ hcpos).mp (le_ciInf hbound)
  let c (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 / 3 : ℝ)
  have hrec (n : ℕ) : c n ≤ g (n + 1) ∧ ((3 * ((n : ℝ) + 1) - 1) / 2) * c n ≤ P (n + 1) (n + 1) := by
    induction n with
    | zero =>
      have hu := hupper 1 le_rfl; rw [hbnd 1 le_rfl] at hu
      norm_num [c, hbnd 1 le_rfl] at hu ⊢; exact hu
    | succ n ih =>
      set m : ℝ := (n : ℝ) + 1; have hm : 0 < m := by positivity
      have hc3 (k : ℕ) : c k ^ 3 = (k : ℝ) + 1 := by dsimp [c]; rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
      have hmul : (3 * m) * c (n + 1) ≤ (3 * m + 1) * c n :=
        le_of_pow_le_pow_left₀ three_ne_zero (by positivity) <| by
          rw [mul_pow (3 * m), mul_pow (3 * m + 1), hc3, hc3]; push_cast; dsimp [m]; nlinarith [sq_nonneg (n : ℝ)]
      have hu := hupper (n + 2) (by omega)
      have hi : P (n + 1) (n + 1) + g (n + 1) + g (n + 2) ≤ P (n + 2) (n + 2) := by
        linarith [hgle (n + 1) n (by omega), hgle (n + 2) n (by omega), hsym (n + 1) (n + 2) (by omega) (by omega)]
      push_cast at hu ⊢
      have hgn : c (n + 1) ≤ g (n + 2) := by nlinarith
      exact ⟨hgn, by nlinarith⟩
  have hpow (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / t) * (n : ℝ) ^ (1 / t) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set N : ℝ := ((m + 1 : ℕ) : ℝ)
    calc N ^ (4 / 3 : ℝ) = N * c m := by
          dsimp [c, N]; push_cast; rw [← rpow_one_add' (by positivity) (by norm_num)]; norm_num
      _ ≤ ((3 * ((m : ℝ) + 1) - 1) / 2) * c m := mul_le_mul_of_nonneg_right (by dsimp [N]; push_cast; linarith) (by positivity)
      _ ≤ P (m + 1) (m + 1) := (hrec m).2
      _ ≤ (2 * N) ^ (1 / t) := hrank (m + 1) hn
      _ = (2 : ℝ) ^ (1 / t) * N ^ (1 / t) := mul_rpow (by norm_num) (by positivity)
  have hc := mul_le_mul_of_nonneg_right (rpow_exponent_le_of_nat_bound hpow) ht.le
  rw [div_mul_cancel₀ _ ht.ne'] at hc; linarith

private theorem value_convolution_le_int (χ : Character) {a : ℕ} (ha : 1 ≤ a) :
    χ.value (convolution a a) ≤ 2 * (a : ℝ) := by
  let h := a + a - 1
  have hle : χ.value (convolution a a) ≤ χ.value (scalarTensor (h + 1)) := by
    refine value_le_of_coprime_degeneration χ (k := 0) (Lx := 0) (Ly := 0) (L₀ := h) (by dsimp [h]; omega) fun L hL hL' => ?_
    let E := AdjoinRoot (cyclotomic L ℤ); let ζ : E := AdjoinRoot.root (cyclotomic L ℤ)
    let lMap (i : Fin a) (r : Fin (h + 1)) : E[X] := if r.1 < L then C (ζ ^ (r.1 * i.1)) else 0
    let mMap (j : Fin a) (r : Fin (h + 1)) : E[X] := C (ζ ^ (r.1 * j.1))
    let rMap (k : Fin h) (r : Fin (h + 1)) : E[X] := C (ζ ^ (r.1 * (L - k.1)))
    refine ⟨lMap, mMap, rMap, fun _ _ => by dsimp [lMap]; split_ifs <;> simp only [natDegree_C, natDegree_zero, le_rfl],
      fun _ _ => by simp only [mMap, natDegree_C, le_rfl], fun _ _ _ _ hj => by omega, fun i j k => ?_⟩
    have hres : Tensor.restrict lMap mMap rMap (fun u v w => C (algebraMap ℤ E (scalarTensor (h + 1) u v w))) i j k =
        C (∑ r : Fin L, (ζ ^ (i.1 + j.1 + (L - k.1))) ^ r.1) := by
      trans ∑ r : Fin (h + 1), lMap i r * mMap j r * rMap k r
      · simp [Tensor.restrict, scalarTensor, apply_ite, ite_and]
      rw [sum_fin_castLE hL' _ fun r hr => by simp [lMap, hr], map_sum]
      exact sum_congr rfl fun r _ => by
        simp only [lMap, mMap, rMap, Fin.val_castLE, r.2, ↓reduceIte, ← map_mul]
        congr 1; rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; ring
    rw [hres, coeff_C_zero, cyclotomic_fourier (by dsimp [h] at hL; omega) (by have := k.2; omega)
      (by have := i.2; have := j.2; have := k.2; dsimp [h] at hL; omega)]
    simp only [convolution, mul_ite, mul_one, mul_zero,
      show (i.1 + j.1 + (L - k.1) = L) ↔ i.1 + j.1 = k.1 by have := k.2; omega]
    split_ifs <;> simp
  rw [χ.value_scalarTensor, show h + 1 = 2 * a by omega] at hle; push_cast at hle; exact hle

private abbrev DetIdx (e : ℕ) := Fin (e + 2) ⊕ Fin e
private abbrev SrcIdx (e : ℕ) := Fin (e + 1) ⊕ Fin (e + 1)

private def detBranch (d e : ℕ) (n : Fin 2) : Tensor ℤ (Fin (d + 1)) (DetIdx e) (DetIdx (d + e))
  | i, .inl j, .inl k => if n = 0 ∧ i.1 + j.1 = k.1 then 1 else 0
  | i, .inr j, .inr k => if n = 1 ∧ i.1 + j.1 = k.1 then 1 else 0
  | _, _, _ => 0

private def detDiag {d a b c f : ℕ} : Tensor ℤ (Fin (d + 1)) (Fin a ⊕ Fin b) (Fin c ⊕ Fin f)
  | i, .inl j, .inl k => if i.1 + j.1 = k.1 then 1 else 0
  | i, .inr j, .inr k => if i.1 + j.1 = k.1 then 1 else 0
  | _, _, _ => 0

private def detMid (e : ℕ) : DetIdx e → SrcIdx e → ℤ[X]
  | .inl j, .inl y => if y.1 = j.1 then X else 0
  | .inl j, .inr y => if j.1 = e + 1 ∧ y.1 = e then X else 0
  | .inr j, .inl y => if y.1 = j.1 + 1 then -1 else 0
  | .inr j, .inr y => if y.1 = j.1 then 1 else 0

private def detRight (m : ℕ) : DetIdx m → SrcIdx m → ℤ[X]
  | .inl k, .inl z => if k.1 = z.1 then 1 else 0
  | .inl k, .inr z => if k.1 = z.1 + 1 then 1 else 0
  | .inr _, .inl _ => 0
  | .inr k, .inr z => if k.1 = z.1 then X else 0

private theorem convolution_concavity_tag (χ : Character)
    (a b m k : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hm : 0 < m) :
    (((m + k : ℕ) : ℝ) ^ (m + k) / ((m : ℝ) ^ m * (k : ℝ) ^ k)) ^ χ.pX *
        χ.value (convolution a (b + 1)) ^ m * χ.value (convolution a (b - 1)) ^ k ≤
      ((2 : ℝ) ^ χ.pX * χ.value (convolution a b)) ^ (m + k) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
  obtain ⟨e, rfl, he⟩ : ∃ e, b = e + 1 ∧ 0 < e := ⟨b - 1, by omega, by omega⟩
  have hdeg : PolynomialRestrictionDegeneration (detDiag (d := d) : Tensor ℤ _ (SrcIdx e) (SrcIdx (d + e)))
      (detDiag (d := d) : Tensor ℤ _ (DetIdx e) (DetIdx (d + e))) 1 0 1 := by
    let L : Fin (d + 1) → Fin (d + 1) → ℤ[X] := fun i₁ i₂ => if i₁ = i₂ then 1 else 0
    have hsum (n r : ℕ) (f : Fin n → ℤ[X]) : (∑ z : Fin n, if z.1 = r then f z else 0) = if h : r < n then f ⟨r, h⟩ else 0 := by
      split_ifs with h
      · simp_rw [show ∀ z : Fin n, (z.1 = r) ↔ z = ⟨r, h⟩ from fun _ => ⟨fun e => Fin.ext e, congrArg Fin.val⟩]; simp
      · exact sum_eq_zero fun z _ => by simp [show z.1 ≠ r by omega]
    have hbase (i : Fin (d + 1)) (j : DetIdx e) (k : DetIdx (d + e)) :
        Tensor.restrict L (detMid e) (detRight (d + e)) (fun i y z => C (detDiag (d := d) i y z)) i j k =
        match j, k with
        | .inl j, .inl k => if i.1 + j.1 = k.1 then X else 0
        | .inl j, .inr k => if j.1 = e + 1 ∧ i.1 + e = k.1 then X ^ 2 else 0
        | .inr _, .inl _ => 0
        | .inr j, .inr k => if i.1 + j.1 = k.1 then X else 0 := by
      trans (∑ y : Fin (e + 1), detMid e j (.inl y) * detRight (d + e) k (.inl ⟨i.1 + y.1, by omega⟩)) +
          (∑ y : Fin (e + 1), detMid e j (.inr y) * detRight (d + e) k (.inr ⟨i.1 + y.1, by omega⟩))
      · simp [L, Tensor.restrict, ite_mul, Fintype.sum_sum_type, detDiag, mul_ite]
        congr 1 <;> refine sum_congr rfl fun y _ => by
          simp_rw [eq_comm (a := i.1 + y.1)]; rw [hsum]; simp [show i.1 + y.1 < d + e + 1 by omega]
      rcases j with j | j <;> rcases k with k | k <;>
        (simp only [detMid, detRight, ite_and, ite_mul, zero_mul, mul_zero, one_mul, neg_mul,
          sum_const_zero, zero_add, sum_ite_irrel, hsum]; split_ifs <;> first | omega | simp [pow_two])
    exact ⟨L, detMid e, detRight (d + e),
      fun _ _ => by dsimp [L]; split_ifs <;> simp,
      fun j y => by rcases j with j | j <;> rcases y with y | y <;> dsimp [detMid] <;> split_ifs <;> simp,
      fun i j k n hn => by rw [hbase, show n = 0 by omega]; rcases j with j | j <;> rcases k with k | k <;> dsimp <;> (try split_ifs) <;> simp,
      fun i j k => by rw [hbase]; rcases j with j | j <;> rcases k with k | k <;> simp [detDiag] <;> (try split_ifs) <;> simp⟩
  have ht := sharedFirst_tag χ ![m, k] (by simp [Fin.sum_univ_two]; omega) (detBranch d e)
  let lbl : ∀ m, DetIdx m → Fin 2 := fun _ => Sum.elim (fun _ => 0) (fun _ => 1)
  have hsup : ∀ n i j k, detBranch d e n i j k ≠ 0 → lbl e j = n ∧ lbl (d + e) k = n := fun n i j k h => by
    fin_cases n <;> rcases j with j | j <;> rcases k with k | k <;> simp_all [detBranch, lbl]
  have hsumB : (∑ n, detBranch d e n) = detDiag := by
    rw [Fin.sum_univ_two]; funext i j k; rcases j with j | j <;> rcases k with k | k <;> simp [detBranch, detDiag]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht
  have hleB : χ.value (sharedFirstTensor (detBranch d e)) ≤ χ.value (detDiag (d := d) : Tensor ℤ _ (DetIdx e) (DetIdx (d + e))) :=
    hsumB ▸ χ.value_sharedFirstTensor_le_sum _ (lbl e) (lbl (d + e)) hsup
  have hv0 : χ.value (convolution (d + 1) (e + 2)) ≤ χ.value (detBranch d e 0) :=
    (show Tensor.pullback id Sum.inl (Sum.inl ∘ Fin.cast (by omega)) (detBranch d e 0) = convolution (d + 1) (e + 2) by
      funext i j k; simp [Tensor.pullback, detBranch, convolution]) ▸ χ.value_pullback_le _ _ _ _
  have hv1 : χ.value (convolution (d + 1) e) ≤ χ.value (detBranch d e 1) :=
    (show Tensor.pullback id Sum.inr (Sum.inr ∘ Fin.cast (by omega)) (detBranch d e 1) = convolution (d + 1) e by
      funext i j k; simp [Tensor.pullback, detBranch, convolution]) ▸ χ.value_pullback_le _ _ _ _
  have hsrc : χ.value (detDiag (d := d) : Tensor ℤ _ (SrcIdx e) (SrcIdx (d + e))) ≤ (2 : ℝ) ^ χ.pX * χ.value (convolution (d + 1) (e + 1)) := by
    let coord (m : ℕ) : SrcIdx m → Fin (m + 1) × Fin 2 := Sum.elim (fun j => (j, 0)) (fun j => (j, 1))
    rw [show (detDiag (d := d) : Tensor ℤ _ (SrcIdx e) (SrcIdx (d + e))) = Tensor.pullback (fun i : Fin (d + 1) => (i, ())) (coord e)
        (fun k => (Fin.cast (by omega) (coord (d + e) k).1, (coord (d + e) k).2))
        (Tensor.product (convolution (d + 1) (e + 1)) (Tensor.cyclic (Tensor.cyclic (Tensor.dotPairing (Fin 2))))) by
      funext i j k; rcases j with j | j <;> rcases k with k | k <;>
        simp [Tensor.pullback, Tensor.product, Tensor.cyclic, Tensor.dotPairing, detDiag, convolution, coord] <;>
        (by_cases h : i.1 + j.1 = k.1 <;> simp [h])]
    refine (χ.value_pullback_le _ _ _ _).trans_eq ?_
    rw [χ.map_product, χ.value_cyclic_cyclic_dotPairing (by decide)]; simp only [Nat.cast_ofNat]; ring
  rw [show e + 1 + 1 = e + 2 from rfl, Nat.add_sub_cancel e 1]
  have := χ.nonneg (convolution (d + 1) (e + 2)); have := χ.nonneg (convolution (d + 1) e); have := χ.nonneg (detBranch d e 0)
  have h1 : (((m + k : ℕ) : ℝ) ^ (m + k) / ((m : ℝ) ^ m * (k : ℝ) ^ k)) ^ χ.pX *
      (χ.value (convolution (d + 1) (e + 2)) ^ m * χ.value (convolution (d + 1) e) ^ k) ≤
      χ.value (sharedFirstTensor (detBranch d e)) ^ (m + k) :=
    (by gcongr : _ ≤ _).trans ht
  simpa only [mul_assoc] using h1.trans (pow_le_pow_left₀ (χ.nonneg _) (hleB.trans ((value_polynomialRestrictionDegeneration_le_ring χ hdeg).trans hsrc)) _)

private theorem convolution_tripling_tag (χ : Character) (a h : ℕ) (ha : 0 < a) (hh : 0 < h) :
    ((3 : ℝ) ^ χ.pX) ^ 3 * χ.value (convolution a h) ^ 2 *
      χ.value (fun i s r => convolution a h i r s) ≤
        χ.value (convolution a (3 * h + a - 1)) ^ 3 := by
  let yl (j : Fin (3 * h + a - 1)) : Fin 3 := if j.1 < h then 0 else if j.1 < 2 * h + a - 1 then 1 else 2
  let zl (k : Fin (a + (3 * h + a - 1) - 1)) : Fin 3 := if k.1 < h + a - 1 then 0 else if k.1 < 2 * h + a - 1 then 1 else 2
  let secB (b : Fin 3) : Tensor ℤ (Fin a) (Fin (3 * h + a - 1)) (Fin (a + (3 * h + a - 1) - 1)) :=
    fun i j k => if yl j = b ∧ zl k = b then convolution a (3 * h + a - 1) i j k else 0
  let secR : Tensor ℤ (Fin a) (Fin (3 * h + a - 1)) (Fin (a + (3 * h + a - 1) - 1)) :=
    fun i j k => if yl j = zl k then convolution a (3 * h + a - 1) i j k else 0
  have hdeg : PolynomialRestrictionDegeneration (convolution a (3 * h + a - 1)) secR 1 0 1 := by
    let L : Fin a → Fin a → ℤ[X] := fun o i => if i = o then 1 else 0
    let M : Fin (3 * h + a - 1) → Fin (3 * h + a - 1) → ℤ[X] := fun o j => if j = o then (if yl o = 1 then X else 1) else 0
    let R : Fin (a + (3 * h + a - 1) - 1) → Fin (a + (3 * h + a - 1) - 1) → ℤ[X] := fun o k => if k = o then (if zl o = 1 then 1 else X) else 0
    have hbase (i j k) : Tensor.restrict L M R (fun i j k => C (convolution a (3 * h + a - 1) i j k)) i j k =
        if i.1 + j.1 = k.1 then (if yl j = zl k then X else X ^ 2) else 0 := by
      rw [show Tensor.restrict L M R (fun i j k => C (convolution a (3 * h + a - 1) i j k)) i j k =
          (if yl j = 1 then X else 1) * (if zl k = 1 then 1 else X) * C (convolution a (3 * h + a - 1) i j k) by
        simp [Tensor.restrict, L, M, R, ite_mul, mul_ite]]
      by_cases hs : i.1 + j.1 = k.1
      · have : (zl k = 1 → yl j = 1) ∧ ((yl j = 1 ↔ zl k = 1) ↔ yl j = zl k) := by dsimp [yl, zl]; grind
        simp only [convolution, hs, ↓reduceIte, map_one, mul_one]; split_ifs <;> simp_all [pow_two]
      · simp [convolution, hs]
    exact ⟨L, M, R, fun _ _ => by dsimp [L]; split_ifs <;> simp, fun _ _ => by dsimp [M]; split_ifs <;> simp,
      fun i j k n hn => by rw [hbase, show n = 0 by omega]; split_ifs <;> simp,
      fun i j k => by rw [hbase]; dsimp [secR, convolution]; split_ifs <;> simp⟩
  let sh {m n : ℕ} (o : ℕ) (ho : o + m ≤ n) : Fin m → Fin n := fun x => ⟨o + x.1, by omega⟩
  have hsupp (b i j k) (hn : secB b i j k ≠ 0) : yl j = b ∧ zl k = b := by
    by_contra h'; exact hn (by simp only [secB, convolution]; split_ifs; simp_all)
  have hv0 : χ.value (convolution a h) ≤ χ.value (secB 0) :=
    (show Tensor.pullback id (sh 0 (by omega)) (sh 0 (by omega)) (secB 0) = convolution a h by
      funext i r s; simp only [Tensor.pullback, secB, sh, id_eq, yl, zl, convolution]; grind) ▸ χ.value_pullback_le _ _ _ _
  have hv1 : χ.value (fun i s r => convolution a h i r s) ≤ χ.value (secB 1) :=
    (show Tensor.pullback Fin.rev (sh h (by omega)) (sh (h + a - 1) (by omega)) (secB 1) = fun i s r => convolution a h i r s by
      funext i s r; simp only [Tensor.pullback, secB, sh, Fin.val_rev, yl, zl, convolution]; grind) ▸ χ.value_pullback_le _ _ _ _
  have hv2 : χ.value (convolution a h) ≤ χ.value (secB 2) :=
    (show Tensor.pullback id (sh (2 * h + a - 1) (by omega)) (sh (2 * h + a - 1) (by omega)) (secB 2) = convolution a h by
      funext i r s; simp only [Tensor.pullback, secB, sh, id_eq, yl, zl, convolution]; grind) ▸ χ.value_pullback_le _ _ _ _
  have hsum : (∑ b : Fin 3, secB b) = secR := by
    funext i j k; rw [Fin.sum_univ_three]; dsimp [secB, secR]
    generalize yl j = ly'; generalize zl k = lz'; fin_cases ly' <;> fin_cases lz' <;> simp
  have htag := sharedFirst_tag χ (fun _ : Fin 3 => 1) (by decide) secB
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, pow_one, Nat.cast_one, mul_one,
    show (1 + 1 + 1 : ℕ) = 3 from rfl, Nat.cast_ofNat, div_one, ← rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 3)] at htag
  have hleS : χ.value (sharedFirstTensor secB) ≤ χ.value secR :=
    hsum ▸ χ.value_sharedFirstTensor_le_sum _ yl zl hsupp
  have := χ.nonneg (convolution a h); have := χ.nonneg (fun i s r => convolution a h i r s); have := χ.nonneg (secB 0); have := χ.nonneg (secB 1)
  calc ((3 : ℝ) ^ χ.pX) ^ 3 * χ.value (convolution a h) ^ 2 * χ.value (fun i s r => convolution a h i r s)
      = ((3 : ℝ) ^ χ.pX) ^ 3 * (χ.value (convolution a h) * χ.value (fun i s r => convolution a h i r s) * χ.value (convolution a h)) := by ring
    _ ≤ ((3 : ℝ) ^ χ.pX) ^ 3 * (χ.value (secB 0) * χ.value (secB 1) * χ.value (secB 2)) := by gcongr
    _ ≤ χ.value (sharedFirstTensor secB) ^ 3 := htag
    _ ≤ χ.value (convolution a (3 * h + a - 1)) ^ 3 :=
        pow_le_pow_left₀ (χ.nonneg _) (hleS.trans (value_polynomialRestrictionDegeneration_le_ring χ hdeg)) 3

private def swap23Character (χ : Character) : Character where
  value T := χ.value (fun x z y => T x y z)
  nonneg T := χ.nonneg (fun x z y => T x y z)
  map_one := χ.map_one
  map_directSum T := by
    rw [show (fun x z y => Tensor.directSum T x y z) = Tensor.directSum (fun i x z y => T i x y z) by
      funext x z y; simp only [Tensor.directSum, and_comm], χ.map_directSum]
  map_product T S := χ.map_product (fun x z y => T x y z) (fun x z y => S x y z)
  monotone T A B C := by
    rw [show (fun x z y => Tensor.restrict A B C T x y z) = Tensor.restrict A C B (fun x z y => T x y z) by
      funext x z y; simp only [Tensor.restrict]; refine sum_congr rfl fun i _ => ?_; rw [sum_comm]; simp only [mul_left_comm, mul_comm]]
    exact χ.monotone (fun x z y => T x y z) A C B

theorem Character.exponent_sum_le_nine_quarters (χ : Character) : χ.pX + χ.pY + χ.pZ ≤ 9 / 4 := by
  set t := (χ.pX + χ.pY + χ.pZ) / 3
  by_cases ht : 0 < t
  · set s := 6 * t; have hs : 0 < s := by positivity
    let φ : Fin 6 → Character := ![χ, χ.cyclicCharacter, χ.cyclicCharacter.cyclicCharacter,
      swap23Character χ, (swap23Character χ).cyclicCharacter, (swap23Character χ).cyclicCharacter.cyclicCharacter]
    have hsp : (swap23Character χ).pX = χ.pX ∧ (swap23Character χ).pY = χ.pZ ∧ (swap23Character χ).pZ = χ.pY := by
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [Character.pX, Character.pY, Character.pZ]; congr 2; exact congrArg χ.value (by funext x y z; simp [Tensor.cyclic, Tensor.dotPairing, eq_comm]))
    have hsum_p : (∑ i : Fin 6, (φ i).pX) = s := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, φ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      change χ.pX + (χ.pZ + (χ.pY + ((swap23Character χ).pX + ((swap23Character χ).pZ + (swap23Character χ).pY)))) = s
      rw [hsp.1, hsp.2.1, hsp.2.2]; dsimp [s, t]; ring
    let six {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor ℤ X Y Z) : ℝ := ∏ i, (φ i).value T
    have hsix_eq {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor ℤ X Y Z) :
        six T = χ.value T * χ.value (fun y z x => T x y z) * χ.value (fun z x y => T x y z) *
          χ.value (fun x z y => T x y z) * χ.value (fun y x z => T x y z) * χ.value (fun z y x => T x y z) := by
      simp only [six, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, φ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      change χ.value T * (χ.value (fun y z x => T x y z) * (χ.value (fun z x y => T x y z) *
        (χ.value (fun x z y => T x y z) * (χ.value (fun y x z => T x y z) * χ.value (fun z y x => T x y z))))) = _; ring
    let P (a b : ℕ) : ℝ := six (convolution a b) ^ (1 / s)
    have hpos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 < P a b :=
      rpow_pos_of_pos (prod_pos fun i _ => value_convolution_pos (φ i) (by omega) (by omega)) _
    have hmean : t ≤ 3 / 4 := by
      refine scalar_profile_exponent_le_three_quarters ht P hpos (fun a b _ _ => ?_) (fun b hb => ?_)
        (fun a b ha hb => ?_) (fun a h ha hh => ?_) (fun n hn => ?_)
      · refine congrArg (· ^ (1 / s)) ?_
        let e : Fin (a + b - 1) ≃ Fin (b + a - 1) := finCongr (by omega)
        have hre : six (Tensor.pullback (Equiv.refl (Fin b)) (Equiv.refl (Fin a)) e (convolution b a)) = six (convolution b a) :=
          prod_congr rfl fun i _ => (φ i).value_reindex _ _ _ _
        rw [← hre, show Tensor.pullback (Equiv.refl (Fin b)) (Equiv.refl (Fin a)) e (convolution b a) =
          fun j i k => convolution a b i j k by funext j i k; simp [Tensor.pullback, convolution, e, Nat.add_comm]]
        simp only [hsix_eq]; ring
      · have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
        let e1 : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩
        let e2 : Fin b ≃ Fin (1 + b - 1) := finCongr (by omega)
        have hsix : six (convolution 1 b) = (b : ℝ) ^ s := by
          have hre : six (Tensor.pullback e1 (Equiv.refl (Fin b)) e2 (convolution 1 b)) = six (convolution 1 b) :=
            prod_congr rfl fun i _ => (φ i).value_reindex _ _ _ _
          rw [← hre, show Tensor.pullback e1 (Equiv.refl (Fin b)) e2 (convolution 1 b) =
            Tensor.cyclic (Tensor.cyclic (Tensor.dotPairing (Fin b))) by
              funext i j k; simp [Tensor.pullback, e1, e2, Tensor.cyclic, Tensor.dotPairing, convolution, Fin.ext_iff]]
          simp only [six, Character.value_cyclic_cyclic_dotPairing _ (by omega : 0 < b), ← rpow_sum_of_pos hb', hsum_p]
        rw [show P 1 b = six (convolution 1 b) ^ (1 / s) from rfl, hsix, ← rpow_mul hb'.le, mul_one_div_cancel hs.ne', rpow_one]
      · set va := P a b; set vb := P a (b + 1); set vc := P a (b - 1)
        have hva := hpos a b ha (by omega); have hvb := hpos a (b + 1) ha (by omega); have hvc := hpos a (b - 1) ha (by omega)
        change vc + vb ≤ 2 * va; by_contra hlt; push Not at hlt
        obtain ⟨N, hN⟩ := exists_nat_gt (max ((vb + vc) / vb) (2 * (vb + vc) / (vb + vc - 2 * va)))
        let m := ⌊(N : ℝ) * vb / (vb + vc)⌋₊; let k := ⌊(N : ℝ) * vc / (vb + vc)⌋₊
        have hm : 0 < m := Nat.floor_pos.mpr ((le_div_iff₀ (by positivity)).mpr
          (by linarith [(div_lt_iff₀ hvb).mp ((le_max_left _ _).trans_lt hN)]))
        have hmkpos : 0 < (m : ℝ) ^ m * (k : ℝ) ^ k := mul_pos (pow_pos (Nat.cast_pos.mpr hm) m) (by cases k <;> positivity)
        set Q : ℝ := ((m + k : ℕ) : ℝ) ^ (m + k) / ((m : ℝ) ^ m * (k : ℝ) ^ k)
        have hQpos : 0 < Q := by positivity
        have hmul := prod_le_prod₀ (s := univ)
          (fun i _ => by have := (φ i).nonneg (convolution a (b + 1)); have := (φ i).nonneg (convolution a (b - 1)); positivity)
          (fun i _ => convolution_concavity_tag (φ i) a b m k (by omega) hb hm)
        rw [prod_mul_distrib, prod_mul_distrib, ← rpow_sum_of_pos hQpos _ univ, hsum_p, prod_pow, prod_pow,
          prod_pow, prod_mul_distrib, ← rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2) _ univ, hsum_p] at hmul
        have hsix_nn (l : ℕ) : 0 ≤ six (convolution a l) := prod_nonneg fun i _ => (φ i).nonneg _
        have := hsix_nn b; have := hsix_nn (b + 1); have := hsix_nn (b - 1)
        have hroot := rpow_le_rpow (by positivity) hmul (by positivity : (0 : ℝ) ≤ 1 / s)
        rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
          ← rpow_mul hQpos.le, mul_one_div_cancel hs.ne', rpow_one,
          ← rpow_pow_comm (hsix_nn _), ← rpow_pow_comm (hsix_nn _), ← rpow_pow_comm (by positivity),
          mul_rpow (by positivity) (hsix_nn _), ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hs.ne', rpow_one] at hroot
        have hfl (x : ℝ) (hx : 0 ≤ x) : (⌊(N : ℝ) * x / (vb + vc)⌋₊ : ℝ) * (vb + vc) ≤ N * x :=
          (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
        have hle : ((m + k : ℕ) : ℝ) * (vb + vc) ≤ N * (2 * va) :=
          le_of_pow_le_pow_left₀ (by omega : m + k ≠ 0) (by positivity) <| by
            have hprod := mul_le_mul (pow_le_pow_left₀ (by positivity) (hfl vb hvb.le) m)
              (pow_le_pow_left₀ (by positivity) (hfl vc hvc.le) k) (by positivity) (by positivity)
            rw [mul_pow, mul_pow, mul_pow, mul_pow] at hprod
            calc (((m + k : ℕ) : ℝ) * (vb + vc)) ^ (m + k)
                = Q * ((m : ℝ) ^ m * (vb + vc) ^ m * ((k : ℝ) ^ k * (vb + vc) ^ k)) := by dsimp [Q]; rw [mul_pow, pow_add]; field_simp; ring
              _ ≤ Q * ((N : ℝ) ^ m * vb ^ m * ((N : ℝ) ^ k * vc ^ k)) := by gcongr
              _ = (N : ℝ) ^ (m + k) * (Q * vb ^ m * vc ^ k) := by rw [pow_add]; ring
              _ ≤ (N : ℝ) ^ (m + k) * (2 * va) ^ (m + k) := by gcongr
              _ = (N * (2 * va)) ^ (m + k) := (mul_pow _ _ _).symm
        have h1 := Nat.lt_floor_add_one ((N : ℝ) * vb / (vb + vc))
        have h2 := Nat.lt_floor_add_one ((N : ℝ) * vc / (vb + vc))
        have hadd : (N : ℝ) * vb / (vb + vc) + (N : ℝ) * vc / (vb + vc) = N := by
          rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ (by positivity)]
        push_cast at hle
        nlinarith [(div_lt_iff₀ (by linarith : 0 < vb + vc - 2 * va)).mp ((le_max_right _ _).trans_lt hN)]
      · have hsixB : 0 < six (convolution a h) := prod_pos fun i _ => value_convolution_pos (φ i) (by omega) (by omega)
        have hmul := prod_le_prod₀ (s := univ)
          (fun i _ => by have := (φ i).nonneg (convolution a h); have := (φ i).nonneg (fun x z y => convolution a h x y z); positivity)
          (fun i _ => convolution_tripling_tag (φ i) a h (by omega) (by omega))
        rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow, prod_pow,
          ← rpow_sum_of_pos (by norm_num : (0 : ℝ) < 3) _ univ, hsum_p,
          show (∏ i, (φ i).value (fun x z y => convolution a h x y z)) = six (convolution a h) by
            change six _ = _; simp only [hsix_eq]; ring,
          mul_assoc, ← pow_succ] at hmul
        have h3 := le_of_pow_le_pow_left₀ three_ne_zero (prod_nonneg fun i _ => (φ i).nonneg _)
          (by rwa [← mul_pow] at hmul : ((3 : ℝ) ^ s * six (convolution a h)) ^ 3 ≤ six (convolution a (3 * h + a - 1)) ^ 3)
        have hroot := rpow_le_rpow (by positivity) h3 (by positivity : (0 : ℝ) ≤ 1 / s)
        rwa [mul_rpow (by positivity) hsixB.le, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_one_div_cancel hs.ne', rpow_one] at hroot
      · have hprod : six (convolution n n) ≤ (2 * (n : ℝ)) ^ 6 :=
          (prod_le_prod₀ (fun i _ => (φ i).nonneg _) fun i _ => value_convolution_le_int (φ i) hn).trans (by simp)
        calc P n n ≤ ((2 * (n : ℝ)) ^ 6) ^ (1 / s) :=
              rpow_le_rpow (prod_nonneg fun i _ => (φ i).nonneg _) hprod (by positivity)
          _ = (2 * (n : ℝ)) ^ (1 / t) := by rw [← rpow_natCast _ 6, ← rpow_mul (by positivity)]; congr 1; dsimp [s]; field_simp
    dsimp [t] at hmean; linarith
  · dsimp [t] at ht; linarith

end
end OAI.MatrixMultiplication.AuxiliarySeparation
