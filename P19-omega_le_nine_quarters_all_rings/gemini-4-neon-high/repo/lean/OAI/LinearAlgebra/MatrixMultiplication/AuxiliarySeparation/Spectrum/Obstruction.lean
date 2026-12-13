module

public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Character.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs

public section

@[expose] section

namespace OAI.MatrixMultiplication.AuxiliarySeparation

noncomputable section

open Equiv Set Filter Topology Real Finset
open scoped BigOperators Classical

theorem exists_rankAtMost {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor ℤ X Y Z) : ∃ r : ℕ, Tensor.RankAtMost T r := by
  let a : X × Y × Z → X → ℤ := fun p x => if x = p.1 then T p.1 p.2.1 p.2.2 else 0
  let b : X × Y × Z → Y → ℤ := fun p y => if y = p.2.1 then 1 else 0
  let c : X × Y × Z → Z → ℤ := fun p z => if z = p.2.2 then 1 else 0
  refine ⟨Fintype.card (X × Y × Z), ?_⟩
  rw [show T = fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z by
    funext x y z; simp [a, b, c, Tensor.rankOne, Fintype.sum_prod_type, mul_ite]]
  exact Tensor.rankAtMost_sum_rankOne a b c

def exactRank {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor ℤ X Y Z) : ℕ :=
  Nat.find (exists_rankAtMost T)

private lemma exactRank_spec {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor ℤ X Y Z) : Tensor.RankAtMost T (exactRank T) :=
  Nat.find_spec (exists_rankAtMost T)

private lemma exactRank_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor ℤ X Y Z} {r : ℕ} (h : Tensor.RankAtMost T r) : exactRank T ≤ r :=
  Nat.find_min' (exists_rankAtMost T) h

private lemma card_le_of_identity {X Y Z ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Tensor ℤ X Y Z} {r : ℕ} (hT : Tensor.RankAtMost T r)
    (x : ι → X) (y : ι → Y) (z : ι → Z)
    (h : ∀ i j, T (x i) (y i) (z j) = if i = j then 1 else 0) : Fintype.card ι ≤ r := by
  rcases hT with ⟨a, b, c, rfl⟩
  let L : Matrix ι (Fin r) ℤ := fun i q => a q (x i) * b q (y i)
  let R : Matrix (Fin r) ι ℤ := fun q j => c q (z j)
  have hmul : L * R = 1 := by
    ext i j; change ∑ q, a q (x i) * b q (y i) * c q (z j) = if i = j then 1 else 0; exact h i j
  simpa using card_le_of_injective ℤ R.mulVecLin fun v w hvw => by
    simpa [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hmul] using congrArg L.mulVecLin hvw

def exactMatrixRank (n : ℕ) : ℕ := exactRank (matrixMultiplicationTensor n n n)
def exactRankExponentSet : Set ℝ := {τ | ∃ n : ℕ, 2 ≤ n ∧ τ = logb n (exactMatrixRank n)}
def exactRankExponent : ℝ := sInf exactRankExponentSet

private lemma exactMatrixRank_lower {n : ℕ} (hn : 0 < n) : n ^ 2 ≤ exactMatrixRank n := by
  let j : Fin n := ⟨0, hn⟩
  simpa [exactMatrixRank, Fintype.card_prod, pow_two] using
    card_le_of_identity (exactRank_spec (matrixMultiplicationTensor n n n))
      (fun i : Fin n × Fin n => (i.2, j)) (fun i => (j, i.1)) id fun i k => by
        simp [matrixMultiplicationTensor, Tensor.matrixCoefficients, Prod.ext_iff, eq_comm]

private lemma exactMatrixRank_pos {n : ℕ} (hn : 0 < n) : 0 < exactMatrixRank n :=
  lt_of_lt_of_le (pow_pos hn 2) (exactMatrixRank_lower hn)

private lemma exactMatrixRank_logb_lower {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ logb n (exactMatrixRank n) := by
  refine (le_logb_iff_rpow_le (by exact_mod_cast (show 1 < n by omega))
    (by exact_mod_cast exactMatrixRank_pos (by omega))).mpr ?_
  rw [rpow_two]; exact_mod_cast exactMatrixRank_lower (by omega)

theorem exactRankExponent_lower : 2 ≤ exactRankExponent :=
  le_csInf ⟨_, 2, le_rfl, rfl⟩ fun _ ⟨_, hn, h⟩ => h ▸ exactMatrixRank_logb_lower hn

private lemma exists_exactMatrixRank_lt_rpow {τ : ℝ} (hτ : exactRankExponent < τ) :
    ∃ n : ℕ, 2 ≤ n ∧ (exactMatrixRank n : ℝ) < (n : ℝ) ^ τ := by
  obtain ⟨_, ⟨n, hn, rfl⟩, hσ⟩ := exists_lt_of_csInf_lt (⟨_, 2, le_rfl, rfl⟩ : exactRankExponentSet.Nonempty) hτ
  exact ⟨n, hn, (logb_lt_iff_lt_rpow (by exact_mod_cast (show 1 < n by omega))
    (by exact_mod_cast exactMatrixRank_pos (by omega))).mp hσ⟩

theorem exists_rankAtMost_of_exponent_slack {ε : ℝ} (hε : 0 < ε) :
    ∃ n R : ℕ, 2 ≤ n ∧ Tensor.RankAtMost (matrixMultiplicationTensor n n n) R ∧
      (R : ℝ) ≤ (n : ℝ) ^ (exactRankExponent + ε) := by
  obtain ⟨n, hn, hR⟩ := exists_exactMatrixRank_lt_rpow (lt_add_of_pos_right _ hε)
  exact ⟨n, exactMatrixRank n, hn, exactRank_spec _, hR.le⟩

private def IsRestriction {X Y Z U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W) : Prop :=
  ∃ (A : X → U → ℤ) (B : Y → V → ℤ) (C : Z → W → ℤ), T = Tensor.restrict A B C S

private lemma isRestriction_trans {X Y Z U V W P Q R : Type*}
    [Fintype U] [Fintype V] [Fintype W] [Fintype P] [Fintype Q] [Fintype R]
    {T : Tensor ℤ X Y Z} {S : Tensor ℤ U V W} {L : Tensor ℤ P Q R}
    (h1 : IsRestriction T S) (h2 : IsRestriction S L) : IsRestriction T L := by
  rcases h1 with ⟨A, B, C, rfl⟩; rcases h2 with ⟨D, E, F, rfl⟩
  refine ⟨fun x p => ∑ u, A x u * D u p, fun y q => ∑ v, B y v * E v q, fun z r => ∑ w, C z w * F w r, ?_⟩
  funext x y z; simp only [Tensor.restrict, mul_assoc]; simp_rw [sum_mul, mul_sum]
  simp_rw [sum_comm (s := univ (α := U)), sum_comm (s := univ (α := V)), sum_comm (s := univ (α := W))]
  simp only [mul_left_comm, mul_comm]

private lemma isRestriction_pullback {X Y Z U V W : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor ℤ X Y Z) (fx : U → X) (fy : V → Y) (fz : W → Z) :
    IsRestriction (Tensor.pullback fx fy fz T) T :=
  ⟨_, _, _, Tensor.pullback_eq_restrict fx fy fz T⟩

private lemma isRestriction_of_reindex {X Y Z U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor ℤ X Y Z) (ex : U ≃ X) (ey : V ≃ Y) (ez : W ≃ Z) :
    IsRestriction T (Tensor.pullback ex ey ez T) := by
  have h := isRestriction_pullback (Tensor.pullback ex ey ez T) ex.symm ey.symm ez.symm
  rwa [show Tensor.pullback ex.symm ey.symm ez.symm (Tensor.pullback ex ey ez T) = T by
    funext x y z; simp [Tensor.pullback]] at h

private structure FiniteTensor where
  nx : ℕ
  ny : ℕ
  nz : ℕ
  coeff : Tensor ℤ (Fin nx) (Fin ny) (Fin nz)

private def FiniteTensor.ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor ℤ X Y Z) : FiniteTensor :=
  ⟨Fintype.card X, Fintype.card Y, Fintype.card Z,
    Tensor.pullback (Fintype.equivFin X).symm (Fintype.equivFin Y).symm (Fintype.equivFin Z).symm T⟩

private instance : Preorder FiniteTensor where
  le T S := IsRestriction T.coeff S.coeff
  le_refl T := ⟨_, _, _, Tensor.pullback_eq_restrict id id id T.coeff⟩
  le_trans _ _ _ := isRestriction_trans

private lemma ofTensor_le_iff {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W) : FiniteTensor.ofTensor T ≤ FiniteTensor.ofTensor S ↔ IsRestriction T S :=
  ⟨fun h => isRestriction_trans (isRestriction_of_reindex T _ _ _) (isRestriction_trans h (isRestriction_pullback S _ _ _)),
   fun h => isRestriction_trans (isRestriction_pullback T _ _ _) (isRestriction_trans h (isRestriction_of_reindex S _ _ _))⟩

private def sumRes {X Y X' Y' : Type*} (f : X' → X → ℤ) (g : Y' → Y → ℤ) : (X' ⊕ Y') → (X ⊕ Y) → ℤ
  | .inl x', .inl x => f x' x | .inr y', .inr y => g y' y | _, _ => 0

private lemma product_mono {T T' S S' : FiniteTensor} (hT : T ≤ T') (hS : S ≤ S') :
    FiniteTensor.ofTensor (Tensor.product T.coeff S.coeff) ≤ FiniteTensor.ofTensor (Tensor.product T'.coeff S'.coeff) := by
  rw [ofTensor_le_iff]; rcases hT with ⟨A, B, C, h1⟩; rcases hS with ⟨D, E, F, h2⟩
  refine ⟨fun x u => A x.1 u.1 * D x.2 u.2, fun y v => B y.1 v.1 * E y.2 v.2, fun z w => C z.1 w.1 * F z.2 w.2, ?_⟩
  rw [h1, h2]; funext x y z
  simp only [Tensor.restrict, Tensor.product, Fintype.sum_prod_type, sum_mul_sum, mul_assoc, mul_left_comm, mul_comm]

private lemma sum_mono {T T' S S' : FiniteTensor} (hT : T ≤ T') (hS : S ≤ S') :
    FiniteTensor.ofTensor (sumTensor T.coeff S.coeff) ≤ FiniteTensor.ofTensor (sumTensor T'.coeff S'.coeff) := by
  rw [ofTensor_le_iff]; rcases hT with ⟨A, B, C, h1⟩; rcases hS with ⟨D, E, F, h2⟩
  refine ⟨sumRes A D, sumRes B E, sumRes C F, ?_⟩
  rw [h1, h2]; funext x y z
  cases x <;> cases y <;> cases z <;> simp [Tensor.restrict, sumRes, sumTensor, Fintype.sum_sum_type]

private abbrev TensorClass := Antisymmetrization FiniteTensor (· ≤ ·)

private def classOf {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor ℤ X Y Z) : TensorClass :=
  toAntisymmetrization (· ≤ ·) (FiniteTensor.ofTensor T)

private lemma classOf_le_iff {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W) : classOf T ≤ classOf S ↔ IsRestriction T S :=
  ofTensor_le_iff T S

private lemma classOf_eq_of_reindex {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor ℤ X Y Z} {S : Tensor ℤ U V W}
    (ex : X ≃ U) (ey : Y ≃ V) (ez : Z ≃ W) (h : Tensor.pullback ex ey ez S = T) :
    classOf T = classOf S := by
  rw [le_antisymm_iff, classOf_le_iff, classOf_le_iff, ← h]
  exact ⟨isRestriction_pullback S ex ey ez, isRestriction_of_reindex S ex ey ez⟩

private lemma of_ind {P : TensorClass → Prop} (h : ∀ T : FiniteTensor, P (classOf T.coeff)) : ∀ x, P x :=
  Quotient.ind fun T => by
    change P (toAntisymmetrization (· ≤ ·) T)
    rw [← (toAntisymmetrization_eq (· ≤ ·) (FiniteTensor.ofTensor T.coeff) T).mpr
      ⟨isRestriction_pullback T.coeff _ _ _, isRestriction_of_reindex T.coeff _ _ _⟩]; exact h T

private instance : Mul TensorClass := ⟨Quotient.map₂ (fun T S => FiniteTensor.ofTensor (Tensor.product T.coeff S.coeff))
  fun _ _ hT _ _ hS => ⟨product_mono hT.1 hS.1, product_mono hT.2 hS.2⟩⟩

private instance : Add TensorClass := ⟨Quotient.map₂ (fun T S => FiniteTensor.ofTensor (sumTensor T.coeff S.coeff))
  fun _ _ hT _ _ hS => ⟨sum_mono hT.1 hS.1, sum_mono hT.2 hS.2⟩⟩

private instance : Zero TensorClass := ⟨classOf (0 : Tensor ℤ Empty Empty Empty)⟩
private instance : One TensorClass := ⟨classOf (fun (_ _ _ : PUnit.{1}) => (1 : ℤ))⟩

private lemma classOf_product {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W) : classOf (Tensor.product T S) = classOf T * classOf S :=
  (classOf_eq_of_reindex (prodCongr (Fintype.equivFin X).symm (Fintype.equivFin U).symm)
    (prodCongr (Fintype.equivFin Y).symm (Fintype.equivFin V).symm)
    (prodCongr (Fintype.equivFin Z).symm (Fintype.equivFin W).symm) rfl).symm

private lemma classOf_sum {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W) : classOf (sumTensor T S) = classOf T + classOf S :=
  (classOf_eq_of_reindex (sumCongr (Fintype.equivFin X).symm (Fintype.equivFin U).symm)
    (sumCongr (Fintype.equivFin Y).symm (Fintype.equivFin V).symm)
    (sumCongr (Fintype.equivFin Z).symm (Fintype.equivFin W).symm)
    (by funext x y z; cases x <;> cases y <;> cases z <;> rfl)).symm

private lemma zero_le : ∀ T : TensorClass, 0 ≤ T :=
  of_ind fun _ => (classOf_le_iff _ _).mpr ⟨0, 0, 0, by funext x y z; simp [Tensor.restrict]⟩

private instance : CommSemiring TensorClass := by
  have h_add_comm : ∀ a b : TensorClass, a + b = b + a := of_ind fun _ => of_ind fun _ => by
    rw [← classOf_sum, ← classOf_sum]
    exact classOf_eq_of_reindex (sumComm _ _) (sumComm _ _) (sumComm _ _)
      (by funext x y z; cases x <;> cases y <;> cases z <;> rfl)
  have h_mul_comm : ∀ a b : TensorClass, a * b = b * a := of_ind fun _ => of_ind fun _ => by
    rw [← classOf_product, ← classOf_product]
    exact classOf_eq_of_reindex (prodComm _ _) (prodComm _ _) (prodComm _ _)
      (by funext x y z; simp [Tensor.pullback, Tensor.product, mul_comm])
  have h_add_zero : ∀ a : TensorClass, a + 0 = a := of_ind fun _ => by
    change classOf _ + classOf (0 : Tensor ℤ Empty Empty Empty) = _; rw [← classOf_sum]
    exact (classOf_eq_of_reindex (sumEmpty _ _).symm (sumEmpty _ _).symm (sumEmpty _ _).symm rfl).symm
  have h_mul_one : ∀ a : TensorClass, a * 1 = a := of_ind fun _ => by
    change classOf _ * classOf (fun (_ _ _ : PUnit.{1}) => (1 : ℤ)) = _; rw [← classOf_product]
    exact (classOf_eq_of_reindex (prodPUnit _).symm (prodPUnit _).symm (prodPUnit _).symm
      (by funext x y z; simp [Tensor.pullback, Tensor.product])).symm
  have h_mul_zero : ∀ a : TensorClass, a * 0 = 0 := of_ind fun a => by
    change classOf _ * classOf (0 : Tensor ℤ Empty Empty Empty) = 0; rw [← classOf_product]
    exact le_antisymm ((classOf_le_iff _ _).mpr ⟨0, 0, 0, funext fun x => x.2.elim⟩) (zero_le _)
  have h_ldist : ∀ a b c : TensorClass, a * (b + c) = a * b + a * c :=
    of_ind fun _ => of_ind fun _ => of_ind fun _ => by
      simp only [← classOf_sum, ← classOf_product]
      exact (classOf_eq_of_reindex (prodSumDistrib _ _ _).symm (prodSumDistrib _ _ _).symm
        (prodSumDistrib _ _ _).symm (by funext x y z; cases x <;> cases y <;> cases z <;>
          simp [Tensor.pullback, Tensor.product, sumTensor])).symm
  exact {
    add_assoc := of_ind fun _ => of_ind fun _ => of_ind fun _ => by
      simp only [← classOf_sum]
      exact classOf_eq_of_reindex (sumAssoc _ _ _) (sumAssoc _ _ _) (sumAssoc _ _ _)
        (by funext x y z; rcases x with (_ | _) | _ <;> rcases y with (_ | _) | _ <;> rcases z with (_ | _) | _ <;> rfl)
    add_comm := h_add_comm, zero_add := fun a => (h_add_comm 0 a).trans (h_add_zero a),
    add_zero := h_add_zero, nsmul := nsmulRec,
    mul_assoc := of_ind fun _ => of_ind fun _ => of_ind fun _ => by
      simp only [← classOf_product]
      exact classOf_eq_of_reindex (prodAssoc _ _ _) (prodAssoc _ _ _) (prodAssoc _ _ _)
        (by funext x y z; simp [Tensor.pullback, Tensor.product, mul_assoc])
    mul_comm := h_mul_comm, one_mul := fun a => (h_mul_comm 1 a).trans (h_mul_one a),
    mul_one := h_mul_one, zero_mul := fun a => (h_mul_comm 0 a).trans (h_mul_zero a),
    mul_zero := h_mul_zero, left_distrib := h_ldist,
    right_distrib := fun a b c => by rw [h_mul_comm, h_ldist, h_mul_comm c a, h_mul_comm c b] }

private lemma mul_mono {T T' S S' : TensorClass} : T ≤ T' → S ≤ S' → T * S ≤ T' * S' :=
  Quotient.ind₂ (fun _ _ => Quotient.ind₂ (fun _ _ hT hS => product_mono hT hS) S S') T T'

private lemma add_mono {T T' S S' : TensorClass} : T ≤ T' → S ≤ S' → T + S ≤ T' + S' :=
  Quotient.ind₂ (fun _ _ => Quotient.ind₂ (fun _ _ hT hS => sum_mono hT hS) S S') T T'

private lemma classOf_directSum {ι X Y Z : Type*} [Fintype ι] [dec : DecidableEq ι]
    [Fintype X] [Fintype Y] [Fintype Z] (T : ι → Tensor ℤ X Y Z) :
    classOf (Tensor.directSum T) = ∑ i, classOf (T i) := by
  obtain rfl := Subsingleton.elim dec (Classical.decEq ι)
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ T : ι → Tensor ℤ X Y Z,
    classOf (Tensor.directSum T) = ∑ i, classOf (T i)) ?_ ?_ ?_ ι T
  · intro α β _ e ih S
    let : Fintype α := Fintype.ofEquiv β e.symm
    have hre : classOf (Tensor.directSum fun i => S (e i)) = classOf (Tensor.directSum S) :=
      classOf_eq_of_reindex (prodCongr e (Equiv.refl _)) (prodCongr e (Equiv.refl _)) (prodCongr e (Equiv.refl _))
        (by funext x y z; simp [Tensor.pullback, Tensor.directSum, e.injective.eq_iff])
    rw [← hre, ih]; exact e.sum_comp fun i => classOf (S i)
  · intro S; rw [Finset.sum_eq_zero fun i _ => i.elim]; exact le_antisymm ((classOf_le_iff _ _).mpr ⟨0, 0, 0, funext fun x => x.1.elim⟩) (zero_le _)
  · intro α _ ih S
    rw [Fintype.sum_option, ← ih, ← classOf_sum]
    exact (classOf_eq_of_reindex optionProdEquiv.symm optionProdEquiv.symm optionProdEquiv.symm
      (by funext x y z; cases x <;> cases y <;> cases z <;> simp [Tensor.pullback, Tensor.directSum, sumTensor])).symm

private lemma classOf_scalarTensor (r : ℕ) : classOf (scalarTensor r) = (r : TensorClass) := by
  rw [show classOf (scalarTensor r) =
      classOf (Tensor.directSum fun _ : Fin r => fun (_ _ _ : PUnit.{1}) => (1 : ℤ)) from
    classOf_eq_of_reindex (prodPUnit _).symm (prodPUnit _).symm (prodPUnit _).symm rfl, classOf_directSum]
  simp [show classOf (fun (_ _ _ : PUnit.{1}) => (1 : ℤ)) = 1 from rfl]

private lemma exactRank_le_of_isRestriction {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor ℤ X Y Z} {S : Tensor ℤ U V W} (h : IsRestriction T S) : exactRank T ≤ exactRank S := by
  rcases h with ⟨A, B, C, rfl⟩; refine exactRank_le ?_
  rcases exactRank_spec S with ⟨a, b, c, hs⟩
  refine ⟨fun i x => ∑ u, A x u * a i u, fun i y => ∑ v, B y v * b i v, fun i z => ∑ w, C z w * c i w, ?_⟩
  conv_lhs => rw [hs]
  funext x y z; simp only [Tensor.restrict, Tensor.rankOne, mul_assoc]; simp_rw [sum_mul, mul_sum]
  simp_rw [sum_comm (s := univ (α := W)), sum_comm (s := univ (α := V)), sum_comm (s := univ (α := U))]
  simp only [mul_left_comm, mul_comm]

private def rank : TensorClass → ℕ := Quotient.lift (fun T : FiniteTensor => exactRank T.coeff)
  fun _ _ h => le_antisymm (exactRank_le_of_isRestriction h.1) (exactRank_le_of_isRestriction h.2)

private lemma rank_classOf {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor ℤ X Y Z) : rank (classOf T) = exactRank T :=
  le_antisymm (exactRank_le_of_isRestriction (isRestriction_pullback T _ _ _))
    (exactRank_le_of_isRestriction (isRestriction_of_reindex T _ _ _))

private lemma rank_mono {T S : TensorClass} : T ≤ S → rank T ≤ rank S :=
  Quotient.ind₂ (fun _ _ h => exactRank_le_of_isRestriction h) T S

private lemma rank_mul_le : ∀ T S : TensorClass, rank (T * S) ≤ rank T * rank S :=
  of_ind fun x => of_ind fun y => by
    rw [← classOf_product, rank_classOf, rank_classOf, rank_classOf]
    refine exactRank_le ?_
    rcases exactRank_spec x.coeff with ⟨a, b, c, hx⟩; rcases exactRank_spec y.coeff with ⟨d, e, f, hy⟩
    convert Tensor.rankAtMost_sum_rankOne
      (fun (i : Fin _ × Fin _) (u : _ × _) => a i.1 u.1 * d i.2 u.2)
      (fun i (v : _ × _) => b i.1 v.1 * e i.2 v.2)
      (fun i (w : _ × _) => c i.1 w.1 * f i.2 w.2) using 1
    · conv_lhs => rw [hx, hy]
      funext u v w
      simp only [Tensor.product, Fintype.sum_prod_type, sum_mul_sum, Tensor.rankOne, mul_left_comm, mul_comm]
    · simp

private lemma rank_natCast (r : ℕ) : rank (r : TensorClass) = r := by
  rw [← classOf_scalarTensor r, rank_classOf]
  refine le_antisymm (exactRank_le ⟨fun i x => if x = i then 1 else 0, fun i y => if y = i then 1 else 0,
    fun i z => if z = i then 1 else 0, by funext x y z; simp [scalarTensor, Tensor.rankOne, mul_ite, ite_and]; split_ifs <;> simp_all⟩) ?_
  simpa only [Fintype.card_fin] using card_le_of_identity (exactRank_spec (scalarTensor r)) id id id
    (fun _ _ => by simp [scalarTensor])

private lemma le_rank : ∀ T : TensorClass, T ≤ (rank T : TensorClass) :=
  of_ind fun T => by
    rw [rank_classOf, ← classOf_scalarTensor, classOf_le_iff]
    rcases exactRank_spec T.coeff with ⟨a, b, c, h⟩
    exact ⟨fun x i => a i x, fun y i => b i y, fun z i => c i z,
      h.trans (by funext x y z; simp [Tensor.restrict, scalarTensor, Tensor.rankOne, mul_ite, ite_and])⟩

private def matrixClass (n : ℕ) : TensorClass := classOf (matrixMultiplicationTensor n n n)

private lemma matrixClass_mul (m n : ℕ) : matrixClass (m * n) = matrixClass m * matrixClass n := by
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  have h1 : matrixClass (m * n) =
      classOf (Tensor.matrixCoefficients (Fin m × Fin n) (Fin m × Fin n) (Fin m × Fin n)) :=
    classOf_eq_of_reindex (prodCongr e e) (prodCongr e e) (prodCongr e e)
      (by funext x y z; simp [Tensor.pullback, Tensor.matrixCoefficients, e.injective.eq_iff])
  rw [h1, matrixClass, matrixClass, ← classOf_product]
  exact classOf_eq_of_reindex (prodProdProdComm _ _ _ _) (prodProdProdComm _ _ _ _)
    (prodProdProdComm _ _ _ _) (by
      funext x y z
      simp only [Tensor.pullback, Tensor.product, matrixMultiplicationTensor, Tensor.matrixCoefficients, Prod.ext_iff]
      split_ifs <;> simp_all)

private lemma matrixClass_pow (m j : ℕ) : matrixClass (m ^ j) = matrixClass m ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    let e : Fin 1 × Fin 1 ≃ PUnit.{1} := Fintype.equivOfCardEq (by simp)
    exact classOf_eq_of_reindex e e e (by
      funext x y z; simp [Tensor.pullback, Tensor.matrixCoefficients,
        Subsingleton.elim x.2 y.1, Subsingleton.elim y.2 z.1, Subsingleton.elim z.2 x.1])
  | succ j ih => rw [pow_succ, matrixClass_mul, ih, pow_succ]

private def PrimitiveClass : Subsemiring TensorClass where
  carrier := {x | x = 0 ∨ 1 ≤ x}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr le_rfl
  add_mem' := by
    rintro a b (rfl | ha) hb
    · simpa using hb
    · exact Or.inr (ha.trans (by simpa only [add_zero] using add_mono le_rfl (zero_le b)))
  mul_mem' := by
    rintro a b (rfl | ha) hb
    · exact Or.inl (zero_mul b)
    · rcases hb with rfl | hb
      · exact Or.inl (mul_zero a)
      · exact Or.inr (by simpa only [one_mul] using mul_mono ha hb)

private lemma farkas_rat {J : Type*} [Fintype J] :
    ∀ {m : ℕ} (v : Fin m → J → ℚ) (b : J → ℚ),
      (∃ x : Fin m → ℚ, (∀ i, 0 ≤ x i) ∧ ∀ j, ∑ i, x i * v i j = b j) ∨
      (∃ y : J → ℚ, (∀ i, 0 ≤ ∑ j, y j * v i j) ∧ ∑ j, y j * b j < 0)
  | 0, _, b => by
    by_cases hb : b = 0
    · exact Or.inl ⟨Fin.elim0, fun i => i.elim0, fun j => by simp [hb]⟩
    · obtain ⟨j₀, hj₀⟩ : ∃ j, b j ≠ 0 := Function.ne_iff.mp hb
      refine Or.inr ⟨fun j => if j = j₀ then -b j₀ else 0, fun i => i.elim0, ?_⟩
      simpa using neg_lt_zero.mpr (mul_self_pos.mpr hj₀)
  | m + 1, v, b => or_iff_not_imp_left.mpr fun h0 => by
      have htail : ¬ ∃ x : Fin m → ℚ, (∀ i, 0 ≤ x i) ∧ ∀ j, ∑ i, x i * v i.succ j = b j :=
        fun ⟨x, hx0, hxs⟩ => h0 ⟨Fin.cons 0 x, Fin.cases le_rfl hx0, fun j => by simp [Fin.sum_univ_succ, hxs]⟩
      obtain ⟨y, hy, hyb⟩ := (farkas_rat (fun i => v i.succ) b).resolve_left htail
      by_cases hy0 : 0 ≤ ∑ j, y j * v 0 j
      · exact ⟨y, Fin.cases hy0 hy, hyb⟩
      · set c := -(∑ j, y j * v 0 j); have hc : 0 < c := by linarith
        let φ (w : J → ℚ) (j : J) : ℚ := c * w j + (∑ k, y k * w k) * v 0 j
        have hφtail : ¬ ∃ x : Fin m → ℚ, (∀ i, 0 ≤ x i) ∧ ∀ j, ∑ i, x i * φ (v i.succ) j = φ b j := by
          rintro ⟨x, hx0, hxs⟩
          refine h0 ⟨Fin.cons (((-(∑ k, y k * b k)) + ∑ i, x i * (∑ k, y k * v i.succ k)) / c) x,
            Fin.cases (div_nonneg (add_nonneg (by linarith) (sum_nonneg fun i _ => mul_nonneg (hx0 i) (hy i))) hc.le) hx0,
            fun j => ?_⟩
          have h1 := hxs j
          simp only [φ, mul_add, sum_add_distrib] at h1
          simp only [mul_left_comm _ c, ← mul_sum] at h1
          simp only [← mul_assoc, ← sum_mul] at h1
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          have := hc.ne'; field_simp; linarith
        obtain ⟨z, hz, hzb⟩ := (farkas_rat (fun i => φ (v i.succ)) (φ b)).resolve_left hφtail
        have hdot (w : J → ℚ) : ∑ j, (c * z j + (∑ k, z k * v 0 k) * y j) * w j = ∑ j, z j * φ w j := by
          simp only [φ, add_mul, mul_add, mul_assoc, sum_add_distrib, ← mul_sum]
          congr 1 <;> [skip; rw [mul_comm]] <;> rw [mul_sum] <;> exact sum_congr rfl fun _ _ => by ring
        exact ⟨fun j => c * z j + (∑ k, z k * v 0 k) * y j,
          Fin.cases (by rw [hdot]; simp [φ, c]) (fun i => by rw [hdot]; exact hz i), by rw [hdot]; exact hzb⟩

private lemma farkas_int {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (A : I → J → ℤ) (j₀ : J) :
    (∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ, ∀ j, ∑ i, (n i : ℤ) * A i j = if j = j₀ then -(m : ℤ) else 0) ∨
    (∃ y : J → ℝ, y j₀ = 1 ∧ ∀ i, 0 ≤ ∑ j, y j * (A i j : ℝ)) := by
  let e := (Fintype.equivFin I).symm
  rcases farkas_rat (fun i j => (A (e i) j : ℚ)) (fun j => if j = j₀ then -1 else 0) with ⟨x, hx0, hxs⟩ | ⟨y, hyA, hyu⟩
  · left
    let m : ℕ := ∏ i, (x i).den
    let n : I → ℕ := fun i => (x (e.symm i)).num.toNat * (m / (x (e.symm i)).den)
    refine ⟨m, prod_pos fun i _ => (x i).den_pos, n, fun j => Int.cast_injective (α := ℚ) ?_⟩
    have hc (i) : (n (e i) : ℚ) = (m : ℚ) * x i := by
      have hdvd : (x i).den ∣ m := dvd_prod_of_mem _ (mem_univ i)
      have hden : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_nz
      have hnum : ((x i).num.toNat : ℚ) = (x i).num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hx0 i))
      simp only [n, Equiv.symm_apply_apply, Nat.cast_mul, hnum, Nat.cast_div hdvd hden]
      conv_rhs => rw [← Rat.num_div_den (x i)]
      field_simp
    push_cast; rw [← e.sum_comp fun i => (n i : ℚ) * (A i j : ℚ)]
    simp_rw [hc, mul_assoc, ← mul_sum, hxs j]; split_ifs <;> simp
  · right
    have hs : 0 < y j₀ := by
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)] at hyu
      simp only [↓reduceIte, mul_neg, mul_one] at hyu; linarith
    refine ⟨fun j => ((y j / y j₀ : ℚ) : ℝ), by dsimp; rw [div_self hs.ne', Rat.cast_one], fun i => ?_⟩
    simpa using Rat.cast_le (K := ℝ).mpr (show (0 : ℚ) ≤ ∑ j, y j / y j₀ * (A i j : ℚ) by
      simp_rw [div_mul_eq_mul_div, ← sum_div]; exact div_nonneg (by simpa using hyA (e.symm i)) hs.le)

private lemma exists_fixedPoint_normalizedTranslate {S : Type*} [CommSemiring S]
    {R : S → ℝ} {C : Set (S → ℝ)} {z : S}
    (hCcompact : IsCompact C) (hCconvex : Convex ℝ C) (hCne : C.Nonempty)
    (hCbnd : ∀ f ∈ C, ∀ x, 0 ≤ f x ∧ f x ≤ R x)
    (hC1 : ∀ f ∈ C, f 1 = 1) (hCz : ∀ f ∈ C, 1 ≤ f z)
    (hCmap : MapsTo (fun f x => f (z * x) / f z) C C) :
    ∃ g ∈ C, ∀ x, g (z * x) = g z * g x := by
  obtain ⟨f₀, hf₀⟩ := hCne
  let a : ℕ → ℝ := fun k => f₀ (z ^ k)
  let seq : ℕ → S → ℝ := fun k x => f₀ (z ^ k * x) / a k
  have ha : ∀ k, seq k ∈ C ∧ 1 ≤ a k ∧ a k ≤ R z ^ k := fun k => by
    induction k with
    | zero => exact ⟨by convert hf₀ using 1; ext x; simp [seq, a, hC1 f₀ hf₀], by simp [a, hC1 f₀ hf₀], by simp [a, hC1 f₀ hf₀]⟩
    | succ k ih =>
      obtain ⟨hsk, h1, h2⟩ := ih
      have hz1 := hCz _ hsk; have hz2 := (hCbnd _ hsk z).2
      have hstep : a (k + 1) = a k * seq k z := by dsimp [seq]; rw [mul_div_cancel₀ _ (by linarith), ← pow_succ]
      have hnext : seq (k + 1) = fun x => seq k (z * x) / seq k z := by
        ext x; dsimp [seq]; rw [div_div, ← hstep, pow_succ, mul_assoc]
      exact ⟨hnext ▸ hCmap hsk, by rw [hstep]; nlinarith, by rw [hstep, pow_succ]; nlinarith⟩
  let A : Set ℝ := {r | 0 < r ∧ ∃ B, ∀ k, a k ≤ B * r ^ k}
  have hRzA : R z ∈ A := ⟨by linarith [hCz f₀ hf₀, (hCbnd f₀ hf₀ z).2], 1, fun k => by simpa using (ha k).2.2⟩
  have hAlb : ∀ r ∈ A, (1 : ℝ) ≤ r := fun r ⟨hr, _, hB⟩ =>
    le_of_eventually_pow_le_const_mul_pow hr.le (Eventually.of_forall fun k => by simpa using (ha k).2.1.trans (hB k))
  set β := sInf A; have h1β : 1 ≤ β := le_csInf ⟨R z, hRzA⟩ hAlb
  have happrox (n : ℕ) : ∃ g ∈ C, ∀ x, |g (z * x) - β * g x| ≤ 4 * β * R x * (1 / (n + 1 : ℝ)) := by
    set ε : ℝ := 1 / (n + 1 : ℝ); set s : ℝ := 1 + ε; set u : ℝ := s ^ 2
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hs1 : 1 < s := by linarith
    obtain ⟨r₁, ⟨hr₁0, B, hB⟩, hr₁lt⟩ := exists_lt_of_csInf_lt ⟨R z, hRzA⟩ (by nlinarith : β < s * β)
    have hB0 : 0 ≤ B := by have := (ha 0).2.1; have := hB 0; simp at this; linarith
    set t := s / β; set M := B / (u - 1)
    have ht0 : 0 < t := by positivity
    let Ssum : ℕ → ℝ := fun N => ∑ k ∈ range N, a k * t ^ k
    have hterm_pos (k : ℕ) : 0 < a k * t ^ k := mul_pos (by linarith [(ha k).2.1]) (pow_pos ht0 k)
    have hS_upper (N : ℕ) : Ssum N ≤ M * u ^ N := by
      have hrt : r₁ * t ≤ u := by dsimp [t, u]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      have hu1 : 1 < u := by dsimp [u]; nlinarith
      calc Ssum N ≤ ∑ k ∈ range N, B * u ^ k := sum_le_sum fun k _ =>
            calc a k * t ^ k ≤ (B * r₁ ^ k) * t ^ k := by gcongr; exact hB k
              _ = B * (r₁ * t) ^ k := by rw [mul_assoc, ← mul_pow]
              _ ≤ B * u ^ k := by gcongr
        _ = B * ((u ^ N - 1) / (u - 1)) := by rw [← mul_sum, geom_sum_eq hu1.ne']
        _ ≤ M * u ^ N := by dsimp [M]; rw [← mul_div_assoc, div_mul_eq_mul_div]; gcongr; linarith
    obtain ⟨k₀, hk₀⟩ : ∃ k, 1 / ε * (1 / t) ^ k < a k := by
      by_contra hall; push Not at hall
      have h1 : β ≤ 1 / t := csInf_le ⟨1, hAlb⟩ ⟨by positivity, 1 / ε, hall⟩
      rw [show 1 / t = β / s by simp [t], le_div_iff₀ (by linarith)] at h1; nlinarith
    have hN₀ : 1 / ε ≤ Ssum (k₀ + 1) := by
      rw [one_div t, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos ht0 k₀)] at hk₀
      exact hk₀.le.trans (single_le_sum (fun j _ => (hterm_pos j).le) (mem_range.mpr (Nat.lt_succ_self k₀)))
    have hS0pos : 0 < Ssum (k₀ + 1) := lt_of_lt_of_le (by positivity) hN₀
    obtain ⟨N, hNge, hNlt⟩ : ∃ N, k₀ + 1 ≤ N ∧ a N * t ^ N < 4 * ε * Ssum N := by
      by_contra hall; push Not at hall
      have hgrow (j : ℕ) : (1 + 4 * ε) ^ j * Ssum (k₀ + 1) ≤ Ssum (k₀ + 1 + j) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show Ssum (k₀ + 1 + (j + 1)) = Ssum (k₀ + 1 + j) + a (k₀ + 1 + j) * t ^ (k₀ + 1 + j) by
            rw [← add_assoc]; exact sum_range_succ _ _, pow_succ']
          nlinarith [hall (k₀ + 1 + j) (Nat.le_add_right _ j)]
      have hle : 1 + 4 * ε ≤ u := le_of_eventually_pow_le_const_mul_pow (C := M * u ^ (k₀ + 1) / Ssum (k₀ + 1)) (by positivity)
        (Eventually.of_forall fun j => by
          have h := (hgrow j).trans (hS_upper (k₀ + 1 + j))
          rw [pow_add] at h; rw [div_mul_eq_mul_div, le_div_iff₀ hS0pos]; nlinarith)
      dsimp [u, s] at hle; nlinarith
    have hSN : 1 / ε ≤ Ssum N := hN₀.trans (sum_le_sum_of_subset_of_nonneg (range_mono hNge) fun k _ _ => (hterm_pos k).le)
    have hSNpos : 0 < Ssum N := lt_of_lt_of_le (by positivity) hSN
    let g : S → ℝ := ∑ k ∈ range N, (a k * t ^ k / Ssum N) • seq k
    have hg_mem : g ∈ C := hCconvex.sum_mem (fun k _ => div_nonneg (hterm_pos k).le hSNpos.le)
      (by rw [← sum_div, div_self hSNpos.ne']) (fun k _ => (ha k).1)
    refine ⟨g, hg_mem, fun x => ?_⟩
    set q := a N * t ^ N / Ssum N; set r0 := 1 / Ssum N
    have htele : t * g (z * x) - g x = q * seq N x - r0 * seq 0 x := by
      have ha_seq (k : ℕ) (y : S) : a k * t ^ k / Ssum N * seq k y = t ^ k * f₀ (z ^ k * y) / Ssum N := by
        dsimp [seq]; have : a k ≠ 0 := by linarith [(ha k).2.1]
        field_simp
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ha_seq, mul_sum,
        show ∀ k, t * (t ^ k * f₀ (z ^ k * (z * x)) / Ssum N) = t ^ (k + 1) * f₀ (z ^ (k + 1) * x) / Ssum N from
          fun k => by rw [← mul_assoc (z ^ k) z x, ← pow_succ z, pow_succ t]; ring]
      rw [← sum_sub_distrib, sum_range_sub (fun k => t ^ k * f₀ (z ^ k * x) / Ssum N) N, ← ha_seq N x, ← ha_seq 0 x]
      simp [a, hC1 f₀ hf₀, q, r0]
    have hq : q ≤ 4 * ε := ((div_lt_iff₀ hSNpos).mpr hNlt).le
    have hinv : r0 ≤ ε := (one_div_le hSNpos hε0).mpr hSN
    have hβs : 0 < β / s ∧ β / s ≤ β := ⟨by positivity, div_le_self (by linarith) hs1.le⟩
    have hgx := hCbnd g hg_mem x; have h0x := hCbnd (seq 0) (ha 0).1 x; have hNx := hCbnd (seq N) (ha N).1 x
    have hrew : g (z * x) - β * g x = (β / s) * (q * seq N x - r0 * seq 0 x - ε * g x) := by
      dsimp [t] at htele; field_simp [show s ≠ 0 by linarith] at htele ⊢; dsimp [s]; linear_combination htele
    have hinner : |q * seq N x - r0 * seq 0 x - ε * g x| ≤ 4 * ε * R x :=
      abs_le.mpr ⟨by nlinarith [mul_nonneg (div_nonneg (hterm_pos N).le hSNpos.le) hNx.1,
                      mul_le_mul hinv h0x.2 h0x.1 hε0.le],
                  by nlinarith [mul_nonneg (by positivity : 0 ≤ r0) h0x.1,
                      mul_le_mul hq hNx.2 hNx.1 (by positivity)]⟩
    rw [hrew, abs_mul, abs_of_pos hβs.1]; nlinarith [mul_nonneg hε0.le (hgx.1.trans hgx.2)]
  choose g hg_mem hg_bound using happrox
  obtain ⟨f, hfC, hfcl⟩ := hCcompact (f := map g atTop) (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hg_mem)))
  have hfβ (x : S) : f (z * x) = β * f x :=
    sub_eq_zero.mp (eq_of_nhds_neBot ((hfcl.map ((continuous_apply (z * x)).sub
      (continuous_const.mul (continuous_apply x))).continuousAt tendsto_map).mono
      (squeeze_zero_norm (f := fun n => g n (z * x) - β * g n x) (fun n => hg_bound n x)
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 * β * R x)))))
  exact ⟨f, hfC, fun x => by rw [show f z = β by simpa [hC1 f hfC] using hfβ 1, hfβ x]⟩

private lemma catalytic_obstruction {d k : ℕ} (D s : PrimitiveClass) (m : ℕ) (hd : 2 ≤ d)
    (hk : (k : ℝ) < (d : ℝ) ^ exactRankExponent) (hm : 0 < m)
    (hcat : (D : TensorClass) + m + matrixClass d * s ≤ D + k * s) : False := by
  have hiter {A B : TensorClass} (h : (D : TensorClass) + A ≤ D + B) (q : ℕ) :
      (D : TensorClass) + q * A ≤ D + q * B := by
    induction q with
    | zero => simp
    | succ q ih =>
      calc _ = ((D : TensorClass) + A) + q * A := by push_cast; ring
        _ ≤ ((D : TensorClass) + q * A) + B := (add_mono h le_rfl).trans_eq (by ring)
        _ ≤ _ := (add_mono ih le_rfl).trans_eq (by push_cast; ring)
  set C := rank (D : TensorClass)
  by_cases hs : s = 0
  · subst s
    have hle : (((C + 1) * m : ℕ) : TensorClass) ≤ (D : TensorClass) := by
      rw [Nat.cast_mul]
      exact le_trans (by simpa only [zero_add] using add_mono (zero_le (D : TensorClass)) le_rfl)
        (by simpa only [mul_zero, add_zero] using hiter (by simpa only [ZeroMemClass.coe_zero, mul_zero, add_zero] using hcat :
          (D : TensorClass) + m ≤ D + 0) (C + 1))
    have hr : (C + 1) * m ≤ C := by simpa only [rank_natCast] using rank_mono hle
    have := Nat.le_mul_of_pos_right (C + 1) hm; omega
  · have hs1 : 1 ≤ (s : TensorClass) := s.2.resolve_left fun h => hs (Subtype.ext h)
    have hcat' : (D : TensorClass) + matrixClass d * (s : TensorClass) ≤ D + k * (s : TensorClass) :=
      le_trans (by simpa only [add_zero] using add_mono (add_mono le_rfl (zero_le (m : TensorClass))) le_rfl) hcat
    have hD : (D : TensorClass) ≤ C * (s : TensorClass) :=
      (le_rank _).trans (by simpa only [mul_one] using mul_mono le_rfl hs1)
    have hpow_cat (n j : ℕ) :
        (n : TensorClass) ^ j * matrixClass d ^ j * (s : TensorClass) ≤ ((n * k + C : ℕ) : TensorClass) ^ j * s := by
      set N : TensorClass := ((n * k + C : ℕ) : TensorClass)
      have habs : (n : TensorClass) * matrixClass d * s ≤ N * s :=
        calc _ = 0 + (n : TensorClass) * (matrixClass d * s) := by ring
          _ ≤ (D : TensorClass) + n * (matrixClass d * s) := add_mono (zero_le _) le_rfl
          _ ≤ (D : TensorClass) + n * (k * s) := hiter hcat' n
          _ ≤ _ := (add_mono hD le_rfl).trans_eq (by dsimp [N]; push_cast; ring)
      induction j with
      | zero => simp
      | succ j ih =>
        calc _ = ((n : TensorClass) ^ j * matrixClass d ^ j) * ((n : TensorClass) * matrixClass d * s) := by ring
          _ ≤ N * ((n : TensorClass) ^ j * matrixClass d ^ j * s) := (mul_mono le_rfl habs).trans_eq (by ring)
          _ ≤ _ := (mul_mono le_rfl ih).trans_eq (by ring)
    let ν := exactRankExponent
    have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) exactRankExponent_lower
    have hlin (n : ℕ) (hn : 1 ≤ n) : (d : ℝ) ^ ν * (n : ℝ) ≤ (n : ℝ) * k + C := by
      set N := n * k + C
      have hslack (δ : ℝ) (hδ : 0 < δ) : (d : ℝ) ^ ν * (n : ℝ) ^ (ν / (ν + δ)) ≤ (N : ℝ) := by
        set τ := ν + δ; have hτ : 0 < τ := add_pos hνpos hδ
        obtain ⟨u, hu, huR⟩ := exists_exactMatrixRank_lt_rpow (lt_add_of_pos_right ν hδ)
        have hu1 : (1 : ℝ) < u := by exact_mod_cast (show 1 < u by omega)
        have hu0 : (0 : ℝ) < u := zero_lt_one.trans hu1
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
        have hlog : (u : ℝ) ^ logb (u : ℝ) (n : ℝ) = n := rpow_logb hu0 hu1.ne' hn0
        apply le_of_eventually_pow_le_const_mul_pow (C := (u : ℝ) ^ ν * rank (s : TensorClass)) (Nat.cast_nonneg _)
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
        let x := (j : ℝ) * logb (u : ℝ) (n : ℝ) / τ; let l := ⌊x⌋₊
        have hx : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (logb_nonneg hu1 hn1)) hτ.le
        have hRu : exactMatrixRank u ^ l ≤ n ^ j := by
          exact_mod_cast calc (exactMatrixRank u : ℝ) ^ l ≤ ((u : ℝ) ^ τ) ^ l := pow_le_pow_left₀ (Nat.cast_nonneg _) huR.le l
            _ = (u : ℝ) ^ (τ * (l : ℝ)) := by rw [← rpow_natCast, ← rpow_mul hu0.le]
            _ ≤ (u : ℝ) ^ (τ * x) := rpow_le_rpow_of_exponent_le hu1.le (mul_le_mul_of_nonneg_left (Nat.floor_le hx) hτ.le)
            _ = (n : ℝ) ^ j := by rw [show τ * x = logb (u : ℝ) (n : ℝ) * j by dsimp [x]; field_simp, rpow_mul hu0.le, hlog, rpow_natCast]
        have hsize : (n : ℝ) ^ ((j : ℝ) / τ) ≤ (u : ℝ) * (u ^ l : ℕ) :=
          calc (n : ℝ) ^ ((j : ℝ) / τ) = (u : ℝ) ^ x := by rw [← hlog, ← rpow_mul hu0.le]; congr 1; dsimp [x]; ring
            _ ≤ (u : ℝ) ^ ((l : ℝ) + 1) := rpow_le_rpow_of_exponent_le hu1.le (Nat.lt_floor_add_one x).le
            _ = (u : ℝ) * (u ^ l : ℕ) := by rw [rpow_add hu0, rpow_natCast, rpow_one, Nat.cast_pow, mul_comm]
        have hpow_le : ∀ {a b : TensorClass}, a ≤ b → ∀ t, a ^ t ≤ b ^ t := fun h t => by
          induction t with | zero => simp | succ t ih => rw [pow_succ, pow_succ]; exact mul_mono ih h
        have hMg : matrixClass (u ^ l) ≤ (n : TensorClass) ^ j := by
          rw [matrixClass_pow]; obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hRu
          refine (hpow_le (by simpa only [matrixClass, rank_classOf, exactMatrixRank] using le_rank (matrixClass u)) l).trans ?_
          rw [← Nat.cast_pow, ← Nat.cast_pow, hq, Nat.cast_add]
          simpa only [add_zero, exactMatrixRank] using add_mono le_rfl (zero_le (q : TensorClass))
        set M := d ^ j * u ^ l
        have hcmp : matrixClass M ≤ (N : TensorClass) ^ j * s :=
          calc matrixClass M = matrixClass d ^ j * matrixClass (u ^ l) := by rw [matrixClass_mul, matrixClass_pow]
            _ ≤ matrixClass d ^ j * (n : TensorClass) ^ j := mul_mono le_rfl hMg
            _ ≤ ((n : TensorClass) ^ j * matrixClass d ^ j) * s := (mul_mono le_rfl hs1).trans_eq' (by ring)
            _ ≤ _ := hpow_cat n j
        have hrank : exactMatrixRank M ≤ rank (s : TensorClass) * N ^ j := by
          have h1 := rank_mono hcmp; rw [matrixClass, rank_classOf, ← Nat.cast_pow] at h1
          exact h1.trans (by simpa only [rank_natCast, mul_comm] using rank_mul_le ((N ^ j : ℕ) : TensorClass) s)
        have hdu2 : 2 ≤ M := (hd.trans (Nat.le_self_pow (by omega) d)).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) l))
        have hlow : (M : ℝ) ^ ν ≤ exactMatrixRank M :=
          (le_logb_iff_rpow_le (by exact_mod_cast (show 1 < M by omega))
            (by exact_mod_cast exactMatrixRank_pos (by omega))).mp
            (csInf_le ⟨2, fun _ ⟨_, h, e⟩ => e ▸ exactMatrixRank_logb_lower h⟩ ⟨_, hdu2, rfl⟩)
        calc ((d : ℝ) ^ ν * (n : ℝ) ^ (ν / τ)) ^ j
            = ((d ^ j : ℕ) : ℝ) ^ ν * ((n : ℝ) ^ ((j : ℝ) / τ)) ^ ν := by
              rw [mul_pow, rpow_pow_comm (Nat.cast_nonneg d), ← rpow_natCast ((n : ℝ) ^ (ν / τ)) j, ← rpow_mul hn0.le, ← rpow_mul hn0.le, Nat.cast_pow]; congr 2; ring
          _ ≤ ((d ^ j : ℕ) : ℝ) ^ ν * ((u : ℝ) * (u ^ l : ℕ)) ^ ν := by gcongr
          _ = (u : ℝ) ^ ν * (M : ℝ) ^ ν := by
              simp only [M, Nat.cast_mul, mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
          _ ≤ (u : ℝ) ^ ν * (exactMatrixRank M : ℝ) := by gcongr
          _ ≤ (u : ℝ) ^ ν * ((rank (s : TensorClass) : ℝ) * (N : ℝ) ^ j) := by gcongr; exact_mod_cast hrank
          _ = ((u : ℝ) ^ ν * rank (s : TensorClass)) * (N : ℝ) ^ j := by ring
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hcont : ContinuousAt (fun δ : ℝ => (d : ℝ) ^ ν * (n : ℝ) ^ (ν / (ν + δ))) 0 :=
        continuousAt_const.mul ((continuousAt_const_rpow hn0.ne').comp
          (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)))
      have hle := le_of_tendsto' (hcont.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat) fun m => hslack _ (by positivity)
      simpa [div_self hνpos.ne', N, Nat.cast_add, Nat.cast_mul] using hle
    obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) / ((d : ℝ) ^ ν - k))
    have := hlin (n + 1) (Nat.succ_pos n); push_cast at this
    nlinarith [(div_lt_iff₀ (sub_pos.mpr hk)).mp hn]

theorem exists_detecting_character {d k : ℕ} (hd : 2 ≤ d)
    (hk : (k : ℝ) < (d : ℝ) ^ exactRankExponent) :
    ∃ χ : Character, (k : ℝ) ≤ χ.value (matrixMultiplicationTensor d d d) := by
  let dP : PrimitiveClass := ⟨matrixClass d, Or.inr <| by
    let i : Fin d := ⟨0, by omega⟩
    exact (classOf_le_iff _ _).mpr ⟨fun _ u => if u = (i, i) then 1 else 0,
      fun _ v => if v = (i, i) then 1 else 0, fun _ w => if w = (i, i) then 1 else 0,
      by funext a b c; simp only [Tensor.restrict, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          sum_ite_eq']; simp [Tensor.matrixCoefficients]⟩⟩
  let R (x : PrimitiveClass) : ℕ := rank (x : TensorClass)
  let ev : (PrimitiveClass →₀ ℕ) →+ PrimitiveClass :=
    { toFun := fun v => v.sum fun x r => r • x
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => zero_nsmul _) (fun _ _ _ => add_nsmul _ _ _) }
  have hev_single (x : PrimitiveClass) (r : ℕ) : ev (Finsupp.single x r) = r • x := by simp [ev]
  let Con := { c : (PrimitiveClass →₀ ℕ) × (PrimitiveClass →₀ ℕ) × PrimitiveClass //
    ev c.2.1 + dP * c.2.2 ≤ ev c.1 + (k : PrimitiveClass) * c.2.2 }
  let lin (f : PrimitiveClass → ℝ) (v : PrimitiveClass →₀ ℕ) : ℝ := v.sum fun x r => (r : ℝ) * f x
  let K₀ : Set (PrimitiveClass → ℝ) := {f | ∀ x, 0 ≤ f x ∧ f x ≤ R x} ∩ {f | f 1 = 1}
  have hK₀ : IsCompact K₀ := (isCompact_pi_infinite fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x)).inter_right
    (isClosed_eq (continuous_apply 1) continuous_const)
  let t (c : Con) : Set (PrimitiveClass → ℝ) := {f | lin f c.1.2.1 ≤ lin f c.1.1}
  have ht (c : Con) : IsClosed (t c) := isClosed_le
    (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))
    (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))
  have hfin (F : Finset Con) : (K₀ ∩ ⋂ c ∈ F, t c).Nonempty := by
    let H : Finset PrimitiveClass := insert 1 (F.biUnion fun c => c.1.1.support ∪ c.1.2.1.support)
    have h1H : (1 : PrimitiveClass) ∈ H := mem_insert_self _ _
    let cs : F ⊕ (Bool × H) → Con
      | .inl c => c
      | .inr (false, x) => ⟨(Finsupp.single x.1 1, 0, 0), by simp [hev_single]; exact zero_le (x.1 : TensorClass)⟩
      | .inr (true, x) => ⟨(Finsupp.single 1 (R x.1), Finsupp.single x.1 1, 0), by simp [hev_single, nsmul_eq_mul]; exact le_rank (x.1 : TensorClass)⟩
    have hsupp (i : F ⊕ (Bool × H)) : (cs i).1.1.support ⊆ H ∧ (cs i).1.2.1.support ⊆ H := by
      rcases i with c | ⟨b, x⟩
      · constructor <;> intro a ha <;> exact mem_insert_of_mem (mem_biUnion.mpr ⟨c, c.2, mem_union.mpr (by tauto)⟩)
      · cases b <;> constructor <;> intro a ha <;>
          simp only [cs, Finsupp.support_zero, Finset.notMem_empty] at ha <;>
          rw [mem_singleton.mp (Finsupp.support_single_subset ha)] <;> first | exact x.2 | exact h1H
    let A : F ⊕ (Bool × H) → H → ℤ := fun i j => ((cs i).1.1 j : ℤ) - ((cs i).1.2.1 j : ℤ)
    rcases farkas_int A ⟨1, h1H⟩ with ⟨m, hm, n, hn⟩ | ⟨y, hy1, hyA⟩
    · exfalso
      have heq_fn : (∑ i, n i • (cs i).1.1) + m • Finsupp.single (1 : PrimitiveClass) 1 = ∑ i, n i • (cs i).1.2.1 := by
        ext x
        simp only [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        by_cases hx : x ∈ H
        · have hj := hn ⟨x, hx⟩; simp only [A, mul_sub, sum_sub_distrib, Subtype.mk.injEq] at hj
          zify; split_ifs at hj ⊢ <;> grind
        · simp [show (1 : PrimitiveClass) ≠ x from fun h => hx (h ▸ h1H),
            fun i => Finsupp.notMem_support_iff.mp fun h => hx ((hsupp i).1 h),
            fun i => Finsupp.notMem_support_iff.mp fun h => hx ((hsupp i).2 h)]
      have hev := congrArg ev heq_fn
      simp only [map_add, map_sum, map_nsmul, hev_single, nsmul_eq_mul, Nat.cast_one, mul_one] at hev
      let D := ∑ i, (n i : PrimitiveClass) * ev (cs i).1.1
      let s := ∑ i, (n i : PrimitiveClass) * (cs i).1.2.2
      have hXY : ∑ i, (n i : PrimitiveClass) * (ev (cs i).1.2.1 + dP * (cs i).1.2.2) ≤
          ∑ i, (n i : PrimitiveClass) * (ev (cs i).1.1 + (k : PrimitiveClass) * (cs i).1.2.2) := by
        induction (univ : Finset (F ⊕ (Bool × H))) using Finset.induction_on with
        | empty => simp
        | @insert i s' hi ih =>
          rw [sum_insert hi, sum_insert hi]; exact add_mono (mul_mono le_rfl (cs i).2) ih
      refine catalytic_obstruction D s m hd hk hm (by
        change D + (m : PrimitiveClass) + dP * s ≤ D + (k : PrimitiveClass) * s
        convert hXY using 1
        · rw [show D + (m : PrimitiveClass) = ∑ i, (n i : PrimitiveClass) * ev (cs i).1.2.1 from hev, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        · rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring)
    · let f : PrimitiveClass → ℝ := fun x => if hx : x ∈ H then y ⟨x, hx⟩ else 0
      have hsum_eq (v : PrimitiveClass →₀ ℕ) (hv : v.support ⊆ H) : lin f v = ∑ j : H, y j * (v j : ℝ) := by
        dsimp [lin]; rw [Finsupp.sum, sum_subset hv (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]), ← sum_coe_sort H]
        exact sum_congr rfl fun j _ => by simp [f, j.2, mul_comm]
      have hcp (i : F ⊕ (Bool × H)) : lin f (cs i).1.2.1 ≤ lin f (cs i).1.1 := sub_nonneg.mp <| by
        rw [hsum_eq _ (hsupp i).1, hsum_eq _ (hsupp i).2, ← sum_sub_distrib]
        simpa only [A, Int.cast_sub, Int.cast_natCast, mul_sub] using hyA i
      have hf1 : f 1 = 1 := by simp [f, h1H, hy1]
      refine ⟨f, ⟨fun x => ?_, hf1⟩, by simp only [mem_iInter]; exact fun c hc => hcp (.inl ⟨c, hc⟩)⟩
      by_cases hx : x ∈ H
      · exact ⟨by simpa [cs, lin] using hcp (.inr (false, ⟨x, hx⟩)),
               by simpa [cs, lin, hf1] using hcp (.inr (true, ⟨x, hx⟩))⟩
      · simp [f, hx]
  let K : Set (PrimitiveClass → ℝ) := K₀ ∩ ⋂ c : Con, t c
  have hKcompact : IsCompact K := hK₀.inter_right (isClosed_iInter ht)
  have hne : K.Nonempty := hK₀.inter_iInter_nonempty t ht hfin
  have hK1 {f : PrimitiveClass → ℝ} (hf : f ∈ K) : f 1 = 1 := hf.1.2
  have hKconvex : Convex ℝ K := fun f hf g hg a b ha hb hab =>
    ⟨⟨fun x => ⟨by simp; nlinarith [(hf.1.1 x).1, (hg.1.1 x).1], by simp; nlinarith [(hf.1.1 x).2, (hg.1.1 x).2]⟩,
      by simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hK1 hf, hK1 hg]; linarith⟩,
     mem_iInter.mpr fun c => by
      have hc (v : PrimitiveClass →₀ ℕ) : lin (a • f + b • g) v = a * lin f v + b * lin g v := by
        simp only [lin, Finsupp.sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ => by ring
      have hf' : lin f c.1.2.1 ≤ lin f c.1.1 := mem_iInter.mp hf.2 c
      have hg' : lin g c.1.2.1 ≤ lin g c.1.1 := mem_iInter.mp hg.2 c
      show lin (a • f + b • g) c.1.2.1 ≤ lin (a • f + b • g) c.1.1; rw [hc, hc]; nlinarith⟩
  have hzero {f : PrimitiveClass → ℝ} (hf : f ∈ K) : f 0 = 0 := by
    have h : f 0 ≤ 0 := by simpa [t, lin] using mem_iInter.mp hf.2 ⟨(0, Finsupp.single 0 1, 0), by simp [hev_single]⟩
    linarith [(hf.1.1 0).1]
  have h1le {f : PrimitiveClass → ℝ} (hf : f ∈ K) {z : PrimitiveClass} (hz : z ≠ 0) : 1 ≤ f z := by
    simpa [t, lin, hK1 hf] using mem_iInter.mp hf.2
      ⟨(Finsupp.single z 1, Finsupp.single 1 1, 0), by simp only [hev_single, one_smul, mul_zero, add_zero]; exact z.2.resolve_left fun h => hz (Subtype.ext h)⟩
  have hrescale {f : PrimitiveClass → ℝ} (hf : f ∈ K) {z : PrimitiveClass} (hz : z ≠ 0) : (fun x => f (z * x) / f z) ∈ K := by
    have hfz : 0 < f z := zero_lt_one.trans_le (h1le hf hz)
    have hev_map (v : PrimitiveClass →₀ ℕ) : ev (v.mapDomain (z * ·)) = z * ev v := by
      dsimp [ev]; rw [Finsupp.sum_mapDomain_index zero_nsmul add_nsmul,
        Finsupp.sum, Finsupp.sum, mul_sum]; exact sum_congr rfl fun _ _ => by simp [nsmul_eq_mul]; ring
    have hsum_map (v : PrimitiveClass →₀ ℕ) : lin (fun x => f (z * x) / f z) v = lin f (v.mapDomain (z * ·)) / f z := by
      dsimp [lin]; rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
        Finsupp.sum, Finsupp.sum, sum_div]; exact sum_congr rfl fun _ _ => by ring
    refine ⟨⟨fun x => ⟨div_nonneg (hf.1.1 _).1 hfz.le, (div_le_iff₀ hfz).mpr <| by
        simpa [t, lin, mul_comm] using mem_iInter.mp hf.2 ⟨(Finsupp.single z (R x), Finsupp.single (z * x) 1, 0), by
          simp [hev_single, nsmul_eq_mul]; rw [mul_comm]; exact mul_mono (le_rank (x : TensorClass)) le_rfl⟩⟩,
      by simp [mul_one, hfz.ne']⟩, mem_iInter.mpr fun c => ?_⟩
    have hc' : lin f (c.1.2.1.mapDomain (z * ·)) ≤ lin f (c.1.1.mapDomain (z * ·)) :=
      mem_iInter.mp hf.2 ⟨(c.1.1.mapDomain (z * ·), c.1.2.1.mapDomain (z * ·), z * c.1.2.2), by
        rw [hev_map, hev_map, show dP * (z * c.1.2.2) = z * (dP * c.1.2.2) by ring,
          show (k : PrimitiveClass) * (z * c.1.2.2) = z * ((k : PrimitiveClass) * c.1.2.2) by ring, ← mul_add, ← mul_add]
        exact mul_mono le_rfl c.2⟩
    show lin _ c.1.2.1 ≤ lin _ c.1.1; rw [hsum_map, hsum_map]; exact div_le_div_of_nonneg_right hc' hfz.le
  let F : PrimitiveClass → Set (PrimitiveClass → ℝ) := fun z => {f | ∀ x, f (z * x) = f z * f x}
  have hFclosed (z : PrimitiveClass) : IsClosed (F z) := by
    simp only [F, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_apply (z * x)) ((continuous_apply z).mul (continuous_apply x))
  have hFfinite (t' : Finset PrimitiveClass) : (K ∩ ⋂ z ∈ t', F z).Nonempty := by
    have hslice : ∃ C : Set (PrimitiveClass → ℝ), C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
        (∀ z : PrimitiveClass, z ≠ 0 → MapsTo (fun f x => f (z * x) / f z) C C) ∧
        ∀ f ∈ C, ∀ z ∈ t', ∀ x, f (z * x) = f z * f x := by
      induction t' using Finset.induction_on with
      | empty => exact ⟨K, Subset.rfl, hne, hKcompact, hKconvex, fun _ hz _ hf => hrescale hf hz, by simp⟩
      | @insert z t' _ ih =>
        obtain ⟨C, hCK, hCne, hCcomp, hCconv, hCmap, hCt⟩ := ih
        by_cases hz : z = 0
        · subst hz; exact ⟨C, hCK, hCne, hCcomp, hCconv, hCmap, fun f hf w hw x => by
            rcases mem_insert.mp hw with rfl | hwt
            · simp [hzero (hCK hf)]
            · exact hCt f hf w hwt x⟩
        · obtain ⟨g, hgC, hgmul⟩ := exists_fixedPoint_normalizedTranslate hCcomp hCconv hCne
            (fun _ hf => (hCK hf).1.1) (fun _ hf => hK1 (hCK hf)) (fun _ hf => h1le (hCK hf) hz) (hCmap z hz)
          refine ⟨C ∩ {f | ∀ x, f (z * x) = g z * f x}, inter_subset_left.trans hCK, ⟨g, hgC, hgmul⟩,
            hCcomp.inter_right (by rw [ofPred_forall]; exact isClosed_iInter fun x => isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))),
            hCconv.inter (fun f₁ hf₁ f₂ hf₂ a b _ _ _ x => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf₁ x, hf₂ x]; ring),
            fun w hw f hf => ⟨hCmap w hw hf.1, fun x => by
              dsimp only; rw [show w * (z * x) = z * (w * x) by ac_rfl, hf.2 (w * x)]; ring⟩,
            fun f hf w hw x => ?_⟩
          rcases mem_insert.mp hw with rfl | hwt
          · rw [show f w = g w by simpa [hK1 (hCK hf.1)] using hf.2 1]; exact hf.2 x
          · exact hCt f hf.1 w hwt x
    obtain ⟨C, hCK, ⟨f, hf⟩, _, _, _, hCt⟩ := hslice
    exact ⟨f, hCK hf, by simp only [mem_iInter]; exact fun z hz => hCt f hf z hz⟩
  obtain ⟨f, hf, hfmul'⟩ := hKcompact.inter_iInter_nonempty F hFclosed hFfinite
  have hfmul : ∀ x y, f (x * y) = f x * f y := fun x y => mem_iInter.mp hfmul' x y
  have hf1 : f 1 = 1 := hK1 hf
  have hfc (c : Con) : lin f c.1.2.1 ≤ lin f c.1.1 := mem_iInter.mp hf.2 c
  have hfadd (x y : PrimitiveClass) : f (x + y) = f x + f y := by
    have h₁ := hfc ⟨(Finsupp.single (x + y) 1, Finsupp.single x 1 + Finsupp.single y 1, 0), by simp [hev_single]⟩
    have h₂ := hfc ⟨(Finsupp.single x 1 + Finsupp.single y 1, Finsupp.single (x + y) 1, 0), by simp [hev_single]⟩
    have hpa : lin f (Finsupp.single x 1 + Finsupp.single y 1) = f x + f y := by
      dsimp [lin]; rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]; simp
    simp [lin, hpa] at h₁ h₂; linarith
  have hfmono {x y : PrimitiveClass} (h : x ≤ y) : f x ≤ f y := by
    simpa [lin] using hfc ⟨(Finsupp.single y 1, Finsupp.single x 1, 0), by simpa [hev_single] using h⟩
  let stab (x : TensorClass) : PrimitiveClass := ⟨x + 1, Or.inr (by simpa only [zero_add] using add_mono (zero_le x) le_rfl)⟩
  let ψ : TensorClass →+ ℝ :=
    { toFun := fun x => f (stab x) - 1
      map_zero' := by rw [show stab 0 = 1 from Subtype.ext (zero_add 1), hf1, sub_self]
      map_add' := fun x y => by
        have h := congrArg f (Subtype.ext (show (x + y + 1) + 1 = (x + 1) + (y + 1) by ring) : stab (x + y) + 1 = stab x + stab y)
        simp only [hfadd, hf1] at h; linarith }
  have hψm : Monotone ψ := fun _ _ hxy => sub_le_sub_right (hfmono (add_mono hxy le_rfl)) 1
  refine ⟨⟨fun T => ψ (classOf T), fun T => by simpa only [ψ.map_zero] using hψm (zero_le _),
    by change f (stab 1) - 1 = 1; rw [show stab 1 = 1 + 1 from Subtype.ext rfl, hfadd, hf1]; ring,
    fun T => by rw [classOf_directSum, map_sum],
    fun T S => by
      rw [classOf_product]; generalize classOf T = a; generalize classOf S = b
      change f (stab (a * b)) - 1 = (f (stab a) - 1) * (f (stab b) - 1)
      have h := congrArg f (Subtype.ext (show (a * b + 1) + (a + 1) + (b + 1) = (a + 1) * (b + 1) + 1 + 1 by ring) :
        stab (a * b) + stab a + stab b = stab a * stab b + 1 + 1)
      simp only [hfadd, hfmul, hf1] at h; nlinarith,
    fun T A B C => hψm ((classOf_le_iff _ _).mpr ⟨A, B, C, rfl⟩)⟩, ?_⟩
  change (k : ℝ) ≤ f (stab (dP : TensorClass)) - 1
  rw [show stab (dP : TensorClass) = dP + 1 from Subtype.ext rfl, hfadd, hf1, add_sub_cancel_right]
  simpa [lin, hf1] using hfc ⟨(Finsupp.single dP 1, Finsupp.single 1 k, 1), by simp [hev_single, nsmul_eq_mul, add_comm]⟩

end
end OAI.MatrixMultiplication.AuxiliarySeparation
