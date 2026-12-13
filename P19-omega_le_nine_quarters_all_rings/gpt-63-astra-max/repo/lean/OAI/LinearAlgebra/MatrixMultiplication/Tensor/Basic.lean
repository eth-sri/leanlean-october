module

/-
Adapted from the OpenAI matrix multiplication formalization and its all-fields
and integral extensions. Released under the Apache 2.0 license.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Coefficient tensors and exact finite rank

Tensors are finite arrays. All equalities, including that in `Decomposition`,
are coefficient identities. We use commutative coefficients here; the
*inputs* of the resulting programs need not commute.
-/

public section
@[expose] noncomputable section

namespace OAI.MatrixMultiplication
variable {K X Y Z U V W : Type} [CommSemiring K]

namespace Foundation

abbrev Tensor (K X Y Z : Type) := X → Y → Z → K

namespace Tensor

variable (T : Tensor K X Y Z)

def Decomposition (I : Type) [Fintype I] : Prop :=
  ∃ (a : I → X → K) (b : I → Y → K) (c : I → Z → K),
    ∀ x y z, T x y z = ∑ i, a i x * b i y * c i z

abbrev Entry (n : ℕ) := Fin n × Fin n

def matrixTensor (n : ℕ) : Tensor K (Entry n) (Entry n) (Entry n) :=
  fun x y z => if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

/-- Apply three independent matrices to the tensor. Summing over triples lets
composition of restrictions use a single `sum_comm`. -/
def restrict [Fintype X] [Fintype Y] [Fintype Z]
    (f : Matrix U X K) (g : Matrix V Y K) (h : Matrix W Z K) : Tensor K U V W :=
  fun i j k => ∑ p : X × Y × Z, f i p.1 * (g j p.2.1 * h k p.2.2) * T p.1 p.2.1 p.2.2

def product (S : Tensor K U V W) : Tensor K (X × U) (Y × V) (Z × W) :=
  fun x y z => T x.1 y.1 z.1 * S x.2 y.2 z.2

/-- Position-wise product. A constant word is a tensor power. -/
def word {n : ℕ} (T : Fin n → Tensor K X Y Z) : Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z) :=
  fun x y z => ∏ i, T i (x i) (y i) (z i)

abbrev power (n : ℕ) := word (fun _ : Fin n => T)

end Tensor
end Foundation

/-! ## Tensor monoid

Using actual finite coordinate types in a presentation makes all operations
compute on representatives. The order is linear restriction, so a tensor
is below the `r`-fold diagonal exactly when it has a decomposition into
`r` simple tensors.
-/

namespace AuxiliarySeparation
open Foundation Tensor Classical

namespace TensorMonoid
open scoped Kronecker
open Finset hiding restrict

structure Presentation (K : Type) where
  (X Y Z : Type)
  [fx : Fintype X] [fy : Fintype Y] [fz : Fintype Z]
  t : Tensor K X Y Z

attribute [instance] Presentation.fx Presentation.fy Presentation.fz

instance : LE (Presentation K) :=
  ⟨fun A B => ∃ f g h, A.t = B.t.restrict f g h⟩

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

variable (T : Tensor K X Y Z) {S : Tensor K U V W}

abbrev rep : Presentation K := ⟨X, Y, Z, T⟩

theorem select (f : U → X) (g : V → Y) (h : W → Z)
    (e : ∀ x y z, S x y z = T (f x) (g y) (h z)) : rep S ≤ rep T := by
  refine ⟨fun i => Pi.single (f i) 1, fun i => Pi.single (g i) 1, fun i => Pi.single (h i) 1, ?_⟩
  funext i j k
  simp [Pi.single_apply, rep, e, restrict, Fintype.sum_prod_type, ite_mul, mul_ite]

instance : Preorder (Presentation K) where
  le_refl A := select A.t id id id (fun _ _ _ => rfl)
  le_trans A B C := by
    rintro ⟨f, g, h, p⟩ ⟨a, b, c, q⟩
    refine ⟨f * a, g * b, h * c, ?_⟩
    rw [p, q]
    funext i j k
    simp only [restrict, Matrix.mul_apply, sum_mul_sum]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, mul_comm, mul_left_comm, mul_assoc]

variable {A B C D : Presentation K}

theorem times : A ≤ B → C ≤ D → rep (product A.t C.t) ≤ rep (product B.t D.t) := by
  rintro ⟨f, g, h, p⟩ ⟨a, b, c, q⟩
  refine ⟨f ⊗ₖ a, g ⊗ₖ b, h ⊗ₖ c, ?_⟩
  funext i j k
  simp only [rep, product, p, q, restrict, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    sum_mul_sum, mul_left_comm, mul_comm, mul_assoc]

abbrev TensorClass (K : Type) [CommSemiring K] := Antisymmetrization (Presentation K) (· ≤ ·)

def classOf : TensorClass K := ⟦rep T⟧

variable {T} in
theorem reindex
    (f : X ≃ U) (g : Y ≃ V) (h : Z ≃ W) (e : ∀ x y z, T x y z = S (f x) (g y) (h z)) :
    classOf T = classOf S :=
  le_antisymm (select S f g h e) (select T f.symm g.symm h.symm (by simp [e]))

/-- Apply the same reindexing construction to the three axes. -/
macro "relabel " e:term : tactic => `(tactic| (apply reindex $e $e $e; intros))

instance : Mul (TensorClass K) := ⟨Quotient.map₂ (fun A B => rep (product A.t B.t))
  (fun _ _ p _ _ q => ⟨times p.1 q.1, times p.2 q.2⟩)⟩
instance : One (TensorClass K) := ⟨classOf (fun (_ _ _ : Unit) => (1:K))⟩

instance : CommMonoid (TensorClass K) where
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ => by
    relabel (Equiv.prodAssoc _ _ _)
    simp [product, mul_assoc]
  mul_comm := Quotient.ind₂ fun _ _ => by
    relabel (Equiv.prodComm _ _)
    simp [product, mul_comm]
  mul_one := Quotient.ind fun _ => by
    relabel (Equiv.prodUnique _ _)
    simp [product]
  one_mul := Quotient.ind fun _ => by
    relabel (Equiv.uniqueProd _ _)
    simp [product]

instance : MulLeftMono (TensorClass K) :=
  ⟨fun x {y z} => Quotient.inductionOn₃ x y z fun _ _ _ h => times le_rfl h⟩

def delta (I : Type) [DecidableEq I] : Tensor K I I I :=
  fun i j k => if i = j ∧ i = k then 1 else 0

def diag : ℕ →* TensorClass K where
  toFun n := classOf (delta (Fin n))
  map_one' := by
    relabel (Equiv.ofUnique _ Unit)
    grind [delta]
  map_mul' m n := by
    symm
    relabel finProdFinEquiv
    simp [delta, product, Prod.ext_iff]
    grind

theorem le_diag {I : Type} [Fintype I] {r : ℕ} (e : I ≃ Fin r) :
    classOf T ≤ diag r ↔ Decomposition T I := by
  rw [← show classOf (delta I) = diag r by relabel e; simp [delta]]
  constructor <;> rintro ⟨a, b, c, h⟩ <;> refine ⟨flip a, flip b, flip c, ?_⟩
  all_goals
    simpa [funext_iff, rep, restrict, delta, flip, Fintype.sum_prod_type,
      mul_ite, ite_and, mul_assoc] using h

/-- A standard basis expansion in the first two legs is always finite. -/
theorem bounded : ∀ x : TensorClass K, ∃ n, x ≤ diag n := by
  refine Quotient.ind fun A => ⟨_, (le_diag A.t (Fintype.equivFin (A.X × A.Y))).mpr
    ⟨fun i x => if i.1 = x then 1 else 0, fun i y => if i.2 = y then 1 else 0,
      fun i => A.t i.1 i.2, ?_⟩⟩
  simp [Fintype.sum_prod_type, ite_mul]

/-- Least number of summands in an exact decomposition, by `le_diag`. -/
def rank (x : TensorClass K) : ℕ := Nat.find (bounded x)

theorem le_rank (x : TensorClass K) : x ≤ diag (rank x) := Nat.find_spec (bounded x)

theorem rank_le {x : TensorClass K} {n} (h : x ≤ diag n) : rank x ≤ n := Nat.find_min' (bounded x) h

end TensorMonoid

/-! ## Exact rank exponent -/
/-- This form also covers an unbounded-below set, whose real infimum is zero. -/
theorem infimum_le {s : Set ℝ} {x : ℝ} (h : x ∈ s) (hx : 0 ≤ x) : sInf s ≤ x := by
  by_cases b : BddBelow s
  · exact csInf_le b h
  rwa [Real.sInf_of_not_bddBelow b]

open TensorMonoid
variable (K)

def exactMatrixRank (n : ℕ) : ℕ :=
  rank (classOf (matrixTensor (K := K) n))

def exactRankExponentSet : Set ℝ :=
  {τ | ∃ n : ℕ, 2 ≤ n ∧ τ = Real.logb n (exactMatrixRank K n)}

/-- Infimum of the log-rank ratios for square matrix multiplication. -/
def exactRankExponent : ℝ := sInf (exactRankExponentSet K)

variable {K} [Nontrivial K]

private lemma rank_pos {n : ℕ} (hn : 1 ≤ n) : 0 < exactMatrixRank K n := by
  rw [exactMatrixRank, rank, Nat.find_pos, le_diag _ (.refl _)]
  rintro ⟨a, b, c, h⟩
  let i : Fin n := ⟨0, hn⟩
  simpa [matrixTensor] using h (i, i) (i, i) (i, i)

theorem rank_pow {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^exactRankExponent K ≤ exactMatrixRank K n := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using! rank_pos (K:=K) le_rfl
  apply (Real.le_logb_iff_rpow_le (Nat.one_lt_cast.mpr hn)
    (Nat.cast_pos.mpr (rank_pos hn.le))).mp
  exact infimum_le (s := exactRankExponentSet K) ⟨n, hn, rfl⟩
    (Real.logb_nonneg (Nat.one_lt_cast.mpr hn) (Nat.one_le_cast.mpr (rank_pos hn.le)))

/-- Any strict upper bound on the infimum is witnessed by one finite block. -/
theorem block {τ : ℝ} (h : exactRankExponent K < τ) :
    ∃ n r : ℕ, 2 ≤ n ∧ (r : ℝ) < (n : ℝ)^τ ∧
      Decomposition (matrixTensor (K := K) n) (Fin r) := by
  obtain ⟨_, ⟨n, hn, rfl⟩, he⟩ :=
    exists_lt_of_csInf_lt (s := exactRankExponentSet K) ⟨_, 2, le_rfl, rfl⟩ h
  exact ⟨n, exactMatrixRank K n, hn, (Real.logb_lt_iff_lt_rpow (Nat.one_lt_cast.mpr hn)
    (Nat.cast_pos.mpr (rank_pos (by omega)))).mp he, (le_diag _ (.refl _)).mp (le_rank _)⟩

/-! ## Growth comparisons

These estimates are used for tensor powers and for the lower bound in the
arithmetic model. The second follows from the first by testing at powers of 2.
-/

open Filter
open scoped NNReal

/-- Fixed polynomial overheads disappear on taking growth rates. -/
theorem le_of_powers {a b : ℝ≥0} (C : ℝ≥0) (k : ℝ)
    (h : ∀ n : ℕ, b ^ n ≤ C * (n + 1) ^ k * a ^ n) : b ≤ a := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  have l := (tendsto_rpow_div_mul_add (k + 1) 1 (-1) zero_ne_one).comp
    (tendsto_atTop_add_const_right _ 1 t)
  rw [← NNReal.coe_le_coe, ← one_mul (a : ℝ)]
  apply ge_of_tendsto (l.mul_const _)
  filter_upwards [eventually_gt_atTop 0, t.eventually (eventually_ge_atTop (C : ℝ))] with n hn hc
  simp only [Function.comp_apply, one_mul, add_neg_cancel_right]
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity) (n := n)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity),
    Real.rpow_add_one (by positivity), mul_comm _ ((n : ℝ) + 1)]
  have e := NNReal.coe_le_coe.mpr (h n)
  push_cast at e
  exact e.trans (by gcongr; linarith)

theorem rpow_exponent_le_of_nat_bound {a b C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ)^a ≤ C * n^b) : a ≤ b := by
  by_contra! e
  apply (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two e).not_ge
  have hc : 1 ≤ C := by simpa using h 1 le_rfl
  apply le_of_powers C.toNNReal 0
  intro n
  rw [← NNReal.coe_le_coe]
  simpa [Real.coe_toNNReal C (zero_le_one.trans hc), Real.rpow_pow_comm zero_le_two] using
    h (2^n) (one_le_pow₀ one_le_two)

end AuxiliarySeparation
end OAI.MatrixMultiplication
