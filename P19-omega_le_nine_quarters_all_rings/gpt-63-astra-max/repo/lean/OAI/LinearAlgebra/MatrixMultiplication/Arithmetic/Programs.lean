module

public import Mathlib.LinearAlgebra.Matrix.Reindex
public import OAI.LinearAlgebra.MatrixMultiplication.Model
public import OAI.LinearAlgebra.MatrixMultiplication.Tensor.Basic

/-! # Appending computations

Keep the program itself as the state, and name registers by their semantic
values (functions of all inputs). The extension relation tracks all previously
available values, so no renaming or substitution of programs is needed.
-/

public section
@[expose] noncomputable section

namespace OAI.MatrixMultiplication.Arithmetic

variable (F : Type*) (I : Type)
abbrev Code := Σ n, Program F I n
abbrev Value := (I → F) → F
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F

variable {F I} [Ring F] {α : Type} {n m r d : ℕ}
open Finset Foundation.Tensor

namespace Code

variable (p : Code F I) [Fintype α]

def has : Set (Value F I) := {x | ∃ i, ∀ u, p.2.eval u i = x u}

abbrev holds (A : Mat (Value F I) n) := ∀ i j, A i j ∈ p.has

/-- Append operations at exact cost `c`, retaining all old values. -/
structure Step (p q : Code F I) (c : ℕ) : Prop where
  keep : p.has ⊆ q.has
  cost : q.2.cost = p.2.cost + c

theorem append (g : Gate F I (Fin p.1)) : Step p ⟨_, p.2.step g⟩ g.cost :=
  ⟨fun _ ⟨i, h⟩ => ⟨i.succ, h⟩, rfl⟩

theorem Step.thenDo {p q r : Code F I} {c d} (h : Step p q c) (k : Step q r d) :
    Step p r (c + d) := ⟨h.keep.trans k.keep, by rw [k.cost, h.cost, Nat.add_assoc]⟩

/-- Repeat a computation once for each member of a finite family. -/
theorem batch (x : α → Mat (Value F I) n) {c : ℕ}
    (h : ∀ i q, p.has ⊆ q.has → ∃ r, Step q r c ∧ r.holds (x i)) (s : Finset α := univ) :
    ∃ q, Step p q (s.card * c) ∧ ∀ i ∈ s, q.holds (x i) := by
  induction s using Finset.cons_induction_on with
  | empty => exact ⟨p, ⟨le_rfl, by simp⟩, by simp⟩
  | cons i s hi ih =>
    obtain ⟨q, hq, e⟩ := ih
    obtain ⟨r, hr, f⟩ := h i q hq.keep
    rw [card_cons, Nat.succ_mul]
    exact ⟨r, hq.thenDo hr, (forall_mem_cons hi _).mpr ⟨f, fun a ha j k => hr.keep (e a ha j k)⟩⟩

/-- Compute an entire matrix combination, using two operations per entry per term. -/
theorem combine (a : α → ℤ) (x : α → Mat (Value F I) n)
    (hx : ∀ t, p.holds (x t)) :
    ∃ q, Step p q (n * n * (Fintype.card α * 2)) ∧ q.holds (∑ t, a t • x t) := by
  obtain ⟨r, hr, g⟩ := batch p (fun (z : Entry n) (_ _ : Fin 1) => (∑ t, a t • x t) z.1 z.2)
    (c := Fintype.card α * 2) (by
      intro z u hu
      rw [← card_univ]
      induction (univ : Finset α) using Finset.cons_induction_on with
      | empty =>
        simp only [card_empty, zero_mul, sum_empty]
        exact ⟨_, u.append (.constant 0), fun _ _ => ⟨0, fun _ => rfl⟩⟩
      | cons t s ht ih =>
        obtain ⟨q, hq, f⟩ := ih
        obtain ⟨j, hj⟩ := f 0 0
        obtain ⟨l, hl⟩ := hq.keep (hu (hx t z.1 z.2))
        rw [sum_cons, card_cons, Nat.succ_mul]
        refine ⟨⟨_, ((q.2.step (.constant (a t))).step (.mul 0 l.succ)).step (.add 0 j.succ.succ)⟩,
          hq.thenDo ⟨?_, rfl⟩, fun _ _ => ⟨0, fun v => ?_⟩⟩
        · rintro _ ⟨k, h⟩; exact ⟨k.succ.succ.succ, h⟩
        · simp [Program.eval, Gate.eval, hj, hl, -zsmul_eq_mul]; simp [zsmul_eq_mul])
  exact ⟨r, by simpa using hr, fun i j => g (i, j) (mem_univ _) 0 0⟩

end Code
open Code

/-! ## Lifting a coefficient scheme to programs

Use the integer identity directly in the ring of matrices over the ring of
register values. Commutativity of the ring is never required.
-/

private theorem identity (a b c : Fin r → Entry n → ℤ)
    (h : ∀ x y z, matrixTensor n x y z = ∑ t, a t x * b t y * c t z)
    (A B : Mat F n) (i k : Fin n) :
    (A * B) i k = ∑ t, c t (k, i) • ((∑ x, a t x • A x.1 x.2) * (∑ y, b t y • B y.1 y.2)) := by
  simp only [sum_mul_sum, smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ (α := Fin r)), ← sum_smul, mul_comm (c _ _), mul_comm (b _ _), ← h]
  simp [matrixTensor, Matrix.mul_apply, Fintype.sum_prod_type,
    -zsmul_eq_mul, ite_smul, ite_and]

variable (F) in
/-- Multiplication in an arbitrary program that already holds both inputs. -/
def Mult (n d : ℕ) : Prop :=
  ∀ {I} (p : Code F I) (A B : Mat (Value F I) n),
    p.holds A → p.holds B →
    ∃ q, Step p q d ∧ q.holds (A * B)

theorem scalar : Mult F 1 1 := by
  intro I p A B hA hB
  obtain ⟨i, hi⟩ := hA 0 0
  obtain ⟨j, hj⟩ := hB 0 0
  refine ⟨_, p.append (.mul i j), fun s t => ⟨0, fun u => ?_⟩⟩
  simp [Matrix.mul_apply, Fin.eq_zero, Program.eval, Gate.eval, hi, hj]

/-- Each summand needs two input combinations and one block multiplication.
Combining the results for every output block accounts for the remaining cost. -/
theorem Mult.block_step (h : Mult F m d)
    (rank : Decomposition (matrixTensor (K := ℤ) n) (Fin r)) :
    Mult F (n * m) (r * d + 6 * r * n^2 * m^2) := by
  obtain ⟨a, b, c, e⟩ := rank
  intro I p A B hA hB
  let T := (Matrix.reindexRingEquiv (Value F I) finProdFinEquiv.symm).trans
    (Matrix.compRingEquiv (Fin n) (Fin m) _).symm
  let X C (z : Entry n) := T C z.1 z.2
  let V t := (∑ x, a t x • X A x) * (∑ y, b t y • X B y)
  obtain ⟨q, hq, v⟩ := batch p V (by
    intro t u hu
    obtain ⟨s, hs, l⟩ := combine u (a t) (X A) (fun _ _ _ => hu (hA _ _))
    obtain ⟨w, hw, k⟩ := combine s (b t) (X B) (fun _ _ _ => hs.keep (hu (hB _ _)))
    obtain ⟨z, hz, ok⟩ := h w _ _ (fun i j => hw.keep (l i j)) k
    exact ⟨z, (hs.thenDo hw).thenDo hz, ok⟩)
  obtain ⟨w, hw, f⟩ := batch q (X (A * B))
    (by
      intro z u hu
      unfold X
      rw [map_mul, identity a b c e]
      exact combine u (fun t => c t (z.2, z.1)) V (fun t i j => hu (v t (mem_univ _) i j)))
  refine ⟨w, ?_, ?_⟩
  · convert hq.thenDo hw using 1
    simp; ring
  · simp only [holds, finProdFinEquiv.surjective.forall, Prod.forall]
    exact fun i j k l => f (i, k) (mem_univ _) j l

/-- Free input and zero registers implement padding to any larger square. -/
theorem Mult.algorithm (h : Mult F m d) (hn : n ≤ m) :
    ∃ P : MatrixAlgorithm F n n n, P.Correct ∧ P.cost = d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let e : Fin n ⊕ Fin k ≃ Fin (n + k) := finSumFinEquiv
  let I := MatrixInput n n n
  obtain ⟨p, hp, base⟩ := batch (⟨_, .nil⟩ : Code F I)
    (fun (i : Option I) (_ _ : Fin 1) u => i.elim 0 u) (c := 0) (by
      intro i q _
      cases i with
      | none => exact ⟨_, q.append (.constant 0), fun _ _ => ⟨0, fun _ => rfl⟩⟩
      | some i => exact ⟨_, q.append (.input i), fun _ _ => ⟨0, fun _ => rfl⟩⟩)
  let X (f : Entry n → I) : Mat (Value F I) (n + k) := fun i j u =>
    (Option.map₂ (Function.curry f) (e.symm i).getLeft? (e.symm j).getLeft?).elim 0 u
  obtain ⟨q, hq, out⟩ := h p (X .inl) (X .inr)
    (fun _ _ => base _ (mem_univ _) 0 0) (fun _ _ => base _ (mem_univ _) 0 0)
  choose o ho using out
  refine ⟨⟨_, q.2, fun i j => o (e (.inl i)) (e (.inl j))⟩, ?_, ?_⟩
  · intro A B
    funext i j
    refine (ho _ _ (matrixInputs A B)).trans ?_
    rw [Matrix.mul_apply, ← e.sum_comp]
    simp [Fintype.sum_sum_type, X, matrixInputs, Matrix.mul_apply]
  · simp [MatrixAlgorithm.cost, hq.cost, hp.cost, Program.cost]

variable [Nontrivial F]

/-- A free register has constant difference between `(A, 1)` and `(A, 0)`.
The outputs have pairwise distinct, nonconstant differences. -/
theorem output_cost {P : MatrixAlgorithm F n n n} (hP : P.Correct) : n^2 ≤ P.cost := by
  classical
  let Q := Program F (MatrixInput n n n)
  let f {r} (p : Q r) i A :=
    p.eval (matrixInputs A 1) i - p.eval (matrixInputs A 0) i
  let w {r} (p : Q r) i :=
    if f p i (Matrix.of fun _ _ => 1) = f p i 0 then 0 else 1
  have cost {r} (p : Q r) : ∑ i, w p i ≤ p.cost := by
    induction p with
    | nil => simp
    | step p g ih =>
      rw [Fin.sum_univ_succ, Program.cost, add_comm]
      refine Nat.add_le_add ih ?_
      cases g
      case' input x => cases x
      all_goals simp [w, f, Program.eval, Gate.eval, Gate.cost, matrixInputs] <;> grind
  let o := Function.uncurry P.output
  have out i A : f P.program (o i) A = A i.1 i.2 := by
    change P.eval A 1 i.1 i.2 - P.eval A 0 i.1 i.2 = _
    simp [hP A 1, hP A 0]
  have inj : Function.Injective o := by
    intro i j e
    have p := out i (Matrix.of fun x y => if (x, y) = j then 1 else 0)
    rw [e, out] at p
    simpa using p.symm
  have h := (sum_le_sum_of_subset (subset_univ (univ.image o))).trans (cost P.program)
  rw [sum_image inj.injOn] at h
  simpa [w, out, sq] using! h

/-- The same quadratic lower bound holds after taking growth exponents. -/
theorem admissibleExponent_two_le {τ : ℝ} (h : AdmissibleExponent F τ) : 2 ≤ τ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C, _, hp⟩ := h ε hε
  apply AuxiliarySeparation.rpow_exponent_le_of_nat_bound (C := C)
  intro n hn
  obtain ⟨_, p, b⟩ := hp n hn
  rw [Real.rpow_two]
  exact le_trans (by exact_mod_cast output_cost p) b

end OAI.MatrixMultiplication.Arithmetic
