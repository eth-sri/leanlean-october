module

public import PottsDiscontinuity.LinearAlgebra.PerronFrobenius
public import PottsDiscontinuity.SixVertex.TransferMatrix

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.SixVertex

open Finset Matrix Filter Topology PerronFrobenius

section

variable {N : ℕ} {c : ℝ}

/-!
# One row of the torus: the transfer matrix `Ṽ` equals `V`

Companion paper arXiv:1611.09909v1, §4 (Lemma `lem:Interlacement` and Corollary
`cor:MatrixEquality`).  For states `x, y ⊆ Fin N` (up arrows below/above one row of vertices) the
weights of the ice-rule arrow configurations of the row graph `G` (horizontal edges of the cycle
`ℤ/N`, with the vertical edges prescribed by `x` below and `y` above) sum to `V(x, y)`.

The horizontal arrows `h : Fin N → Bool` of a row satisfy the ice rule iff the "flux equation"
`h(i) - h(i-1) = [i ∈ x] - [i ∈ y]` holds for all `i` (`Flux`); this is solved explicitly:
`h(i) = h(N-1) + cnt x i - cnt y i`.
-/

/-! ### Cyclic successor/predecessor on `Fin (n + 1)` -/

theorem nxt_castSucc {n : ℕ} (i : Fin n) : nxt (Fin.castSucc i) = Fin.succ i := by
  simp

theorem prv_succ {n : ℕ} (i : Fin n) : prv (Fin.succ i) = Fin.castSucc i := by
  rw [Equiv.symm_apply_eq]; exact (nxt_castSucc i).symm

theorem prv_zero {n : ℕ} : prv 0 = Fin.last n := rfl

/-! ### Counting functions along the cycle -/

theorem cnt_zero {n : ℕ} (x : Finset (Fin (n + 1))) :
    cnt x 0 = if 0 ∈ x then 1 else 0 := by
  unfold cnt
  have : x.filter (· ≤ 0) = if 0 ∈ x then {0} else ∅ := by
    aesop
  rw [this]
  split_ifs <;> simp

theorem cnt_succ {n : ℕ} (x : Finset (Fin (n + 1))) (i : Fin n) :
    cnt x (Fin.succ i) = cnt x (Fin.castSucc i) + if Fin.succ i ∈ x then 1 else 0 := by
  unfold cnt
  have : x.filter (· ≤ Fin.succ i) =
      if Fin.succ i ∈ x then insert (Fin.succ i) (x.filter (· ≤ Fin.castSucc i))
      else x.filter (· ≤ Fin.castSucc i) := by
    grind
  rw [this]
  split_ifs with h
  · simp
  · rfl

theorem cnt_last {n : ℕ} (x : Finset (Fin (n + 1))) : cnt x (Fin.last n) = x.card := by
  simp [cnt, filter_true_of_mem, Fin.le_last]

/-! ### The flux equation -/

/-- `1` for `true` and `0` for `false`, as an integer. -/
def toInt (b : Bool) : ℤ := if b then 1 else 0

/-- The ice rule on a row, in terms of the horizontal arrows `h` (`h i = true`: the edge from `i`
to `i + 1` points right), the up arrows `x` below and `y` above the row:
`h(i) = h(i - 1) + [i ∈ x] - [i ∈ y]` for all `i`. -/
def Flux (x y : Finset (Fin N)) (h : Fin N → Bool) : Prop :=
  ∀ i, toInt (h i) = toInt (h (prv i)) + toInt (decide (i ∈ x)) - toInt (decide (i ∈ y))

instance (x y : Finset (Fin N)) (h : Fin N → Bool) : Decidable (Flux x y h) := by
  unfold Flux; infer_instance

/-- The weight of a row of vertices with horizontal arrows `h`, up arrows `x` below and `y`
above (`a = b = 1`). -/
def rowWeight (c : ℝ) (x y : Finset (Fin N)) (h : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, localWeight 1 1 c (h (prv i)) (h i) (decide (i ∈ x)) (decide (i ∈ y))

/-- The total weight `Ṽ(x, y)` of the ice-rule row configurations between `x` and `y`. -/
def rowSum (c : ℝ) (x y : Finset (Fin N)) : ℝ := ∑ h : Fin N → Bool, rowWeight c x y h

theorem inDegree_eq_two_iff (l r d u : Bool) :
    inDegree l r d u = 2 ↔ toInt r = toInt l + toInt d - toInt u := by
  grind [inDegree, toInt]

theorem prod_ite_vertical (c : ℝ) (x y : Finset (Fin N)) :
    (∏ i : Fin N, if decide (i ∈ x) = decide (i ∈ y) then 1 else c) =
      c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have : (univ.filter fun i => ¬ (decide (i ∈ x) = decide (i ∈ y))) =
      univ.filter fun i => Psi x i ≠ Psi y i := by
    grind [Psi]
  rw [this]

theorem rowWeight_eq (c : ℝ) (x y : Finset (Fin N)) (h : Fin N → Bool) :
    rowWeight c x y h =
      if Flux x y h then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card else 0 := by
  have key : rowWeight c x y h =
      if Flux x y h then (∏ i : Fin N, if decide (i ∈ x) = decide (i ∈ y) then 1 else c)
      else 0 := by
    unfold rowWeight
    simp_rw [localWeight_one_one, inDegree_eq_two_iff]
    rw [Finset.prod_ite_zero]
    simp only [mem_univ, forall_const]
    rfl
  rw [key]
  by_cases hf : Flux x y h
  · simp only [hf, ↓reduceIte]
    exact prod_ite_vertical ..
  · simp_all

/-! ### Solving the flux equation -/

section Count

variable {n : ℕ}

@[simp] theorem toInt_decide_mem {α : Type*} [DecidableEq α] (a : α) (x : Finset α) :
    toInt (decide (a ∈ x)) = if a ∈ x then 1 else 0 := by
  by_cases h : a ∈ x <;> simp [toInt, h]

/-- `D(i) = cnt x i - cnt y i`: the accumulated flux up to position `i`. -/
def Dd (x y : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℤ := cnt x i - cnt y i

/-- The flux increment at position `i`. -/
def eFlux (x y : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  toInt (decide (i ∈ x)) - toInt (decide (i ∈ y))

theorem Dd_zero (x y : Finset (Fin (n + 1))) : Dd x y 0 = eFlux x y 0 := by
  simp [Dd, eFlux, cnt_zero]

theorem Dd_succ (x y : Finset (Fin (n + 1))) (i : Fin n) :
    Dd x y (Fin.succ i) = Dd x y (Fin.castSucc i) + eFlux x y (Fin.succ i) := by
  grind [Dd, eFlux, cnt_succ, toInt_decide_mem]

theorem Dd_last (x y : Finset (Fin (n + 1))) : Dd x y (Fin.last n) = x.card - y.card := by
  simp [Dd, cnt_last]

/-- Every solution of the flux equation is `h(i) = h(last) + D(i)`. -/
theorem Flux.eq_add_Dd {x y : Finset (Fin (n + 1))} {h : Fin (n + 1) → Bool} (hf : Flux x y h) :
    ∀ i, toInt (h i) = toInt (h (Fin.last n)) + Dd x y i := by
  intro i
  induction i using Fin.induction with
  | zero =>
    have := hf 0
    rw [prv_zero] at this
    simp [this, Dd_zero, eFlux] <;> ring
  | succ i ih =>
    have := hf (Fin.succ i)
    rw [prv_succ] at this
    simp [this, ih, Dd_succ, eFlux] <;> ring

/-- A solution of the flux equation forces `|x| = |y|`. -/
theorem Flux.card_eq {x y : Finset (Fin (n + 1))} {h : Fin (n + 1) → Bool} (hf : Flux x y h) :
    x.card = y.card := by
  have := hf.eq_add_Dd (Fin.last n)
  rw [Dd_last] at this
  omega

/-- The parameter `s ∈ {0, 1}` (the value of the arrow entering position `0`) is admissible. -/
def ValidS (x y : Finset (Fin (n + 1))) (s : Bool) : Prop :=
  Dd x y (Fin.last n) = 0 ∧ ∀ i, toInt s + Dd x y i = 0 ∨ toInt s + Dd x y i = 1

instance (x y : Finset (Fin (n + 1))) (s : Bool) : Decidable (ValidS x y s) := by
  unfold ValidS; infer_instance

/-- The explicit solution `h(i) = s + D(i)` of the flux equation. -/
def hOf (x y : Finset (Fin (n + 1))) (s : Bool) (i : Fin (n + 1)) : Bool :=
  decide (toInt s + Dd x y i = 1)

theorem toInt_hOf {x y : Finset (Fin (n + 1))} {s : Bool} (hs : ValidS x y s) (i : Fin (n + 1)) :
    toInt (hOf x y s i) = toInt s + Dd x y i := by
  rcases hs.2 i with h | h
  · simp_all [hOf, decide_eq_false, toInt]
  · unfold hOf
    rw [decide_eq_true h, h]
    rfl

theorem flux_hOf {x y : Finset (Fin (n + 1))} {s : Bool} (hs : ValidS x y s) :
    Flux x y (hOf x y s) := by
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [prv_zero, toInt_hOf hs, toInt_hOf hs, Dd_zero, hs.1]
    simp [eFlux]
    ring
  | succ i =>
    rw [prv_succ, toInt_hOf hs, toInt_hOf hs, Dd_succ]
    simp [eFlux]
    ring

theorem validS_of_flux {x y : Finset (Fin (n + 1))} {h : Fin (n + 1) → Bool} (hf : Flux x y h) :
    ValidS x y (h (Fin.last n)) := by
  refine ⟨?_, fun i => ?_⟩
  · have := hf.eq_add_Dd (Fin.last n)
    omega
  · rw [← hf.eq_add_Dd]
    simp [toInt]

theorem hOf_last {x y : Finset (Fin (n + 1))} {s : Bool} (hs : ValidS x y s) :
    hOf x y s (Fin.last n) = s := by
  have := toInt_hOf hs (Fin.last n)
  grind [hs.1, toInt]

theorem hOf_h_last {x y : Finset (Fin (n + 1))} {h : Fin (n + 1) → Bool} (hf : Flux x y h) :
    hOf x y (h (Fin.last n)) = h := by
  funext i
  unfold hOf
  cases hi : h i
  · have h' : ¬ (toInt (h (Fin.last n)) + Dd x y i = 1) := by
      rw [← hf.eq_add_Dd, hi]; simp [toInt]
    simpa
  · have h' : toInt (h (Fin.last n)) + Dd x y i = 1 := by
      rw [← hf.eq_add_Dd, hi]; rfl
    simpa

/-- The number of solutions of the flux equation equals the number of admissible parameters. -/
theorem card_flux_eq (x y : Finset (Fin (n + 1))) :
    (univ.filter fun h : Fin (n + 1) → Bool => Flux x y h).card =
      (univ.filter fun s : Bool => ValidS x y s).card := by
  symm
  refine Finset.card_nbij' (hOf x y) (fun h => h (Fin.last n)) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
    exact ⟨mem_univ _, flux_hOf hs.2⟩
  · intro h hh
    rw [Finset.mem_coe, Finset.mem_filter] at hh ⊢
    exact ⟨mem_univ _, validS_of_flux hh.2⟩
  · intro s hs
    grind [Finset.mem_coe, Finset.mem_filter, hOf_last]
  · intro h hh
    grind [Finset.mem_coe, Finset.mem_filter, hOf_h_last]

theorem eq_iff_Dd_zero (x y : Finset (Fin (n + 1))) : x = y ↔ ∀ i, Dd x y i = 0 := by
  constructor
  · rintro rfl i
    simp [Dd]
  · intro hD
    have he : ∀ i, eFlux x y i = 0 := by
      intro i
      induction i using Fin.cases with
      | zero => rw [← Dd_zero]; exact hD 0
      | succ j =>
        have := Dd_succ x y j
        simp_all
    ext i
    have := he i
    grind [eFlux, toInt_decide_mem]

theorem validS_false_iff (x y : Finset (Fin (n + 1))) :
    ValidS x y false ↔ x.card = y.card ∧ ∀ t, cnt y t ≤ cnt x t ∧ cnt x t ≤ cnt y t + 1 := by
  unfold ValidS
  simp [toInt, Bool.false_eq_true, ↓reduceIte, zero_add, Dd_last]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    have := h2 t
    simp [Dd] at this
    omega
  · grind [Dd]

theorem validS_true_iff (x y : Finset (Fin (n + 1))) :
    ValidS x y true ↔ x.card = y.card ∧ ∀ t, cnt x t ≤ cnt y t ∧ cnt y t ≤ cnt x t + 1 := by
  unfold ValidS
  simp [toInt, ↓reduceIte, Dd_last]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    have := h2 t
    simp [Dd] at this
    omega
  · grind [Dd]

theorem interlaced_iff_validS (x y : Finset (Fin (n + 1))) :
    Interlaced x y ↔ ValidS x y false ∨ ValidS x y true := by
  grind [interlaced_iff, validS_false_iff, validS_true_iff]

/-- Lemma `lem:Interlacement` of the companion paper: the number of ice-rule horizontal arrow
configurations of a row between `x` and `y`. -/
theorem card_flux (x y : Finset (Fin (n + 1))) :
    (univ.filter fun h : Fin (n + 1) → Bool => Flux x y h).card =
      if x = y then 2 else if Interlaced x y then 1 else 0 := by
  rw [card_flux_eq, Finset.card_filter, Fintype.sum_bool]
  by_cases hxy : x = y
  · subst hxy
    have hf := (validS_false_iff x x).2 ⟨rfl, fun t => ⟨le_rfl, Nat.le_succ _⟩⟩
    have ht := (validS_true_iff x x).2 ⟨rfl, fun t => ⟨le_rfl, Nat.le_succ _⟩⟩
    simp_all
  · have hnot : ¬ (ValidS x y false ∧ ValidS x y true) := by
      rintro ⟨h1, h2⟩
      apply hxy
      rw [eq_iff_Dd_zero]
      grind [validS_false_iff, validS_true_iff, Dd]
    have hI := interlaced_iff_validS x y
    grind

end Count

/-- `Ṽ = V`: the total weight of the ice-rule configurations of one row of vertices with the
vertical arrows prescribed by `x` below and `y` above equals the entry `V(x, y)` of (1.5)
(companion paper, Corollary `cor:MatrixEquality`). -/
theorem rowSum_eq_transferMatrix (hN : 0 < N) (c : ℝ) (x y : Finset (Fin N)) :
    rowSum c x y = transferMatrix N c x y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  unfold rowSum
  simp_rw [rowWeight_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp_all [transferMatrix_apply, card_flux]

end

/-!
# Trace of a matrix power as a sum over closed chains

For a square matrix `A` indexed by a finite type `S` and `m ≥ 1`,
`tr (A ^ m) = ∑_{x : Fin m → S} ∏_{j : Fin m} A (x j) (x (j + 1 mod m))`.
-/

/-- Matrix power entries as sums over chains `x₀ = a, x₁, …, x_m` ending in `b`. -/
theorem pow_succ_apply_chain {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (m : ℕ) (a b : S) :
    (A ^ (m + 1)) a b = ∑ x : Fin (m + 1) → S,
      if x 0 = a then (∏ j : Fin m, A (x j.castSucc) (x j.succ)) * A (x (Fin.last m)) b else 0 := by
  induction m generalizing b with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]; simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    symm
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (m + 2) => S), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    have hx : ∀ i : Fin m, (Fin.snoc x c : Fin (m + 2) → S) i.castSucc.succ = x i.succ := by
      intro i
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    simp [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hx]

/-- `tr (A ^ (m + 1))` as a sum over closed chains of length `m + 1`. -/
theorem trace_pow_succ_eq_sum_chain {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (m : ℕ) :
    Matrix.trace (A ^ (m + 1)) = ∑ x : Fin (m + 1) → S,
      ∏ j : Fin (m + 1), A (x j) (x (finRotate (m + 1) j)) := by
  unfold Matrix.trace
  simp [Matrix.diag_apply, pow_succ_apply_chain]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Fin.prod_univ_castSucc]

section

variable {N M : ℕ}

/-!
# The trace formulas `Z_6V(N,M) = tr (V^M)` and `Z^{(r)}_{6V}(N,M) = tr ((V^{[N/2-r]})^M)`

Companion paper [8], arXiv:1611.09909v1, Proposition 2.1 (proof in §4), and the main
paper arXiv:1611.09877v2, §3.3 (the trace formula for the sector partition functions
`Z^{(r)}_{6V}` used in the proof of Theorem 1.2).

An arrow configuration of the torus is the same thing as the family of its rows: the up arrows
`x_j = {i : vert (i, j)}` between rows `j` and `j + 1` and the horizontal arrows of each row.
By the multiplicative structure of the weight, `Z_6V = ∑_x ∏_j Ṽ(x_{j-1}, x_j)`, and `Ṽ = V`
(`rowSum_eq_transferMatrix`).  Throughout `N, M ≥ 1`.

The block statements are proved exactly in the form `Z6Vn c N M n = tr ((V^{[n]})^M)` (the sum over
arrow configurations with `n` up arrows per row) and `Z6Vr c N M r = tr ((V^{[N/2-r]})^M)` for
`r ≤ N/2`.  They hold for every `N ≥ 1`, not only even `N` (for odd `N` the exponent `N/2` is
integer division); `Z6Vr c N M r = 0` for `r > N/2`.
-/

/-! ### Rows of vertical arrows -/

/-- The up arrows between row `j` and row `j + 1`, as a subset of `Fin N`. -/
def stateRows (V : Fin N × Fin M → Bool) : Fin M → Finset (Fin N) :=
  fun j => univ.filter fun i => V (i, j) = true

/-- Vertical edge fields correspond to families of states, one per row. -/
def stateRowsEquiv (N M : ℕ) : (Fin N × Fin M → Bool) ≃ (Fin M → Finset (Fin N)) where
  toFun := stateRows
  invFun x p := decide (p.1 ∈ x p.2)
  left_inv V := by funext p; simp [stateRows]
  right_inv x := by funext j; ext i; simp [stateRows]

theorem decide_mem_stateRows (V : Fin N × Fin M → Bool) (i : Fin N) (j : Fin M) :
    decide (i ∈ stateRows V j) = V (i, j) := by
  simp [stateRows]

/-- `∑ H ∏_j G j (row j of H) = ∏_j ∑_h G j h`. -/
theorem sum_prod_rows (G : Fin M → (Fin N → Bool) → ℝ) :
    ∑ H : Fin N × Fin M → Bool, ∏ j, G j (fun i => H (i, j)) = ∏ j, ∑ h : Fin N → Bool, G j h := by
  calc _
      = ∑ x : Fin M → Fin N → Bool, ∏ j, G j (x j) :=
        Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piComm _)) _ _ (fun H => rfl)
    _ = _ := by
        solve_by_elim [Finset.sum_prod_piFinset]

/-- The key decomposition of the sum over arrow configurations into rows. -/
theorem sum_weight_mul (c : ℝ) (Φ : (Fin M → Finset (Fin N)) → ℝ) :
    ∑ ω : ArrowConfig N M, Φ (stateRows ω.vert) * w6V1 c ω =
      ∑ x : Fin M → Finset (Fin N), Φ x * ∏ j, rowSum c (x (prv j)) (x j) := by
  -- the weight as a function of the two fields
  let W : (Fin N × Fin M → Bool) → (Fin N × Fin M → Bool) → ℝ := fun H V =>
    ∏ v : Fin N × Fin M, localWeight 1 1 c (H (prv v.1, v.2)) (H v) (V (v.1, prv v.2)) (V v)
  have h1 : ∀ ω : ArrowConfig N M, Φ (stateRows ω.vert) * w6V1 c ω =
      Φ (stateRows ω.vert) * W ω.horiz ω.vert := fun ω => by
    rw [w6V1_eq_prod]; rfl
  simp_rw [h1]
  refine (Fintype.sum_equiv (ArrowConfig.equivProd N M) _
    (fun p : (Fin N × Fin M → Bool) × (Fin N × Fin M → Bool) => Φ (stateRows p.2) * W p.1 p.2)
    (fun ω => rfl)).trans ?_
  rw [Fintype.sum_prod_type_right]
  -- sum over the horizontal fields for a fixed vertical field
  have h2 : ∀ V : Fin N × Fin M → Bool, ∑ H, W H V =
      ∏ j, rowSum c (stateRows V (prv j)) (stateRows V j) := by
    intro V
    have hW : ∀ H, W H V = ∏ j, (∏ i : Fin N, localWeight 1 1 c (H (prv i, j)) (H (i, j))
        (V (i, prv j)) (V (i, j))) := fun H => Fintype.prod_prod_type_right _
    simp_rw [hW]
    rw [sum_prod_rows (fun j h => ∏ i : Fin N, localWeight 1 1 c (h (prv i)) (h i)
      (V (i, prv j)) (V (i, j)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold rowSum rowWeight
    simp_rw [decide_mem_stateRows]
  simp_rw [← Finset.mul_sum, h2]
  exact Fintype.sum_equiv (stateRowsEquiv N M) _ _ (fun V => rfl)

/-- Reindexing a cyclic product: `∏_j A (x (j - 1)) (x j) = ∏_j A (x j) (x (j + 1))`. -/
theorem prod_prv_eq_prod_nxt {S : Type*} (A : S → S → ℝ) (x : Fin M → S) :
    ∏ j : Fin M, A (x (prv j)) (x j) = ∏ j : Fin M, A (x j) (x (finRotate M j)) := by
  calc _
      = ∏ j : Fin M, A (x (prv (finRotate M j))) (x (finRotate M j)) :=
        (Equiv.prod_comp (finRotate M) (fun j => A (x (prv j)) (x j))).symm
    _ = _ :=
        Finset.prod_congr rfl fun j _ => by grind

/-! ### Blocks -/

/-- If a closed chain has nonzero weight, all its states have the same number of entries. -/
theorem card_const_of_prod_ne_zero (hM : 0 < M) (c : ℝ) (x : Fin M → Finset (Fin N))
    (h : ∏ j, transferMatrix N c (x (prv j)) (x j) ≠ 0) :
    ∀ j, (x j).card = (x ⟨0, hM⟩).card := by
  have hstep : ∀ j, (x (prv j)).card = (x j).card := by
    intro j
    by_contra hne
    exact h (Finset.prod_eq_zero (mem_univ j) (transferMatrix_apply_eq_zero_of_card_ne hne))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [← hstep, prv_succ]
    exact ih

theorem absUp_eq_card (hM : 0 < M) (ω : ArrowConfig N M) :
    ω.absUp = (stateRows ω.vert ⟨0, hM⟩).card := by
  simp [ArrowConfig.absUp, ArrowConfig.rowUp, stateRows, hM]

/-- The part of `Z_6V` with `n` up arrows per row, as a sum over closed chains. -/
theorem Z6Vn_eq_sum_chain (hN : 0 < N) (hM : 0 < M) (c : ℝ) (n : ℕ) :
    Z6Vn c N M n = ∑ x : Fin M → Finset (Fin N),
      if (x ⟨0, hM⟩).card = n then ∏ j, transferMatrix N c (x (prv j)) (x j) else 0 := by
  unfold Z6Vn
  rw [Finset.sum_filter]
  have h1 : ∀ ω : ArrowConfig N M, (if ω.absUp = n then w6V1 c ω else 0) =
      (if (stateRows ω.vert ⟨0, hM⟩).card = n then 1 else 0) * w6V1 c ω := by
    simp [absUp_eq_card hM]
  simp_rw [h1]
  rw [sum_weight_mul c (fun x => if (x ⟨0, hM⟩).card = n then 1 else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [rowSum_eq_transferMatrix hN]
  split_ifs <;> simp

/-- The closed-chain expression of the trace of the `M`-th power of a block `V^{[n]}`. -/
theorem trace_block_pow_eq_sum_chain (hM : 0 < M) (c : ℝ) (n : ℕ) :
    Matrix.trace (transferBlock N c n ^ M) = ∑ x : Fin M → Finset (Fin N),
      if (∀ j, (x j).card = n) then ∏ j, transferMatrix N c (x (prv j)) (x j) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [trace_pow_succ_eq_sum_chain, ← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter fun x : Fin (m + 1) → Finset (Fin N) =>
    ∀ j, (x j).card = n) (p := fun x : Fin (m + 1) → Finset (Fin N) => ∀ j, (x j).card = n)
    (by simp),
    ← Equiv.subtypePiEquivPi.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Finset.prod_congr rfl fun j _ => rfl).trans
    (prod_prv_eq_prod_nxt (transferMatrix N c) x.1).symm

/-- **Block trace formula.** The part of the partition function with `n` up arrows per row is
`tr ((V^{[n]})^M)`. -/
theorem Z6Vn_eq_trace_block (hN : 0 < N) (hM : 0 < M) (c : ℝ) (n : ℕ) :
    Z6Vn c N M n = Matrix.trace (transferBlock N c n ^ M) := by
  rw [Z6Vn_eq_sum_chain hN hM, trace_block_pow_eq_sum_chain hM]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : ∏ j, transferMatrix N c (x (prv j)) (x j) = 0
  · rw [hp]
    simp [ite_self]
  · have hc := card_const_of_prod_ne_zero hM c x hp
    grind

/-- **Trace formula for `Z^{(r)}_{6V}`.** For `0 ≤ r ≤ N/2`,
`Z^{(r)}_{6V}(N, M) = tr ((V^{[N/2-r]})^M)`. -/
theorem Z6Vr_eq_trace_block (hN : 0 < N) (hM : 0 < M) (c : ℝ) {r : ℕ} (hr : r ≤ N / 2) :
    Z6Vr c N M r = Matrix.trace (transferBlock N c (N / 2 - r) ^ M) := by
  rw [← Z6Vn_eq_trace_block hN hM]
  unfold Z6Vr Z6Vn
  refine Finset.sum_congr ?_ fun _ _ => rfl
  grind

/-! ### Conservation of the number of up arrows -/

/-- The ice rule on row `j` is the flux equation between the states below and above the row. -/
theorem flux_of_iceRule {ω : ArrowConfig N M} (h : ω.IceRule) (j : Fin M) :
    Flux (stateRows ω.vert (prv j)) (stateRows ω.vert j) (fun i => ω.horiz (i, j)) := by
  intro i
  simpa [ArrowConfig.left, ArrowConfig.right, ArrowConfig.below, ArrowConfig.above,
    decide_mem_stateRows] using (inDegree_eq_two_iff _ _ _ _).1 (h (i, j))

/-- For configurations obeying the ice rule the number of up arrows is the same on every row
(as recalled in Section 3.3.1 of arXiv:1611.09877v2), so `|ω|` is well defined. -/
theorem rowUp_eq_absUp {ω : ArrowConfig N M} (h : ω.IceRule) (j : Fin M) :
    ω.rowUp j = ω.absUp := by
  have hM := Fin.pos j
  rw [absUp_eq_card]
  have hstep : ∀ j : Fin M, (stateRows ω.vert (prv j)).card = (stateRows ω.vert j).card := by
    intro j
    rcases Nat.eq_zero_or_pos N with hN | hN
    · aesop
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      exact (flux_of_iceRule h j).card_eq
  have key : ∀ j : Fin M, (stateRows ω.vert j).card = (stateRows ω.vert ⟨0, hM⟩).card := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← hstep, prv_succ]
      exact ih
  exact key j

end

section

variable {N n : ℕ} {c : ℝ}

/-!
# Irreducibility and primitivity of the blocks `V^{[n]}`

For `c > 0` and `0 ≤ n ≤ N` the block `V^{[n]}` of the transfer matrix is irreducible and primitive
(some power has all entries positive); this is the statement "each block `V^{[n]}` satisfies the
assumption of the Perron–Frobenius theorem" of the paper (companion paper `blocks-are-Perron-Frobenius`).

Proof: a "single particle jump" `x ↦ (x \ {i}) ∪ {j}` (`j < i`, `i ∈ x`, `j ∉ x`) produces an interlaced
pair (the counting functions differ by the indicator of `[j, i)`), hence a positive entry of `V`;
by such jumps every `x` reaches the packed state `{0, …, n-1}`; the diagonal of `V` is `2 > 0`, so
irreducibility implies primitivity.
-/

/-! ### Generic facts on nonnegative matrices -/

section Generic

variable {S : Type*} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}

theorem pow_succ_apply_pos (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} {a b c : S}
    (h1 : 0 < (A ^ k) a b) (h2 : 0 < A b c) : 0 < (A ^ (k + 1)) a c := Finset.sum_pos' (fun d _ => mul_nonneg (Matrix.pow_apply_nonneg hA k a d) (hA d c)) ⟨b, mem_univ b, mul_pos h1 h2⟩

theorem exists_pow_pos_of_reflTransGen (hA : ∀ i j, 0 ≤ A i j) {a b : S}
    (h : Relation.ReflTransGen (fun i j => 0 < A i j) a b) : ∃ k, 0 < (A ^ k) a b := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, pow_succ_apply_pos hA hk hbc⟩

theorem reflTransGen_symm_of_symm {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a)
    {a b : α} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (hR _ _ hbc) ih

end Generic

/-! ### Counting along a particle jump -/

/-- The state obtained from `p` by moving the entry `i` to the vacant position `j`. -/
def jump (p : Finset (Fin N)) (i j : Fin N) : Finset (Fin N) := insert j (p.erase i)

theorem cnt_jump {p : Finset (Fin N)} {i j : Fin N} (hi : i ∈ p) (hj : j ∉ p) (hji : j < i)
    (t : Fin N) :
    cnt (jump p i j) t = cnt p t + if j ≤ t ∧ t < i then 1 else 0 := by
  unfold cnt jump
  rw [Finset.filter_insert, Finset.filter_erase]
  by_cases hjt : j ≤ t
  · by_cases hit : i ≤ t
    · grind
    · simp_all
  · have hit : ¬ i ≤ t := fun h => hjt (le_trans hji.le h)
    simp [*]

theorem card_jump {p : Finset (Fin N)} {i j : Fin N} (hi : i ∈ p) (hj : j ∉ p) :
    (jump p i j).card = p.card := by
  grind [jump]

theorem interlaced_jump {p : Finset (Fin N)} {i j : Fin N} (hi : i ∈ p) (hj : j ∉ p)
    (hji : j < i) : Interlaced p (jump p i j) := by
  rw [interlaced_iff]
  refine ⟨(card_jump hi hj).symm, Or.inr fun t => ?_⟩
  grind [cnt_jump]

/-! ### Reaching the packed state -/

/-- The packed state `{0, …, n - 1}`. -/
def packedSet (N n : ℕ) : Finset (Fin N) := univ.filter fun a => a.val < n

theorem card_packedSet {n : ℕ} (hn : n ≤ N) : (packedSet N n).card = n := by
  unfold packedSet
  rw [← card_image_of_injective _ Fin.val_injective]
  have : (univ.filter fun a : Fin N => a.val < n).image Fin.val = range n := by
    ext k
    simp [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · grind
    · intro hk; exact ⟨⟨k, lt_of_lt_of_le hk hn⟩, hk, rfl⟩
  grind

/-- The packed state as an element of `State N n`. -/
def packed (hn : n ≤ N) : State N n := ⟨packedSet N n, card_packedSet hn⟩

/-- The relation "`V^{[n]}` has a positive entry" generates a connected graph. -/
theorem reach_packed (hc : 0 < c) (hn : n ≤ N) :
    ∀ m : ℕ, ∀ x : State N n, (x.1.filter fun a => n ≤ a.val).card = m →
      Relation.ReflTransGen (fun a b : State N n => 0 < transferBlock N c n a b) x (packed hn) := by
  intro m
  induction m with
  | zero =>
    intro x hx
    have hsub : x.1 ⊆ packedSet N n := by
      intro a ha
      by_contra hna
      have : a ∈ x.1.filter fun a => n ≤ a.val := by
        rw [mem_filter]
        refine ⟨ha, ?_⟩
        have : ¬ a.val < n := fun h => hna (by simp [packedSet, h])
        omega
      grind
    have :=
      Finset.eq_of_subset_of_card_le hsub (by simp [card_packedSet hn, x.2])
    have hxp : x = packed hn := Subtype.ext this
    rw [hxp]
  | succ m ih =>
    intro x hx
    have hne : (x.1.filter fun a => n ≤ a.val).Nonempty := by
      simp [← card_pos, hx]
    obtain ⟨i, hi⟩ := hne
    rw [mem_filter] at hi
    -- a vacant position below `n`
    have hj : ∃ j : Fin N, j.val < n ∧ j ∉ x.1 := by
      by_contra hcon
      push Not at hcon
      have hsub : packedSet N n ⊆ x.1 := fun a ha => hcon a (by simpa [packedSet] using ha)
      have hi' := Finset.eq_of_subset_of_card_le hsub (by simp [card_packedSet hn, x.2]) ▸ hi.1
      simp [packedSet] at hi'
      omega
    obtain ⟨j, hjn, hjx⟩ := hj
    let q : State N n := ⟨jump x.1 i j, by simp [card_jump hi.1 hjx, x.2]⟩
    have hq : (q.1.filter fun a => n ≤ a.val).card = m := by
      have : q.1.filter (fun a => n ≤ a.val) = (x.1.filter fun a => n ≤ a.val).erase i := by
        grind [jump, Finset.filter_insert, Finset.filter_erase]
      simp [*]
    exact Relation.ReflTransGen.head (by
      rw [transferBlock_pos_iff hc]
      exact Or.inr (interlaced_jump hi.1 hjx (by
        omega))) (ih q hq)

theorem exists_pow_pos_block (hc : 0 < c) (hn : n ≤ N) (x y : State N n) :
    ∃ k, 0 < (transferBlock N c n ^ k) x y := by
  have hxp := reach_packed hc hn _ x rfl
  exact exists_pow_pos_of_reflTransGen (transferBlock_nonneg hc.le n)
    (hxp.trans (reflTransGen_symm_of_symm (by
      simp [transferBlock_apply, transferMatrix_symm]) (reach_packed hc hn _ y rfl)))

/-- Irreducibility of each transfer block. -/
theorem transferBlock_isIrreducible (hc : 0 < c) (hn : n ≤ N) :
    (transferBlock N c n).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (transferBlock_nonneg hc.le _)]
  intro i j
  obtain ⟨k,h⟩ := exists_pow_pos_block hc hn i j
  exact ⟨k+1,by omega,pow_succ_apply_pos (transferBlock_nonneg hc.le _) h (by norm_num)⟩

/-- `Λ_r(N)`: the Perron–Frobenius eigenvalue (largest eigenvalue) of the block `V^{[N/2 - r]}`. -/
def Lambda (c : ℝ) (N r : ℕ) : ℝ := pfRoot (transferBlock N c (N / 2 - r))

theorem Lambda_pos (hc : 0 < c) {r : ℕ} (_hr : r ≤ N / 2) : 0 < Lambda c N r := by
  have : Nonempty (State N (N / 2 - r)) := ⟨packed (by omega)⟩
  obtain ⟨hnn,hpow⟩ := nonneg_and_exists_pow_pos_of_isIrreducible
    (transferBlock_isIrreducible (N := N) (n := N/2-r) hc (by omega))
  exact pfRoot_pos_of_irreducible hnn hpow (transferBlock_isHermitian _)

/-- Rate of `Z^{(r)}_{6V}` along even heights. -/
theorem tendsto_log_Z6Vr (hc : 0 < c) (hN : 0 < N) {r : ℕ} (hr : r ≤ N / 2)
    {M : ℕ → ℕ} (ht : Tendsto M atTop atTop) (he : ∀ m, Even (M m)) :
    Tendsto (fun m => (1 / M m) * Real.log (Z6Vr c N (M m) r)) atTop
      (𝓝 (Real.log (Lambda c N r))) := by
  have : Nonempty (State N (N / 2 - r)) := ⟨packed (by omega)⟩
  refine (tendsto_log_trace_pow (transferBlock_isHermitian (N / 2 - r))
    (transferBlock_isIrreducible hc (by omega)) ht he).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
  rw [Z6Vr_eq_trace_block hN hm c hr]

end

end PottsDiscontinuity.SixVertex
