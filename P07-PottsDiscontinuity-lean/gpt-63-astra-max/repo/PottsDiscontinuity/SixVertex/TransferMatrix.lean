module

public import Mathlib

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.SixVertex

open Finset Matrix
open scoped Classical

section

/-!
# The six-vertex model on the torus and its transfer matrix: definitions

Sources: arXiv:1611.09877v2, (1.4) (`eq:w_6V`), (1.5) (`eq:V`) and §3.3 (definition of `|ω|`,
`Z_6V(N,M)` and `Z^{(r)}_{6V}(N,M)`); companion paper arXiv:1611.09909v1, §2.1 and §4.

## Conventions

* The torus `T_{N,M} = ℤ/N × ℤ/M` is `Fin N × Fin M`; the cyclic successor / predecessor on `Fin n`
  are `nxt = finRotate n` and `prv = (finRotate n).symm` (so `nxt i = i + 1 mod n`).  Every edge of the
  torus is indexed by its left (resp. lower) endpoint: `horiz (i, j)` is the edge from `(i, j)` to
  `(i + 1, j)` and `vert (i, j)` the edge from `(i, j)` to `(i, j + 1)`.  This gives the `2NM` edges
  of the torus (a multigraph if `N ≤ 2` or `M ≤ 2`, with loops if `N = 1` or `M = 1`; this is the
  reading under which the number of arrow configurations is `4^{NM}` as stated in the companion
  paper, and under which the trace formula holds for all `N, M ≥ 1`).
* An arrow configuration `ω` is a pair of Boolean fields: `horiz v = true` means the arrow of the edge
  from `v` to `v + (1,0)` points right (towards `v + (1,0)`), `vert v = true` means that the arrow of
  the edge from `v` to `v + (0,1)` points up (towards `v + (0,1)`).
* The ice rule: every vertex has exactly two incident edges pointing towards it.
* The six vertex types are indexed `t1, …, t6` as in the figure of the papers: `t1, t2` (weight `a`)
  are the vertices whose horizontal and vertical arrows all point right/up (resp. left/down), `t3, t4`
  (weight `b`) the two remaining "straight-through" vertices, `t5, t6` (weight `c`) the sources and
  sinks of the vertical arrows (the two vertical arrows both enter, resp. both leave the vertex; the
  two horizontal arrows then both leave, resp. enter it).  The companion paper §4 uses exactly that
  `t5, t6` are "sources and sinks"; since only `a = b = 1` is used below, the numbering inside the
  pairs `{t1,t2}` and `{t3,t4}` is immaterial.
* `|ω|` is the number of up arrows on the vertical edges leaving row `0`; by the ice rule it is the
  same on every row (`SixVertex.rowUp_eq_absUp` in `TraceFormula`).
* States `Ψ_x` of the transfer matrix are indexed by `x : Finset (Fin N)` (positions of up arrows);
  `Fin N = {0, …, N-1}` replaces `{1, …, N}` (same order).
-/

/-! ### The torus and arrow configurations -/

/-- Cyclic successor on `Fin n` (`i + 1 mod n`). -/
abbrev nxt {n : ℕ} (i : Fin n) : Fin n := finRotate n i

/-- Cyclic predecessor on `Fin n` (`i - 1 mod n`). -/
abbrev prv {n : ℕ} (i : Fin n) : Fin n := (finRotate n).symm i

section
variable {N : ℕ}

theorem nxt_val_of_lt (i : Fin N) (hi : i.val + 1 < N) : (nxt i).val = i.val + 1 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ k =>
    exact congrArg Fin.val (finRotate_of_lt (show i.val < k by omega))

theorem prv_val_of_pos (i : Fin N) (hi : 0 < i.val) : (prv i).val = i.val - 1 := by
  let j : Fin N := ⟨i.val - 1, by omega⟩
  have hj : nxt j = i := by
    apply Fin.ext
    rw [nxt_val_of_lt j (by grind)]
    dsimp [j]
    omega
  grind

theorem nxt_val_wrap (i : Fin N) (hi : i.val + 1 = N) : (nxt i).val = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ k =>
    have he : i = Fin.last k := Fin.ext (by simp; omega)
    simp_all

theorem prv_val_zero (i : Fin N) (hi : i.val = 0) : (prv i).val + 1 = N := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ k =>
    simp_all

end

/-- An arrow configuration on the torus `ℤ/N × ℤ/M`: one orientation per edge.
`horiz v = true` iff the edge `{v, v + (1,0)}` points right; `vert v = true` iff the edge
`{v, v + (0,1)}` points up. -/
@[ext]
structure ArrowConfig (N M : ℕ) where
  horiz : Fin N × Fin M → Bool
  vert : Fin N × Fin M → Bool

/-- Arrow configurations are in bijection with pairs of Boolean fields on the vertices. -/
def ArrowConfig.equivProd (N M : ℕ) :
    ArrowConfig N M ≃ (Fin N × Fin M → Bool) × (Fin N × Fin M → Bool) where
  toFun ω := (ω.horiz, ω.vert)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (N M : ℕ) : Fintype (ArrowConfig N M) :=
  Fintype.ofEquiv _ (ArrowConfig.equivProd N M).symm

variable {N M : ℕ}

namespace ArrowConfig

/-- The edge to the left of `v` (from `v - (1,0)` to `v`); `true` iff it points towards `v`. -/
def left (ω : ArrowConfig N M) (v : Fin N × Fin M) : Bool := ω.horiz (prv v.1, v.2)

/-- The edge to the right of `v` (from `v` to `v + (1,0)`); `true` iff it points away from `v`. -/
def right (ω : ArrowConfig N M) (v : Fin N × Fin M) : Bool := ω.horiz v

/-- The edge below `v` (from `v - (0,1)` to `v`); `true` iff it points towards `v` (up arrow). -/
def below (ω : ArrowConfig N M) (v : Fin N × Fin M) : Bool := ω.vert (v.1, prv v.2)

/-- The edge above `v` (from `v` to `v + (0,1)`); `true` iff it points away from `v` (up arrow). -/
def above (ω : ArrowConfig N M) (v : Fin N × Fin M) : Bool := ω.vert v

end ArrowConfig

/-! ### Ice rule and vertex types -/

/-- Number of the four edges at a vertex that point towards it, in terms of the four arrows
`l` (left edge, `true` = pointing right), `r` (right edge, `true` = pointing right),
`d` (lower edge, `true` = pointing up), `u` (upper edge, `true` = pointing up). -/
def inDegree (l r d u : Bool) : ℕ :=
  (if l then 1 else 0) + (if r then 0 else 1) + (if d then 1 else 0) + (if u then 0 else 1)

/-- The ice rule: every vertex of the torus has exactly two incident edges pointing towards it. -/
def ArrowConfig.IceRule (ω : ArrowConfig N M) : Prop :=
  ∀ v : Fin N × Fin M, inDegree (ω.left v) (ω.right v) (ω.below v) (ω.above v) = 2

instance (ω : ArrowConfig N M) : Decidable ω.IceRule := by
  unfold ArrowConfig.IceRule; infer_instance

/-- The six vertex configurations allowed by the ice rule. -/
inductive VertexType
  | t1 | t2 | t3 | t4 | t5 | t6
  deriving DecidableEq

/-- The type `1, …, 6` of the vertex whose left, right, lower, upper arrows are `l, r, d, u`
(`none` if the vertex violates the ice rule). -/
def vertexType? : Bool → Bool → Bool → Bool → Option VertexType
  | true, true, true, true => some .t1
  | false, false, false, false => some .t2
  | true, true, false, false => some .t3
  | false, false, true, true => some .t4
  | true, false, false, true => some .t5
  | false, true, true, false => some .t6
  | _, _, _, _ => none

/-- The weight `a`, `b` or `c` of a vertex type (`a` for types 1, 2; `b` for 3, 4; `c` for 5, 6). -/
def vertexWeight (a b c : ℝ) : VertexType → ℝ
  | .t1 => a | .t2 => a | .t3 => b | .t4 => b | .t5 => c | .t6 => c

/-- `n_t(ω)`: the number of vertices of type `t` in `ω`. -/
def ArrowConfig.numType (ω : ArrowConfig N M) (t : VertexType) : ℕ :=
  (univ.filter fun v => vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) = some t).card

/-- The weight (1.4): `w(ω) = a^{n₁+n₂} b^{n₃+n₄} c^{n₅+n₆}` if `ω` satisfies the ice rule and
`0` otherwise. -/
def w6V (a b c : ℝ) (ω : ArrowConfig N M) : ℝ :=
  if ω.IceRule then
    a ^ (ω.numType .t1 + ω.numType .t2) * b ^ (ω.numType .t3 + ω.numType .t4) *
      c ^ (ω.numType .t5 + ω.numType .t6)
  else 0

/-- The weight with `a = b = 1` and `c` arbitrary (the case used throughout the paper). -/
def w6V1 (c : ℝ) (ω : ArrowConfig N M) : ℝ := w6V 1 1 c ω

/-! ### The row statistic and the partition functions -/

/-- The number of up arrows among the vertical edges leaving row `j`. -/
def ArrowConfig.rowUp (ω : ArrowConfig N M) (j : Fin M) : ℕ :=
  (univ.filter fun i : Fin N => ω.vert (i, j) = true).card

/-- `|ω|`: the number of up arrows on each row (the value on row `0`; it is the same on every row
for configurations satisfying the ice rule, see `rowUp_eq_absUp`). -/
def ArrowConfig.absUp (ω : ArrowConfig N M) : ℕ :=
  if h : 0 < M then ω.rowUp ⟨0, h⟩ else 0

/-- The part of `Z_6V(N,M)` with `n` up arrows per row: `∑_{ω : |ω| = n} w(ω)`. -/
def Z6Vn (c : ℝ) (N M n : ℕ) : ℝ := ∑ ω : ArrowConfig N M with ω.absUp = n, w6V1 c ω

/-- `Z^{(r)}_{6V}(N, M) = ∑_{ω : |ω| = N/2 - r} w(ω)`, written as `|ω| + r = N / 2` so that no
truncated subtraction occurs (`N` even in the source; for `r > N/2` the sum is empty). -/
def Z6Vr (c : ℝ) (N M r : ℕ) : ℝ := ∑ ω : ArrowConfig N M with ω.absUp + r = N / 2, w6V1 c ω

/-! ### The transfer matrix (1.5) -/

/-- The state `Ψ_x ∈ {±1}^N`: `+1` at the positions of `x` and `-1` elsewhere. -/
def Psi (x : Finset (Fin N)) (i : Fin N) : ℤ := if i ∈ x then 1 else -1

/-- `x_1 ≤ y_1 ≤ x_2 ≤ ⋯ ≤ x_n ≤ y_n` for the increasing enumerations of `x` and `y`
(this includes `|x| = |y| = n`). -/
def InterlacedLE (x y : Finset (Fin N)) : Prop :=
  ∃ h : x.card = y.card,
    (∀ k : Fin x.card, x.orderEmbOfFin rfl k ≤ y.orderEmbOfFin h.symm k) ∧
    ∀ k l : Fin x.card, k.val + 1 = l.val → y.orderEmbOfFin h.symm k ≤ x.orderEmbOfFin rfl l

/-- `x` and `y` are interlaced: `|x| = |y| = n` and `x_1 ≤ y_1 ≤ x_2 ≤ ⋯ ≤ x_n ≤ y_n` or
`y_1 ≤ x_1 ≤ y_2 ≤ ⋯ ≤ y_n ≤ x_n`. -/
def Interlaced (x y : Finset (Fin N)) : Prop := InterlacedLE x y ∨ InterlacedLE y x

instance (x y : Finset (Fin N)) : Decidable (Interlaced x y) :=
  Classical.propDecidable _

/-- The transfer matrix `V = V(N, c)` of (1.5), indexed by the basis vectors `Ψ_x`,
`x ⊆ {0, …, N-1}`: `V(x,x) = 2`; `V(x,y) = c^{|{i : Ψ_x(i) ≠ Ψ_y(i)}|}` if `x ≠ y` are interlaced;
`0` otherwise. -/
def transferMatrix (N : ℕ) (c : ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ :=
  fun x y =>
    if x = y then 2
    else if Interlaced x y then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card
    else 0

/-- The index set of the block `V^{[n]}`: the basis vectors `Ψ_x` with `x` having `n` entries. -/
abbrev State (N n : ℕ) : Type := {x : Finset (Fin N) // x.card = n}

/-- The block `V^{[n]}` of the transfer matrix: the action of `V` on `Ω_n = Vect(Ψ_x : |x| = n)`. -/
def transferBlock (N : ℕ) (c : ℝ) (n : ℕ) : Matrix (State N n) (State N n) ℝ :=
  (transferMatrix N c).submatrix Subtype.val Subtype.val

end

section

variable {N M : ℕ}

/-!
# The weight `w(ω)` as a product of local vertex weights

For an arrow configuration `ω`, `w(ω) = ∏_v localWeight(v)` where the local weight of a vertex is
`a`, `b`, `c` according to its type and `0` if the vertex violates the ice rule.
-/

/-- Local weight of a vertex with left/right/lower/upper arrows `l, r, d, u`:
`a`, `b`, `c` for the types `1,2`, `3,4`, `5,6` and `0` if the ice rule fails. -/
def localWeight (a b c : ℝ) (l r d u : Bool) : ℝ :=
  match vertexType? l r d u with
  | none => 0
  | some t => vertexWeight a b c t

theorem inDegree_eq_two_iff_isSome (l r d u : Bool) :
    inDegree l r d u = 2 ↔ vertexType? l r d u ≠ none := by
  revert l r d u
  decide

/-- Number of vertices of type `t` as a sum of indicators. -/
private theorem numType_eq_sum (ω : ArrowConfig N M) (t : VertexType) :
    ω.numType t = ∑ v : Fin N × Fin M,
      (if vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) = some t then 1 else 0) := Finset.card_filter ..

private theorem localWeight_eq_pow (a b c : ℝ) (l r d u : Bool)
    (h : vertexType? l r d u ≠ none) :
    localWeight a b c l r d u =
      a ^ ((if vertexType? l r d u = some .t1 then 1 else 0) +
            (if vertexType? l r d u = some .t2 then 1 else 0)) *
      b ^ ((if vertexType? l r d u = some .t3 then 1 else 0) +
            (if vertexType? l r d u = some .t4 then 1 else 0)) *
      c ^ ((if vertexType? l r d u = some .t5 then 1 else 0) +
            (if vertexType? l r d u = some .t6 then 1 else 0)) := by
  revert h
  cases l <;> cases r <;> cases d <;> cases u <;>
    simp [localWeight, vertexType?, vertexWeight]

/-- `w(ω)` is the product over the vertices of the local weights. -/
theorem w6V_eq_prod (a b c : ℝ) (ω : ArrowConfig N M) :
    w6V a b c ω =
      ∏ v : Fin N × Fin M, localWeight a b c (ω.left v) (ω.right v) (ω.below v) (ω.above v) := by
  unfold w6V
  split_ifs with hice
  · rw [Finset.prod_congr rfl (fun v _ => localWeight_eq_pow a b c _ _ _ _ ((fun v => (inDegree_eq_two_iff_isSome _ _ _ _).1 (hice v)) v)),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← numType_eq_sum, ← numType_eq_sum,
      ← numType_eq_sum, ← numType_eq_sum, ← numType_eq_sum, ← numType_eq_sum]
  · unfold ArrowConfig.IceRule at hice
    push Not at hice
    obtain ⟨v, hv⟩ := hice
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have : vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) = none := by
      by_contra hne
      exact hv ((inDegree_eq_two_iff_isSome _ _ _ _).2 hne)
    simp [localWeight, this]

/-- Specialisation to `a = b = 1`: the local weight is `0` off the ice rule, and `c` or `1` according
to whether the two vertical arrows differ (types 5, 6) or not. -/
theorem localWeight_one_one (c : ℝ) (l r d u : Bool) :
    localWeight 1 1 c l r d u = if inDegree l r d u = 2 then (if d = u then 1 else c) else 0 := by
  cases l <;> cases r <;> cases d <;> cases u <;>
    simp [localWeight, vertexType?, vertexWeight, inDegree]

theorem w6V1_eq_prod (c : ℝ) (ω : ArrowConfig N M) :
    w6V1 c ω =
      ∏ v : Fin N × Fin M, localWeight 1 1 c (ω.left v) (ω.right v) (ω.below v) (ω.above v) :=
  w6V_eq_prod 1 1 c ω

end

section

variable {N : ℕ}

/-!
# Interlacing via counting functions

The interlacing relation `x_1 ≤ y_1 ≤ x_2 ≤ ⋯ ≤ x_n ≤ y_n` of (1.5) is equivalent to the pointwise
inequalities `cnt y t ≤ cnt x t ≤ cnt y t + 1` between the counting functions
`cnt x t = |{a ∈ x : a ≤ t}|` (and the equality of cardinalities).
-/

/-- `cnt x t = |{a ∈ x : a ≤ t}|`: the number of entries of `x` that are `≤ t`. -/
def cnt (x : Finset (Fin N)) (t : Fin N) : ℕ := (x.filter (· ≤ t)).card

/-- The `k`-th smallest entry of `x` is `≤ t` iff `x` has more than `k` entries `≤ t`. -/
theorem orderEmbOfFin_le_iff {x : Finset (Fin N)} {n : ℕ} (h : x.card = n) (k : Fin n)
    (t : Fin N) : x.orderEmbOfFin h k ≤ t ↔ k.val < cnt x t := by
  constructor
  · intro hk
    have hsub : (Finset.Iic k).image (x.orderEmbOfFin h) ⊆ x.filter (· ≤ t) := by
      intro a ha
      obtain ⟨m, hm, rfl⟩ := mem_image.1 ha
      rw [mem_filter]
      exact ⟨x.orderEmbOfFin_mem h m, le_trans ((x.orderEmbOfFin h).monotone (mem_Iic.1 hm)) hk⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ (x.orderEmbOfFin h).injective, Fin.card_Iic] at this
    assumption
  · intro hk
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hsub : x.filter (· ≤ t) ⊆ (Finset.Iio k).image (x.orderEmbOfFin h) := by
      intro a ha
      rw [mem_filter] at ha
      have : a ∈ Set.range (x.orderEmbOfFin h) := by
        simp_all
      obtain ⟨m, rfl⟩ := this
      refine mem_image.2 ⟨m, mem_Iio.2 ?_, rfl⟩
      exact (x.orderEmbOfFin h).lt_iff_lt.1 (lt_of_le_of_lt ha.2 hlt)
    have := card_le_card hsub
    have h2 : ((Finset.Iio k).image (x.orderEmbOfFin h)).card ≤ (Finset.Iio k).card :=
      card_image_le
    rw [Fin.card_Iio] at h2
    unfold cnt at hk
    omega

theorem cnt_le_card (x : Finset (Fin N)) (t : Fin N) : cnt x t ≤ x.card :=
  card_le_card (filter_subset _ _)

/-- Counting-function characterisation of `x_1 ≤ y_1 ≤ x_2 ≤ ⋯ ≤ x_n ≤ y_n`. -/
theorem interlacedLE_iff (x y : Finset (Fin N)) :
    InterlacedLE x y ↔ x.card = y.card ∧ ∀ t, cnt y t ≤ cnt x t ∧ cnt x t ≤ cnt y t + 1 := by
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, fun t => ⟨?_, ?_⟩⟩
    · by_contra hlt
      replace hlt := not_le.1 hlt
      have hm := lt_of_lt_of_le hlt (h ▸ cnt_le_card y t)
      have hy : y.orderEmbOfFin h.symm ⟨cnt x t, hm⟩ ≤ t :=
        (orderEmbOfFin_le_iff h.symm _ t).2 hlt
      have := (orderEmbOfFin_le_iff rfl _ t).1 (le_trans (h1 _) hy)
      simp at this
    · by_contra hlt
      replace hlt := not_le.1 hlt
      have hm := lt_of_lt_of_le hlt (cnt_le_card x t)
      have := (orderEmbOfFin_le_iff h.symm _ t).1
        (le_trans (h2 ⟨cnt y t, by omega⟩ ⟨cnt y t + 1, hm⟩ rfl) ((orderEmbOfFin_le_iff rfl _ t).2 hlt))
      simp at this
  · rintro ⟨h, hc⟩
    refine ⟨h, fun k => ?_, fun k l hkl => ?_⟩
    · set t := y.orderEmbOfFin h.symm k with ht
      exact (orderEmbOfFin_le_iff rfl k t).2 (lt_of_lt_of_le ((orderEmbOfFin_le_iff h.symm k t).1 le_rfl) (hc t).1)
    · set t := x.orderEmbOfFin rfl l with ht
      have h1 := (orderEmbOfFin_le_iff rfl l t).1 le_rfl
      refine (orderEmbOfFin_le_iff h.symm k t).2 ?_
      grind

/-- Counting-function characterisation of the interlacing relation of (1.5). -/
theorem interlaced_iff (x y : Finset (Fin N)) :
    Interlaced x y ↔ x.card = y.card ∧
      ((∀ t, cnt y t ≤ cnt x t ∧ cnt x t ≤ cnt y t + 1) ∨
        ∀ t, cnt x t ≤ cnt y t ∧ cnt y t ≤ cnt x t + 1) := by
  grind [Interlaced, interlacedLE_iff]

theorem Interlaced.symm {x y : Finset (Fin N)} (h : Interlaced x y) : Interlaced y x :=
  Or.symm h

theorem Interlaced.card_eq {x y : Finset (Fin N)} (h : Interlaced x y) : x.card = y.card :=
  ((interlaced_iff x y).1 h).1

theorem interlaced_refl (x : Finset (Fin N)) : Interlaced x x :=
  Or.inl ((interlacedLE_iff x x).2 ⟨rfl, fun _ => ⟨le_rfl, Nat.le_succ _⟩⟩)

end

section

/-!
# Elementary properties of the transfer matrix `V` and its blocks `V^{[n]}`

* `V` is symmetric (`transferMatrix_transpose`), has nonnegative entries for `c ≥ 0`, and is block
  diagonal with respect to the number of up arrows (`transferMatrix_apply_eq_zero_of_card_ne`,
  `transferMatrix_mulVec_supported`, `transferMatrix_submatrix_sigma_eq_blockDiagonal'`);
* each block `V^{[n]}` is symmetric and nonnegative, with diagonal entries `2`.
-/

variable {N : ℕ} {c : ℝ}

theorem transferMatrix_apply (c : ℝ) (x y : Finset (Fin N)) :
    transferMatrix N c x y =
      if x = y then 2 else
        if Interlaced x y then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card else 0 := rfl

@[simp] theorem transferMatrix_apply_self (c : ℝ) (x : Finset (Fin N)) :
    transferMatrix N c x x = 2 := by
  rw [transferMatrix_apply]; simp

theorem transferMatrix_apply_of_ne {x y : Finset (Fin N)} (hxy : x ≠ y) (h : Interlaced x y) :
    transferMatrix N c x y = c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card := by
  rw [transferMatrix_apply]; grind

theorem transferMatrix_apply_of_not_interlaced {x y : Finset (Fin N)} (hxy : x ≠ y)
    (h : ¬ Interlaced x y) : transferMatrix N c x y = 0 := by
  simp [transferMatrix_apply, hxy, h]

/-- `V(x, y) = 0` unless `x` and `y` have the same number of entries (block diagonality). -/
theorem transferMatrix_apply_eq_zero_of_card_ne {x y : Finset (Fin N)} (h : x.card ≠ y.card) :
    transferMatrix N c x y = 0 := 
  transferMatrix_apply_of_not_interlaced (fun e => h (e ▸ rfl)) (fun hi => h hi.card_eq)

/-- `V` is symmetric. -/
theorem transferMatrix_symm (x y : Finset (Fin N)) :
    transferMatrix N c x y = transferMatrix N c y x := by
  rw [transferMatrix_apply, transferMatrix_apply]
  by_cases hxy : x = y
  · simp_all
  · have hyx : y ≠ x := fun e => hxy e.symm
    simp [hxy, hyx, ↓reduceIte]
    by_cases hi : Interlaced x y
    · simp [hi, hi.symm, ne_comm]
    · have hi' : ¬ Interlaced y x := fun h => hi h.symm
      simp_all

theorem transferMatrix_nonneg (hc : 0 ≤ c) (x y : Finset (Fin N)) :
    0 ≤ transferMatrix N c x y := by
  rw [transferMatrix_apply]
  positivity

/-- For `c > 0`: `V(x, y) > 0` iff `x = y` or `x` and `y` are interlaced. -/
theorem transferMatrix_pos_iff (hc : 0 < c) (x y : Finset (Fin N)) :
    0 < transferMatrix N c x y ↔ x = y ∨ Interlaced x y := by
  rw [transferMatrix_apply]
  by_cases hxy : x = y
  · simp_all
  · by_cases hi : Interlaced x y
    · simp [hxy, hi, pow_pos hc]
    · simp_all

/-! ### The blocks `V^{[n]}` -/

theorem transferBlock_apply (c : ℝ) (n : ℕ) (x y : State N n) :
    transferBlock N c n x y = transferMatrix N c x.1 y.1 := rfl

@[simp] theorem transferBlock_apply_self (c : ℝ) (n : ℕ) (x : State N n) :
    transferBlock N c n x x = 2 := by
  rw [transferBlock_apply, transferMatrix_apply_self]

theorem transferBlock_transpose (n : ℕ) : (transferBlock N c n)ᵀ = transferBlock N c n := by
  ext x y
  exact transferMatrix_symm ..

theorem transferBlock_isHermitian (n : ℕ) : (transferBlock N c n).IsHermitian := transferBlock_transpose n

theorem transferBlock_nonneg (hc : 0 ≤ c) (n : ℕ) (x y : State N n) :
    0 ≤ transferBlock N c n x y :=
  transferMatrix_nonneg hc x.1 y.1

theorem transferBlock_pos_iff (hc : 0 < c) (n : ℕ) (x y : State N n) :
    0 < transferBlock N c n x y ↔ x.1 = y.1 ∨ Interlaced x.1 y.1 :=
  transferMatrix_pos_iff hc x.1 y.1

/-! ### `V` is the block diagonal matrix of the `V^{[n]}` -/

end

end PottsDiscontinuity.SixVertex
