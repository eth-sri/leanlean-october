module

public import PottsDiscontinuity.Infra.Lambda
public import PottsDiscontinuity.SixVertex.TransferMatrix

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Torus

open Finset SixVertex

/-!
# The two turning smoothings at a medial vertex

Source: §3.3.1, Fig. 8 and the local table in the proof of Lemma 3.11.
`false` pairs left/above and right/below; `true` pairs left/below and right/above.
Compatibility says that each paired strand is oriented from an incoming to an outgoing edge.
Turns are measured in quarter turns, positive counterclockwise.

These are local data, not a definition of the paper's global loop weight. In particular,
no assertion about the turning number or homotopy class of a closed loop is made here.
-/

/-- Orientation compatibility of a turning smoothing with the four incident arrows. -/
def Compatible (s l r d u : Bool) : Prop :=
  if s then l ≠ d ∧ r ≠ u else l = u ∧ r = d

instance (s l r d u : Bool) : Decidable (Compatible s l r d u) := by
  unfold Compatible
  infer_instance

/-- Total signed quarter turns of the two strands. For compatible arrows these are
the actual turns, with the incoming directions determined by `l` and `r`. -/
def quarterTurn (s l r : Bool) : ℤ :=
  if s then (if l then -1 else 1) + (if r then 1 else -1)
  else (if l then 1 else -1) + (if r then -1 else 1)

/-- A compatible smoothing exists exactly for the six ice-rule patterns. -/
theorem exists_compatible_iff (l r d u : Bool) :
    (∃ s, Compatible s l r d u) ↔ inDegree l r d u = 2 := by
  revert l r d u
  decide

/-- Every compatible local smoothing obeys the ice rule. -/
theorem Compatible.iceRule {s l r d u : Bool} (h : Compatible s l r d u) :
    inDegree l r d u = 2 :=
  (exists_compatible_iff l r d u).1 ⟨s, h⟩

/-- The local exponential turn factor, with zero weight for incompatible smoothings. -/
def turnWeight (lam : ℝ) (s l r d u : Bool) : ℝ :=
  if Compatible s l r d u then Real.exp (lam / 4 * quarterTurn s l r) else 0

theorem turnWeight_nonneg (lam : ℝ) (s l r d u : Bool) :
    0 ≤ turnWeight lam s l r d u := by
  unfold turnWeight
  positivity

/-- The sum of the two local turn factors is exactly the existing six-vertex local weight.
This is the local algebra behind Lemma 3.12, without any global turning-number input. -/
theorem sum_turnWeight (lam : ℝ) (l r d u : Bool) :
    ∑ s : Bool, turnWeight lam s l r d u =
      localWeight 1 1 (Real.exp (lam / 2) + Real.exp (-lam / 2)) l r d u := by
  have hp : lam / 4 * 2 = lam / 2 := by ring
  have hn : lam / 4 * (-2) = -lam / 2 := by ring
  cases l <;> cases r <;> cases d <;> cases u <;>
    simp [turnWeight, Compatible, quarterTurn,
      localWeight, vertexType?, vertexWeight, hp, hn, add_comm]

section

/-!
# Independent local smoothings and the six-vertex weight

This module proves the finite product/sum step of Lemma 3.12 for the actual two
turning pairings, on the same indexed torus as `SixVertex.ArrowConfig`.
It does not identify the product of local turn factors with the paper's weight
defined by counting clockwise/counterclockwise contractible loops. That identification
requires the global turning-number theorem and is not assumed here.
-/

/-- A choice of one of the two turning pairings at every medial vertex. -/
abbrev Smoothing (N M : ℕ) := Fin N × Fin M → Bool

variable {N M : ℕ}

/-- Each strand of the smoothing follows the prescribed arrows. -/
def CompatibleConfig (ω : ArrowConfig N M) (s : Smoothing N M) : Prop :=
  ∀ v, Compatible (s v) (ω.left v) (ω.right v) (ω.below v) (ω.above v)

instance (ω : ArrowConfig N M) (s : Smoothing N M) : Decidable (CompatibleConfig ω s) := by
  unfold CompatibleConfig
  infer_instance

/-- Total signed quarter turns, summed over both strands at every medial vertex. -/
def totalQuarterTurn (ω : ArrowConfig N M) (s : Smoothing N M) : ℤ :=
  ∑ v, quarterTurn (s v) (ω.left v) (ω.right v)

/-- Product of the local exponential turn factors. Incompatible arrow/smoothing pairs have
weight zero. This is not the paper's loop-count definition of oriented loop weight. -/
def smoothingWeight (lam : ℝ) (ω : ArrowConfig N M)
    (s : Smoothing N M) : ℝ :=
  ∏ v, turnWeight lam (s v) (ω.left v) (ω.right v) (ω.below v) (ω.above v)

theorem CompatibleConfig.iceRule {ω : ArrowConfig N M} {s : Smoothing N M}
    (h : CompatibleConfig ω s) : ω.IceRule :=
  fun v => (h v).iceRule

theorem smoothingWeight_nonneg (lam : ℝ) (ω : ArrowConfig N M) (s : Smoothing N M) :
    0 ≤ smoothingWeight lam ω s :=
  Finset.prod_nonneg fun _ _ => turnWeight_nonneg lam _ _ _ _ _

/-- The total local turn factor is the exponential of the total signed turning angle
in units of quarter turns. This is bookkeeping, not a turning-number classification. -/
theorem smoothingWeight_eq_exp {ω : ArrowConfig N M} {s : Smoothing N M}
    (h : CompatibleConfig ω s) (lam : ℝ) :
    smoothingWeight lam ω s = Real.exp (lam / 4 * totalQuarterTurn ω s) := by
  unfold smoothingWeight totalQuarterTurn
  unfold CompatibleConfig at h
  simp only [turnWeight, h, ↓reduceIte]
  rw [← Real.exp_sum, Int.cast_sum, Finset.mul_sum]

/-- The product of the local sums equals the sum over all independent smoothings.
The result uses the existing six-vertex weight, including zero off the ice rule. -/
theorem sum_smoothingWeight (lam : ℝ) (ω : ArrowConfig N M) :
    ∑ s : Smoothing N M, smoothingWeight lam ω s =
      w6V1 (Real.exp (lam / 2) + Real.exp (-lam / 2)) ω := by
  unfold smoothingWeight
  have hp := Finset.sum_prod_piFinset univ
    (fun v : Fin N × Fin M => fun b =>
      turnWeight lam b (ω.left v) (ω.right v) (ω.below v) (ω.above v))
  rw [Fintype.piFinset_univ] at hp
  rw [hp, w6V1_eq_prod]
  exact Finset.prod_congr rfl fun v _ => sum_turnWeight lam _ _ _ _

/-- The same expansion preserves the existing row sector, with no truncated subtraction. -/
theorem sum_smoothingWeight_eq_Z6Vr (lam : ℝ) (r : ℕ) :
    ∑ ω : ArrowConfig N M with ω.absUp + r = N / 2,
      ∑ s : Smoothing N M, smoothingWeight lam ω s =
      Z6Vr (Real.exp (lam / 2) + Real.exp (-lam / 2)) N M r := by
  simp [sum_smoothingWeight, Z6Vr]

end

/-!
# The parameter conversion in (3.12)

This connects the proved local smoothing sums to the exact parameter `sqrt (2 + sqrt q)`.
It supplies no FK or global topological input.
-/

/-- The positive parameter from (3.10), expressed using the already proved arcosh API. -/
theorem exp_add_exp_neg_arcosh (q : ℝ) (hq : 4 < q) :
    Real.exp (Real.arcosh (Real.sqrt q / 2)) +
      Real.exp (-Real.arcosh (Real.sqrt q / 2)) = Real.sqrt q := by
  have h := (arcosh_pos_of_gt4 q hq).2
  rw [Real.cosh_eq] at h
  linarith only [h]

/-- Squaring the half-parameter sum gives (3.12); positivity chooses the positive square root. -/
theorem half_exp_add_eq_sqrt (q lam : ℝ)
    (h : Real.exp lam + Real.exp (-lam) = Real.sqrt q) :
    Real.exp (lam / 2) + Real.exp (-lam / 2) = Real.sqrt (2 + Real.sqrt q) := by
  have hp : Real.exp (lam / 2) ^ 2 = Real.exp lam := by
    simp [pow_two, ← Real.exp_add]
  have hn : Real.exp (-lam / 2) ^ 2 = Real.exp (-lam) := by
    simp [pow_two, ← Real.exp_add]
  have hm : Real.exp (lam / 2) * Real.exp (-lam / 2) = 1 := by
    simp [← Real.exp_add, Real.exp_zero] <;> ring
  have hs : (Real.exp (lam / 2) + Real.exp (-lam / 2)) ^ 2 = 2 + Real.sqrt q := by
    grind
  rw [← hs, Real.sqrt_sq (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]

/-- The exact parameter in Corollary 3.13, for the canonical choice of lambda. -/
theorem half_exp_arcosh_eq_sqrt (q : ℝ) (hq : 4 < q) :
    Real.exp (Real.arcosh (Real.sqrt q / 2) / 2) +
      Real.exp (-Real.arcosh (Real.sqrt q / 2) / 2) = Real.sqrt (2 + Real.sqrt q) :=
  half_exp_add_eq_sqrt q _ (exp_add_exp_neg_arcosh q hq)

/-- The smoothing expansion in a fixed row sector at the exact parameter. -/
theorem sum_smoothingWeight_eq_Z6Vr_sqrt {N M : ℕ} (q : ℝ) (hq : 4 < q) (r : ℕ) :
    ∑ ω : ArrowConfig N M with ω.absUp + r = N / 2,
      ∑ s : Smoothing N M, smoothingWeight (Real.arcosh (Real.sqrt q / 2)) ω s =
      Z6Vr (Real.sqrt (2 + Real.sqrt q)) N M r := by
  rw [sum_smoothingWeight_eq_Z6Vr, half_exp_arcosh_eq_sqrt q hq]

section

/-!
# The finite dart permutation of a smoothed medial torus

A dart is an incident edge slot at a vertex, directed away from that vertex.
Edge reversal and the local smoothing are fixed-point-free involutions. Their
composition follows a smoothed path. Restricting to the darts following a compatible
arrow field gives a finite permutation whose cycles are the oriented loops.

This is a direct combinatorial construction from the definitions above.
-/

/-- The four incident edge slots, in the coordinate convention of `ArrowConfig`. -/
inductive Port
  | west | east | south | north
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.west, .east, .south, .north}, by intro p; cases p <;> simp⟩

/-- An incident edge slot at a medial vertex. -/
abbrev Dart (N M : ℕ) := (Fin N × Fin M) × Port

/-- The two turning pairings. Straight-through strands are excluded. -/
def pairedPort : Bool → Port → Port
  | false, .west => .north
  | false, .north => .west
  | false, .east => .south
  | false, .south => .east
  | true, .west => .south
  | true, .south => .west
  | true, .east => .north
  | true, .north => .east

theorem pairedPort_involutive (b : Bool) : Function.Involutive (pairedPort b) := by
  cases b <;> intro p <;> cases p <;> rfl

variable {N M : ℕ}

/-- Reverse a dart along its indexed torus edge. -/
def edgeReverse : Dart N M → Dart N M
  | ((i, j), .west) => ((prv i, j), .east)
  | ((i, j), .east) => ((nxt i, j), .west)
  | ((i, j), .south) => ((i, prv j), .north)
  | ((i, j), .north) => ((i, nxt j), .south)

@[simp] theorem edgeReverse_involutive : Function.Involutive (@edgeReverse N M) := by
  rintro ⟨⟨i, j⟩, p⟩
  cases p <;> simp only [edgeReverse, prv, nxt,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- The edge-reversal permutation. -/
def edgePerm (N M : ℕ) : Equiv.Perm (Dart N M) :=
  ⟨edgeReverse, edgeReverse, edgeReverse_involutive, edgeReverse_involutive⟩

/-- Reverse direction along the local strand, without crossing a torus edge. -/
def strandReverse (s : Smoothing N M) (d : Dart N M) : Dart N M :=
  (d.1, pairedPort (s d.1) d.2)

@[simp] theorem strandReverse_involutive (s : Smoothing N M) :
    Function.Involutive (strandReverse s) := by
  rintro ⟨v, p⟩
  exact Prod.ext rfl (pairedPort_involutive (s v) p)

/-- The local strand-reversal permutation. -/
def strandPerm (s : Smoothing N M) : Equiv.Perm (Dart N M) :=
  ⟨strandReverse s, strandReverse s,
    strandReverse_involutive s, strandReverse_involutive s⟩

/-- Traverse one torus edge and then turn along the chosen strand at its endpoint. -/
def stepPerm (s : Smoothing N M) : Equiv.Perm (Dart N M) :=
  (edgePerm N M).trans (strandPerm s)

@[simp] theorem stepPerm_apply (s : Smoothing N M) (d : Dart N M) :
    stepPerm s d = strandReverse s (edgeReverse d) := rfl

@[simp] theorem stepPerm_symm_apply (s : Smoothing N M) (d : Dart N M) :
    (stepPerm s).symm d = edgeReverse (strandReverse s d) := rfl

/-- Edge reversal conjugates a path step into its inverse. -/
theorem edgeReverse_step (s : Smoothing N M) (d : Dart N M) :
    edgeReverse (stepPerm s d) = (stepPerm s).symm (edgeReverse d) := by
  simp

/-- Whether a local edge slot points out of its vertex. -/
def localOut (l r d u : Bool) : Port → Bool
  | .west => !l
  | .east => r
  | .south => !d
  | .north => u

/-- Whether a dart agrees with the arrow carried by its edge. -/
def dartOut (ω : ArrowConfig N M) (d : Dart N M) : Bool :=
  localOut (ω.left d.1) (ω.right d.1) (ω.below d.1) (ω.above d.1) d.2

@[simp] theorem dartOut_edgeReverse (ω : ArrowConfig N M) (d : Dart N M) :
    dartOut ω (edgeReverse d) = !dartOut ω d := by
  rcases d with ⟨⟨i, j⟩, p⟩
  cases p <;> simp only [dartOut, localOut, edgeReverse, ArrowConfig.left,
    ArrowConfig.right, ArrowConfig.below, ArrowConfig.above, prv, nxt,
    Equiv.symm_apply_apply, Bool.not_not]

theorem localOut_pairedPort (s l r d u : Bool) (h : Compatible s l r d u) (p : Port) :
    localOut l r d u (pairedPort s p) = !localOut l r d u p := by
  revert s l r d u p
  decide

theorem dartOut_strandReverse {ω : ArrowConfig N M} {s : Smoothing N M}
    (h : CompatibleConfig ω s) (d : Dart N M) :
    dartOut ω (strandReverse s d) = !dartOut ω d :=
  localOut_pairedPort _ _ _ _ _ (h d.1) d.2

/-- Compatible arrows are preserved when following a full smoothed-path step. -/
theorem dartOut_step {ω : ArrowConfig N M} {s : Smoothing N M}
    (h : CompatibleConfig ω s) (d : Dart N M) :
    dartOut ω (stepPerm s d) = dartOut ω d := by
  rw [stepPerm_apply, dartOut_strandReverse h, dartOut_edgeReverse, Bool.not_not]

/-- One directed representative of every edge, selected by its arrow. -/
abbrev DirectedDart (ω : ArrowConfig N M) := {d : Dart N M // dartOut ω d = true}

/-- Following the arrows and smoothing gives a permutation of directed edges. -/
def directedStep (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) : Equiv.Perm (DirectedDart ω) :=
  (stepPerm s).subtypeEquiv (fun d => by rw [dartOut_step h])

@[simp] theorem directedStep_val (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) :
    (directedStep ω s h d).val = stepPerm s d.val := rfl

/-- Cyclic reindexing of a directed smoothed loop is precisely the same-cycle relation. -/
abbrev DirectedLoop (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) :=
  Quotient (Equiv.Perm.SameCycle.setoid (directedStep ω s h))

instance (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) : Fintype (DirectedLoop ω s h) :=
  Fintype.ofFinite _

/-- The loop containing a directed edge. Every directed edge has exactly one such class. -/
def directedLoopOf (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) : DirectedLoop ω s h :=
  Quotient.mk _ d

/-- A full path step stays on the same loop. -/
theorem directedLoopOf_step (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) :
    directedLoopOf ω s h (directedStep ω s h d) = directedLoopOf ω s h d := by
  apply Quotient.sound
  exact (Equiv.Perm.SameCycle.refl (directedStep ω s h) d).apply_left

end

section

/-!
# Directed darts enumerate each indexed torus edge once

The edge index is its left/lower endpoint and a horizontal/vertical Boolean.
This keeps parallel edges distinct. The equivalence below proves that the cycles of
`directedStep` really partition the edge set, not merely a collection of edge slots.
-/

abbrev MedialEdge (N M : ℕ) := (Fin N × Fin M) × Bool

variable {N M : ℕ}

/-- Forget the choice of direction of a dart. -/
def dartEdge : Dart N M → MedialEdge N M
  | ((i, j), .west) => ((prv i, j), false)
  | ((i, j), .east) => ((i, j), false)
  | ((i, j), .south) => ((i, prv j), true)
  | ((i, j), .north) => ((i, j), true)

@[simp] theorem dartEdge_edgeReverse (d : Dart N M) :
    dartEdge (edgeReverse d) = dartEdge d := by
  rcases d with ⟨⟨i, j⟩, p⟩
  cases p <;> simp only [dartEdge, edgeReverse, prv, nxt, Equiv.symm_apply_apply]

/-- The dart on an indexed edge that follows its arrow. -/
def arrowDart (ω : ArrowConfig N M) : MedialEdge N M → Dart N M
  | ((i, j), false) => if ω.horiz (i, j) then ((i, j), .east) else ((nxt i, j), .west)
  | ((i, j), true) => if ω.vert (i, j) then ((i, j), .north) else ((i, nxt j), .south)

theorem dartOut_arrowDart (ω : ArrowConfig N M) (e : MedialEdge N M) :
    dartOut ω (arrowDart ω e) = true := by
  rcases e with ⟨⟨i, j⟩, b⟩
  cases b <;>
    simp only [arrowDart] <;> split_ifs with h <;>
    simp only [dartOut, localOut, ArrowConfig.left, ArrowConfig.right,
      ArrowConfig.below, ArrowConfig.above, prv, nxt, Equiv.symm_apply_apply, h,
      Bool.not_false]

theorem dartEdge_arrowDart (ω : ArrowConfig N M) (e : MedialEdge N M) :
    dartEdge (arrowDart ω e) = e := by
  rcases e with ⟨⟨i, j⟩, b⟩
  cases b <;> simp only [arrowDart] <;> split_ifs <;>
    simp only [dartEdge, prv, nxt, Equiv.symm_apply_apply]

theorem arrowDart_dartEdge (ω : ArrowConfig N M) (d : DirectedDart ω) :
    arrowDart ω (dartEdge d.val) = d.val := by
  rcases d with ⟨⟨⟨i, j⟩, p⟩, hd⟩
  cases p <;>
    simp only [dartOut, localOut, ArrowConfig.left, ArrowConfig.right,
      ArrowConfig.below, ArrowConfig.above, Bool.not_eq_true'] at hd <;>
    simp only [dartEdge, arrowDart, hd, Bool.false_eq_true, ↓reduceIte,
      prv, nxt, Equiv.apply_symm_apply]

/-- The arrow field selects exactly one directed dart for each indexed edge. -/
def edgeDirectedEquiv (ω : ArrowConfig N M) : MedialEdge N M ≃ DirectedDart ω where
  toFun e := ⟨arrowDart ω e, dartOut_arrowDart ω e⟩
  invFun d := dartEdge d.val
  left_inv := dartEdge_arrowDart ω
  right_inv d := Subtype.ext (arrowDart_dartEdge ω d)

end

section

variable {N M : ℕ}

/-!
# A canonical orientation of every smoothed loop

On an even medial torus the checkerboard arrow field has alternating types 5 and 6.
Both turning pairings are compatible at every vertex. It therefore gives a canonical
orientation and an actual cyclic-orbit carrier for the loops of every smoothing.
This does not impose any turning-number or homology condition on those loops.
-/

/-- Checkerboard colour of a medial vertex. -/
def checker (v : Fin N × Fin M) : Bool := decide ((v.1.val + v.2.val) % 2 = 0)

private theorem nxt_mod_two (hN : Even N) (i : Fin N) :
    (nxt i).val % 2 = 1 - i.val % 2 := by
  have hn : N % 2 = 0 := by grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  rw [nxt, coe_finRotate]
  split_ifs with hi
  · subst i
    simp [Fin.val_last]
    omega
  · omega

theorem checker_nxt_x (hN : Even N) (i : Fin N) (j : Fin M) :
    checker (nxt i, j) = !checker (i, j) := by
  have hn := nxt_mod_two hN i
  by_cases ha : ((nxt i).val + j.val) % 2 = 0
  · have hb : (i.val + j.val) % 2 ≠ 0 := by omega
    simp only [checker, ha, hb, decide_true, decide_false, Bool.not_false]
  · have hb : (i.val + j.val) % 2 = 0 := by omega
    simp only [checker, ha, hb, decide_true, decide_false, Bool.not_true]

theorem checker_nxt_y (hM : Even M) (i : Fin N) (j : Fin M) :
    checker (i, nxt j) = !checker (i, j) := by
  have hm := nxt_mod_two hM j
  by_cases ha : (i.val + (nxt j).val) % 2 = 0
  · have hb : (i.val + j.val) % 2 ≠ 0 := by omega
    simp only [checker, ha, hb, decide_true, decide_false, Bool.not_false]
  · have hb : (i.val + j.val) % 2 = 0 := by omega
    simp only [checker, ha, hb, decide_true, decide_false, Bool.not_true]

theorem checker_prv_x (hN : Even N) (i : Fin N) (j : Fin M) :
    checker (prv i, j) = !checker (i, j) := by
  have h := checker_nxt_x hN (prv i) j
  simp only [nxt, prv, Equiv.apply_symm_apply] at h
  simp_all

theorem checker_prv_y (hM : Even M) (i : Fin N) (j : Fin M) :
    checker (i, prv j) = !checker (i, j) := by
  have h := checker_nxt_y hM i (prv j)
  simp only [nxt, prv, Equiv.apply_symm_apply] at h
  simp_all

/-- Orient each edge with its black checkerboard face on the same side. -/
def checkerArrows (N M : ℕ) : ArrowConfig N M where
  horiz v := checker v
  vert v := !checker v

/-- Both pairings are compatible with the canonical checkerboard orientation. -/
theorem checkerArrows_compatible (hN : Even N) (hM : Even M) (s : Smoothing N M) :
    CompatibleConfig (checkerArrows N M) s := by
  rintro ⟨i, j⟩
  change Compatible (s (i, j)) (checker (prv i, j)) (checker (i, j))
    (!checker (i, prv j)) (!checker (i, j))
  rw [checker_prv_x hN, checker_prv_y hM, Bool.not_not]
  cases s (i, j) <;> cases checker (i, j) <;> decide

/-- The canonically oriented loops of a smoothing, as cyclic classes of directed darts. -/
abbrev Loop (hN : Even N) (hM : Even M) (s : Smoothing N M) :=
  DirectedLoop (checkerArrows N M) s (checkerArrows_compatible hN hM s)

/-- Number of smoothed loops, with one canonical orientation per loop. -/
def loopCount (hN : Even N) (hM : Even M) (s : Smoothing N M) : ℕ :=
  Fintype.card (Loop hN hM s)

/-!
# Indexed primal and dual diamond graphs on the even medial torus

The face labelled `(i,j)` has centre `(i+1/2,j+1/2)`. At the medial vertex `(i,j)`
the four faces are NE `(i,j)`, NW `(i-1,j)`, SW `(i-1,j-1)`, SE `(i,j-1)`.
The diamond edge of colour `c` joins the two opposite faces of that colour.
Each medial vertex indexes one primal and one dual edge, even when endpoints coincide
for small periods. Only the connectivity graph forgets loops and edge multiplicities;
the configuration and its weight keep the complete indexed edge set.
-/

/-- Face centres of one checkerboard colour: `true` primal, `false` dual. -/
abbrev FaceVertex (N M : ℕ) (c : Bool) := {v : Fin N × Fin M // checker v = c}

/-- An independent open/closed state on every diamond edge, indexed by its medial midpoint. -/
abbrev RCConfig (N M : ℕ) := Fin N × Fin M → Bool

/-- The raw endpoints of the diamond edge at a medial vertex. -/
def faceEndpointRaw (c : Bool) (v : Fin N × Fin M) (b : Bool) : Fin N × Fin M :=
  if checker v = c then
    if b then (prv v.1, prv v.2) else v
  else if b then (v.1, prv v.2) else (prv v.1, v.2)

theorem checker_faceEndpointRaw (hN : Even N) (hM : Even M) (c : Bool)
    (v : Fin N × Fin M) (b : Bool) : checker (faceEndpointRaw c v b) = c := by
  rcases v with ⟨i, j⟩
  unfold faceEndpointRaw
  by_cases hc : checker (i, j) = c
  · simp only [hc, ite_true]
    cases b
    · exact hc
    · change checker (prv i, prv j) = c
      rw [checker_prv_x hN, checker_prv_y hM, Bool.not_not, hc]
  · simp only [hc, ite_false]
    cases b
    · grind [checker_prv_x]
    · grind [checker_prv_y]

/-- The two endpoints with their actual face-colour membership proved. -/
def faceEndpoint (hN : Even N) (hM : Even M) (c : Bool)
    (v : Fin N × Fin M) (b : Bool) : FaceVertex N M c :=
  ⟨faceEndpointRaw c v b, checker_faceEndpointRaw hN hM c v b⟩

/-- The open connectivity graph, on all vertices including isolated ones. -/
def diamondOpenGraph (hN : Even N) (hM : Even M) (c : Bool)
    (A : RCConfig N M) : SimpleGraph (FaceVertex N M c) :=
  SimpleGraph.fromEdgeSet {p | ∃ v, A v = true ∧
    p = s(faceEndpoint hN hM c v false, faceEndpoint hN hM c v true)}

/-- The finite cluster count; endpoint multiplicity has no effect on connectivity. -/
def clusterCount (hN : Even N) (hM : Even M) (c : Bool)
    (A : RCConfig N M) : ℕ :=
  Nat.card (diamondOpenGraph hN hM c A).ConnectedComponent

/-- Number of open indexed edges. -/
def openCount (A : RCConfig N M) : ℕ := (univ.filter fun v => A v = true).card

/-- Number of closed indexed edges. -/
def closedCount (A : RCConfig N M) : ℕ := (univ.filter fun v => A v = false).card

theorem openCount_add_closedCount (A : RCConfig N M) :
    openCount A + closedCount A = N * M := by
  simpa [openCount, closedCount, Bool.not_eq_true, card_univ,
    Fintype.card_prod, Fintype.card_fin] using Finset.card_filter_add_card_filter_not (s := univ)
      (fun v : Fin N × Fin M => A v = true)

/-- The closed dual edge is open exactly when the primal edge is closed. -/
def dualConfig (A : RCConfig N M) : RCConfig N M := fun v => !A v

/-- The open/closed-to-pairing dictionary at a primal/dual crossing. -/
def rcSmoothing (A : RCConfig N M) : Smoothing N M := fun v => Bool.xor (checker v) (A v)

/-- Recover the primal edge states from the pairing field. -/
def smoothingRC (s : Smoothing N M) : RCConfig N M := fun v => Bool.xor (checker v) (s v)

@[simp] theorem smoothingRC_rcSmoothing (A : RCConfig N M) : smoothingRC (rcSmoothing A) = A := by
  funext v
  change Bool.xor (checker v) (Bool.xor (checker v) (A v)) = A v
  cases checker v <;> cases A v <;> rfl

@[simp] theorem rcSmoothing_smoothingRC (s : Smoothing N M) : rcSmoothing (smoothingRC s) = s := by
  funext v
  change Bool.xor (checker v) (Bool.xor (checker v) (s v)) = s v
  cases checker v <;> cases s v <;> rfl

/-- The local crossing dictionary is a genuine bijection, without counting arguments. -/
def rcSmoothingEquiv (N M : ℕ) : RCConfig N M ≃ Smoothing N M where
  toFun := rcSmoothing
  invFun := smoothingRC
  left_inv := smoothingRC_rcSmoothing
  right_inv := rcSmoothing_smoothingRC

/-- The critical torus RC weight on the actual indexed diamond graph. -/
def torusRCWeight (hN : Even N) (hM : Even M) (q : Set.Ici (1 : ℝ))
    (A : RCConfig N M) : ℝ :=
  (rcCriticalParameter q).val ^ openCount A *
    (1 - (rcCriticalParameter q).val) ^ closedCount A *
      q.val ^ clusterCount hN hM true A

/-!
# Translating the dual diamond graph to the primal colour

A horizontal unit translation exchanges the face colours and carries every indexed
diamond edge to the corresponding edge. This lets the already proved primal ribbon
theory apply to the actual complementary dual configuration.
-/

/-- Translate an indexed configuration one unit horizontally. -/
def shiftRCConfig (A : RCConfig N M) : RCConfig N M := fun v => A (prv v.1, v.2)

@[simp] theorem shiftRCConfig_nxt (A : RCConfig N M) (v : Fin N × Fin M) :
    shiftRCConfig A (nxt v.1, v.2) = A v := by
  rw [shiftRCConfig, nxt, prv, Equiv.symm_apply_apply]

/-- The complementary dual configuration, represented on the primal-colour carrier. -/
def translatedDualConfig (A : RCConfig N M) : RCConfig N M := shiftRCConfig (dualConfig A)

end

end PottsDiscontinuity.Torus
