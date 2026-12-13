module

public import PottsDiscontinuity.SixVertex.BlockPerronFrobenius
public import PottsDiscontinuity.Torus.DiamondGraph

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Torus

open Finset SixVertex
open scoped Classical

section

variable {N M : ℕ}

/-!
# Algebraic crossings of actual directed loop orbits

Crossings are signed intersections with a fixed row of vertical edges. Grouping the
edge sum by the genuine permutation cycles proves the row-flux formula and the lower
bound on total absolute vertical crossings in a prescribed six-vertex sector.
No turning-number, simplicity, parallelism, or genus assumption is used.
-/

/-- Signed crossing of row `j` by a directed edge. -/
def verticalCross (j : Fin M) : Dart N M → ℤ
  | ((_, k), .north) => if k = j then 1 else 0
  | ((_, k), .south) => if prv k = j then -1 else 0
  | (_, .west) => 0
  | (_, .east) => 0

theorem verticalCross_edgeReverse (j : Fin M) (d : Dart N M) :
    verticalCross j (edgeReverse d) = -verticalCross j d := by
  rcases d with ⟨⟨i, k⟩, p⟩
  cases p <;> simp only [verticalCross, edgeReverse, prv, nxt,
    Equiv.symm_apply_apply, neg_zero, neg_ite, neg_neg]

/-- A genuine finite sum over the directed edges in one cyclic orbit. -/
def loopSum (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (f : Dart N M → ℤ) (q : DirectedLoop ω s h) : ℤ := 
  ∑ d : DirectedDart ω with directedLoopOf ω s h d = q, f d.val

/-- The directed loop classes partition the indexed edge set. -/
theorem sum_loopSum (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (f : Dart N M → ℤ) :
    ∑ q : DirectedLoop ω s h, loopSum ω s h f q = ∑ d : DirectedDart ω, f d.val := Finset.sum_fiberwise ..

/-- The algebraic vertical intersection number of one loop with a fixed reference row. -/
def loopVertical (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) (q : DirectedLoop ω s h) : ℤ :=
  loopSum ω s h (verticalCross j) q

theorem verticalCross_arrowDart (ω : ArrowConfig N M) (j : Fin M)
    (v : Fin N × Fin M) (b : Bool) :
    verticalCross j (arrowDart ω (v, b)) =
      if b then (if v.2 = j then (if ω.vert v then 1 else -1) else 0) else 0 := by
  cases b <;> simp only [arrowDart] <;> split_ifs <;>
    simp_all only [verticalCross, prv, nxt, Equiv.symm_apply_apply, ite_true, ite_false]

/-- The signed crossing sum over all directed edges is twice the number of up arrows minus N. -/
theorem sum_verticalCross (ω : ArrowConfig N M) (j : Fin M) :
    ∑ d : DirectedDart ω, verticalCross j d.val = 2 * ω.rowUp j - N := by
  rw [← (edgeDirectedEquiv ω).sum_comp]
  change ∑ e : MedialEdge N M, verticalCross j (arrowDart ω e) = _
  rw [Fintype.sum_prod_type]
  simp_rw [verticalCross_arrowDart]
  simp [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, add_zero]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq', mem_univ, ite_true]
  have hs : ∀ b : Bool, (if b then 1 else -1) =
      2 * (if b = true then 1 else 0) - 1 := by decide
  simp_rw [hs]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [ArrowConfig.rowUp]

/-- The source's signed row-flux identity, for the actual cyclic loop carrier. -/
theorem sum_loopVertical (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) :
    ∑ q : DirectedLoop ω s h, loopVertical ω s h j q = 2 * ω.absUp - N := by
  change ∑ q : DirectedLoop ω s h, loopSum ω s h (verticalCross j) q = _
  rw [sum_loopSum, sum_verticalCross, rowUp_eq_absUp h.iceRule]

/-- Total absolute intersection count, prior to division by two in the definition of U. -/
def verticalMass (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) : ℕ :=
  ∑ q : DirectedLoop ω s h, (loopVertical ω s h j q).natAbs

/-- A configuration with `N/2-r` up arrows has at least `2r` absolute vertical loop crossings.
This is the counting part of the up-arrow counting argument in the proof of Corollary 3.13
(Section 3.3.1); it does not use parallelism of loops. -/
theorem two_mul_sector_le_verticalMass (hN : Even N) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : CompatibleConfig ω s) (j : Fin M) {r : ℕ}
    (hr : ω.absUp + r = N / 2) : 2 * r ≤ verticalMass ω s h j := by
  have he : N % 2 = 0 := by grind
  have hflux := sum_loopVertical ω s h j
  have hs : ∑ q : DirectedLoop ω s h, loopVertical ω s h j q = -(2 * r) := by
    omega
  have hb := Finset.abs_sum_le_sum_abs
    (fun q : DirectedLoop ω s h => loopVertical ω s h j q) univ
  rw [hs, abs_neg, abs_of_nonneg (by positivity)] at hb
  have hm : verticalMass ω s h j =
      ∑ q : DirectedLoop ω s h, |loopVertical ω s h j q| := by
    simp [verticalMass, Nat.cast_sum, Int.natCast_natAbs]
  omega

/-!
# Vertical winding counts and the sector bound

Parity of the signed flux proves the evenness of the total absolute vertical winding
without a classification of essential loops. The canonical checkerboard orientation
then defines the unoriented RC statistic U using the actual smoothed loop cycles.
Its independence of other choices of loop orientation is a separate proof obligation.
-/

/-- Parity, rather than parallelism of essential loops, already proves that the total
absolute vertical winding is even. -/
theorem verticalMass_even (hN : Even N) (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) : Even (verticalMass ω s h j) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  calc
    _ =
        ((∑ q : DirectedLoop ω s h, loopVertical ω s h j q : ℤ) : ZMod 2) := by
      simp [verticalMass, Nat.cast_sum, Int.cast_sum, ZMod.natAbs_mod_two]
    _ = (2 * ω.absUp - N : ℤ) := by rw [sum_loopVertical]
    _ = 0 := by
      have hn := hN.natCast_zmod_two
      have htwo : (2 : ZMod 2) = 0 := by decide
      simp [*]

/-- Half the actual absolute vertical displacement winding, for a directed loop partition. -/
def verticalWindingCount (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) : ℕ := verticalMass ω s h j / 2

theorem two_mul_verticalWindingCount (hN : Even N) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : CompatibleConfig ω s) (j : Fin M) :
    2 * verticalWindingCount ω s h j = verticalMass ω s h j := Nat.mul_div_cancel' (verticalMass_even hN ω s h j).two_dvd

/-- The up-arrow sector forces at least r pairs of absolute vertical windings. -/
theorem sector_le_verticalWindingCount (hN : Even N) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : CompatibleConfig ω s) (j : Fin M) {r : ℕ}
    (hr : ω.absUp + r = N / 2) : r ≤ verticalWindingCount ω s h j := by
  have hb := two_mul_sector_le_verticalMass hN ω s h j hr
  grind [two_mul_verticalWindingCount]

/-- The RC loop-count statistic ell, using the canonical orientation of its smoothing. -/
def rcLoopCount (hN : Even N) (hM : Even M) (A : RCConfig N M) : ℕ :=
  loopCount hN hM (rcSmoothing A)

/-- The RC vertical statistic U: half the sum of absolute vertical windings of its loops.
The row is an explicit nonempty reference-line index; there is no empty-torus fallback. -/
def rcVerticalWinding (hN : Even N) (hM : Even M) (j : Fin M)
    (A : RCConfig N M) : ℕ :=
  verticalWindingCount (checkerArrows N M) (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) j

/-!
# Discrete vertical homology of the smoothed loop cycles

An elementary coboundary calculation shows that a closed orbit has the same signed
intersection with every horizontal reference row. Summing those intersections gives
its lifted vertical displacement. Thus the crossing statistic has its actual winding
meaning, independently of any turning-number classification.
-/

theorem loopSum_sub (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (f g : Dart N M → ℤ) (q : DirectedLoop ω s h) :
    loopSum ω s h (fun d => f d - g d) q = loopSum ω s h f q - loopSum ω s h g q := Finset.sum_sub_distrib ..

/-- Reindexing a cyclic orbit by its path step does not change its sum. -/
theorem loopSum_step (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (f : Dart N M → ℤ) (q : DirectedLoop ω s h) :
    loopSum ω s h (fun d => f (stepPerm s d)) q = loopSum ω s h f q := by
  unfold loopSum
  simp [Finset.sum_filter]
  refine Fintype.sum_equiv (directedStep ω s h) _ _ ?_
  simp [directedLoopOf_step]

/-- A row-indicator potential on the initial vertex of a dart. -/
def rowPotential (j : Fin M) (d : Dart N M) : ℤ := if d.1.2 = j then 1 else 0

/-- Adjacent reference-row cocycles differ by a vertex coboundary. -/
theorem verticalCross_sub_prv (s : Smoothing N M) (j : Fin M) (d : Dart N M) :
    verticalCross j d - verticalCross (prv j) d =
      rowPotential j d - rowPotential j (stepPerm s d) := by
  rcases d with ⟨⟨i, k⟩, p⟩
  have hn : nxt k = j ↔ k = prv j := by
    grind
  cases p <;>
    simp only [verticalCross, rowPotential, stepPerm_apply, strandReverse,
      edgeReverse, hn, (finRotate M).symm.injective.eq_iff, sub_self]
  all_goals
    omega

/-- A closed loop has equal intersection with two adjacent horizontal reference rows. -/
theorem loopVertical_prv (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) (q : DirectedLoop ω s h) :
    loopVertical ω s h j q = loopVertical ω s h (prv j) q := by
  have hb : loopSum ω s h (fun d => verticalCross j d - verticalCross (prv j) d) q = 0 := by
    simp_rw [verticalCross_sub_prv s j]
    rw [loopSum_sub, loopSum_step, sub_self]
  rw [loopSum_sub] at hb
  exact sub_eq_zero.mp hb

/-- The intersection number is independent of the chosen horizontal reference row. -/
theorem loopVertical_eq (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j k : Fin M) (q : DirectedLoop ω s h) :
    loopVertical ω s h j q = loopVertical ω s h k q := by
  have hz : ∀ l : Fin M, loopVertical ω s h l q = loopVertical ω s h ⟨0, Fin.pos j⟩ q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
    intro l
    induction l using Fin.induction with
    | zero => rfl
    | succ l ih =>
      rw [loopVertical_prv, prv_succ]
      exact ih
  grind

/-- Vertical displacement in the integer lift of one directed torus edge. -/
def verticalIncrement : Dart N M → ℤ
  | (_, .north) => 1
  | (_, .south) => -1
  | (_, .west) => 0
  | (_, .east) => 0

theorem sum_verticalCross_rows (d : Dart N M) :
    ∑ j : Fin M, verticalCross j d = verticalIncrement d := by
  rcases d with ⟨⟨i, k⟩, p⟩
  cases p <;> simp [verticalCross, verticalIncrement]

/-- The winding is exactly the lifted vertical displacement divided by the vertical period:
this integral identity avoids division and has no zero-period fallback. -/
theorem loop_vertical_displacement (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) (q : DirectedLoop ω s h) :
    loopSum ω s h verticalIncrement q = M * loopVertical ω s h j q := by
  calc
    _ =
        ∑ k : Fin M, loopVertical ω s h k q := by
      unfold loopVertical loopSum
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => (sum_verticalCross_rows d.val).symm
    _ = ∑ _k : Fin M, loopVertical ω s h j q :=
      Finset.sum_congr rfl fun k _ => loopVertical_eq ω s h k j q
    _ = _ := by simp

end

section

variable {N M : ℕ}

/-!
# Orientation of a smoothed loop is one Boolean per cyclic orbit

A fixed compatible arrow field is used solely to select a canonical direction on each
loop. Every dart has a canonical loop class, invariant under both local strand pairing
and edge reversal. Any other compatible arrow field has a well-defined orientation
on those classes. The checkerboard module supplies such a reference field for every
smoothing of an even torus.
-/

/-- A function invariant under one permutation step has equal values on each cyclic orbit. -/
theorem sameCycle_invariant {α β : Type*} [Finite α] (P : Equiv.Perm α) (f : α → β)
    (hf : ∀ d, f (P d) = f d) {d e : α} (h : P.SameCycle d e) : f d = f e := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  clear hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hf]
    exact ih

variable (ω₀ : ArrowConfig N M) (s : Smoothing N M) (h₀ : CompatibleConfig ω₀ s)

/-- Canonical loop class of an arbitrary dart, aligning its edge with the reference arrows. -/
def loopOfDart (d : Dart N M) : DirectedLoop ω₀ s h₀ :=
  directedLoopOf ω₀ s h₀ (edgeDirectedEquiv ω₀ (dartEdge d))

theorem loopOfDart_of_out (d : Dart N M) (hd : dartOut ω₀ d = true) :
    loopOfDart ω₀ s h₀ d = directedLoopOf ω₀ s h₀ ⟨d, hd⟩ := by
  apply congrArg (directedLoopOf ω₀ s h₀)
  exact Subtype.ext (arrowDart_dartEdge ω₀ ⟨d, hd⟩)

@[simp] theorem loopOfDart_edgeReverse (d : Dart N M) :
    loopOfDart ω₀ s h₀ (edgeReverse d) = loopOfDart ω₀ s h₀ d := by
  unfold loopOfDart
  rw [dartEdge_edgeReverse]

theorem directedLoopOf_symm_step (d : DirectedDart ω₀) :
    directedLoopOf ω₀ s h₀ ((directedStep ω₀ s h₀).symm d) =
      directedLoopOf ω₀ s h₀ d := by
  have h := directedLoopOf_step ω₀ s h₀ ((directedStep ω₀ s h₀).symm d)
  simp_all

/-- The two edge slots of a strand belong to the same canonical loop. -/
theorem loopOfDart_strandReverse (d : Dart N M) :
    loopOfDart ω₀ s h₀ (strandReverse s d) = loopOfDart ω₀ s h₀ d := by
  by_cases hd : dartOut ω₀ d = true
  · let x : DirectedDart ω₀ := ⟨d, hd⟩
    calc
      _ =
          loopOfDart ω₀ s h₀ (edgeReverse (strandReverse s d)) :=
        (loopOfDart_edgeReverse ω₀ s h₀ _).symm
      _ = directedLoopOf ω₀ s h₀ ((directedStep ω₀ s h₀).symm x) := loopOfDart_of_out ..
      _ = directedLoopOf ω₀ s h₀ x := directedLoopOf_symm_step ω₀ s h₀ x
      _ = _ := (loopOfDart_of_out ω₀ s h₀ d hd).symm
  · have hd' : dartOut ω₀ (edgeReverse d) = true := by
      simp_all
    let x : DirectedDart ω₀ := ⟨edgeReverse d, hd'⟩
    let y := directedStep ω₀ s h₀ x
    have hy : y.val = strandReverse s d := by
      change strandReverse s (edgeReverse (edgeReverse d)) = _
      rw [edgeReverse_involutive]
    calc
      _ = directedLoopOf ω₀ s h₀ y := by
        rw [← hy]
        exact loopOfDart_of_out ..
      _ = directedLoopOf ω₀ s h₀ x := directedLoopOf_step ω₀ s h₀ x
      _ = loopOfDart ω₀ s h₀ (edgeReverse d) :=
        (loopOfDart_of_out ω₀ s h₀ _ hd').symm
      _ = _ := loopOfDart_edgeReverse ω₀ s h₀ d

@[simp] theorem loopOfDart_step (d : Dart N M) :
    loopOfDart ω₀ s h₀ (stepPerm s d) = loopOfDart ω₀ s h₀ d := by
  rw [stepPerm_apply, loopOfDart_strandReverse, loopOfDart_edgeReverse]

/-- The orientation of another compatible arrow field on each reference-oriented loop. -/
def loopOrientation (ω : ArrowConfig N M) (h : CompatibleConfig ω s) :
    DirectedLoop ω₀ s h₀ → Bool :=
  Quotient.lift (fun d : DirectedDart ω₀ => dartOut ω d.val) (by
    intro d e hde
    exact sameCycle_invariant (directedStep ω₀ s h₀) (fun x => dartOut ω x.val)
      (fun x => dartOut_step h x.val) hde)

@[simp] theorem loopOrientation_apply (ω : ArrowConfig N M) (h : CompatibleConfig ω s)
    (d : DirectedDart ω₀) :
    loopOrientation ω₀ s h₀ ω h (directedLoopOf ω₀ s h₀ d) = dartOut ω d.val := rfl

/-- The Boolean orientation on the loop recovers the arrow on every dart. -/
theorem dartOut_eq_loopOrientation (ω : ArrowConfig N M) (h : CompatibleConfig ω s)
    (d : Dart N M) :
    dartOut ω d = if dartOut ω₀ d then loopOrientation ω₀ s h₀ ω h (loopOfDart ω₀ s h₀ d)
      else !loopOrientation ω₀ s h₀ ω h (loopOfDart ω₀ s h₀ d) := by
  by_cases hd : dartOut ω₀ d = true
  · simp [hd, loopOfDart_of_out, loopOrientation_apply]
  · have hd' : dartOut ω₀ (edgeReverse d) = true := by
      simp_all
    simp [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ite_false, ← loopOfDart_edgeReverse ω₀ s h₀ d, loopOfDart_of_out, loopOrientation_apply, dartOut_edgeReverse, Bool.not_not]

end

section

variable {N M : ℕ}
variable (ω₀ ω₁ : ArrowConfig N M) (s : Smoothing N M)
variable (h₀ : CompatibleConfig ω₀ s) (h₁ : CompatibleConfig ω₁ s)

/-!
# Changing loop orientations preserves the underlying cyclic edge partition

The quotient equivalence below aligns each edge with the new arrow field. It does
not assume anything about the homology or turning numbers of the loops.
-/

/-- Send a reference-oriented cyclic class to the same edge loop in another orientation. -/
def reorientLoop : DirectedLoop ω₀ s h₀ → DirectedLoop ω₁ s h₁ :=
  Quotient.lift (fun d : DirectedDart ω₀ => loopOfDart ω₁ s h₁ d.val) (by
    intro d e hde
    exact sameCycle_invariant (directedStep ω₀ s h₀) (fun x => loopOfDart ω₁ s h₁ x.val)
      (fun x => loopOfDart_step ω₁ s h₁ x.val) hde)

theorem reorientLoop_loopOfDart (d : Dart N M) :
    reorientLoop ω₀ ω₁ s h₀ h₁ (loopOfDart ω₀ s h₀ d) = loopOfDart ω₁ s h₁ d := by
  change loopOfDart ω₁ s h₁ (arrowDart ω₀ (dartEdge d)) = _
  unfold loopOfDart
  rw [dartEdge_arrowDart]

theorem reorientLoop_inverse (q : DirectedLoop ω₀ s h₀) :
    reorientLoop ω₁ ω₀ s h₁ h₀ (reorientLoop ω₀ ω₁ s h₀ h₁ q) = q := by
  refine Quotient.inductionOn q ?_
  intro d
  change reorientLoop ω₁ ω₀ s h₁ h₀ (loopOfDart ω₁ s h₁ d.val) =
    directedLoopOf ω₀ s h₀ d
  rw [reorientLoop_loopOfDart, loopOfDart_of_out]

/-- An explicit equivalence of the actual loop carriers before and after reversal choices. -/
def loopReorientEquiv : DirectedLoop ω₀ s h₀ ≃ DirectedLoop ω₁ s h₁ where
  toFun := reorientLoop ω₀ ω₁ s h₀ h₁
  invFun := reorientLoop ω₁ ω₀ s h₁ h₀
  left_inv := reorientLoop_inverse ω₀ ω₁ s h₀ h₁
  right_inv := reorientLoop_inverse ω₁ ω₀ s h₁ h₀

/-- Align the representative of each indexed edge with the new arrow field. -/
def edgeReorientEquiv : DirectedDart ω₀ ≃ DirectedDart ω₁ :=
  (edgeDirectedEquiv ω₀).symm.trans (edgeDirectedEquiv ω₁)

@[simp] theorem edgeReorientEquiv_val (d : DirectedDart ω₀) :
    (edgeReorientEquiv ω₀ ω₁ d).val = arrowDart ω₁ (dartEdge d.val) := rfl

theorem loopReorientEquiv_apply (d : DirectedDart ω₀) :
    loopReorientEquiv ω₀ ω₁ s h₀ h₁ (directedLoopOf ω₀ s h₀ d) =
      directedLoopOf ω₁ s h₁ (edgeReorientEquiv ω₀ ω₁ d) := rfl

/-- A cycle sum after reorientation is a sum over the same indexed edges. -/
theorem loopSum_reorient_edges (f : Dart N M → ℤ) (q : DirectedLoop ω₀ s h₀) :
    loopSum ω₁ s h₁ f (loopReorientEquiv ω₀ ω₁ s h₀ h₁ q) =
      loopSum ω₀ s h₀ (fun d => f (arrowDart ω₁ (dartEdge d))) q := by
  unfold loopSum
  rw [Finset.sum_filter, ← (edgeReorientEquiv ω₀ ω₁).sum_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [← loopReorientEquiv_apply ω₀ ω₁ s h₀ h₁ d, Equiv.apply_eq_iff_eq, edgeReorientEquiv_val]

/-- An edge-antisymmetric function changes sign exactly when its loop is reversed. -/
theorem edgeReorient_value (f : Dart N M → ℤ)
    (hf : ∀ d, f (edgeReverse d) = -f d) (d : DirectedDart ω₀) :
    f (edgeReorientEquiv ω₀ ω₁ d).val =
      if loopOrientation ω₀ s h₀ ω₁ h₁ (directedLoopOf ω₀ s h₀ d)
      then f d.val else -f d.val := by
  rw [loopOrientation_apply]
  change _ = _
  by_cases hd : dartOut ω₁ d.val = true
  · simp [hd, ite_true, arrowDart_dartEdge ω₁ ⟨d.val, hd⟩]
  · simp [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ite_false]
    rw [← dartEdge_edgeReverse, arrowDart_dartEdge ω₁ ⟨edgeReverse d.val, by
        simp [*]⟩, hf]

/-- A signed cycle sum of an edge-antisymmetric function is preserved or negated. -/
theorem loopSum_reorient (f : Dart N M → ℤ) (hf : ∀ d, f (edgeReverse d) = -f d)
    (q : DirectedLoop ω₀ s h₀) :
    loopSum ω₁ s h₁ f (loopReorientEquiv ω₀ ω₁ s h₀ h₁ q) =
      if loopOrientation ω₀ s h₀ ω₁ h₁ q then loopSum ω₀ s h₀ f q
      else -loopSum ω₀ s h₀ f q := by
  rw [loopSum_reorient_edges]
  unfold loopSum
  have hv : ∑ d : DirectedDart ω₀ with directedLoopOf ω₀ s h₀ d = q,
      f (arrowDart ω₁ (dartEdge d.val)) =
      ∑ d : DirectedDart ω₀ with directedLoopOf ω₀ s h₀ d = q,
        if loopOrientation ω₀ s h₀ ω₁ h₁ q then f d.val else -f d.val := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← edgeReorientEquiv_val, edgeReorient_value ω₀ ω₁ s h₀ h₁ f hf, (Finset.mem_filter.mp hd).2]
  rw [hv]
  by_cases hq : loopOrientation ω₀ s h₀ ω₁ h₁ q = true
  · simp [hq, ite_true]
  · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ite_false]
    rw [Finset.sum_neg_distrib]

end

section

variable {N M : ℕ}

/-!
# Summing the signed turns over the actual loop partition

The local turn at an outgoing dart is determined by its paired incoming dart.
The loop sums therefore add to the previously defined vertex turn sum. This proves
the bookkeeping and local-table step of Lemma 3.11, but does not assert the discrete
Umlaufsatz or classify the total turn of an individual loop by contractibility.
-/

/-- The signed quarter turn from the paired incoming strand to this outgoing dart. -/
def strandTurn (s : Bool) : Port → ℤ
  | .west | .east => if s then 1 else -1
  | .south | .north => if s then -1 else 1

/-- The two actual strand turns reproduce the local signed table. -/
theorem sum_outgoing_strandTurn (s l r d u : Bool) (h : Compatible s l r d u) :
    ∑ p : Port, (if localOut l r d u p then strandTurn s p else 0) = quarterTurn s l r := by
  revert s l r d u
  decide

/-- Integer turn sum of a single directed loop, measured in quarter turns. -/
def loopTurn (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (q : DirectedLoop ω s h) : ℤ :=
  loopSum ω s h (fun d => strandTurn (s d.1) d.2) q

/-- Total turning of the actual loop cycles equals the sum of the local vertex contributions. -/
theorem sum_loopTurn (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) :
    ∑ q : DirectedLoop ω s h, loopTurn ω s h q = totalQuarterTurn ω s := by
  change ∑ q : DirectedLoop ω s h,
    loopSum ω s h (fun d => strandTurn (s d.1) d.2) q = _
  rw [sum_loopSum,
    ← Finset.sum_subtype (univ.filter fun d => dartOut ω d = true)
    (by intro d; simp) (fun d => strandTurn (s d.1) d.2), Finset.sum_filter,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => sum_outgoing_strandTurn _ _ _ _ _ (h v)

/-! # The discrete rotation sum is divisible by one full turn -/

/-- The four cardinal directions as elements of the discrete angle group. -/
def portAngle : Port → ZMod 4
  | .east => 0
  | .north => 1
  | .west => 2
  | .south => 3

/-- The direction opposite to an incident port. -/
def oppositePort : Port → Port
  | .west => .east
  | .east => .west
  | .south => .north
  | .north => .south

private theorem strandTurn_pair_angle (b : Bool) (p : Port) :
    strandTurn b (pairedPort b (oppositePort p)) =
      portAngle (pairedPort b (oppositePort p)) - portAngle p := by
  cases b <;> cases p <;> decide

/-- At one step of the directed loop, the local turn is the change of direction modulo a full turn. -/
theorem strandTurn_step_angle (s : Smoothing N M) (d : Dart N M) :
    strandTurn (s (stepPerm s d).1) (stepPerm s d).2 =
      portAngle (stepPerm s d).2 - portAngle d.2 := by
  rw [stepPerm_apply, strandReverse]
  rcases d with ⟨v, p⟩
  have he : (edgeReverse (v, p)).2 = oppositePort p := by
    cases p <;> rfl
  simp [he, strandTurn_pair_angle]

/-- Every directed loop has an integral discrete rotation number modulo four turns. -/
theorem loopTurn_mod_four (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (q : DirectedLoop ω s h) :
    (loopTurn ω s h q : ZMod 4) = 0 := by
  have hstep := loopSum_step ω s h (fun d => strandTurn (s d.1) d.2) q
  have hcast :
      loopTurn ω s h q =
        loopSum ω s h (fun d => strandTurn (s (stepPerm s d).1)
          (stepPerm s d).2) q := by
    aesop
  have hlocal :
      loopSum ω s h (fun d => strandTurn (s (stepPerm s d).1)
        (stepPerm s d).2) q =
        ∑ d : DirectedDart ω,
          if directedLoopOf ω s h d = q then
            portAngle (stepPerm s d.val).2 - portAngle d.val.2 else 0 := by
    unfold loopSum
    simp [Finset.sum_filter, Int.cast_sum, Int.cast_ite, Int.cast_zero]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : directedLoopOf ω s h d = q
    · simp [hd]
      exact strandTurn_step_angle ..
    · simp [hd]
  have hangle :
      (∑ d : DirectedDart ω,
        if directedLoopOf ω s h d = q then portAngle (stepPerm s d.val).2 else 0) =
      ∑ d : DirectedDart ω,
        if directedLoopOf ω s h d = q then portAngle d.val.2 else 0 := by
    let g := fun d =>
      if directedLoopOf ω s h d = q then portAngle d.val.2 else 0
    calc
      _ = ∑ d : DirectedDart ω, g (directedStep ω s h d) := by
        apply Finset.sum_congr rfl
        intro d _
        simp [g, directedLoopOf_step]
      _ = _ := Equiv.sum_comp (directedStep ω s h) g
  have hdiff :
      (∑ d : DirectedDart ω,
        if directedLoopOf ω s h d = q then
          portAngle (stepPerm s d.val).2 - portAngle d.val.2 else 0) = 0 := by
    have hsplit : (∑ d : DirectedDart ω,
        if directedLoopOf ω s h d = q then
          portAngle (stepPerm s d.val).2 - portAngle d.val.2 else 0) =
      (∑ d : DirectedDart ω,
        if directedLoopOf ω s h d = q then portAngle (stepPerm s d.val).2 else 0) -
      (∑ d : DirectedDart ω,
        if directedLoopOf ω s h d = q then portAngle d.val.2 else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : directedLoopOf ω s h d = q <;> simp [hd]
    rw [hsplit, hangle, sub_self]
  rw [hcast, hlocal, hdiff]

/-! # Discrete loop turning under reversal of orientation -/

/-- The turn at the other port of the same smoothed strand has opposite sign. -/
theorem strandTurn_pairedPort (s : Bool) (p : Port) :
    strandTurn s (pairedPort s p) = -strandTurn s p := by
  cases s <;> cases p <;> rfl

/-- Reversing an edge and then taking the next smoothed step reverses the local turn. -/
theorem strandTurn_edgeReverse_eq_neg_step (s : Smoothing N M) (d : Dart N M) :
    strandTurn (s (edgeReverse d).1) (edgeReverse d).2 =
      -strandTurn (s (stepPerm s d).1) (stepPerm s d).2 := by
  simp [stepPerm_apply, strandReverse, strandTurn_pairedPort]

/-- Reindexing by one orbit step shows that the turn sum on the reversed loop is negative. -/
theorem loopSum_edgeReverse_turn (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (q : DirectedLoop ω s h) :
    loopSum ω s h (fun d => strandTurn (s (edgeReverse d).1) (edgeReverse d).2) q =
      -loopTurn ω s h q := by
  have hsum :
      loopSum ω s h (fun d => strandTurn (s (edgeReverse d).1) (edgeReverse d).2) q =
        -loopSum ω s h (fun d => strandTurn (s (stepPerm s d).1) (stepPerm s d).2) q := by
    unfold loopSum
    simp [Finset.sum_filter]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hq : directedLoopOf ω s h d = q
    · simp [hq, strandTurn_edgeReverse_eq_neg_step]
    · simp [hq]
  unfold loopTurn
  calc
    _ = -loopSum ω s h (fun d => strandTurn (s (stepPerm s d).1)
        (stepPerm s d).2) q := hsum
    _ = _ := by
      grind [loopSum_step]

private theorem arrowDart_eq_dart_if_direction (ω : ArrowConfig N M) (d : Dart N M) :
    arrowDart ω (dartEdge d) = if dartOut ω d then d else edgeReverse d := by
  by_cases hd : dartOut ω d = true
  · simpa [hd] using arrowDart_dartEdge ω ⟨d, hd⟩
  · have h := arrowDart_dartEdge ω ⟨edgeReverse d, by
        simp_all⟩
    simp_all

/-- A compatible arrow orientation preserves a loop turn, while reversing that loop negates it. -/
theorem loopTurn_reorient (ω₀ ω₁ : ArrowConfig N M) (s : Smoothing N M)
    (h₀ : CompatibleConfig ω₀ s) (h₁ : CompatibleConfig ω₁ s)
    (q : DirectedLoop ω₀ s h₀) :
    loopTurn ω₁ s h₁ (loopReorientEquiv ω₀ ω₁ s h₀ h₁ q) =
      if loopOrientation ω₀ s h₀ ω₁ h₁ q then loopTurn ω₀ s h₀ q
      else -loopTurn ω₀ s h₀ q := by
  unfold loopTurn
  rw [loopSum_reorient_edges]
  let b := loopOrientation ω₀ s h₀ ω₁ h₁ q
  have hpoint (d : DirectedDart ω₀)
      (hd : directedLoopOf ω₀ s h₀ d = q) :
      strandTurn (s (arrowDart ω₁ (dartEdge d.val)).1)
          (arrowDart ω₁ (dartEdge d.val)).2 =
        if b then strandTurn (s d.val.1) d.val.2
        else strandTurn (s (edgeReverse d.val).1) (edgeReverse d.val).2 := by
    have horient : dartOut ω₁ d.val = b := by
      aesop
    rw [arrowDart_eq_dart_if_direction, horient]
    cases b <;> rfl
  have hsum :
      loopSum ω₀ s h₀
          (fun d => strandTurn (s (arrowDart ω₁ (dartEdge d)).1)
            (arrowDart ω₁ (dartEdge d)).2) q =
        loopSum ω₀ s h₀
          (fun d => if b then strandTurn (s d.1) d.2
            else strandTurn (s (edgeReverse d).1) (edgeReverse d).2) q := by
    unfold loopSum
    apply Finset.sum_congr rfl
    intro d hd
    exact hpoint d (Finset.mem_filter.mp hd).2
  rw [hsum]
  by_cases hb : b
  · simp [hb, b]
  · simp [hb, b, loopTurn, loopSum_edgeReverse_turn]

/-! # Integer rotation numbers of the smoothed torus loops

The port-angle cocycle makes the total signed turn an integer multiple of one full
turn. This module records the resulting integer without claiming its homological
classification.
-/

/-- The integer number of full rotations of a directed loop. -/
def loopRotationNumber (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (q : DirectedLoop ω s h) : ℤ :=
  loopTurn ω s h q / 4

/-- The total quarter-turn count is exactly four times its rotation number. -/
theorem loopTurn_eq_four_mul_rotationNumber (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (q : DirectedLoop ω s h) :
    loopTurn ω s h q = 4 * loopRotationNumber ω s h q := by
  have hz := loopTurn_mod_four ω s h q
  have hd : 4 ∣ loopTurn ω s h q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hc := Int.ediv_mul_cancel hd
  dsimp [loopRotationNumber]
  linarith

/-- Reorienting a loop changes the sign of its integer rotation number when the
arrow orientation is reversed. -/
theorem loopRotationNumber_reorient (ω₀ ω₁ : ArrowConfig N M) (s : Smoothing N M)
    (h₀ : CompatibleConfig ω₀ s) (h₁ : CompatibleConfig ω₁ s) (q : DirectedLoop ω₀ s h₀) :
    loopRotationNumber ω₁ s h₁ (loopReorientEquiv ω₀ ω₁ s h₀ h₁ q) =
      if loopOrientation ω₀ s h₀ ω₁ h₁ q then loopRotationNumber ω₀ s h₀ q
      else -loopRotationNumber ω₀ s h₀ q := by
  unfold loopRotationNumber
  rw [loopTurn_reorient]
  split_ifs with hor
  · rfl
  · have ht := loopTurn_eq_four_mul_rotationNumber ω₀ s h₀ q
    omega

/-!
# Vertical winding is independent of loop orientation

The explicit loop equivalence and edge-antisymmetry of algebraic crossings show
that reversing loops preserves their absolute vertical winding. This identifies the
canonical RC statistic U with the winding count in every compatible arrow orientation,
and proves the sector inclusion needed for Corollary 3.13(iii).
-/

/-- A loop's vertical winding is preserved or negated, according to its orientation. -/
theorem loopVertical_reorient (ω₀ ω₁ : ArrowConfig N M) (s : Smoothing N M)
    (h₀ : CompatibleConfig ω₀ s) (h₁ : CompatibleConfig ω₁ s) (j : Fin M)
    (q : DirectedLoop ω₀ s h₀) :
    loopVertical ω₁ s h₁ j (loopReorientEquiv ω₀ ω₁ s h₀ h₁ q) =
      if loopOrientation ω₀ s h₀ ω₁ h₁ q then loopVertical ω₀ s h₀ j q
      else -loopVertical ω₀ s h₀ j q :=
  loopSum_reorient ω₀ ω₁ s h₀ h₁ (verticalCross j) (verticalCross_edgeReverse j) q

/-- The sum of absolute windings is independent of all loop-reversal choices. -/
theorem verticalMass_reorient (ω₀ ω₁ : ArrowConfig N M) (s : Smoothing N M)
    (h₀ : CompatibleConfig ω₀ s) (h₁ : CompatibleConfig ω₁ s) (j : Fin M) :
    verticalMass ω₁ s h₁ j = verticalMass ω₀ s h₀ j := by
  unfold verticalMass
  rw [← (loopReorientEquiv ω₀ ω₁ s h₀ h₁).sum_comp]
  grind [loopVertical_reorient]

theorem verticalWindingCount_reorient (ω₀ ω₁ : ArrowConfig N M) (s : Smoothing N M)
    (h₀ : CompatibleConfig ω₀ s) (h₁ : CompatibleConfig ω₁ s) (j : Fin M) :
    verticalWindingCount ω₁ s h₁ j = verticalWindingCount ω₀ s h₀ j := by
  grind [verticalWindingCount, verticalMass_reorient]

/-- The canonically defined RC statistic equals the winding count of any of its orientations. -/
theorem rcVerticalWinding_eq_oriented (hN : Even N) (hM : Even M) (j : Fin M)
    (A : RCConfig N M) (ω : ArrowConfig N M) (h : CompatibleConfig ω (rcSmoothing A)) :
    rcVerticalWinding hN hM j A = verticalWindingCount ω (rcSmoothing A) h j :=
  (verticalWindingCount_reorient (checkerArrows N M) ω (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) h j).symm

/-- The actual RC configuration underlying an oriented loop configuration in sector r
has U at least r. This is the event inclusion in the proof of Corollary 3.13(iii),
without assuming the unproved FK weight identity or a turning-number classification. -/
theorem sector_le_rcVerticalWinding (hN : Even N) (hM : Even M) (j : Fin M)
    (A : RCConfig N M) (ω : ArrowConfig N M) (h : CompatibleConfig ω (rcSmoothing A))
    {r : ℕ} (hr : ω.absUp + r = N / 2) : r ≤ rcVerticalWinding hN hM j A := by
  rw [rcVerticalWinding_eq_oriented hN hM j A ω h]
  apply sector_le_verticalWindingCount <;> assumption

end

end PottsDiscontinuity.Torus
