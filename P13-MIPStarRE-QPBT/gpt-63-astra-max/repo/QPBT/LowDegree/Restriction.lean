module

public import QPBT.LowDegree.Players

/-! # Restriction of random linear combinations to lines -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace MIPStarRE.QPBT.Palomar

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries
open DistanceCalculus
noncomputable section

namespace Reduction
variable {P : LowDegreeParams}
variable {I J X Y A B C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]

variable (S : P.Player) (hS : S.IsProjective)

variable (σ : Seeds P)

/-- A point code with a scalar value query, or the line code based at its pivot. -/
def pivot (v : P.V) : Fin P.m := if h : v = 0 then 0 else lowDegreePivot v h

theorem leading (v : P.V) (h : v ≠ 0) : v (pivot v) ≠ 0 ∧ ∀ j, v j ≠ 0 → pivot v ≤ j := by
  rw [pivot, dite_eq_right h, lowDegreePivot]
  generalize_proofs hx
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hx)).2,
    fun j hj => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)⟩

def offset (p v : P.V) := p (pivot v) / v (pivot v)

theorem offset_move (p v : P.V) (h : v ≠ 0) (t : P.K) :
    offset (p + t • v) v = offset p v + t := by
  simp [offset, add_div, (leading v h).1]

theorem rep (p v : P.V) : lowDegreeLineRep p v = p - offset p v • v := by
  by_cases h : v = 0 <;> simp [lowDegreeLineRep, offset, pivot, h]

theorem rep_move (p v : P.V) (t : P.K) : lowDegreeLineRep (p + t • v) v = lowDegreeLineRep p v := by
  by_cases h : v = 0
  · simp [h]
  rw [rep, rep, offset_move p v h]; module

def lineQ (b : Bool) (p v : P.V) : P.Question :=
  if v = 0 then P.Q p
  else if b then (.aline, (lowDegreeLineRep p v, σ (pivot v)), 0)
    else (.dline, (lowDegreeLineRep p v, σ (pivot v)), v)

theorem lineQ_move (b) (p v : P.V) (t : P.K) : lineQ σ b (p + t • v) v = lineQ σ b p v := by
  by_cases h : v = 0 <;> simp [lineQ, h, rep_move]

/-- Directions visible at a sample: zero, a coordinate vector, or a suffix of the draw. -/
inductive Sample (w : P.V) : Bool → P.V → Prop where
  | zero (b) : Sample w b 0
  | axis (i) : Sample w true (Pi.single i 1)
  | diag (i) : Sample w false (lowDegreePrefix i w)

variable (hs : ∀ i, P.χ (σ i) = i) {b : Bool} {w v : P.V}

include hs in
theorem Sample.axis_eq (s : Sample w true v) (h : v ≠ 0) : v = Pi.single (P.χ (σ (pivot v))) 1 := by
  rw [hs]
  cases s with
  | zero => contradiction
  | axis i =>
    have he := (leading _ h).1
    simp [Pi.single_apply] at he
    rw [he]

theorem Sample.diag_eq (s : Sample w false v) (h : v ≠ 0) : lowDegreePrefix (pivot v) w = v := by
  obtain ⟨a,c⟩ := leading v h
  cases s with
  | zero => contradiction
  | diag i =>
    funext j
    unfold lowDegreePrefix
    split
    · rename_i hj
      exact Eq.symm (by_contra fun hn => hj.not_ge (c j hn))
    · unfold lowDegreePrefix at a
      split at a <;> [contradiction; rw [ite_eq_right (by omega)]]

def tag (b : Bool) (v : P.V) : LowDegreeType :=
  if v = 0 then .point else if b then .aline else .dline

include hs in
theorem Sample.eq (s : Sample w b v) (p : P.V) :
    lineQ σ b p v = query ((p,σ (pivot v)),w) (tag b v) := by
  by_cases h : v = 0
  · simp [lineQ, tag, h]; rfl
  cases b
  · simp only [lineQ, tag, ite_eq_right h, query, lowDegreeMap, Bool.false_eq_true, ite_false]
    rw [show lowDegreeChiIndex P P.enc _ = _ from hs (pivot v), s.diag_eq h]
  · simp only [lineQ, tag, ite_eq_right h, query, lowDegreeMap, ite_true]
    erw [← s.axis_eq σ hs h]

section
open _root_.Polynomial
open _root_.Polynomial renaming X → T, C → c

def ofCoeffs {n} (f : Fin (n+1) → P.K) : P.Poly := ∑ i, c (f i) * T ^ i.val

private theorem deg_coeffs {n} (f : Fin (n+1) → P.K) : (ofCoeffs f).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  exact fun i _ => (natDegree_C_mul_le ..).trans (by simpa using i.isLt)

private theorem eval_coeffs {n} (f : Fin (n+1) → P.K) (t) :
    eval t (ofCoeffs f) = lowDegreeEval f t := by simp [ofCoeffs, eval_finsetSum, lowDegreeEval]

def read (b : Bool) (v : P.V) (a : P.Answer) (i : Fin P.k) : P.Poly :=
  if v = 0 then c (P.values a i) else
    match b,a with
    | true, .inr (.inl f) => ofCoeffs (f i)
    | false, .inr (.inr f) => ofCoeffs (f i)
    | _, _ => 0

def pt (x : P.E) (a : P.Answer) := P.enc (dotProduct x.2 (P.values a))

/-- Restrict the extra `k` coordinates of a random linear combination to the
same line as the original variables, using the game's pivot as origin. -/
def poly (b : Bool) (x y : P.E) (a : P.Answer) : P.Poly :=
  ∑ i, (c (x.2 i) + T * c (y.2 i)) * (read b y.1 a i).comp (c (offset x.1 y.1) + T)

theorem poly_move (b) (x y : P.E) (a) (t : P.K) :
    poly b (x + t • y) y a = (poly b x y a).comp (c t + T) := by
  unfold poly
  rw [sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comp, add_comp, mul_comp, C_comp, X_comp, C_comp]
  congr 1
  · simp [add_mul, add_assoc]
  by_cases h : y.1 = 0
  · simp [read, h]
  rw [Prod.fst_add, Prod.smul_fst, offset_move x.1 y.1 h, comp_assoc]
  simp [add_comp, add_assoc]

theorem axis_bound (x y : P.E) (a) (h : y.1 = 0 ∨ y.2 = 0) :
    (poly true x y a).natDegree ≤ P.d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rcases h with h|h
  · simp [read, h]
    apply le_trans _ P.hd
    compute_degree!
  simp [h]
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_C_add_X_le (params := P.ldt) _ _ ?_)
  rcases a with f | f | f <;> by_cases e : y.1 = 0 <;> simp [read,e] <;> exact deg_coeffs _

theorem diag_bound (x y : P.E) (a) : (poly false x y a).natDegree ≤ P.ldt.m * P.d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_mul_le ..).trans (le_trans (Nat.add_le_add (show _ ≤ 1 by compute_degree!)
    (natDegree_comp_C_add_X_le (params := P.ldt) _ _ (show _ ≤ P.m * P.d from ?_))) ?_)
  · rcases a with f | f | f <;> by_cases e : y.1 = 0 <;> simp [read,e] <;> exact deg_coeffs _
  · rw [show P.ldt.m = P.m + P.k from rfl, add_mul, add_comm]
    exact Nat.add_le_add_left (Nat.mul_pos P.hk P.hd) _

end

/-- Reverse the coordinates: LDT free prefixes then correspond to free suffixes. -/
def coord (P : LowDegreeParams) : Fin P.m ⊕ Fin P.k ≃ P.Idx := finSumFinEquiv.trans Fin.revPerm

def decode (P : LowDegreeParams) : P.Pt ≃ P.E :=
  ((coord P).symm.arrowCongr P.enc.symm).trans (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem first (x : P.Pt) (i) : (decode P x).1 i =
    decodeScalar (params := P.ldt) (x (coord P (.inl i))) := rfl

@[simp] theorem last (x : P.Pt) (i) : (decode P x).2 i =
    decodeScalar (params := P.ldt) (x (coord P (.inr i))) := rfl

def axis (j : P.Idx) : P.E :=
  (fun i => if coord P (.inl i) = j then 1 else 0,
   fun i => if coord P (.inr i) = j then 1 else 0)

theorem axis_cases (j : P.Idx) : (axis j).1 = 0 ∨ (axis j).2 = 0 ∧ ∃ i, (axis j).1 = Pi.single i 1 := by
  obtain ⟨i|i,rfl⟩ := (coord P).surjective j
  · exact .inr ⟨by ext; simp [axis], i, by ext; simp [axis, Pi.single_apply]⟩
  · left; ext; simp [axis]

theorem decode_axis (l : AxisParallelLine P.ldt) (t) :
    decode P (l.pointAt t) = decode P l.base + decodeScalar t • axis l.direction := by
  ext <;> simp [AxisParallelLine.pointAt, axis, apply_ite, addCoord] <;> grind

theorem decode_diag (l : DiagonalLine P.ldt) (t) :
    decode P (l.pointAt t) = decode P l.base + decodeScalar t • decode P l.direction := by
  ext <;> simp [DiagonalLine.pointAt, addPoint, smulPoint, addCoord, mulCoord]

abbrev Free (j : P.Idx) := Fin (j.val + 1) → P.F

def take (j : P.Idx) (x : P.Pt) : Free j := fun i => x (Fin.castLE j.isLt i)

theorem take_mean (j : P.Idx) (f : Free j → ℝ) :
    (𝔼 a, f a) = 𝔼 y : P.Pt, f (take j y) := by
  let k := P.ldt.m - (j.val + 1)
  let e : P.Pt ≃ Free j × (Fin k → P.F) := ((finCongr (Nat.add_sub_of_le j.isLt)).symm.arrowCongr
    (Equiv.refl P.F)).trans (Fin.appendEquiv _ _).symm
  symm
  refine (Fintype.expect_equiv e _ (fun z => f z.1) (fun _ => rfl)).trans ?_
  rw [expect_pair]
  simp_rw [Fintype.expect_const]

theorem decode_free (j : P.Idx) (y : P.Pt) :
    let d := (decode P (extendRestrictedDirection j (take j y))).1
    d = 0 ∨ ∃ i, d = lowDegreePrefix i (decode P y).1 := by
  obtain ⟨i|i,rfl⟩ := (coord P).surjective j
  · right; use i
    funext k
    simp [extendRestrictedDirection, coord, take, lowDegreePrefix, zeroCoord]
    split_ifs <;> first | omega | rfl | simp
  · left; funext k
    simp [extendRestrictedDirection, coord, take, lowDegreePrefix, zeroCoord]
    split_ifs <;> first | omega | rfl | simp

def ev0 (b) (x y : P.E) (a) := P.enc (_root_.Polynomial.eval 0 (poly b x y a))

include hs in
theorem win (x y : P.E) (s : Sample w b y.1) (a a' : P.Answer)
    (hw : P.game.decide (lineQ σ b x.1 y.1) (P.Q x.1) a a' ∨
      P.game.decide (P.Q x.1) (lineQ σ b x.1 y.1) a' a) : ev0 b x y a = pt x a' := by
  have ht : x.1 = lowDegreeLineRep x.1 y.1 + offset x.1 y.1 • y.1 := by rw [rep, sub_add_cancel]
  by_cases h : y.1 = 0 <;> cases b <;> rcases a with a|a|a <;> rcases a' with z|z|z <;>
    simp [lineQ, h, LowDegreeParams.game, lowDegreeGame, lowDegreeWin, LowDegreeParams.Q,
      lowDegreePointQuestion, validLowDegreeAnswer, eq_comm] at hw
  all_goals
    try erw [← s.axis_eq σ hs h] at hw
    first | subst z | specialize hw _ ht
    clear ht
    simp_all [ev0, pt, dotProduct, poly, read, Polynomial.eval_finsetSum, Polynomial.eval_comp,
      eval_coeffs, LowDegreeParams.values, lowDegreePointValuesOrZero]

include hs in
theorem tested (x y : P.E) (s : Sample w b y.1) :
    bad (density S) (left S hS (lineQ σ b x.1 y.1)) (right S hS (P.Q x.1))
      (ev0 b x y) (pt x) ≤ cost S σ x.1 w ∧
    bad (density S) (left S hS (P.Q x.1)) (right S hS (lineQ σ b x.1 y.1))
      (pt x) (ev0 b x y) ≤ cost S σ x.1 w := by
  constructor
  · refine (test S hS _ _ _ _ (fun a a' hw => win σ hs x y s a a' (.inl hw))).trans ?_
    rw [s.eq σ hs]
    exact single S σ _ _ _ _ .point
  · refine (test S hS _ _ _ _ (fun a a' hw => (win σ hs x y s a' a (.inr hw)).symm)).trans ?_
    rw [s.eq σ hs]
    exact single S σ _ _ _ .point _

section
variable (M : P.Question → ProjMeas P.Answer I)

def point (u : P.Pt) := (M (P.Q (decode P u).1)).postprocess (pt (decode P u))

def aline (l : AxisParallelLine P.ldt) :=
  let x := decode P l.base
  let y := axis l.direction
  (M (lineQ σ true x.1 y.1)).postprocess fun a =>
    (⟨poly true x y a, axis_bound _ _ _ ((axis_cases _).imp_right And.left)⟩ : AxisLinePolynomial P.ldt)

def dline (l : DiagonalLine P.ldt) :=
  let x := decode P l.base
  let y := decode P l.direction
  (M (lineQ σ false x.1 y.1)).postprocess fun a =>
    (⟨poly false x y a, diag_bound ..⟩ : DiagonalLinePolynomial P.ldt)

private theorem move (N : ProjMeas A I) (e : B ≃ B) (f g : A → B) (b)
    (h : ∀ a, f a = e (g a)) : (N.postprocess f).outcome (e b) = (N.postprocess g).outcome b := by
  classical
  simp [ProjMeas.postprocess, SubMeas.postprocess_outcome, h]

theorem ainv : AxisParallelMeasurementReparamInvariant P.ldt (aline σ M) := by
  intro l t f
  simp only [aline, AxisParallelLine.rebaseAt, decode_axis, Prod.fst_add, Prod.smul_fst]
  erw [lineQ_move σ _ _ _ (decodeScalar t)]
  apply move _ (AxisLinePolynomial.reparamAtEquiv t) _ _ f
  exact fun a => AxisLinePolynomial.ext (poly_move ..)

theorem dinv : DiagonalMeasurementReparamInvariant P.ldt (dline σ M) := by
  intro l t f
  simp only [dline, DiagonalLine.rebaseAt, decode_diag, Prod.fst_add, Prod.smul_fst]
  erw [lineQ_move σ _ _ _ (decodeScalar t)]
  apply move _ (DiagonalLinePolynomial.reparamAtEquiv t) _ _ f
  exact fun a => DiagonalLinePolynomial.ext (poly_move ..)

end

def play : ProjStrat P.ldt S.ιA S.ιB :=
  let L := left S hS
  let R := right S hS
  ⟨density S, normalized S,
   point L, aline σ L, ainv σ L, dline σ L, dinv σ L,
   point R, aline σ R, ainv σ R, dline σ R, dinv σ R⟩

theorem meanFin (f : P.Idx → ℝ) : 1 / (P.ldt.m : ℝ) * (∑ j, f j) = 𝔼 i, f i := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, one_div, div_eq_inv_mul]

theorem mean (f : P.V → ℝ) : (𝔼 p, f p) = 𝔼 u : P.Pt, f (decode P u).1 := by
  rw [← Fintype.expect_equiv (decode P).symm _ _ (fun _ => rfl), expect_pair]
  simp

include hs in
theorem pass : (play S hS σ).lowIndividualDegreeFailureProbability ≤ 𝔼 u, 𝔼 v, cost S σ u v := by
  have avg {a b c d e r : ℝ} (ha : a ≤ r) (hb : b ≤ r) (hc : c ≤ r) (hd : d ≤ r) (he : e ≤ r) :
      ((a+b)/2 + c + (d+e)/2) / 3 ≤ r := by linarith
  rw [mean]
  simp_rw [mean (cost S σ _)]
  simp only [play, ProjStrat.lowIndividualDegreeFailureProbability, bipartiteConsError, uniform,
    expect_pair, point, aline, dline, IdxProjMeas.toIdxSubMeas, ProjMeas.postprocess_toSubMeas,
    SubMeas.postprocess_comp, AxisLinePolynomial.toFun, DiagonalLinePolynomial.toFun,
    evalLinePolynomialModel, zeroCoord, decode_encodeScalar, Nat.cast_ofNat]
  apply avg
  case' ha | hb =>
    apply Finset.expect_le_expect; intro u _
    apply Finset.expect_le Finset.univ_nonempty; intro j _
    apply Finset.le_expect Finset.univ_nonempty; intro v _
    have s : Sample (decode P v).1 true (axis j).1 := by
      rcases axis_cases j with h|⟨_,i,h⟩ <;> rw [h] <;> constructor
    obtain ⟨h,g⟩ := tested S hS σ hs (decode P u) _ s
  case ha h g => exact h
  case hb h g => exact g
  case hc =>
    apply Finset.expect_le_expect; intro u _
    apply Finset.le_expect Finset.univ_nonempty; intro v _
    have h := (tested S hS σ hs (decode P u) 0 (.zero (w := (decode P v).1) true)).1
    have e (x : P.E) : ev0 true x 0 = pt x := by
      ext; simp [ev0, pt, poly, dotProduct, read, Polynomial.eval_finsetSum]
    rw [e] at h
    simpa only [lineQ, Prod.fst_zero, ite_true] using! h
  all_goals
    rw [meanFin (P := P)]
    apply Finset.expect_le Finset.univ_nonempty; intro j _
    apply Finset.expect_le_expect; intro u _
    rw [take_mean j]
    apply Finset.expect_le_expect; intro v _
    have s : Sample (decode P v).1 false (decode P (extendRestrictedDirection j (take j v))).1 := by
      rcases decode_free j v with h|⟨i,h⟩ <;> rw [h] <;> constructor
    obtain ⟨h,g⟩ := tested S hS σ hs (decode P u) _ s
  case hd h g => exact h
  case he h g => exact g

end Reduction

end

end MIPStarRE.QPBT.Palomar
