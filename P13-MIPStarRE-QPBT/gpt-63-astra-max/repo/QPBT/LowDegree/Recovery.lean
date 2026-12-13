module

public import QPBT.LowDegree.Restriction

/-! # Recovering the simultaneous answers from a single LDT polynomial -/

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

open MvPolynomial
open MvPolynomial renaming X → V, C → c

abbrev Global (P : LowDegreeParams) := LDT.Polynomial P.ldt

section
variable (p : Global P) {n : ℕ}

/-- A block substitution cannot raise individual degree if only one input
variable contributes to each output variable. -/
private theorem slice_degree (f : P.Idx → MvPolynomial (Fin n) P.K) (j : Fin n) (i : P.Idx)
    (h : ∀ l, (f l).degreeOf j = if i = l then 1 else 0) :
    (aeval f p.poly).degreeOf j ≤ P.d := by
  rw [p.poly.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  refine (Finset.sum_le_sum (fun l _ => degreeOf_pow_le j (f l) (s l))).trans ?_
  have : s i ≤ P.d := degreeOf_le_iff.mp (p.lowIndividualDegree i) s hs
  simp [h]; split <;> omega

def blocks {A : Type} (u : Fin P.m → A) (a : Fin P.k → A) (j : P.Idx) := Sum.elim u a ((coord P).symm j)

private theorem eval_blocks
    (u : Fin P.m → MvPolynomial (Fin n) P.K) (a : Fin P.k → MvPolynomial (Fin n) P.K)
    (x : Fin n → P.K) : P.enc (eval x (aeval (blocks u a) p.poly)) =
    p ((decode P).symm (fun j => eval x (u j), fun j => eval x (a j))) := by
  unfold LDT.Polynomial.toFun evalPolynomialModel
  congr 1
  have eq : (aeval (R := P.K) x).comp (aeval (blocks u a)) =
      aeval (decodePoint (params := P.ldt) ((decode P).symm (fun j => eval x (u j), fun j => eval x (a j)))) := by
    ext i
    obtain ⟨i|i,rfl⟩ := (coord P).surjective i <;> simp [decodePoint, ← first, ← last, blocks]
  exact DFunLike.congr_fun eq p.poly

/-- Recover each component by specializing the new coordinates to a basis vector. -/
def recover : P.Tuple := fun r =>
  ⟨aeval (blocks V (fun i => c (if r = i then 1 else 0))) p.poly, by
    rw [mem_restrictDegree]
    intro s hs j
    refine degreeOf_le_iff.mp (slice_degree p _ j (coord P (.inl j)) ?_) s hs
    intro l
    obtain ⟨i|i,rfl⟩ := (coord P).surjective l <;> simp [blocks, degreeOf_X]
    split <;> simp⟩

end

abbrev decoded (u : P.V) (p : Global P) := evalLowDegreePolynomialTuple u (recover p)
abbrev readout (u : P.V) (a : P.Cfs) (p : Global P) := p ((decode P).symm (u,a))
abbrev price (P : LowDegreeParams) := (P.k : ℝ) * P.d / P.q

/-- An incorrect tuple witnesses a nonzero discrepancy polynomial in the fresh
coordinates, even when the global polynomial isn't linear in those coordinates. -/
theorem collision (p : Global P) (u : P.V) (b : P.Cfs) (hb : decoded u p ≠ b) :
    (𝔼 a, if readout u a p = P.enc (dotProduct a b) then (1:ℝ) else 0) ≤ price P := by
  let g := aeval (blocks (fun i => c (u i)) (V (σ := Fin P.k))) p.poly
  let h := ∑ r, V r * c (b r)
  have eg (a) : P.enc (eval a g) = readout u a p := by
    simp only [g, eval_blocks, eval_C, eval_X, readout]
  have eh (a) : eval a h = dotProduct a b := by simp [h, dotProduct]
  have ne : g ≠ h := by
    intro e
    apply hb
    funext r
    apply P.enc.injective
    have hr := eg (fun i => if r = i then 1 else 0)
    rw [e, eh] at hr
    simp only [decoded, evalLowDegreePolynomialTuple, recover, eval_blocks, eval_C, eval_X]
    simpa [readout, dotProduct] using hr.symm
  have dg : g.totalDegree ≤ P.k * P.d := by
    refine totalDegree_le_mul_of_degreeOf_le fun j => slice_degree p _ j (coord P (.inr j)) ?_
    intro l
    obtain ⟨i|i,rfl⟩ := (coord P).surjective l <;> simp [blocks, degreeOf_X]
  have dh : h.totalDegree ≤ P.k * P.d :=
    totalDegree_finsetSum_le fun r _ => (totalDegree_mul _ _).trans (by simpa using Nat.mul_le_mul P.hk P.hd)
  have hz := (NNRat.cast_le (K := ℝ)).mpr (schwartzZippel_totalDegree ne dg dh)
  simp_rw [← eg, Equiv.apply_eq_iff_eq, ← eh]
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter]
  simpa [polynomialAgreementProbability, price,
    show Fintype.card P.K = P.q from FieldModel.card (q := P.q)] using! hz

abbrev rounds (P : LowDegreeParams) := 2560000 * P.ldt.m ^ 2 * (P.m * P.d)

theorem enough (P : LowDegreeParams) : 400 * P.ldt.m * P.ldt.d ≤ rounds P := by
  have h : 1 ≤ P.ldt.m := P.ldt.hm
  have := P.hm
  unfold rounds
  change 400 * _ * P.d ≤ _
  rw [← mul_assoc]
  gcongr ?_ * P.d
  exact le_trans (by gcongr 400 * ?_ <;> nlinarith : 400 * P.ldt.m ≤ 400 * P.ldt.m^2) (by nlinarith)

theorem absorb (P : LowDegreeParams) {ε : ℝ} (he : 0 < ε) :
    Test.mainFormalError P.ldt (rounds P) (9 * P.m * ε) + price P ≤
      deltaLd (10^25) (1/40000) ε P.q P.m P.d P.k := by
  let m : ℝ := P.m
  let k : ℝ := P.k
  let d : ℝ := P.d
  let q : ℝ := P.q
  let b : ℝ := 1/40000
  let n := d*m*k
  have hm : 1 ≤ m := by unfold m; exact_mod_cast P.hm
  have hk : 1 ≤ k := by unfold k; exact_mod_cast P.hk
  have hd : 1 ≤ d := by unfold d; exact_mod_cast P.hd
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ P.q from P.ldt.hq)
  have hb : b ≤ 1 := by unfold b; norm_num
  have hn : 1 ≤ n := by unfold n; bound
  have ha : m*d ≤ n := by unfold n; rw [mul_comm m]; bound
  have hc : k*d ≤ n := by unfold n; rw [mul_comm k]; bound
  have hmn : m ≤ n := (le_mul_of_one_le_right (by positivity) hd).trans ha
  have hdn : d ≤ n := (le_mul_of_one_le_left (by positivity) hm).trans ha
  have hM : m + k ≤ 2*n := by nlinarith
  have hq' : q⁻¹ ≤ q^(-b) := by rw [← Real.rpow_neg_one]; gcongr
  have hx : Real.exp (-(m*d)) ≤ (2:ℝ)^(-(b*(m*d))) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp, mul_neg, ← mul_assoc]
    rw [neg_le_neg_iff]
    apply mul_le_of_le_one_left (by positivity)
    unfold b
    linarith [Real.log_two_lt_d9]
  let e := ε^b + q^(-b) + (2:ℝ)^(-(b*(m*d)))
  have ep : 0 ≤ e := by unfold e; positivity
  have hc' : k*d / q ≤ n * e := by
    rw [div_eq_mul_inv]
    refine mul_le_mul hc (hq'.trans ?_) (by positivity) (by positivity)
    unfold e; exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hf : (9*m*ε)^b + (d/q)^b + Real.exp (-(m*d)) ≤ 9*n * e := by
    unfold e
    rw [Real.mul_rpow (by positivity) he.le, Real.div_rpow (by positivity) (by positivity),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_add, mul_add]
    refine add_le_add (add_le_add ?_ ?_) (hx.trans (le_mul_of_one_le_left (by positivity) (by bound)))
    · gcongr
      exact (Real.rpow_le_self_of_one_le (by bound) hb).trans (by linarith)
    · gcongr
      exact (Real.rpow_le_self_of_one_le hd hb).trans (by linarith)
  have hz : n ^ 11 ≤ n ^ (10^25:ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  unfold Test.mainFormalError rounds deltaLd
  simp only [LowDegreeParams.ldt, Real.rpow_eq_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel_left₀ _ (show 2560000 * (m + k)^2 ≠ 0 by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) hc').trans ?_
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ ep
  refine le_trans (b := 100000 * (2560000 * (2*n)^2 * n)^2 * (2*n)^4 * (9*n) + n) ?_ ?_
  · gcongr
  have : n ≤ n ^ 11 := by bound
  linarith

theorem compared [Nonempty X] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (L : X → ProjMeas A S.ιA) (R : X → ProjMeas B S.ιB) (f : X → A → C) (g : X → B → C) :
    consistencyDefect (PMF.uniformOfFintype X) (fun x z => postprocessEffect (out (L x)) (f x) z)
      (fun x z => postprocessEffect (out (R x)) (g x) z) S.ψ =
      𝔼 x, bad (density S) (L x) (R x) (f x) (g x) := by
  have e {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
      (M : ProjMeas D I) (p : D → C) : postprocessEffect (out M) p = (M.postprocess p).outcome :=
    funext fun z => (SubMeas.postprocess_outcome M.toSubMeas p z).symm
  simp only [e]
  exact consistency S (fun x => (L x).postprocess (f x)) (fun x => (R x).postprocess (g x))

end Reduction

end

end MIPStarRE.QPBT.Palomar
