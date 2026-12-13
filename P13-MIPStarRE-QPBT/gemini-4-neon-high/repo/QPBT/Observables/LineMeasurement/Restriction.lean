module

public import QPBT.Algebra.LowDegreeCode
public import QPBT.Observables.WinImplications.LowDegree

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT

noncomputable section

def polynomialOnLine (L : LdParams) (line : LineDesc L)
    (g : MvPolynomial (Fin L.m) (ScalarQ L)) : Polynomial (ScalarQ L) :=
  MvPolynomial.eval₂Hom _root_.Polynomial.C
    (fun i : Fin L.m => _root_.Polynomial.C (line.base i) +
      _root_.Polynomial.X * _root_.Polynomial.C (line.direction i)) g

def restrictToLine (L : LdParams) (line : LineDesc L)
    (g : MvPolynomial (Fin L.m) (ScalarQ L)) : DegPoly L (L.m * L.d) :=
  fun i => (polynomialOnLine L line g).coeff i.val

private theorem natDegree_lineCoord_le (L : LdParams) (line : LineDesc L) (i : Fin L.m) :
    (_root_.Polynomial.C (line.base i) +
      _root_.Polynomial.X * _root_.Polynomial.C (line.direction i) :
      Polynomial (ScalarQ L)).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))

private theorem polynomialOnLine_lowDegreeEncoding_natDegree_le_sum (L : LdParams)
    (line : LineDesc L) (h : Cube L.m → ScalarQ L) (bound : Fin L.m → ℕ)
    (hbound : ∀ i, (_root_.Polynomial.C (line.base i) +
      _root_.Polynomial.X * _root_.Polynomial.C (line.direction i) :
      Polynomial (ScalarQ L)).natDegree ≤ bound i) :
    (polynomialOnLine L line (lowDegreeEncoding h)).natDegree ≤ ∑ i : Fin L.m, bound i := by
  classical
  unfold polynomialOnLine lowDegreeEncoding
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [indicatorPoly, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hy : y i = true
  · simpa [hy] using hbound i
  · simpa [hy] using (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hbound i))

theorem polynomialOnLine_lowDegreeEncoding_natDegree_le (L : LdParams)
    (line : LineDesc L) (h : Cube L.m → ScalarQ L) :
    (polynomialOnLine L line (lowDegreeEncoding h)).natDegree ≤ L.m * L.d := by
  refine (polynomialOnLine_lowDegreeEncoding_natDegree_le_sum L line h (fun _ => 1)
    (natDegree_lineCoord_le L line)).trans ?_
  simpa using Nat.le_mul_of_pos_right L.m L.hd

theorem polynomialOnLine_lowDegreeEncoding_natDegree_le_one_of_axis
    (L : LdParams) (line : LineDesc L) (haxis : line.kind = .axis)
    (h : Cube L.m → ScalarQ L) :
    (polynomialOnLine L line (lowDegreeEncoding h)).natDegree ≤ 1 := by
  classical
  cases line with
  | diagonal _ _ _ _ _ => simp [LineDesc.kind] at haxis
  | axis base seed baseFixed =>
    refine (polynomialOnLine_lowDegreeEncoding_natDegree_le_sum L _ h
      (fun i => if i = chiIndex L seed then 1 else 0) fun i => ?_).trans (by simp)
    by_cases hij : i = chiIndex L seed
    · simpa [hij] using natDegree_lineCoord_le L _ i
    · have hd : (LineDesc.axis base seed baseFixed).direction i = 0 := by
        simp [LineDesc.direction, coordinateDirection, hij]
      simp [hij, hd]

def DegPoly.FitsDegree {L : LdParams} {c : ℕ} (d : ℕ) (f : DegPoly L c) : Prop :=
  ∀ i : Fin (c + 1), d < i.val → f i = 0

theorem restrictToLine_lowDegreeEncoding_fitsDegree_of_axis (L : LdParams)
    (line : LineDesc L) (haxis : line.kind = .axis) (h : Cube L.m → ScalarQ L) :
    (restrictToLine L line (lowDegreeEncoding h)).FitsDegree L.d :=
  fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt <|
    (polynomialOnLine_lowDegreeEncoding_natDegree_le_one_of_axis L line haxis h).trans_lt
      (L.hd.trans_lt hi)

theorem eval_polynomialOnLine (L : LdParams) (line : LineDesc L)
    (g : MvPolynomial (Fin L.m) (ScalarQ L)) (t : ScalarQ L) :
    Polynomial.eval t (polynomialOnLine L line g) =
      MvPolynomial.eval (line.base + t • line.direction) g := by
  unfold polynomialOnLine
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  have h1 : (Polynomial.evalRingHom t).comp (Polynomial.C : ScalarQ L →+* Polynomial (ScalarQ L)) =
      RingHom.id (ScalarQ L) := by ext; simp
  have h2 : ((Polynomial.evalRingHom t) ∘ fun i : Fin L.m =>
      (_root_.Polynomial.C (line.base i) + _root_.Polynomial.X * _root_.Polynomial.C (line.direction i) :
        Polynomial (ScalarQ L))) = line.base + t • line.direction := by
    funext i; simp [Pi.add_apply, Pi.smul_apply]; ring
  rw [h1, h2]; rfl

theorem evalCoefficient_restrictToLine (L : LdParams) (line : LineDesc L)
    (g : MvPolynomial (Fin L.m) (ScalarQ L))
    (hg : (polynomialOnLine L line g).natDegree ≤ L.m * L.d) (t : ScalarQ L) :
    evalCoefficient (restrictToLine L line g) t = Polynomial.eval t (polynomialOnLine L line g) := by
  unfold evalCoefficient restrictToLine
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg) t]
  exact Fin.sum_univ_eq_sum_range (fun i => (polynomialOnLine L line g).coeff i * t ^ i) _

theorem evalOpt_restrictToLine_lowDegreeEncoding (L : LdParams) (line : LineDesc L)
    (h : Cube L.m → ScalarQ L) (u : Fin L.m → ScalarQ L) (hu : u ∈ line.pointSet) :
    evalOpt line u (restrictToLine L line (lowDegreeEncoding h)) =
      some (dotProduct h (indicatorVec u)) := by
  rw [← lowDegreeEnc_eq_dotProduct]
  refine WinImplications.evalOpt_eq_some_of_evaluatesTo line _ u _ ⟨hu, fun t ht => ?_⟩
  rw [evalCoefficient_restrictToLine _ _ _ (polynomialOnLine_lowDegreeEncoding_natDegree_le L line h),
    eval_polynomialOnLine, ← ht]; rfl

end

end MIPStarRE.QPBT
