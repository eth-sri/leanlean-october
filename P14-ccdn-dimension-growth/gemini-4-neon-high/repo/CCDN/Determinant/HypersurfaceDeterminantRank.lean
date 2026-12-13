/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Analysis.PrimeCutoff
public import CCDN.AuxiliaryPolynomial.DegreeBound
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimes
public import CCDN.Determinant.ProjectiveHypersurfaceResidueDeterminant
public import CCDN.Plane.FiniteFieldConstants
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CCDN.Algebra.BinomialSectionBound
import CCDN.Algebra.CharZeroOrGT
import CCDN.Algebra.GridPointInterpolation
import CCDN.Algebra.HomogeneousChartIrreducible
import CCDN.AuxiliaryPolynomial.PlaneBadPrimes
import CCDN.Determinant.HypersurfaceMultiplicityEstimate
import CCDN.Determinant.PlaneMultiplicitySmooth
import CCDN.Determinant.PlaneSingularities
import CCDN.Determinant.PrimeAggregation
import CCDN.ForMathlib.MvPolynomial
import CCDN.ForMathlib.MvPolynomialDerivative
import CCDN.Height.ProjectiveZeroLocus
import CCDN.Plane.FiniteFieldZeroPlanes
import CCDN.Plane.SectionBounds
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Positivity.Finset

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

def hypersurfaceCountConstant (n : ℕ) : ℝ :=
  330 + ((n + 3) * (n + 4) ^ n : ℕ)

def hypersurfaceDeterminantMain (n s : ℕ) : ℝ :=
  ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ)) * (n + 1 : ℝ) / (n + 2 : ℝ) *
    (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ))

def hypersurfaceDeterminantError (n : ℕ) : ℝ :=
  (n + 1 : ℝ) *
      (Real.log 27 + 2 * mertensError + 2 * hypersurfaceCountConstant n * primeBlockMass) +
    (n + 2 : ℝ) ^ 2 / ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ)) * (Real.log 4 + 4)

def hypersurfaceRankLowerBound (n s d : ℕ) (c : ℝ) : ℝ :=
  factorialRoot n / (n + 2 : ℝ) * (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ)) *
    (Real.log s - (n + 1 : ℝ) * (4 * Real.log d + c) - hypersurfaceDeterminantError n)

private lemma projective_hypersurface_finite_field_bound {n d : ℕ}
    (p : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin (n + 3)) (ZMod p))
    (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible (map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f))
    (hsize : stepanovThreshold (d : ℝ) < p) :
    (Nat.card (projectiveZeroLocus f) : ℝ) ≤ (p : ℝ) ^ (n + 1) +
      330 * (d : ℝ) ^ 2 * (p : ℝ) ^ n * Real.sqrt p := by
  classical
  have hdegf : f.totalDegree = d := hf.totalDegree (mvPolynomial_irreducible_of_field_map _ f hir).ne_zero
  let e : Fin (n + 3) ≃ Option (Fin (n + 2)) := finSuccEquiv' 0
  let g := rename e f
  have hcard : Nat.card {z : Option (Fin (n + 2)) → ZMod p // eval z g = 0} =
      Nat.card {z : Fin (n + 3) → ZMod p // eval z f = 0} := Nat.card_congr
    { toFun := fun z => ⟨z.1 ∘ e, by simpa only [g, eval_rename] using z.2⟩
      invFun := fun z => ⟨z.1 ∘ e.symm, by simpa only [g, eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using z.2⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => by simp)
      right_inv := fun _ => Subtype.ext (funext fun _ => by simp) }
  have hdeg : g.totalDegree = d := (totalDegree_renameEquiv e f).trans hdegf
  have hg : Irreducible (map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) g) := by
    rw [show g = rename e f from rfl, map_rename]
    exact (MulEquiv.irreducible_iff (f := renameEquiv (AlgebraicClosure (ZMod p)) e)).mpr hir
  have hirg := mvPolynomial_irreducible_of_field_map _ g hg
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpN : 27 * d ^ 4 < p := by exact_mod_cast hsize
  have hchar : 2 * g.totalDegree ^ 2 < p := by
    rw [hdeg]; have := Nat.le_mul_self d; have := Nat.le_mul_self (d * d); nlinarith
  have hbN := finite_field_bad_plane_parameters_card g hg (hdeg ▸ hd) hchar
  have hzN := finite_field_zero_plane_parameters_card g hirg.ne_zero
  simp only [Fintype.card_fin, ZMod.card, hdeg] at hbN hzN
  rw [show 3 * (n + 2 + 1) - 1 = 3 * n + 8 by omega] at hbN
  rw [show 3 * (n + 2) = 3 * n + 6 by omega] at hzN
  have hb : (Nat.card (BadPlaneParameters g) : ℝ) ≤ 2 * (d : ℝ) ^ 3 * (p : ℝ) ^ (3 * n + 8) := by exact_mod_cast hbN
  have hz : (Nat.card (ZeroPlaneParameters g) : ℝ) ≤ (d : ℝ) ^ 3 * (p : ℝ) ^ (3 * n + 6) := by exact_mod_cast hzN
  have hinc : (Nat.card {z : Option (Fin (n + 2)) → ZMod p // eval z g = 0} : ℝ) * (p : ℝ) ^ (2 * n + 8) ≤
      (p : ℝ) ^ (3 * n + 9) * (p + 161 * (d : ℝ) ^ 2 * Real.sqrt p) +
      (Nat.card (BadPlaneParameters g) : ℝ) * (d * p) +
      (Nat.card (ZeroPlaneParameters g) : ℝ) * (p : ℝ) ^ 2 := by
    let V := PlaneParameters (Option (Fin (n + 2))) → ZMod p
    let B : V → Prop := fun v =>
      bivariateTotalDegree (universalPlaneSection g v) ≠ g.totalDegree ∨
        ¬Irreducible (bivariateMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (universalPlaneSection g v))
    let Z : V → Prop := fun v => universalPlaneSection g v = 0
    let A : ℝ := p + planeResidueConstant * (g.totalDegree : ℝ) ^ 2 * Real.sqrt p
    have hA : 0 ≤ A := by have := planeResidueConstant_pos; dsimp only [A]; positivity
    have hpt (v : V) : (Nat.card (PlaneSectionPoints g v) : ℝ) ≤
        A + (if B v then (g.totalDegree : ℝ) * p else 0) + (if Z v then (p : ℝ) ^ 2 else 0) := by
      by_cases hz : Z v
      · have hh : (Nat.card (PlaneSectionPoints g v) : ℝ) ≤ (p : ℝ) ^ 2 := by
          exact_mod_cast (by simpa only [ZMod.card] using planeSectionPoints_card_le_square g v)
        have : (0 : ℝ) ≤ if B v then (g.totalDegree : ℝ) * p else 0 := by split_ifs <;> positivity
        rw [ite_eq_left hz]; linarith
      · rw [ite_eq_right hz, add_zero]
        by_cases hb : B v
        · have hh : (Nat.card (PlaneSectionPoints g v) : ℝ) ≤ (g.totalDegree : ℝ) * p := by
            exact_mod_cast (by simpa only [ZMod.card] using planeSectionPoints_card_le_degree_mul_card g v hz)
          rw [ite_eq_left hb]; linarith
        · rw [ite_eq_right hb, add_zero]
          exact planeSectionPoints_card_le_add_mul_sqrt p g v (not_not.mp fun hh => hb (Or.inr hh)) (hdeg.symm ▸ hsize)
    have hsum := sum_le_sum (s := univ) fun (v : V) _ => hpt v
    have hi : (Nat.card {z : Option (Fin (n + 2)) → ZMod p // eval z g = 0} : ℝ) * (p : ℝ) ^ (2 * n + 8) =
        ∑ v : V, (Nat.card (PlaneSectionPoints g v) : ℝ) := by
      have hh := sum_planeSectionPoints_card g
      simp only [ZMod.card, Fintype.card_option, Fintype.card_fin] at hh
      rw [show 2 * (n + 2 + 1) + 2 = 2 * n + 8 by omega] at hh; exact_mod_cast hh.symm
    have hB : (∑ v : V, if B v then (g.totalDegree : ℝ) * p else 0) =
        (Nat.card (BadPlaneParameters g) : ℝ) * ((g.totalDegree : ℝ) * p) := by
      rw [← sum_filter B (fun _ : V => (g.totalDegree : ℝ) * p)]
      simp [V, B, BadPlaneParameters, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hZ : (∑ v : V, if Z v then (p : ℝ) ^ 2 else 0) = (Nat.card (ZeroPlaneParameters g) : ℝ) * (p : ℝ) ^ 2 := by
      rw [← sum_filter Z (fun _ : V => (p : ℝ) ^ 2)]
      simp [V, Z, ZeroPlaneParameters, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [sum_add_distrib, hB, hZ, sum_const, card_univ, nsmul_eq_mul] at hsum
    rw [hi]; convert hsum using 1
    simp only [A, V, PlaneParameters, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, ZMod.card, planeResidueConstant_eq, hdeg, Nat.cast_pow, prod_const, card_univ]
    rw [show (n + 2 + 1) * 3 = 3 * n + 9 by omega]
  have hcone : (Nat.card {z : Fin (n + 3) → ZMod p // eval z f = 0} : ℝ) ≤
      (p : ℝ) ^ (n + 2) + 164 * (d : ℝ) ^ 2 * (p : ℝ) ^ (n + 1) * Real.sqrt p := by
    rw [← hcard]
    have hcount : (Nat.card {z : Option (Fin (n + 2)) → ZMod p // eval z g = 0} : ℝ) * (p : ℝ) ^ (2 * n + 8) ≤
        (p : ℝ) ^ (3 * n + 9) * (p + 161 * (d : ℝ) ^ 2 * Real.sqrt p) +
          2 * (d : ℝ) ^ 4 * (p : ℝ) ^ (3 * n + 9) + (d : ℝ) ^ 3 * (p : ℝ) ^ (3 * n + 8) :=
      (hinc.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity)))
        (mul_le_mul_of_nonneg_right hz (by positivity)))).trans_eq <| by
        rw [show 3 * n + 9 = (3 * n + 8) + 1 by omega, pow_succ,
          show 3 * n + 8 = (3 * n + 6) + 2 by omega, pow_add]; ring
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hbad : 2 * (d : ℝ) ^ 4 * p + (d : ℝ) ^ 3 ≤ 3 * (d : ℝ) ^ 2 * p * Real.sqrt p := by
      unfold stepanovThreshold at hsize
      have hd2 : (1 : ℝ) ≤ d ^ 2 := by nlinarith
      have hd4 : (1 : ℝ) ≤ d ^ 4 := by nlinarith [sq_nonneg ((d : ℝ) ^ 2 - 1)]
      have hp1 : (1 : ℝ) ≤ p := by nlinarith
      have hs : (d : ℝ) ^ 2 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((d : ℝ) ^ 2)])
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (d : ℝ) ^ 2 * p by positivity),
        mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ Real.sqrt p by nlinarith) (sq_nonneg (d : ℝ)),
        mul_le_mul_of_nonneg_right hp1 (show 0 ≤ (d : ℝ) ^ 2 * Real.sqrt p by positivity)]
    have hmajor := mul_le_mul_of_nonneg_left hbad (pow_nonneg hp0.le (3 * n + 8))
    have hfact : (p : ℝ) ^ (3 * n + 9) * (p + 161 * (d : ℝ) ^ 2 * Real.sqrt p) +
        2 * (d : ℝ) ^ 4 * (p : ℝ) ^ (3 * n + 9) + (d : ℝ) ^ 3 * (p : ℝ) ^ (3 * n + 8) ≤
        ((p : ℝ) ^ (n + 2) + 164 * (d : ℝ) ^ 2 * (p : ℝ) ^ (n + 1) * Real.sqrt p) * (p : ℝ) ^ (2 * n + 8) := by
      have he : (p : ℝ) ^ (3 * n + 8) * ((p : ℝ) ^ 2 + 164 * (d : ℝ) ^ 2 * p * Real.sqrt p) =
          ((p : ℝ) ^ (n + 2) + 164 * (d : ℝ) ^ 2 * (p : ℝ) ^ (n + 1) * Real.sqrt p) * (p : ℝ) ^ (2 * n + 8) := by
        rw [show 3 * n + 8 = (2 * n + 8) + n by omega, pow_add]; simp only [pow_add, pow_one]; ring
      rw [← he, show 3 * n + 9 = (3 * n + 8) + 1 by omega, pow_succ]; nlinarith
    exact (mul_le_mul_iff_left₀ (pow_pos hp0 _)).mp (hcount.trans hfact)
  let A := {v : Fin (n + 3) → ZMod p // eval v f = 0}
  let P := projectiveZeroLocus f
  let : Fintype A := Fintype.ofFinite _; let : Fintype P := Fintype.ofFinite _
  let zeroA : A := ⟨0, by simpa [zero_pow hd.ne'] using homogeneous_eval_smul hf (0 : ZMod p) (0 : Fin (n + 3) → ZMod p)⟩
  let φ : P × (ZMod p)ˣ → {v : A // v ≠ zeroA} := fun ru =>
    ⟨⟨(ru.2 : ZMod p) • ru.1.val.rep, (homogeneous_eval_zero_iff_smul hf ru.2.ne_zero _).mpr ru.1.property⟩,
      fun h => ru.1.val.rep_nonzero ((smul_eq_zero.mp (congrArg Subtype.val h)).resolve_left ru.2.ne_zero)⟩
  have hφ : Function.Bijective φ := ⟨fun ⟨r, u⟩ ⟨t, w⟩ h => by
    have hv : (u : ZMod p) • r.val.rep = (w : ZMod p) • t.val.rep := congrArg (fun v => v.val.val) h
    have hrt : r = t := Subtype.ext (by
      rw [← r.val.mk_rep, ← t.val.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨(u : ZMod p)⁻¹ * (w : ZMod p),
        by simpa only [smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul] using congrArg ((u : ZMod p)⁻¹ • ·) hv.symm⟩)
    subst t; obtain ⟨j, hj⟩ := Function.ne_iff.mp r.val.rep_nonzero
    exact Prod.ext rfl (Units.ext (mul_right_cancel₀ hj (congrFun hv j))), fun v => by
      have hv : v.val.val ≠ 0 := fun h => v.property (Subtype.ext h)
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod p) v.val.val hv
      refine ⟨(⟨Projectivization.mk (ZMod p) v.val.val hv, (mem_projectiveZeroLocus_mk hf _ hv).mpr v.val.property⟩, u⁻¹),
        Subtype.ext (Subtype.ext ?_)⟩
      change (↑u⁻¹ : ZMod p) • (Projectivization.mk (ZMod p) v.val.val hv).rep = v.val.val
      rw [← hu]; change (↑u⁻¹ : ZMod p) • (u : ZMod p) • v.val.val = v.val.val
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]⟩
  have hcardAP : Nat.card A = Nat.card P * (p - 1) + 1 := by
    have h := Fintype.card_of_bijective hφ
    rw [Fintype.card_prod, Fintype.card_units, ZMod.card] at h
    have hcompl : Fintype.card {v : A // v ≠ zeroA} = Fintype.card A - 1 := by simp
    have : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨zeroA⟩
    rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card]; omega
  rw [show (Nat.card {z : Fin (n + 3) → ZMod p // eval z f = 0} : ℝ) = Nat.card P * ((p : ℝ) - 1) + 1 by
    change (Nat.card A : ℝ) = _; rw [hcardAP]; push_cast
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]] at hcone
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hs1 : 1 ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hdR
  let H : ℝ := 164 * (d : ℝ) ^ 2 * Real.sqrt p
  have hH0 : 0 ≤ H := by dsimp only [H]; positivity
  have hmajor : (p : ℝ) ^ (n + 2) + H * (p : ℝ) ^ (n + 1) ≤
      ((p : ℝ) ^ (n + 1) + 2 * (H + 1) * (p : ℝ) ^ n) * ((p : ℝ) - 1) := by
    have herror : 0 ≤ (H + 1) * ((p : ℝ) - 2) * (p : ℝ) ^ n :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    simp only [pow_succ] at *; nlinarith only [herror]
  have hP : (Nat.card P : ℝ) ≤ (p : ℝ) ^ (n + 1) + 2 * (H + 1) * (p : ℝ) ^ n :=
    (mul_le_mul_iff_left₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mp
      (by linarith only [hcone, hmajor, (show (p : ℝ) ^ (n + 2) + 164 * (d : ℝ) ^ 2 * (p : ℝ) ^ (n + 1) * Real.sqrt p =
        (p : ℝ) ^ (n + 2) + H * (p : ℝ) ^ (n + 1) by dsimp only [H]; ring)])
  have hm := mul_le_mul_of_nonneg_right
    (show 2 * (H + 1) ≤ 330 * (d : ℝ) ^ 2 * Real.sqrt p by dsimp only [H]; nlinarith)
    (show 0 ≤ (p : ℝ) ^ n by positivity)
  linarith

private lemma projectiveHypersurfaceTotalMultiplicity_le_card_add_sqrt_error {n p d : ℕ}
    [Fact p.Prime] (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d)
    (hd : 2 ≤ d) (hir : Irreducible (map (Int.castRingHom (ZMod p)) f)) (hsize : d ^ 2 < p) :
    (projectiveHypersurfaceTotalMultiplicity f hf hir.ne_zero : ℝ) ≤
      Fintype.card (ProjectiveHypersurfaceResidue f p) +
        ((n + 3) * (n + 4) ^ n : ℕ) * (d : ℝ) ^ 2 * (p : ℝ) ^ n * Real.sqrt p := by
  classical
  have hchar : d < p := (Nat.le_mul_self d).trans_lt (by simpa only [pow_two] using hsize)
  let S := univ.filter fun r : ProjectiveHypersurfaceResidue f p =>
    2 ≤ projectiveHypersurfaceResidueMultiplicity f hf hir.ne_zero r
  let T (k : Fin (n + 3)) := S.filter fun r => hypersurfaceResiduePivot r.val = k
  have hnorm (r : ProjectiveResidueSpace (n + 2) p) :
      (Fin.cons 1 (fun j => (hypersurfaceResidueChartLift r j : ZMod p))) ∘
        Equiv.swap 0 (hypersurfaceResiduePivot r) = (r.rep (hypersurfaceResiduePivot r))⁻¹ • r.rep := by
    have h : Fin.cons 1 (fun j => (hypersurfaceResidueChartLift r j : ZMod p)) =
        (r.rep (hypersurfaceResiduePivot r))⁻¹ • (r.rep ∘ Equiv.swap 0 (hypersurfaceResiduePivot r)) :=
      funext fun j => Fin.cases (by simp [hypersurfaceResiduePivot_ne_zero])
        (fun k => by simp [cast_hypersurfaceResidueChartLift, div_eq_mul_inv, mul_comm]) j
    rw [h]; funext j; simp
  have hT (k : Fin (n + 3)) : (T k).card ≤ (n + 4) ^ n * d * (d - 1) * p ^ n := by
    let q0 := rename (Equiv.swap 0 k) (map (Int.castRingHom (ZMod p)) f)
    have hq0 : q0.IsHomogeneous d := (hf.map _).rename_isHomogeneous
    have hqi : Irreducible q0 := (MulEquiv.irreducible_iff (f := renameEquiv (ZMod p) (Equiv.swap 0 k))).mpr hir
    have hX := variable_not_dvd_irreducible_homogeneous q0 hq0 hqi hd 0
    let q := map (Int.castRingHom (ZMod p)) (projectiveHypersurfaceChart k f)
    have hqe : q = affineChart (n + 2) q0 := by
      change map _ (affineChart (n + 2) (rename (Equiv.swap 0 k) f)) = _; rw [← affineChart_map, map_rename]
    have hqir : Irreducible q := hqe ▸ affineChart_irreducible_of_not_variable_dvd q0 hq0 hqi hX
    have hqdeg : q.totalDegree = d := hqe ▸ affineChart_degree_of_not_variable_dvd q0 hq0 hX
    obtain ⟨j₀, hj₀⟩ := exists_pderiv_ne_zero (by omega : 0 < q.totalDegree) (CharZeroOrGT.of_charP (by rwa [hqdeg]))
    let z : T k → Fin (n + 2) → ZMod p := fun r j => (hypersurfaceResidueChartLift r.val.val j : ZMod p)
    have hzinj : Function.Injective z := fun r t he => Subtype.ext <| Subtype.ext <| by
      have hk : hypersurfaceResiduePivot r.val.val = hypersurfaceResiduePivot t.val.val :=
        (mem_filter.mp r.property).2.trans (mem_filter.mp t.property).2.symm
      have h1 : (r.val.val.rep (hypersurfaceResiduePivot r.val.val))⁻¹ • r.val.val.rep =
          (t.val.val.rep (hypersurfaceResiduePivot t.val.val))⁻¹ • t.val.val.rep := by
        dsimp only [z] at he; rw [← hnorm, ← hnorm, hk, he]
      rw [← r.val.val.mk_rep, ← t.val.val.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨_, by simpa only [smul_smul, mul_inv_cancel₀ (hypersurfaceResiduePivot_ne_zero r.val.val),
        one_smul, div_eq_mul_inv] using (congrArg (r.val.val.rep (hypersurfaceResiduePivot r.val.val) • ·) h1).symm⟩
    have hzq (r : T k) : eval (z r) q = 0 := by
      have h := hypersurfaceResidueChartLift_zero f hf r.val.val r.val.property
      rw [(mem_filter.mp r.property).2] at h; simpa only [q, z, eval_map] using h
    have hzp (r : T k) : eval (z r) (pderiv j₀ q) = 0 := by
      have hp := (projectiveHypersurfaceResidueMultiplicity_spec f hf hir.ne_zero r.val).2.2.1
      change map (Int.castRingHom (ZMod p)) (originShift (hypersurfaceResidueChartLift r.val.val)
        (projectiveHypersurfaceChart (hypersurfaceResiduePivot r.val.val) f)) ∈ _ at hp
      rw [originShift_map] at hp
      simpa only [q, z, (mem_filter.mp r.property).2, Int.coe_castRingHom] using
        singular_of_origin_order_ge_two _ _ (mem_filter.mp (mem_filter.mp r.property).1).2 hp j₀
    let I : Ideal (MvPolynomial (Fin (n + 2)) (ZMod p)) := Ideal.span {q} ⊔ Ideal.span {pderiv j₀ q}
    let N := (n + 2) * (p - 1) + q.totalDegree + (pderiv j₀ q).totalDegree
    have hzI (r : T k) (u : MvPolynomial (Fin (n + 2)) (ZMod p)) (hu : u ∈ I) : eval (z r) u = 0 := by
      obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp hu
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hv
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hw
      rw [← he]; simp only [eval_add, eval_mul, hzq, hzp, zero_mul, zero_add]
    have hpd : (pderiv j₀ q).totalDegree ≤ d - 1 := by simpa only [hqdeg] using pderiv_totalDegree_le q j₀
    have hlower := grid_points_filtered_lower I univ z hzinj (fun _ _ => mem_univ _) hzI (N := N)
      (by simp only [Fintype.card_fin, card_univ, ZMod.card]; dsimp only [N]; omega)
    have hbound := hlower.trans (filteredCoordinateSpace_codim_two_bound hqir.prime
      (not_dvd_pderiv_of_pderiv_ne_zero hqir.ne_zero hj₀) I
      ((show Ideal.span {q} ≤ I from le_sup_left) (Ideal.subset_span rfl))
      ((show Ideal.span {pderiv j₀ q} ≤ I from le_sup_right) (Ideal.subset_span rfl)) (by dsimp only [N]; omega))
    have hbase : n + N ≤ (n + 4) * p := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
      have he := congrArg (fun a => (n + 4) * a) (Nat.sub_add_cancel hp1)
      have hdeg2 : q.totalDegree + (pderiv j₀ q).totalDegree ≤ 2 * (p - 1) := by omega
      dsimp only [N]; nlinarith
    have hchoose : (n + N).choose n ≤ ((n + 4) * p) ^ n :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hbase n)
    have hcard : (T k).card ≤ (n + 4) ^ n * q.totalDegree * (pderiv j₀ q).totalDegree * p ^ n := by
      rw [← Fintype.card_coe]
      simpa only [mul_pow, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        hbound.trans (Nat.mul_le_mul_left (q.totalDegree * (pderiv j₀ q).totalDegree) hchoose)
    rw [hqdeg] at hcard
    exact hcard.trans (Nat.mul_le_mul_right (p ^ n) (Nat.mul_le_mul_left ((n + 4) ^ n * d) hpd))
  have hS : S.card ≤ (n + 3) * ((n + 4) ^ n * d * (d - 1) * p ^ n) := by
    have hsum : ∑ k : Fin (n + 3), (T k).card = S.card := by
      simp only [T, card_eq_sum_ones, sum_filter]; rw [sum_comm]; simp
    simpa only [hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc] using
      sum_le_sum fun k (_ : k ∈ univ) => hT k
  have htot : projectiveHypersurfaceTotalMultiplicity f hf hir.ne_zero ≤
      Fintype.card (ProjectiveHypersurfaceResidue f p) + (n + 3) * (n + 4) ^ n * d ^ 2 * (d - 1) * p ^ n := by
    have hsum : projectiveHypersurfaceTotalMultiplicity f hf hir.ne_zero ≤
        Fintype.card (ProjectiveHypersurfaceResidue f p) + S.card * d := by
      calc _ ≤ ∑ r : ProjectiveHypersurfaceResidue f p, (1 + if r ∈ S then d else 0) :=
            sum_le_sum fun r _ => by
              have h := (projectiveHypersurfaceResidueMultiplicity_spec f hf hir.ne_zero r).2.1
              by_cases hr : r ∈ S
              · rw [ite_eq_left hr]; omega
              · rw [ite_eq_right hr]; simp only [S, mem_filter, mem_univ, true_and] at hr; omega
        _ = _ := by simp [sum_add_distrib]
    exact hsum.trans (Nat.add_le_add_left (by convert Nat.mul_le_mul_right d hS using 1; ring) _)
  have hR : (projectiveHypersurfaceTotalMultiplicity f hf hir.ne_zero : ℝ) ≤
      Fintype.card (ProjectiveHypersurfaceResidue f p) + ((n + 3) * (n + 4) ^ n * d ^ 2 * (d - 1) * p ^ n : ℕ) := by
    exact_mod_cast htot
  have hsub : ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt p :=
    (by exact_mod_cast Nat.sub_le d 1 : ((d - 1 : ℕ) : ℝ) ≤ d).trans
      (Real.le_sqrt_of_sq_le (by exact_mod_cast hsize.le))
  refine hR.trans (add_le_add le_rfl ?_)
  have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ (((n + 3) * (n + 4) ^ n : ℕ) : ℝ) * (d : ℝ) ^ 2 * (p : ℝ) ^ n by positivity)
  push_cast at hmul ⊢; convert hmul using 1; ring

theorem projective_hypersurface_minorGcd_dvd {n s N p d M : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0)
    (hir : Irreducible (map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
      (map (Int.castRingHom (ZMod p)) f)))
    (hsize : stepanovThreshold (d : ℝ) < p)
    (F : Fin N → MvPolynomial (Fin (n + 3)) ℤ) (hF : ∀ j, (F j).IsHomogeneous M)
    (z : Fin s → IntPoint (n + 3)) (hprim : ∀ i, univ.gcd (z i) = 1)
    (hz : ∀ i, eval (z i) f = 0) :
    ∃ e : ℕ,
      hypersurfaceDeterminantMain n s /
        (p + hypersurfaceCountConstant n * (d : ℝ) ^ 2 * Real.sqrt p) -
        (n + 2 : ℝ) * s ≤ e ∧
      (p : ℤ) ^ e ∣ Int.Matrix.minorGcd
        (Matrix.of fun i j => eval (z i) (F j)) := by
  by_cases hs : 0 < s
  · obtain ⟨hpos, e, hcut, _, hdiv⟩ := projective_hypersurface_reduction_minorGcd hs f hf hf0 F hF z hprim hz
    refine ⟨e, ?_, hdiv⟩
    let H : ℝ := hypersurfaceCountConstant n * (d : ℝ) ^ 2 * Real.sqrt p
    have hH : 0 ≤ H := by
      dsimp only [H]; unfold hypersurfaceCountConstant; positivity
    have hcount : (projectiveHypersurfaceTotalMultiplicity f hf hf0 : ℝ) ≤
        (p : ℝ) ^ (n + 1) + H * (p : ℝ) ^ n := by
      have hi := mvPolynomial_irreducible_of_field_map _ _ hir
      have hc := projective_hypersurface_finite_field_bound p (map (Int.castRingHom (ZMod p)) f) (hf.map _) hd hir hsize
      change (Nat.card (ProjectiveHypersurfaceResidue f p) : ℝ) ≤ _ at hc
      rw [Nat.card_eq_fintype_card] at hc
      by_cases hd2 : 2 ≤ d
      · have hpN : 27 * d ^ 4 < p := by exact_mod_cast hsize
        have hsq : d ^ 2 < p := by nlinarith [Nat.le_mul_self (d ^ 2)]
        convert (projectiveHypersurfaceTotalMultiplicity_le_card_add_sqrt_error f hf hd2 hi hsq).trans
          (add_le_add hc le_rfl) using 1
        dsimp only [H]; unfold hypersurfaceCountConstant; ring
      · obtain rfl : d = 1 := by omega
        have hmR : (projectiveHypersurfaceTotalMultiplicity f hf hf0 : ℝ) ≤ Fintype.card (ProjectiveHypersurfaceResidue f p) := by
          exact_mod_cast (Nat.mul_one _ ▸ (projectiveHypersurfaceTotalMultiplicity_bounds f hf hf0).2)
        have : (0 : ℝ) ≤ (((n + 3) * (n + 4) ^ n : ℕ) : ℝ) * (p : ℝ) ^ n * Real.sqrt p := by positivity
        dsimp only [H]; unfold hypersurfaceCountConstant; nlinarith
    have hmajor : (p : ℝ) ^ (n + 1) + H * (p : ℝ) ^ n ≤ ((p : ℝ) + H) ^ (n + 1) := by
      rw [pow_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg p) (show (p : ℝ) ≤ p + H by linarith) n)
        (add_nonneg (Nat.cast_nonneg p) hH)]
    have hroot : (projectiveHypersurfaceTotalMultiplicity f hf hf0 : ℝ) ^ (1 / (n + 1 : ℝ)) ≤ p + H :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hcount.trans hmajor) (by positivity)).trans_eq
        (by rw [one_div]; exact_mod_cast Real.pow_rpow_inv_natCast (add_nonneg (Nat.cast_nonneg p) hH) (Nat.succ_ne_zero n))
    have hμR : (0 : ℝ) < projectiveHypersurfaceTotalMultiplicity f hf hf0 := by exact_mod_cast hpos
    have hcoef : ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ)) / (p + H) ≤
        (((n + 1).factorial : ℝ) / projectiveHypersurfaceTotalMultiplicity f hf hf0) ^ (1 / (n + 1 : ℝ)) := by
      rw [Real.div_rpow (by positivity) hμR.le]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) (Real.rpow_pos_of_pos hμR _) hroot
    have h := mul_le_mul_of_nonneg_right hcoef
      (show (0 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) * (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ)) by positivity)
    have he := local_exponent_separated_lower_bound (n + 1) s e (by omega) hpos hcut
    push_cast at he
    have he2 : (n : ℝ) + 1 + 1 = n + 2 := by ring
    rw [he2] at he
    have hl : hypersurfaceDeterminantMain n s / (p + H) =
        ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ)) / (p + H) *
          ((n + 1 : ℝ) / (n + 2 : ℝ) * (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ))) := by
      unfold hypersurfaceDeterminantMain; ring
    have hr : (((n + 1).factorial : ℝ) / projectiveHypersurfaceTotalMultiplicity f hf hf0) ^ (1 / (n + 1 : ℝ)) *
        ((n + 1 : ℝ) / (n + 2 : ℝ) * (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ))) =
        (((n + 1).factorial : ℝ) / projectiveHypersurfaceTotalMultiplicity f hf hf0) ^ (1 / (n + 1 : ℝ)) *
          (n + 1 : ℝ) / (n + 2 : ℝ) * (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ)) := by ring
    linarith
  · refine ⟨0, ?_, by simp⟩
    simp only [show s = 0 by omega, hypersurfaceDeterminantMain, Nat.cast_zero,
      Real.zero_rpow (by positivity : (1 : ℝ) + 1 / (n + 1 : ℝ) ≠ 0), mul_zero, zero_div, sub_zero, le_refl]

theorem hypersurface_log_lower_at_rank_of_local_divisors_congruence {n s d : ℕ}
    (hs : 0 < s) (hd : 0 < d) (bad P : Finset ℕ) (hPbad : P ⊆ bad) (hP : ∀ p ∈ P, p.Prime)
    (v : ℕ → ℕ) {D : ℤ} (hD : 0 < D)
    (hlocal : ∀ p ∈ ((Ioc 0 ⌊(s : ℝ) ^ (1 / (n + 1 : ℝ))⌋₊).filter Nat.Prime) \ bad,
      stepanovThreshold (d : ℝ) < p → ∃ e : ℕ, hypersurfaceDeterminantMain n s /
        (p + hypersurfaceCountConstant n * (d : ℝ) ^ 2 * Real.sqrt p) - (n + 2 : ℝ) * s ≤ e ∧
        (p : ℤ) ^ e ∣ D)
    (hcong : ∀ p ∈ P, (p : ℤ) ^ v p ∣ D) :
    hypersurfaceRankLowerBound n s d (∑ p ∈ bad, Real.log p / p) +
      (∑ p ∈ P, (v p : ℝ) * Real.log p) ≤ Real.log D := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h := determinant_log_lower_of_local_divisors_degree_four
    (Real.one_le_rpow (by exact_mod_cast hs) (by positivity)) hd
    (by unfold hypersurfaceCountConstant; positivity)
    (by unfold hypersurfaceDeterminantMain; positivity) (by positivity) bad P hPbad hP v hD hlocal hcong
  convert h using 2
  rw [Real.log_rpow hs0]
  unfold hypersurfaceRankLowerBound hypersurfaceDeterminantMain hypersurfaceDeterminantError hypersurfaceCountConstant
  rw [Real.rpow_add hs0, Real.rpow_one]
  have : ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ)) ≠ 0 := by positivity
  field_simp; ring

theorem hypersurface_determinant_log_lower_at_rank {n s N d M : ℕ} (hs : 0 < s)
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (F : Fin N → MvPolynomial (Fin (n + 3)) ℤ) (hF : ∀ j, (F j).IsHomogeneous M)
    (z : Fin s → IntPoint (n + 3)) (hprim : ∀ i, univ.gcd (z i) = 1)
    (hz : ∀ i, eval (z i) f = 0)
    (hrows : LinearIndependent ℚ
      ((Matrix.of fun i j => eval (z i) (F j)).map ((↑) : ℤ → ℚ)).row)
    (bad : Finset ℕ)
    (hred : ∀ (p : ℕ) [Fact p.Prime],
      p ∈ ((Ioc 0 ⌊(s : ℝ) ^ (1 / (n + 1 : ℝ))⌋₊).filter Nat.Prime) \ bad →
      stepanovThreshold (d : ℝ) < p →
      HasGoodReduction f p) :
    hypersurfaceRankLowerBound n s d (∑ p ∈ bad, Real.log p / p) ≤
      Real.log (Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j))) := by
  simpa only [sum_empty, add_zero] using
    hypersurface_log_lower_at_rank_of_local_divisors_congruence hs hd bad ∅ (empty_subset bad) (by simp) 0
      (one_pos.trans_le (Int.Matrix.one_le_minorGcd hrows))
      (fun p hp hcut => by
        have : Fact p.Prime := ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2⟩
        obtain ⟨hf0, hir⟩ := hred p hp hcut
        exact projective_hypersurface_minorGcd_dvd f hf hd hf0 hir hcut F hF z hprim hz)
      (by simp)

end
end CCDN
