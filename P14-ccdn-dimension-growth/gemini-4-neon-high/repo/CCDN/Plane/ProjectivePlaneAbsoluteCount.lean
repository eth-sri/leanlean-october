/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.ProjectiveZeroLocus
public import CCDN.Plane.ScaledPlaneCount
import CCDN.Algebra.HomogeneousChart
import CCDN.Algebra.HomogeneousChartIrreducible
import CCDN.Algebra.HomogeneousRankDichotomy
import CCDN.Algebra.PrimitiveNormalization
import CCDN.Algebra.ProjectiveAffineChart
import CCDN.Algebra.ProjectiveTranslation
import CCDN.AuxiliaryPolynomial.Nonmultiple
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryDegree
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryLargeHeight
import CCDN.AuxiliaryPolynomial.PlaneBadPrimes
import CCDN.AuxiliaryPolynomial.PolynomialMapAuxiliary
import CCDN.Determinant.HeightDeterminant
import CCDN.Determinant.HomogeneousDeterminantComparison
import CCDN.Determinant.PlaneMultiplicitySmooth
import CCDN.Determinant.PlaneSingularities
import CCDN.Determinant.PrimeAggregation
import CCDN.Determinant.ProjectivePlaneResidueDeterminant
import CCDN.Determinant.SingularDeterminantCutoff
import CCDN.Determinant.SingularReduction
import CCDN.ForMathlib.Log
import CCDN.Plane.CurveCount
import CCDN.Plane.ProjectivePlaneBezout
import CCDN.Plane.RationalPlaneAssembly
import CCDN.Plane.ScaledModelPosition

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

def projectivePlaneAbsoluteConstant : ℝ :=
  5 + 2 * Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 23) *
      Real.exp 14 * Real.exp 2 +
    (34 + 8 * Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 20))

lemma projectivePlaneAbsoluteConstant_pos : 0 < projectivePlaneAbsoluteConstant := by
  unfold projectivePlaneAbsoluteConstant; positivity

private lemma projectivePlaneTotalMultiplicity_le {p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d) (hd : 2 ≤ d)
    (hir : Irreducible (map (Int.castRingHom (ZMod p)) f))
    (hsize : stepanovThreshold (d : ℝ) < p) :
    (projectivePlaneTotalMultiplicity f hf hir.ne_zero : ℝ) ≤
      p + (projectivePlaneDeterminantConstant + 1) * (d : ℝ) ^ 2 * Real.sqrt p := by
  classical
  have hp : 27 * d ^ 4 < p := by exact_mod_cast hsize
  have hchar : d < p := by nlinarith only [hp, Nat.le_mul_self d, Nat.le_mul_self (d * d)]
  let q := map (Int.castRingHom (ZMod p)) f
  have hX := variable_not_dvd_irreducible_homogeneous q (hf.map _) hir hd 0
  have hqdeg := affineChart_degree_of_not_variable_dvd q (hf.map _) hX
  have hcard : Fintype.card (ProjectivePlaneResidue f p) ≤ Fintype.card (PlaneResidue (affineChart 2 f) p) + d := by
    have htotal : Fintype.card {r : ProjectivePlaneResidue f p // r.val.rep 0 ≠ 0} =
        Fintype.card (ProjectivePlaneResidue f p) - Fintype.card {r : ProjectivePlaneResidue f p // r.val.rep 0 = 0} :=
      Fintype.card_subtype_compl (fun r : ProjectivePlaneResidue f p => r.val.rep 0 = 0)
    have hle := Fintype.card_subtype_le (fun r : ProjectivePlaneResidue f p => r.val.rep 0 = 0)
    have hi : Fintype.card {r : ProjectivePlaneResidue f p // r.val.rep 0 = 0} ≤ d := by
      simpa only [mul_one] using projective_plane_common_zeros_card_le q (X 0) (hf.map _) hir
        (isHomogeneous_X _ _) (irreducible_homogeneous_not_dvd_variable q (hf.map _) hir hd 0)
        (fun r : {r : ProjectivePlaneResidue f p // r.val.rep 0 = 0} => r.val.val)
        (Subtype.val_injective.comp Subtype.val_injective) (fun r => r.val.property)
        (fun r => by change eval r.val.val.rep (X 0) = 0; simpa using r.property)
    have ha : Fintype.card {r : ProjectivePlaneResidue f p // r.val.rep 0 ≠ 0} ≤
        Fintype.card (PlaneResidue (affineChart 2 f) p) :=
      Fintype.card_le_of_injective
        (fun r => ⟨projectiveAffineCoordinates r.val.val, by
          have h := projectiveAffineCoordinates_zero q (hf.map _) r.val.val r.property r.val.property
          rwa [affineChart_map, eval_map] at h⟩)
        (fun r t he => Subtype.ext <| Subtype.ext <| projectiveAffineCoordinates_injective r.property t.property (congrArg Subtype.val he))
    omega
  have ha_bound := plane_finite_field_card_bound p (affineChart 2 q)
    (affineChart_irreducible_of_not_variable_dvd q (hf.map _) hir hX) (by rwa [hqdeg])
    (fun a : PlaneResidue (affineChart 2 f) p => a.val) Subtype.val_injective
    fun a => by rw [affineChart_map, eval_map]; exact a.property
  rw [hqdeg, planeResidueConstant_eq] at ha_bound
  let S := Finset.univ.filter fun r : ProjectivePlaneResidue f p =>
    2 ≤ projectivePlaneResidueMultiplicity f hf hir.ne_zero r
  let T (k : Fin 3) := S.filter fun r => projectiveResiduePivot r.val = k
  have hnorm (r : ProjectiveResidueSpace 2 p) :
      (Fin.cons 1 (fun j => (projectiveResidueChartLift r j : ZMod p))) ∘ Equiv.swap 0 (projectiveResiduePivot r) =
        (r.rep (projectiveResiduePivot r))⁻¹ • r.rep := by
    have h : Fin.cons 1 (fun j => (projectiveResidueChartLift r j : ZMod p)) =
        (r.rep (projectiveResiduePivot r))⁻¹ • (r.rep ∘ Equiv.swap 0 (projectiveResiduePivot r)) :=
      funext fun j => Fin.cases (by simp [projectiveResiduePivot_ne_zero])
        (fun k => by simp [cast_projectiveResidueChartLift, div_eq_mul_inv, mul_comm]) j
    rw [h]; funext j; simp
  have hT (k : Fin 3) : (T k).card ≤ d * (d - 1) := by
    let q0 := rename (Equiv.swap 0 k) q
    have hq0 : q0.IsHomogeneous d := (hf.map _).rename_isHomogeneous
    have hqi : Irreducible q0 := (MulEquiv.irreducible_iff (f := renameEquiv (ZMod p) (Equiv.swap 0 k))).mpr hir
    have hXk := variable_not_dvd_irreducible_homogeneous q0 hq0 hqi hd 0
    let qk := map (Int.castRingHom (ZMod p)) (projectivePlaneChart k f)
    have hqe : qk = affineChart 2 q0 := by
      change map _ (affineChart 2 (rename (Equiv.swap 0 k) f)) = _; rw [← affineChart_map, map_rename]
    have hqkdeg : qk.totalDegree = d := hqe ▸ affineChart_degree_of_not_variable_dvd q0 hq0 hXk
    simpa only [Fintype.card_coe, qk, hqkdeg] using
      plane_singular_points_card_le (p := p) qk (hqe ▸ affineChart_irreducible_of_not_variable_dvd q0 hq0 hqi hXk)
        (by omega) (by rwa [hqkdeg]) (fun r : T k => fun j => (projectiveResidueChartLift r.val.val j : ZMod p))
        (fun r t he => Subtype.ext <| Subtype.ext <| by
          have hk : projectiveResiduePivot r.val.val = projectiveResiduePivot t.val.val :=
            (mem_filter.mp r.property).2.trans (mem_filter.mp t.property).2.symm
          have h1 : (r.val.val.rep (projectiveResiduePivot r.val.val))⁻¹ • r.val.val.rep =
              (t.val.val.rep (projectiveResiduePivot t.val.val))⁻¹ • t.val.val.rep := by
            dsimp only at he; rw [← hnorm, ← hnorm, hk, he]
          rw [← r.val.val.mk_rep, ← t.val.val.mk_rep, Projectivization.mk_eq_mk_iff']
          exact ⟨_, by simpa only [smul_smul, mul_inv_cancel₀ (projectiveResiduePivot_ne_zero r.val.val),
            one_smul, div_eq_mul_inv] using (congrArg (r.val.val.rep (projectiveResiduePivot r.val.val) • ·) h1).symm⟩)
        (fun r => by
          have h := projectiveResidueChartLift_zero f hf r.val.val r.val.property
          rw [(mem_filter.mp r.property).2] at h; simpa only [qk, eval_map] using h)
        (fun r j => by
          have hp' := (projectivePlaneResidueMultiplicity_spec f hf hir.ne_zero r.val).2.2.1
          change map (Int.castRingHom (ZMod p)) (originShift (projectiveResidueChartLift r.val.val)
            (projectivePlaneChart (projectiveResiduePivot r.val.val) f)) ∈ _ at hp'
          rw [originShift_map] at hp'
          simpa only [qk, (mem_filter.mp r.property).2, Int.coe_castRingHom] using
            singular_of_origin_order_ge_two _ _ (mem_filter.mp (mem_filter.mp r.property).1).2 hp' j)
  have hS : S.card ≤ 3 * d * (d - 1) := by
    have hsum : ∑ k : Fin 3, (T k).card = S.card := by
      simp only [T, card_eq_sum_ones, sum_filter]; rw [sum_comm]; simp
    simpa only [hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc] using
      sum_le_sum fun k (_ : k ∈ univ) => hT k
  have hmult : projectivePlaneTotalMultiplicity f hf hir.ne_zero ≤
      Fintype.card (ProjectivePlaneResidue f p) + S.card * d := by
    calc _ ≤ ∑ r : ProjectivePlaneResidue f p, (1 + if r ∈ S then d else 0) := sum_le_sum fun r _ => by
          have h := (projectivePlaneResidueMultiplicity_spec f hf hir.ne_zero r).2.1
          dsimp only [projectivePlaneResidueMultiplicity] at h
          by_cases hr : r ∈ S
          · rw [ite_eq_left hr]; omega
          · rw [ite_eq_right hr]; simp only [S, projectivePlaneResidueMultiplicity, mem_filter, mem_univ, true_and] at hr; omega
      _ = _ := by simp [sum_add_distrib]
  have hmassR : (projectivePlaneTotalMultiplicity f hf hir.ne_zero : ℝ) ≤
      Fintype.card (PlaneResidue (affineChart 2 f) p) + d + (3 * d ^ 2 * (d - 1) : ℕ) := by
    exact_mod_cast (hmult.trans (Nat.add_le_add hcard (by have := Nat.mul_le_mul_right d hS; nlinarith)))
  have hcorr := singular_correction_absorb (show 0 < d by omega) (L := 27 * (d : ℝ) ^ 4)
    (by nlinarith [sq_nonneg ((d : ℝ) ^ 2)]) hsize
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsqrt : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)
  rw [projectivePlaneDeterminantConstant_eq]
  push_cast at hmassR hcorr
  nlinarith [mul_le_mul_of_nonneg_left hsqrt (sq_nonneg (d : ℝ))]

theorem projective_plane_rational_absolute_count
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {d : ℕ}
    (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsHomogeneous d) (hd : 2 ≤ d)
    (hir : Irreducible (map (algebraMap ℚ K) f))
    {B : ℝ} (hB : 1 ≤ B) :
    (projectiveCount (projectiveZeroLocus f) B : ℝ) ≤
      projectivePlaneAbsoluteConstant * (d : ℝ) ^ 4 * B ^ (2 / (d : ℝ)) := by
  classical
  obtain ⟨g, ag, hgprim, ha, he⟩ := exists_primitive_integer_model f fun h => hir.ne_zero (by simp [h])
  have hghom : g.IsHomogeneous d := rational_scalar_model_homogeneous he hf
  have hgir : Irreducible (map (Int.castRingHom K) g) := rational_scalar_model_irreducible_charZero ha he hir
  rw [← show projectiveZeroLocus (map (Int.castRingHom ℚ) g) = projectiveZeroLocus f from
    Set.ext fun x => rational_scalar_model_zero_iff ha he x.rep]
  refine projective_zero_count_le_of_family_bound g hghom B _ fun t z hz0 hinj hzprim hz hbox => ?_
  have hdpos : 0 < d := by omega
  have hg0 : g ≠ 0 := fun h => hgir.ne_zero (by simp [h])
  obtain ⟨a, H, ha_box, hH, hc, hlo, hhi⟩ := exists_translated_coefficient_position hdpos g hghom hg0
  let model := homogeneousTranslation ℤ a g
  have hmhom : model.IsHomogeneous d := homogeneousTranslation_homogeneous a hghom
  have hm0 : model ≠ 0 := (homogeneousTranslation ℤ a).injective.ne (by simpa using hg0)
  have hmir : Irreducible (map (Int.castRingHom K) model) := by
    dsimp only [model]; rw [homogeneousTranslation_map]
    exact (MulEquiv.irreducible_iff (f := homogeneousTranslation K ((Int.castRingHom K) ∘ a))).mpr hgir
  have hmdeg : (affineChart 2 model).totalDegree = d := by
    have hQ := affineChart_degree_of_not_variable_dvd _ (hmhom.map _)
      (variable_not_dvd_irreducible_homogeneous _ (hmhom.map _) (rational_irreducible_of_charZero_map model hmir) hd 0)
    rwa [affineChart_map, rational_map_totalDegree] at hQ
  have hmchart : Irreducible (map (Int.castRingHom K) (affineChart 2 model)) := by
    rw [← affineChart_map]
    exact affineChart_irreducible_of_not_variable_dvd _ (hmhom.map _) hmir
      (variable_not_dvd_irreducible_homogeneous _ (hmhom.map _) hmir hd 0)
  let w := fun i => homogeneousPointTranslation (-a) (z i)
  have hw0 : ∀ i, w i ≠ 0 := fun i => homogeneousPointTranslation_ne_zero (-a) (hz0 i)
  have hwi := homogeneousPointTranslation_projective_injective (-a) z hz0 hinj
  let R := ((d : ℝ) + 1) * B
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hB
  have hwz (i : Fin t) : eval (w i) model = 0 := by
    rw [homogeneousTranslation_eval]
    have hinv := homogeneousPointTranslation_inverse (-a) (z i)
    simp only [neg_neg] at hinv; change eval (homogeneousPointTranslation a (w i)) g = 0; rw [hinv, hz i]
  have hwbox (i : Fin t) (j : Fin 3) : |(w i j : ℝ)| ≤ R := homogeneousPointTranslation_box hB a ha_box (z i) (hbox i) j
  have hwprim (i : Fin t) : Finset.univ.gcd (w i) = 1 := (homogeneousPointTranslation_gcd (-a) (z i)).trans (hzprim i)
  have hmp : PrimitiveIntegerPolynomial model := hgprim.translate_homogeneous a
  have hbezout {M : ℕ} {q : MvPolynomial (Fin 3) ℤ} (hq : IsPointAuxiliary model q M w) : (t : ℝ) ≤ d * (M : ℝ) := by
    have hmirQ : Irreducible (map (Int.castRingHom ℚ) model) :=
      irreducible_of_affineChart_irreducible (map (Int.castRingHom ℚ) model)
        (by rw [affineChart_map, rational_map_totalDegree, rational_map_totalDegree, hmdeg, hmhom.totalDegree hm0])
        (by rw [affineChart_map]; exact rational_irreducible_of_charZero_map _ hmchart)
    have hzero (p : MvPolynomial (Fin 3) ℤ) {m : ℕ} (hp : p.IsHomogeneous m) (hzp : ∀ i, eval (w i) p = 0) (i : Fin t) :
        Projectivization.mk ℚ (rationalPoint (w i)) (rationalPoint_ne_zero (hw0 i)) ∈
          projectiveZeroLocus (map (Int.castRingHom ℚ) p) := by
      rw [mem_projectiveZeroLocus_mk (hp.map _)]
      change eval ((Int.castRingHom ℚ) ∘ w i) (map (Int.castRingHom ℚ) p) = 0
      rw [← map_eval, hzp i, map_zero]
    exact_mod_cast (show t ≤ d * M by
      simpa only [Fintype.card_fin] using projective_plane_common_zeros_card_le
        _ _ (hmhom.map _) hmirQ (hq.isHomogeneous.map _)
        (fun h => hq.not_dvd (hmp.rational_map_dvd_iff.mp h)) _ hwi
        (hzero model hmhom hwz) (hzero q hq.isHomogeneous hq.eval_eq_zero))
  have hcomp {M : ℕ} (hdM : d ≤ M)
      (hrel : ∀ q : MvPolynomial (Fin 3) ℤ, q.IsHomogeneous M → (∀ i, eval (w i) q = 0) → model ∣ q) :
      ∃ s : ℕ, 2 * s + d ^ 2 = d * (2 * M + 3) ∧
        (s : ℝ) ^ 2 / 2 * (Real.log s - 4 * Real.log d - Real.log (1 + Real.log H / (d : ℝ) ^ 2) -
          heightDeterminantError projectivePlaneDeterminantConstant) ≤
          Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((2 + M).choose M) +
            s * M * Real.log R - (((2 + M).choose M : ℝ) - s) * Real.log |((MonomialOrder.lex.leadingCoeff model : ℤ) : ℝ)| := by
    obtain ⟨s, sel, _, _, hr, hi, hupper⟩ :=
      homogeneous_no_auxiliary_box_comparison MonomialOrder.lex model hmhom hm0 hdM w hwz hR hwbox hrel
    have hs := (plane_homogeneous_rank_bounds hdpos hdM hr).1
    refine ⟨s, plane_homogeneous_rank_identity hdM hr, ?_⟩
    let Fm := fun j => (monomial (homogeneousMonomials 2 M j) 1 : MvPolynomial (Fin 3) ℤ)
    have hme : (Matrix.of fun i j => eval ((w ∘ sel) i) (Fm j)) = evaluationMatrix (homogeneousMonomials 2 M) (w ∘ sel) := by
      ext i j; simp [Fm, evaluationMatrix, eval_monomial]
    obtain ⟨bad, hmem, hcharge⟩ := exists_plane_bad_prime_set (affineChart 2 model) (by omega) hmchart H hH hc
    rw [hmdeg] at hmem hcharge
    have hlower := determinant_log_lower_of_local_divisors_degree_four (d := d) (x := (s : ℝ))
      (by exact_mod_cast hs) (by omega) (by linarith [projectivePlaneDeterminantConstant_pos] :
        (0 : ℝ) ≤ projectivePlaneDeterminantConstant + 1)
      (by positivity : 0 ≤ (s : ℝ) ^ 2 / 2) (Nat.cast_nonneg s) bad ∅ (empty_subset bad)
      (by simp) 0 (one_pos.trans_le (Int.Matrix.one_le_minorGcd hi)) (by
        rw [Nat.floor_natCast]; intro p hp hcut
        have : Fact p.Prime := ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2⟩
        let L := AlgebraicClosure (ZMod p)
        obtain ⟨hdegree, hir'⟩ := (not_hypersurfaceBadReduction_iff (affineChart 2 model) p).mp
          fun hbad => (mem_sdiff.mp hp).2 ((hmem p).mpr ⟨hcut, hbad⟩)
        have hcm := affineChart_map (Int.castRingHom L) model
        have hf0' : map (Int.castRingHom L) model ≠ 0 := fun h => hir'.ne_zero (by rw [← hcm, h, map_zero])
        have hiL : Irreducible (map (Int.castRingHom L) model) :=
          irreducible_of_affineChart_irreducible _ (by rw [hcm, hdegree, hmdeg, (hmhom.map _).totalDegree hf0']) (hcm ▸ hir')
        have hred : Irreducible (map (Int.castRingHom (ZMod p)) model) :=
          mvPolynomial_irreducible_of_field_map (algebraMap (ZMod p) L) _ (by
            simpa only [MvPolynomial.map_map, show (algebraMap (ZMod p) L).comp (Int.castRingHom (ZMod p)) = Int.castRingHom L by ext; simp] using hiL)
        obtain ⟨hpos, e, _, he', hdiv⟩ := projective_reduction_minorGcd hs model hmhom hred.ne_zero
          Fm (fun j => isHomogeneous_monomial _ (homogeneousMonomials_degree 2 M j)) (w ∘ sel)
          (fun i => hwprim (sel i)) (fun i => hwz (sel i))
        refine ⟨e, ?_, hme ▸ hdiv⟩
        rw [div_div]
        exact (sub_le_sub_right (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (projectivePlaneTotalMultiplicity_le model hmhom hd hred hcut) (by norm_num))) _).trans he')
      (by simp)
    rw [sum_empty, add_zero] at hlower
    have hch := mul_le_mul_of_nonneg_left hcharge (show 0 ≤ (s : ℝ) ^ 2 / 2 by positivity)
    dsimp only [heightDeterminantError, degreeFourDeterminantError] at hlower ⊢
    linarith
  have hL1 : 1 ≤ |((MonomialOrder.lex.leadingCoeff model : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hm0)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by positivity
  have hB0 : 0 < B := by linarith
  let Q := B ^ (2 / (d : ℝ))
  let E := 2 * Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 23) * Real.exp 14
  let A := 34 + 8 * Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 20)
  have hQ : 1 ≤ Q := Real.one_le_rpow hB (by positivity)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have ht_pos : (t : ℝ) ≤ max
      ((d : ℝ) * scaledPlaneAuxiliaryDegreeBound d projectivePlaneDeterminantConstant R 1)
      (A * (d : ℝ) ^ 4) := by
    by_cases hsmall : Real.log H ≤ 4 * d * Real.log R
    · have hlogH := Real.log_nonneg hH
      obtain ⟨M, hdM, hML, hth, hM⟩ := auxiliary_integer_degree_selection d (Real.log_nonneg hR)
        (show 0 ≤ 2 * Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 23) *
          (d : ℝ) ^ 3 * (1 + Real.log H / (d : ℝ) ^ 2) * R ^ (2 / (d : ℝ)) /
            |((MonomialOrder.lex.leadingCoeff model : ℤ) : ℝ)| ^ (1 / (d : ℝ) ^ 2) by
          have : 0 ≤ R := by linarith
          positivity)
      have hex : ∃ q, IsPointAuxiliary model q M w := by_contra fun hnone => by
        obtain ⟨s, hr, hcm⟩ := hcomp hdM (dvd_of_not_exists_isPointAuxiliary hnone)
        exact (not_lt_of_ge (plane_degree_bound_of_log_bound hdpos (by omega : 0 < M)
          (by linarith) (by linarith) (by positivity)
          (plane_auxiliary_log_degree_bound hdpos hdM hr hR hL1 hML (hlo.trans hsmall) hcm))) hth
      obtain ⟨q, hq⟩ := hex
      have hratio := scaled_positioned_height_ratio_le hdpos (h := 1) le_rfl (by simpa using hH)
        (by linarith : 0 < |((MonomialOrder.lex.leadingCoeff model : ℤ) : ℝ)|) hhi
      simp only [Real.log_one, zero_div, add_zero, Real.one_rpow, div_one] at hratio
      have hterm := mul_le_mul_of_nonneg_left hratio
        (show 0 ≤ 2 * Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 23) * (d : ℝ) ^ 3 * R ^ (2 / (d : ℝ)) by positivity)
      have hMb : (M : ℝ) ≤ scaledPlaneAuxiliaryDegreeBound d projectivePlaneDeterminantConstant R 1 := by
        unfold scaledPlaneAuxiliaryDegreeBound
        simp only [Real.log_one, zero_div, add_zero, mul_one, Real.one_rpow, div_one]
        ring_nf at hterm hM ⊢; linarith only [hM, hterm]
      exact ((hbezout hq).trans (mul_le_mul_of_nonneg_left hMb (by positivity))).trans (le_max_left _ _)
    · obtain ⟨M, hMlarge, _, hth, hM⟩ := auxiliary_integer_degree_selection (32 * d) le_rfl
        (show 0 ≤ 8 * Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 6 + 14) * (d : ℝ) ^ 3 by positivity)
      have hex : ∃ q, IsPointAuxiliary model q M w := by_contra fun hnone => by
        obtain ⟨s, hr, hcm⟩ := hcomp (by omega) (dvd_of_not_exists_isPointAuxiliary hnone)
        exact (not_lt_of_ge (plane_large_degree_bound_of_log_bound hdpos (by omega : 0 < M)
          (plane_auxiliary_large_height_log_bound hdpos hMlarge hr hR hL1 hH (by norm_num : (0 : ℝ) ≤ 14)
            (le_of_not_ge hsmall) hhi hcm))) hth
      obtain ⟨q, hq⟩ := hex
      have hMb : (M : ℝ) ≤ A * (d : ℝ) ^ 3 := by
        dsimp only [A]; push_cast at hM
        rw [show heightDeterminantError projectivePlaneDeterminantConstant + 6 + 14 =
          heightDeterminantError projectivePlaneDeterminantConstant + 20 by ring] at hM
        nlinarith [sq_nonneg ((d : ℝ) - 1)]
      have ht := (hbezout hq).trans (mul_le_mul_of_nonneg_left hMb (by positivity))
      exact (ht.trans_eq (by ring)).trans (le_max_right _ _)
  refine ht_pos.trans ?_
  have hlogplus : Real.log ((d : ℝ) + 1) ≤ d := Real.log_add_one_le_self d.cast_nonneg
  have hlogR : Real.log R ≤ d + Real.log B := by dsimp [R]; rw [Real.log_mul (by positivity) hB0.ne']; linarith
  have hlogB : Real.log B ≤ (d : ℝ) / 2 * Q := by
    convert Real.log_le_rpow_div hB0.le (show (0 : ℝ) < 2 / d by positivity) using 1; dsimp [Q]; field_simp
  have hpower : R ^ (2 / (d : ℝ)) ≤ Real.exp 2 * Q := by
    dsimp only [R]; rw [Real.mul_rpow (by positivity) hB0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr (by rw [← mul_div_assoc]; exact (div_le_iff₀ hd0).mpr (by linarith))
  have hd3Q : (d : ℝ) * Q ≤ (d : ℝ) ^ 3 * Q := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((d : ℝ) - 1)]) (by positivity)
  have hrest : (d : ℝ) + Real.log R + 2 ≤ 5 * (d : ℝ) ^ 3 * Q := by nlinarith
  have hterm := mul_le_mul_of_nonneg_left hpower (show 0 ≤ E * (d : ℝ) ^ 3 by positivity)
  have hdeg : scaledPlaneAuxiliaryDegreeBound d projectivePlaneDeterminantConstant R 1 ≤ (5 + E * Real.exp 2) * (d : ℝ) ^ 3 * Q := by
    unfold scaledPlaneAuxiliaryDegreeBound
    simp only [Real.log_one, zero_div, add_zero, mul_one, Real.one_rpow, div_one]
    dsimp only [E] at hterm ⊢; nlinarith only [hrest, hterm]
  have hsmall := mul_le_mul_of_nonneg_left hdeg hd0.le
  have hlarge := mul_le_mul_of_nonneg_left hQ (show 0 ≤ A * (d : ℝ) ^ 4 by positivity)
  refine max_le ?_ ?_
  · dsimp only [projectivePlaneAbsoluteConstant]; dsimp only [E, Q] at hsmall
    nlinarith only [hsmall, mul_nonneg hA (mul_nonneg (pow_nonneg hd0.le 4) (show 0 ≤ Q by positivity))]
  · dsimp only [projectivePlaneAbsoluteConstant]; dsimp only [A, Q] at hlarge
    have hpos : 0 ≤ (5 + E * Real.exp 2) * (d : ℝ) ^ 4 * Q := by positivity
    dsimp only [E, Q] at hpos; nlinarith only [hlarge, hpos]

end
end CCDN
