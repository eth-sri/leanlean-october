module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Occupation.VariationLeRemainderAddOfCancellation
public import HypoellipticAleksandrov.Holder.ExistsParabolicCutoff
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Holder.NearFull
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.OpenPos
public import HypoellipticAleksandrov.Holder.IsSmoothNearSlices
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Basic
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal MatrixOrder Topology Convolution BigOperators Pointwise ContDiff Matrix.Norms.Elementwise

namespace KineticAleksandrovChallenge

theorem exists_parabolic_growing (d : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ {A : CoefficientField d} {Q : Set (TimeVelocity d)} {u : TimeVelocity d → ℝ}, IsParabolicSolution lam Lam A Q u →
      (∀ z ∈ Q, 0 ≤ u z) → IsGrowing (fun t _ v => A t v) (cylinderOver Q) η (liftTV u) := by
  obtain ⟨C, hC, habp⟩ := parabolic_abp d hlam
  obtain ⟨f, M, hf, hM, hf1, hf0, hfc, hfM⟩ := exists_parabolic_cutoff d
  set S : Set (TimeVelocity d) := krylovCylinder 0 1 0 with hS
  set K : Set (TimeVelocity d) := krylovClosedCylinder 0 1 0 with hK
  have hSo : IsOpen S := isOpen_krylovCylinder _ _ _
  have hSK : S ⊆ K := Set.prod_mono (by rw [zero_sub]; exact Ioo_subset_Icc_self) (euclideanBall_subset_euclideanClosedBall _ _)
  have hSf : volume S ≠ ⊤ := ne_top_of_le_ne_top (isCompact_Icc.prod
    (isCompact_euclideanClosedBall _ zero_le_one)).measure_ne_top (measure_mono hSK)
  set V := (volume S).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hL : 0 < Lam := hlam.trans_le hLam
  set D := C * (M * (1 + Lam)) with hD
  have hD0 : 0 ≤ D := by positivity
  set r := 1 / (4 * (D + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hDr : D * r ≤ 1 / 4 := by rw [hr, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨η, hη, hη1, hηV⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η * V ≤ r ^ (d + 1) := by
    refine ⟨min (1 / 2) (r ^ (d + 1) / (V + 1)), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    refine (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) hV (by positivity)).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨η, hη, hη1, fun {A Q u} h hu0 => ⟨h.isComparable hlam, fun P₀ R ell hR hell hQ hden P hP => ?_⟩⟩
  obtain ⟨Z, hZ, rfl⟩ := hP
  set G := parabolicAffine P₀.time P₀.velocity R with hG
  set W : TimeVelocity d → ℝ := u ∘ G with hWdef
  obtain ⟨hW, hWd⟩ := scalarC12On_affine_pullback u h.reg P₀.time P₀.velocity
  have hKQ : K ⊆ G ⁻¹' Q := fun z hz => by
    have h1 := mem_closure_unitCylinder_of_bounds (⟨z.1, 0, z.2⟩ : KineticPoint d) (by simpa using hz.1.1) hz.1.2
      (by simp [vecEuclideanNorm, vecNormSq, vecDot])
      (by simpa using (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).1 hz.2)
    refine hQ (?_ : kineticAffine P₀ R ⟨z.1, 0, z.2⟩ ∈ _)
    rw [← kineticAffine_image_unitCylinder P₀ hR]
    exact image_closure_subset_closure_image (continuous_kineticAffine P₀ R) (mem_image_of_mem _ h1)
  have hSQ := hSK.trans hKQ
  have hE : MeasurableSet (S ∩ {z | W z < ell}) :=
    ((hW.1.mono hSQ).isOpen_inter_preimage hSo isOpen_Iio).measurableSet
  -- the density hypothesis bounds the sublevel set in the unit cylinder
  have hcyl : backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 = {P | (P.time, P.velocity) ∈ S ∧ P.position ∈ euclideanBall 0 1} := by
    ext P
    simp only [backwardCylinder, hS, krylovCylinder, relativePosition, mem_ofPred_eq, mem_prod, mem_Ioo]
    norm_num
    tauto
  have hle : (volume (S ∩ {z | W z < ell})).toReal ≤ r ^ (d + 1) := by
    refine le_trans ?_ hηV
    have hb := volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
    have hsplit := measure_inter_add_sdiff (μ := volume) S hE
    have e1 : {P | ell ≤ liftTV u P} ∩ backwardCylinder P₀ R =
        kineticAffine P₀ R '' {P | (P.time, P.velocity) ∈ S \ (S ∩ {z | W z < ell}) ∧ P.position ∈ euclideanBall 0 1} := by
      rw [← kineticAffine_image_unitCylinder P₀ hR, hcyl, inter_comm, ← image_inter_preimage]
      congr 1
      ext P
      simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, mem_preimage, not_and, not_lt]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun _ => h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3 h1⟩⟩
    rw [e1, ← kineticAffine_image_unitCylinder P₀ hR, hcyl, volume_affine_image_toReal P₀ hR,
      volume_affine_image_toReal P₀ hR, volume_timeVelocity_prod _ _ hSo.measurableSet (measurableSet_euclideanBall _ _),
      volume_timeVelocity_prod _ _ (hSo.measurableSet.diff hE) (measurableSet_euclideanBall _ _), ENNReal.toReal_mul,
      ENNReal.toReal_mul, mul_left_comm] at hden
    have h1 := le_of_mul_le_mul_left hden (by positivity)
    rw [← mul_assoc] at h1
    have h2 := le_of_mul_le_mul_right h1 hb
    have h3 := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top hSf (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hSf (measure_mono sdiff_subset)), ← inter_assoc, inter_self] at h3
    change _ + _ = V at h3
    change (1 - η) * V ≤ _ at h2
    linarith
  have hc0 : 0 ≤ ell * (M * (1 + Lam)) := by positivity
  have hnorm : parabolicLpNormOn d ((S ∩ {z | W z < ell}).indicator fun _ => ell * (M * (1 + Lam))) S ≤ ell * (M * (1 + Lam)) * r := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (eLpNorm_indicator_const_le _ _ hE.nullMeasurableSet).trans ?_
    rw [Real.enorm_of_nonneg hc0, ENNReal.ofReal_mul hc0]
    gcongr
    have hd : (parabolicExponent d).toReal = ((d + 1 : ℕ) : ℝ) := by
      rw [← ENNReal.toReal_natCast]; simp [parabolicExponent]
    rw [hd, one_div, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hSf ((Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_left))),
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow ENNReal.toReal_nonneg ((ENNReal.toReal_mono
      (ne_top_of_le_ne_top hSf (measure_mono inter_subset_left)) (Measure.restrict_apply_le _ _)).trans hle) (by positivity)).trans_eq
        (Real.pow_rpow_inv_natCast hr0.le d.succ_ne_zero))
  let F : TimeVelocity d → ℝ := fun z => (ell * f z + 0) - W z
  have hf12 := (isScalarC12On_of_contDiffOn isOpen_univ hf.contDiffOn).mono (subset_univ (G ⁻¹' Q))
  have hf12' := hf12.const_mul_add_const ell 0
  have hF : IsScalarC12On F (G ⁻¹' Q) := isScalarC12On_sub hf12' hW
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ : (-(1 / 4 : ℝ) < Z.time ∧ Z.time < -(1 / 8 : ℝ) ∧ Z.position ∈ euclideanBall 0 ((8 : ℝ)⁻¹ ^ 3) ∧
    Z.velocity ∈ euclideanBall 0 (1 / 8)) ∧ f (Z.time, Z.velocity) = 1 := ⟨hZ, hfc Z hZ⟩
  have key := habp (t₀ := 0) (v₀ := 0) (h := 1) (a := coefficientAt A ∘ G) (u := F)
    (f := (S ∩ {z | W z < ell}).indicator fun _ => ell * (M * (1 + Lam)))
    (h.cont.comp (by unfold G parabolicAffine; fun_prop) hKQ) (fun z _ => h.lower _)
    (memLp_indicator_const _ hE _ (.inr (ne_top_of_le_ne_top hSf ((Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_left)))))
    (IsScalarC12On.mono hF hSQ) (hF.1.mono hKQ) ((ae_restrict_iff' hSo.measurableSet).2 (.of_forall fun z hz h0 => ?_)) (fun z hz => ?_)
    (Z.time, Z.velocity) ⟨⟨by linarith, by linarith⟩, euclideanBall_mono (by norm_num) (by norm_num) h4⟩
  · have h6 : F (Z.time, Z.velocity) ≤ ell / 4 := key.trans <| (mul_le_mul_of_nonneg_left hnorm hC).trans (by
      calc C * (ell * (M * (1 + Lam)) * r) = ell * (D * r) := by rw [hD]; ring
        _ ≤ ell * (1 / 4) := mul_le_mul_of_nonneg_left hDr hell
        _ = ell / 4 := by ring)
    simp only [F, h5] at h6
    change _ ≤ W (Z.time, Z.velocity)
    linarith
  · have hzQ := hSQ hz
    have hWz : W z < ell := by
      have := mul_le_mul_of_nonneg_left (hf1 z) hell
      simp only [F] at h0
      linarith
    rw [indicator_of_mem (show z ∈ S ∩ {z | W z < ell} from ⟨hz, hWz⟩)]
    have e1 : scalarTimeDerivative F z = ell * scalarTimeDerivative f z - R ^ 2 * scalarTimeDerivative u (G z) := by
      rw [← (hWd z hzQ).1, ← scalarTimeDerivative_const_mul_add_const ell 0 f z]
      exact scalarTimeDerivative_sub hf12' hW hzQ
    have e2 : scalarSpatialHessian F z = ell • scalarSpatialHessian f z + (-R ^ 2) • scalarSpatialHessian u (G z) := by
      rw [neg_smul, ← (hWd z hzQ).2, ← scalarSpatialHessian_const_mul_add_const ell 0 f z, ← sub_eq_add_neg]
      exact scalarSpatialHessian_sub hf12' hW hzQ
    have e3 := h.eq _ hzQ
    rw [e1, e2, matrixContraction_add_right, matrixContraction_smul_right, matrixContraction_smul_right, e3]
    simp only [Function.comp]
    have e4 : |matrixContraction (coefficientAt A (G z)) (scalarSpatialHessian f z)| ≤ Lam * ∑ i, ∑ j, |scalarSpatialHessian f z i j| := by
      simp only [matrixContraction, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_apply_le_of_loewner hlam (h.lower _) (h.upper _) i j) (abs_nonneg _)
    have e5 := hfM z (hSK hz)
    have e6 : 0 ≤ ∑ i, ∑ j, |scalarSpatialHessian f z i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have e7 : scalarTimeDerivative f z - matrixContraction (coefficientAt A (G z)) (scalarSpatialHessian f z) ≤ M * (1 + Lam) := by
      nlinarith [le_abs_self (scalarTimeDerivative f z), abs_nonneg (scalarTimeDerivative f z), (abs_le.1 e4).1]
    nlinarith
  · have h6 := hu0 _ (hKQ (?_ : z ∈ K))
    · simp only [F, hf0 z hz]
      change _ - u (G z) ≤ 0
      linarith
    · rcases hz with hz | hz
      · refine ⟨?_, hz.2⟩
        have := hz.1
        simp only [mem_singleton_iff] at this
        rw [this]; norm_num
      · exact ⟨hz.1, le_of_eq hz.2⟩

/-- Growth dichotomy: a nonnegative solution almost maximal at the top centre of a cylinder is
bounded below just before it. -/
theorem exists_growth_dichotomy {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) : ∃ θ κ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < κ ∧ κ ≤ 1 ∧
      ∀ {A : CoefficientField d} {Q : Set (TimeVelocity d)} {w : TimeVelocity d → ℝ}, IsParabolicSolution lam Lam A Q w →
      (∀ z ∈ Q, 0 ≤ w z) → ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R → closure (backwardCylinder P₀ R) ⊆ cylinderOver Q →
      0 < liftTV w P₀ → (∀ P ∈ closure (backwardCylinder P₀ R), liftTV w P ≤ (1 + κ / 2) * liftTV w P₀) →
      ∀ P ∈ backwardCylinder P₀ (θ * R), κ / 2 * liftTV w P₀ ≤ liftTV w P := by
  obtain ⟨η, hη, hη1, hgrow⟩ := exists_parabolic_growing d hlam hLam
  obtain ⟨θ, hθ, hθ1, S, r, hr, hS, hg⟩ := kinetic_growth_lemma_aux d hd lam Lam η hlam hLam hη hη1
  obtain ⟨k, hk, hk'⟩ := hg (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨κ, hκ, hκ1, hκk⟩ : ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ k := ⟨min k 1, lt_min hk one_pos, min_le_right _ _, min_le_left _ _⟩
  refine ⟨θ, κ, hθ, hθ1, hκ, hκ1, fun {A Q w} hsol hw0 P₀ R hR hQ hm hle P hP => ?_⟩
  set u := liftTV w with hu
  have hO : IsOpen (cylinderOver Q) := hsol.isOpen.preimage (continuous_time.prodMk continuous_velocity)
  have hA := hsol.ell
  set m := u P₀
  set b := (1 + κ / 2) * m
  have hb : 0 < b / 2 := by positivity
  have hmb : m ≤ b := by simp only [b]; nlinarith [mul_pos hκ hm]
  set E₀ := kineticAffine P₀ R '' backwardCylinder S r
  have hE : E₀ ⊆ backwardCylinder P₀ R := by
    rw [← kineticAffine_image_unitCylinder P₀ hR]; exact image_mono (subset_closure.trans hS)
  have hfin : volume E₀ ≠ ⊤ := ne_top_of_le_ne_top (volume_backwardCylinder_lt_top P₀ hR).ne (measure_mono hE)
  have hcover : (volume E₀).toReal ≤ (volume ({P | u P ≤ b / 2} ∩ E₀)).toReal + (volume ({P | b / 2 ≤ u P} ∩ E₀)).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right))]
    refine ENNReal.toReal_mono (by simp [ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)]) ?_
    refine (measure_mono fun Z hZ => ?_).trans (measure_union_le _ _)
    exact (le_total (u Z) (b / 2)).imp (fun h => ⟨h, hZ⟩) fun h => ⟨h, hZ⟩
  by_cases hhalf : 1 / 2 * (volume E₀).toReal ≤ (volume ({P | b / 2 ≤ u P} ∩ E₀)).toReal
  · have hn z (hz : z ∈ Q) : 0 ≤ (b / 2)⁻¹ * w z + 0 := by have := hw0 z hz; positivity
    have h := hk' _ hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 P₀ R hR _ hO hQ (fun P => (b / 2)⁻¹ * u P + 0)
      (fun P hP => hn _ hP) (hgrow (hsol.affine _ 0) hn)
      (hhalf.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right))
        (measure_mono fun Z hZ => ⟨by
          have h1 : b / 2 ≤ u Z := hZ.1
          show 1 ≤ (b / 2)⁻¹ * u Z + 0
          rw [add_zero, inv_mul_eq_div, le_div_iff₀ hb, one_mul]; exact h1, hZ.2⟩))) P hP
    rw [add_zero, inv_mul_eq_div, le_div_iff₀ hb] at h
    nlinarith
  · exfalso
    have hhalf' : 1 / 2 * (volume E₀).toReal ≤ (volume ({P | u P ≤ b / 2} ∩ E₀)).toReal := by linarith
    have key : ∀ ε > 0, m ≤ b - κ * (b / 2) + ε := by
      intro ε hε
      have hU : IsOpen (Q ∩ {z | w z < b + ε}) := hsol.reg.1.isOpen_inter_preimage hsol.isOpen isOpen_Iio
      have hn : ∀ z ∈ Q ∩ {z | w z < b + ε}, 0 ≤ -(b / 2)⁻¹ * w z + (b + ε) / (b / 2) := fun z hz => by
        have h1 : w z < b + ε := hz.2
        rw [neg_mul, ← mul_neg, inv_mul_eq_div, ← add_div]; exact div_nonneg (by linarith) hb.le
      have h := hk' _ hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 P₀ R hR (cylinderOver (Q ∩ {z | w z < b + ε}))
        (hU.preimage (continuous_time.prodMk continuous_velocity))
        (fun Z hZ => ⟨hQ hZ, (hle Z hZ).trans_lt (by linarith)⟩)
        (fun Z => -(b / 2)⁻¹ * u Z + (b + ε) / (b / 2)) (fun Z hZ => hn _ hZ)
        (hgrow ((hsol.mono hU inter_subset_left).affine _ _) hn)
        (hhalf'.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right))
          (measure_mono fun Z hZ => ⟨by
            have h1 : u Z ≤ b / 2 := hZ.1
            show 1 ≤ -(b / 2)⁻¹ * u Z + (b + ε) / (b / 2)
            rw [neg_mul, ← mul_neg, inv_mul_eq_div, ← add_div, le_div_iff₀ hb]; linarith, hZ.2⟩)))
      have hcl : P₀ ∈ closure (backwardCylinder P₀ (θ * R)) :=
        top_mem_closure_cylinder P₀ (by positivity) (center_mem_euclideanBall _ (by positivity))
      refine ContinuousWithinAt.closure_le (f := u) hcl ?_ continuousWithinAt_const fun Z hZ => ?_
      · exact ((isKineticC112On_liftTV hsol.reg).1 P₀ (hQ (top_mem_closure_cylinder P₀ hR (center_mem_euclideanBall _ hR)))).mono
          ((backwardCylinder_radius_mono P₀ (by positivity) (by nlinarith)).trans (subset_closure.trans hQ))
      · have h1 := h Z hZ
        rw [neg_mul, ← mul_neg, inv_mul_eq_div, ← add_div, le_div_iff₀ hb] at h1
        nlinarith
    have h1 := le_of_forall_pos_le_add key
    have h2 : b - κ * (b / 2) = m - κ * κ * m / 4 := by simp only [b]; ring
    linarith [mul_pos (mul_pos hκ hκ) hm]

/-- Doubling iteration of propagation: positivity on a small cylinder spreads to a fixed scale
with a power loss. -/
theorem parabolic_spreading {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ u : TimeVelocity d → ℝ, (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec d) 1, 0 ≤ u z) →
      IsComparable A (cylinderOver (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec d) 1)) (liftTV u) →
      ∀ (t₀ ρ ℓ : ℝ) (v₀ : Vec d), 1 / 8 ≤ t₀ → t₀ ≤ 1 / 2 → vecEuclideanNorm v₀ ≤ 3 / 4 → 0 < ρ → 0 ≤ ℓ →
      (∀ s ∈ Icc (t₀ - ρ ^ 2) t₀, ∀ v, vecEuclideanNorm (v - v₀) ≤ ρ → ℓ ≤ u (s, v)) →
      ∀ k : ℕ, 2 ^ k * ρ ≤ 1 / 8 → ∀ s ∈ Icc (t₀ + 5 / 3 * (4 ^ k - 1) * ρ ^ 2 - (2 ^ k * ρ) ^ 2)
          (t₀ + 5 / 3 * (4 ^ k - 1) * ρ ^ 2), ∀ v, vecEuclideanNorm (v - v₀) ≤ 2 ^ k * ρ → c ^ k * ℓ ≤ u (s, v) := by
  have h5 : (0 : ℝ) < √5 := by positivity
  obtain ⟨c, hc, hc1, h⟩ := parabolic_propagation hd hlam hLam (a := 1 / 5) (cv := 1 / √5) (β := 2 / √5)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  refine ⟨c, hc, hc1, fun A hA u hu hsup t₀ ρ ℓ v₀ ht ht' hv₀ hρ hℓ hini k => ?_⟩
  induction k with
  | zero => intro _ s hs v hv; simpa using hini s (by simpa using hs) v (by simpa using hv)
  | succ k ih =>
    intro hk s hs v hv
    set r := 2 ^ k * ρ with hr
    have hr0 : 0 < r := by positivity
    have hr2 : 2 ^ (k + 1) * ρ = 2 * r := by rw [hr]; ring
    rw [hr2] at hk hv hs
    have hrs : r ^ 2 = 4 ^ k * ρ ^ 2 := by rw [hr, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    set t := t₀ + 5 / 3 * (4 ^ k - 1) * ρ ^ 2 with ht1
    have ht2 : t₀ + 5 / 3 * (4 ^ (k + 1) - 1) * ρ ^ 2 = t + 5 * r ^ 2 := by rw [hrs, ht1]; ring
    have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have ht3 : t₀ ≤ t := by
      have : 0 ≤ 5 / 3 * ((4 : ℝ) ^ k - 1) * ρ ^ 2 := by have := sub_nonneg.2 h4; positivity
      linarith
    have ht4 : t ≤ t₀ + 5 / 3 * r ^ 2 := by rw [hrs]; nlinarith [sq_nonneg ρ]
    rw [ht2] at hs
    have hsq : √(5 * r ^ 2) = √5 * r := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr0.le]
    have hst : t + (s - t) = s := by ring
    have key := h A hA _ (isOpen_Ioo.prod (isOpen_euclideanBall _ _)) u hu hsup t (5 * r ^ 2) (s - t) (c ^ k * ℓ) v₀ v
      (by positivity) (by nlinarith [hs.1]) (by linarith [hs.2]) (by positivity)
      (by rw [hsq]; refine hv.trans_eq ?_; field_simp)
      (fun s' hs' θ hθ w hw => by
        rw [hsq, show 1 / √5 * (√5 * r) = r by field_simp] at hw
        have hr16 : r ≤ 1 / 16 := by linarith
        refine ⟨⟨?_, ?_⟩, (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).2 ?_⟩
        · nlinarith [hs'.1]
        · have := hs'.2; rw [hst] at this; nlinarith [hs.2]
        · have h1 : w - 0 = (w - (v₀ + θ • (v - v₀))) + (v₀ + θ • (v - v₀)) := by module
          rw [h1]
          refine (vecEuclideanNorm_add_le _ _).trans_lt ?_
          have h2 := vecEuclideanNorm_add_le v₀ (θ • (v - v₀))
          rw [vecEuclideanNorm_smul, abs_of_nonneg hθ.1] at h2
          have h3 : θ * vecEuclideanNorm (v - v₀) ≤ 1 * (2 * r) :=
            mul_le_mul hθ.2 hv (vecEuclideanNorm_nonneg _) zero_le_one
          linarith)
      (fun s' hs' w hw => by
        rw [hsq, show 1 / √5 * (√5 * r) = r by field_simp] at hw
        exact ih (by linarith) s' ⟨by linarith [hs'.1], hs'.2⟩ w hw)
    rw [hst] at key
    rw [pow_succ']; linarith

attribute [local instance] matrixMeasurableSpace in
open scoped Classical in
/-- The scalar midpoint of the lower and upper ellipticity bounds, times the
identity matrix. -/
noncomputable def ellipticityMidpoint (d : Nat) (lam Lam : Real) : Mat d :=
  ((lam + Lam) / 2) • (1 : Mat d)

attribute [local instance] matrixMeasurableSpace in
open scoped Classical in
theorem midpoint_isSymm (d : Nat) (lam Lam : Real) :
    (ellipticityMidpoint d lam Lam).IsSymm := by
  unfold ellipticityMidpoint
  exact Matrix.isSymm_one.smul _

attribute [local instance] matrixMeasurableSpace in
open scoped Classical in
theorem vecDot_smul_self {d : Nat} (c : Real) (x : Vec d) :
    vecDot x (c • x) = c * vecNormSq x := by
  unfold vecNormSq
  unfold vecDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

open Matrix in
attribute [local instance] matrixMeasurableSpace in
theorem isHermitian_of_isSymm {d : ℕ} {A : Mat d} (hA : A.IsSymm) :
    A.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simpa using hA.apply i j

open Matrix in
attribute [local instance] matrixMeasurableSpace in
open Matrix in
attribute [local instance] matrixMeasurableSpace in
/-- A symmetric coordinate quadratic lower bound implies the corresponding Loewner bound. -/
theorem loewner_lower_of_quadraticForm {d : ℕ} {lam : ℝ} {A : Mat d}
    (hA : A.IsSymm)
    (hquad : ∀ x, lam * vecNormSq x ≤ vecDot x (A *ᵥ x)) :
    lam • (1 : Mat d) ≤ A := by
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (isHermitian_of_isSymm hA).sub (by
      apply Matrix.IsHermitian.ext
      intro i j
      by_cases hij : i = j
      · subst j
        simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji])
  · intro x
    have hquad' : lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := hquad x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul]
    simpa [sub_eq_add_neg,
      mul_comm, mul_left_comm, mul_assoc] using sub_nonneg.mpr hquad'

/-- The coefficient extends to a global one, without changing the equation. -/
theorem IsHarnackData.exists_solution {d : ℕ} {lam Lam : ℝ} {Q : Set (TimeVelocity d)} {u : TimeVelocity d → ℝ} {B : CoefficientField d} (h : IsHarnackData lam Lam B u Q) (hQ : IsOpen Q) (hLam : lam ≤ Lam) :
    ∃ A : CoefficientField d, IsParabolicSolution lam Lam A Q u := by
  obtain ⟨h1, h2, h3⟩ : IsSymmetricCoefficient
        (extendCoefficientByMidpoint B Q (ellipticityMidpoint d lam Lam)) ∧
      HasLowerEllipticity lam
        (extendCoefficientByMidpoint B Q (ellipticityMidpoint d lam Lam)) ∧
      HasUpperEllipticity Lam
        (extendCoefficientByMidpoint B Q (ellipticityMidpoint d lam Lam)) := by
    constructor
    · intro t v
      by_cases hUV : (t, v) ∈ Q
      · simpa only [extendCoefficientByMidpoint, if_pos hUV, coefficientAt,
          Function.uncurry_def] using
          h.symm (t, v) hUV
      · simpa only [extendCoefficientByMidpoint, if_neg hUV] using
          midpoint_isSymm d lam Lam
    constructor
    · intro t v
      by_cases hUV : (t, v) ∈ Q
      · simpa only [extendCoefficientByMidpoint, if_pos hUV, coefficientAt,
          Function.uncurry_def] using
          h.lower (t, v) hUV
      · simpa only [extendCoefficientByMidpoint, if_neg hUV] using
          (by
              apply loewner_lower_of_quadraticForm (midpoint_isSymm d lam Lam)
              intro x
              unfold ellipticityMidpoint
              rw [Matrix.smul_mulVec, Matrix.one_mulVec, vecDot_smul_self]
              have hx : 0 ≤ vecNormSq x := vecNormSq_nonneg x
              have hmid : lam ≤ (lam + Lam) / 2 := by linarith
              nlinarith)
    · intro t v
      by_cases hUV : (t, v) ∈ Q
      · simpa only [extendCoefficientByMidpoint, if_pos hUV, coefficientAt,
          Function.uncurry_def] using
          h.upper (t, v) hUV
      · simpa only [extendCoefficientByMidpoint, if_neg hUV] using
          (by
              rw [Matrix.le_iff]
              apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
              · exact isHermitian_of_isSymm <|
                  (Matrix.isSymm_one.smul Lam).sub (midpoint_isSymm d lam Lam)
              · intro x
                unfold ellipticityMidpoint
                rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                  Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub]
                have hx : 0 ≤ vecNormSq x := vecNormSq_nonneg x
                have hmid : (lam + Lam) / 2 ≤ Lam := by linarith
                have hcalc : 0 ≤ vecDot x (Lam • x) -
                    vecDot x (((lam + Lam) / 2) • x) := by
                  rw [vecDot_smul_self, vecDot_smul_self]
                  nlinarith
                simpa only [vecDot, dotProduct, star_trivial] using hcalc)
  have h4 : ∀ z ∈ Q, coefficientAt (extendCoefficientByMidpoint B Q (ellipticityMidpoint d lam Lam)) z = coefficientAt B z :=
    fun z hz => by simp only [coefficientAt_extendCoefficientByMidpoint, ite_eq_left hz]
  exact ⟨_, hQ, fullElliptic_of_timeVelocity (by
      classical
      change Measurable (Q.piecewise (coefficientAt B) (fun _ => ellipticityMidpoint d lam Lam))
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      have hc : ContinuousOn (fun z => coefficientAt B z i j) Q :=
        (continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn h.cont)
      have hm := hc.measurable_piecewise
        (g := fun _ => ellipticityMidpoint d lam Lam i j) continuousOn_const hQ.measurableSet
      convert hm using 1
      funext z
      by_cases hz : z ∈ Q <;> simp only [Set.piecewise, hz, ite_true, ite_false]) h1
    (.of_forall fun z => h2 _ _) (.of_forall fun z => h3 _ _), ContinuousOn.congr h.cont h4, fun z => h2 _ _, fun z => h3 _ _, h.reg,
    fun z hz => by rw [h4 z hz, h.eq z hz]⟩

set_option maxHeartbeats 1000000 in
/-- A point where `u` is almost maximal on a small cylinder controls all later values, with a power
of the size of the cylinder. -/
theorem parabolic_lower_bound {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ (m : ℕ) (κ c₀ : ℝ), 1 ≤ m ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < c₀ ∧ ∀ (B : CoefficientField d) (u : TimeVelocity d → ℝ),
      IsHarnackData lam Lam B u (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec d) 1) →
      ∀ (t₀ ρ₀ : ℝ) (v₀ : Vec d), 0 < ρ₀ → ρ₀ ^ 2 ≤ t₀ - 1 / 8 → t₀ ≤ 1 / 2 →
      ρ₀ ≤ 3 / 4 - vecEuclideanNorm v₀ → 0 < u (t₀, v₀) →
      (∀ t v, t₀ - (κ / (4 * m) * ρ₀) ^ 2 ≤ t → t ≤ t₀ → vecEuclideanNorm (v - v₀) ≤ κ / (4 * m) * ρ₀ →
        u (t, v) ≤ (1 + κ / 2) * u (t₀, v₀)) →
      ∀ t' v', 3 / 4 < t' → t' < 1 → vecEuclideanNorm v' < 1 / 2 → c₀ * (ρ₀ ^ m * u (t₀, v₀)) ≤ u (t', v') := by
  obtain ⟨θ, κ, hθ, hθ1, hκ, hκ1, hdich⟩ := exists_growth_dichotomy hd hlam hLam
  obtain ⟨c, hc, hc1, hspread⟩ := parabolic_spreading hd hlam hLam
  obtain ⟨c', hc', -, hfinal⟩ := parabolic_propagation hd hlam hLam (a := 1 / 256) (cv := 1 / 16) (β := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m, hm, hmc⟩ : ∃ m : ℕ, 1 ≤ m ∧ (1 / 2 : ℝ) ^ m ≤ c := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n + 1, by omega, (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ).trans hn.le⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε0 : 0 < κ / (4 * m) := by positivity
  have hε1 : κ / (4 * m) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨m, κ, c' * (κ / 2) * (4 * (θ * (κ / (4 * m)))) ^ m, hm, hκ, hκ1, by positivity,
    fun B u hu t₀ ρ₀ v₀ hρ0 hρ1 ht0 hρ2 hu₀ hmax t' v' ht' ht1' hv' => ?_⟩
  generalize κ / (4 * m) = ε at hε0 hε1 hmax ⊢
  have hQo : IsOpen (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec d) 1) := isOpen_Ioo.prod (isOpen_euclideanBall _ _)
  obtain ⟨A', hsol⟩ := hu.exists_solution hQo hLam
  have hcomp := hsol.isComparable hlam
  have hA := hsol.ell
  have hu0 := hu.nonneg
  generalize hu₀' : u (t₀, v₀) = u₀ at hu₀ hmax ⊢
  have hn0 := vecEuclideanNorm_nonneg v₀
  obtain ⟨R, hR⟩ : ∃ R, R = ε * ρ₀ := ⟨_, rfl⟩
  rw [← hR] at hmax
  have hR0 : 0 < R := by rw [hR]; positivity
  have hR1 : R ≤ ρ₀ / 4 := by rw [hR]; nlinarith
  let P₀ : KineticPoint d := ⟨t₀, 0, v₀⟩
  have hcl : closure (backwardCylinder P₀ R) ⊆ {P | (t₀ - R ^ 2 ≤ P.time ∧ P.time ≤ t₀) ∧
      vecEuclideanNorm (P.velocity - v₀) ≤ R} := by
    refine closure_minimal (fun P ⟨h1, h2, h3, _⟩ => ⟨⟨h1.le, h2.le⟩,
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR0).1 h3).le⟩) (IsClosed.inter (IsClosed.inter
        (isClosed_le continuous_const continuous_time) (isClosed_le continuous_time continuous_const))
        (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_velocity.sub continuous_const)) continuous_const))
  have hlow := hdich hsol hu0 P₀ R hR0
    (fun P hP => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcl hP
      have h4 := vecEuclideanNorm_add_le (P.velocity - v₀) v₀
      rw [sub_add_cancel] at h4
      exact mem_unitCylinder (by nlinarith) (by linarith) (by linarith))
    (by simpa [liftTV, P₀, hu₀'] using hu₀) (fun P hP => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcl hP
      simpa [liftTV, P₀, hu₀'] using hmax _ _ h1 h2 h3)
  replace hlow : ∀ P ∈ backwardCylinder P₀ (θ * R), κ / 2 * u₀ ≤ u (P.time, P.velocity) := by
    simpa [liftTV, P₀, hu₀'] using hlow
  have hθR : 0 < θ * R := by positivity
  have hθR1 : θ * R ≤ ρ₀ / 4 := by nlinarith
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = θ * R / 2 := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ']; positivity
  have hθρ : θ * R = 2 * ρ' := by rw [hρ']; ring
  have hρ'1 : ρ' ≤ ρ₀ / 8 := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := 1 / 8 / ρ') (y := 2)
    ((one_le_div hρ'0).2 (by linarith)) (by norm_num)
  rw [le_div_iff₀ hρ'0] at hk1
  rw [div_lt_iff₀ hρ'0, pow_succ', mul_assoc] at hk2
  rw [hθρ] at hlow hθR
  have hsp := hspread _ hA u hu0 hcomp (t₀ - 2 * ρ' ^ 2) ρ' (κ / 2 * u₀) v₀ (by nlinarith) (by nlinarith) (by linarith)
    hρ'0 (by positivity) (fun s hs v hv => hlow ⟨s, (s - t₀) • v₀, v⟩ ⟨by simp only [P₀]; nlinarith [hs.1],
      by simp only [P₀]; nlinarith [hs.2], (mem_euclideanBall_iff_vecEuclideanNorm_lt hθR).2 (by simp only [P₀]; linarith), by
        have : relativePosition P₀ ⟨s, (s - t₀) • v₀, v⟩ = 0 := by simp [relativePosition, P₀]
        rw [this]; exact center_mem_euclideanBall _ (by positivity)⟩) k hk1
  have hck : (4 * (θ * ε) * ρ₀) ^ m ≤ c ^ k := by
    have h1 : 4 * (θ * ε) * ρ₀ ≤ (1 / 2) ^ k := by
      rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
      calc 4 * (θ * ε) * ρ₀ * 2 ^ k = 8 * (2 ^ k * ρ') := by rw [hρ', hR]; ring
        _ ≤ 1 := by linarith
    calc _ ≤ ((1 / 2 : ℝ) ^ k) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = ((1 / 2 : ℝ) ^ m) ^ k := pow_right_comm _ _ _
      _ ≤ c ^ k := pow_le_pow_left₀ (by positivity) hmc k
  have h4k : (4 : ℝ) ^ k * ρ' ^ 2 = (2 ^ k * ρ') ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hρr : ρ' ≤ 2 ^ k * ρ' := le_mul_of_one_le_left hρ'0.le (one_le_pow₀ (by norm_num))
  have hT : t₀ - 2 * ρ' ^ 2 + 5 / 3 * (4 ^ k - 1) * ρ' ^ 2 = t₀ - 2 * ρ' ^ 2 + 5 / 3 * ((2 ^ k * ρ') ^ 2 - ρ' ^ 2) := by
    rw [← h4k]; ring
  rw [hT] at hsp
  generalize 2 ^ k * ρ' = r at *
  obtain ⟨T, hT'⟩ : ∃ T, T = t₀ - 2 * ρ' ^ 2 + 5 / 3 * (r ^ 2 - ρ' ^ 2) := ⟨_, rfl⟩
  rw [← hT'] at hsp
  have hT2 : 1 / 8 ≤ T := by nlinarith
  have hT3 : T ≤ 17 / 32 := by nlinarith [sq_nonneg ρ']
  have hv0' := vecEuclideanNorm_nonneg v'
  have hr2 : 1 / 256 ≤ r ^ 2 := by nlinarith
  have hfin := hfinal _ hA _ hQo u hu0 hcomp T 1 (t' - T) (c ^ k * (κ / 2 * u₀)) v₀ v' one_pos (by linarith) (by linarith)
    (by positivity) (by
      have h := vecEuclideanNorm_add_le v' (-v₀)
      rw [vecEuclideanNorm_neg, ← sub_eq_add_neg] at h
      rw [Real.sqrt_one]; linarith)
    (fun s hs β hβ v hv => by
      rw [Real.sqrt_one] at hv
      have h1 := vecEuclideanNorm_add_le (v - (v₀ + β • (v' - v₀))) ((1 - β) • v₀ + β • v')
      have h2 := vecEuclideanNorm_add_le ((1 - β) • v₀) (β • v')
      rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg hβ.1, abs_of_nonneg (sub_nonneg.2 hβ.2)] at h2
      rw [show v - (v₀ + β • (v' - v₀)) + ((1 - β) • v₀ + β • v') = v by module] at h1
      have h3 := mul_le_mul_of_nonneg_left (by linarith : vecEuclideanNorm v₀ ≤ 3 / 4) (sub_nonneg.2 hβ.2)
      have h4 := mul_le_mul_of_nonneg_left (hv'.le.trans (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4)) hβ.1
      exact mem_unitCylinder (by linarith [hs.1]) (by linarith [hs.2]) (by linarith))
    (fun s hs v hv => hsp s ⟨by linarith [hs.1], hs.2⟩ v (by rw [Real.sqrt_one] at hv; linarith))
  rw [show T + (t' - T) = t' by ring] at hfin
  refine le_trans ?_ hfin
  calc _ = c' * (κ / 2) * u₀ * (4 * (θ * ε) * ρ₀) ^ m := by rw [mul_pow _ ρ₀]; ring
    _ ≤ c' * (κ / 2) * u₀ * c ^ k := mul_le_mul_of_nonneg_left hck (by positivity)
    _ = c' * (c ^ k * (κ / 2 * u₀)) := by ring

end KineticAleksandrovChallenge
