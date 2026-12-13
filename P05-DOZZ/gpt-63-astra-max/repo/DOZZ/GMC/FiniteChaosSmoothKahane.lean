/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped Distributions ENNReal NNReal Topology

/-! Factorization of nonnegative product integrals over finite product measures. -/

private theorem lintegral_fin_pi_prod
    {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin n → Measure α) (f : Fin n → α → ℝ≥0∞)
    (hμ : ∀ i, SigmaFinite (μ i)) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂Measure.pi μ =
      ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      let μTail : Fin n → Measure α := (μ ·.succ)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
      have hμTail (i : Fin n) := hμ i.succ
      have hfTail (i : Fin n) := hf i.succ
      have htarget : Measurable (fun x : Fin (n + 1) → α => ∏ i, f i (x i)) := by
        fun_prop
      have hform (z : α × (Fin n → α)) :
          (∏ i : Fin (n + 1), f i (e.symm z i)) =
            f 0 z.1 * ∏ i : Fin n, f i.succ (z.2 i) := by
        rw [Fin.prod_univ_succ]
        congr 1
      trans ∫⁻ x, f 0 x * (∏ i : Fin n, ∫⁻ y, f i.succ y ∂μ i.succ) ∂μ 0
      · trans ∫⁻ z : α × (Fin n → α),
          (∏ i : Fin (n + 1), f i (e.symm z i))
            ∂((μ 0).prod (Measure.pi μTail))
        · symm
          exact (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp
            htarget
        trans ∫⁻ x, ∫⁻ y,
          f 0 x * ∏ i : Fin n, f i.succ (y i) ∂Measure.pi μTail ∂μ 0
        · refine Eq.trans ?_ (lintegral_prod
            (fun z : α × (Fin n → α) => f 0 z.1 * ∏ i : Fin n, f i.succ (z.2 i))
            (Measurable.aemeasurable (by fun_prop)))
          apply lintegral_congr_ae
          exact ae_of_all _ hform
        apply lintegral_congr_ae
        exact ae_of_all _ fun x => by
          change ∫⁻ y, f 0 x * ∏ i : Fin n, f i.succ (y i)
              ∂Measure.pi μTail = _
          rw [lintegral_const_mul (f 0 x) (by fun_prop)]
          congr 1
          exact ih μTail (f ·.succ) hμTail hfTail
      rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- The integral of a product of coordinatewise nonnegative functions over a finite product
measure factors into the product of the coordinate integrals. -/
theorem lintegral_pi_prod
    {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : κ → Measure α) (f : κ → α → ℝ≥0∞)
    (hμ : ∀ i, SigmaFinite (μ i)) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : κ → α, ∏ i, f i (x i) ∂Measure.pi μ =
      ∏ i, ∫⁻ y, f i y ∂μ i := by
  classical
  let e := (Fintype.equivFin κ).symm
  have hμ' (i : Fin (Fintype.card κ)) := hμ (e i)
  have hf' (i : Fin (Fintype.card κ)) := hf (e i)
  have htarget : Measurable (fun x : κ → α => ∏ i, f i (x i)) := by fun_prop
  let pe := MeasurableEquiv.piCongrLeft (fun _ : κ => α) e
  have hprod (x : Fin (Fintype.card κ) → α) :
      (∏ i : κ, f i (pe x i)) = ∏ i : Fin (Fintype.card κ), f (e i) (x i) := by
    trans ∏ i : Fin (Fintype.card κ), f (e i) (pe x (e i))
    · symm
      exact Equiv.prod_comp e (fun i => f i (pe x i))
    apply Finset.prod_congr rfl
    intro i hi
    simp [pe, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [((measurePreserving_piCongrLeft (α := fun _ : κ => α) μ e).lintegral_comp htarget).symm]
  refine Eq.trans ?_ (Equiv.prod_comp e _)
  refine Eq.trans ?_ (lintegral_fin_pi_prod (fun i => μ (e i)) (fun i => f (e i)) hμ' hf')
  apply lintegral_congr_ae
  exact ae_of_all _ hprod

/-! A finite first moment controls all subunit positive moments on a probability space. -/

/-- For an exponent in `[0,1]`, an extended nonnegative number's power is bounded by one plus
the number. The argument covers both zero and infinity. -/
theorem ennreal_rpow_le_one_add_of_mem_unitInterval
    (x : ℝ≥0∞) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p ≤ 1 + x := by
  by_cases hx : x ≤ 1
  · exact (ENNReal.rpow_le_one hx hp0).trans (by simp)
  · trans x
    · exact le_of_le_of_eq (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hp1) (ENNReal.rpow_one x)
    exact le_add_of_nonneg_left (by norm_num)

/-! Exponential integrability for finite linear forms of a Gaussian vector. -/

/-- The exponential of a weighted sum of absolute Gaussian coordinates is integrable.
The proof dominates it by the finite sum over all sign choices of Gaussian linear exponentials. -/
theorem centeredJointlyGaussian_abs_linear_exp_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (c : ι → ℝ) :
    Integrable (fun ω => Real.exp (∑ i, c i * |Z ω i|)) P := by
  classical
  let G : (ι → Bool) → Ω → ℝ := fun s ω =>
    Real.exp (∑ i, (if s i then c i else -c i) * Z ω i)
  have hG (s : ι → Bool) : Integrable (G s) P := by
    /- Every real exponential of a finite linear form of a centered jointly Gaussian family is
integrable. -/
    have centeredJointlyGaussian_linear_exp_integrable (a : ι → ℝ) (t : ℝ) :
        Integrable (fun ω => Real.exp (t * ∑ i, a i * Z ω i)) P := by
      obtain ⟨hLmem, ⟨v, hLmap⟩⟩ := hZ.2.2 a
      let L : Ω → ℝ := fun ω => ∑ i, a i * Z ω i
      have hLmap' := hLmap
      have hExpMap := hLmap' ▸ integrable_exp_mul_gaussianReal t
      have hExp := (integrable_map_measure hExpMap.aestronglyMeasurable hLmem.aemeasurable).mp hExpMap
      assumption
    simpa [G] using centeredJointlyGaussian_linear_exp_integrable
      (fun i => if s i then c i else -c i) 1
  have hsum : Integrable (fun ω => ∑ s : ι → Bool, G s ω) P := by
    fun_prop
  have hpoint (ω : Ω) : Real.exp (∑ i, c i * |Z ω i|) ≤ ∑ s : ι → Bool, G s ω := by
    let sω : ι → Bool := fun i => decide (0 ≤ Z ω i)
    have hlinear : (∑ i, c i * |Z ω i|) =
        ∑ i, (if sω i then c i else -c i) * Z ω i := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : 0 ≤ Z ω i
      · simp [sω, h, abs_of_nonneg]
      · simp [sω, h, abs_of_neg (lt_of_not_ge h)]
    exact hlinear ▸ Finset.single_le_sum
      (f := fun s : ι → Bool => G s ω) (s := Finset.univ)
      (fun s hs => Real.exp_nonneg _) (Finset.mem_univ sω)
  have hterm (i : ι) := (continuous_abs.comp_aestronglyMeasurable
      (hZ.2.1 i).aestronglyMeasurable).const_mul (c i)
  have hf : AEStronglyMeasurable
      (fun ω => Real.exp (∑ i, c i * |Z ω i|)) P := by
    fun_prop
  have hpointNorm (ω : Ω) :
      ‖Real.exp (∑ i, c i * |Z ω i|)‖ ≤ ∑ s : ι → Bool, G s ω := by
    simpa using hpoint ω
  exact hsum.mono' hf (ae_of_all P hpointNorm)

/-- A Gaussian coordinate times an exponential of a weighted absolute-coordinate sum is
integrable. This is the uniform derivative envelope for smooth interpolation tests. -/
theorem centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (c : ι → ℝ) (i : ι) :
    Integrable (fun ω => Z ω i * Real.exp (∑ j, c j * |Z ω j|)) P := by
  have hExpMem : MemLp (fun ω => Real.exp (∑ j, c j * |Z ω j|)) 2 P := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_exp.comp_aestronglyMeasurable (by
      have hterm (j : ι) : AEStronglyMeasurable
          (fun ω => c j * |Z ω j|) P := (continuous_abs.comp_aestronglyMeasurable
          (hZ.2.1 j).aestronglyMeasurable).const_mul _
      simpa only [Finset.sum_apply] using
        (Finset.univ.aestronglyMeasurable_fun_sum (fun j hj => hterm j))))).2
    have hsq (ω : Ω) :
        Real.exp (∑ j, c j * |Z ω j|) ^ 2 =
          Real.exp (2 * ∑ j, c j * |Z ω j|) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    refine Integrable.congr ?_ (ae_of_all P fun ω => (hsq ω).symm)
    have hsum (ω : Ω) :
        (∑ j, 2 * c j * |Z ω j|) = 2 * ∑ j, c j * |Z ω j| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    exact (centeredJointlyGaussian_abs_linear_exp_integrable P Z hZ
      _).congr (ae_of_all P fun ω => congrArg Real.exp (hsum ω))
  have hZiMem : MemLp (Z · i) 2 P := by
    obtain ⟨hmem, _⟩ := hZ.2.2 (fun j => if j = i then 1 else 0)
    simpa using hmem
  have hHolder : ENNReal.HolderTriple 2 2 1 := ⟨by
    simpa using ENNReal.inv_two_add_inv_two⟩
  exact memLp_one_iff_integrable.mp (by convert hZiMem.mul hExpMem (hpqr := hHolder) using 1)

/-! Joint Gaussianity of independent finite families on their product probability space. -/

/-- Independent centered jointly Gaussian families form one centered jointly Gaussian family
when concatenated on the product probability space. -/
theorem independent_product_concat_isCenteredJointlyGaussian
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y) :
    IsCenteredJointlyGaussian (PX.prod PY)
      (fun ω (i : Sum ι ι) => match i with
        | Sum.inl j => X ω.1 j
        | Sum.inr j => Y ω.2 j) := by
  classical
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω i => match i with
    | Sum.inl j => X ω.1 j
    | Sum.inr j => Y ω.2 j
  have : IsProbabilityMeasure PX := hX.1
  have : IsProbabilityMeasure PY := hY.1
  let hfst : MeasurePreserving Prod.fst (PX.prod PY) PX := measurePreserving_fst
  let hsnd : MeasurePreserving Prod.snd (PX.prod PY) PY := measurePreserving_snd
  refine ⟨?_, ?_, ?_⟩
  · infer_instance
  · intro i
    cases i with
    | inl j =>
        have hm' : AEMeasurable (fun x : ΩX => X x j) ((PX.prod PY).map Prod.fst) := by
          simpa using hX.2.1 j
        exact hm'.comp_measurable measurable_fst
    | inr j =>
        have hm' : AEMeasurable (fun y : ΩY => Y y j) ((PX.prod PY).map Prod.snd) := by
          simpa using hY.2.1 j
        exact hm'.comp_measurable measurable_snd
  · intro a
    let cX : ι → ℝ := fun i => a (Sum.inl i)
    let cY : ι → ℝ := fun i => a (Sum.inr i)
    let fX : ΩX → ℝ := fun ω => ∑ i, cX i * X ω i
    let fY : ΩY → ℝ := fun ω => ∑ i, cY i * Y ω i
    obtain ⟨hXmem, ⟨vX, hXmap⟩⟩ := hX.2.2 cX
    obtain ⟨hYmem, ⟨vY, hYmap⟩⟩ := hY.2.2 cY
    have hXlaw : HasLaw fX (gaussianReal 0 vX) PX := ⟨hXmem.aemeasurable, hXmap⟩
    have hYlaw : HasLaw fY (gaussianReal 0 vY) PY := ⟨hYmem.aemeasurable, hYmap⟩
    have hXprod :=
      hXlaw.comp hfst.hasLaw
    have hYprod :=
      hYlaw.comp hsnd.hasLaw
    have hSumLaw : HasLaw (fun ω : ΩX × ΩY => fX ω.1 + fY ω.2)
        (gaussianReal 0 (vX + vY)) (PX.prod PY) := by
      refine ⟨?_, ?_⟩
      · exact hXprod.aemeasurable.add hYprod.aemeasurable
      · convert gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ hXmem.aemeasurable hYmem.aemeasurable) hXprod hYprod using 1; simp
    have hsum : (fun ω : ΩX × ΩY => ∑ i, a i * Z ω i) =
        fun ω => fX ω.1 + fY ω.2 := by
      funext ω
      simp [Z, cX, cY, fX, fY, Fintype.sum_sum_type]
    refine ⟨?_, ⟨vX + vY, ?_⟩⟩
    · simpa using hSumLaw.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
    · simpa using hSumLaw.map_eq

/-! Gaussian integration by parts for smooth tests with exponential-linear growth. -/

/-- A finite Gaussian integration-by-parts formula for a measurable test and its gradient with
exponential-linear growth. The envelope is integrable for every centered jointly Gaussian vector,
including singular ones. -/
theorem finite_gaussian_integration_by_parts_of_absExp_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z) (i : ι)
    (G : (ι → ℝ) → ℝ) (D : (ι → ℝ) → ι → ℝ)
    (hGmeas : Measurable G) (hDmeas : ∀ j, Measurable (D · j))
    (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j) (M : ℝ) (hM : 0 ≤ M)
    (hGbound : ∀ z, ‖G z‖ ≤ M * Real.exp (∑ j, c j * |z j|))
    (hDbound : ∀ z j, ‖D z j‖ ≤ M * Real.exp (∑ j, c j * |z j|))
    (hGdir : ∀ (x d : ι → ℝ) t,
      HasDerivAt (fun s => G (fun j => x j + s * d j))
        (∑ j, d j * D (fun j => x j + t * d j) j) t) :
    ∫ ω, Z ω i * G (Z ω) ∂P =
      ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
        ∫ ω, D (Z ω) j ∂P := by
  classical
  let var := gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)
  let shift : ι → ℝ := fun j =>
    gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i)
  let baseExp : Ω → ℝ := fun ω => Real.exp (∑ j, c j * |Z ω j|)
  let c' : ι → ℝ := fun j => c j + if j = i then 1 else 0
  let enlargedExp : Ω → ℝ := fun ω => Real.exp (∑ j, c' j * |Z ω j|)
  have hbaseExp := centeredJointlyGaussian_abs_linear_exp_integrable P Z hZ c
  have hcov_symm (j : ι) :
      gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) = shift j := by
    simp [shift, gaussianCovariance, mul_comm]
  have hshiftBound : ∀ ω t,
      ∑ j, c j * |Z ω j + t * shift j| ≤
        ∑ j, c j * |Z ω j| + |t| * ∑ j, c j * |shift j| := by
    intro ω t
    calc
      _ ≤ ∑ j, c j * (|Z ω j| + |t| * |shift j|) := by
        apply Finset.sum_le_sum
        intro j hj
        have habs : |Z ω j + t * shift j| ≤ |Z ω j| + |t| * |shift j| := by
          refine le_of_le_of_eq (abs_add_le _ _) ?_
          simp
        bound
      _ = (∑ j, c j * |Z ω j|) + |t| * ∑ j, c j * |shift j| := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hshiftExpBound (ω : Ω) (t : ℝ) :
      Real.exp (∑ j, c j * |Z ω j + t * shift j|) ≤
        Real.exp (∑ j, c j * |Z ω j|) *
          Real.exp (|t| * ∑ j, c j * |shift j|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hshiftBound ω t)
  let shiftFactor := Real.exp (∑ j, c j * |shift j|)
  have hGint : Integrable (fun ω => G (Z ω)) P := by
    apply (hbaseExp.const_mul M).mono'
    · exact hGmeas.aestronglyMeasurable.comp_aemeasurable
        (by
          apply AEMeasurable.of_eval
          intro j
          exact hZ.2.1 j)
    · filter_upwards [] with ω
      bound
  have hDint (j : ι) : Integrable (fun ω => D (Z ω) j) P := by
    apply (hbaseExp.const_mul M).mono'
    · exact (hDmeas j).aestronglyMeasurable.comp_aemeasurable (by
        apply AEMeasurable.of_eval
        intro k
        exact hZ.2.1 k)
    · filter_upwards [] with ω
      bound
  have hShiftInt : ∀ t, Integrable
      (fun ω => G (fun j => Z ω j + t * shift j)) P := by
    intro t
    let sf := Real.exp (|t| * ∑ j, c j * |shift j|)
    apply (hbaseExp.const_mul (M * sf)).mono' (hGmeas.aestronglyMeasurable.comp_aemeasurable (by
      apply AEMeasurable.of_eval
      intro j
      exact (hZ.2.1 j).add (aemeasurable_const.mul aemeasurable_const) ))
    filter_upwards [] with ω
    refine le_trans (hGbound _) ?_
    refine le_of_le_of_eq (b := M * (baseExp ω * sf)) ?_ ?_
    · bound
    ring
  have hLmeas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable
      (fun ω => Real.exp (t * Z ω i - t ^ 2 / 2 * var) * G (Z ω)) P := by
    filter_upwards [] with t
    have harg : AEStronglyMeasurable
        (fun ω => t * Z ω i - t ^ 2 / 2 * var) P := by
      exact (hZ.2.1 i).aestronglyMeasurable.const_mul t |>.sub
        (aestronglyMeasurable_const.mul_const _)
    exact (Real.continuous_exp.comp_aestronglyMeasurable harg).mul
      hGint.aestronglyMeasurable
  have hLint : Integrable
      (fun ω => Real.exp (0 * Z ω i - 0 ^ 2 / 2 * var) * G (Z ω)) P := by
    simpa using hGint.const_mul 1
  have hLDmeas : AEStronglyMeasurable
      (fun ω => (Z ω i - 0 * var) *
        Real.exp (0 * Z ω i - 0 ^ 2 / 2 * var) * G (Z ω)) P := by
    exact ((hZ.2.1 i).aestronglyMeasurable.mul hGint.aestronglyMeasurable).congr (ae_of_all P fun ω => by simp)
  have hLenv := by
    simpa [enlargedExp, c'] using
      centeredJointlyGaussian_abs_linear_exp_integrable P Z hZ c'
  have hLcoordenv := by
    simpa [enlargedExp, c'] using
      centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable P Z hZ c' i
  let tiltConst := Real.exp (|var| / 2)
  let bL : Ω → ℝ := fun ω => M * tiltConst *
    (|Z ω i| + |var|) * enlargedExp ω
  have hbL : Integrable bL P := by
    have hcoordAbs : Integrable (fun ω => |Z ω i| * enlargedExp ω) P := by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), enlargedExp] using
        hLcoordenv.norm
    have hsum := (hcoordAbs.const_mul (M * tiltConst)).add
      (hLenv.const_mul (M * tiltConst * |var|))
    convert hsum using 1; ext ω; simp [bL]; ring
  have hLbound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 1,
      ‖(Z ω i - t * var) * Real.exp (t * Z ω i - t ^ 2 / 2 * var) * G (Z ω)‖ ≤ bL ω := by
    filter_upwards [] with ω t ht
    have ht' : |t| ≤ 1 := by
      have : |t - 0| < 1 := by assumption
      simpa using (le_of_lt this)
    have harg : t * Z ω i - t ^ 2 / 2 * var ≤
        |Z ω i| + |var| / 2 := by
      have htSq : t ^ 2 ≤ 1 := by
        nlinarith [sq_abs t, sq_nonneg |t|, abs_nonneg t]
      calc
        _ ≤ |t| * |Z ω i| + t ^ 2 / 2 * |var| := by
          have hfirst : t * Z ω i ≤ |t| * |Z ω i| := by
            rw [← abs_mul _ _]
            exact le_abs_self _
          have hsecond : -(t ^ 2 / 2 * var) ≤ t ^ 2 / 2 * |var| := by
            have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
            refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (by simpa using (le_abs_self (-var))) ht2)
            ring
          nlinarith
        _ ≤ |Z ω i| + |var| / 2 := by nlinarith [abs_nonneg (Z ω i), abs_nonneg var]
    have hweight : Real.exp (t * Z ω i - t ^ 2 / 2 * var) ≤
        tiltConst * Real.exp |Z ω i| := by
      refine le_of_le_of_eq (Real.exp_le_exp.mpr harg) ?_
      rw [Real.exp_add]; ring
    have hsum : ∑ j, c' j * |Z ω j| =
        (∑ j, c j * |Z ω j|) + |Z ω i| := by
      dsimp [c']
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      conv_lhs => arg 2; equals |Z ω i| =>
        rw [Finset.sum_eq_single i]
        · simp
        · grind
        · simp
    have hexp : enlargedExp ω = baseExp ω * Real.exp |Z ω i| := by
      simp [enlargedExp, baseExp, hsum, Real.exp_add]
    have hlin : |Z ω i - t * var| ≤ |Z ω i| + |var| := by
      refine le_trans (abs_sub _ _) ?_
      simp
      nlinarith [abs_nonneg var]
    have hGbase : ‖G (Z ω)‖ ≤ M * baseExp ω := by
      bound
    calc
      _ = |Z ω i - t * var| *
          Real.exp (t * Z ω i - t ^ 2 / 2 * var) * ‖G (Z ω)‖ := by
            simp
      _ ≤ (|Z ω i| + |var|) *
          (tiltConst * Real.exp |Z ω i|) * (M * baseExp ω) := by
            gcongr
      _ = bL ω := by
            grind
  have hLdiff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 1,
      HasDerivAt
        (fun s => Real.exp (s * Z ω i - s ^ 2 / 2 * var) * G (Z ω))
        ((Z ω i - t * var) * Real.exp (t * Z ω i - t ^ 2 / 2 * var) * G (Z ω)) t := by
    filter_upwards [] with ω t ht
    have hlin : HasDerivAt (fun s => s * Z ω i - s ^ 2 / 2 * var)
        (Z ω i - t * var) t := by
      convert ((hasDerivAt_id t).const_mul (Z ω i)).sub
        (((hasDerivAt_id t).pow 2).const_mul (var / 2)) using 1
      · ext s
        simp [id_eq]
        ring_nf
      · simp [id_eq]
        ring_nf
    convert ((Real.hasDerivAt_exp (t * Z ω i - t ^ 2 / 2 * var)).comp t hlin).const_mul (G (Z ω)) using 1
    · ext s
      simp
      ring
    · ring_nf
  have hRmeas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable
      (fun ω => G (fun j => Z ω j + t * shift j)) P := by
    filter_upwards [] with t
    exact hGmeas.aestronglyMeasurable.comp_aemeasurable (by
      apply AEMeasurable.of_eval
      intro j
      exact (hZ.2.1 j).add aemeasurable_const)
  have hRderivMeas : AEStronglyMeasurable
      (fun ω => ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * D (Z ω) j) P := by
    apply Finset.univ.aestronglyMeasurable_fun_sum
    intro j hj
    exact aestronglyMeasurable_const.mul
      ((hDmeas j).aestronglyMeasurable.comp_aemeasurable (by
        apply AEMeasurable.of_eval
        intro k
        exact hZ.2.1 k))
  let shiftMass := ∑ j, c j * |shift j|
  let bR : Ω → ℝ := fun ω =>
    (∑ j, |gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j)|) *
      M * Real.exp shiftMass * baseExp ω
  have hbR : Integrable bR P := by
    fun_prop
  have hRbound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 (1 : ℝ),
      ‖∑ j, gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j) *
        D (fun j => Z ω j + t * gaussianCovariance P (fun ω' => Z ω' j)
          (fun ω' => Z ω' i)) j‖ ≤ bR ω := by
    filter_upwards [] with ω t ht
    calc
      ‖∑ j, gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j) *
          D (fun j => Z ω j + t * shift j) j‖ ≤
          ∑ j, ‖gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j) *
            D (fun j => Z ω j + t * shift j) j‖ := norm_sum_le _ _
      _ ≤ ∑ j, |gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j)| *
          (M * (baseExp ω * Real.exp shiftMass)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hD := hDbound (fun k => Z ω k + t * shift k) j
        have hshift := hshiftExpBound ω t
        have ht' : |t| ≤ 1 := by
          have ht'' : |t - 0| < 1 := by assumption
          simpa using (le_of_lt ht'')
        have hshiftMassNonneg : 0 ≤ shiftMass := by
          exact Finset.sum_nonneg fun k hk => mul_nonneg (hc k) (abs_nonneg _)
        have hfactor : Real.exp (|t| * shiftMass) ≤ Real.exp shiftMass := by
          apply Real.exp_le_exp.mpr
          refine le_of_le_of_eq (mul_le_mul_of_nonneg_right ht' hshiftMassNonneg) ?_
          ring
        have hterm : ‖D (fun k => Z ω k + t * shift k) j‖ ≤
            M * (baseExp ω * Real.exp shiftMass) := by
          refine le_trans hD ?_
          trans M * (baseExp ω * Real.exp (|t| * shiftMass))
          · gcongr
          gcongr
        simp
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hterm (abs_nonneg _)) ?_
        ring
      _ = (∑ j, |gaussianCovariance P (fun ω' => Z ω' i)
            (fun ω' => Z ω' j)|) * (M * (baseExp ω * Real.exp shiftMass)) := by
        rw [← Finset.sum_mul]
      _ = bR ω := by
        ring
  exact finite_gaussian_integration_by_parts P Z hZ i G hGmeas D
    (fun j => hDint j) hShiftInt 1 (by norm_num)
    hLmeas hLint hLDmeas bL hbL hLbound hLdiff
    hRmeas hRderivMeas bR hbR hRbound (by
      filter_upwards [] with ω t ht
      have h := hGdir (fun j => Z ω j) shift t
      simpa [shift, hcov_symm] using h)

/-! Gaussian integration by parts for a Wick weight times the derivative of a scalar chaos test. -/

/-- The field derivative of one Wick weight times a scalar test derivative. -/
def finiteChaosVectorTestScore
    {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ : ℝ) (F' : ℝ → ℝ)
    (x : ι → ℝ) (i : ι) : ℝ :=
  finiteChaosVectorWeight a v γ x i * F' (finiteChaosVectorMass a v γ x)

/-- The coordinate derivative of `finiteChaosVectorTestScore`. -/
def finiteChaosVectorTestScoreDerivative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ : ℝ) (F' F'' : ℝ → ℝ)
    (x : ι → ℝ) (i j : ι) : ℝ :=
  γ * (if i = j then
      finiteChaosVectorWeight a v γ x i * F' (finiteChaosVectorMass a v γ x) else 0) +
    γ * finiteChaosVectorWeight a v γ x i * finiteChaosVectorWeight a v γ x j *
      F'' (finiteChaosVectorMass a v γ x)

/-! Exponential growth envelopes for smooth finite-chaos scores. -/

/-- Every Wick weight in a finite family has a common absolute-exponential envelope. -/
theorem finiteChaosVectorWeight_absExp_bound
    {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z i,
      ‖finiteChaosVectorWeight a v γ z i‖ ≤
        B * Real.exp (|γ| * ∑ j, |z j|) := by
  classical
  let b : ι → ℝ := fun i => |a i| * Real.exp |γ ^ 2 / 2 * v i|
  let B := 1 + ∑ i, b i
  have hb (i : ι) : 0 ≤ b i := by
    positivity
  have hbi (i : ι) : b i ≤ B := by
    have hle := Finset.single_le_sum (fun j hj => hb j) (Finset.mem_univ i)
    linarith
  refine ⟨B, ?_, ?_⟩
  · positivity
  intro z i
  rw [finiteChaosVectorWeight, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have harg : γ * z i - γ ^ 2 / 2 * v i ≤
      |γ| * ∑ j, |z j| + |γ ^ 2 / 2 * v i| := by
    have hlin : γ * z i ≤ |γ| * |z i| := by
      rw [← abs_mul _ _]
      exact le_abs_self _
    have hcoord' :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum
        
        (fun j hj => abs_nonneg (z j)) (Finset.mem_univ i)) (abs_nonneg γ)
    have hconst : -(γ ^ 2 / 2 * v i) ≤ |γ ^ 2 / 2 * v i| := neg_le_abs _
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (abs_nonneg _)) ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hbi i) (Real.exp_nonneg _))
  simp only [b, Real.exp_add]
  ring

/-- Bounded first and second derivatives give an exponential-linear envelope for the score used
in the Gaussian integration-by-parts formula. -/
theorem finiteChaosVectorTestScore_exp_growth_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (F' F'' : ℝ → ℝ)
    (hF' : ∀ x, ‖F' x‖ ≤ B₁) (hF'' : ∀ x, ‖F'' x‖ ≤ B₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z i j,
      ‖finiteChaosVectorTestScore a v γ F' z i‖ ≤
          M * Real.exp (2 * (|γ| * ∑ k, |z k|)) ∧
      ‖finiteChaosVectorTestScoreDerivative a v γ F' F'' z i j‖ ≤
          M * Real.exp (2 * (|γ| * ∑ k, |z k|)) := by
  classical
  obtain ⟨B, hB, hWeight⟩ := finiteChaosVectorWeight_absExp_bound a v γ
  let u : (ι → ℝ) → ℝ := fun z => |γ| * ∑ k, |z k|
  let E : (ι → ℝ) → ℝ := fun z => Real.exp (2 * u z)
  let M := B * B₁ + |γ| * (B * B₁ + B ^ 2 * B₂)
  have hu (z : ι → ℝ) : 0 ≤ u z :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k hk => abs_nonneg _)
  have hExp (z : ι → ℝ) : Real.exp (u z) ≤ E z := by
    apply Real.exp_le_exp.mpr
    linarith [hu z]
  have hExpSq (z : ι → ℝ) :
      Real.exp (u z) * Real.exp (u z) = E z := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨M, ?_, ?_⟩
  · positivity
  · intro z i j
    constructor
    · rw [finiteChaosVectorTestScore]
      have hw := hWeight z i
      trans ‖finiteChaosVectorWeight a v γ z i‖ * B₁
      · rw [norm_mul]
        bound
      trans B * Real.exp (u z) * B₁
      · gcongr
      trans B * B₁ * E z
      · calc
          _ = (B * B₁) * Real.exp (u z) := by ring
          _ ≤ (B * B₁) * E z :=
            mul_le_mul_of_nonneg_left (hExp z) (mul_nonneg hB hB₁)
      bound
    · rw [finiteChaosVectorTestScoreDerivative]
      have hw₂ := hWeight z j
      have hdiag : ‖if i = j then
          finiteChaosVectorWeight a v γ z i * F' (finiteChaosVectorMass a v γ z)
          else 0‖ ≤ B * B₁ * E z := by
        by_cases hij : i = j
        · rw [ite_eq_left hij, norm_mul _ _]
          refine le_trans (mul_le_mul_of_nonneg_left (hF' _) (norm_nonneg _)) ?_
          refine le_trans (mul_le_mul_of_nonneg_right (hWeight z i) hB₁) ?_
          calc
            _ = (B * B₁) * Real.exp (u z) := by ring
            _ ≤ (B * B₁) * E z :=
              mul_le_mul_of_nonneg_left (hExp z) (mul_nonneg hB hB₁)
        · simp [ite_eq_right hij, norm_zero]
          positivity
      have hprod :
          ‖finiteChaosVectorWeight a v γ z i *
            finiteChaosVectorWeight a v γ z j *
            F'' (finiteChaosVectorMass a v γ z)‖ ≤ B ^ 2 * B₂ * E z := by
        simp
        refine le_of_le_of_eq (b := (B * Real.exp (u z)) * (B * Real.exp (u z)) * B₂) ?_ ?_
        · bound
        calc
          _ = B ^ 2 * B₂ * (Real.exp (u z) * Real.exp (u z)) := by ring
          _ = B ^ 2 * B₂ * E z := by rw [hExpSq]
      have hsum :
          ‖γ * (if i = j then
              finiteChaosVectorWeight a v γ z i * F' (finiteChaosVectorMass a v γ z)
              else 0) +
            γ * finiteChaosVectorWeight a v γ z i *
              finiteChaosVectorWeight a v γ z j *
                F'' (finiteChaosVectorMass a v γ z)‖ ≤
          |γ| * (B * B₁ + B ^ 2 * B₂) * E z := by
        have hnormProd :
            ‖γ * finiteChaosVectorWeight a v γ z i *
              finiteChaosVectorWeight a v γ z j *
              F'' (finiteChaosVectorMass a v γ z)‖ =
            |γ| * ‖finiteChaosVectorWeight a v γ z i *
              finiteChaosVectorWeight a v γ z j *
              F'' (finiteChaosVectorMass a v γ z)‖ := by
          simp
          ring
        refine le_trans (norm_add_le _ _) ?_
        conv_lhs => lhs; rw [norm_mul, Real.norm_eq_abs]
        rw [hnormProd]
        refine le_of_le_of_eq (b := |γ| * (B * B₁ * E z) + |γ| * (B ^ 2 * B₂ * E z)) ?_ ?_
        · gcongr
        ring
      refine le_of_eq_of_le rfl ?_
      refine le_trans hsum ?_
      bound

/-! Smooth-test scores on the independent Gaussian Kahane interpolation path. -/

/-- The interpolated field as a linear function of the two concatenated Gaussian blocks. -/
def kahaneSumVectorField {ι : Type*}
    (t : ℝ) (z : Sum ι ι → ℝ) : ι → ℝ := fun i =>
  Real.sqrt t * z (Sum.inl i) + Real.sqrt (1 - t) * z (Sum.inr i)

/-- The score of one Wick weight times `F'` of the interpolated chaos mass. -/
def kahaneSumVectorScore {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ t : ℝ) (F' : ℝ → ℝ)
    (z : Sum ι ι → ℝ) (i : ι) : ℝ :=
  finiteChaosVectorTestScore a v γ F' (kahaneSumVectorField t z) i

/-- The field-coordinate derivative of the score in the interpolated vector. -/
def kahaneSumVectorFieldScoreDerivative {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ t : ℝ) (F' F'' : ℝ → ℝ)
    (z : Sum ι ι → ℝ) (i j : ι) : ℝ :=
  finiteChaosVectorTestScoreDerivative a v γ F' F''
    (kahaneSumVectorField t z) i j

/-- The score derivative with respect to one coordinate of the concatenated Gaussian vector. -/
def kahaneSumVectorScoreDerivative {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ t : ℝ) (F' F'' : ℝ → ℝ)
    (z : Sum ι ι → ℝ) (i : ι) (k : Sum ι ι) : ℝ :=
  match k with
  | Sum.inl j => Real.sqrt t * kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j
  | Sum.inr j => Real.sqrt (1 - t) * kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j

/-- Directional differentiation of a smooth Wick score along the concatenated Gaussian blocks. -/
theorem kahaneSumVectorScore_directional_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ t : ℝ) (F' F'' : ℝ → ℝ)
    (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (z d : Sum ι ι → ℝ) (i : ι) (s : ℝ) :
    HasDerivAt (fun r => kahaneSumVectorScore a v γ t F'
      (fun k => z k + r * d k) i)
      (∑ k, d k * kahaneSumVectorScoreDerivative a v γ t F' F''
        (fun k => z k + s * d k) i k) s := by
  classical
  let x := kahaneSumVectorField t z
  let d' : ι → ℝ := fun j =>
    Real.sqrt t * d (Sum.inl j) + Real.sqrt (1 - t) * d (Sum.inr j)
  have hpath : (fun r => kahaneSumVectorField t (fun k => z k + r * d k)) =
      fun r j => x j + r * d' j := by
    funext r j
    simp [x, d', kahaneSumVectorField]
    ring
  have hpath_at (r : ℝ) := congrFun hpath r
  have hbase := finiteChaosVectorTestWeight_directional_hasDerivAt
    a v γ F' F'' hF' x d' i s
  convert hbase using 1
  · funext r
    exact congrArg (finiteChaosVectorTestScore a v γ F' · i) (hpath_at r)
  · trans ∑ j, d' j * finiteChaosVectorTestScoreDerivative a v γ F' F''
      (kahaneSumVectorField t (fun k => z k + s * d k)) i j
    · simp [Fintype.sum_sum_type, kahaneSumVectorScoreDerivative,
        kahaneSumVectorFieldScoreDerivative]
      simp_rw [d']
      refine Eq.trans rfl ?_
      refine Eq.trans ?_ rfl
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    apply Finset.sum_congr rfl
    intro j hj
    congr 2
    exact hpath_at s

/-! Adding one independent centered Gaussian scalar to every coordinate of a finite Gaussian
family. This is the common-scalar step in Kahane's constant trick. -/

private theorem gaussianReal_standard_scale_map (c : ℝ) :
    (gaussianReal 0 1).map (c * ·) =
      gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply Subtype.ext
    simp

/-- The sum of an arbitrary centered jointly Gaussian finite family and an independent common
centered Gaussian coordinate is again centered jointly Gaussian. -/
theorem independent_common_scalar_add_isCenteredJointlyGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (c : ℝ) :
    DOZZ.IsCenteredJointlyGaussian (P.prod (gaussianReal 0 1))
      (fun ω i => Z ω.1 i + c * ω.2) := by
  classical
  let Q := gaussianReal 0 1
  let : IsProbabilityMeasure P := hZ.1
  let : IsProbabilityMeasure Q := inferInstance
  refine ⟨inferInstance, ?_, ?_⟩
  · intro i
    refine (hZ.2.1 i).comp_fst.add (Measurable.aemeasurable ?_)
    fun_prop
  · intro a
    let U : Ω → ℝ := fun ω => ∑ i, a i * Z ω i
    let V : ℝ → ℝ := fun x => (∑ i, a i) * c * x
    let S : Ω × ℝ → ℝ := fun ω => U ω.1 + V ω.2
    obtain ⟨hUmem, ⟨vU, hUmap⟩⟩ := hZ.2.2 a
    have hUmeas := hUmem.aemeasurable
    have hUlaw : HasLaw U (gaussianReal 0 vU) P := ⟨hUmeas, hUmap⟩
    let d := (∑ i, a i) * c
    have hVlaw : HasLaw V (gaussianReal 0 ⟨d ^ 2, sq_nonneg d⟩) Q := by
      refine ⟨?_, ?_⟩
      · fun_prop
      · exact gaussianReal_standard_scale_map d
    have hUprod : HasLaw (fun ω : Ω × ℝ => U ω.1) (gaussianReal 0 vU) (P.prod Q) :=
      hUlaw.comp measurePreserving_fst.hasLaw
    have hVprod : HasLaw (fun ω : Ω × ℝ => V ω.2)
        (gaussianReal 0 ⟨d ^ 2, sq_nonneg d⟩) (P.prod Q) :=
      hVlaw.comp measurePreserving_snd.hasLaw
    have hSumLaw : HasLaw S (gaussianReal 0 (vU + ⟨d ^ 2, sq_nonneg d⟩)) (P.prod Q) := by
      refine ⟨hUprod.aemeasurable.add hVprod.aemeasurable, ?_⟩
      convert gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ hUmeas
        (measurable_const_mul d).aemeasurable) hUprod hVprod using 1; simp
    have hSsum (ω : Ω × ℝ) :
        (∑ i, a i * (Z ω.1 i + c * ω.2)) = S ω := by
      dsimp [S, U, V]
      calc
        (∑ i, a i * (Z ω.1 i + c * ω.2)) =
            ∑ i, (a i * Z ω.1 i + a i * (c * ω.2)) := by
              congr 1
              funext i
              ring
        _ = (∑ i, a i * Z ω.1 i) + ∑ i, a i * (c * ω.2) := Finset.sum_add_distrib
        _ = U ω.1 + V ω.2 := by
              simp only [U, V, ← Finset.sum_mul]
              ring
    refine ⟨?_, ⟨vU + ⟨d ^ 2, sq_nonneg d⟩, ?_⟩⟩
    · simpa [hSsum] using hSumLaw.memLp (memLp_id_gaussianReal 2)
    · simpa [hSsum] using hSumLaw.map_eq

/-- The common scalar increases every covariance entry by its variance. -/
theorem gaussianCovariance_independent_common_scalar_add
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (c : ℝ) (i j : ι) :
    DOZZ.gaussianCovariance (P.prod (gaussianReal 0 1))
      (fun ω => Z ω.1 i + c * ω.2) (fun ω => Z ω.1 j + c * ω.2) =
        DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) + c ^ 2 := by
  classical
  let Q : Measure ℝ := gaussianReal 0 1
  let μ : Measure (Ω × ℝ) := P.prod Q
  let Xi : Ω × ℝ → ℝ := (Z ·.1 i)
  let Xj : Ω × ℝ → ℝ := (Z ·.1 j)
  let N : Ω × ℝ → ℝ := (c * ·.2)
  let Zi : Ω → ℝ := (Z · i)
  let Zj : Ω → ℝ := (Z · j)
  let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have : IsProbabilityMeasure P := hZ.1
  have : IsProbabilityMeasure Q := inferInstance
  have : IsProbabilityMeasure μ := inferInstance
  let hfst : MeasurePreserving Prod.fst μ P := measurePreserving_fst
  let hsnd : MeasurePreserving Prod.snd μ Q := measurePreserving_snd
  have hiMem : MemLp Zi 2 P := by
    obtain ⟨hm, _⟩ := hZ.2.2 (Pi.single i 1)
    simpa [Zi, Pi.single_apply] using hm
  have hjMem : MemLp Zj 2 P := by
    obtain ⟨hm, _⟩ := hZ.2.2 (Pi.single j 1)
    simpa [Zj, Pi.single_apply] using hm
  have hXi2 : MemLp Xi 2 μ := by
    exact hiMem.comp_measurePreserving hfst
  have hXj2 : MemLp Xj 2 μ := by
    exact hjMem.comp_measurePreserving hfst
  have hN2 : MemLp N 2 μ := by
    exact ((memLp_id_gaussianReal 2).const_mul c).comp_measurePreserving hsnd
  obtain ⟨_, _, hmeanZi, _⟩ := coordinate_mean_variance P Z hZ i
  obtain ⟨_, _, hmeanZj, _⟩ := coordinate_mean_variance P Z hZ j
  have hmeanXi : (∫ ω, Xi ω ∂μ) = 0 := by
    have hmap := integral_map hfst.aemeasurable
      (by
        exact hfst.map_eq ▸ (hiMem.integrable (by norm_num)).aestronglyMeasurable)
    rw [hfst.map_eq] at hmap
    simpa [Xi, Zi, Function.comp_def] using hmap.symm.trans hmeanZi
  have hmeanXj : (∫ ω, Xj ω ∂μ) = 0 := by
    have hmap := integral_map hfst.aemeasurable
      (by
        exact hfst.map_eq ▸ (hjMem.integrable (by norm_num)).aestronglyMeasurable)
    rw [hfst.map_eq] at hmap
    simpa [Xj, Zj, Function.comp_def] using hmap.symm.trans hmeanZj
  have hNlaw : HasLaw N (gaussianReal 0 v) μ := by
    have hscaled : HasLaw (c * ·)
        (gaussianReal 0 v) Q := by
      refine ⟨(measurable_const_mul c).aemeasurable, ?_⟩
      simpa [v, Q] using gaussianReal_standard_scale_map c
    simpa [N, Q, Function.comp_def] using hscaled.comp hsnd.hasLaw
  have hmeanN : (∫ ω, N ω ∂μ) = 0 := by
    refine Eq.trans hNlaw.integral_eq ?_
    simp
  have hvarN : ProbabilityTheory.covariance N N μ = c ^ 2 := by
    rw [ProbabilityTheory.covariance_self hN2.aemeasurable]
    refine Eq.trans hNlaw.variance_eq ?_
    rw [variance_id_gaussianReal]; rfl
  have hXi : MemLp Xi 2 μ := hXi2
  have hXj : MemLp Xj 2 μ := hXj2
  have hN : MemLp N 2 μ := hN2
  have hXiN : Xi ⟂ᵢ[μ] N := by
    exact indepFun_prod₀ (hZ.2.1 i)
      (measurable_const_mul c).aemeasurable
  have hXjN : Xj ⟂ᵢ[μ] N := by
    exact indepFun_prod₀ (hZ.2.1 j)
      (measurable_const_mul c).aemeasurable
  have hNj : N ⟂ᵢ[μ] Xj := hXjN.symm
  conv_lhs => arg 2; equals Xi + N => rfl
  conv_lhs => arg 3; equals Xj + N => rfl
  rw [show DOZZ.gaussianCovariance μ (Xi + N) (Xj + N) =
      ProbabilityTheory.covariance (Xi + N) (Xj + N) μ by
        rw [ProbabilityTheory.covariance_eq_sub (hXi.add hN) (hXj.add hN)]
        conv_rhs => rhs; lhs; equals 0 =>
          refine Eq.trans rfl ?_
          refine Eq.trans (integral_add (hXi.integrable (by norm_num)) (hN.integrable (by norm_num))) ?_
          simp [hmeanXi, hmeanN]
        conv_rhs => rhs; rhs; equals 0 =>
          refine Eq.trans rfl ?_
          refine Eq.trans (integral_add (hXj.integrable (by norm_num)) (hN.integrable (by norm_num))) ?_
          simp [hmeanXj, hmeanN]
        simp [DOZZ.gaussianCovariance]]
  trans ProbabilityTheory.covariance Xi Xj μ + ProbabilityTheory.covariance N N μ
  · rw [ProbabilityTheory.covariance_add_left hXi hN (hXj.add hN),
      ProbabilityTheory.covariance_add_right hXi hXj hN,
      ProbabilityTheory.covariance_add_right (X := N) (Y := Xj) (Z := N) hN hXj hN]
    simp [ProbabilityTheory.IndepFun.covariance_eq_zero hXiN hXi hN,
      ProbabilityTheory.IndepFun.covariance_eq_zero hNj hN hXj]
  conv_lhs => lhs; equals DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) =>
    have hiMeasMap : AEStronglyMeasurable Zi (μ.map Prod.fst) := by
      exact hfst.map_eq ▸ (hZ.2.1 i).aestronglyMeasurable
    have hjMeasMap : AEStronglyMeasurable Zj (μ.map Prod.fst) := by
      exact hfst.map_eq ▸ (hZ.2.1 j).aestronglyMeasurable
    have hcovMap :=
      ProbabilityTheory.covariance_map hiMeasMap hjMeasMap hfst.aemeasurable
    have hcovOrig : ProbabilityTheory.covariance Zi Zj P =
        DOZZ.gaussianCovariance P Zi Zj := by
      simp [ProbabilityTheory.covariance_eq_sub hiMem hjMem, hmeanZi, hmeanZj,
        DOZZ.gaussianCovariance, Zi, Zj]
    refine Eq.trans ?_ hcovOrig
    rw [← hfst.map_eq]
    symm
    assumption
  rw [hvarN]

/-! Resolvent comparisons obtained by integrating the finite-chaos Laplace comparison. -/

/-- The reciprocal of a positive scalar is the Laplace integral of its negative exponential. -/
theorem ofReal_inv_eq_lintegral_exp_neg_mul {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (u⁻¹) =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-(u * s))) ∂volume := by
  have hscaled : IntegrableOn (fun s => Real.exp (-(u * s)))
      (Ioi 0) volume := by
    simpa using
      (integrableOn_Ioi_comp_mul_left_iff _ 0 hu).2 (by simpa using (Real.GammaIntegral_convergent (show 0 < 1 by norm_num)))
  rw [← ofReal_integral_eq_lintegral_ofReal hscaled (by
    filter_upwards [] with s
    exact Real.exp_nonneg _)]
  congr 1
  symm
  convert integral_exp_neg_mul_rpow zero_lt_one hu using 1 <;>
    simp [Real.Gamma_add_one, Real.Gamma_one, Real.rpow_one, Real.rpow_neg_one]

/-- A resolvent fraction is integrable on a probability space because its reciprocal part is
bounded by the positive scalar parameter. -/
theorem resolvent_fraction_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → ℝ) (hm : AEMeasurable m P) (hm0 : ∀ ω, 0 ≤ m ω)
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun ω => m ω / (t + m ω)) P := by
  have hinvMeas : AEMeasurable (fun ω => (t + m ω)⁻¹) P := by
    have hfun : Measurable (fun x => (t + x)⁻¹) := by fun_prop
    exact hfun.comp_aemeasurable hm
  have hinvBound (ω : Ω) : ‖(t + m ω)⁻¹‖ ≤ t⁻¹ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [ht, hm0 ω]))]
    simpa [one_div] using
      one_div_le_one_div_of_le ht (show t ≤ t + m ω by linarith [hm0 ω])
  have hinvInt :=
    (integrable_const (t⁻¹)).mono' hinvMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hinvBound)
  conv_lhs => equals fun ω => 1 - t * (t + m ω)⁻¹ =>
    funext ω
    have hden : t + m ω ≠ 0 := ne_of_gt (by linarith [ht, hm0 ω])
    field_simp [hden]
    ring
  fun_prop

/-- The associated bounded fraction has the reverse expectation order. Its expectation is
`1 - t E[(t + m)⁻¹]`, and the probability-space means of the constant terms agree. -/
theorem laplace_order_fraction_expectation
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (m : Ω → ℝ) (m' : Ω' → ℝ)
    (hm : AEMeasurable m P) (hm' : AEMeasurable m' P')
    (hm0 : ∀ ω, 0 ≤ m ω) (hm'0 : ∀ ω, 0 ≤ m' ω)
    (hLap : ∀ s : ℝ, 0 ≤ s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(s * m ω))) ∂P ≤
        ∫⁻ ω', ENNReal.ofReal (Real.exp (-(s * m' ω'))) ∂P')
    (t : ℝ) (ht : 0 < t) :
    ∫ ω, m ω / (t + m ω) ∂P ≥ ∫ ω', m' ω' / (t + m' ω') ∂P' := by
  have hinvMeas : AEMeasurable (fun ω => (t + m ω)⁻¹) P := by
    have hfun : Measurable (fun x => (t + x)⁻¹) := by fun_prop
    exact hfun.comp_aemeasurable hm
  have hinvMeas' : AEMeasurable (fun ω' => (t + m' ω')⁻¹) P' := by
    have hfun : Measurable (fun x => (t + x)⁻¹) := by fun_prop
    exact hfun.comp_aemeasurable hm'
  have hinvBound (ω : Ω) : ‖(t + m ω)⁻¹‖ ≤ t⁻¹ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [ht, hm0 ω]))]
    simpa [one_div] using
      one_div_le_one_div_of_le ht (show t ≤ t + m ω by linarith [hm0 ω])
  have hinvBound' (ω' : Ω') : ‖(t + m' ω')⁻¹‖ ≤ t⁻¹ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [ht, hm'0 ω']))]
    simpa [one_div] using
      one_div_le_one_div_of_le ht (show t ≤ t + m' ω' by linarith [hm'0 ω'])
  have hinvInt :=
    (integrable_const (t⁻¹)).mono' hinvMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hinvBound)
  have hinvInt' :=
    (integrable_const (t⁻¹)).mono' hinvMeas'.aestronglyMeasurable
      (Filter.Eventually.of_forall hinvBound')
  have hInvNonneg' : ∀ ω', 0 ≤ (t + m' ω')⁻¹ := fun ω' =>
    inv_nonneg.mpr (by linarith [ht, hm'0 ω'])
  have hInvOrdENN : ENNReal.ofReal (∫ ω, (t + m ω)⁻¹ ∂P) ≤
      ENNReal.ofReal (∫ ω', (t + m' ω')⁻¹ ∂P') := by
    rw [ofReal_integral_eq_lintegral_ofReal hinvInt
      (Filter.Eventually.of_forall (fun ω =>
        inv_nonneg.mpr (by linarith [ht, hm0 ω]))), ofReal_integral_eq_lintegral_ofReal hinvInt'
      (Filter.Eventually.of_forall hInvNonneg')]
    /- Laplace-transform order implies the same order for the positive resolvent kernel. -/
    let ν := volume.restrict (Ioi (0 : ℝ))
    let f : Ω → ℝ → ℝ≥0∞ := fun ω s =>
      ENNReal.ofReal (Real.exp (-(s * (t + m ω))))
    let f' : Ω' → ℝ → ℝ≥0∞ := fun ω s =>
      ENNReal.ofReal (Real.exp (-(s * (t + m' ω))))
    have hf' : AEMeasurable (Function.uncurry f') (P'.prod ν) := by
      have hpair : AEMeasurable (fun z : Ω' × ℝ => (z.2, t + m' z.1)) (P'.prod ν) := by
        fun_prop
      have hkernel : Measurable (fun z : ℝ × ℝ => Real.exp (-(z.1 * z.2))) := by fun_prop
      exact (hkernel.comp_aemeasurable hpair).ennreal_ofReal
    have hpoint (ω : Ω) :
        ENNReal.ofReal ((t + m ω)⁻¹) = ∫⁻ s, f ω s ∂ν := by
      simpa [f, ν, mul_comm] using ofReal_inv_eq_lintegral_exp_neg_mul (u := t + m ω)
        (add_pos_of_pos_of_nonneg ht (hm0 ω))
    have hpoint' (ω : Ω') :
        ENNReal.ofReal ((t + m' ω)⁻¹) = ∫⁻ s, f' ω s ∂ν := by
      simpa [f', ν, mul_comm] using ofReal_inv_eq_lintegral_exp_neg_mul
        (add_pos_of_pos_of_nonneg ht (hm'0 ω))
    conv_lhs => equals ∫⁻ ω, ∫⁻ s, f ω s ∂ν ∂P =>
      apply lintegral_congr_ae
      exact ae_of_all P hpoint
    conv_rhs => equals ∫⁻ ω', ∫⁻ s, f' ω' s ∂ν ∂P' =>
      apply lintegral_congr_ae
      exact ae_of_all P' hpoint'
    rw [lintegral_lintegral_swap (by
      have hpair : AEMeasurable (fun z : Ω × ℝ => (z.2, t + m z.1)) (P.prod ν) := by
        fun_prop
      have hkernel : Measurable (fun z : ℝ × ℝ => Real.exp (-(z.1 * z.2))) := by fun_prop
      exact (hkernel.comp_aemeasurable hpair).ennreal_ofReal),
      lintegral_lintegral_swap hf']
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    conv_lhs => equals ENNReal.ofReal (Real.exp (-(s * t))) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-(s * m ω))) ∂P) =>
      conv_lhs => arg 2; equals fun ω =>
        ENNReal.ofReal (Real.exp (-(s * t))) *
          ENNReal.ofReal (Real.exp (-(s * m ω))) =>
        funext ω
        dsimp [f]
        rw [show -(s * (t + m ω)) = -(s * t) + -(s * m ω) by ring,
          Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    conv_rhs => equals ENNReal.ofReal (Real.exp (-(s * t))) *
      (∫⁻ ω', ENNReal.ofReal (Real.exp (-(s * m' ω'))) ∂P') =>
      conv_lhs => arg 2; equals fun ω' =>
        ENNReal.ofReal (Real.exp (-(s * t))) *
          ENNReal.ofReal (Real.exp (-(s * m' ω'))) =>
        funext ω'
        dsimp [f']
        rw [show -(s * (t + m' ω')) = -(s * t) + -(s * m' ω') by ring,
          Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    gcongr
    exact hLap s (le_of_lt hs)
  have hInvOrd :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (Filter.Eventually.of_forall hInvNonneg'))).mp hInvOrdENN
  have hfracInt : Integrable (fun ω => m ω / (t + m ω)) P := by
    have heq : (fun ω => m ω / (t + m ω)) =
        fun ω => 1 - t * (t + m ω)⁻¹ := by
      funext ω
      have hden : t + m ω ≠ 0 := ne_of_gt (by linarith [ht, hm0 ω])
      field_simp [hden]
      ring
    exact heq ▸ (integrable_const 1).sub (hinvInt.const_mul t)
  have hfracInt' : Integrable (fun ω' => m' ω' / (t + m' ω')) P' := by
    have heq : (fun ω' => m' ω' / (t + m' ω')) =
        fun ω' => 1 - t * (t + m' ω')⁻¹ := by
      funext ω'
      have hden : t + m' ω' ≠ 0 := ne_of_gt (by linarith [ht, hm'0 ω'])
      field_simp [hden]
      ring
    exact heq ▸ (integrable_const 1).sub (hinvInt'.const_mul t)
  have hfracMean : (∫ ω, m ω / (t + m ω) ∂P) =
      1 - t * ∫ ω, (t + m ω)⁻¹ ∂P := by
    trans ∫ ω, (1 - t * (t + m ω)⁻¹) ∂P
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        grind
    simp [integral_sub (integrable_const 1) (hinvInt.const_mul t), integral_const, integral_const_mul]
  have hfracMean' : (∫ ω', m' ω' / (t + m' ω') ∂P') =
      1 - t * ∫ ω', (t + m' ω')⁻¹ ∂P' := by
    trans ∫ ω', (1 - t * (t + m' ω')⁻¹) ∂P'
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω' => by
        grind
    simp [integral_sub (integrable_const 1) (hinvInt'.const_mul t), integral_const,
      integral_const_mul]
  nlinarith

end DOZZ.Proofs
