module

public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.Construction.BarrierCauchyFiniteKernel
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Correlations.ComplexifyNCharges

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Set ℂ} {dens : ℂ → ℝ} (m : ℕ)
  {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) {K : Set ℂ}
  (ε : ℝ) (hK : IsCompact K) (x : ℂ) (hKU : K ⊆ U)

include hY

/-- Every admissible regularization is compatible with itself. -/
theorem isCompatibleAdmissibleRegularizations_self :
    IsCompatibleAdmissibleRegularizations P U ε₀ ε₀ Y Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n q hq
    have h := hY.gaussian n _
      fun i => ⟨(hq i).1, (hq i).2.trans (by simp)⟩
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hcov⟩ := hY.covarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hmix⟩ := hY.coarseMixedBound K hK hKU
    grind
  · grind
  grind

include hK hKU in
/-- Two separated Wick roots of one admissible regularization: the first root's coarse barrier at
scale `k` fails with exponentially small weight. The constant `C` depends only on the
regularization and the compact chart, and the scale condition is explicit in the charge. -/
theorem admissible_separated_double_root_tail_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, C < (k : ℝ) → Real.exp (-(k : ℝ)) ≤ ε₀ →
      ∀ x ∈ K, ∀ y ∈ K, ∀ L : ℝ, 0 < ‖x - y‖ → Real.log (1 / ‖x - y‖) ≤ L →
      ∀ ε δ : ℝ, 0 < ε → ε ≤ Real.exp (-(k : ℝ)) → 0 < δ → δ ≤ ε₀ →
      ∀ g a : ℝ, 0 < g → g < a → g * (|L| + 2 * C) ≤ (a - g) * (k : ℝ) / 2 →
      ∫⁻ ω, Proofs.admissibleLogWickWeight P Y g ε x ω * Proofs.admissibleLogWickWeight P Y g δ y ω *
          Set.indicator {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x}
            (fun _ => 1) ω ∂P ≤
        ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) *
          ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16))) := by
  obtain ⟨Cv, hCv, hvar⟩ := hY.coarseVarianceBound K hK hKU
  obtain ⟨Cm, hCm, hmix⟩ := hY.coarseMixedBound K hK hKU
  obtain ⟨Cc, hCc, hcov⟩ := hY.covarianceBound K hK hKU
  refine ⟨max Cv (max Cm Cc), le_max_of_le_left hCv, ?_⟩
  intro k hkC hkcut x hx y hy L hxy hL ε δ hε hεk hδ hδcut g a hg hga hgap
  set C := max Cv (max Cm Cc) with hCdef
  have hCv' : Cv ≤ C := le_max_left _ _
  have hCc' : Cc ≤ C := le_trans (by simp) (le_max_right _ _)
  have hC0  := le_trans hCv hCv'
  have hεcut  := hεk.trans hkcut
  have hkpos  := lt_of_le_of_lt hC0 hkC
  let q : Fin 3 → ℝ × ℂ := fun i =>
    if i = 0 then (Real.exp (-(k : ℝ)), x) else if i = 1 then (ε, x) else (δ, y)
  let V : Ω → Fin 3 → ℝ := fun ω i => Y ω (q i).1 (q i).2
  have hV0 : (fun ω => V ω 0) = fun ω => Y ω (Real.exp (-(k : ℝ))) x := by
    simp [V, q]
  have hV1 : (fun ω => V ω 1) = fun ω => Y ω ε x := by
    simp [V, q]
  have hV2 : (fun ω => V ω 2) = fun ω => Y ω δ y := by
    simp [V, q]
  -- covariance estimates for the three coordinates
  have hvarV : |gaussianVariance P (fun ω => V ω 0) - (k : ℝ)| ≤ C := by
    simp_all
  have hcov01 : gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 1) ≤ (k : ℝ) + C := by
    rw [hV0, hV1]
    have h := (abs_le.mp ((hmix k hkcut ε hε hεk x hx).trans (le_trans (by simp) (le_max_right _ _) : Cm ≤ C))).2
    linarith
  have hlogmax u v (hu : 0 < u) (hv : 0 < v) :
      Real.log (1 / max ‖x - y‖ (max u v)) ≤ L := (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hxy (by simp) : 1 / max ‖x - y‖ (max u v) ≤ 1 / ‖x - y‖)).trans hL
  have hcov02 : gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 2) ≤ L + C := by
    rw [hV0, hV2]
    have h := (abs_le.mp ((hcov (Real.exp (-k)) δ (Real.exp_pos _) hkcut hδ hδcut
      x hx y hy).trans hCc')).2
    grind
  have hcov12 : gaussianCovariance P (fun ω => V ω 1) (fun ω => V ω 2) ≤ L + C := by
    rw [hV1, hV2]
    have h := (abs_le.mp ((hcov ε δ hε hεcut hδ hδcut x hx y hy).trans hCc')).2
    have hl := hlogmax ε δ hε hδ
    linarith
  -- the two-root tilt identity and the tilted Gaussian tail
  let B : Ω → ℝ≥0∞ := fun ω =>
    Set.indicator {ω | a * k < V ω 0} (fun _ => (1 : ℝ≥0∞)) ω
  let tilt : Fin 3 → ℝ := Proofs.twoRootTilt 1 2 g
  have hmean : (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0)
      (fun ω => V ω j) * tilt j) =
      g * gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 1) +
        g * gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 2) := by
    simp [Fin.sum_univ_three, tilt, Proofs.twoRootTilt]
    ring
  have hmUpper : (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0)
      (fun ω => V ω j) * tilt j) ≤ g * k + g * (|L| + 2 * C) := by
    rw [hmean]
    have hLabs  := le_abs_self L
    linarith only [(mul_le_mul_of_nonneg_left hcov01 hg.le), (mul_le_mul_of_nonneg_left hcov02 hg.le), (mul_le_mul_of_nonneg_left hLabs hg.le)]
  have hvpos : 0 < gaussianVariance P (fun ω => V ω 0) := by
    have h := (abs_le.mp hvarV).1
    linarith
  have hfactor : ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
      (fun ω => V ω 1) fun ω => V ω 2)) ≤ ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    grind [mul_le_mul_of_nonneg_left, sq_nonneg]
  have htilted : ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∑ i, Proofs.twoRootTilt 1 2 g i * V ω i) -
          (∑ i, ∑ j, Proofs.twoRootTilt 1 2 g i *
            gaussianCovariance P (fun ω => V ω i) (fun ω => V ω j) *
            Proofs.twoRootTilt 1 2 g j) / 2)) * B ω ∂P ≤
      ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16))) := by
    refine le_trans (Proofs.finite_gaussian_tilt_barrier_tail_bound (b := a * k) V (by
        apply hY.gaussian 3 q
        intro i
        fin_cases i
        · grind
        · exact ⟨hε, hεcut⟩
        · exact ⟨hδ, hδcut⟩) 0 tilt (by
        have hpos : 0 < (a - g) * k / 2 := by
          positivity
        linarith only [hmUpper, hgap, hpos]) hvpos) ?_
    apply ENNReal.ofReal_le_ofReal
    exact (Proofs.gaussian_barrier_tail_rate g hkpos (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω j) * tilt j) hga hgap hmUpper hvpos (by
 have h := (abs_le.mp hvarV).2
 linarith))
  rw [show ∫⁻ ω, Proofs.admissibleLogWickWeight P Y g ε x ω *
        Proofs.admissibleLogWickWeight P Y g δ y ω *
        Set.indicator {ω | a * k < Y ω (Real.exp (-k)) x}
          (fun _ => (1 : ℝ≥0∞)) ω ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp
          (g * V ω 1 - g ^ 2 / 2 * gaussianVariance P fun ω => V ω 1)) *
        ENNReal.ofReal (Real.exp
          (g * V ω 2 - g ^ 2 / 2 * gaussianVariance P fun ω => V ω 2)) * B ω ∂P by
      rw [hV1, hV2]
      rfl, Proofs.finite_gaussian_two_root_wick_tilt_integral_identity (P := P) V g 1 2 (by decide) B]
  gcongr

omit hY

/-- Some coarse barrier strictly above level `m` and at most `r` fails at the point `x`. -/
def omittedBarrierEvent {Ω : Type*} (Y : Ω → ℝ → ℂ → ℝ) (a : ℝ) (m : ℕ) (r : ℝ)
    (x : ℂ) : Set Ω :=
  {ω | ∃ k : ℕ, m < k ∧ (k : ℝ) ≤ r ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x}

/-- The growing barrier through level `r` holds whenever the level-`m` barrier holds and no
omitted barrier between `m` and `r` fails. -/
theorem mem_admissibleGrowingBarrierSet_of_not_omitted {Ω : Type*} {Y : Ω → ℝ → ℂ → ℝ} {a : ℝ} {k₀ m : ℕ} {r : ℝ} {ω : Ω} {x : ℂ} (hm : (ω, x) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ m) (hno : ω ∉ omittedBarrierEvent Y a m r x) :
    (ω, x) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ r := by
  intro k hk₀ hkr
  by_cases hkm : k ≤ m
  · exact hm k hk₀ (by gcongr)
  · by_contra hbad
    exact hno ⟨k, Nat.lt_of_not_le hkm, hkr, lt_of_not_ge hbad⟩

include hY

/-- The Wick weight is measurable in the sample at each fixed point. -/
theorem admissibleLogWickWeight_measurable_sample (g : ℝ) :
    Measurable  fun ω => Proofs.admissibleLogWickWeight P Y g ε x ω  := by
  have hfield : Measurable  fun ω => Y ω ε x  :=
    (hY.measurableAtScale ε).comp (measurable_id.prodMk measurable_const)
  unfold Proofs.admissibleLogWickWeight
  fun_prop

/-- The coarse field at a fixed point is measurable in the sample. -/
theorem admissible_field_measurable_sample :
    Measurable  fun ω => Y ω ε x  :=
  (hY.measurableAtScale ε).comp (measurable_id.prodMk measurable_const)

/-- Countable union bound for the omitted barriers at one root. -/
theorem lintegral_wick_pair_omitted_le_tsum {w : Ω → ℝ≥0∞} (hw : Measurable w) (a r : ℝ) :
    ∫⁻ ω, w ω * Set.indicator (omittedBarrierEvent Y a m r x) (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
      ∑' k : ℕ, Set.indicator {k : ℕ | m < k ∧ (k : ℝ) ≤ r}
        (fun k => ∫⁻ ω, w ω * Set.indicator
          {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x} (fun _ => 1) ω ∂P) k := by
  classical
  let bad : ℕ → Ω → Prop := fun k ω =>
    m < k ∧ (k : ℝ) ≤ r ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x
  have hset k : MeasurableSet {ω | bad k ω} := by
    have hlt : MeasurableSet {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x} :=
      measurableSet_lt measurable_const
        (admissible_field_measurable_sample hY ..)
    measurability
  have hmeas k : AEMeasurable (fun ω => _ *
      Set.indicator _ (fun _ => (1 : ℝ≥0∞)) ω) P :=
    (hw.mul (measurable_const.indicator (hset k))).aemeasurable
  have hbound := Proofs.lintegral_mul_indicator_exists_le_tsum P w bad hmeas
  rw [show {ω | ∃ k, bad ..} = omittedBarrierEvent Y a m r x by rfl] at hbound
  refine hbound.trans (le_of_eq (tsum_congr fun k => ?_))
  by_cases hk : m < k ∧ k ≤ r
  · aesop
  · have hEq : {ω | bad k ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩
    simp_all

omit hY

/-- Reindex a tail sum supported strictly above `m`. -/
theorem tsum_indicator_gt_le_tsum_nat_add (T f : ℕ → ℝ≥0∞) (S : Set ℕ) (hS : S ⊆ {k | m < k}) (hT : ∀ k ∈ S, T k ≤ f k) :
    ∑' k , Set.indicator S T k ≤ ∑' j , f (j + (m + 1)) := by
  classical
  have hle k : Set.indicator S T k ≤ Set.indicator {k | m < k} f k := by
    by_cases hk : k ∈ S
    · grind [Set.indicator_of_mem]
    simp_all
  refine (ENNReal.tsum_le_tsum hle).trans (le_of_eq ?_)
  have hinj : Function.Injective  fun j  => j + (m + 1)  := fun i j h => by
    grind
  rw [← hinj.tsum_eq (by
      intro k hk
      have hkm : m < k := by
        simp_all
      exact ⟨k - (m + 1), by grind⟩)]
  grind [Set.indicator_of_mem]

include hY hK hKU

/-- Truncating the growing barrier of a separated root pair at level `m` costs at most the
summed omitted-barrier tails. The constant depends only on the regularization and chart. -/
theorem finiteBarrierPairKernel_le_growing_add_tail [IsProbabilityMeasure P] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₀ m : ℕ, C < m → Real.exp (-m) ≤ ε₀ →
      ∀ r s : ℝ, m ≤ r → m ≤ s →
      ∀ x ∈ K, ∀ y ∈ K, ∀ L , 0 < ‖x - y‖ → Real.log (1 / ‖x - y‖) ≤ L →
      ∀ g a , 0 < g → g < a → g * (|L| + 2 * C) ≤ (a - g) * m / 2 →
      Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r)) (Real.exp (-s)) x y true true ≤
        Proofs.compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s x y
            true true +
          2 * (ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) *
            ∑' j , ENNReal.ofReal
              (Real.exp (-((a - g) ^ 2 * (j + (m + 1) : ℕ) / 16)))) := by
  classical
  obtain ⟨C, hC, htail⟩ := admissible_separated_double_root_tail_uniform hY hK hKU
  refine ⟨C, hC, ?_⟩
  intro k₀ m hmC hmcut r s hmr hms x hx y hy L hxy hL g a hg hga hgap
  let Wx  := (Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) x)
  let Wy  := (Proofs.admissibleLogWickWeight P Y g (Real.exp (-s)) y)
  have hWx : Measurable Wx := admissibleLogWickWeight_measurable_sample hY _ x g
  have hWy : Measurable Wy := admissibleLogWickWeight_measurable_sample hY _ y g
  let c  := ENNReal.ofReal (Real.exp (g ^ 2 * (L + C)))
  let f (k : ℕ) := ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16)))
  -- monotonicity of the scale conditions above `m`
  have hscale k (hk : m < k) :
      C < k ∧ Real.exp (-(k : ℝ)) ≤ ε₀ ∧
        g * (|L| + 2 * C) ≤ (a - g) * (k : ℝ) / 2 := by
    have hkm : (m : ℝ) ≤ k := by exact_mod_cast hk.le
    refine ⟨by linarith, le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut, ?_⟩
    nlinarith
  have hfirst : ∫⁻ ω, Wx ω * Wy ω *
      Set.indicator (omittedBarrierEvent Y a m r x) (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
      c * ∑' j , f (j + (m + 1)) := by
    refine (lintegral_wick_pair_omitted_le_tsum m hY x (hWx.mul hWy) a r).trans ?_
    refine (tsum_indicator_gt_le_tsum_nat_add m
   (fun k => ∫⁻ ω, Wx ω * Wy ω * Set.indicator
     {ω | a * k < Y ω (Real.exp (-k)) x} (fun _ => (1 : ℝ≥0∞)) ω ∂P)
   (fun k => c * f k) {k  | m < k ∧ k ≤ r} (fun k hk => hk.1) (by
     intro k hk
     obtain ⟨hkC, hkcut, hkgap⟩ := hscale k hk.1
     exact htail k hkC hkcut x hx y hy L hxy hL (Real.exp (-r)) (Real.exp (-s))
       (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith [hk.2])) (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut) g a hg hga hkgap)).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left]
  have hsecond : ∫⁻ ω, Wx ω * Wy ω *
      Set.indicator (omittedBarrierEvent Y a m s y) (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
      c * ∑' j , f (j + (m + 1)) := by
    refine (lintegral_wick_pair_omitted_le_tsum m hY y (hWx.mul hWy) a s).trans ?_
    refine (tsum_indicator_gt_le_tsum_nat_add m
   (fun k => ∫⁻ ω, Wx ω * Wy ω * Set.indicator
     {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) y} (fun _ => (1 : ℝ≥0∞)) ω ∂P)
   (fun k => c * f k) {k  | m < k ∧ (k : ℝ) ≤ s} (fun k hk => hk.1) (by
     intro k hk
     obtain ⟨hkC, hkcut, hkgap⟩ := hscale k hk.1
     exact Eq.trans_le (by
             apply lintegral_congr
             intro ω
             simp only [Wx, Wy]
             ring) (htail k hkC hkcut y hy x hx L (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) (Real.exp (-s)) (Real.exp (-r))
            (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith [hk.2])) (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut) g a hg hga hkgap))).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left]
  -- assemble
  have hpoint ω :
      Proofs.admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-r)) x ω *
          Proofs.admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-s)) y ω *
          Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
            (fun _ => (1 : ℝ≥0∞)) (ω, x) *
          Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
            (fun _ => (1 : ℝ≥0∞)) (ω, y) ≤
        Proofs.admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-r)) x ω *
            Proofs.admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-s)) y ω *
            Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ r)
              (fun _ => (1 : ℝ≥0∞)) (ω, x) *
            Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ s)
              (fun _ => (1 : ℝ≥0∞)) (ω, y) +
          Wx ω * Wy ω * Set.indicator (omittedBarrierEvent Y a m r x)
            (fun _ => (1 : ℝ≥0∞)) ω +
          Wx ω * Wy ω * Set.indicator (omittedBarrierEvent Y a m s y)
            (fun _ => (1 : ℝ≥0∞)) ω := by
    simp only [ite_self, Wx, Wy]
    calc
      _ = Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
            Proofs.admissibleLogWickWeight P Y g (Real.exp (-s)) y ω *
          (Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
            (fun _ => (1 : ℝ≥0∞)) (ω, x) *
          Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
            (fun _ => (1 : ℝ≥0∞)) (ω, y)) := by ring
      _ ≤ _ := (mul_le_mul_right (show Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) (fun _ => (1 : ℝ≥0∞)) (ω, x) * Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) (fun _ => (1 : ℝ≥0∞)) (ω, y) ≤ Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ r) (fun _ => (1 : ℝ≥0∞)) (ω, x) * Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ s) (fun _ => (1 : ℝ≥0∞)) (ω, y) + Set.indicator (omittedBarrierEvent Y a m r x) (fun _ => (1 : ℝ≥0∞)) ω + Set.indicator (omittedBarrierEvent Y a m s y) (fun _ => (1 : ℝ≥0∞)) ω by
        classical
        by_cases hmx : (ω, x) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ m
        · by_cases hmy : (ω, y) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ m
          · rw [Set.indicator_of_mem hmx, Set.indicator_of_mem hmy, one_mul]
            by_cases hox : ω ∈ omittedBarrierEvent Y a m r x
            · rw [Set.indicator_of_mem hox]
              exact le_trans le_add_self le_self_add
            · by_cases hoy : ω ∈ omittedBarrierEvent Y a m s y
              · simp_all
              · have hrx := mem_admissibleGrowingBarrierSet_of_not_omitted hmx hox
                have hsy := mem_admissibleGrowingBarrierSet_of_not_omitted hmy hoy
                simp_all
          · simp [Set.indicator_of_notMem hmy]
        · simp [Set.indicator_of_notMem hmx]) _).trans_eq (by ring)
  have hoMeas t z : MeasurableSet (omittedBarrierEvent Y a m t z) := by
    rw [show omittedBarrierEvent Y a m t z =
        ⋃ k , {ω | m < k ∧ k ≤ t ∧ a * k < Y ω (Real.exp (-k)) z} by ext ω; simp [omittedBarrierEvent]]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : m < k ∧ k ≤ t
    · rw [show {ω | m < k ∧ k ≤ t ∧ a * k < Y ω (Real.exp (-(k : ℝ))) z} =
          {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) z} by simp [hk]]
      exact measurableSet_lt measurable_const
        (admissible_field_measurable_sample hY _ z)
    · rw [(Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩ : {ω | m < k ∧ (k : ℝ) ≤ t ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) z} =
          ∅)]
      exact MeasurableSet.empty
  have hthird : Measurable (fun ω => Wx ω * Wy ω *
      Set.indicator (omittedBarrierEvent Y a m s y) (fun _ => (1 : ℝ≥0∞)) ω) :=
    (hWx.mul hWy).mul (measurable_const.indicator (hoMeas s y))
  have hsecondMeas : Measurable (fun ω => Wx ω * Wy ω *
      Set.indicator (omittedBarrierEvent Y a m r x) (fun _ => (1 : ℝ≥0∞)) ω) :=
    (hWx.mul hWy).mul (measurable_const.indicator (hoMeas r x))
  calc
    Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
        (Real.exp (-r)) (Real.exp (-s)) x y true true ≤ Proofs.compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s x y
            true true +
          ∫⁻ ω, Wx ω * Wy ω * Set.indicator (omittedBarrierEvent Y a m r x)
            (fun _ => (1 : ℝ≥0∞)) ω ∂P +
          ∫⁻ ω, Wx ω * Wy ω * Set.indicator (omittedBarrierEvent Y a m s y)
            (fun _ => (1 : ℝ≥0∞)) ω ∂P := (lintegral_mono hpoint).trans_eq (by
          rw [lintegral_add_right _ hthird, lintegral_add_right _ hsecondMeas]
          rfl)
    _ ≤ Proofs.compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s x y
            true true +
          c * ∑' j , f (j + (m + 1)) + c * ∑' j , f (j + (m + 1)) := by
      gcongr
    _ = _ := by
      ring

end DOZZ.Assembly
