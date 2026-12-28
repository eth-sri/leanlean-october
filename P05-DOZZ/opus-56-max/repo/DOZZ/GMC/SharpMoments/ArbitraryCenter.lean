module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.InverseGamma
public import DOZZ.GMC.Annulus.HigherScales
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.InverseLimit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (s : ℝ) {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {σ₁ γ σ₂ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ}
  (h₁ : |σ₁| = 1) (hM : IsGMCOf P X γ M) (p : ℝ) (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8)
  (h₂ : |σ₂| = 1) (hp : p < 4 / γ ^ 2)

/-- For `p > 1`, the `p`th power is strictly superadditive on two positive masses. -/
theorem rpow_add_gt_add_rpow_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 1 < p) :
    x ^ p + y ^ p < (x + y) ^ p := by
  let s  := x + y
  let u  := x / s
  let v  := y / s
  have hs : 0 < s := by positivity
  have hu : 0 < u ∧ u < 1 := by
    constructor
    · positivity
    bound
  have hv : 0 < v ∧ v < 1 := by
    grind
  have huv : u + v = 1 := by
    grind
  have hsPow  := Real.rpow_pos_of_pos hs p
  have hxPow : x ^ p = u ^ p * s ^ p := by
    rw [show x = u * s by grind, Real.mul_rpow hu.1.le hs.le]
  have hyPow : y ^ p = v ^ p * s ^ p := by
    rw [show y = v * s by grind, Real.mul_rpow hv.1.le hs.le]
  have huPow  := Real.rpow_lt_self_of_lt_one hu.1 hu.2 hp
  have hvPow  := Real.rpow_lt_self_of_lt_one hv.1 hv.2 hp
  nlinarith

/-- A four-tile version of strict power superadditivity, for the critical square partition. -/
theorem rpow_four_sum_gt_sum_of_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hp : 1 < p) :
    a ^ p + b ^ p + c ^ p + d ^ p < (a + b + c + d) ^ p := by
  grind [rpow_add_gt_add_rpow_of_pos]

/-- The open square of half-side `s` centered at the origin. -/
def gmcOpenSquare (s : ℝ) : Set ℂ := {z | |z.re| < s ∧ |z.im| < s}

/-- One of the four half-size subsquares, with center `(σ₁ s/2, σ₂ s/2)`. -/
def gmcSubSquare (s σ₁ σ₂ : ℝ) : Set ℂ :=
  (fun y => (⟨σ₁ * s / 2, σ₂ * s / 2⟩ : ℂ) + (1 / 2 : ℝ) • y) '' gmcOpenSquare s

theorem isOpen_gmcOpenSquare : IsOpen (gmcOpenSquare s) := (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem mem_gmcSubSquare_iff :
    z ∈ gmcSubSquare s σ₁ σ₂ ↔
      |z.re - σ₁ * s / 2| < s / 2 ∧ |z.im - σ₂ * s / 2| < s / 2 := by
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    grind [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨2 * (z.re - σ₁ * s / 2), 2 * (z.im - σ₂ * s / 2)⟩, ⟨?_, ?_⟩, ?_⟩
    · grind
    · grind
    · apply Complex.ext
      · simp
      simp

include h₁ h₂ in
theorem gmcSubSquare_subset :
    gmcSubSquare s σ₁ σ₂ ⊆ gmcOpenSquare s := by
  intro z hz
  rw [mem_gmcSubSquare_iff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hs : 0 < s := by
    grind
  have hr : |σ₁ * s / 2| = s / 2 := by
    grind
  have hi : |σ₂ * s / 2| = s / 2 := by
    grind
  constructor
  · grind
  grind

/-- Two subsquares whose first sign differs are disjoint. -/
theorem gmcSubSquare_disjoint_re (τ₂ : ℝ) :
    Disjoint (gmcSubSquare s 1 σ₂) (gmcSubSquare s (-1) τ₂) := by
  grind [mem_gmcSubSquare_iff]

/-- Two subsquares whose second sign differs are disjoint. -/
theorem gmcSubSquare_disjoint_im (τ₁ : ℝ) :
    Disjoint (gmcSubSquare s σ₁ 1) (gmcSubSquare s τ₁ (-1)) := by
  grind [mem_gmcSubSquare_iff]

theorem gmcOpenSquare_subset_closedBall :
    gmcOpenSquare s ⊆ Metric.closedBall 0 (2 * s) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have := Complex.norm_le_abs_re_add_abs_im z
  linarith [hz.1, hz.2]

include h₁ h₂ in
theorem norm_gmcSubSquare_center (hs : 0 ≤ s) : ‖(⟨σ₁ * s / 2, σ₂ * s / 2⟩ : ℂ)‖ ≤ s := by
  grind [Complex.norm_le_abs_re_add_abs_im]

/-- At the critical order the scaling factor of a half-size subsquare is `1/4`. -/
theorem gmc_critical_exponent_eq_two (hγ : γ ≠ 0) :
    2 * (4 / γ ^ 2) + γ ^ 2 * (4 / γ ^ 2) / 2 - γ ^ 2 * (4 / γ ^ 2) ^ 2 / 2 = 2 := by
  grind

include hX hγ hγ2 hρ hρ8 hp

/-- Cutoff-uniform moments of every order below `4/γ²` of a small disk at an arbitrary center. -/
theorem regularizedGMC_ball_moment_uniform_any_center {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) :
    ∃ K , K < ⊤ ∧ ∀ r , 0 ≤ r →
      gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball z ρ) p ≤ K := by
  -- the reference bound at the origin
  obtain ⟨K₀, hK₀, hK₀bound⟩ : ∃ K₀ , K₀ < ⊤ ∧ ∀ r : ℝ, 0 ≤ r →
      gmcMassMoment .. ≤ K₀ := by
    rcases le_or_gt 0 p with hp0 | hp0
    · exact regularizedGMC_reference_moment_uniform_nonnegative      hX hXc hγ hp0 hp hρ hρ8
    · obtain ⟨K, hK⟩ := regularizedGMC_ball_inverse_moment_uniform_gamma    (Γ := {γ}) (ρ := ρ) hX hXc (-p) hρ (by linarith) isCompact_singleton (by grind) hρ8
      refine ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, fun r hr => ?_⟩
      have := hK γ (Set.mem_singleton γ) r hr
      rwa [neg_neg] at this
  set R : ℝ := ‖z‖ + ρ with hRdef
  set T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| with hT
  refine ⟨T * K₀, ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                                         (by simp))) hK₀, fun r hr => ?_⟩
  have htr := cutoff_translate_moment_le      γ hX hXc hr 0 z (by positivity) ρ measurable_const p le_rfl (by simp) 1 fun _ => le_rfl
  simp at htr
  calc _
      ≤ T * gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 ρ) p := htr
    _ ≤ T * K₀ := by gcongr; grind

include hM

/-- Every `IsGMCOf` limit has finite moments of every order below `4/γ²` on small disks at
arbitrary centers. -/
theorem gmc_ball_moment_lt_top_any_center :
    gmcMassMoment P M (Metric.ball z ρ) p < ⊤ := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  obtain ⟨K, hK, hKbound⟩ := regularizedGMC_ball_moment_uniform_any_center hX hγ hγ2 p z ρ hρ hρ8 hp hXc
  exact (gmcMassMoment_le_of_cutoff_uniform hX hγ hγ2 hM hXc Metric.isOpen_ball.measurableSet (‖z‖ + ρ) (by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      calc _ = ‖ x - z  + z‖ := by simp
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)) hKbound).trans_lt hK

omit hρ8 hp

/-- Every disk has almost surely positive mass. -/
theorem gmc_ball_mass_pos_ae :
    ∀ᵐ ω ∂P, 0 < M ω (Metric.ball z ρ) := by
  set ρ' : ℝ := min ρ (1 / 8) with hρ'
  have hfin := gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM (-1) z ρ' (by positivity) (min_le_right ..) (by
      have : 0 < 4 / γ ^ 2 := by positivity
      linarith)
  have hmeas : AEMeasurable (fun ω => M ω (Metric.ball z ρ') ^ (-1 : ℝ)) P :=
    (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      Metric.isOpen_ball.measurableSet).pow_const _
  filter_upwards [ ae_lt_top' hmeas hfin.ne ] with ω hω
  have hpos : 0 < M ω (Metric.ball z ρ') := by
    by_contra h0
    simp_all
  grind [lt_of_lt_of_le, measure_mono, Metric.ball_subset_ball]

omit hρ

/-- The critical moment of a small open square in the logarithmic chart is infinite. -/
theorem gmc_openSquare_critical_moment_eq_top_of_chart (hs : 0 < s) (hs2 : s < 1 / 4) :
    gmcMassMoment P M (gmcOpenSquare s) (4 / γ ^ 2) = ⊤ := by
  have hpos σ₁ σ₂ : ∀ᵐ ω ∂P, 0 < M ω (gmcSubSquare s σ₁ σ₂) := by
    filter_upwards [gmc_ball_mass_pos_ae hX hγ hγ2 hM _ (s / 2) (by positivity)]
      with ω hω
    exact lt_of_lt_of_le hω (measure_mono ((show ∀ σ₁ σ₂ : ℝ, Metric.ball ⟨σ₁ * s / 2, σ₂ * s / 2⟩ _ ⊆
      gmcSubSquare s σ₁ σ₂ by
        intro σ₁ σ₂ x hx
        rw [mem_gmcSubSquare_iff]
        rw [Metric.mem_ball, dist_eq_norm] at hx
        constructor
        · have := Complex.abs_re_le_norm (x - ⟨σ₁ * s / 2, σ₂ * s / 2⟩)
          simp at this
          linarith
        · have := Complex.abs_im_le_norm (x - ⟨σ₁ * s / 2, σ₂ * s / 2⟩)
          simp at this
          linarith) σ₁ σ₂))
  apply  show ∀ (hpos : ∀ᵐ ω ∂P, 0 < M ω (gmcSubSquare s 1 1) ∧ 0 < M ω (gmcSubSquare s (-1) 1) ∧ 0 < M ω (gmcSubSquare s (-1) (-1)) ∧ 0 < M ω (gmcSubSquare s 1 (-1))), gmcMassMoment P M (gmcOpenSquare s) (4 / γ ^ 2) = ⊤ by
      intro hpos
      let _  := hX.1
      set p : ℝ := 4 / γ ^ 2 with hpdef
      have hp1 : 1 < p := by
        rw [hpdef, lt_div_iff₀ (by positivity)]
        nlinarith
      have hp0 : 0 ≤ p := by linarith
      set T₁ := gmcSubSquare s 1 1
      set T₂ := gmcSubSquare s _ 1
      set T₃ := gmcSubSquare s _ _
      set T₄ := gmcSubSquare s 1 _
      have habsm1 : |(-1 : ℝ)| = 1 := by norm_num
      have hTmeas (σ₁ σ₂ : ℝ)  := ((show ∀ σ₁ σ₂ : ℝ, IsOpen (gmcSubSquare s σ₁ σ₂) by
           intro σ₁ σ₂
           rw [show gmcSubSquare s σ₁ σ₂ =
               {z  | |z.re - σ₁ * s / 2| < s / 2 ∧ |z.im - σ₂ * s / 2| < s / 2} by
               ext z
               exact mem_gmcSubSquare_iff s z]
           exact (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
             continuous_const).inter (isOpen_lt (continuous_abs.comp
               (Complex.continuous_im.sub continuous_const)) continuous_const)) σ₁ σ₂).measurableSet
      have hunion_sub  := Set.union_subset (Set.union_subset (Set.union_subset (gmcSubSquare_subset s abs_one abs_one) (gmcSubSquare_subset s habsm1 abs_one)) (gmcSubSquare_subset s habsm1 habsm1)) (gmcSubSquare_subset s abs_one habsm1)
      have hscale (σ₁ σ₂ : ℝ) : |σ₁| = 1 → _ →
gmcMassMoment P M _ p =
_ * gmcMassMoment P M _ p := fun h₁ =>  show ∀ (h₂ : |σ₂| = 1), gmcMassMoment P M (gmcSubSquare s σ₁ σ₂) _ = ENNReal.ofReal _ * gmcMassMoment P M _ _ by
            intro h₂
            have h := gmc_affine_openSet_moment_scale (a := (⟨σ₁ * s / 2, σ₂ * s / 2⟩ : ℂ)) (c := 1 / 2) (R := 2 * s) γ hγ hX hγ2 (by norm_num) hM (isOpen_gmcOpenSquare s) (by norm_num) (by linarith) (by grind [norm_gmcSubSquare_center]) (gmcOpenSquare_subset_closedBall s) (4 / γ ^ 2) (by linarith)
            rw [gmc_critical_exponent_eq_two hγ.ne', show ((1 : ℝ) / 2) ^ (2 : ℝ) = 1 / 4 by norm_num] at h
            assumption 
      by_contra hfin
      set E : ℝ≥0∞ := gmcMassMoment P M _ p with hEdef
      have hEfin  := hfin
      have hmeasT (σ₁ σ₂ : ℝ)  := (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
           (hTmeas σ₁ σ₂)).pow_const p
      -- the sum of the four subsquare moments equals the square moment
      have hsumE : ∫⁻ ω,  M ω T₁ ^ p + M ω T₂ ^ p + M ω T₃ ^ p + M ω T₄ ^ p  ∂P = E := by
        rw [lintegral_add_right' _ (hmeasT 1 _), lintegral_add_right' _ (hmeasT _ _),
          lintegral_add_right' _ (hmeasT _ 1)]
        change gmcMassMoment P M T₁ p + gmcMassMoment P M T₂ p + gmcMassMoment P M T₃ p +
          gmcMassMoment P M T₄ p = E
        rw [hscale 1 1 abs_one abs_one, hscale _ 1 habsm1 abs_one, hscale _ _ habsm1 habsm1,
          hscale 1 _ abs_one habsm1, ← add_mul, ← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      -- strict superadditivity on the almost sure event of positive subsquare masses
      have hgmeas : AEMeasurable (fun ω => (M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄) ^ p) P := by
        have hm := fun σ₁ σ₂ => gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
          (hTmeas σ₁ σ₂)
        exact ((((hm 1 1).add (hm _ 1)).add (hm _ _)).add (hm 1 _)).pow_const p
      have hlt := lintegral_strict_mono (IsProbabilityMeasure.ne_zero P) hgmeas
        (by rwa [hsumE]) (by
          filter_upwards [hpos] with ω ⟨h1, h2, h3, h4⟩
          have hfinω  := hM.1 ω
          have t1 : M ω T₁ ≠ ⊤ := measure_ne_top _ _
          have t2 : M ω T₂ ≠ ⊤ := measure_ne_top _ _
          have t3 : M ω T₃ ≠ ⊤ := measure_ne_top _ _
          have t4 : M ω T₄ ≠ ⊤ := measure_ne_top _ _
          have hreal := rpow_four_sum_gt_sum_of_pos _ (ENNReal.toReal_pos h1.ne' t1) (ENNReal.toReal_pos h2.ne' t2) (ENNReal.toReal_pos h3.ne' t3) (ENNReal.toReal_pos h4.ne' t4) hp1
          have hpowE t : t ≠ ⊤ → t ^ p = ENNReal.ofReal (t.toReal ^ p) := by
            grind [ENNReal.ofReal_rpow_of_nonneg, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
          rw [hpowE _ t1, hpowE _ t2, hpowE _ t3, hpowE _ t4, hpowE _ (by
              simp), show (M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄).toReal =
              (M ω T₁).toReal + (M ω T₂).toReal + (M ω T₃).toReal + (M ω T₄).toReal by
              rw [ENNReal.toReal_add (by simp) t4,
                ENNReal.toReal_add (by simp) t3,
                ENNReal.toReal_add t1 t2],
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hreal)).mpr hreal)
      rw [hsumE] at hlt
      have hle : ∫⁻ ω, (M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄) ^ p ∂P ≤ E := by
        apply lintegral_mono
        intro ω
        exact ENNReal.rpow_le_rpow ((show ∀ ω, M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄ ≤ M ω _ by
            intro ω
            rw [← show M ω _ = M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄ by
                rw [measure_union (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨gmcSubSquare_disjoint_im  s 1, (gmcSubSquare_disjoint_re s 1).symm⟩,
                    (gmcSubSquare_disjoint_re s _).symm⟩) (hTmeas 1 _),
                  measure_union (Set.disjoint_union_left.mpr ⟨gmcSubSquare_disjoint_re  s _, gmcSubSquare_disjoint_im s _⟩) (hTmeas _ _),
                  measure_union (gmcSubSquare_disjoint_re  s 1) (by measurability)]]
            gcongr) ω) hp0
      grind 
  simp_all

include hp

/-- Every bounded set has finite moments of every nonnegative order below `4/γ²`. -/
theorem gmc_bounded_moment_lt_top {O : Set ℂ} (hO : Bornology.IsBounded O) (hp0 : 0 ≤ p) :
    gmcMassMoment P M O p < ⊤ := by
  let _  := hX.1
  rcases le_or_gt p 1 with hp1 | hp1
  · have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    exact (gmc_mass_subunit_moment_bound γ hX hM O hp0 hp1).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, measure_lt_top ..⟩)
  -- cover the closure by finitely many small disks
  obtain ⟨t, -, htfin, hcover⟩ := finite_cover_balls_of_compact hO.isCompact_closure (by norm_num : (0 : ℝ) < 1 / 16)
  set S : Finset ℂ := htfin.toFinset with hS
  have hOS : O ⊆ ⋃ c ∈ S, Metric.ball c (1 / 16) := by
    intro x hx
    simpa [hS] using  hcover (subset_closure hx) 
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have hOe : O = ∅ := by
      rw [hSe] at hOS
      simpa using hOS
    subst hOe
    unfold gmcMassMoment
    simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < p)]
  have hpoint ω : M ω O ^ p ≤ _ *
      ∑ c ∈ S, M ω (Metric.ball c (1 / 16)) ^ p := LE.le.trans (by
                                                     apply ENNReal.rpow_le_rpow _ hp0
                                                     exact (measure_mono hOS).trans (measure_biUnion_finset_le ..)) (ennreal_finset_sum_rpow_le_card_rpow_sum p S hSne _ hp0)
  have hmeas : ∀ c ∈ S, AEMeasurable (fun ω => M ω (Metric.ball c (1 / 16)) ^ p) P :=
    fun c _ => (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      Metric.isOpen_ball.measurableSet).pow_const _
  exact rfl.trans_lt (((lintegral_mono hpoint).trans_eq (by
rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum S hmeas),
lintegral_finsetSum' S hmeas]
rfl)).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 (ENNReal.natCast_ne_top _))
(ENNReal.sum_lt_top.mpr fun c _ =>
gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM p c _ (by norm_num) (by norm_num) hp)))

end DOZZ.Proofs
