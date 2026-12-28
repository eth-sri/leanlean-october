module

public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.ShiftEquations.TwoPole.Frame
import DOZZ.GMC.Moments.WeightedCutoffSubunit
import DOZZ.GMC.SharpMoments.WeightedLocalRange
import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
import DOZZ.ShiftEquations.PoleSubtracted.CutoffGood
import DOZZ.ShiftEquations.PoleSubtracted.CutoffHolomorphic
import DOZZ.ShiftEquations.PoleSubtracted.CutoffIdentity
public import DOZZ.ShiftEquations.Strip.CoulombBounds
import DOZZ.ShiftEquations.PoleSubtracted.Masses
import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.ShiftEquations.PoleSubtracted.CutoffIncrements
public import DOZZ.ShiftEquations.PoleSubtracted.Tilt
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- **Cauchy bounds on a rectangle** around a point of the interval. -/
theorem exists_rectangle_cauchy_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    (x₀ : Ioo (-2 * η - δ) (1 / γ)) :
    ∃ ρ h K κ , 0 < ρ ∧ 0 < h ∧ 0 ≤ K ∧ 0 < κ ∧ -2 * η - δ < x₀ - ρ ∧
      x₀ + ρ < 1 / γ ∧ ∀ z : ℂ, |z.re - x₀| < ρ → |z.im| < h → ∀ n ,
        ‖poleSubtractedCutoff P Xc M γ η (n + 1) z -
            poleSubtractedCutoff P Xc M γ η n z‖ ≤ K * Real.exp (-κ * n) := by
  obtain ⟨x, hx1, hx2⟩ := x₀
  set ρ : ℝ := min (x - (-2 * η - δ)) (1 / γ - x) / 2 with hρ
  have hlo : -2 * η - δ < x - ρ := by
    grind
  have hhi : x + ρ < 1 / γ := by
    grind
  obtain ⟨C, κ, hC, hκ, hb⟩ :=
     show ∃ C κ , 0 ≤ C ∧ 0 < κ ∧ ∀ z : ℂ, z.re ∈ Icc (x - ρ) (x + ρ) → ∀ n : ℕ, ‖poleSubtractedCutoff P Xc M γ η (n + 1) z - poleSubtractedCutoff P Xc M γ η n z‖ ≤ Real.exp ((n + 1 : ℕ) * z.im ^ 2 / 2) * ‖1 - z / γ‖ * (C * Real.exp (-κ * n)) by
      obtain ⟨C, κ, hC, hκ, hint⟩ :=
         show ∃ C κ , 0 ≤ C ∧ 0 < κ ∧ ∀ a ∈ Icc (x - ρ) (x + ρ), ∀ n : ℕ, Integrable _ P ∧ ∫ ω, Real.exp _ * ((baseMassReal M γ η _ ω - baseMassReal M γ η n ω) * (baseMassReal M γ η _ ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ))) ∂P ≤ C * Real.exp (-κ * n) by
          obtain ⟨C, κ, hC, hκ, hbound⟩ :=
            exists_lintegral_cutoffIncrement_le hX hγ hγ2 hM hW hlo hhi
          refine ⟨C, κ, hC, hκ, fun a ha n => ?_⟩
          have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
          have hnonneg : 0 ≤ᵐ[P] fun ω => Real.exp (a * Xc ω 0 (n + 1 : ℕ) -
              (n + 1 : ℕ) * a ^ 2 / 2) *
              ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
                (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ))) := by
            filter_upwards [hgood] with ω hω
            have hB := hω.localMassReal_pos.trans_le (hω.localMassReal_le hγ n)
            have hB' := hB.trans_le (hω.baseMassReal_le_succ hγ n)
            exact mul_nonneg (by positivity)
              (mul_nonneg (sub_nonneg.2 (hω.baseMassReal_le_succ hγ n)) (by positivity))
          have hfac ω : ENNReal.ofReal (Real.exp (a * Xc ω 0 (n + 1 : ℕ) -
              (n + 1 : ℕ) * a ^ 2 / 2) *
              ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
                (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ)))) =
              ENNReal.ofReal (Real.exp (a * Xc ω 0 (n + 1 : ℕ) - (n + 1 : ℕ) * a ^ 2 / 2)) *
                incrementFunctional γ η (-a / γ) n (M ω) := by
            simp [incrementFunctional, ← baseMassReal_eq, ENNReal.ofReal_mul (Real.exp_pos _).le]
          have hmeas : AEStronglyMeasurable (fun ω => Real.exp (a * Xc ω 0 (n + 1 : ℕ) -
              (n + 1 : ℕ) * a ^ 2 / 2) *
              ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
                (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ)))) P := by
            have hB := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η n
            have hB' := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η (n + 1)
            have hXm : AEMeasurable _ P :=
              (measurable_circleAverage_origin hXc (n + 1)).aemeasurable
            fun_prop
          have hlin : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 (n + 1 : ℕ) -
              (n + 1 : ℕ) * a ^ 2 / 2) *
              ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
                (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ)))) ∂P ≤
              ENNReal.ofReal (C * Real.exp (-κ * n)) := by
            simp_rw [hfac]
            rw [lintegral_circleTilt _ hX hγ hγ2 hM hXc a (by
                have hT' := (measurable_cutoffTiltedMass γ η 0 (n + 1)).ennreal_toReal
                have hT := (measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal
                apply ENNReal.measurable_ofReal.comp <;> fun_prop)]
            have hae : ∀ᵐ ω ∂P, incrementFunctional γ η (-a / γ) n
                ((M ω).withDensity (circleTiltDensity γ a (n + 1))) =
                (cutoffTiltedMass γ η a (n + 1) (M ω) - cutoffTiltedMass γ η a n (M ω)) *
                  (cutoffTiltedMass γ η a (n + 1) (M ω) ^ (-a / γ) +
                    cutoffTiltedMass γ η a n (M ω) ^ (-a / γ)) := by
              filter_upwards [hgood] with ω hω
              rw [incrementFunctional, cutoffTiltedMass_withDensity γ η _ a (le_refl _),
                cutoffTiltedMass_withDensity γ η _ a (Nat.le_succ n)]
              exact ofReal_sub_mul_rpow_add_rpow
                (hω.1.trans_le (localMass_le_cutoffTiltedMass γ η n a))
                (monotone_cutoffTiltedMass γ η a _ (Nat.le_succ n))
                (hω.cutoffTiltedMass_lt_top hγ a _).ne _
            rw [lintegral_congr_ae hae]
            grind
          refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).2
            (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
          rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin 
      refine ⟨C, κ, hC, hκ, fun z hz n => ?_⟩
      have hzH  := lt_of_lt_of_le hlo hz.1
      rw [poleSubtractedCutoff_eq_cutoffFamily, poleSubtractedCutoff_eq_cutoffFamily,
        ← (show EqOn (cutoffFamily P Xc M γ η (n + 1) n) (cutoffFamily P Xc M γ η n n) (cutoffHalfPlane η δ) by
          set x₀ : ℝ := -2 * η - δ + 1 with hx₀
          have hx₀H : ((x₀ : ℝ) : ℂ) ∈ cutoffHalfPlane η δ := by
            change -2 * η - δ < _
            simp_all
          have hreal (x : ℝ) : _ →
   cutoffFamily P Xc M γ η (n + 1) n x = cutoffFamily P Xc M γ η n n x := fun hx => by
                   rw [cutoffFamily_ofReal P X hX γ hγ hγ2 M hM Xc hXc hW (Nat.le_succ n) hx,
                     cutoffFamily_ofReal P X hX γ hγ hγ2 M hM Xc hXc hW (le_refl n) hx]
          have hev : ∀ᶠ _ in 𝓝[≠] x₀,
              _ :=
            eventually_nhdsWithin_of_eventually_nhds
              ((lt_mem_nhds (by linarith)).mono fun t => hreal t)
          have htend : Tendsto (fun t : ℝ => _) (𝓝[≠] x₀) (𝓝[≠] ((x₀ : ℝ) : ℂ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun t ht => by
                simpa using ht)
          exact (((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW
        (Nat.le_succ n)).1).analyticOnNhd (isOpen_cutoffHalfPlane η δ)).eqOn_of_preconnected_of_frequently_eq (((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW
                                                 (le_refl n)).1).analyticOnNhd (isOpen_cutoffHalfPlane η δ))  (convex_halfSpace_re_gt _).isPreconnected  hx₀H
            (htend.frequently hev.frequently)) hzH]
      obtain ⟨hgi, hgle⟩ := hint z.re hz n
      unfold cutoffFamily
      rw [← integral_sub ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW
                (le_refl _)).2 z hzH) ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW
                    (Nat.le_succ n)).2 z hzH)]
      exact ((norm_integral_le_of_norm_le (hgi.const_mul _) (by
          filter_upwards [ ae_cutoffGood P X hX γ hγ hγ2 M hM hW ] with ω hω
          rw [cutoffIntegrand_succ_sub]
          set B' := baseMassReal M γ η _ ω
          set B := baseMassReal M γ η n ω
          have hpow := norm_ofReal_cpow_sub_ofReal_cpow_le (w := 1 - z / γ) (hω.localMassReal_pos.trans_le (hω.localMassReal_le hγ n)) (hω.baseMassReal_le_succ hγ n)
          rw [re_one_sub_div, show 1 - z.re / γ - 1 = -z.re / γ by ring] at hpow
          rw [norm_mul, show ‖Complex.exp _‖ =
              Real.exp (( n + 1  : ℕ) * z.im ^ 2 / 2) * Real.exp (z.re * Xc ω 0 ( n + 1  : ℕ) - ( n + 1  : ℕ) * z.re ^ 2 / 2) by
              rw [Complex.norm_exp, re_cutoffExponent, ← Real.exp_add]
              ring_nf]
          exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))).trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hgle (by positivity)) 
  set h : ℝ := min 1 (κ / 2) with hh
  set W : ℝ := 1 + (|x| + ρ + 1) / γ with hWdef
  refine ⟨ρ, h, W * C * Real.exp (κ / 4), 3 * κ / 4, by positivity, by positivity,
    by positivity, by linarith, hlo, hhi, fun z hzre hzim n => ?_⟩
  have hz : z.re ∈ Icc (x - ρ) (x + ρ) := by
    grind
  refine (hb z hz n).trans ?_
  have him1  := hzim.le.trans (min_le_left _ _)
  have him2  := hzim.le.trans (min_le_right _ _)
  have himsq : z.im ^ 2 ≤ κ / 2 := by
    rw [← sq_abs]
    exact ((sq _).trans_le (mul_le_mul him1 him2 (abs_nonneg _) zero_le_one)).trans_eq (one_mul _)
  have hexp : Real.exp ((n + 1 : ℕ) * z.im ^ 2 / 2) ≤
      Real.exp (κ / 4) * Real.exp (κ / 4 * n) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left himsq hn
    grind
  have hnorm : ‖1 - z / γ‖ ≤ W := by
    have hzn : ‖z‖ ≤ |x| + ρ + 1 := by
      grind [Complex.norm_le_abs_re_add_abs_im]
    exact ((norm_sub_le _ _).trans_eq (by rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ])).trans (by
            rw [hWdef]
            gcongr)
  calc _
      ≤  Real.exp (κ / 4) * Real.exp (κ / 4 * n)  * W * (C * Real.exp (-κ * n)) := by
        gcongr
    _ = _ := by
        rw [show Real.exp (-(3 * κ / 4) * n) = Real.exp (κ / 4 * n) * Real.exp (-κ * n) by
          rw [← Real.exp_add]
          ring_nf]
        ring

/-- After subtracting the two local masses, the real observable of [KRV, Lemma 10.3] extends
holomorphically to a neighborhood of the entire interval of that lemma. The last conjunct records
the compact-uniform Cauchy decay of the limit-chaos analytic approximants; the corrected Markov
threshold (erratum K4, see docs/ERRATA-AND-DEVIATIONS.md) is part of this assertion. -/
theorem poleSubtractedObservable_holomorphic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {γ η δ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (hM : IsGMCOf P X γ M) (hWindow : TwoPoleWindow γ η δ) :
    ∃ V , IsOpen V ∧
      (∀ x , -2 * η - δ < x ∧ x < 1 / γ → (x : ℂ) ∈ V) ∧
      ∃ F , DifferentiableOn ℂ F V ∧
        (∀ x , -2 * η - δ < x ∧ x < 1 / γ →
          F x =
            (poleSubtractedObservable P M γ η x : ℂ)) ∧
        (∀ n , DifferentiableOn ℂ
          (poleSubtractedCutoff P Xc M γ η n) V) ∧
        TendstoLocallyUniformlyOn (poleSubtractedCutoff P Xc M γ η) F atTop V ∧
          ∀ K , IsCompact K → K ⊆ V →
            ∃ C κ , 0 ≤ C ∧ 0 < κ ∧
              ∀ n , ∀ z ∈ K,
                ‖poleSubtractedCutoff P Xc M γ η (n + 1) z -
                    poleSubtractedCutoff P Xc M γ η n z‖ ≤
                  C * Real.exp (-κ * n) := by
  set F : ℕ → ℂ → ℂ := poleSubtractedCutoff P Xc M γ η with hFdef
  choose ρ hgt Kb κ hρ hhgt hKb hκ hlo _ hbound using (exists_rectangle_cauchy_bound P X hX γ hγ hγ2 M hM Xc hXc hWindow)
  set R : Ioo _ (1 / γ) → Set ℂ :=
    fun x₀ => {z  | |z.re - x₀| < ρ x₀ ∧ |z.im| < hgt x₀} with hRdef
  have hRopen x₀ : IsOpen (R x₀) := (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
                    continuous_const).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im)
                      continuous_const)
  set V : Set ℂ := ⋃ x₀, R x₀ with hVdef
  have hVopen  := isOpen_iUnion hRopen
  have hmemR (x : ℝ) : ∀ hx : _ < x ∧ x < _, (x : ℂ) ∈ R ⟨x, hx⟩ := fun hx => by
           grind [Complex.ofReal_re, Complex.ofReal_im]
  have hr1 x₀ : Real.exp (-_) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (hκ x₀))
  have hgeom x₀ : ∀ z ∈ R x₀, ∀ n : ℕ,
      dist (F n z) (F (n + 1) z) ≤ Kb x₀ * Real.exp (-κ x₀) ^ n := by
    grind [dist_comm, dist_eq_norm, Real.exp_nat_mul, mul_comm]
  set Flim : ℂ → ℂ := fun z => limUnder atTop (fun n => F n z) with hFlim
  have hlim : ∀ z _, Tendsto _ atTop (𝓝 (Flim z)) := fun z hz =>
    tendsto_nhds_limUnder ((show ∀ z ∈ V, ∃ L, Tendsto (fun n => F n z) atTop _ by
      intro z hz
      obtain ⟨x₀, hz⟩ := mem_iUnion.1 hz
      exact cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric _ _ (hr1 x₀) (hgeom x₀ z hz))) z hz)
  have hFdiff : ∀ n, DifferentiableOn ℂ (F n) V := fun n => by
    have h1 := (differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hWindow
      (le_refl n)).1
    rw [← poleSubtractedCutoff_eq_cutoffFamily] at h1
    exact h1.mono (by
        intro z hz
        obtain ⟨x₀, hz⟩ := mem_iUnion.1 hz
        have h1 := hz.1
        rw [abs_lt] at h1
        change -2 * η - δ < z.re
        grind)
  have hTLU : TendstoLocallyUniformlyOn F Flim atTop V := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨x₀, hzR⟩ := mem_iUnion.1 hz
    refine ⟨R x₀, mem_nhdsWithin_of_mem_nhds ((hRopen x₀).mem_nhds hzR), ?_⟩
    filter_upwards [(show Tendsto (fun n  => Kb x₀ * Real.exp (-κ x₀) ^ n /
        (1 - Real.exp (-κ x₀))) atTop _ by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (hr1 x₀)).const_mul _).div_const _)).eventually (gt_mem_nhds hε)] with n hn y hy
    rw [dist_comm]
    exact ((fun x₀ z hz =>
dist_le_of_le_geometric_of_tendsto _ _ (hr1 x₀) (hgeom x₀ z hz)
(hlim z (mem_iUnion.2 ⟨x₀, hz⟩))) x₀ y hy n).trans_lt hn
  refine ⟨V, hVopen, fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hmemR x hx⟩, Flim,
    hTLU.differentiableOn (Eventually.of_forall hFdiff) hVopen, ?_, hFdiff, hTLU, ?_⟩
  · intro x hx
    have hlim : Tendsto (fun n : ℕ => poleSubtractedCutoff P Xc M γ η n (x : ℂ)) atTop (𝓝 (Flim ↑x)) := (hlim x (mem_iUnion.2 ⟨⟨x, hx⟩, hmemR x hx⟩))
    set w : ℝ := 1 - x / γ with hw
    set E : ℕ → ℝ := fun n => ∫ ω,  (cutoffTiltedMass γ η x n (M ω)).toReal ^ w -
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w  ∂P with hEdef
    simp_rw [(fun n => by
  rw [poleSubtractedCutoff_eq_cutoffFamily,
  cutoffFamily_ofReal P X hX γ hγ hγ2 M hM Xc hXc hWindow (le_refl n) hx.1] : ∀ n : ℕ, poleSubtractedCutoff P Xc M γ η n x =  E n )] at hlim
    have hE  := (Complex.continuous_re.tendsto (Flim ↑x)).comp hlim
    have him : (Flim ↑x).im = 0 := by
      have h := (Complex.continuous_im.tendsto (Flim ↑x)).comp hlim
      simp only [Function.comp_def] at h
      simp_all
    have hxQ : x < Q γ := by
      have : 1 / γ < Q γ := by
        rw [Q]
        have : 1 / γ < 2 / γ := by
          rw [div_lt_div_iff_of_pos_right hγ]
          norm_num
        linarith
      linarith
    have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hWindow
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => (cutoffTiltedMass γ η x n (M ω)).toReal ^ w -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w) atTop
        (𝓝 ((poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w -
          (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w)) := by
      filter_upwards [hgood,  ae_totalMass_lt_top_of_lt γ hX hγ hγ2 hM hWindow hxQ ] with ω hω hT
      exact (((ENNReal.tendsto_toReal hT.ne).comp (by
          have hFm : Measurable fun x => _ * poleWeight γ η x :=
            (measurable_zeroTilt γ x).mul (measurable_poleWeight γ η)
          have hae : ∀ᵐ x ∂(M ω), x ≠ 0 := by
            rw [ae_iff]
            simpa using hω.2.2
          rw [show poleTotalMass γ x _ _ (M ω) =
              ⨆ n, cutoffTiltedMass γ η x n (M ω) by
              have h1 : ∀ n, cutoffTiltedMass γ η x n ((M ω) : Measure ℂ) = ∫⁻ x, (cutoffRegion n).indicator
                  _ x ∂((M ω) : Measure ℂ) := fun n =>
                (lintegral_indicator (measurableSet_cutoffRegion n) _).symm
              simp_rw [h1]
              rw [← lintegral_iSup (fun n => hFm.indicator (measurableSet_cutoffRegion n)) fun n m hnm =>
               Set.indicator_le_indicator_of_subset (cutoffRegion_mono hnm) fun _ => zero_le,
                poleTotalMass_eq]
              refine lintegral_congr_ae ?_
              filter_upwards [hae] with x hx
              obtain ⟨N, hN⟩ : ∃ N, x ∈ cutoffRegion N := by
                have : x ∈ ⋃ n, cutoffRegion n := by
                  rw [show ⋃ n, cutoffRegion n = {0}ᶜ by
                      ext x
                      simp
                      constructor
                      · rintro ⟨n, hn⟩ hx0
                        exact (norm_pos_iff.mp (norm_pos_of_mem_cutoffRegion _ hn)) hx0
                      · intro hx0
                        obtain ⟨n, hn⟩ := exists_nat_ge (-Real.log ‖x‖)
                        refine ⟨n, ?_⟩
                        change Real.exp _ ≤ _
                        rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr hx0)]
                        linarith]
                  assumption
                simpa using this
              refine le_antisymm (le_iSup_of_le N ?_) (iSup_le fun n => Set.indicator_le_self' ?_ x)
              · rw [Set.indicator_of_mem hN]
              simp]
          exact tendsto_atTop_iSup (monotone_cutoffTiltedMass γ η x ((M ω) : Measure ℂ)))).rpow_const (Or.inl (ENNReal.toReal_pos (hω.1.trans_le ((localMass_le_cutoffTiltedMass γ η 0 x).trans
                                                                         (cutoffTiltedMass_le_totalMass γ η 0 x))).ne' hT.ne).ne')).sub_const _
    have hint n : Integrable (fun ω => _ ^ w -
 _ ^ w) P := (by
           refine (integrable_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x n
           (measurable_realCutoffFunctional γ η x n)
           (integrable_cutoffReal P X hX γ hγ hγ2 M hM Xc hXc hWindow (le_refl n) hx.1)).congr (Eventually.of_forall fun ω => ?_)
           exact realCutoffFunctional_withDensity γ η x (le_refl n) _)
    have hmonoT : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≤ j →
        0 < (cutoffTiltedMass γ η x i (M ω)).toReal ∧
          (cutoffTiltedMass γ η x i (M ω)).toReal ≤ (cutoffTiltedMass γ η x j (M ω)).toReal := by
      filter_upwards [hgood] with ω hω i j hij
      exact ⟨ENNReal.toReal_pos (hω.1.trans_le (localMass_le_cutoffTiltedMass γ η i x)).ne'
        (hω.cutoffTiltedMass_lt_top hγ x i).ne, ENNReal.toReal_mono (hω.cutoffTiltedMass_lt_top hγ x j).ne
                                            (monotone_cutoffTiltedMass γ η x _ hij)⟩
    apply Complex.ext
    · rw [Complex.ofReal_re, poleSubtractedObservable, ← show ∫ ω,  (poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w  ∂P = (Flim ↑x).re by
          rcases le_or_gt 0 w with hw0 | hw0
          · refine (integrable_integral_eq_of_monotone hint hconv hE ?_).2
            filter_upwards [hmonoT] with ω hω i j hij
            exact sub_le_sub_right (Real.rpow_le_rpow (by positivity) (hω i j hij).2 hw0) _
          · refine (integrable_integral_eq_of_antitone hint hconv hE ?_).2
            filter_upwards [hmonoT] with ω hω i j hij
            grind [sub_le_sub_right, Real.rpow_le_rpow_of_nonpos]]
    assumption
  · intro Kc hKc hKV
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover R hRopen hKV
    have hsum : 0 ≤ ∑ i ∈ t, 1 / κ i :=
      Finset.sum_nonneg fun i _ => (one_div_pos.2 (hκ i)).le
    refine ⟨∑ i ∈ t, Kb i, 1 / (1 + ∑ i ∈ t, 1 / κ i),
      Finset.sum_nonneg fun i _ => hKb i, by positivity, fun n z hz => ?_⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
    have hκmin : 1 / (1 + ∑ j ∈ t, 1 / κ j) ≤ κ i := by
      have h1  :=
        Finset.single_le_sum (fun j _ => (one_div_pos.2 (hκ j)).le) hi
      rw [div_le_iff₀ (by linarith)]
      have h2  := mul_one_div_cancel (hκ i).ne'
      nlinarith [hκ i]
    exact (hbound i z hzi.1 hzi.2 n).trans (by
            apply mul_le_mul (Finset.single_le_sum (fun j _ => hKb j) hi) _ (by positivity)
              (Finset.sum_nonneg fun j _ => hKb j)
            apply Real.exp_le_exp.2
            nlinarith)

end DOZZ.Proofs
