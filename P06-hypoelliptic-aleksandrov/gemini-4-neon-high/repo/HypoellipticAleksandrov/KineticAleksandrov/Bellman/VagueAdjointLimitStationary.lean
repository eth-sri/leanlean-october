module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AnnularNormalizationBounds
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.VagueAdjointLimitScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.VagueCompactnessExhaustion
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.Geometry
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.RadialMeasuresComparison
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.CompactlySupported
import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDisintegrationLogFactorization
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

section
open Set
/-- One smooth radial cutoff equals one on the unit annulus and avoids the origin. -/
theorem exists_bellman_annular_cutoff :
    ∃ chi : (ℝ × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4} ∧
      (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) ∧
      (∀ q, 1 ≤ bellmanGauge q → bellmanGauge q ≤ 2 → chi q = 1) ∧
      (∃ chi0 : ℝ → ℝ, ∀ q, chi q = chi0 (bellmanGauge q)) := by
  obtain ⟨psi, hp, _hpc, hps, hpr, hp1⟩ := SectionTwo.exists_smooth_cutoff
    (C := Icc (1 : ℝ) 64) (V := Ioo (1 / 64 : ℝ) 4096) isCompact_Icc isOpen_Ioo
    (by intro x hx; constructor <;> linarith only [hx.1, hx.2])
  let chi : (ℝ × ℝ) → ℝ := psi ∘ bellmanGaugePower
  have hs : tsupport chi ⊆ bellmanGaugePower ⁻¹' tsupport psi :=
    fun _ hq => tsupport_comp_subset_preimage psi bellmanGaugePower_continuous hq
  have hb : tsupport chi ⊆ {q | bellmanGaugePower q ≤ 4096} := by
    intro q hq
    exact (hps (hs hq)).2.le
  have hcompact : HasCompactSupport chi :=
    (bellmanGaugePower_sublevel_isCompact 4096 (by norm_num)).of_isClosed_subset
      (isClosed_tsupport chi) hb
  refine ⟨chi, hp.comp bellmanGaugePower_contDiff, hcompact, ?_,
    fun q => hpr _, ?_, ?_⟩
  · intro q hq
    have hn := hps (hs hq)
    have he := bellmanGauge_pow_six q
    constructor
    · by_contra h
      have hh := le_of_not_gt h
      have hx := pow_le_pow_left₀ (bellmanGauge_nonneg q) hh 6
      rw [he] at hx
      norm_num at hx
      linarith only [hn.1, hx]
    · exact lt_of_pow_lt_pow_left₀ 6 (by norm_num : (0 : ℝ) ≤ 4) (by
        rw [he]
        norm_num
        exact hn.2)
  · intro q hq1 hq2
    apply hp1
    have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hq1 6
    have hu := pow_le_pow_left₀ (bellmanGauge_nonneg q) hq2 6
    rw [bellmanGauge_pow_six] at hl hu
    norm_num at hl hu
    exact ⟨hl, hu⟩
  · exact ⟨fun r => psi (r ^ 6), fun q => by
      change psi (bellmanGaugePower q) = psi (bellmanGauge q ^ 6)
      rw [bellmanGauge_pow_six]⟩
end

section
open Set MeasureTheory
/-- A compact ambient cutoff away from the origin remains compact on the punctured carrier. -/
theorem bellman_annular_test_compact (chi : (ℝ × ℝ) → ℝ) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4}) :
    HasCompactSupport (fun q : BellmanPuncturedPlane => chi q.val) := by
  apply bellman_test_compact_subtype hc
  intro q hq he
  have h := (hs hq).1
  rw [he] at h
  norm_num [bellmanGauge, bellmanGaugePower] at h

/-- The common cutoff has a finite strictly positive normalizing integral. -/
theorem bellman_annular_integral_pos (beta : ℝ) (mu : Measure BellmanPuncturedPlane)
    (hmu : IsBellmanRadon mu) (hn : mu ≠ 0) (hd : HasBellmanDensityDegree beta mu)
    (chi : (ℝ × ℝ) → ℝ) (hc : Continuous chi) (hcompact : HasCompactSupport chi)
    (hs : tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4})
    (hpos : ∀ q, 0 ≤ chi q) (hone : ∀ q, 1 ≤ bellmanGauge q →
      bellmanGauge q ≤ 2 → chi q = 1) :
    0 < ∫ q, chi q.val ∂mu := by
  let := hmu.1
  have hi : Integrable (fun q : BellmanPuncturedPlane => chi q.val) mu :=
    (hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (bellman_annular_test_compact chi hcompact hs)
  apply (integral_pos_iff_support_of_nonneg
    (fun q : BellmanPuncturedPlane => hpos q.val) hi).mpr
  have hm := bellmanUnitAnnulus_measure_ne_zero beta mu hn hd
  have hsupp : bellmanUnitAnnulus ⊆ Function.support
      (fun q : BellmanPuncturedPlane => chi q.val) := by
    intro q hq
    exact Function.mem_support.mpr (by rw [hone _ hq.1 hq.2]; norm_num)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hm) (measure_mono hsupp)

/-- Dividing by the proved positive annular mass gives integral one. -/
theorem bellman_annular_normalize (mu : Measure BellmanPuncturedPlane)
    (chi : (ℝ × ℝ) → ℝ) (hp : 0 < ∫ q, chi q.val ∂mu) :
    ∃ c : ℝ, 0 < c ∧ ∫ q, chi q.val ∂(ENNReal.ofReal c • mu) = 1 := by
  refine ⟨(∫ q, chi q.val ∂mu)⁻¹, inv_pos.mpr hp, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), smul_eq_mul,
    inv_mul_cancel₀ hp.ne']
end

section
open Set MeasureTheory
open scoped ENNReal NNReal
/-- A fixed radial cutoff normalizes every pair and uniformly controls every compact. -/
theorem bellman_pairs_annular_normalization (R : ℝ) (hR : 1 ≤ R)
    (beta : ℕ → ℝ) (mu eta : ℕ → Measure BellmanPuncturedPlane)
    (hp : ∀ n, IsBellmanAdjointPair 1 R (beta n) (mu n) (eta n))
    (hb : ∃ a b : ℝ, ∀ n, a ≤ beta n ∧ beta n ≤ b) :
    ∃ chi : (ℝ × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4} ∧
      (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) ∧
      (∀ q, 1 ≤ bellmanGauge q → bellmanGauge q ≤ 2 → chi q = 1) ∧
      (∃ chi0 : ℝ → ℝ, ∀ q, chi q = chi0 (bellmanGauge q)) ∧
      ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
        (∀ n, ∫ q, chi q.val ∂(ENNReal.ofReal (c n) • mu n) = 1) ∧
        ∀ K : Set BellmanPuncturedPlane, IsCompact K → ∃ C : ℝ≥0,
          ∀ n, (ENNReal.ofReal (c n) • mu n) K ≤ C ∧
            (ENNReal.ofReal (c n) • eta n) K ≤ C := by
  obtain ⟨chi, hchi, hc, hs, hr, hone, hrad⟩ := exists_bellman_annular_cutoff
  have hpos (n : ℕ) :=
    bellman_annular_integral_pos _ _ (hp n).1 (hp n).left_ne_zero
      (hp n).2.2.2.2.2.2.1 chi hchi.continuous hc hs (fun q => (hr q).1) hone
  have hn (n : ℕ) := bellman_annular_normalize (mu n) chi (hpos n)
  choose c hcp hcn using hn
  let nu (n : ℕ) := ENNReal.ofReal (c n) • mu n
  have hradnu (n : ℕ) : IsBellmanRadon (nu n) :=
    (hp n).1.smul _ ENNReal.ofReal_ne_top
  let (n : ℕ) : IsFiniteMeasureOnCompacts (nu n) := (hradnu n).1
  have hdeg (n : ℕ) : HasBellmanDensityDegree (beta n) (nu n) :=
    (hp n).2.2.2.2.2.2.1.smul _
  have hunit (n : ℕ) : nu n bellmanUnitAnnulus ≤ 1 := by
    have hi : Integrable (fun q : BellmanPuncturedPlane => chi q.val) (nu n) :=
      (hchi.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (bellman_annular_test_compact chi hc hs)
    have h := hi.measure_le_integral (Filter.Eventually.of_forall
      (fun q : BellmanPuncturedPlane => (hr q.val).1))
      (s := bellmanUnitAnnulus) (fun q hq => by rw [hone _ hq.1 hq.2])
    rw [hcn n, ENNReal.ofReal_one] at h
    exact h
  refine ⟨chi, hchi, hc, hs, hr, hone, hrad, c, hcp, hcn, ?_⟩
  intro K hK
  obtain ⟨C, hC⟩ := bellman_homogeneous_compact_bound beta nu hdeg hunit hb K hK
  let M : ℝ≥0 := ⟨R, zero_le_one.trans hR⟩
  refine ⟨C + M * C, ?_⟩
  intro n
  have hm : nu n K ≤ (C : ℝ≥0∞) + M * C :=
    (hC n).trans (le_add_right le_rfl)
  have hh := smul_le_smul_left (ENNReal.ofReal (c n)) (hp n).2.2.2.2.1
  have he : (ENNReal.ofReal (c n) • eta n) ≤ ENNReal.ofReal R • nu n := by
    simpa only [nu, smul_smul, mul_comm] using hh
  have heK := Measure.le_iff.mp he K hK.measurableSet
  rw [Measure.smul_apply, smul_eq_mul] at heK
  have heM :=
    ENNReal.ofReal_eq_coe_nnreal (zero_le_one.trans hR)
  rw [heM] at heK
  constructor
  · simpa only [ENNReal.coe_add, ENNReal.coe_mul] using hm
  · calc (ENNReal.ofReal (c n) • eta n) K ≤ (M : ℝ≥0∞) * nu n K := heK
      _ ≤ (M : ℝ≥0∞) * C := mul_le_mul_right (hC n) _
      _ ≤ (C : ℝ≥0∞) + M * C := le_add_left le_rfl
      _ = _ := by simp only [ENNReal.coe_add, ENNReal.coe_mul]
end

section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal NNReal
/-- Vague convergence tests every continuous function of compact support on the actual carrier. -/
def IsBellmanVagueLimit (mu : ℕ → Measure BellmanPuncturedPlane)
    (nu : Measure BellmanPuncturedPlane) : Prop :=
  ∀ f : BellmanPuncturedPlane → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∫ q, f q ∂mu n) atTop (𝓝 (∫ q, f q ∂nu))

/-- Uniform bounds on each compact give one common Radon subsequence for two measure lanes. -/
theorem bellman_radon_pair_subsequence (mu eta : ℕ → Measure BellmanPuncturedPlane)
    (hm : ∀ n, IsBellmanRadon (mu n)) (he : ∀ n, IsBellmanRadon (eta n))
    (hb : ∀ K : Set BellmanPuncturedPlane, IsCompact K → ∃ C : ℝ≥0,
      ∀ n, mu n K ≤ C ∧ eta n K ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ muinf etainf : Measure BellmanPuncturedPlane,
      IsBellmanRadon muinf ∧ IsBellmanRadon etainf ∧
      IsBellmanVagueLimit (fun n => mu (k n)) muinf ∧
      IsBellmanVagueLimit (fun n => eta (k n)) etainf := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  let m (b : Bool) (n : ℕ) : Measure BellmanPuncturedPlane := if b then eta n else mu n
  let (b : Bool) (n : ℕ) : IsFiniteMeasureOnCompacts (m b n) := by
    cases b
    · exact (hm n).1
    · exact (he n).1
  have hbound (b : Bool) (K : Set BellmanPuncturedPlane) (hK : IsCompact K) :
      ∃ C : ℝ≥0, ∀ n, m b n K ≤ C := by
    obtain ⟨C, hC⟩ := hb K hK
    refine ⟨C, ?_⟩
    intro n
    cases b
    · exact (hC n).1
    · exact (hC n).2
  obtain ⟨k, hk, ht⟩ := bellman_radon_family_subsequence m hbound
  obtain ⟨muinf, hmf, hmr, hmt⟩ := ht false
  obtain ⟨etainf, hef, her, het⟩ := ht true
  refine ⟨k, hk, muinf, etainf, ⟨hmf, hmr⟩, ⟨hef, her⟩, ?_, ?_⟩
  · intro f hf hfc
    exact hmt (⟨⟨f, hf⟩, hfc⟩ : C_c(BellmanPuncturedPlane, ℝ))
  · intro f hf hfc
    exact het (⟨⟨f, hf⟩, hfc⟩ : C_c(BellmanPuncturedPlane, ℝ))

/-- Bounded-degree homogeneous pairs have annular normalization and a simultaneous Radon limit. -/
theorem homogeneous_pairs_subsequence (R : ℝ) (hR : 1 ≤ R)
    (beta : ℕ → ℝ) (mu eta : ℕ → Measure BellmanPuncturedPlane)
    (hp : ∀ n, IsBellmanAdjointPair 1 R (beta n) (mu n) (eta n))
    (hb : ∃ a b : ℝ, ∀ n, a ≤ beta n ∧ beta n ≤ b) :
    ∃ chi : (ℝ × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4} ∧
      (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) ∧
      (∀ q, 1 ≤ bellmanGauge q → bellmanGauge q ≤ 2 → chi q = 1) ∧
      (∃ chi0 : ℝ → ℝ, ∀ q, chi q = chi0 (bellmanGauge q)) ∧
      ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
        (∀ n, ∫ q, chi q.val ∂(ENNReal.ofReal (c n) • mu n) = 1) ∧
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ muinf etainf : Measure BellmanPuncturedPlane,
          IsBellmanRadon muinf ∧ IsBellmanRadon etainf ∧
          IsBellmanVagueLimit (fun n => ENNReal.ofReal (c (k n)) • mu (k n)) muinf ∧
          IsBellmanVagueLimit (fun n => ENNReal.ofReal (c (k n)) • eta (k n)) etainf := by
  obtain ⟨chi, hchi, hc, hs, hr, hone, hrad, c, hcp, hcn, hbound⟩ :=
    bellman_pairs_annular_normalization R hR beta mu eta hp hb
  obtain ⟨k, hk, muinf, etainf, hmf, hef, hmt, het⟩ :=
    bellman_radon_pair_subsequence (fun n => ENNReal.ofReal (c n) • mu n)
      (fun n => ENNReal.ofReal (c n) • eta n)
      (fun n => (hp n).1.smul _ ENNReal.ofReal_ne_top)
      (fun n => (hp n).2.1.smul _ ENNReal.ofReal_ne_top) hbound
  exact ⟨chi, hchi, hc, hs, hr, hone, hrad, c, hcp, hcn, k, hk,
    muinf, etainf, hmf, hef, hmt, het⟩
end

section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported
/-- The pushforward characterization recovers the exact density-degree formula. -/
theorem bellman_degree_of_map_dilation (beta : ℝ) (mu : Measure BellmanPuncturedPlane)
    (hm : ∀ r : ℝ, ∀ hr : 0 < r,
      Measure.map (bellmanDilation r hr) mu = ENNReal.ofReal (r ^ (beta - 4)) • mu) :
    HasBellmanDensityDegree beta mu := by
  intro r hr E hE
  let D := bellmanDilationHomeomorph r hr
  have h := congrArg (fun nu : Measure BellmanPuncturedPlane => nu (D '' E)) (hm r hr)
  change (Measure.map D mu) (D '' E) = _ at h
  rw [Measure.map_apply D.measurable (D.measurableEmbedding.measurableSet_image.mpr hE),
    D.injective.preimage_image, Measure.smul_apply, smul_eq_mul] at h
  have hc : ENNReal.ofReal (r ^ (4 - beta)) * ENNReal.ofReal (r ^ (beta - 4)) = 1 := by
    rw [mul_comm]
    exact bellmanRadial_degreeFactors_cancel beta r hr
  calc mu (bellmanDilation r hr '' E) = 1 * mu (D '' E) := (one_mul _).symm
    _ = ENNReal.ofReal (r ^ (4 - beta)) *
        (ENNReal.ofReal (r ^ (beta - 4)) * mu (D '' E)) := by rw [← mul_assoc, hc]
    _ = ENNReal.ofReal (r ^ (4 - beta)) * mu E := by rw [← h]

/-- Vague limits of boundedly homogeneous measures retain the limiting density degree. -/
theorem bellman_vague_limit_degree (beta : ℕ → ℝ) (betaInf : ℝ)
    (mu : ℕ → Measure BellmanPuncturedPlane) (muInf : Measure BellmanPuncturedPlane)
    (hbeta : Tendsto beta atTop (𝓝 betaInf))
    (hd : ∀ n, HasBellmanDensityDegree (beta n) (mu n))
    (hrad : IsBellmanRadon muInf) (hv : IsBellmanVagueLimit mu muInf) :
    HasBellmanDensityDegree betaInf muInf := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  let := hrad.1
  apply bellman_degree_of_map_dilation
  intro r hr
  let D := bellmanDilationHomeomorph r hr
  let c := ENNReal.ofReal (r ^ (betaInf - 4))
  let : Measure.Regular (Measure.map D muInf) := Measure.Regular.map D
  let : IsFiniteMeasureOnCompacts (c • muInf) :=
    IsFiniteMeasureOnCompacts.smul muInf ENNReal.ofReal_ne_top
  change Measure.map D muInf = c • muInf
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [D.measurableEmbedding.integral_map, integral_smul_measure]
  have hleft := hv (fun q => f (D q)) (f.continuous.comp D.continuous)
    (f.hasCompactSupport.comp_homeomorph D)
  have hcoef : Tendsto (fun n => r ^ (beta n - 4)) atTop (𝓝 (r ^ (betaInf - 4))) :=
    (Real.continuous_const_rpow hr.ne').continuousAt.tendsto.comp
      (hbeta.sub_const 4)
  have hright := hcoef.mul (hv f f.continuous f.hasCompactSupport)
  have he (n : ℕ) : (∫ q, f (D q) ∂mu n) = r ^ (beta n - 4) * ∫ q, f q ∂mu n := by
    have hm := (hd n).map_dilation r hr
    change Measure.map D (mu n) = ENNReal.ofReal (r ^ (beta n - 4)) • mu n at hm
    rw [← D.measurableEmbedding.integral_map, hm, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]
  rw [show c.toReal = r ^ (betaInf - 4) from
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]
  exact tendsto_nhds_unique hleft (by simpa only [he] using hright)
end

section
open MeasureTheory Set
section
variable {lam Lam : ℝ} (alpha r : ℝ) (hr : 0 < r) (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam))

/-- Scaling only the radius transforms the product by its literal radial factor. -/
theorem bellman_radial_product_scale [IsFiniteMeasure pi] :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl
      (BellmanSphere × BellmanCoefficient lam Lam)))
      ((bellmanRadiusMeasure alpha).prod pi) =
      ENNReal.ofReal (r ^ (alpha - 2)) • ((bellmanRadiusMeasure alpha).prod pi) := by
  change Measure.map (Prod.map (bellmanRadialScale r hr) id) _ = _
  rw [← Measure.map_prod_map _ _ (bellmanRadialScale r hr).measurable measurable_id,
    Measure.map_id, map_bellmanRadiusMeasure_radialScale, Measure.prod_smul_left]

/-- The coefficient-weighted product has the same radial scaling factor. -/
theorem bellman_radial_weighted_product_scale [IsFiniteMeasure pi] :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl
      (BellmanSphere × BellmanCoefficient lam Lam)))
      (((bellmanRadiusMeasure alpha).prod pi).withDensity
        (fun w => ENNReal.ofReal w.2.2.val)) =
      ENNReal.ofReal (r ^ (alpha - 2)) •
        (((bellmanRadiusMeasure alpha).prod pi).withDensity
          (fun w => ENNReal.ofReal w.2.2.val)) := by
  have hf : Measurable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => ENNReal.ofReal w.2.2.val) := by
    fun_prop
  rw [bellman_map_withDensity _ _ _ hf, bellman_radial_product_scale,
    withDensity_smul_measure]
  rfl

end

section
variable {lam Lam : ℝ}

/-- Dilation of the projected point equals scaling its radius before projection. -/
theorem bellman_radial_projection_commute (r : ℝ) (hr : 0 < r) :
    bellmanDilation r hr ∘ (sphereRadialPoint (lam := lam) (Lam := Lam)) =
      sphereRadialPoint ∘ ((bellmanRadialScale r hr).prodCongr
        (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))) := by
  funext w
  apply Subtype.ext
  exact bellmanPlaneDilation_comp r w.1.val w.2.1.val

/-- The first radial measure has degree two plus alpha in the source convention. -/
theorem radialMu_densityDegree (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    HasBellmanDensityDegree (2 + alpha) (radialMu alpha pi) := by
  apply bellman_degree_of_map_dilation
  intro r hr
  unfold radialMu
  have hf := (continuous_sphereRadialPoint lam Lam).measurable
  have hd := (bellmanDilationHomeomorph r hr).measurable
  change Measurable (bellmanDilation r hr) at hd
  rw [Measure.map_map hd hf,
    bellman_radial_projection_commute,
    ← Measure.map_map hf ((bellmanRadialScale r hr).prodCongr
      (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))).measurable,
    bellman_radial_product_scale, Measure.map_smul _ hf.aemeasurable]
  have he : 2 + alpha - 4 = alpha - 2 := by ring
  rw [he]

/-- The second radial measure has the same degree despite its diffusion coefficient weight. -/
theorem radialEta_densityDegree (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    HasBellmanDensityDegree (2 + alpha) (radialEta alpha pi) := by
  apply bellman_degree_of_map_dilation
  intro r hr
  unfold radialEta
  have hf := (continuous_sphereRadialPoint lam Lam).measurable
  have hd := (bellmanDilationHomeomorph r hr).measurable
  change Measurable (bellmanDilation r hr) at hd
  rw [Measure.map_map hd hf,
    bellman_radial_projection_commute,
    ← Measure.map_map hf ((bellmanRadialScale r hr).prodCongr
      (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))).measurable,
    bellman_radial_weighted_product_scale, Measure.map_smul _ hf.aemeasurable]
  have he : 2 + alpha - 4 = alpha - 2 := by ring
  rw [he]
end

end

section
open MeasureTheory
/-- All measure-theoretic adjoint requirements hold before stationarity is established. -/
theorem radial_bellman_measure_properties (lam Lam alpha : ℝ) (_hlam : 0 < lam)
    (_hLam : lam ≤ Lam) (_ha : 0 < alpha) (_ha1 : alpha < 1)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsProbabilityMeasure pi] :
    IsBellmanRadon (radialMu alpha pi) ∧ IsBellmanRadon (radialEta alpha pi) ∧
      (radialMu alpha pi ≠ 0 ∨ radialEta alpha pi ≠ 0) ∧
      ENNReal.ofReal lam • radialMu alpha pi ≤ radialEta alpha pi ∧
      radialEta alpha pi ≤ ENNReal.ofReal Lam • radialMu alpha pi ∧
      HasBellmanDensityDegree (2 + alpha) (radialMu alpha pi) ∧
      HasBellmanDensityDegree (2 + alpha) (radialEta alpha pi) := by
  obtain ⟨hm, he⟩ := radial_bellman_measures_radon alpha pi
  obtain ⟨hlo, hhi⟩ := radial_bellman_measures_comparison alpha pi
  exact ⟨hm, he, Or.inl (radialMu_ne_zero alpha pi), hlo, hhi,
    radialMu_densityDegree alpha pi, radialEta_densityDegree alpha pi⟩
end

section
open Set MeasureTheory
/-- An annihilating sphere probability makes the actual radial measures stationary. -/
theorem radial_bellman_pair_stationary (lam Lam alpha : ℝ) (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (ha : 0 < alpha) (ha1 : alpha < 1)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsProbabilityMeasure pi]
    (hann : ∀ phi : (ℝ × ℝ) → ℝ, IsBellmanHomogeneous alpha phi →
      (∫ w, bellmanOperator w.2.val phi w.1.val ∂pi) = 0) :
    IsBellmanAdjointPair lam Lam (2 + alpha) (radialMu alpha pi) (radialEta alpha pi) := by
  obtain ⟨hm, he, hn, hlo, hhi, hdm, hde⟩ :=
    radial_bellman_measure_properties lam Lam alpha hlam hLam ha ha1 pi
  refine ⟨hm, he, hn, hlo, hhi, ?_, hdm, hde⟩
  intro zeta hz hc hs
  obtain ⟨⟨ht, htc, hts⟩, ⟨hv, hvc, hvs⟩⟩ :=
    bellman_radial_stationary_test_properties zeta hz hc hs
  let FT : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam) → ℝ :=
    fun w => w.1.val ^ (1 - alpha) *
      ((sphereRadialPoint w).val.2 * bellmanDx zeta (sphereRadialPoint w).val)
  let FV : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam) → ℝ :=
    fun w => w.1.val ^ (1 - alpha) *
      (w.2.2.val * bellmanDvv zeta (sphereRadialPoint w).val)
  have hFT : Integrable FT (bellmanPositiveTimeVolume.prod pi) := by
    simpa only [one_mul] using bellman_radial_test_integrable alpha pi
      (fun q => q.2 * bellmanDx zeta q) ht htc hts (fun _ => 1) continuous_const
  have hFV : Integrable FV (bellmanPositiveTimeVolume.prod pi) :=
    bellman_radial_test_integrable alpha pi (bellmanDvv zeta) hv hvc hvs
      (fun w => w.2.val) (continuous_subtype_val.comp continuous_snd)
  have hMT : (∫ q, q.val.2 * fderiv ℝ zeta q.val (1, 0) ∂radialMu alpha pi) =
      ∫ w, FT w ∂bellmanPositiveTimeVolume.prod pi :=
    integral_radialMu alpha pi (fun q => q.val.2 * bellmanDx zeta q.val)
      (ht.comp continuous_subtype_val)
  have hMV : (∫ q, fderiv ℝ (fun z => fderiv ℝ zeta z (0, 1)) q.val (0, 1)
      ∂radialEta alpha pi) = ∫ w, FV w ∂bellmanPositiveTimeVolume.prod pi :=
    integral_radialEta alpha pi (fun q => bellmanDvv zeta q.val)
      (hv.comp continuous_subtype_val) hlam.le
  rw [hMT, hMV, ← integral_add hFT hFV,
    integral_prod_symm (fun w => FT w + FV w) (hFT.add hFV)]
  have hLift : IsBellmanHomogeneous alpha (lift alpha zeta) :=
    (bellman_test_lift alpha ha ha1 zeta (hz.of_le (by norm_num)).contDiffOn hc hs).1
  calc
    (∫ w, ∫ r, FT (r, w) + FV (r, w) ∂bellmanPositiveTimeVolume ∂pi) =
        ∫ w, bellmanOperator w.2.val (lift alpha zeta) w.1.val ∂pi := by
      apply integral_congr_ae
      apply ae_of_all
      intro w
      exact (bellman_lift_operator_integral alpha zeta hz hc hs w.1.val w.1.ne_zero
        w.2.val).symm
    _ = 0 := hann (lift alpha zeta) hLift
end

section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal NNReal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Nonnegative compact tests control the mass of every compact subset. -/
theorem bellman_compact_measure_le_of_positive_tests (mu nu : Measure X)
    [IsFiniteMeasureOnCompacts mu] [IsFiniteMeasureOnCompacts nu] [nu.OuterRegular]
    (ht : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂mu ≤ ∫ x, f x ∂nu)
    {K : Set X} (hK : IsCompact K) : mu K ≤ nu K := by
  refine ENNReal.le_of_forall_pos_le_add fun eps heps hnu => ?_
  have hnuK : nu K ≠ ⊤ := hnu.ne
  have hmuK : mu K ≠ ⊤ := hK.measure_lt_top.ne
  obtain ⟨V, hKV, hV, hmass⟩ :=
    exists_isOpen_le_add K nu (ne_of_gt (ENNReal.coe_lt_coe.mpr heps))
  suffices mu.real K ≤ nu.real K + eps by
    rwa [← ENNReal.toReal_le_toReal, ENNReal.toReal_add, ENNReal.coe_toReal]
    all_goals finiteness
  have hVfinite : nu V < ⊤ := hmass.trans_lt (by finiteness)
  obtain ⟨f, hfone, hfc, hfs, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  let g : C_c(X, ℝ) := ⟨f, hfc⟩
  have hgK (x : X) : K.indicator 1 x ≤ g x := by
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, Pi.one_apply]
      change 1 ≤ f x
      have he := hfone hx
      change f x = 1 at he
      rw [he]
    · simp only [indicator_of_notMem hx]; exact (hf01 x).1
  have hgV (x : X) : g x ≤ V.indicator 1 x := by
    by_cases hx : x ∈ tsupport g
    · simp only [indicator_of_mem (hfs hx), Pi.one_apply]; exact (hf01 x).2
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
  calc mu.real K = ∫ x, K.indicator 1 x ∂mu :=
        (integral_indicator_one hK.measurableSet).symm
    _ ≤ ∫ x, g x ∂mu := integral_mono
      ((continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet)
      g.integrable hgK
    _ ≤ ∫ x, g x ∂nu := ht g (fun x => (hf01 x).1)
    _ ≤ ∫ x, V.indicator 1 x ∂nu := integral_mono g.integrable
      (IntegrableOn.integrable_indicator integrableOn_const hV.measurableSet) hgV
    _ ≤ nu.real K + eps := by
      rw [integral_indicator_one hV.measurableSet]
      have hh := ENNReal.toReal_mono (by finiteness : nu K + (eps : ℝ≥0∞) ≠ ∞) hmass
      rw [ENNReal.toReal_add hnuK ENNReal.coe_ne_top, ENNReal.coe_toReal] at hh
      exact hh

/-- Inner regularity upgrades positive compact-test order to actual measure order. -/
theorem bellman_measure_le_of_positive_tests (mu nu : Measure X)
    [IsFiniteMeasureOnCompacts mu] [IsFiniteMeasureOnCompacts nu]
    [mu.InnerRegular] [nu.OuterRegular]
    (ht : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂mu ≤ ∫ x, f x ∂nu) :
    mu ≤ nu := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [hE.measure_eq_iSup_isCompact mu]
  refine iSup_le fun K => iSup_le fun hKE => iSup_le fun hK => ?_
  exact (bellman_compact_measure_le_of_positive_tests mu nu ht hK).trans (measure_mono hKE)
end

section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported
/-- Constant scalar multiplication preserves vague convergence. -/
theorem IsBellmanVagueLimit.smul {mu : ℕ → Measure BellmanPuncturedPlane}
    {nu : Measure BellmanPuncturedPlane} (h : IsBellmanVagueLimit mu nu) (c : ENNReal) :
    IsBellmanVagueLimit (fun n => c • mu n) (c • nu) := by
  intro f hf hfc
  simp only [integral_smul_measure]
  exact (h f hf hfc).const_smul c.toReal

/-- Positive compact tests transfer an ordered sequence to ordered Radon limits. -/
theorem bellman_vague_limit_le (mu eta : ℕ → Measure BellmanPuncturedPlane)
    (muInf etaInf : Measure BellmanPuncturedPlane)
    (he : ∀ n, IsFiniteMeasureOnCompacts (eta n))
    (hmInf : IsBellmanRadon muInf) (heInf : IsBellmanRadon etaInf)
    (hmv : IsBellmanVagueLimit mu muInf) (hev : IsBellmanVagueLimit eta etaInf)
    (hle : ∀ n, mu n ≤ eta n) : muInf ≤ etaInf := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  let := hmInf.1
  let := hmInf.2
  let := heInf.1
  let (n : ℕ) : IsFiniteMeasureOnCompacts (eta n) := he n
  apply bellman_measure_le_of_positive_tests
  intro f hf
  exact le_of_tendsto_of_tendsto' (hmv f f.continuous f.hasCompactSupport)
    (hev f f.continuous f.hasCompactSupport) (fun n => integral_mono_measure (hle n)
      (Eventually.of_forall hf) f.integrable)
end

section
open Set MeasureTheory Filter Topology
/-- The source transport and diffusion tests are continuous and compact on the carrier. -/
theorem bellman_stationary_test_properties (phi : (ℝ × ℝ) → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ {q | q ≠ (0, 0)}) :
    (Continuous (fun q : BellmanPuncturedPlane =>
      q.val.2 * fderiv ℝ phi q.val (1, 0)) ∧
      HasCompactSupport (fun q : BellmanPuncturedPlane =>
        q.val.2 * fderiv ℝ phi q.val (1, 0))) ∧
    (Continuous (fun q : BellmanPuncturedPlane =>
      fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q.val (0, 1)) ∧
      HasCompactSupport (fun q : BellmanPuncturedPlane =>
        fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q.val (0, 1))) := by
  have hl := bellman_contDiff_direction hphi (1, 0)
  have hv := bellman_contDiff_direction hphi (0, 1)
  have hr := bellman_contDiff_direction hv (0, 1)
  have hls : tsupport (fun q : ℝ × ℝ => q.2 * fderiv ℝ phi q (1, 0)) ⊆ tsupport phi :=
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (1, 0))
  have hrs : tsupport (fun q : ℝ × ℝ =>
      fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q (0, 1)) ⊆ tsupport phi :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans
      (tsupport_fderiv_apply_subset ℝ (0, 1))
  exact ⟨⟨(continuous_snd.mul hl.continuous).comp continuous_subtype_val,
      bellman_test_compact_subtype (hc.of_isClosed_subset (isClosed_tsupport _) hls)
        (hls.trans hs)⟩,
    ⟨hr.continuous.comp continuous_subtype_val,
      bellman_test_compact_subtype (hc.of_isClosed_subset (isClosed_tsupport _) hrs)
        (hrs.trans hs)⟩⟩

/-- The actual stationary identity passes to the common vague limit. -/
theorem bellman_vague_limit_stationary (mu eta : ℕ → Measure BellmanPuncturedPlane)
    (muInf etaInf : Measure BellmanPuncturedPlane)
    (hstat : ∀ n, IsBellmanStationaryAdjointPair (mu n) (eta n))
    (hmv : IsBellmanVagueLimit mu muInf) (hev : IsBellmanVagueLimit eta etaInf) :
    IsBellmanStationaryAdjointPair muInf etaInf := by
  intro phi hphi hc hs
  obtain ⟨⟨hl, hlc⟩, ⟨hr, hrc⟩⟩ := bellman_stationary_test_properties phi hphi hc hs
  have ht := (hmv _ hl hlc).add (hev _ hr hrc)
  have he : (fun n =>
      (∫ q, q.val.2 * fderiv ℝ phi q.val (1, 0) ∂mu n) +
      (∫ q, fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q.val (0, 1) ∂eta n)) =
      fun _ : ℕ => (0 : ℝ) := funext (fun n => hstat n phi hphi hc hs)
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds
end

end HypoellipticAleksandrov.KineticAleksandrov
