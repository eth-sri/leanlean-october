module

public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.Construction.CircleAverageJointVersion
import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.FieldChaosConstantTrickConcave
import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.DirichletCircleLimits
public import DOZZ.GFFStructure.DirichletCircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Construction.CircleAverageL2Geometry
public import DOZZ.GMC.Construction.CircleAverageL2Limit
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Distributions

namespace DOZZ.Proofs

/-- The transformed circle family admits joint measurability in the sample and center at every
radius, while retaining its coupled inverted-test L² approximation. -/
theorem exists_equatorGFF_inversion_circle_joint_version {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) :
    ∃ f : (ℂ × ℝ) → ℕ → TestFn,
    ∃ hf : ∀ p n, tsupport (f p n : ℂ → ℝ) ⊆ inversionChart,
    ∃ Z : Ω → ℂ → ℝ → ℝ,
      (∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0)) ∧
      (∀ r, Measurable (fun p : Ω × ℂ => Z p.1 p.2 r)) ∧
      (∀ x r, MemLp (fun ω => Z ω x r) 2 P) ∧
      (∀ p, Tendsto (fun n => eLpNorm (fun ω =>
        X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0)) ∧
      IsGaussianProcess (fun p : ℂ × ℝ => fun ω => Z ω p.1 p.2) P ∧
      (∀ p : ℂ × ℝ, (∫ ω, Z ω p.1 p.2 ∂P) = 0) ∧
      (∀ p q : ℂ × ℝ, covariance (fun ω => Z ω p.1 p.2)
        (fun ω => Z ω q.1 q.2) P =
        ∫ z, ∫ w, gffKernel z w ∂circleMeasure p.1 p.2 ∂circleMeasure q.1 q.2) := by
  let  := hX.1
  obtain ⟨f, hf, Y, hgap, hY, hproc, hmean, hcov⟩ :=
    (show ∃ f : (ℂ × ℝ) → ℕ → TestFn, ∃ hf : ∀ p n, tsupport _ ⊆ inversionChart, ∃ Y : (ℂ × ℝ) → Ω → ℝ, (∀ p, Tendsto ..) ∧ (∀ p, Measurable[equatorGFFRawDistributionSigma X] _ ∧ Measurable _ ∧ MemLp (Y p) 2 P ∧ Tendsto (fun n => eLpNorm (fun ω => X ω (inversionTest (f ..) (hf p n)) - Y ..) 2 P) atTop _) ∧ IsGaussianProcess Y P ∧ (∀ p, (∫ ω, Y .. ∂P) = 0) ∧ (∀ p q, covariance (Y p) (Y q) P = ∫ z, ∫ w, gffKernel .. ∂circleMeasure p.1 p.2 ∂circleMeasure q.1 q.2) by
      let  := hX.1
      have hex (p : ℂ × ℝ) : ∃ f : ℕ → TestFn, ∃ hf : ∀ n, tsupport _ ⊆ inversionChart, ∃ W : Lp ℝ 2 P, Tendsto (fun n => circleEnergyGap p.1 p.2 (f n)) atTop (𝓝 0) ∧ Tendsto (fun n => (equatorGFF_test_memLp X hX (inversionTest (f n) (hf n))).toLp fun ω => X ω (inversionTest ..)) atTop (𝓝 W) := by
          let  := hX.1
          obtain ⟨f, hf, hgap⟩ := (show ∃ f : ℕ → TestFn, (∀ n, tsupport (f n : ℂ → ℝ) ⊆ inversionChart) ∧ Tendsto (fun n => circleEnergyGap p.1 p.2 (f n)) atTop (𝓝 0) by
              obtain ⟨F, hFs, _hFa, hFg⟩ := exists_testFn_circleEnergyGap_tendsto_zero p.1 p.2
              have hex n := exists_inversionChart_testFn_gap_approx (x := p.1) p.2 (by positivity) (hFs n)
              choose Q hQU hQg using hex
              have hchoose n : ∃ m ,
                  |circleEnergyGap p.1 p.2 (Q n m) - circleEnergyGap p.1 p.2 (F n)| <
                    1 / ((n : ℝ) + 2) := by
                obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hQg n) _
                  (by positivity : 0 < 1 / ((n : ℝ) + 2))
                tauto
              choose m hm using hchoose
              have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
                convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
                  (tendsto_add_atTop_nat 2) using 1
                grind
              refine ⟨fun n => Q n _, fun n => hQU n (m n), ?_⟩
              apply tendsto_of_tendsto_of_tendsto_of_le_of_le
                (by simpa using hFg.sub hε) (by simpa using hFg.add hε)
              · intro n
                grind
              · intro n
                grind)
          have hC := equatorGFF_testL2_cauchy_of_circleEnergyGap p.1 _ hX p.2 hgap
          have hCU : CauchySeq  fun n =>
          (equatorGFF_test_memLp X hX (inversionTest (f n) (hf n))).toLp
            fun ω => X ω (inversionTest (f n) (hf n))  := by
            simp_all [Metric.cauchySeq_iff, equatorGFF_inversion_testL2_dist hX]
          obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hCU
          tauto
      choose f hf W hgap hW using hex
      have hrep p := exists_measurable_equatorGFF_circle_L2_limit hX (hW p)
      choose Y hYraw hYm hYmem hYae hYlim using hrep
      have hmean p  :=
        integral_eq_zero_of_eLpNorm_sub
          (fun n => equatorGFF_test_memLp X hX _)
          (hYmem p) (fun n => equatorGFF_test_integral X hX _) (hYlim p)
      refine ⟨f, hf, Y, hgap, fun p => ⟨hYraw p, hYm p, hYmem p, hYlim p⟩,
        by
          apply isGaussianProcess_of_eLpNorm_sub
            (fun n p ω => X ω (inversionTest (f p n) (hf p n))) Y
          · intro n
            exact equatorGFF_test_family_isGaussianProcess X hX
              _
          · assumption
          assumption, hmean, ?_⟩
      obtain ⟨f0, W0, Y0, hgap0, _hcross0, hW0, hY0, _hproc0, _hmean0, hcov0⟩ :=
        exists_equatorGFF_circle_L2_geometry hX
      have hlim0 p  := tendsto_eLpNorm_sub_of_L2_versions (fun n => (equatorGFF_test_memLp X hX _).coeFn_toLp.symm) (hY0 p).2.2.2.1 (equatorGFF_testL2_tendsto_to_circle_limit hX (hgap0 p) (hW0 p) (hgap p))
      intro p q
      have he n : covariance (fun ω => X ω (inversionTest (f p n) (hf ..)))
          (fun ω => X ω (inversionTest (f q n) (hf ..))) P =
          covariance (fun ω => X ω (f p n)) (fun ω => X ω (f q n)) P := by
        simp [equatorGFF_test_covariance X hX, gffCov_inversionTest]
      exact (tendsto_nhds_unique ((tendsto_covariance_of_eLpNorm_sub
                          (fun n => equatorGFF_test_memLp X hX _)
                          (fun n => equatorGFF_test_memLp X hX _)
                          (hYmem p) (hYmem q) (hYlim p) (hYlim q)).congr' (Eventually.of_forall he)) (tendsto_covariance_of_eLpNorm_sub
                             (fun n => equatorGFF_test_memLp X hX _)
                             (fun n => equatorGFF_test_memLp X hX _)
                             (hY0 p).2.2.1 (hY0 q).2.2.1 (hlim0 p) (hlim0 q))).trans (hcov0 ..))
  have hmod r := exists_continuous_circleL2_modification_at_radius (fun p => (hY p).2.1) (fun p => (hY p).2.2.1) hproc hmean hcov r
  choose V hVm hVc hVeq using hmod
  have hjoint r := exists_raw_joint_continuous_modification P
    _
    _ (ae_of_all P (hVc r))
    fun x => ⟨Y _, (hY _).1, (hVeq ..).symm⟩
  choose G hGj hGae using hjoint
  let Z : Ω → ℂ → ℝ → ℝ := fun ω x r => G r ω x
  have hm0 : equatorGFFRawDistributionSigma X ≤ mΩ := (measurable_pi_iff.mpr fun g => (hX.2 g).1).comap_le
  have hprod : (equatorGFFRawDistributionSigma X).prod (borel ℂ) ≤
      mΩ.prod (borel ℂ) := by
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    gcongr
  have hZae p : (fun ω => Z ω p.1 p.2) =ᵐ[P] Y p := by
    filter_upwards [hGae p.2, hVeq p.2 p.1] with ω hG hV
    grind
  refine ⟨f, hf, Z, hgap, fun r => (hGj r).mono hprod le_rfl,
    fun x r => MemLp.ae_eq (hZae _).symm (hY (x, r)).2.2.1, ?_, hproc.congr fun p => (hZae p).symm, ?_, ?_⟩
  · intro p
    have he n : eLpNorm (fun ω => X ω (inversionTest (f p n) (hf ..)) -
        Z ω p.1 p.2) 2 P =
        eLpNorm (fun ω => X ω (inversionTest (f p n) (hf ..)) - Y p ω) 2 P := by
      apply eLpNorm_congr_ae
      filter_upwards [hZae p] with ω hω
      grind
    simp_all
  · intro p
    exact (integral_congr_ae (hZae p)).trans (hmean p)
  · intro p q
    exact (covariance_congr_ae (hZae p) (hZae q)).trans (hcov ..)

end DOZZ.Proofs
