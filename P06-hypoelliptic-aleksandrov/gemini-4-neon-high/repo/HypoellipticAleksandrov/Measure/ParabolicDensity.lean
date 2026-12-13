module

public import HypoellipticAleksandrov.Measure.ParabolicDyadicAverage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Probability.Martingale.Convergence

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic
open scoped Topology
open Filter MeasureTheory Set

private theorem measurableSet_parabolicDyadicRestrictedCell_iSup
    (d n : ℕ) (index : ParabolicDyadicIndex d n) :
    MeasurableSet[⨆ k : ℕ, parabolicDyadicFiltration d k]
      (parabolicDyadicRestrictedCell index) := by
  obtain ⟨z, hz⟩ := parabolicDyadicHalfOpenCell_nonempty index
  let z' : ParabolicDyadicReferenceSpace d :=
    ⟨z, parabolicDyadicHalfOpenCell_subset_reference index hz⟩
  have hz' := hz
  have hatom :=
    ProbabilityTheory.measurableSet_partitionFiltration_memPartitionSet
      (measurableSet_parabolicDyadicGenerator d) ((d + 2) * n) z'
  rw [memPartitionSet_parabolicDyadicFiltration_checkpoint_eq_cell index z' hz'] at hatom
  exact (le_iSup (fun k : ℕ => parabolicDyadicFiltration d k)
    ((d + 2) * n)) _ hatom

section
variable (d : ℕ)

private def parabolicDyadicTimeLowerUnion (q : ℝ) :
    Set (ParabolicDyadicReferenceSpace d) := by
  classical
  exact ⋃ n : ℕ, ⋃ index : ParabolicDyadicIndex d n,
    if ∀ z ∈ parabolicDyadicRestrictedCell index, z.val.1 < q then
      parabolicDyadicRestrictedCell index
    else ∅

private theorem measurableSet_parabolicDyadicTimeLowerUnion (q : ℝ) :
    MeasurableSet[⨆ k : ℕ, parabolicDyadicFiltration d k]
      (parabolicDyadicTimeLowerUnion d q) := by
  classical
  unfold parabolicDyadicTimeLowerUnion
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro index
  let M :=
    ⨆ k : ℕ, parabolicDyadicFiltration d k
  exact @MeasurableSet.ite' _ M _ _ _
    (fun _ => measurableSet_parabolicDyadicRestrictedCell_iSup d n index)
    (fun _ => @MeasurableSet.empty _ M)

private theorem parabolicDyadicTimeLowerUnion_eq_preimage_Iio (q : ℝ) :
    parabolicDyadicTimeLowerUnion d q =
      {z : ParabolicDyadicReferenceSpace d | z.val.1 < q} := by
  classical
  ext z
  constructor
  · intro hz
    change z.val.1 < q
    obtain ⟨n, hz⟩ := mem_iUnion.mp hz
    obtain ⟨index, hz⟩ := mem_iUnion.mp hz
    by_cases hcell : ∀ y ∈ parabolicDyadicRestrictedCell index, y.val.1 < q
    · rw [if_pos hcell] at hz
      exact hcell z hz
    · rw [if_neg hcell] at hz
      exact False.elim (notMem_empty z hz)
  · intro hz
    have hgap := sub_pos.mpr hz
    have hwidth_eventually :=
      tendsto_parabolicDyadicTimeWidth_atTop.eventually_lt_const hgap
    obtain ⟨n, hn⟩ := eventually_atTop.mp hwidth_eventually
    have hwidth := hn n le_rfl
    have hzcover : (z : TimeVelocity d) ∈
        ⋃ index : ParabolicDyadicIndex d n, parabolicDyadicHalfOpenCell index := by
      rw [iUnion_parabolicDyadicHalfOpenCell_eq_reference]
      exact z.property
    obtain ⟨index, hzindex⟩ := mem_iUnion.mp hzcover
    have hzindex' : z ∈ parabolicDyadicRestrictedCell index := by
      exact hzindex
    have hcell : ∀ y ∈ parabolicDyadicRestrictedCell index, y.val.1 < q := by
      intro y hy
      change (y : TimeVelocity d) ∈ parabolicDyadicHalfOpenCell index at hy
      rw [mem_parabolicDyadicHalfOpenCell_iff] at hzindex hy
      have hcell_width := parabolicDyadicTimeCell_width index
      linarith [hzindex.1.1, hy.1.2, hcell_width, hwidth]
    refine mem_iUnion.mpr ⟨n, ?_⟩
    refine mem_iUnion.mpr ⟨index, ?_⟩
    rwa [if_pos hcell]

private theorem measurableSet_time_preimage_Iio_iSup (q : ℝ) :
    MeasurableSet[⨆ k : ℕ, parabolicDyadicFiltration d k]
      {z : ParabolicDyadicReferenceSpace d | z.val.1 < q} := by
  rw [← parabolicDyadicTimeLowerUnion_eq_preimage_Iio]
  exact measurableSet_parabolicDyadicTimeLowerUnion d q

private def parabolicDyadicVelocityLowerUnion
    (coordinate : Fin d) (q : ℝ) : Set (ParabolicDyadicReferenceSpace d) := by
  classical
  exact ⋃ n : ℕ, ⋃ index : ParabolicDyadicIndex d n,
    if ∀ z ∈ parabolicDyadicRestrictedCell index, z.val.2 coordinate < q then
      parabolicDyadicRestrictedCell index
    else ∅

private theorem measurableSet_parabolicDyadicVelocityLowerUnion
    (coordinate : Fin d) (q : ℝ) :
    MeasurableSet[⨆ k : ℕ, parabolicDyadicFiltration d k]
      (parabolicDyadicVelocityLowerUnion d coordinate q) := by
  classical
  unfold parabolicDyadicVelocityLowerUnion
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro index
  let M :=
    ⨆ k : ℕ, parabolicDyadicFiltration d k
  exact @MeasurableSet.ite' _ M _ _ _
    (fun _ => measurableSet_parabolicDyadicRestrictedCell_iSup d n index)
    (fun _ => @MeasurableSet.empty _ M)

private theorem parabolicDyadicVelocityLowerUnion_eq_preimage_Iio
    (coordinate : Fin d) (q : ℝ) :
    parabolicDyadicVelocityLowerUnion d coordinate q =
      {z : ParabolicDyadicReferenceSpace d | z.val.2 coordinate < q} := by
  classical
  ext z
  constructor
  · intro hz
    change z.val.2 coordinate < q
    obtain ⟨n, hz⟩ := mem_iUnion.mp hz
    obtain ⟨index, hz⟩ := mem_iUnion.mp hz
    by_cases hcell : ∀ y ∈ parabolicDyadicRestrictedCell index, y.val.2 coordinate < q
    · rw [if_pos hcell] at hz
      exact hcell z hz
    · rw [if_neg hcell] at hz
      exact False.elim (notMem_empty z hz)
  · intro hz
    have hgap := sub_pos.mpr hz
    have hwidth_eventually :=
      tendsto_parabolicDyadicVelocityWidth_atTop.eventually_lt_const hgap
    obtain ⟨n, hn⟩ := eventually_atTop.mp hwidth_eventually
    have hwidth := hn n le_rfl
    have hzcover : (z : TimeVelocity d) ∈
        ⋃ index : ParabolicDyadicIndex d n, parabolicDyadicHalfOpenCell index := by
      rw [iUnion_parabolicDyadicHalfOpenCell_eq_reference]
      exact z.property
    obtain ⟨index, hzindex⟩ := mem_iUnion.mp hzcover
    have hzindex' : z ∈ parabolicDyadicRestrictedCell index := by
      exact hzindex
    have hcell : ∀ y ∈ parabolicDyadicRestrictedCell index,
        y.val.2 coordinate < q := by
      intro y hy
      change (y : TimeVelocity d) ∈ parabolicDyadicHalfOpenCell index at hy
      rw [mem_parabolicDyadicHalfOpenCell_iff,
        mem_parabolicDyadicVelocityCell_iff] at hzindex hy
      have hcell_width := parabolicDyadicVelocityCell_width index coordinate
      linarith [hzindex.2 coordinate |>.1, hy.2 coordinate |>.2, hcell_width, hwidth]
    refine mem_iUnion.mpr ⟨n, ?_⟩
    refine mem_iUnion.mpr ⟨index, ?_⟩
    rwa [if_pos hcell]

private theorem measurableSet_velocity_preimage_Iio_iSup
    (coordinate : Fin d) (q : ℝ) :
    MeasurableSet[⨆ k : ℕ, parabolicDyadicFiltration d k]
      {z : ParabolicDyadicReferenceSpace d | z.val.2 coordinate < q} := by
  rw [← parabolicDyadicVelocityLowerUnion_eq_preimage_Iio]
  exact measurableSet_parabolicDyadicVelocityLowerUnion d coordinate q

/-- The scheduled finite parabolic dyadic filtration generates exactly the
ambient subtype measurable space of the half-open reference cell. -/
theorem iSup_parabolicDyadicFiltration_eq_referenceMeasurableSpace :
    (⨆ k : ℕ, parabolicDyadicFiltration d k) =
      (inferInstance : MeasurableSpace (ParabolicDyadicReferenceSpace d)) := by
  apply le_antisymm
  · apply iSup_le
    intro k
    exact (parabolicDyadicFiltration d).le k
  · let M : MeasurableSpace (ParabolicDyadicReferenceSpace d) :=
      ⨆ k : ℕ, parabolicDyadicFiltration d k
    have htime :=
      measurable_of_Iio fun q => by
        exact measurableSet_time_preimage_Iio_iSup d q
    have hvelocity :=
      measurable_pi_iff.mpr fun coordinate =>
        measurable_of_Iio fun q => by
          exact measurableSet_velocity_preimage_Iio_iSup d coordinate q
    have hcoe := htime.prodMk hvelocity
    exact hcoe.comap_le


private theorem integrable_indicator_one (Gamma : Set (ParabolicDyadicReferenceSpace d))
    (hGamma : MeasurableSet Gamma) :
    Integrable (Gamma.indicator (fun _ => (1 : ℝ)))
      (parabolicDyadicReferenceMeasure d) := by
  let : IsFiniteMeasure (parabolicDyadicReferenceMeasure d) :=
    ⟨lt_top_iff_ne_top.mpr (parabolicDyadicReferenceMeasure_univ_ne_top d)⟩
  exact IntegrableOn.integrable_indicator integrableOn_const hGamma

end

private theorem parabolicDyadicCellAverage_indicator_one
    {d n : ℕ} (Gamma : Set (ParabolicDyadicReferenceSpace d))
    (hGamma : MeasurableSet Gamma) (index : ParabolicDyadicIndex d n) :
    parabolicDyadicCellAverage d n
        (Gamma.indicator (fun _ => (1 : ℝ))) index =
      ((parabolicDyadicReferenceMeasure d).real
          (parabolicDyadicRestrictedCell index))⁻¹ *
        (parabolicDyadicReferenceMeasure d).real
          (parabolicDyadicRestrictedCell index ∩ Gamma) := by
  unfold parabolicDyadicCellAverage
  rw [setIntegral_indicator hGamma, setIntegral_const, smul_eq_mul, mul_one]

section
variable (d : ℕ)

/-- At almost every point, the explicit complete-generation parabolic dyadic averages of an
integrable function converge to that function. -/
theorem parabolicDyadicCheckpointAverage_tendsto_ae (f : ParabolicDyadicReferenceSpace d → ℝ)
    (hf : Integrable f (parabolicDyadicReferenceMeasure d)) :
    ∀ᵐ z ∂parabolicDyadicReferenceMeasure d,
      Tendsto (fun n => parabolicDyadicCheckpointAverage d n f z)
        atTop (nhds (f z)) := by
  classical
  let : IsFiniteMeasure (parabolicDyadicReferenceMeasure d) :=
    ⟨lt_top_iff_ne_top.mpr (parabolicDyadicReferenceMeasure_univ_ne_top d)⟩
  let f' := hf.1.mk f
  have hff' : f =ᵐ[parabolicDyadicReferenceMeasure d] f' := by
    simpa only [f'] using hf.1.ae_eq_mk
  have hf' :=
    hf.congr hff'
  have hf'meas : StronglyMeasurable[⨆ k, parabolicDyadicFiltration d k] f' := by
    rw [iSup_parabolicDyadicFiltration_eq_referenceMeasurableSpace]
    simpa only [f'] using hf.1.stronglyMeasurable_mk
  have hcond :=
    hf'.tendsto_ae_condExp hf'meas
  have havg : ∀ᵐ z ∂parabolicDyadicReferenceMeasure d, ∀ n,
      parabolicDyadicCheckpointAverage d n f z =
        ((parabolicDyadicReferenceMeasure d)[f' |
          parabolicDyadicFiltration d ((d + 2) * n)]) z := by
    rw [ae_all_iff]
    intro n
    exact (parabolicDyadicCheckpointAverage_ae_eq_condExp d n f hf).trans
      (condExp_congr_ae hff')
  have hcheckpoint : Tendsto (fun n : ℕ => (d + 2) * n) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) tendsto_id
    exact Nat.le_mul_of_pos_left n (by omega)
  filter_upwards [hcond, havg, hff'] with z hzcond hzavg hzff'
  have htendsto :=
    hzcond.comp hcheckpoint
  have havgTendsto :=
    Tendsto.congr' (Eventually.of_forall fun n => (hzavg n).symm) htendsto
  simpa only [hzff'] using havgTendsto

/-- At almost every point of a measurable set, every sufficiently fine addressed cell
containing the point has density strictly above the fixed threshold. -/
theorem ae_eventually_parabolicDyadicRestrictedCell_density_gt (Gamma : Set (ParabolicDyadicReferenceSpace d))
    (hGamma : MeasurableSet Gamma) (xi : ℝ)
    (hxi : xi ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ z ∂parabolicDyadicReferenceMeasure d,
      z ∈ Gamma →
        ∀ᶠ n in atTop, ∀ index : ParabolicDyadicIndex d n,
          z ∈ parabolicDyadicRestrictedCell index →
            xi * (parabolicDyadicReferenceMeasure d).real
                (parabolicDyadicRestrictedCell index) <
              (parabolicDyadicReferenceMeasure d).real
                (parabolicDyadicRestrictedCell index ∩ Gamma) := by
  have hconverges := parabolicDyadicCheckpointAverage_tendsto_ae d
    (Gamma.indicator (fun _ => (1 : ℝ)))
    (integrable_indicator_one d Gamma hGamma)
  filter_upwards [hconverges] with z hzconverges
  intro hzGamma
  have hzconvergesOne : Tendsto
      (fun n => parabolicDyadicCheckpointAverage d n
        (Gamma.indicator (fun _ => (1 : ℝ))) z)
      atTop (nhds 1) := by
    simpa only [indicator_of_mem hzGamma] using hzconverges
  have hdensity :=
    hzconvergesOne.eventually_const_lt hxi.2
  filter_upwards [hdensity] with n hn
  intro index hzindex
  rw [parabolicDyadicCheckpointAverage_eq_cellAverage _ index z hzindex,
    parabolicDyadicCellAverage_indicator_one Gamma hGamma index] at hn
  exact (lt_inv_mul_iff₀'
    (parabolicDyadicReferenceMeasure_restrictedCell_real_pos index)).mp hn

/-- Almost every point of a measurable set lies in an addressed generation cell on which
that set has density strictly above the fixed threshold. -/
theorem ae_exists_parabolicDyadicRestrictedCell_density_gt (Gamma : Set (ParabolicDyadicReferenceSpace d))
    (hGamma : MeasurableSet Gamma) (xi : ℝ)
    (hxi : xi ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ z ∂parabolicDyadicReferenceMeasure d,
      z ∈ Gamma →
        ∃ n, ∃ index : ParabolicDyadicIndex d n,
          z ∈ parabolicDyadicRestrictedCell index ∧
            xi * (parabolicDyadicReferenceMeasure d).real
                (parabolicDyadicRestrictedCell index) <
              (parabolicDyadicReferenceMeasure d).real
                (parabolicDyadicRestrictedCell index ∩ Gamma) := by
  have heventually := ae_eventually_parabolicDyadicRestrictedCell_density_gt
    d Gamma hGamma xi hxi
  filter_upwards [heventually] with z hzEventually
  intro hzGamma
  obtain ⟨n, hn⟩ := (hzEventually hzGamma).exists
  have hzcover : (z : TimeVelocity d) ∈
      ⋃ index : ParabolicDyadicIndex d n,
        parabolicDyadicHalfOpenCell index := by
    rw [iUnion_parabolicDyadicHalfOpenCell_eq_reference]
    exact z.property
  obtain ⟨index, hzindex⟩ := mem_iUnion.mp hzcover
  have hzindex' : z ∈ parabolicDyadicRestrictedCell index := by
    exact hzindex
  exact ⟨n, index, hzindex', hn index hzindex'⟩


end

end HypoellipticAleksandrov.Parabolic
