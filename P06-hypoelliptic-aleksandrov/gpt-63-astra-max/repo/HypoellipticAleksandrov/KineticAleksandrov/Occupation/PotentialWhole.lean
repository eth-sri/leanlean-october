module

public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.ParabolicDuhamelSliceWeak

/-!
# The terminal-layer limit

For a bounded measurable function `m` on `ℝ × E`, vanishing outside `ℝ × K` with `ν K < ∞`,
and having left limits `m₀(w)` at `t = r` for every `w`, the layer averages
`∫ h⁻¹ layerKernel ((r - t)/h) m(t,w)` converge to `∫ m₀ dν` as `h ↓ 0`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [MeasurableSpace E]

/-- Where the kernel is nonzero, the rescaled argument lies in `(1,2)`. -/
theorem layerKernel_ne_zero_mem {s} (h : layerKernel s ≠ 0) : 1 < s ∧ s < 2 := by
  constructor
  · by_contra h1
    exact h (layerKernel_eq_zero_of_le (not_lt.1 h1))
  · by_contra h2
    exact h (layerKernel_eq_zero_of_ge (not_lt.1 h2))

/-- **The terminal-layer limit.**  The averages of `m` against the rescaled layer kernel at `t = r`
converge to the integral of the left limit `m₀`. -/
theorem layer_prod_tendsto ν [SigmaFinite ν] r m
    (hm : Measurable m) M (hM0 : 0 ≤ M) (hM : ∀ q, |m q| ≤ M) K
    (hK : MeasurableSet K) (hKν : ν K < ⊤) (hmK : ∀ t w, w ∉ K → m (t, w) = 0) (m₀ : E → ℝ)
    (hlim : ∀ w, Tendsto (fun t => m (t, w)) (𝓝[<] r) (𝓝 (m₀ w))) :
    Tendsto (fun h =>
        ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * m q ∂(volume.prod ν))
      (𝓝[>] 0) (𝓝 (∫ w, m₀ w ∂ν)) := by
  obtain ⟨Mρ, hMρ0, hMρ⟩ : ∃ M, 0 ≤ M ∧ ∀ s, |layerKernel s| ≤ M := by
    obtain ⟨M, hM⟩ := continuous_layerKernel.bounded_above_of_compact_support
      hasCompactSupport_layerKernel
    exact ⟨max M 0, le_max_right _ _, fun s => (hM s).trans (le_max_left _ _)⟩
  have hGint : ∀ h : ℝ, 0 < h →
      Integrable (fun q => h⁻¹ * layerKernel ((r - q.1) / h) * m q)
        (volume.prod ν) := by
    intro h hh
    have h1 : Integrable ((Icc (r - 2 * h) (r - h)).indicator (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    have h2 : Integrable (K.indicator (fun _ => (1 : ℝ))) ν :=
      (integrable_indicator_iff hK).2 (integrableOn_const hKν.ne)
    refine ((h1.mul_prod h2).const_mul (h⁻¹ * Mρ * M)).mono' ((fun h => (measurable_const.mul (continuous_layerKernel.measurable.comp
      ((measurable_const.sub measurable_fst).div_const h))).mul hm) h).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have hb0 : 0 ≤ h⁻¹ * Mρ * M * ((Icc (r - 2 * h) (r - h)).indicator (fun _ => 1) q.1 *
        K.indicator (fun _ => 1) q.2) :=
      mul_nonneg (by positivity) (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hw : q.2 ∈ K
    · by_cases ht : layerKernel ((r - q.1) / h) = 0
      · rw [ht, abs_zero, mul_zero, zero_mul]
        exact hb0
      · have hq1 : q.1 ∈ Icc (r - 2 * h) (r - h) := by
          obtain ⟨a1, a2⟩ := layerKernel_ne_zero_mem ht
          rw [lt_div_iff₀ hh] at a1
          rw [div_lt_iff₀ hh] at a2
          constructor <;> linarith
        simp [indicator_of_mem hq1, indicator_of_mem hw, mul_one, abs_inv, abs_of_pos hh]
        gcongr
        · exact hMρ _
        · exact hM q
    · simp [*]
  have hEq : ∀ h : ℝ, 0 < h →
      ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * m q ∂volume.prod ν =
        ∫ w, ∫ s, layerKernel s * m (r - h * s, w) ∂volume ∂ν := by
    intro h hh
    rw [integral_prod_symm _ (hGint h hh)]
    congr 1
    funext w
    let F := fun t => m (t, w)
    set g : ℝ → ℝ := fun t => h⁻¹ * layerKernel ((r - t) / h) * F t with hg
    have h2 : ∫ x, g (r - x) = h • ∫ s, g (r - h * s) := by
      have := Measure.integral_comp_mul_left (fun x => g (r - x)) h
      simp only [abs_inv, abs_of_pos hh] at this
      rw [this, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    have h3 : ∀ s, g (r - h * s) = h⁻¹ * (layerKernel s * F (r - h * s)) := by
      intro s
      simp [hg]
      rw [mul_div_cancel_left₀ _ hh.ne']
      ring
    rw [(integral_sub_left_eq_self g volume r).symm, h2]
    simp_rw [h3]
    rw [integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  have hΦ : Tendsto (fun h => ∫ w, ∫ s, layerKernel s * m (r - h * s, w) ∂volume ∂ν)
      (𝓝[>] 0) (𝓝 (∫ w, m₀ w ∂ν)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (l := 𝓝[>] 0)
      (F := fun h w => ∫ s, layerKernel s * m (r - h * s, w) ∂volume) (f := m₀)
      (fun w => (∫ s, |layerKernel s|) * M * K.indicator (fun _ => 1) w)
      (Eventually.of_forall fun h => by
        exact (((continuous_layerKernel.measurable.comp measurable_fst).mul
          (hm.comp ((measurable_const.sub (measurable_const.mul measurable_fst)).prodMk
            measurable_snd))).stronglyMeasurable.integral_prod_left' (μ := (volume : Measure ℝ))
          ).aestronglyMeasurable)
      (Eventually.of_forall fun h => Eventually.of_forall fun w => by
        by_cases hw : w ∈ K
        · simp [indicator_of_mem hw, mul_one]
          calc ‖∫ s, layerKernel s * m (r - h * s, w)‖
              ≤ ∫ s, ‖layerKernel s * m (r - h * s, w)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ s, |layerKernel s| * M := by
              apply integral_mono_of_nonneg (Eventually.of_forall fun s => norm_nonneg _)
                (integrable_layerKernel.norm.mul_const M)
              exact Eventually.of_forall fun s => by
                dsimp only
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
            _ = (∫ s, |layerKernel s|) * M := by rw [integral_mul_const]
        · simp only [hmK _ _ hw, mul_zero, integral_zero, norm_zero, indicator_of_notMem hw]
          exact le_rfl)
      (((integrable_indicator_iff hK).2 (integrableOn_const hKν.ne)).const_mul _)
      (Eventually.of_forall fun w => by
          have h := tendsto_integral_filter_of_dominated_convergence
            (μ := (volume : Measure ℝ)) (l := 𝓝[>] 0)
            (F := fun h s => layerKernel s * (fun t => m (t, w)) (r - h * s)) (f := fun s => layerKernel s * m₀ w)
            (|layerKernel ·| * M)
            (Eventually.of_forall fun h =>
              (continuous_layerKernel.measurable.mul
                ((hm.comp (measurable_id.prodMk measurable_const)).comp (measurable_const.sub (measurable_const.mul measurable_id)))).aestronglyMeasurable)
            (Eventually.of_forall fun h => Eventually.of_forall fun s => by
              rw [Real.norm_eq_abs, abs_mul]
              bound)
            (integrable_layerKernel.norm.mul_const M)
            (Eventually.of_forall fun s => by
              by_cases hs : layerKernel s = 0
              · simp only [hs, zero_mul]
                exact tendsto_const_nhds
              · have hs1 := (layerKernel_ne_zero_mem hs).1
                have : Tendsto (r - · * s) (𝓝[>] 0) (𝓝[<] r) := by
                  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
                  · have hc : Continuous fun h => r - h * s := by fun_prop
                    have := hc.tendsto 0
                    simp only [zero_mul, sub_zero] at this
                    exact this.mono_left nhdsWithin_le_nhds
                  · filter_upwards [self_mem_nhdsWithin] with h hh
                    simp only [mem_Iio]
                    have : 0 < h * s := mul_pos hh (by linarith)
                    linarith
                exact ((hlim w).comp this).const_mul _)
          simpa [integral_mul_const, integral_layerKernel] using h)
    exact hdom
  refine hΦ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hEq h hh).symm

/-- The smooth step tends to one at `+∞`. -/
theorem tendsto_layerStep_atTop : Tendsto layerStep atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ici_mem_atTop 2] with y hy using (layerStep_of_ge hy).symm

section Identity

variable [TopologicalSpace E] [BorelSpace E] [T2Space E] [SecondCountableTopology E]
  (ν : Measure E) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν]

/-- **Terminal-layer identity.**  If the cut-off weak identities hold for every layer width `h`,
then in the limit the weak identity holds on the open slab `t < r`, with the terminal trace
`m₀` as boundary term. -/
theorem layer_slice_identity r U Ψ Λ (hU : Measurable U) C
    (hC0 : 0 ≤ C) (hUb : ∀ q, |U q| ≤ C) (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ)
    (hΛ : Continuous Λ) (hΛc : HasCompactSupport Λ)
    (hI : ∀ h, 0 < h →
      ∫ q, layerStep ((r - q.1) / h) * (U q * Λ q) ∂(volume.prod ν) +
        ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * (U q * Ψ q)
          ∂(volume.prod ν) = 0)
    (m₀ : E → ℝ)
    (hlim : ∀ w, Tendsto (fun t => U (t, w) * Ψ (t, w)) (𝓝[<] r) (𝓝 (m₀ w))) :
    ∫ q, {q : ℝ × E | q.1 < r}.indicator (fun q => U q * Λ q) q
        ∂(volume.prod ν) + ∫ w, m₀ w ∂ν = 0 := by
  obtain ⟨MΨ, hMΨ⟩ := hΨ.bounded_above_of_compact_support hΨc
  have hKc := hΨc.image continuous_snd
  have hΛint := by
    have : Integrable Λ (volume.prod ν) := hΛ.integrable_of_hasCompactSupport hΛc
    exact this
  have h1 : Tendsto (fun h => ∫ q, layerStep ((r - q.1) / h) * (U q * Λ q)
      ∂volume.prod ν) (𝓝[>] 0)
      (𝓝 (∫ q, {q : ℝ × E | q.1 < r}.indicator (fun q => U q * Λ q) q
        ∂volume.prod ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (C * |Λ ·|) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun h => ?_
      exact ((contDiff_layerStep.continuous.measurable.comp
        ((measurable_const.sub measurable_fst).div_const h)).mul
          (hU.mul hΛ.measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun h => Eventually.of_forall fun q => ?_
      have h0 : 0 ≤ layerStep ((r - q.1) / h) := Real.smoothTransition.nonneg _
      have h1 : layerStep ((r - q.1) / h) ≤ 1 := Real.smoothTransition.le_one _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
      have := hUb q
      calc layerStep ((r - q.1) / h) * (|U q| * |Λ q|) ≤ 1 * (C * |Λ q|) := by
            gcongr
        _ = C * |Λ q| := one_mul _
    · exact hΛint.norm.const_mul C
    · refine Eventually.of_forall fun q => ?_
      by_cases hq : q.1 < r
      · rw [indicator_of_mem (show q ∈ {q : ℝ × E | q.1 < r} from hq)]
        have ht : Tendsto ((r - q.1) / ·) (𝓝[>] 0) atTop := by
          simp only [div_eq_mul_inv]
          exact tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 hq)
        have := (tendsto_layerStep_atTop.comp ht).mul_const (U q * Λ q)
        simpa using this
      · rw [indicator_of_notMem (show q ∉ {q : ℝ × E | q.1 < r} from hq)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have : (r - q.1) / h ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hq]) (le_of_lt hh)
        rw [layerStep_of_le (by linarith)]
        simp
  have h2 := layer_prod_tendsto ν r (fun q => U q * Ψ q) (hU.mul hΨ.measurable)
    (C * max MΨ 0) (mul_nonneg hC0 (le_max_right _ _))
    (fun q => by
      rw [abs_mul]
      refine mul_le_mul (hUb q) ?_ (abs_nonneg _) hC0
      exact (hMΨ q).trans (le_max_left _ _))
    (Prod.snd '' tsupport Ψ) hKc.isClosed.measurableSet hKc.measure_lt_top
    (fun t w hw => by
      have : Ψ (t, w) = 0 := image_eq_zero_of_notMem_tsupport (hw ⟨_, ·, rfl⟩)
      simp [this])
    m₀ hlim
  refine tendsto_nhds_unique (h1.add h2) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hI h hh).symm

end Identity

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# The weak identity of one source slice, with its terminal boundary term

Passing to the limit `h ↓ 0` in the cut-off identity of `ParabolicDuhamelSliceWeak` (the
terminal-layer limit of `ParabolicDuhamelLayerLimit`) gives, for the bounded Borel extension `u`
of the slice solution,
`∫_{σ < r} u Lop^* ψ + ∫ g(r,·) ψ(r,·) = 0`, in the product coordinates `(σ, (v, z))`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology

variable {d : ℕ}

/-- Packing product coordinates `(σ, (v, z))` into the packed evolution space. -/
def packQ (d : ℕ) (q : ℝ × (PDE.Vec d × PDE.Vec d)) : EvolutionVec d :=
  packPoint q.1 q.2.1 q.2.2

@[simp] theorem timeCoord_packQ q :
    Evolution.timeCoord d (packQ d q) = q.1 := timeCoord_packPoint _ _ _

@[simp] theorem evolutionToTimeVelocity_packQ q :
    evolutionToTimeVelocity d (packQ d q) = (q.1, q.2.1) :=
  Prod.ext (timeCoord_packQ q) (diffusedCoord_packPoint _ _ _)

theorem packQ_eq_symm q :
    packQ d q = (evolutionProdMeasurableEquiv d).symm q := by
  rw [MeasurableEquiv.eq_symm_apply, evolutionProdMeasurableEquiv_apply]
  exact (evolutionProdCLE d).apply_symm_apply q

theorem continuous_packQ : Continuous (packQ d) := (evolutionProdCLE d).symm.continuous

/-- Integrals over the packed space are integrals over product coordinates. -/
theorem integral_evolution_eq_prod (F : EvolutionVec d → ℝ) :
    ∫ x, F x = ∫ q : ℝ × (PDE.Vec d × PDE.Vec d), F (packQ d q) := by
  have h := (measurePreserving_evolutionProdMeasurableEquiv (n := d)).integral_comp'
    (fun q => F ((evolutionProdMeasurableEquiv d).symm q))
  simp only [MeasurableEquiv.symm_apply_apply] at h
  rw [h]
  simp [← packQ_eq_symm]

theorem hasCompactSupport_comp_packQ {f : EvolutionVec d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun q => f (packQ d q)) := by
  have : (fun q => f (packQ d q)) = f ∘ (evolutionProdCLE d).symm.toHomeomorph := rfl
  rw [this]
  exact hf.comp_homeomorph _

/-- **The weak identity of one source slice.**  In product coordinates the integral of the bounded
Borel extension `u` of the slice solution against `Lop^* ψ` over the slab `σ < r` equals minus the
terminal boundary term `∫ m₀`, where `m₀` is the left limit of `u ψ` at `σ = r`. -/
theorem slice_weak_identity {B'}
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B'))
    {b} (hb : IsSmoothDrift b)
    {D} (hD : IsOpen D) {V u}
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V D)
    (hVeq : ∀ p ∈ D, scalarParabolicOperator B' (fun _ _ => 0) V p = 0)
    (huV : ∀ p ∈ D, u p = V p) (hum : Measurable u) C (hC0 : 0 ≤ C)
    (hub : ∀ p, |u p| ≤ C)
    {ψ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    r (hψD : ∀ x ∈ tsupport ψ, Evolution.timeCoord d x < r →
      evolutionToTimeVelocity d x ∈ D)
    (m₀ : PDE.Vec d × PDE.Vec d → ℝ)
    (hlim : ∀ w,
      Tendsto (fun t => u (t, w.1) * ψ (packQ d (t, w))) (𝓝[<] r) (𝓝 (m₀ w))) :
    (∫ q : ℝ × (PDE.Vec d × PDE.Vec d), {q : ℝ × (PDE.Vec d × PDE.Vec d) | q.1 < r}.indicator
        (fun q => u (q.1, q.2.1) *
          transportedAdjoint (zIndependentCoefficient B') b ψ (packQ d q)) q) +
      ∫ w : PDE.Vec d × PDE.Vec d, m₀ w = 0 := by
  refine layer_slice_identity (volume : Measure (PDE.Vec d × PDE.Vec d)) r
    (fun q => u (q.1, q.2.1)) (fun q => ψ (packQ d q))
    (fun q => transportedAdjoint (zIndependentCoefficient B') b ψ (packQ d q))
    (hum.comp (measurable_fst.prodMk (measurable_snd.fst))) C hC0 (fun q => hub _)
    (hψ.continuous.comp continuous_packQ) (hasCompactSupport_comp_packQ hc)
    (((contDiff_transportedAdjoint hB hb hψ).continuous).comp continuous_packQ) (hasCompactSupport_comp_packQ
      (hasCompactSupport_transportedAdjoint (B := zIndependentCoefficient B') (b := b) hc)) ?_ m₀ hlim
  intro h hh
  have h1 :
    (∫ x, u (evolutionToTimeVelocity d x) *
      (layerStep ((r - Evolution.timeCoord d x) / h) *
        transportedAdjoint (zIndependentCoefficient B') b ψ x)) +
    ∫ x, u (evolutionToTimeVelocity d x) *
      (h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x) = 0 := by
    set Qp := evolutionToTimeVelocity d with hQp
    set Ladj := transportedAdjoint (zIndependentCoefficient B') b with hLadj
    have hQc := Qp.continuous
    have hU := hD.preimage hQc
    have hχ := contDiff_sliceCutoff r h
    let φ : EvolutionVec d → ℝ := fun x => sliceCutoff r h (Evolution.timeCoord d x) * ψ x
    have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := (hχ.comp (Evolution.timeCoord d).contDiff).mul hψ
    have hφsub : tsupport φ ⊆ Qp ⁻¹' D := by
      intro x hx
      have h2 : tsupport φ ⊆ {x | Evolution.timeCoord d x ≤ r - h} := by
        apply closure_minimal
        · intro y hy
          exact (lt_of_sliceCutoff_ne_zero hh (left_ne_zero_of_mul hy)).le
        · exact isClosed_le (Evolution.timeCoord d).continuous continuous_const
      exact hψD x (tsupport_mul_subset_right hx) (by grind)
    have key := integral_transportedAdjoint_zIndep hB hb hD hV hφs hc.mul_left hφsub
    have hR : (∫ x in Qp ⁻¹' D, scalarParabolicOperator B' (fun _ _ => 0) V (Qp x) * φ x) = 0 := by
      rw [setIntegral_congr_fun hU.measurableSet (g := fun _ => (0 : ℝ))]
      · simp
      · intro x hx
        simp only [hVeq _ hx, zero_mul]
    rw [hR] at key
    have hL : (∫ x in Qp ⁻¹' D, V (Qp x) * Ladj φ x) = ∫ x, u (Qp x) * Ladj φ x := by
      rw [setIntegral_congr_fun hU.measurableSet (g := fun x => u (Qp x) * Ladj φ x)]
      · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have : x ∉ tsupport φ := fun h' => hx (hφsub h')
        rw [hLadj, transportedAdjoint_eq_zero_of_notMem_tsupport φ this, mul_zero]
      · intro x hx
        simp only [huV _ hx]
    rw [hL] at key
    have hexp : ∀ x, Ladj φ x = sliceCutoff r h (Evolution.timeCoord d x) * Ladj ψ x +
        h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x := by
      intro x
      simp only [hLadj, φ]
      rw [transportedAdjoint_cutoff_mul hB hχ hψ x, deriv_sliceCutoff]
      ring
    simp_rw [hexp, mul_add] at key
    have hmeasu := hum.comp hQc.measurable
    have hbd : ∀ᵐ x ∂volume, ‖u (Qp x)‖ ≤ C :=
      Eventually.of_forall fun x => hub (Qp x)
    have i2 := by
      have : Integrable (fun x : EvolutionVec d =>
          h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x) :=
        ((continuous_const.mul (continuous_layerKernel.comp
          ((continuous_const.sub (Evolution.timeCoord d).continuous).div_const h))).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
      exact this.bdd_mul hmeasu.aestronglyMeasurable hbd
    refine (integral_add ?_ i2).symm.trans key
    have : Integrable (fun x => sliceCutoff r h (Evolution.timeCoord d x) * Ladj ψ x) :=
      ((hχ.continuous.comp (Evolution.timeCoord d).continuous).mul
        ((contDiff_transportedAdjoint hB hb hψ).continuous)
        ).integrable_of_hasCompactSupport (hasCompactSupport_transportedAdjoint hc).mul_left
    exact this.bdd_mul hmeasu.aestronglyMeasurable hbd
  rw [integral_evolution_eq_prod, integral_evolution_eq_prod] at h1
  simp only [evolutionToTimeVelocity_packQ, timeCoord_packQ] at h1
  rw [← h1]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Continuity of the parabolic Duhamel potential and its traces

Each source slice integrand `p ↦ integrand p r` is continuous on the closed cylinder at time `r`
(it is the classical solution `V_r`), vanishes on the lateral frontier, and equals `g(r,·)` on
the terminal face.  Dominated convergence in the source time `r` then gives continuity of the
potential on the closed region `{s ≤ T, v ∈ closure Ω_s}`, hence the continuous zero terminal
and lateral traces, without any barrier estimate.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ENNReal ProbabilityTheory Topology

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
variable (K : MovingFiberKernel Ω γ)

/-- On the closed cylinder the integrand is the classical slice solution. -/
theorem integrand_eq_slice_solution (hΩa : IsAdmissibleEvolutionDomain Ω)
    hΩ g r (V : TimeVelocity d → ℝ)
    (hlat : ∀ p ∈ ParabolicProbe.scalarLateralFrontier Ω γ r, V p = 0)
    (hV : ∀ s hsr y,
      V (s, y.1) = parabolicSourceIntegral K hΩ g s r hsr y)
    p (hp : p ∈ sliceClosedCylinder Ω γ r) :
    parabolicDuhamelIntegrand K hΩ g p r = V p := by
  by_cases hmem : p.2 ∈ movingDomain Ω γ p.1
  · rw [parabolicDuhamelIntegrand_of_valid K hΩ g p r ⟨hp.1, hmem⟩]
    grind
  · rw [parabolicDuhamelIntegrand_of_not_valid K hΩ g p r (hmem ·.2)]
    refine (hlat p ⟨hp.1, ?_⟩).symm
    rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩa p.1).frontier_eq]
    exact ⟨hp.2, hmem⟩

/-- The slice integrand is continuous on the closed cylinder, and equals the classical
solution there, which is smooth in the open cylinder and has the stated trace data. -/
theorem slice_regularity {B} hΩa
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
    g (hgs : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) T
    (hgU : tsupport g ⊆ duhamelFiber Ω γ T) r :
    ∃ V,
      (∃ C, 0 ≤ C ∧ ∀ p ∈ sliceClosedCylinder Ω γ r, |V p| ≤ C) ∧
      ContinuousOn V (sliceClosedCylinder Ω γ r) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) V (sliceOpenCylinder Ω γ r) ∧
      (∀ p ∈ sliceOpenCylinder Ω γ r,
        scalarParabolicOperator B (fun _ _ => 0) V p = 0) ∧
      (∀ v ∈ closure (movingDomain Ω γ r), V (r, v) = g (r, v)) ∧
      ∀ p ∈ sliceClosedCylinder Ω γ r,
        parabolicDuhamelIntegrand K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) g p r
          = V p := by
  obtain ⟨V, ⟨hbd, hcont, hsm, heq, hterm, hlat⟩, hVs⟩ :
    ∃ V,
    ParabolicProbe.IsClassicalScalarTerminalSolution Ω γ (zIndependentCoefficient B) r
      (sliceBorel g hgs.continuous hgc r) V ∧
    ∀ s hsr y,
      V (s, y.1) = parabolicSourceIntegral K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) g s r hsr y := by
    obtain ⟨Q, -, -, -, -, -, h6, -, -, -, h10⟩ := hP (fun σ y z z' => rfl)
    obtain ⟨V, hV, hVQ, -⟩ := h10 r (sliceBorel g hgs.continuous hgc r)
      (by
        have hsub : tsupport (fun v => g (r, v)) ⊆
            Prod.snd '' (tsupport g ∩ Prod.fst ⁻¹' {r}) := by
          apply closure_minimal
          · intro v hv
            exact ⟨(r, v), ⟨subset_closure hv, rfl⟩, rfl⟩
          · exact ((hgc.inter_right (isClosed_eq continuous_fst continuous_const)).image
              continuous_snd).isClosed
        refine ⟨hgs.comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
        · exact ((hgc.inter_right (isClosed_eq continuous_fst continuous_const)).image
            continuous_snd).of_isClosed_subset (isClosed_tsupport _) hsub
        · intro v hv
          obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hsub hv
          have : p = (r, p.2) := Prod.ext hp2 rfl
          have h := (hgU hp1).2
          rw [hp2] at h
          exact h)
    refine ⟨V, hV, fun s hsr y => ?_⟩
    rw [hVQ s hsr y, h6]
    rfl
  refine ⟨V, hbd, hcont, hsm, heq, fun v hv => ?_,
    integrand_eq_slice_solution K hΩa _ g r V hlat hVs⟩
  exact hterm (r, v) ⟨rfl, hv⟩

/-- A compactly supported source vanishes at all times outside a bounded interval. -/
theorem exists_time_range (g : TimeVelocity d → ℝ) (hgc : HasCompactSupport g) :
    ∃ a b, ∀ r, r ∉ Icc a b → ∀ v, g (r, v) = 0 := by
  have hK := hgc.image continuous_fst
  obtain ⟨b, hb⟩ := hK.bddAbove
  obtain ⟨a, ha⟩ := hK.bddBelow
  refine ⟨a, b, fun r hr v => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact hr ⟨ha ⟨_, hmem, rfl⟩, hb ⟨_, hmem, rfl⟩⟩

section
variable {B : CoefficientField d} (hΩa : IsAdmissibleEvolutionDomain Ω) (hγ : Continuous γ)
  (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
  (g : TimeVelocity d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
  (hgc : HasCompactSupport g) (T : ℝ) (hgU : tsupport g ⊆ duhamelFiber Ω γ T)
include hγ hP hgn hgs hgc hgU

/-- **Continuity of the Duhamel potential** on the closed region
`{s ≤ T, v ∈ closure Ω_s}`, by dominated convergence in the source time. -/
theorem continuousWithinAt_duhamelPotential
    p₀ (hp₀ : p₀ ∈ duhamelClosedFiber Ω γ T) :
    ContinuousWithinAt
      (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g)
      (duhamelClosedFiber Ω γ T) p₀ := by
  have hΩ := measurableSet_of_isAdmissibleEvolutionDomain hΩa
  obtain ⟨a, b, hab⟩ := exists_time_range g hgc
  obtain ⟨C, hC⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  have hgb := fun p => (le_abs_self _).trans (hC p)
  have hgm := hgs.continuous.measurable
  have hg : ∀ r, Measurable (fun v => g (r, v)) := fun r =>
    hgm.comp (measurable_const.prodMk measurable_id)
  let F := fun p ↦ (Ioc p.1 T).indicator (parabolicDuhamelIntegrand K hΩ g p)
  have hW : parabolicDuhamelPotential K hΩ T g = fun p => ∫ r, F p r :=
    funext fun p => (integral_indicator measurableSet_Ioc).symm
  have hF0 : ∀ p r, r ∉ Icc a b → F p r = 0 := by
    intro p r hr
    by_cases h : r ∈ Ioc p.1 T
    · exact (indicator_of_mem h _).trans
        (parabolicDuhamelIntegrand_eq_zero_of_slice K hΩ g hg p r (hab r hr))
    · exact indicator_of_notMem h _
  have hbd : ∀ p r, ‖F p r‖ ≤ (Icc a b).indicator (fun _ => C) r := by
    intro p r
    by_cases hr : r ∈ Icc a b
    · rw [indicator_of_mem hr, Real.norm_eq_abs]
      by_cases h : r ∈ Ioc p.1 T
      · change |(Ioc p.1 T).indicator (parabolicDuhamelIntegrand K hΩ g p) r| ≤ C
        rw [indicator_of_mem h,
          abs_of_nonneg (parabolicDuhamelIntegrand_nonneg K hΩ g hg hgn p r)]
        exact parabolicDuhamelIntegrand_le K hΩ g hg hgn C hgb p r
      · change |(Ioc p.1 T).indicator (parabolicDuhamelIntegrand K hΩ g p) r| ≤ C
        rw [indicator_of_notMem h, abs_zero]
        grind
    · rw [indicator_of_notMem hr, hF0 p r hr, norm_zero]
  rw [hW]
  refine continuousWithinAt_of_dominated
    (Eventually.of_forall fun p => ((fun p =>
      ((measurable_parabolicDuhamelIntegrand K hΩ hγ g hgm).comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioc) p).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall (hbd p))
      ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)] with r hr
  rcases lt_trichotomy r p₀.1 with h | h | h
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_
      (indicator_of_notMem (absurd ·.1 (not_lt.2 h.le)) _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds h)] with p hp
    exact indicator_of_notMem (absurd ·.1 (not_lt.2 hp.le)) _
  · exact absurd h hr
  · by_cases hrT : r ≤ T
    · obtain ⟨V, -, hVc, -, -, -, hVeq⟩ := slice_regularity K hΩa hP g hgs hgc T hgU r
      have hnh : sliceClosedCylinder Ω γ r ∈ 𝓝[duhamelClosedFiber Ω γ T] p₀ :=
        mem_nhdsWithin.2 ⟨{p | p.1 < r}, isOpen_lt continuous_fst continuous_const, h,
          fun p hp => ⟨hp.1.le, hp.2.2⟩⟩
      refine (((hVc.congr hVeq) p₀ ⟨h.le, hp₀.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq ?_ (indicator_of_mem (show r ∈ Ioc p₀.1 T from ⟨h, hrT⟩) _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds h)] with p hp
      exact indicator_of_mem (show r ∈ Ioc p.1 T from ⟨hp, hrT⟩) _
    · have hz : ∀ p, F p r = 0 := fun p =>
        indicator_of_notMem (hrT ·.2) _
      simp [hz]
      exact continuousWithinAt_const

/-- Continuity of the Duhamel potential on the closed region. -/
theorem continuousOn_duhamelPotential :
    ContinuousOn
      (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g)
      (duhamelClosedFiber Ω γ T) :=
  fun p₀ hp₀ => continuousWithinAt_duhamelPotential K hΩa hγ hP g hgn hgs hgc T hgU p₀ hp₀

end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# The terminal trace of a source slice against a test function

For a test `ψ` supported in `{(σ,v,z) : σ < T, v ∈ Ω_σ}`, the left limit at `σ = r` of
`u_r(σ, v) ψ(σ, v, z)` is `g(r, v) ψ(r, v, z)`, where `u_r` is the zero-extended slice integrand.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
variable (K : MovingFiberKernel Ω γ)

section
variable {B : CoefficientField d} (hΩa : IsAdmissibleEvolutionDomain Ω) (hγ : Continuous γ)
  (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
  (g : TimeVelocity d → ℝ) (hgs : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (T : ℝ)
  (hgU : tsupport g ⊆ duhamelFiber Ω γ T)
include hγ hP hgs hgc hgU

/-- The slice integrand has the terminal value `g(r,v)` as a left limit at interior points. -/
theorem slice_leftLimit r v
    (hv : (r, v) ∈ duhamelFiber Ω γ T) :
    Tendsto (fun t => parabolicDuhamelIntegrand K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩa) g (t, v) r) (𝓝[<] r)
      (𝓝 (g (r, v))) := by
  obtain ⟨V, -, hVc, -, -, hterm, hVeq⟩ := slice_regularity K hΩa hP g hgs hgc T hgU r
  have hcl : (r, v) ∈ sliceClosedCylinder Ω γ r := ⟨le_rfl, subset_closure hv.2⟩
  have hev : ∀ᶠ t in 𝓝[<] r, (t, v) ∈ sliceClosedCylinder Ω γ r := by
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt.eventually ((isOpen_duhamelFiber (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T).mem_nhds hv)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht2
    exact ⟨le_of_lt ht2, subset_closure ht.2⟩
  have h1 := (hVc _ hcl).tendsto.comp (by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev⟩
    exact ((continuous_id.prodMk continuous_const).tendsto r).mono_left nhdsWithin_le_nhds)
  rw [hterm v hcl.2] at h1
  refine h1.congr' ?_
  filter_upwards [hev] with t ht
  grind

/-- The left limit of `u_r ψ` at `σ = r` is `g(r,v) ψ(r,v,z)`. -/
theorem slice_terminal_limit C
    (hub : ∀ p r, |parabolicDuhamelIntegrand K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩa) g p r| ≤ C)
    {ψ} (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ evolutionToTimeVelocity d ⁻¹' duhamelFiber Ω γ T)
    r w :
    Tendsto (fun t => parabolicDuhamelIntegrand K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩa) g (t, w.1) r * ψ (packQ d (t, w)))
      (𝓝[<] r) (𝓝 (g (r, w.1) * ψ (packQ d (r, w)))) := by
  have hψt : Tendsto (fun t => ψ (packQ d (t, w))) (𝓝[<] r) (𝓝 (ψ (packQ d (r, w)))) :=
    ((hψ.comp (continuous_packQ.comp (continuous_id.prodMk continuous_const))).tendsto r).mono_left
      nhdsWithin_le_nhds
  by_cases h0 : ψ (packQ d (r, w)) = 0
  · rw [h0, mul_zero]
    refine squeeze_zero_norm (fun t => ?_) (by
      have := (hψt.abs).const_mul C
      simpa [h0] using this)
    rw [Real.norm_eq_abs, abs_mul]
    bound
  · refine (slice_leftLimit K hΩa hγ hP g hgs hgc T hgU r w.1 ?_).mul hψt
    simpa only [mem_preimage, evolutionToTimeVelocity_packQ] using hψs (subset_closure h0)

end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# The weak equation of the Duhamel potential

Integrating the slice identities `∫_{σ<r} u_r Lop^*ψ + ∫ g(r,·)ψ(r,·) = 0` over the source time
`r` (Fubini) gives `∫ W Lop^*ψ = -∫ g ψ` for every test `ψ` supported in `π ⁻¹' U₀`, where `W` is
the parabolic Duhamel potential regarded as a `z`-independent function of the packed point.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
variable (K : MovingFiberKernel Ω γ)

/-- The potential is the integral of the integrand over all later source times. -/
theorem potential_eq_integral_Ioi
    {hΩ : MeasurableSet Ω} (g : TimeVelocity d → ℝ) (hg : ∀ r, Measurable (fun v : PDE.Vec d => g (r, v))) (T : ℝ) (hgU : tsupport g ⊆ duhamelFiber Ω γ T) p :
    parabolicDuhamelPotential K hΩ T g p =
      ∫ r in Ioi p.1, parabolicDuhamelIntegrand K hΩ g p r := by
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun r hr => ?_)
  refine parabolicDuhamelIntegrand_eq_zero_of_slice K hΩ g hg p r (fun v => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact absurd (hgU h).1 (not_lt.2 (not_lt.1 fun h => hr.2 ⟨hr.1, h.le⟩))

/-- **The weak equation of the Duhamel potential.**  For every smooth compactly supported test
`ψ` with support in the preimage of `U₀`, `∫ W Lop^* ψ = -∫ g ψ`. -/
theorem duhamel_weak_identity {B}
    hΩa (hγ : Continuous γ)
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B))
    {b} (hb : IsSmoothDrift b)
    g (hgn : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) T (hgU : tsupport g ⊆ duhamelFiber Ω γ T)
    {ψ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ evolutionToTimeVelocity d ⁻¹' duhamelFiber Ω γ T) :
    (∫ x, parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g
        (evolutionToTimeVelocity d x) *
        transportedAdjoint (zIndependentCoefficient B) b ψ x) =
      -∫ x, g (evolutionToTimeVelocity d x) * ψ x := by
  have hΩ := measurableSet_of_isAdmissibleEvolutionDomain hΩa
  obtain ⟨a, b₀, hab⟩ := exists_time_range g hgc
  obtain ⟨C, hC⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  have hgb := fun p => (le_abs_self _).trans (hC p)
  have hC0 := (hgn (0, 0)).trans (hgb _)
  have hgm := hgs.continuous.measurable
  have hg : ∀ r, Measurable (fun v => g (r, v)) := fun r =>
    hgm.comp (measurable_const.prodMk measurable_id)
  have hmeas := measurable_parabolicDuhamelIntegrand K hΩ hγ g hgm
  have hub : ∀ p r, |parabolicDuhamelIntegrand K hΩ g p r| ≤ C := fun p r => by
    rw [abs_of_nonneg (parabolicDuhamelIntegrand_nonneg K hΩ g hg hgn p r)]
    exact parabolicDuhamelIntegrand_le K hΩ g hg hgn C hgb p r
  let Λ := fun q =>
    transportedAdjoint (zIndependentCoefficient B) b ψ (packQ d q)
  let Ψ := fun q => ψ (packQ d q)
  have hΛc :=
    (contDiff_transportedAdjoint hB hb hψ).continuous.comp continuous_packQ
  have per : ∀ r, (∫ q : ℝ × (PDE.Vec d × PDE.Vec d),
      {q : ℝ × (PDE.Vec d × PDE.Vec d) | q.1 < r}.indicator
        (fun q => parabolicDuhamelIntegrand K hΩ g (q.1, q.2.1) r * Λ q) q) +
      ∫ w : PDE.Vec d × PDE.Vec d, g (r, w.1) * Ψ (r, w) = 0 := by
    intro r
    obtain ⟨V, -, -, hVsm, hVeq, -, hVint⟩ := slice_regularity K hΩa hP g hgs hgc T hgU r
    exact slice_weak_identity hB hb
      (isOpen_duhamelFiber (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ r)
      hVsm hVeq (fun p hp => hVint p ⟨hp.1.le, subset_closure hp.2⟩)
      (hmeas.comp (measurable_id.prodMk measurable_const)) C hC0 (hub · r) hψ hc r
      (fun x hx hxr => ⟨hxr, (hψs hx).2⟩)
      (fun w => g (r, w.1) * ψ (packQ d (r, w)))
      (slice_terminal_limit K hΩa hγ hP g hgs hgc T hgU C hub hψ.continuous hψs r)
  -- Fubini in the source time `r` and the packed coordinates `q`.
  let F1 := fun z =>
    {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) | z.2.1 < z.1}.indicator
      (fun z => parabolicDuhamelIntegrand K hΩ g (z.2.1, z.2.2.1) z.1 * Λ z.2) z
  have hbnd : Integrable (fun z =>
      (Icc a b₀).indicator (fun _ => C) z.1 * ‖Λ z.2‖)
      (volume.prod volume) :=
    Integrable.mul_prod ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by simp))) (hΛc.integrable_of_hasCompactSupport
        (hasCompactSupport_comp_packQ (hasCompactSupport_transportedAdjoint hc))).norm
  have hF1int : Integrable F1
      (volume.prod volume) := by
    refine hbnd.mono' (((hmeas.comp (((measurable_snd.fst).prodMk measurable_snd.snd.fst).prodMk
      measurable_fst)).mul (hΛc.measurable.comp measurable_snd)).indicator (measurableSet_lt measurable_snd.fst measurable_fst)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ (Icc a b₀).indicator (fun _ => C) z.1 * ‖Λ z.2‖ :=
      mul_nonneg (indicator_nonneg (fun _ _ => hC0) _) (norm_nonneg _)
    by_cases hz : z.2.1 < z.1
    · have hF : F1 z = parabolicDuhamelIntegrand K hΩ g (z.2.1, z.2.2.1) z.1 * Λ z.2 :=
        indicator_of_mem (show z ∈ {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) | z.2.1 < z.1} from hz) _
      rw [hF, norm_mul, Real.norm_eq_abs]
      by_cases hr : z.1 ∈ Icc a b₀
      · rw [indicator_of_mem hr]
        bound
      · rw [parabolicDuhamelIntegrand_eq_zero_of_slice K hΩ g hg _ _ (hab _ hr)]
        simpa using hnn
    · have hF : F1 z = 0 :=
        indicator_of_notMem
          (show z ∉ {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) | z.2.1 < z.1} from hz) _
      rw [hF, norm_zero]
      exact hnn
  let F2 := fun q => g (q.1, q.2.1) * Ψ q
  have hF2int : Integrable F2
      (volume.prod volume) :=
    ((hgs.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).mul
      (hψ.continuous.comp continuous_packQ)).integrable_of_hasCompactSupport (hasCompactSupport_comp_packQ hc).mul_left
  have hsum : (∫ r, ∫ q, F1 (r, q)) + ∫ r, ∫ w, F2 (r, w) = 0 := by
    rw [← integral_add hF1int.integral_prod_left hF2int.integral_prod_left]
    have : (fun r => (∫ q, F1 (r, q)) + ∫ w, F2 (r, w)) = fun _ => (0 : ℝ) := funext per
    rw [this, integral_zero]
  have hA : (∫ r, ∫ q, F1 (r, q)) =
      ∫ q : ℝ × (PDE.Vec d × PDE.Vec d), Λ q *
        parabolicDuhamelPotential K hΩ T g (q.1, q.2.1) := by
    rw [← integral_prod F1 hF1int, integral_prod_symm F1 hF1int]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have hfun : (fun r => F1 (r, q)) = (Ioi q.1).indicator
        (Λ q * parabolicDuhamelIntegrand K hΩ g (q.1, q.2.1) ·) := by
      funext r
      by_cases hr : q.1 < r
      · rw [indicator_of_mem (show r ∈ Ioi q.1 from hr)]
        exact (indicator_of_mem (show (r, q) ∈ {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) |
          z.2.1 < z.1} from hr) _).trans (mul_comm _ _)
      · rw [indicator_of_notMem (show r ∉ Ioi q.1 from hr)]
        exact indicator_of_notMem (show (r, q) ∉ {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) |
          z.2.1 < z.1} from hr) _
    have hq : ∫ r, F1 (r, q) = Λ q * ∫ r in Ioi q.1,
        parabolicDuhamelIntegrand K hΩ g (q.1, q.2.1) r := by rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul]
    show (∫ r, F1 (r, q)) = Λ q * parabolicDuhamelPotential K hΩ T g (q.1, q.2.1)
    rw [hq, potential_eq_integral_Ioi K g hg T hgU (q.1, q.2.1)]
  have hM : (∫ r, ∫ w, F2 (r, w)) = ∫ q : ℝ × (PDE.Vec d × PDE.Vec d), F2 q :=
    (integral_prod F2 hF2int).symm
  rw [hA, hM] at hsum
  have e1 : (∫ x, parabolicDuhamelPotential K hΩ T g (evolutionToTimeVelocity d x) *
      transportedAdjoint (zIndependentCoefficient B) b ψ x) =
      ∫ q : ℝ × (PDE.Vec d × PDE.Vec d), Λ q *
        parabolicDuhamelPotential K hΩ T g (q.1, q.2.1) := by
    rw [integral_evolution_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [evolutionToTimeVelocity_packQ, Λ]
    ring
  have e2 : (∫ x, g (evolutionToTimeVelocity d x) * ψ x) = ∫ q, F2 q := by
    rw [integral_evolution_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [evolutionToTimeVelocity_packQ, F2, Ψ]
  rw [e1, e2]
  linarith

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Smoothness and the classical source equation for the parabolic Duhamel potential

The packed function `(σ, v, z) ↦ W(σ, v)` is a distributional solution of `Lop u = -g` on the
preimage of `U₀`, so Hörmander's theorem gives a smooth
representative, which equals the continuous `W` pointwise.  The weak equation then becomes the
classical equation `∂_σ W + B : D_v² W = -g` in `U₀`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology MatrixOrder

variable {n : ℕ}

/-- Hörmander regularity for a distributional solution of `Lop u = g` with smooth `g`
(packed coordinates). -/
theorem exists_smooth_representative_transported_source {lam Lam m}
    {B} {b} (hlam : 0 < lam)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (hm : 0 < m) (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    {U} (hU : IsOpen U) {u g}
    (hu : IsWeakTransportedSolution B b U u g) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∃ f : EvolutionVec n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f := by
  obtain ⟨hX, hspan⟩ :=
    hormander_hypotheses_transportedFields hlam hB_smooth hB_ell hb_smooth hm hb_coercive U
  exact exists_smooth_aeRepresentative_of_hormander hU _ _ _ _ hX hspan contDiffOn_const
    (hasWeakHormanderEquation_transportedFields hlam hB_smooth hB_ell hb_smooth hu hg)

section Potential

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
variable (K : MovingFiberKernel Ω γ)

/-- The lift `(σ, v) ↦ (σ, v, 0)` is smooth. -/
theorem contDiff_zeroLift : ContDiff ℝ (⊤ : ℕ∞) (fun p =>
    packPoint p.1 p.2 0 : TimeVelocity d → EvolutionVec d) := by
  have : (fun p : TimeVelocity d => packPoint p.1 p.2 0) =
      (evolutionProdCLE d).symm ∘ (fun p => (p.1, (p.2, 0))) := rfl
  exact (evolutionProdCLE d).symm.contDiff.comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

/-- **Smoothness and the source equation.**  Under Hörmander's theorem (``), the Duhamel
potential is smooth in `U₀` and satisfies `∂_σ W + B : D_v² W = -g` there. -/
theorem duhamel_smooth_equation
    hΩa (hγ : Continuous γ) {lam Lam}
    {B} (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
    g (hgn : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) T (hgU : tsupport g ⊆ duhamelFiber Ω γ T) :
    ContDiffOn ℝ (⊤ : ℕ∞)
        (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g)
        (duhamelFiber Ω γ T) ∧
      ∀ p ∈ duhamelFiber Ω γ T,
        scalarParabolicOperator B (fun _ _ => 0)
          (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g)
          p = -g p := by
  have hΩ := measurableSet_of_isAdmissibleEvolutionDomain hΩa
  set W := parabolicDuhamelPotential K hΩ T g with hW
  obtain ⟨hsm, hsymm, hell⟩ := SectionTwo.sectionTwoCoefficient_fullBounds lam Lam B hB
  have hlam : 0 < lam := hB.1
  have hb : IsSmoothDrift (SectionTwo.identityDrift d) := SectionTwo.identityDrift_smooth d
  have hcoerc := (SectionTwo.identityDrift_bounds d).2
  set Qp := evolutionToTimeVelocity d with hQp
  have hU₀ : IsOpen (duhamelFiber Ω γ T) :=
    isOpen_duhamelFiber (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T
  have hU : IsOpen (Qp ⁻¹' duhamelFiber Ω γ T) := hU₀.preimage Qp.continuous
  have hWc : ContinuousOn W (duhamelFiber Ω γ T) :=
    (continuousOn_duhamelPotential K hΩa hγ hP g hgn hgs hgc T hgU).mono
      (fun _ hp =>
        ⟨hp.1.le, subset_closure hp.2⟩)
  have hWQ : ContinuousOn (fun x => W (Qp x)) (Qp ⁻¹' duhamelFiber Ω γ T) :=
    hWc.comp Qp.continuous.continuousOn (fun x hx => hx)
  -- the weak equation on the packed set
  have hweak : IsWeakTransportedSolution (zIndependentCoefficient B) (SectionTwo.identityDrift d)
      (Qp ⁻¹' duhamelFiber Ω γ T) (fun x => W (Qp x)) (fun x => -g (Qp x)) := by
    refine ⟨hWQ.locallyIntegrableOn hU.measurableSet, fun ψ hψ hc hs => ?_⟩
    have hfull := duhamel_weak_identity K hΩa hγ hP hsm hb g hgn hgs hgc T hgU hψ hc hs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [neg_mul, integral_neg]
      exact hfull
    · intro x hx
      have : x ∉ tsupport ψ := fun h => hx (hs h)
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · intro x hx
      have : x ∉ tsupport ψ := fun h => hx (hs h)
      rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ this, mul_zero]
  have hg' : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => -g (Qp x)) (Qp ⁻¹' duhamelFiber Ω γ T) :=
    ((hgs.comp Qp.contDiff).neg).contDiffOn
  obtain ⟨f, hf, hae⟩ := exists_smooth_representative_transported_source hlam hsm hell hb
    one_pos hcoerc hU hweak hg'
  have heq : EqOn (fun x => W (Qp x)) f (Qp ⁻¹' duhamelFiber Ω γ T) :=
    Measure.eqOn_open_of_ae_eq hae hU hWQ hf.continuousOn
  -- smoothness of `W`
  have hι : ∀ p : TimeVelocity d, Qp (packPoint p.1 p.2 (0 : PDE.Vec d)) = p := fun p => by
    simp [hQp, evolutionToTimeVelocity]
  have hmaps : MapsTo (fun p : TimeVelocity d => packPoint p.1 p.2 (0 : PDE.Vec d))
      (duhamelFiber Ω γ T) (Qp ⁻¹' duhamelFiber Ω γ T) := fun p hp => by
    simpa only [mem_preimage, hι] using hp
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) W (duhamelFiber Ω γ T) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ fun p : TimeVelocity d =>
        packPoint p.1 p.2 (0 : PDE.Vec d)) (duhamelFiber Ω γ T) :=
      hf.comp contDiff_zeroLift.contDiffOn hmaps
    refine h1.congr fun p hp => ?_
    have := heq (hmaps hp)
    simpa only [hι, Function.comp_apply] using this
  refine ⟨hsmooth, ?_⟩
  -- the classical equation
  have hBc : ∀ i j, Continuous (fun p : TimeVelocity d => B p.1 p.2 i j) := fun i j =>
    (hsm i j).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk
      (continuous_const : Continuous fun _ : TimeVelocity d => (0 : PDE.Vec d))))
  have hopc : ContinuousOn (scalarParabolicOperator B (fun _ _ => 0) W) (duhamelFiber Ω γ T) := by
    have hu :=
      isScalarC12On_of_isOpen_contDiffOn_two hU₀ (hsmooth.of_le (by norm_num))
    have hfun : scalarParabolicOperator B (fun _ _ => 0) W = fun p =>
        scalarTimeDerivative W p + ∑ i, ∑ j, B p.1 p.2 i j * scalarSpatialHessian W p i j := by
      funext p
      simp [scalarParabolicOperator_apply, matrixContraction, PDE.vecDot]
    rw [hfun]
    refine hu.continuousOn_scalarTimeDerivative.add (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => (hBc i j).continuousOn.mul ?_)
    exact (show Continuous (fun A : PDE.Mat d => A i j) from
      (continuous_apply j).comp (continuous_apply i)).comp_continuousOn
        hu.continuousOn_scalarSpatialHessian
  have hopQ : ContinuousOn (fun x => scalarParabolicOperator B (fun _ _ => 0) W (Qp x))
      (Qp ⁻¹' duhamelFiber Ω γ T) := hopc.comp Qp.continuous.continuousOn (fun x hx => hx)
  have hgQ : Continuous (fun x => g (Qp x)) := hgs.continuous.comp Qp.continuous
  have hzero : ∀ x ∈ Qp ⁻¹' duhamelFiber Ω γ T,
      scalarParabolicOperator B (fun _ _ => 0) W (Qp x) + g (Qp x) = 0 := by
    have hcont : ContinuousOn (fun x => scalarParabolicOperator B (fun _ _ => 0) W (Qp x) +
        g (Qp x)) (Qp ⁻¹' duhamelFiber Ω γ T) := hopQ.add hgQ.continuousOn
    have hae0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn hU.measurableSet) (fun ψ hψ hc hs => by
        have h1 := integral_transportedAdjoint_zIndep hsm hb hU₀ hsmooth hψ hc hs
        have h2 := hweak.2 ψ hψ hc hs
        have iA := integrable_evolution_mul_test hopQ hψ.continuous hc hs
        have iG := integrable_evolution_mul_test hgQ.continuousOn hψ.continuous hc hs
        have hAeq : (∫ x in Qp ⁻¹' duhamelFiber Ω γ T,
            scalarParabolicOperator B (fun _ _ => 0) W (Qp x) * ψ x) =
            ∫ x, scalarParabolicOperator B (fun _ _ => 0) W (Qp x) * ψ x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
        have hGeq : (∫ x in Qp ⁻¹' duhamelFiber Ω γ T, -g (Qp x) * ψ x) =
            -∫ x, g (Qp x) * ψ x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero])]
          simp only [neg_mul, integral_neg]
        rw [hAeq] at h1
        have h3 : (∫ x, scalarParabolicOperator B (fun _ _ => 0) W (Qp x) * ψ x) +
            ∫ x, g (Qp x) * ψ x = 0 := by
          have := h1.symm.trans h2
          rw [hGeq] at this
          linarith
        have : (fun x => ψ x • (scalarParabolicOperator B (fun _ _ => 0) W (Qp x) + g (Qp x))) =
            fun x => scalarParabolicOperator B (fun _ _ => 0) W (Qp x) * ψ x + g (Qp x) * ψ x := by
          funext x; simp only [smul_eq_mul]; ring
        rw [this, integral_add iA iG, h3])
    have hae1 : (fun x => scalarParabolicOperator B (fun _ _ => 0) W (Qp x) + g (Qp x))
        =ᵐ[volume.restrict (Qp ⁻¹' duhamelFiber Ω γ T)] fun _ => (0 : ℝ) :=
      (ae_restrict_iff' hU.measurableSet).2 hae0
    exact Measure.eqOn_open_of_ae_eq hae1 hU hcont continuousOn_const
  intro p hp
  have := hzero (packPoint p.1 p.2 (0 : PDE.Vec d)) (hmaps hp)
  rw [hι] at this
  linarith

end Potential

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# The Duhamel potential as a Green integral

For a starting point `(s, v)` in `U₀` and any `z`, the parabolic Duhamel potential `W(s,v)` is the
integral of `g(s + τ, w₁)` against the Green measure `Γ` of the supplied evolution kernel from the
Dirac mass at `(v, z)` with horizon `T - s`: the Green identity of Lemma 2.3, carried to the
parabolic marginal, in absolute time.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal ProbabilityTheory

/-- Integration over the elapsed-time carrier is Lebesgue integration over `(0, L)`. -/
theorem integral_elapsed_eq L (hL : 0 < L) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ τ : ElapsedTime (ENNReal.ofReal L), f τ.1 ∂elapsedVolume (ENNReal.ofReal L) =
      ∫ x in Ioo 0 L, f x := by
  have h2 : (elapsedVolume (ENNReal.ofReal L)).map
      Subtype.val = volume.restrict (Ioo 0 L) := by
    have he : {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ENNReal.ofReal L} = Ioo 0 L := by
      ext τ
      simp [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff hL]
    exact (map_comap_subtype_coe (measurableSet_elapsedTime (ENNReal.ofReal L)) volume).trans
      (by rw [he])
  rw [← (integral_map (μ := elapsedVolume (ENNReal.ofReal L))
    measurable_subtype_coe.aemeasurable (f := f) hf.aestronglyMeasurable), h2]

/-- A translation of the elapsed-time interval. -/
theorem integral_Ioo_shift (f : ℝ → ℝ) s L (hL : 0 ≤ L) :
    ∫ x in Ioo 0 L, f (s + x) = ∫ r in Ioc s (s + L), f r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_of_le (by linarith)]
  simp

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
variable (K : MovingFiberKernel Ω γ)

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Lemma 2.3: parabolic Duhamel potentials

Let `P` be the parabolic marginal kernel (`parabolicMarginalKernel`) of a moving-fiber kernel with
the parabolic marginal bundle for a `z`-independent smooth elliptic coefficient `B`, and let
`0 ≤ g ∈ C_c^∞(U₀)` with `U₀ = {(σ, v) : σ < T, v ∈ Ω_σ}`.  The parabolic Duhamel potential
`W(σ, v) = ∫_σ^T ∫ g(r, w) P_{σ,r}(v, dw) dr` is smooth in `U₀`, satisfies
`0 ≤ W ≤ (T - σ) sup g` and `∂_σ W + B : D_v² W = -g` in `U₀`, and extends continuously by zero
to the terminal face `σ = T` and the lateral frontier.  Hörmander's theorem enters only through the
explicit hypothesis ``.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Evolution
open scoped Topology

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- **Parabolic Duhamel lemma** (Lemma 2.3), without the transport data. -/
theorem parabolic_duhamel
    hΩ (hγ : IsContinuousPiecewiseC1 γ) {lam Lam}
    {B} (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
    K
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) (zIndependentCoefficient B) K)
    T g (hg0 : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ {p : TimeVelocity d | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1}) :
    ContDiffOn ℝ (⊤ : ℕ∞)
        (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
        {p : TimeVelocity d | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1} ∧
      (∀ p ∈ {p : TimeVelocity d | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1},
        0 ≤ parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p ∧
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p ≤
          (T - p.1) * ⨆ q, g q) ∧
      (∀ p ∈ {p : TimeVelocity d | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1},
        scalarParabolicOperator B (fun _ _ => 0)
          (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
          p = -g p) ∧
      ContinuousOn
        (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
        {p : TimeVelocity d | p.1 ≤ T ∧ p.2 ∈ closure (movingDomain Ω γ p.1)} ∧
      (∀ p, p.1 = T →
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p = 0) ∧
      (∀ p, p.2 ∈ frontier (movingDomain Ω γ p.1) →
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p =
          0) := by
  have hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ
  have hγc := hγ.1
  obtain ⟨hsmooth, heq⟩ := duhamel_smooth_equation K hΩ hγc hB hP g hg0 hgs hgc T hgU
  have hg : ∀ r, Measurable (fun v => g (r, v)) := fun r =>
    hgs.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨C, hC⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  refine ⟨hsmooth, fun p hp => ⟨parabolicDuhamelPotential_nonneg K hΩm T g hg hg0 p,
    parabolicDuhamelPotential_le K hΩm T g hg hg0 _ (fun p => le_ciSup ⟨C, by
      rintro _ ⟨p, rfl⟩
      exact (le_abs_self _).trans (hC p)⟩ p) p hp.1.le⟩, heq,
    continuousOn_duhamelPotential K hΩ hγc hP g hg0 hgs hgc T hgU,
    fun p hp => parabolicDuhamelPotential_eq_zero_of_terminal_le K hΩm T g p hp.ge,
    fun p hp => parabolicDuhamelPotential_eq_zero_of_not_mem K hΩm T g p ?_⟩
  rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩ p.1).frontier_eq] at hp
  exact hp.2

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Proposition 4.2: the parabolic source potential on the whole space

In the whole-space case (`Ω = ℝ^d`, stationary curve, `σ₀ = 0`, `S = 1`) and for
`0 ≤ F ∈ C_c^∞((0,1) × ℝ^d)`, the source potential
`W(r, v) = ∫_r^1 ∫ F(t, w) P_{r,t}(v, dw) dt` is nonnegative, bounded by `‖F‖_∞` on
`[0,1] × ℝ^d`, vanishes at `r = 1`, and is a classical solution of
`∂_r W + B : D_v² W = -F` (smooth in `r < 1`).  This is the whole-space case of the parabolic
Duhamel lemma.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

variable {d : ℕ}

/-- **Proposition 4.2.** -/
theorem occupation_potential {lam Lam}
    {B} (hB : IsSectionTwoCoefficient lam Lam B)
    K
    (hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => 0)
      (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d))
      (zIndependentCoefficient B) K)
    (F : TimeVelocity d → ℝ) (hF0 : ∀ p, 0 ≤ F p) (hFs : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (hFsupp : tsupport F ⊆ Ioo 0 1 ×ˢ univ) :
    (∀ p, 0 ≤ parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F p) ∧
      BddAbove ((parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F) ''
          (Icc 0 1 ×ˢ univ)) ∧
      sSup ((parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F) ''
          (Icc 0 1 ×ˢ univ)) ≤ ⨆ z, F z ∧
      (∀ v, parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F (1, v) = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F)
        {p : TimeVelocity d | p.1 < 1} ∧
      ∀ p, p.1 < 1 →
        scalarParabolicOperator B (fun _ _ => 0) (parabolicDuhamelPotential K
          (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F) p =
          -F p := by
  have hΩ := wholeSpace_admissible d
  obtain ⟨hsm, -, heq, -, -, -⟩ := parabolic_duhamel hΩ (zeroCurve_piecewiseC1 d) hB K hP 1 F hF0 hFs hFc (by
    intro p hp
    have := hFsupp hp
    exact ⟨this.1.2, by rw [movingDomain_wholeSpace]; exact mem_univ _⟩)
  have hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ
  have hg : ∀ r, Measurable (fun v => F (r, v)) := fun r =>
    hFs.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨C, hC⟩ := hFs.continuous.bounded_above_of_compact_support hFc
  have hgb := fun p => le_ciSup ⟨C, by
    rintro _ ⟨p, rfl⟩
    exact (le_abs_self _).trans (hC p)⟩ p
  have hle : ∀ p, p.1 ∈ Icc 0 1 →
      parabolicDuhamelPotential K hΩm 1 F p ≤ ⨆ q, F q := by
    intro p hp
    refine (parabolicDuhamelPotential_le K hΩm 1 F hg hF0 _ hgb p hp.2).trans ?_
    exact mul_le_of_le_one_left ((hF0 (0, 0)).trans (hgb _)) (by linarith [hp.1])
  refine ⟨parabolicDuhamelPotential_nonneg K hΩm 1 F hg hF0, ?_, ?_,
    fun v => parabolicDuhamelPotential_eq_zero_of_terminal_le K hΩm 1 F (1, v) le_rfl, ?_, ?_⟩
  · exact ⟨⨆ q, F q, by
      rintro _ ⟨p, hp, rfl⟩
      exact hle p hp.1⟩
  · refine csSup_le ⟨_, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hle p hp.1
  · exact hsm.mono fun p hp => ⟨hp, by rw [movingDomain_wholeSpace]; exact mem_univ _⟩
  · intro p hp
    exact heq p ⟨hp, by rw [movingDomain_wholeSpace]; exact mem_univ _⟩

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
