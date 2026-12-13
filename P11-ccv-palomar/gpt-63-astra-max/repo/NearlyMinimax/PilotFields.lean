module

public import NearlyMinimax.PairUStatistic

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

section
/-! Hilbert-space localization for unbounded square-integrable kernel fields. -/

namespace NearlyMinimax.LocalizationL2

variable {W E : Type*} [MeasurableSpace W]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : Measure W} [IsFiniteMeasure M]

/-- The finite-measure Cauchy bound, proved by integrating a nonnegative square. -/
theorem integral_sq_le_mass_mul_integral_sq {f : W → ℝ} (hf : MemLp f 2 M) :
    (∫ w, f w ∂M) ^ 2 ≤ M.real Set.univ * ∫ w, f w ^ 2 ∂M := by
  let a := ∫ w, f w ∂M
  let b := M.real Set.univ
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  by_cases hb0 : b = 0
  · have hM0 : M = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact (measureReal_eq_zero_iff).mp hb0
    simp [hM0]
  · have hi := hf.integrable (by norm_num)
    have hi2 := hf.integrable_sq
    have heq : (∫ w, (f w - a / b) ^ 2 ∂M) =
        (∫ w, f w ^ 2 ∂M) - (2 * (a / b)) * a + b * (a / b) ^ 2 := by
      have hfalg : (fun w => (f w - a / b) ^ 2) =
          (fun w => f w ^ 2 - (2 * (a / b)) * f w + (a / b) ^ 2) := by
        funext w
        ring
      rw [hfalg]
      have ha := integral_add (hi2.sub (hi.const_mul (2 * (a / b))))
        (integrable_const ((a / b) ^ 2) : Integrable (fun _ : W => (a / b) ^ 2) M)
      have hs := integral_sub hi2 (hi.const_mul (2 * (a / b)))
      simp only [Pi.sub_apply] at ha hs
      rw [ha, hs, integral_const_mul, integral_const]
      rfl
    have hnon : 0 ≤ (∫ w, f w ^ 2 ∂M) - (2 * (a / b)) * a + b * (a / b) ^ 2 := by
      rw [← heq]
      exact integral_nonneg fun _ => sq_nonneg _
    have hid : b * ((∫ w, f w ^ 2 ∂M) - (2 * (a / b)) * a + b * (a / b) ^ 2) =
        b * (∫ w, f w ^ 2 ∂M) - a ^ 2 := by
      field_simp
      ring
    nlinarith

section Hilbert

theorem inner_integral_right {x : E} {N : Measure W} {f : W → E}
    (hf : Integrable f N) :
    ⟪x, ∫ w, f w ∂N⟫ = ∫ w, ⟪x, f w⟫ ∂N :=
  ((innerSL ℝ x).integral_comp_comm hf).symm

section
variable {q : ℕ} {b : W → Fin q} (hb : Measurable b) {N P : Measure W} {f : W → E}

/-- The localization inequality for finitely many orthogonal blocks. The
block measures may be restrictions of one finite parameter measure. -/
theorem finite_block_integral_bound
    {N : Fin q → Measure W} [∀ c, IsFiniteMeasure (N c)]
    {F : Fin q → W → E} (hF : ∀ c, MemLp (F c) 2 (N c))
    (horth : ∀ c d, c ≠ d → ∀ᵐ v ∂N d, ∀ᵐ w ∂N c, ⟪F c w, F d v⟫ = 0)
    (L : ℝ) (hL : ∀ c, (N c).real Set.univ ≤ L) :
    ‖∑ c : Fin q, ∫ w, F c w ∂N c‖ ^ 2 ≤
      L * ∑ c : Fin q, ∫ w, ‖F c w‖ ^ 2 ∂N c := by
  let I := fun c => ∫ w, F c w ∂N c
  have hIorth := fun c d hcd =>
    show ⟪∫ w, (F c) w ∂(N c), ∫ v, (F d) v ∂(N d)⟫ = 0 by
      let N := N c
      let f := F c
      let g := F d
      rw [inner_integral_right ((hF d).integrable (by norm_num))]
      apply integral_eq_zero_of_ae
      filter_upwards [(horth c d hcd)] with v hv
      apply Eq.trans (real_inner_comm _ _)
      apply Eq.trans (inner_integral_right ((hF c).integrable (by norm_num)))
      exact integral_eq_zero_of_ae (hv.mono fun w hw => by
        change ⟪g v, f w⟫ = 0
        rw [real_inner_comm, hw])
  have hsum : ‖∑ c : Fin q, I c‖ ^ 2 = ∑ c : Fin q, ‖I c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro c _
    rw [inner_sum, Finset.sum_eq_single c]
    · exact real_inner_self_eq_norm_sq _
    · intro d _ hdc
      exact hIorth c d (Ne.symm hdc)
    simp
  change ‖∑ c : Fin q, I c‖ ^ 2 ≤ _
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  let M' := N c
  let f' := F c
  have norm_integral_sq_le_mass_mul_integral_norm_sq :
      ‖∫ w, f' w ∂M'‖ ^ 2 ≤ M'.real Set.univ * ∫ w, ‖f' w‖ ^ 2 ∂M' := by
    have hsq :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm (f := f') (μ := M')) 2
    exact hsq.trans (integral_sq_le_mass_mul_integral_sq (hF c).norm)
  exact norm_integral_sq_le_mass_mul_integral_norm_sq.trans
    (mul_le_mul_of_nonneg_right (hL c) (integral_nonneg fun _ => sq_nonneg _))

include hb

/-- Integrating over a measurable finite partition is summing the block integrals. -/
theorem integral_eq_sum_fibers
    (hf : Integrable f M) :
    (∫ w, f w ∂M) = ∑ c : Fin q, ∫ w in {v | b v = c}, f w ∂M := by
  classical
  have hB : ∀ c, MeasurableSet {v | b v = c} := fun c => measurableSet_eq_fun hb measurable_const
  have hi :=
    fun c => hf.indicator (hB c)
  refine Eq.trans ?_ <| Eq.trans (integral_finsetSum _ (fun c _ => hi c)) (Finset.sum_congr rfl
    (fun c _ => integral_indicator (hB c)))
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    change f w = ∑ c : Fin q, ({v | b v = c} : Set W).indicator f w
    rw [Finset.sum_eq_single (b w)]
    · simp
    · intro c _ hc
      simp [Set.indicator, Ne.symm hc]
    simp

/-- A finite partition with mutually orthogonal kernel blocks gains the largest
block mass instead of the total mass in the integral Cauchy bound. -/
theorem partition_localization_bound
    {K : W → E} (hK : MemLp K 2 M)
    (horth : ∀ w v, b w ≠ b v → ⟪K w, K v⟫ = 0)
    {L : ℝ} (hL : ∀ c, M.real {w | b w = c} ≤ L) :
    ‖∫ w, K w ∂M‖ ^ 2 ≤ L * ∫ w, ‖K w‖ ^ 2 ∂M := by
  have hB : ∀ c, MeasurableSet {w | b w = c} := fun c => measurableSet_eq_fun hb measurable_const
  have hsum := finite_block_integral_bound (fun c => hK.restrict _) (fun c d hcd => by
      filter_upwards [ae_restrict_mem (hB d)] with v hv
      filter_upwards [ae_restrict_mem (hB c)] with w hw
      exact horth w v (by
        change b w = c at hw
        change b v = d at hv
        rw [hw, hv]
        exact hcd))
    L (fun c => by simpa only [measureReal_restrict_apply_univ] using hL c)
  rw [← integral_eq_sum_fibers hb (hK.integrable (by norm_num))] at hsum
  have hscalar : (∑ c : Fin q, ∫ w in {v | b v = c}, ‖K w‖ ^ 2 ∂M) =
      ∫ w, ‖K w‖ ^ 2 ∂M := (integral_eq_sum_fibers (E := ℝ) hb hK.norm.integrable_sq).symm
  grind

end

variable {q : ℕ} (b : W → Fin q) (hb : Measurable b) {ν : W → ℝ} (hν : MemLp ν 2 M)
  {K : W → E} (hK : AEStronglyMeasurable K M) {C : ℝ} (hC : 0 ≤ C)
  (hbound : ∀ᵐ w ∂M, ‖K w‖ ≤ C)
include hν hK hC hbound

/-- A uniformly `L²` bounded kernel field times an `L²` weight is an `L²`
Bochner field. Here the Hilbert norm is the kernel's observation `L²` norm. -/
theorem weighted_field_memLp_two :
    MemLp (fun w => ν w • K w) 2 M := by
  apply (hν.const_mul C).of_le (hν.aestronglyMeasurable.smul hK)
  filter_upwards [hbound] with w hw
  apply Eq.trans_le (norm_smul _ _)
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rw [norm_mul, Real.norm_of_nonneg hC]; ring

include hb

end Hilbert

section ObservationKernels
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {f g : Ω → ℝ} {hf : MemLp f 2 μ}

/-- The genuine Hilbert `L²` norm is the integral second moment. -/
theorem toLp_norm_sq_eq_integral_sq :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp [*]

/-- Disjoint raw observation supports imply orthogonality of the actual `L²`
kernel elements; the supports need only be disjoint almost everywhere. -/
theorem toLp_inner_eq_zero_of_disjoint
    {hg : MemLp g 2 μ}
    (hdisjoint : ∀ᵐ ω ∂μ, f ω * g ω = 0) :
    ⟪hf.toLp f, hg.toLp g⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hdisjoint] with ω hfω hgω hω
  change inner ℝ ((hf.toLp f) ω) ((hg.toLp g) ω) = 0
  rw [hfω, hgω]
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hω

end ObservationKernels
/-- The block estimate summed over kernel orders, allowing each order to live
in its own observation Hilbert space. This is U6's second localized inequality. -/
theorem weighted_kernel_series_localization_bound {D q : ℕ}
    {H : Fin D → Type*} [∀ r, NormedAddCommGroup (H r)]
    [∀ r, InnerProductSpace ℝ (H r)] [∀ r, CompleteSpace (H r)]
    {b : W → Fin q} (hb : Measurable b)
    {ν : W → ℝ} (hν : MemLp ν 2 M)
    {K : (r : Fin D) → W → H r}
    (hK : ∀ r, AEStronglyMeasurable (K r) M)
    {C : Fin D → ℝ} (hC : ∀ r, 0 ≤ C r)
    (hbound : ∀ r, ∀ᵐ w ∂M, ‖K r w‖ ≤ C r)
    (horth : ∀ r w v, b w ≠ b v → inner ℝ (K r w) (K r v) = 0)
    (δ : Fin D → ℝ) (hδ : ∀ r, 0 ≤ δ r)
    {L : ℝ} (hL : ∀ c, M.real {w | b w = c} ≤ L) :
    (∑ r : Fin D, δ r * ‖∫ w, ν w • K r w ∂M‖ ^ 2) ≤
      L * ∫ w, ν w ^ 2 * ∑ r : Fin D, δ r * ‖K r w‖ ^ 2 ∂M := by
  have hi : ∀ r, Integrable (fun w => ν w ^ 2 * ‖K r w‖ ^ 2) M := by
    intro r
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using (weighted_field_memLp_two hν (hK r) (hC r) (hbound r)).norm.integrable_sq
  have heq : (∫ w, ν w ^ 2 * ∑ r : Fin D, δ r * ‖K r w‖ ^ 2 ∂M) =
      ∑ r : Fin D, δ r * ∫ w, ν w ^ 2 * ‖K r w‖ ^ 2 ∂M := by
    simp_rw [Finset.mul_sum]
    have hfalg : (fun w => ∑ r : Fin D, ν w ^ 2 * (δ r * ‖K r w‖ ^ 2)) =
        (fun w => ∑ r : Fin D, δ r * (ν w ^ 2 * ‖K r w‖ ^ 2)) := by
      grind
    rw [hfalg, integral_finsetSum _ (fun r _ => (hi r).const_mul (δ r))]
    simp_rw [integral_const_mul]
  calc
    _ ≤ ∑ r : Fin D, δ r * (L * ∫ w, ν w ^ 2 * ‖K r w‖ ^ 2 ∂M) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left
        (by
          let K := K r
          have h := partition_localization_bound hb
            (weighted_field_memLp_two hν (hK r) (hC r) (hbound r)) (by
              intro w v hwv
              rw [real_inner_smul_left, real_inner_smul_right, (horth r) w v hwv]
              ring) hL
          simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h) (hδ r)
    _ = _ := by rw [heq, Finset.mul_sum]; grind

end NearlyMinimax.LocalizationL2
end

section
/-! Independent pilot fluctuation estimates. These estimates integrate the
actual product law of the two pilots; no bilinear variance estimate is assumed. -/

namespace NearlyMinimax.PilotFluctuation

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem three_square_le {a b c : ℝ} :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

end NearlyMinimax.PilotFluctuation
end

section
/-! Pilot fields remain ordinary jointly measurable functions. The scalar
test and independent-pilot bounds below do not assume measurability of a
random map into an L² quotient space. -/

namespace NearlyMinimax.PilotFields

variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

section
variable {f g : W → H} (hf : MemLp f 2 M) (hg : MemLp g 2 M)
include hf

theorem toLp_norm_sq :
    ‖hf.toLp f‖ ^ 2 = ∫ w, ‖f w‖ ^ 2 ∂M := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with w hw
  simp [*]

include hg

theorem toLp_inner :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ w, ⟪f w, g w⟫ ∂M := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w hfw hgw
  simp [*]

theorem inner_integral_sq_le :
    (∫ w, ⟪f w, g w⟫ ∂M) ^ 2 ≤
      (∫ w, ‖f w‖ ^ 2 ∂M) * (∫ w, ‖g w‖ ^ 2 ∂M) := by
  rw [← toLp_inner hf hg, ← toLp_norm_sq hf, ← toLp_norm_sq hg]
  calc
    _ ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
    _ = _ := by ring

theorem inner_integrable :
    Integrable (fun w => ⟪f w, g w⟫) M := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w hfw hgw
  simp [*]

end

def test (η : Ω → W → H) (v : W → H) (x : Ω) : ℝ :=
  ∫ w, ⟪η x w, v w⟫ ∂M

section
variable {η : Ω → W → H} (hη : MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M))
  {v : W → H} (hv : MemLp v 2 M)
include hη

theorem memLp_sections :
    ∀ᵐ x ∂μ, MemLp (η x) 2 M := by
  filter_upwards [hη.aestronglyMeasurable.prodMk_left,
    hη.norm.integrable_sq.prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).2 hi

include hv

theorem test_aestronglyMeasurable :
    AEStronglyMeasurable (test (M := M) η v) μ := by
  have hm : AEStronglyMeasurable
      (fun z : Ω × W => ⟪η z.1 z.2, v z.2⟫) (μ.prod M) :=
    hη.aestronglyMeasurable.inner hv.aestronglyMeasurable.comp_snd
  exact hm.integral_prod_right'

theorem test_sq_integrable :
    Integrable (fun x => test (M := M) η v x ^ 2) μ := by
  apply (hη.norm.integrable_sq.integral_prod_left.mul_const
    (∫ w, ‖v w‖ ^ 2 ∂M)).mono' ((test_aestronglyMeasurable hη hv).pow 2)
  filter_upwards [memLp_sections hη] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact inner_integral_sq_le hx hv

theorem test_memLp_two :
    MemLp (test (M := M) η v) 2 μ :=
  (memLp_two_iff_integrable_sq (test_aestronglyMeasurable hη hv)).2
    (test_sq_integrable hη hv)

end

/-- Pointwise mean centering implies centering against every deterministic
L² test, with the Fubini integrability obligation proved. -/
theorem test_mean_zero [CompleteSpace H] {η : Ω → W → H}
    (hη : MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M))
    (hcenter : ∀ᵐ w ∂M, (∫ x, η x w ∂μ) = 0)
    {v : W → H} (hv : MemLp v 2 M) :
    (∫ x, test (M := M) η v x ∂μ) = 0 := by
  have hcomp : MemLp (fun z : Ω × W => v z.2) 2 (μ.prod M) :=
    hv.comp_measurePreserving measurePreserving_snd
  have hi := inner_integrable hη hcomp
  change (∫ x, ∫ w, ⟪η x w, v w⟫ ∂M ∂μ) = 0
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hcenter, hη.aestronglyMeasurable.prodMk_right,
    hη.norm.integrable_sq.prod_left_ae] with w hw hm hisq
  have hηw :=
    (memLp_two_iff_integrable_sq_norm hm).2 hisq
  exact Eq.trans
    (by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun _ => real_inner_comm _ _))
    <| Eq.trans (integral_inner (hηw.integrable (by norm_num)) _) (by simp [*])

section OperatorField
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

def bilinear (η : Ω → W → H) (B : W → H →L[ℝ] H) (z : Ω × Ω) : ℝ :=
  ∫ w, ⟪η z.1 w, B w (η z.2 w)⟫ ∂M

section
variable {η : Ω → W → H} (hmη : Measurable (fun z : Ω × W => η z.1 z.2))
  (hη : MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M)) {B : W → H →L[ℝ] H}
  (hmB : Measurable (fun z : W × H => B z.1 z.2)) {C lam : ℝ} (hC : 0 ≤ C)
  (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
  (htest : ∀ v : W → H, MemLp v 2 M →
      (∫ x, test (M := M) η v x ^ 2 ∂μ) ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M) {f : W → H}
  (hmf : Measurable f) (hf : MemLp f 2 M)
include hmη hmB

theorem bilinear_measurable :
    Measurable (bilinear (M := M) η B) := by
  have hm : Measurable (fun z : (Ω × Ω) × W =>
      ⟪η z.1.1 z.2, B z.2 (η z.1.2 z.2)⟫) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit hmη
include hbound hmf hf

theorem operatorField_memLp :
    MemLp (fun w => B w (f w)) 2 M := by
  apply hf.of_le_mul (c := C)
    (hmB.comp (measurable_id.prodMk hmf)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun w =>
    ((B w).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg _)))

include hC

theorem operatorField_energy_le :
    (∫ w, ‖B w (f w)‖ ^ 2 ∂M) ≤ C ^ 2 * ∫ w, ‖f w‖ ^ 2 ∂M := by
  rw [← integral_const_mul]
  apply integral_mono (operatorField_memLp hmB hbound hmf hf).norm.integrable_sq
    (hf.norm.integrable_sq.const_mul (C ^ 2))
  intro w
  apply LE.le.trans_eq (pow_le_pow_left₀ (norm_nonneg _)
    (((B w).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg _))) 2)
  ring

omit hmf hf
include hmη hlam htest

theorem bilinear_section_energy_le
    {y : Ω} (hy : MemLp (η y) 2 M) :
    (∫ x, bilinear (M := M) η B (x, y) ^ 2 ∂μ) ≤
      lam * C ^ 2 * ∫ w, ‖η y w‖ ^ 2 ∂M := by
  have hm : Measurable (η y) := hmη.comp (measurable_const.prodMk measurable_id)
  have hv := operatorField_memLp hmB hbound hm hy
  simpa only [test, bilinear, mul_assoc] using (htest (fun w => B w (η y w)) hv).trans
      (mul_le_mul_of_nonneg_left (operatorField_energy_le hmB hC hbound hm hy) hlam)

include hη

theorem bilinear_sq_integrable :
    Integrable (fun z => bilinear (M := M) η B z ^ 2) (μ.prod μ) := by
  have hmZ : AEStronglyMeasurable
      (fun z : Ω × Ω => bilinear (M := M) η B z ^ 2) (μ.prod μ) :=
    (bilinear_measurable (M := M) hmη hmB).aestronglyMeasurable.pow 2
  apply (integrable_prod_iff' hmZ).2
  constructor
  · filter_upwards [memLp_sections hη] with y hy
    exact test_sq_integrable hη (operatorField_memLp hmB hbound
      (hmη.comp (measurable_const.prodMk measurable_id)) hy)
  · apply (hη.norm.integrable_sq.integral_prod_left.const_mul (lam * C ^ 2)).mono' hmZ.norm.prod_swap.integral_prod_right'
    filter_upwards [memLp_sections hη] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [norm_pow, Real.norm_eq_abs, sq_abs]
    exact bilinear_section_energy_le hmη hmB hC hlam hbound htest hy

theorem bilinear_memLp_two :
    MemLp (bilinear (M := M) η B) 2 (μ.prod μ) :=
  (memLp_two_iff_integrable_sq
    (bilinear_measurable (M := M) hmη hmB).aestronglyMeasurable).2
    (bilinear_sq_integrable hmη hη hmB hC hlam hbound htest)

end

def fluctuation (η : Ω → W → H) (B : W → H →L[ℝ] H)
    (v₁ v₂ : W → H) (z : Ω × Ω) : ℝ :=
  test (M := M) η v₁ z.1 + test (M := M) η v₂ z.2 + bilinear (M := M) η B z

variable {η : Ω → W → H} (hmη : Measurable (fun z : Ω × W => η z.1 z.2))
  (hη : MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M)) {B : W → H →L[ℝ] H}
  (hmB : Measurable (fun z : W × H => B z.1 z.2)) {C lam : ℝ} (hC : 0 ≤ C)
  (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
  (htest : ∀ v : W → H, MemLp v 2 M →
      (∫ x, test (M := M) η v x ^ 2 ∂μ) ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M) {v₁ v₂ : W → H}
  (hv₁ : MemLp v₁ 2 M) (hv₂ : MemLp v₂ 2 M)
include hmη hη hmB hC hlam hbound htest hv₁ hv₂

theorem fluctuation_memLp_two :
    MemLp (fluctuation (M := M) η B v₁ v₂) 2 (μ.prod μ) := by
  exact (((test_memLp_two hη hv₁).comp_measurePreserving measurePreserving_fst).add ((test_memLp_two hη hv₂).comp_measurePreserving measurePreserving_snd)).add (bilinear_memLp_two hmη hη hmB hC hlam hbound htest)

theorem fluctuation_energy_le :
    (∫ z, fluctuation (M := M) η B v₁ v₂ z ^ 2 ∂μ.prod μ) ≤
      3 * lam * ((∫ w, ‖v₁ w‖ ^ 2 ∂M) + (∫ w, ‖v₂ w‖ ^ 2 ∂M) +
        C ^ 2 * ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
  have h₁ := (test_sq_integrable hη hv₁).comp_fst μ
  have h₂ := (test_sq_integrable hη hv₂).comp_snd μ
  have h₃ := bilinear_sq_integrable hmη hη hmB hC hlam hbound htest
  calc
    _ ≤ ∫ z : Ω × Ω, 3 * (test (M := M) η v₁ z.1 ^ 2 +
        test (M := M) η v₂ z.2 ^ 2 + bilinear (M := M) η B z ^ 2) ∂μ.prod μ := integral_mono
        (fluctuation_memLp_two hmη hη hmB hC hlam hbound htest hv₁ hv₂).integrable_sq
        (((h₁.add h₂).add h₃).const_mul 3)
        (fun _ => PilotFluctuation.three_square_le)
    _ = 3 * ((∫ x, test (M := M) η v₁ x ^ 2 ∂μ) +
        (∫ x, test (M := M) η v₂ x ^ 2 ∂μ) +
        (∫ z, bilinear (M := M) η B z ^ 2 ∂μ.prod μ)) := by
      have ha := integral_add (h₁.add h₂) h₃
      have hb := integral_add h₁ h₂
      simp only [Pi.add_apply] at ha hb
      rw [integral_const_mul, ha, hb,
        integral_fun_fst (μ := μ) (ν := μ) (fun x => test (M := M) η v₁ x ^ 2),
        integral_fun_snd (μ := μ) (ν := μ) (fun x => test (M := M) η v₂ x ^ 2)]
      simp
    _ ≤ 3 * (lam * (∫ w, ‖v₁ w‖ ^ 2 ∂M) + lam * (∫ w, ‖v₂ w‖ ^ 2 ∂M) +
        lam * C ^ 2 * ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
      gcongr
      · exact htest v₁ hv₁
      · exact htest v₂ hv₂
      · have hZ := bilinear_sq_integrable hmη hη hmB hC hlam hbound htest
        rw [integral_prod_symm _ hZ]
        trans ∫ y, lam * C ^ 2 * (∫ w, ‖η y w‖ ^ 2 ∂M) ∂μ
        · apply integral_mono_ae hZ.integral_prod_right
            (hη.norm.integrable_sq.integral_prod_left.const_mul (lam * C ^ 2))
          filter_upwards [memLp_sections hη] with y hy
          exact bilinear_section_energy_le hmη hmB hC hlam hbound htest hy
        rw [integral_const_mul, integral_prod _ hη.norm.integrable_sq]
    _ = _ := by ring

end OperatorField

end NearlyMinimax.PilotFields
end

section
/-! Row localization for arbitrary unbounded same-cell pair kernels. -/

namespace NearlyMinimax.PairUStatistic

variable {E I : Type*} [MeasurableSpace E] [MeasurableSpace I]
variable [MeasurableSingletonClass I]
variable {μ : Measure E} [IsProbabilityMeasure μ]

section
variable {label : E → I} (hlabel : Measurable label) {K : E × E → ℝ}
  (hK : MemLp K 2 (μ.prod μ)) (hsupport : ∀ x y, label x ≠ label y → K (x, y) = 0) (x : E)
  (hKx : MemLp (fun y => K (x, y)) 2 μ) {cap : ℝ}
  (hcap : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap)
include hlabel hsupport hKx hcap

omit hKx
include hK

theorem partition_row_energy_le :
    (∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ) ≤
      cap * ∫ z, K z ^ 2 ∂μ.prod μ := by
  have hsec : ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 μ :=
    PilotFields.memLp_sections hK
  calc
    _ ≤ ∫ x, cap * (∫ y, K (x, y) ^ 2 ∂μ) ∂μ := by
      apply integral_mono_ae (rowIntegral_sq_integrable hK)
        (hK.integrable_sq.integral_prod_left.const_mul cap)
      filter_upwards [hsec] with x hx
      let S := label ⁻¹' {label x}
      have hS : MeasurableSet S := (measurableSet_singleton _).preimage hlabel
      have he : S.indicator (fun y => K (x, y)) = (fun y => K (x, y)) := by
        funext y
        by_cases hy : y ∈ S
        · exact indicator_of_mem hy _
        · rw [indicator_of_notMem hy]
          grind
      have he₂ : S.indicator (fun y => K (x, y) ^ 2) = (fun y => K (x, y) ^ 2) := by
        funext y
        by_cases hy : y ∈ S
        · exact indicator_of_mem hy _
        · rw [indicator_of_notMem hy,
            hsupport x y (by grind)]
          norm_num
      have hrestrict : (μ.restrict S).real univ = μ.real S := by
        simp
      refine Eq.trans_le ?_ <| le_trans (LocalizationL2.integral_sq_le_mass_mul_integral_sq
        (hx.restrict S)) <| Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (hcap (label x))
        (integral_nonneg (fun _ => sq_nonneg _)))
      · rw [← integral_indicator hS, he]
        rfl
      · rw [hrestrict, ← integral_indicator hS, he₂]
    _ = _ := by rw [integral_const_mul, integral_prod _ hK.integrable_sq]

end

end NearlyMinimax.PairUStatistic
end

section
/-! Symmetrized, weighted, order-two pair statistics. -/

namespace NearlyMinimax.PairUStatistic

variable {E I : Type*} [MeasurableSpace E] [MeasurableSpace I]
variable [MeasurableSingletonClass I]
variable {μ : Measure E} [IsProbabilityMeasure μ]

def weightedSymmetrization (weight : ℝ) (G : E × E → ℝ) (z : E × E) : ℝ :=
  weight / 4 * (G z + G z.swap)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {n : ℕ}
  (hn : 2 ≤ n) {X : Fin n → Ω → E} (hind : ProbabilityTheory.iIndepFun X ν)
  (hX : ∀ i, MeasurePreserving (X i) ν μ) (weight : ℝ) {label : E → I}
  (hlabel : Measurable label) {G : E × E → ℝ} (hG : MemLp G 2 (μ.prod μ))
  (hmG : Measurable G)
include hmG in
theorem weightedSymmetrization_measurable : Measurable (weightedSymmetrization weight G) :=
  (hmG.add (hmG.comp measurable_swap)).const_mul _

theorem weightedSymmetrization_symmetric {G : E × E → ℝ} (x y : E) :
    weightedSymmetrization weight G (x, y) = weightedSymmetrization weight G (y, x) := by
  simp only [weightedSymmetrization, Prod.swap_prod_mk, add_comm]

include hG

theorem weightedSymmetrization_memLp : MemLp (weightedSymmetrization weight G) 2 (μ.prod μ) :=
  (hG.add (hG.comp_measurePreserving Measure.measurePreserving_swap)).const_mul _

theorem weightedSymmetrization_mean :
    (∫ z, weightedSymmetrization weight G z ∂μ.prod μ) =
      weight / 2 * ∫ z, G z ∂μ.prod μ := by
  have ha := integral_add (hG.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    ((hG.comp_measurePreserving Measure.measurePreserving_swap).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  simp only [Function.comp_def] at ha
  simp only [weightedSymmetrization]
  rw [integral_const_mul, ha, integral_prod_swap]
  ring

omit hG

theorem weightedSymmetrization_supported
    (hsupport : ∀ x y, label x ≠ label y → G (x, y) = 0) :
    ∀ x y, label x ≠ label y → weightedSymmetrization weight G (x, y) = 0 := by
  intro x y hxy
  simp only [weightedSymmetrization, Prod.swap_prod_mk, hsupport x y hxy,
    hsupport y x (Ne.symm hxy), add_zero, mul_zero]

include hn hind hX hlabel hmG

theorem weighted_pair_centered_sq_le
    (hG : MemLp G 2 (μ.prod μ))
    (hsupport : ∀ x y, label x ≠ label y → G (x, y) = 0)
    {weight cap P : ℝ} (hweight : 0 < weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) (hP : weight * cap ≤ P) :
    (∫ x, (pairAverage n (weightedSymmetrization weight G) (fun i => X i x) -
      weight / 2 * ∫ z, G z ∂μ.prod μ) ^ 2 ∂ν) ≤
      (P / (n : ℝ) + weight / (2 * (n : ℝ) * (n - 1 : ℕ))) *
        (weight * ∫ z, G z ^ 2 ∂μ.prod μ) := by
  let K := PairUStatistic.weightedSymmetrization weight G
  have hK := weightedSymmetrization_memLp weight hG
  have hv :
      (∫ x, (pairAverage n K (fun i => X i x) - ∫ z, K z ∂μ.prod μ) ^ 2 ∂ν) ≤
        (4 / (n : ℝ) * cap + 2 / ((n : ℝ) * (n - 1 : ℕ))) *
          ∫ z, K z ^ 2 ∂μ.prod μ := by
    apply (pairAverage_centered_sq_le hn hind hX (weightedSymmetrization_measurable weight hmG) hK
      (weightedSymmetrization_symmetric weight)).trans
    have he := mul_le_mul_of_nonneg_left
      (partition_row_energy_le hlabel hK (weightedSymmetrization_supported weight hsupport) hmass)
      (by positivity : 0 ≤ 4 / (n : ℝ))
    nlinarith
  rw [weightedSymmetrization_mean weight hG] at hv
  apply hv.trans
  have weightedSymmetrization_energy_le :
      (∫ z, weightedSymmetrization weight G z ^ 2 ∂μ.prod μ) ≤
        weight ^ 2 / 4 * ∫ z, G z ^ 2 ∂μ.prod μ := by
    have h₁ := hG.integrable_sq
    have h₂ := (hG.comp_measurePreserving Measure.measurePreserving_swap).integrable_sq
    calc
      _ ≤ ∫ z : E × E, weight ^ 2 / 8 * (G z ^ 2 + G z.swap ^ 2) ∂μ.prod μ := by
        apply integral_mono (weightedSymmetrization_memLp weight hG).integrable_sq
          ((h₁.add h₂).const_mul _)
        intro z
        have hs : (G z + G z.swap) ^ 2 ≤ 2 * (G z ^ 2 + G z.swap ^ 2) := by
          nlinarith [sq_nonneg (G z - G z.swap)]
        dsimp [weightedSymmetrization]
        nlinarith
      _ = _ := by
        have ha := integral_add h₁ h₂
        simp only [Pi.add_apply, Function.comp_def] at ha
        rw [integral_const_mul, ha, integral_prod_swap (fun z => G z ^ 2)]
        ring
  apply (mul_le_mul_of_nonneg_left weightedSymmetrization_energy_le (by positivity)).trans
  have hn0 : 0 < (n : ℝ) := by positivity
  have henergy : 0 ≤ ∫ z, G z ^ 2 ∂μ.prod μ := integral_nonneg (fun _ => sq_nonneg _)
  have hscale : (4 / (n : ℝ) * cap + 2 / ((n : ℝ) * (n - 1 : ℕ))) * (weight ^ 2 / 4) =
      (weight * cap / (n : ℝ) + weight / (2 * (n : ℝ) * (n - 1 : ℕ))) * weight := by
    field_simp
    <;> ring
  rw [← mul_assoc, hscale]
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right hP hn0.le)
        (weight / (2 * (n : ℝ) * (n - 1 : ℕ)))) hweight.le) henergy
  nlinarith

end NearlyMinimax.PairUStatistic
end

section
/-! Averaged evaluation risk of an actual two-stage pair statistic. -/

namespace NearlyMinimax.PairUStatistic

variable {P Ω E I : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
  [MeasurableSpace E] [MeasurableSpace I] [MeasurableSingletonClass I]
variable {π : Measure P} {ν : Measure Ω} {μ : Measure E}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

section
variable {n : ℕ} (weight : ℝ) (G : P → E × E → ℝ)

def fieldPairAverage
    (X : Fin n → Ω → E) (z : P × Ω) : ℝ :=
  pairAverage n (weightedSymmetrization weight (G z.1)) (fun i => X i z.2)

theorem fieldPairAverage_measurable {G : P → E × E → ℝ}
    (hmG : Measurable (fun z : P × (E × E) => G z.1 z.2))
    {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i)) :
    Measurable (fieldPairAverage weight G X) := by
  unfold fieldPairAverage pairAverage
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  unfold weightedSymmetrization
  fun_prop

def fieldPairMean (p : P) : ℝ :=
  weight / 2 * ∫ z, G p z ∂μ.prod μ

end

variable {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → E} (hind : iIndepFun X ν)
  (hX : ∀ i, MeasurePreserving (X i) ν μ) {label : E → I} (hlabel : Measurable label)
  {weight : ℝ} {G : P → E × E → ℝ} (hmG : Measurable (fun z : P × (E × E) => G z.1 z.2))
include hmG

theorem fieldPairMean_measurable :
    Measurable (fieldPairMean (μ := μ) weight G) :=
  hmG.stronglyMeasurable.integral_prod_right'.measurable.const_mul _

include hn hind hX hlabel

theorem fieldPairAverage_two_stage_mse_le
    (hG : MemLp (fun z : P × (E × E) => G z.1 z.2) 2 (π.prod (μ.prod μ)))
    (hsupport : ∀ p x y, label x ≠ label y → G p (x, y) = 0)
    {weight cap bound d c : ℝ} (hw : 0 < weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) (hbound : weight * cap ≤ bound)
    (hd : 0 ≤ d)
    (hmean : (∫⁻ p, ENNReal.ofReal ((fieldPairMean (μ := μ) weight G p - c) ^ 2) ∂π) ≤
      ENNReal.ofReal d) :
    (∫⁻ z, ENNReal.ofReal ((fieldPairAverage weight G X z - c) ^ 2) ∂π.prod ν) ≤
      ENNReal.ofReal (2 *
        (bound / (n : ℝ) + weight / (2 * (n : ℝ) * (n - 1 : ℕ))) *
        (weight * ∫ z : P × (E × E), G z.1 z.2 ^ 2 ∂π.prod (μ.prod μ)) + 2 * d) := by
  let a := bound / (n : ℝ) + weight / (2 * (n : ℝ) * (n - 1 : ℕ))
  let b := fun p => weight * ∫ z, G p z ^ 2 ∂μ.prod μ
  have hb0 : ∀ᵐ p ∂π, 0 ≤ b p := Filter.Eventually.of_forall (fun p =>
    mul_nonneg hw.le (integral_nonneg (fun _ => sq_nonneg _)))
  have hbn := (mul_nonneg hw.le hcap).trans hbound
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : ∀ᵐ p ∂π, (∫⁻ x, ENNReal.ofReal
      ((fieldPairAverage weight G X (p, x) - fieldPairMean (μ := μ) weight G p) ^ 2) ∂ν) ≤
      ENNReal.ofReal (a * b p) := by
    filter_upwards [PilotFields.memLp_sections hG] with p hp
    have hT : MemLp (fun x => fieldPairAverage weight G X (p, x) -
        fieldPairMean (μ := μ) weight G p) 2 ν :=
      (pairAverage_memLp_two hind hX (weightedSymmetrization_memLp weight hp)).sub (memLp_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hT.integrable_sq
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    exact ENNReal.ofReal_mono (weighted_pair_centered_sq_le hn hind hX hlabel
      (hmG.comp (measurable_const.prodMk measurable_id)) hp (hsupport p) hw hcap hmass hbound)
  let T := fieldPairAverage weight G X
  let L := (fieldPairMean (μ := μ) weight G)
  have hmL : Measurable L := fieldPairMean_measurable hmG
  have hr :
      (∫⁻ z, ENNReal.ofReal ((T z - c) ^ 2) ∂π.prod ν) ≤
        ENNReal.ofReal (2 * a * (∫ p, b p ∂π) + 2 * d) := by
    let f := fun z => ENNReal.ofReal ((T z - L z.1) ^ 2)
    let g : P × Ω → ℝ≥0∞ := fun z => ENNReal.ofReal ((L z.1 - c) ^ 2)
    have hf : Measurable f := (((fieldPairAverage_measurable weight hmG (fun i => (hX i).measurable)).sub
      (hmL.comp measurable_fst)).pow_const 2).ennreal_ofReal
    have hg : Measurable g := (((hmL.comp measurable_fst).sub measurable_const).pow_const 2).ennreal_ofReal
    have heval : (∫⁻ z, f z ∂π.prod ν) ≤ ENNReal.ofReal (a * ∫ p, b p ∂π) := by
      rw [lintegral_prod _ hf.aemeasurable]
      apply (lintegral_mono_ae hc).trans
      rw [← ofReal_integral_eq_lintegral_ofReal ((hG.integrable_sq.integral_prod_left.const_mul weight).const_mul a)
        (hb0.mono (fun _ hp => mul_nonneg ha hp)), integral_const_mul]
    have hmean' : (∫⁻ z, g z ∂π.prod ν) ≤ ENNReal.ofReal d := by
      rw [lintegral_prod _ hg.aemeasurable]
      simp only [g, lintegral_const, measure_univ, mul_one]
      order
    calc
      _ ≤ ∫⁻ z, (2 : ℝ≥0∞) * f z + 2 * g z ∂π.prod ν := by
        apply lintegral_mono
        intro z
        have hs : (T z - c) ^ 2 ≤ 2 * (T z - L z.1) ^ 2 + 2 * (L z.1 - c) ^ 2 := by
          nlinarith [sq_nonneg ((T z - L z.1) - (L z.1 - c))]
        simpa only [f, g, ENNReal.ofReal_add (by positivity : 0 ≤ 2 * (T z - L z.1) ^ 2)
          (by positivity : 0 ≤ 2 * (L z.1 - c) ^ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs
      _ = 2 * (∫⁻ z, f z ∂π.prod ν) + 2 * (∫⁻ z, g z ∂π.prod ν) := by
        have hf2 : Measurable (fun z : P × Ω => (2 : ℝ≥0∞) * f z) := measurable_const.mul hf
        simp [*]
      _ ≤ 2 * ENNReal.ofReal (a * ∫ p, b p ∂π) + 2 * ENNReal.ofReal d := by
        gcongr
      _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg ha (integral_nonneg_of_ae hb0))) (mul_nonneg (by norm_num) hd)]
        ring
  have he : (∫ p, b p ∂π) = weight * ∫ z : P × (E × E), G z.1 z.2 ^ 2 ∂π.prod (μ.prod μ) := by
    rw [integral_const_mul, integral_prod _ hG.integrable_sq]
  grind

end NearlyMinimax.PairUStatistic
end

section
/-! Actual joint second moments and means of the two-stage pair statistic. -/

namespace NearlyMinimax.PairUStatistic

variable {P Ω E : Type*} [MeasurableSpace P] [MeasurableSpace Ω] [MeasurableSpace E]
variable {π : Measure P} {ν : Measure Ω} {μ : Measure E}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

variable {n : ℕ} (weight : ℝ) {G : P → E × E → ℝ}
  (hG : MemLp (fun z : P × (E × E) => G z.1 z.2) 2 (π.prod (μ.prod μ)))
include hG

theorem fieldPairAverage_memLp
    {X : Fin n → Ω → E} (hind : iIndepFun X ν)
    (hX : ∀ i, MeasurePreserving (X i) ν μ) :
    MemLp (fieldPairAverage weight G X) 2 (π.prod ν) := by
  unfold fieldPairAverage
  simp only [pairAverage_eq_orderedPairs]
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro p hp
  have hm :=
    (MeasurePreserving.id π).prod (pair_measurePreserving hind hX (Finset.mem_filter.mp hp).2)
  have fieldWeightedSymmetrization_memLp :
      MemLp (fun z : P × (E × E) => weightedSymmetrization weight (G z.1) z.2)
        2 (π.prod (μ.prod μ)) := by
    exact (hG.add (hG.comp_measurePreserving
      ((MeasurePreserving.id π).prod Measure.measurePreserving_swap))).const_mul (weight / 4)
  exact fieldWeightedSymmetrization_memLp.comp_measurePreserving hm

end NearlyMinimax.PairUStatistic
end

section
/-! Joint Bochner variance bounds with integrability derived from genuine
independent sample observations. -/

namespace NearlyMinimax.PairUStatistic

variable {P Ω E I : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
  [MeasurableSpace E] [MeasurableSpace I] [MeasurableSingletonClass I]
variable {π : Measure P} {ν : Measure Ω} {μ : Measure E}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem fieldPairAverage_centered_sq_le {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → E} (hind : iIndepFun X ν)
    (hX : ∀ i, MeasurePreserving (X i) ν μ)
    {label : E → I} (hlabel : Measurable label)
    {G : P → E × E → ℝ}
    (hmG : Measurable (fun z : P × (E × E) => G z.1 z.2))
    (hG : MemLp (fun z : P × (E × E) => G z.1 z.2) 2 (π.prod (μ.prod μ)))
    (hsupport : ∀ p x y, label x ≠ label y → G p (x, y) = 0)
    {weight cap bound d c : ℝ} (hw : 0 < weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) (hbound : weight * cap ≤ bound)
    (hd : 0 ≤ d)
    (hmean2 : MemLp (fieldPairMean (μ := μ) weight G) 2 π)
    (hmean : (∫ p, (fieldPairMean (μ := μ) weight G p - c) ^ 2 ∂π) ≤ d) :
    (∫ z, (fieldPairAverage weight G X z - c) ^ 2 ∂π.prod ν) ≤
      2 * (bound / (n : ℝ) + weight / (2 * (n : ℝ) * (n - 1 : ℕ))) *
        (weight * ∫ z : P × (E × E), G z.1 z.2 ^ 2 ∂π.prod (μ.prod μ)) + 2 * d := by
  have hmeanC : MemLp (fun p => fieldPairMean (μ := μ) weight G p - c) 2 π :=
    hmean2.sub (memLp_const c)
  have hfieldC : MemLp (fun z => fieldPairAverage weight G X z - c) 2 (π.prod ν) :=
    (fieldPairAverage_memLp weight hG hind hX).sub (memLp_const c)
  have hr := fieldPairAverage_two_stage_mse_le hn hind hX hlabel hmG hG
    hsupport hw hcap hmass hbound hd (by
      rw [← ofReal_integral_eq_lintegral_ofReal
        hmeanC.integrable_sq
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
      exact ENNReal.ofReal_mono hmean)
  rw [← ofReal_integral_eq_lintegral_ofReal
    hfieldC.integrable_sq
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at hr
  have hbn := (mul_nonneg hw.le hcap).trans hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by
    positivity)).1 hr

end NearlyMinimax.PairUStatistic
end

section
/-! Uniform section bounds imply genuine joint pilot L² integrability. -/

namespace NearlyMinimax.PilotFields

variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

variable {η : Ω → W → H} (hmη : Measurable (fun z : Ω × W => η z.1 z.2))
  (hη : ∀ᵐ w ∂M, MemLp (fun x => η x w) 2 μ) {R : ℝ} (hR : 0 ≤ R)
  (hE : ∀ᵐ w ∂M, (∫ x, ‖η x w‖ ^ 2 ∂μ) ≤ R)
include hmη hη hR hE

theorem memLp_joint_of_uniform_section_energy :
    MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M) := by
  apply (memLp_two_iff_integrable_sq_norm hmη.aestronglyMeasurable).2
  have hm : AEStronglyMeasurable (fun z : Ω × W => ‖η z.1 z.2‖ ^ 2) (μ.prod M) :=
    hmη.aestronglyMeasurable.norm.pow 2
  apply (integrable_prod_iff' hm).2
  constructor
  · exact hη.mono (fun _ hw => hw.norm.integrable_sq)
  · apply (integrable_const R).mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards [hE] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp [*]

theorem joint_energy_le_of_uniform_sections :
    (∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) ≤ R * M.real Set.univ := by
  have hi := (memLp_joint_of_uniform_section_energy hmη hη hR hE).norm.integrable_sq
  rw [integral_prod_symm _ hi]
  apply (integral_mono_ae hi.integral_prod_right (integrable_const R) hE).trans_eq
  simp [integral_const, mul_comm]

end NearlyMinimax.PilotFields
end

section
/-! The full coefficient pilot uses only the centered pilot second moment. -/

namespace NearlyMinimax.PilotFields

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {u : H} {η : Ω → H} (hη : MemLp η 2 μ)

include hη

theorem pilot_coefficient_memLp_two :
    MemLp (fun x => u + η x) 2 μ := (memLp_const u).add hη

theorem pilot_coefficient_second_moment_le
    {C R : ℝ}
    (hC : 0 ≤ C) (hu : ‖u‖ ≤ C) (hE : (∫ x, ‖η x‖ ^ 2 ∂μ) ≤ R) :
    (∫ x, ‖u + η x‖ ^ 2 ∂μ) ≤ 2 * C ^ 2 + 2 * R := by
  have hT := (pilot_coefficient_memLp_two (u := u) hη).norm.integrable_sq
  have hηi := hη.norm.integrable_sq
  trans ∫ x, 2 * ‖u‖ ^ 2 + 2 * ‖η x‖ ^ 2 ∂μ
  · exact integral_mono hT ((integrable_const _).add (hηi.const_mul 2))
        (fun x => by
          let v := η x
          have h := pow_le_pow_left₀ (norm_nonneg (u + v)) (norm_add_le u v) 2
          nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
  trans 2 * ‖u‖ ^ 2 + 2 * ∫ x, ‖η x‖ ^ 2 ∂μ
  · rw [integral_add (integrable_const _) (hηi.const_mul 2)]
    rw [integral_const, integral_const_mul]
    simp
  gcongr

end NearlyMinimax.PilotFields
end

section
/-! Actual conditional means of two-pilot bilinear statistics. -/

namespace NearlyMinimax.PilotFields

variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

def pilotMean (m : W → H) (η : Ω → W → H) (B : W → H →L[ℝ] H) (z : Ω × Ω) : ℝ :=
  ∫ w, ⟪m w + η z.1 w, B w (m w + η z.2 w)⟫ ∂M

variable {m : W → H} (hmm : Measurable m) (hm : MemLp m 2 M) {η : Ω → W → H}
  (hmη : Measurable (fun z : Ω × W => η z.1 z.2))
  (hη : MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M)) {B : W → H →L[ℝ] H}
  (hmB : Measurable (fun z : W × H => B z.1 z.2)) {C lam : ℝ} (hC : 0 ≤ C)
  (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C) (hsym : ∀ w x y, ⟪x, B w y⟫ = ⟪B w x, y⟫)
include hmm hm hmη hmB hbound hsym

theorem pilotMean_sub_eq
    {x y : Ω} (hx : MemLp (η x) 2 M) (hy : MemLp (η y) 2 M) :
    pilotMean (M := M) m η B (x, y) - (∫ w, ⟪m w, B w (m w)⟫ ∂M) =
      fluctuation (M := M) η B (fun w => B w (m w)) (fun w => B w (m w)) (x, y) := by
  have hBm := operatorField_memLp hmB hbound hmm hm
  have hmy : Measurable (η y) := hmη.comp (measurable_const.prodMk measurable_id)
  have h₀ := inner_integrable hm hBm
  have h₁ := inner_integrable hx hBm
  have h₂ := inner_integrable hy hBm
  have h₃ := inner_integrable hx (operatorField_memLp hmB hbound hmy hy)
  have he : (fun w => ⟪m w + η x w, B w (m w + η y w)⟫) =
      (fun w => ⟪m w, B w (m w)⟫ + ⟪η x w, B w (m w)⟫ +
        ⟪η y w, B w (m w)⟫ + ⟪η x w, B w (η y w)⟫) := by
    funext w
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      hsym w (m w) (η y w), real_inner_comm (B w (m w)) (η y w)]
    ring
  have ha := integral_add ((h₀.add h₁).add h₂) h₃
  have hb := integral_add (h₀.add h₁) h₂
  have hc := integral_add h₀ h₁
  simp only [Pi.add_apply] at ha hb hc
  simp only [pilotMean, fluctuation, test, bilinear]
  grind

include hη hC hlam

/-- The deterministic-centered pilot mean has its variance bound derived
from the original universal linear tests. -/
theorem pilotMean_centered_sq_le
    (htest : ∀ v : W → H, MemLp v 2 M →
      (∫ x, test (M := M) η v x ^ 2 ∂μ) ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M) :
    (∫ z, (pilotMean (M := M) m η B z - ∫ w, ⟪m w, B w (m w)⟫ ∂M) ^ 2 ∂μ.prod μ) ≤
      3 * lam * C ^ 2 * (2 * (∫ w, ‖m w‖ ^ 2 ∂M) +
        ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
  have hBm := operatorField_memLp hmB hbound hmm hm
  rw [integral_congr_ae (by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (memLp_sections hη),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (memLp_sections hη)] with z hx hy
    rw [pilotMean_sub_eq hmm hm hmη hmB hbound hsym hx hy])]
  apply (fluctuation_energy_le hmη hη hmB hC hlam hbound htest hBm hBm).trans
  have hv := operatorField_energy_le hmB hC hbound hmm hm
  nlinarith

end NearlyMinimax.PilotFields
end

section
/-! Centered independent pilot fields give the exact deterministic population
mean, as well as genuine L² integrability of the bilinear pilot mean. -/

namespace NearlyMinimax.PilotFields

variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

variable {m : W → H} (hmm : Measurable m) (hm : MemLp m 2 M) {η : Ω → W → H}
  (hmη : Measurable (fun z : Ω × W => η z.1 z.2))
  (hη : MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M))
  (hcenter : ∀ᵐ w ∂M, (∫ x, η x w ∂μ) = 0) {B : W → H →L[ℝ] H}
  (hmB : Measurable (fun z : W × H => B z.1 z.2)) {C lam : ℝ} (hC : 0 ≤ C)
  (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C) (hsym : ∀ w x y, ⟪x, B w y⟫ = ⟪B w x, y⟫)
  (htest : ∀ v : W → H, MemLp v 2 M →
      (∫ x, test (M := M) η v x ^ 2 ∂μ) ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M)
include hmη hη hcenter hmB hC hlam hbound htest

theorem fluctuation_mean_zero
    {v₁ v₂ : W → H} (hv₁ : MemLp v₁ 2 M) (hv₂ : MemLp v₂ 2 M) :
    (∫ z, fluctuation (M := M) η B v₁ v₂ z ∂μ.prod μ) = 0 := by
  have h₁ := (test_memLp_two hη hv₁).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h₂ := (test_memLp_two hη hv₂).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have ha := integral_add ((h₁.comp_fst μ).add (h₂.comp_snd μ))
    ((bilinear_memLp_two hmη hη hmB hC hlam hbound htest).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hb := integral_add (h₁.comp_fst μ) (h₂.comp_snd μ)
  simp only [Pi.add_apply] at ha hb
  change (∫ z : Ω × Ω, test (M := M) η v₁ z.1 + test (M := M) η v₂ z.2 +
    bilinear (M := M) η B z ∂μ.prod μ) = 0
  have bilinear_mean_zero : (∫ z, bilinear (M := M) η B z ∂μ.prod μ) = 0 := by
    rw [integral_prod_symm _
      ((bilinear_memLp_two hmη hη hmB hC hlam hbound htest).integrable (by norm_num))]
    apply integral_eq_zero_of_ae
    filter_upwards [memLp_sections hη] with y hy
    exact test_mean_zero hη hcenter (operatorField_memLp hmB hbound
      (hmη.comp (measurable_const.prodMk measurable_id)) hy)
  rw [ha, hb, integral_fun_fst, integral_fun_snd,
    test_mean_zero hη hcenter hv₁, test_mean_zero hη hcenter hv₂,
    bilinear_mean_zero]
  simp

omit hcenter hC hlam htest
include hmm hm hsym

theorem pilotMean_eq_fluctuation_ae :
    pilotMean (M := M) m η B =ᵐ[μ.prod μ]
      (fun z => fluctuation (M := M) η B (fun w => B w (m w))
        (fun w => B w (m w)) z + ∫ w, ⟪m w, B w (m w)⟫ ∂M) := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (memLp_sections hη),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (memLp_sections hη)] with z hx hy
  have he := pilotMean_sub_eq hmm hm hmη hmB hbound hsym hx hy
  linarith

include hC hlam htest

theorem pilotMean_memLp_two :
    MemLp (pilotMean (M := M) m η B) 2 (μ.prod μ) := by
  have hBm := operatorField_memLp hmB hbound hmm hm
  exact ((fluctuation_memLp_two hmη hη hmB hC hlam hbound htest hBm hBm).add
    (memLp_const (∫ w, ⟪m w, B w (m w)⟫ ∂M))).ae_eq
      (pilotMean_eq_fluctuation_ae hmm hm hmη hη hmB hbound hsym).symm

include hcenter

theorem pilotMean_mean_eq :
    (∫ z, pilotMean (M := M) m η B z ∂μ.prod μ) = ∫ w, ⟪m w, B w (m w)⟫ ∂M := by
  have hBm := operatorField_memLp hmB hbound hmm hm
  rw [integral_congr_ae (pilotMean_eq_fluctuation_ae hmm hm hmη hη hmB hbound hsym),
      integral_add ((fluctuation_memLp_two hmη hη hmB hC hlam hbound htest hBm hBm).integrable
    (by norm_num)) (integrable_const _),
    fluctuation_mean_zero hmη hη hcenter hmB hC hlam hbound htest hBm hBm]
  simp

end NearlyMinimax.PilotFields
end

section
/-! Product-pilot kernel energies. Independence is implemented by the actual
product measure; the second moment bound is derived from the two pilot L²
energies rather than supplied as a kernel-moment assumption. -/

namespace NearlyMinimax.PilotFields

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

variable (A : H →L[ℝ] H) {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)

theorem operator_inner_sq_le {u v : H} :
    ⟪u, A v⟫ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  calc
    _ ≤ (‖u‖ * (‖A‖ * ‖v‖)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm u (A v)).trans
          (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg u))) 2
    _ = _ := by ring

include hf hg

theorem product_operator_kernel_sq_integrable :
    Integrable (fun z : Ω × Ω => ⟪f z.1, A (g z.2)⟫ ^ 2) (μ.prod μ) := by
  apply ((hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq).const_mul (‖A‖ ^ 2)).mono'
    ((hf.aestronglyMeasurable.comp_fst.inner
      (A.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable.comp_snd)).pow 2)
  exact Filter.Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [mul_assoc] using operator_inner_sq_le A)

theorem product_operator_kernel_energy_le :
    (∫ z : Ω × Ω, ⟪f z.1, A (g z.2)⟫ ^ 2 ∂μ.prod μ) ≤
      ‖A‖ ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  calc
    _ ≤ ∫ z : Ω × Ω, ‖A‖ ^ 2 * (‖f z.1‖ ^ 2 * ‖g z.2‖ ^ 2) ∂μ.prod μ := by
      apply integral_mono (product_operator_kernel_sq_integrable A hf hg)
        ((hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq).const_mul _)
      intro z
      simpa only [mul_assoc] using operator_inner_sq_le A
    _ = _ := by
      rw [integral_const_mul, integral_prod_mul (fun x : Ω => ‖f x‖ ^ 2) (fun x : Ω => ‖g x‖ ^ 2)]
      ring

end NearlyMinimax.PilotFields
end

section
/-! Weighted observation-kernel energy averaged over two independent pilots.
The Fubini and integrability obligations are derived from section L² bounds. -/

namespace NearlyMinimax.PilotFields

variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {ν : Measure W} [IsProbabilityMeasure μ] [SFinite ν]

def weightedPilotKernel (c : Ω → W → H) (A : W → H →L[ℝ] H)
    (q : W → ℝ) (z : (Ω × Ω) × W) : ℝ :=
  q z.2 * ⟪c z.1.1 z.2, A z.2 (c z.1.2 z.2)⟫ ^ 2

section
variable {c : Ω → W → H} (hmc : Measurable (fun z : Ω × W => c z.1 z.2))
  {A : W → H →L[ℝ] H} (hmA : Measurable (fun z : W × H => A z.1 z.2)) {q : W → ℝ} {w : W}
  (hc : MemLp (fun x => c x w) 2 μ)
include hmc hmA

omit hmc hmA
include hc

theorem weightedPilotKernel_section_integrable :
    Integrable (fun z : Ω × Ω => weightedPilotKernel c A q (z, w)) (μ.prod μ) :=
  (product_operator_kernel_sq_integrable (A w) hc hc).const_mul (q w)

theorem weightedPilotKernel_section_energy_le
    {L : ℝ} (hL : 0 ≤ L)
    (hE : (∫ x, ‖c x w‖ ^ 2 ∂μ) ≤ L) (hq : 0 ≤ q w) :
    (∫ z : Ω × Ω, weightedPilotKernel c A q (z, w) ∂μ.prod μ) ≤
      L ^ 2 * (q w * ‖A w‖ ^ 2) := by
  change (∫ z : Ω × Ω, q w * ⟪c z.1 w, A w (c z.2 w)⟫ ^ 2 ∂μ.prod μ) ≤ _
  rw [integral_const_mul]
  let A' := A w
  let g := fun x => (c x w)
  have product_operator_kernel_energy_le_uniform :
      (∫ z : Ω × Ω, ⟪(fun x => (c x w)) z.1, A' (g z.2)⟫ ^ 2 ∂μ.prod μ) ≤ ‖A'‖ ^ 2 * L ^ 2 := by
    apply (product_operator_kernel_energy_le A' hc hc).trans
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (sq_nonneg ‖A'‖))
      (integral_nonneg (μ := μ) (fun x : Ω => sq_nonneg ‖g x‖))
    have h2 := mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg ‖A'‖) hL)
    nlinarith
  have h := mul_le_mul_of_nonneg_left
    product_operator_kernel_energy_le_uniform hq
  nlinarith

end

variable {c : Ω → W → H} (hmc : Measurable (fun z : Ω × W => c z.1 z.2))
  {A : W → H →L[ℝ] H} (hmA : Measurable (fun z : W × H => A z.1 z.2)) {q : W → ℝ}
  (hmq : Measurable q) (hq : ∀ᵐ w ∂ν, 0 ≤ q w)
  (hA : Integrable (fun w => q w * ‖A w‖ ^ 2) ν)
  (hc : ∀ᵐ w ∂ν, MemLp (fun x => c x w) 2 μ) {L : ℝ} (hL : 0 ≤ L)
  (hE : ∀ᵐ w ∂ν, (∫ x, ‖c x w‖ ^ 2 ∂μ) ≤ L)
include hmc hmA hmq hq hA hc hL hE

theorem weightedPilotKernel_integrable :
    Integrable (weightedPilotKernel c A q) ((μ.prod μ).prod ν) := by
  have weightedPilotKernel_measurable : Measurable (weightedPilotKernel c A q) := by
    exact (hmq.comp measurable_snd).mul (((hmc.comp (measurable_fst.fst.prodMk measurable_snd)).inner
        (hmA.comp (measurable_snd.prodMk
          (hmc.comp (measurable_fst.snd.prodMk measurable_snd))))).pow_const 2)
  have hm : AEStronglyMeasurable (weightedPilotKernel c A q) ((μ.prod μ).prod ν) :=
    weightedPilotKernel_measurable.aestronglyMeasurable
  apply (integrable_prod_iff' hm).2
  constructor
  · exact hc.mono (fun _ hw => weightedPilotKernel_section_integrable hw)
  · apply (hA.const_mul (L ^ 2)).mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards [hc, hE, hq] with w hcw hEw hqw
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    change (∫ z : Ω × Ω, ‖weightedPilotKernel c A q (z, w)‖ ∂μ.prod μ) ≤ _
    have hn : (fun z : Ω × Ω => ‖weightedPilotKernel c A q (z, w)‖) =
        (fun z : Ω × Ω => weightedPilotKernel c A q (z, w)) := by
      funext z
      change ‖q w * ⟪c z.1 w, A w (c z.2 w)⟫ ^ 2‖ =
        q w * ⟪c z.1 w, A w (c z.2 w)⟫ ^ 2
      simp [*]
    rw [hn]
    exact weightedPilotKernel_section_energy_le hcw hL hEw hqw

theorem weightedPilotKernel_energy_le :
    (∫ z, weightedPilotKernel c A q z ∂(μ.prod μ).prod ν) ≤
      L ^ 2 * ∫ w, q w * ‖A w‖ ^ 2 ∂ν := by
  have hi := weightedPilotKernel_integrable hmc hmA hmq hq hA hc hL hE
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_right (hA.const_mul _)
  filter_upwards [hc, hE, hq] with w hcw hEw hqw
  exact weightedPilotKernel_section_energy_le hcw hL hEw hqw

end NearlyMinimax.PilotFields
end

section
/-! Actual masked bilinear kernels inherit joint L² integrability from pilot
second moments and a weighted response-operator second moment. -/

namespace NearlyMinimax.PilotFields

variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {ν : Measure W} [IsProbabilityMeasure μ] [SFinite ν]

def maskedPilotKernel (c : Ω → W → H) (A : W → H →L[ℝ] H)
    (q : W → ℝ) (z : (Ω × Ω) × W) : ℝ :=
  q z.2 * ⟪c z.1.1 z.2, A z.2 (c z.1.2 z.2)⟫

theorem maskedPilotKernel_measurable {c : Ω → W → H}
    (hmc : Measurable (fun z : Ω × W => c z.1 z.2))
    {A : W → H →L[ℝ] H} (hmA : Measurable (fun z : W × H => A z.1 z.2))
    {q : W → ℝ} (hmq : Measurable q) : Measurable (maskedPilotKernel c A q) := (hmq.comp measurable_snd).mul
    ((hmc.comp (measurable_fst.fst.prodMk measurable_snd)).inner
      (hmA.comp (measurable_snd.prodMk
        (hmc.comp (measurable_fst.snd.prodMk measurable_snd)))))

variable {c : Ω → W → H} (hmc : Measurable (fun z : Ω × W => c z.1 z.2))
  {A : W → H →L[ℝ] H} (hmA : Measurable (fun z : W × H => A z.1 z.2)) {q : W → ℝ}
  (hmq : Measurable q) (hq : ∀ w, q w ^ 2 = q w)
  (hA : Integrable (fun w => q w * ‖A w‖ ^ 2) ν)
  (hc : ∀ᵐ w ∂ν, MemLp (fun x => c x w) 2 μ) {L : ℝ} (hL : 0 ≤ L)
  (hE : ∀ᵐ w ∂ν, (∫ x, ‖c x w‖ ^ 2 ∂μ) ≤ L)
include hq

theorem maskedPilotKernel_sq_eq
    (z : (Ω × Ω) × W) :
    maskedPilotKernel c A q z ^ 2 = weightedPilotKernel c A q z := by
  simp only [maskedPilotKernel, weightedPilotKernel, mul_pow, hq]

include hmc hmA hmq hA hc hL hE

end NearlyMinimax.PilotFields
end

section
/-! Pilot fields need L² bounds only where the pair mask is nonzero. -/

namespace NearlyMinimax.PilotFields

variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {ν : Measure W} [IsProbabilityMeasure μ] [SFinite ν]

def restrictPilotField (c : Ω → W → H) (q : W → ℝ) (x : Ω) (w : W) : H :=
  if q w = 0 then 0 else c x w

section
variable {c : Ω → W → H} (hmc : Measurable (fun z : Ω × W => c z.1 z.2)) {q : W → ℝ}
include hmc in
theorem restrictPilotField_measurable
    (hmq : Measurable q) :
    Measurable (fun z : Ω × W => restrictPilotField c q z.1 z.2) :=
  Measurable.ite ((hmq.comp measurable_snd) (measurableSet_singleton 0))
    measurable_const hmc

theorem restrictPilotField_memLp
    (hc : ∀ᵐ w ∂ν, q w ≠ 0 → MemLp (fun x => c x w) 2 μ) :
    ∀ᵐ w ∂ν, MemLp (fun x => restrictPilotField c q x w) 2 μ := by
  filter_upwards [hc] with w hw
  by_cases hq : q w = 0
  · simpa [restrictPilotField, hq] using
      (memLp_const (μ := μ) (p := 2) (0 : H))
  · simpa [restrictPilotField, hq] using hw hq

end

variable {c : Ω → W → H} (hmc : Measurable (fun z : Ω × W => c z.1 z.2))
  {A : W → H →L[ℝ] H} (hmA : Measurable (fun z : W × H => A z.1 z.2)) {q : W → ℝ}
  (hmq : Measurable q) (hq : ∀ w, q w ^ 2 = q w)
  (hA : Integrable (fun w => q w * ‖A w‖ ^ 2) ν)
  (hc : ∀ᵐ w ∂ν, q w ≠ 0 → MemLp (fun x => c x w) 2 μ) {L : ℝ} (hL : 0 ≤ L)
  (hE : ∀ᵐ w ∂ν, q w ≠ 0 → (∫ x, ‖c x w‖ ^ 2 ∂μ) ≤ L)
include hL hE in
theorem restrictPilotField_energy_le :
    ∀ᵐ w ∂ν, (∫ x, ‖restrictPilotField c q x w‖ ^ 2 ∂μ) ≤ L := by
  filter_upwards [hE] with w hw
  by_cases hq : q w = 0
  · simpa [restrictPilotField, hq] using hL
  · simpa [restrictPilotField, hq] using hw hq

theorem maskedPilotKernel_restrict_eq (c : Ω → W → H) (A : W → H →L[ℝ] H)
    (q : W → ℝ) : maskedPilotKernel (restrictPilotField c q) A q = maskedPilotKernel c A q := by
  funext z
  by_cases hq : q z.2 = 0 <;> simp [maskedPilotKernel, restrictPilotField, hq]

include hmc hmA hmq hq hA hc hL hE

theorem maskedPilotKernel_memLp_of_supported_sections :
    MemLp (maskedPilotKernel c A q) 2 ((μ.prod μ).prod ν) := by
  rw [← maskedPilotKernel_restrict_eq]
  have hmc := restrictPilotField_measurable hmc hmq
  apply (memLp_two_iff_integrable_sq
    (maskedPilotKernel_measurable hmc hmA hmq).aestronglyMeasurable).2
  simp_rw [maskedPilotKernel_sq_eq hq]
  exact weightedPilotKernel_integrable hmc hmA hmq
    (Filter.Eventually.of_forall (fun w => (hq w).symm ▸ sq_nonneg (q w))) hA (restrictPilotField_memLp hc) hL
      (restrictPilotField_energy_le hL hE)

theorem maskedPilotKernel_energy_le_of_supported_sections :
    (∫ z, maskedPilotKernel c A q z ^ 2 ∂(μ.prod μ).prod ν) ≤
      L ^ 2 * ∫ w, q w * ‖A w‖ ^ 2 ∂ν := by
  rw [← maskedPilotKernel_restrict_eq]
  simp_rw [maskedPilotKernel_sq_eq hq]
  exact weightedPilotKernel_energy_le (restrictPilotField_measurable hmc hmq) hmA hmq
    (Filter.Eventually.of_forall (fun w => (hq w).symm ▸ sq_nonneg (q w))) hA (restrictPilotField_memLp hc) hL
      (restrictPilotField_energy_le hL hE)

end NearlyMinimax.PilotFields
end
