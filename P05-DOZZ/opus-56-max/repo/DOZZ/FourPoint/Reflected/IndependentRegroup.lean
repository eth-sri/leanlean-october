module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import DOZZ.Brownian.Lateral.CircleRegularization
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
public import DOZZ.GMC.FieldChaosNegativePower
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.Lateral.LocalWickIdentification
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.FourPoint.Reflected.LateralCompactLimit
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.Probability.Independence.Basic

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {H : ℂ → ℂ → ℂ → ℂ → ℂ} {α : Type*} (γ : ℝ) {β ζ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] {N : ℕ} [MeasurableSpace β] {P : Measure Ω} [MeasurableSpace ζ] {t : ℝ}
  (μ : Measure ℂ) [IsProbabilityMeasure P] {F : Ω → α} {c : ℂ} (ht : 0 < t) {u : ℝ} (αinf : ℝ)
  (hF : AEMeasurable F P) (hc : ∀ n : ℕ, c ≠ -(n : ℂ))

include ht

/-- Second-order Taylor formula on `[0, t]` for a function that is `C²` only on `(0, t]`, with
one-sided limits of the function and its derivative at `0` and an integrable second derivative. -/
theorem bpz_taylor_singular {g g' g'' : ℝ → ℝ} {g₀ d₀ : ℝ} (hg : ∀ u ∈ Ioc 0 t, HasDerivAt g (g' u) u) (hg' : ∀ u ∈ Ioc 0 t, HasDerivAt g' (g'' u) u) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 g₀)) (hg'0 : Tendsto g' (𝓝[>] 0) (𝓝 d₀)) (hint : IntegrableOn g'' (Ioc 0 t)) :
    g t = g₀ + d₀ * t + ∫ u in 0..t, (t - u) * g'' u := by
  have htmem : t ∈ Ioc _ t := ⟨ht, le_rfl⟩
  -- the primitive `u ↦ g u + (t - u) * g' u` tends to `g₀ + t * d₀` at `0⁺`
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun u hu => (show HasDerivAt .. by
      convert (hg u (Ioo_subset_Ioc_self hu)).add ((show HasDerivAt (fun v  => t - v) _ u by exact (hasDerivAt_id u).const_sub t).mul (hg' u (Ioo_subset_Ioc_self hu))) using 1
      ring))
    (show IntervalIntegrable (fun u => (t - u) * g'' u) volume .. by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
      exact hint.continuousOn_mul_of_subset  
        (by fun_prop) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self) (by
      have hw : Tendsto (fun u : ℝ => t - u) (𝓝[>] 0) (𝓝 (t - 0)) :=
        ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      exact hg0.add (hw.mul hg'0)) (by
      have hgc := (hg t htmem).continuousAt
      have hg'c := (hg' t htmem).continuousAt
      have hcont : ContinuousAt (fun u => g u + (t - u) * g' u) t := by fun_prop
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds)
  grind

/-- The substitution `u = s t` in the Taylor remainder, for a function with values in a real
normed space. -/
theorem bpzTS_subst_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} :
    ∫ u in 0..t, (t - u) • f u = t ^ 2 • ∫ s in Icc 0 1, (1 - s) • f (s * t) := by
  have h1 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun u : ℝ => (t - u) • f u) ht.ne'
  rw [zero_mul, one_mul, show ∫ s in (0 : ℝ)..1, (t - s * t) • f _ =
      t • ∫ s in (0 : ℝ)..1, (1 - s) • f (s * t) by
      rw [← intervalIntegral.integral_smul]
      congr 1
      funext s
      rw [smul_smul]
      grind] at h1
  simp_all [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, pow_two, mul_smul, smul_inv_smul₀ ht.ne']

omit ht

/-- A disk around 3 avoids every root in the closed unit disk; its lower constant is uniform
in the roots and does not require a distinctness or a local charge-sum hypothesis. -/
theorem coulombMass_fixed_disk_lower (α : Fin N → ℝ) (y : Fin N → ℂ) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ENNReal.ofReal (2 ^ (-∑ i, |γ * α i|) * 4 ^ (-|γ * αinf|)) *
      μ (Metric.ball 3 (1 / 8)) ≤ coulombMass γ μ α y αinf := by
  let w  := (2 : ℝ) ^ (-∑ i, |γ * α i|) * (4 : ℝ) ^ (-|γ * αinf|)
  have hw x (hx : x ∈ Metric.ball (3 : ℂ) (1 / 8)) :
      ENNReal.ofReal w ≤ coulombWeight γ α y αinf x := by
    have hdist : ‖x - 3‖ < 1 / 8 := by grind [Metric.mem_ball, dist_eq_norm]
    have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    have hlow : 2 < ‖x‖ := by
      grind [norm_sub_norm_le, norm_sub_rev]
    have hupp : ‖x‖ ≤ 4 := by
      grind [norm_sub_norm_le]
    exact (ENNReal.ofReal_mul (by positivity)).trans_le ((mul_le_mul' le_rfl (ennreal_ofReal_le_rpow_ofReal_of_mem_Icc (by norm_num) (by linarith) hupp _)).trans (coulombWeight_ge_exterior α γ y αinf _ (by norm_num) fun i => by grind hlow))
  calc
    ENNReal.ofReal w * μ (Metric.ball (3 : ℂ) (1 / 8)) =
        ∫⁻ x in Metric.ball (3 : ℂ) (1 / 8), ENNReal.ofReal w ∂μ := by simp
    _ ≤ _ := (setLIntegral_mono' measurableSet_ball hw).trans (setLIntegral_le_lintegral _ _)

omit [IsProbabilityMeasure P] in
/-- All inverse orders have a constant before bounded root configurations, including collisions.
Only the ball inverse-moment bound `equatorGFF_GMC_ball_moment_bound` is used; no full Seiberg
moment theorem is assumed here. -/
theorem coulomb_inverse_moment_uniform_roots {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α : Fin N → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C , 0 < C ∧ ∀ y , (∀ i, ‖y i‖ ≤ 1) →
       ∫⁻ ω,  coulombMass γ (M ω) α y αinf  ^ (-q) ∂P  ≤ ENNReal.ofReal C := by
  let w  := (2 : ℝ) ^ (-∑ i, |γ * α i|) * (4 : ℝ) ^ (-|γ * αinf|)
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ2 hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
  refine ⟨w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ *  -q  - γ ^ 2 * (-q) ^ 2 / 2)), by positivity, ?_⟩
  intro y hy
  have hpoint ω :  coulombMass γ (M ω) α y αinf  ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) *  M ω (Metric.ball (3 : ℂ) (1 / 8))  ^ (-q) := by
    have hlow := coulombMass_fixed_disk_lower γ (M ω) αinf α y hy
    have hanti :  coulombMass γ (M ω) α y αinf  ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      gcongr
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
        let _ := hM.1 ω
        simp),
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hanti
  exact ((lintegral_mono hpoint).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ((mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)

include hc

/-- The hypergeometric function is `1` at the origin. -/
theorem bpzHG_eq_one_at_zero (hH : IsGaussHypergeometricFamily H) {a b : ℂ} : H a b c 0 = 1 := by
  rw [(hH a b c hc).2 0 (by simp)]
  simp

/-- On the real interval `(-1, 1)`, `u ↦ ‖H a b c u‖²` is smooth. -/
theorem bpzHG_contDiffOn_normSq (hH : IsGaussHypergeometricFamily H) {a b : ℂ} :
    ContDiffOn ℝ 2 (fun u : ℝ => Complex.normSq (H a b c u)) (Set.Ioo (-1) 1) := by
  have hC : ContDiffOn ℂ 2 _ gaussSlitPlane :=
    (hH a b c hc).1.contDiffOn ((isOpen_compl_singleton.preimage Complex.continuous_im).union
                           (isOpen_Iio.preimage Complex.continuous_re))
  have hR : ContDiffOn ℝ 2 (fun u : ℝ => H a b c (u : ℂ)) _ :=
    (hC.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
      (show Set.MapsTo _ (Set.Ioo (-1) 1) gaussSlitPlane from fun u hu =>
Or.inr (hu.2))
  simpa only [Complex.normSq_eq_norm_sq] using hR.norm_sq ℂ

omit hc

/-- The norm square of `F₊` at a positive real point. -/
theorem bpzHG_normSq_gaussFPlus (a b c : ℝ) (hu : 0 < u) :
    Complex.normSq (gaussFPlus H a b c u) =
      u ^ (2 * (1 - c)) *
        Complex.normSq (H (a - c + 1) (b - c + 1) (2 - c) u) := by
  unfold gaussFPlus
  rw [map_mul]
  congr 1
  rw [show (u : ℂ) ^ ((1 : ℂ) - c) = (u ^ (1 - c) : ℝ) by
      rw [show (1 : ℂ) - c = (1 - c : ℝ) by simp]
      exact (Complex.ofReal_cpow hu.le _).symm, Complex.normSq_ofReal, ← Real.rpow_add hu]
  ring_nf

/-- The norm square of `F₋` is `‖H a b c u‖²`. -/
theorem bpzHG_normSq_gaussFMinus (a b c : ℝ) :
    Complex.normSq (gaussFMinus H a b c u) = Complex.normSq (H a b c u) :=
  rfl

/-- `‖x‖ ^ 2 = Complex.normSq x`, restated for the `‖·‖ ^ 2` form used in the statements. -/
theorem bpzHG_norm_sq_eq_normSq (w : ℂ) : ‖w‖ ^ 2 = Complex.normSq w :=
  (Complex.normSq_eq_norm_sq w).symm

/-- Local finiteness on the open chart suffices for joint measurability of an arbitrary
measurable nonnegative parameter weight; no global finiteness of the lateral measure is assumed. -/
theorem reflected_chart_parameter_mass_measurable {A : Type*} [MeasurableSpace A] {U : Set ℂ} (hU : IsOpen U) {N : Ω → Measure ℂ} (hN : Measurable N) (hfin : ∀ ω K, IsCompact K → K ⊆ U → N ω K < ⊤) {F : A × ℂ → ℝ≥0∞} (hF : Measurable F) :
    Measurable  fun p : A × Ω => ∫⁻ x in U, F (p.1, x) ∂N p.2  := by
  let _  := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (n : ℕ) := Subtype.val '' E n
  have hK (n : ℕ) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by
    grind
  have hKm : Monotone K := fun _ _ hnm => image_mono (E.subset hnm)
  let NF : Ω → ℕ → FiniteMeasure ℂ := fun ω n =>
    ⟨(N ω).restrict (K n), ⟨by simp_all⟩⟩
  have hNF (n : ℕ) : Measurable  fun ω => NF ..  := Measurable.subtype_mk
    ((measurable_measure_restrict (hK n).measurableSet).comp hN)
  have hi (p : A × Ω) :  ∫⁻ x in U, F (p.1, x) ∂N p.2  =
      ⨆ n, ∫⁻ x, F (p.1, x) ∂ NF p.2 n  := by
    rw [← show  ⋃ n, K n  = U by
        ext x
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, hx⟩
          grind
        · intro hx
          obtain ⟨n, hn⟩ := E.exists_mem ⟨x, hx⟩
          apply mem_iUnion.mpr <;> grind]
    exact setLIntegral_iUnion_of_directed _ hKm.directed_le
  simp_rw [hi]
  apply Measurable.iSup
  intro n
  exact (measurable_lintegral_finiteMeasure_parameter hF).comp
    (measurable_fst.prodMk ((hNF n).comp measurable_snd))

/-- The unclamped radial Wick factor, with zero prescribed at the excluded origin. -/
def reflected_global_reinsertionWeight (γ : ℝ) (A : TwoSidedPath) (x : ℂ) : ℝ :=
  if ‖x‖ = 0 then 0 else Real.exp (γ*A (-Real.log ‖x‖)-γ*Q γ*|Real.log ‖x‖|)

theorem reflected_global_reinsertionWeight_measurable :
    Measurable  fun p : TwoSidedPath × ℂ => reflected_global_reinsertionWeight γ p.1 p.2  := Measurable.ite (by measurability)
                                                                                         measurable_const (by fun_prop)

/-- Reinsertion cancels the exact removal density, as a samplewise measure identity. -/
theorem reflected_global_reinsertion_measure {A : TwoSidedPath} :
    (μ.withDensity (lateralRadialWeight γ A)).withDensity
      (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) =
      μ.restrict  {0} ᶜ := by
  have hL : Measurable (lateralRadialWeight γ A) := by
    change Measurable ((fun p : _ =>
      lateralRadialWeight p.1.1 p.1.2 p.2) ∘ fun x : ℂ => ((γ, A), x))
    exact measurable_lateralRadialWeight.comp (measurable_const.prodMk measurable_id)
  have hW : Measurable  fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)  :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← withDensity_mul μ hL hW]
  change μ.withDensity (fun x => _ *
    _) = _
  rw [show (fun x => lateralRadialWeight .. *
      ENNReal.ofReal _) =
      (({0} : Set ℂ)ᶜ).indicator  fun _ => (1 : ℝ≥0∞)  by
      funext x
      by_cases hx : x = 0
      · simp [hx, lateralRadialWeight]
      · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        rw [lateralRadialWeight, reflected_global_reinsertionWeight, ite_eq_right hn,
          ite_eq_right hn, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        simp_all]
  exact withDensity_indicator_one (by measurability)

include hF

/-- Independence of a pair from a third input, together with independence inside the pair,
retains independence when the second and third inputs are grouped. -/
theorem reflected_independence_regroup {H : Ω → β} {N : Ω → ζ} (hH : AEMeasurable H P) (hN : AEMeasurable N P) (hFH : IndepFun F H P) (hpair : IndepFun (fun ω => (F ω, H ω)) N P) :
    IndepFun F (fun ω => (H ω, N ω)) P := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hF (hH.prodMk hN)).mpr
  have he := (AEMeasurable.map_map_of_aemeasurable
    MeasurableEquiv.prodAssoc.measurable.aemeasurable ((hF.prodMk hH).prodMk hN)).symm
  change P.map (fun ω => (F ω, (H ω, N ω))) =
    (P.map fun ω => (_, _)).map MeasurableEquiv.prodAssoc at he
  rw [he, (indepFun_iff_map_prod_eq_prod_map_map (hF.prodMk hH) hN).mp hpair, (indepFun_iff_map_prod_eq_prod_map_map hF hH).mp hFH, Measure.prodAssoc_prod, (indepFun_iff_map_prod_eq_prod_map_map hH hN).mp (hpair.comp measurable_snd measurable_id)]

/-- Independent source copies push forward to the product of their actual marginal laws. -/
theorem reflected_map_prod_ae {G : Ω → β} (hG : AEMeasurable G P) :
    (P.prod P).map (fun ω  => (F ω.1, G ω.2)) = (P.map F).prod (P.map G) := by
  have hf : ∀ᵐ ω  ∂P.prod P, _ :=
    measurePreserving_fst.quasiMeasurePreserving.ae hF.ae_eq_mk
  have hg : ∀ᵐ ω  ∂P.prod P, _ :=
    measurePreserving_snd.quasiMeasurePreserving.ae hG.ae_eq_mk
  have he : (fun ω  => (F ω.1, G ω.2)) =ᵐ[P.prod P]
      Prod.map (hF.mk F) (hG.mk G) := by
    filter_upwards [hf, hg] with ω hω hω'
    grind
  rw [Measure.map_congr he, ← Measure.map_prod_map P P hF.measurable_mk hG.measurable_mk,
    ← Measure.map_congr hF.ae_eq_mk, ← Measure.map_congr hG.ae_eq_mk]

omit hF

/-- A copied inner input retains the joint outer-past law supplied by deterministic restart. -/
theorem reflected_copied_triple_law {Y : Ω → α} {D : Ω → β} {Z : Ω → ζ} (hY : AEMeasurable Y P) (hD : AEMeasurable D P) (hZ : AEMeasurable Z P) (hi : IndepFun Y D P) :
    (P.prod P).map (fun ω  => (Y ω.1, (D ω.1, Z ω.2))) =
      (P.map Y).prod ((P.map D).prod (P.map Z)) := by
  have he := AEMeasurable.map_map_of_aemeasurable
    MeasurableEquiv.prodAssoc.measurable.aemeasurable
    ((hY.prodMk hD).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving |>.prodMk
      (hZ.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving))
  change ((P.prod P).map fun ω : _ => ((_, _), Z ω.2)).map
    MeasurableEquiv.prodAssoc = (P.prod P).map  fun ω : _ => (Y ω.1, (D ω.1, Z ω.2))  at he
  rw [← he, reflected_map_prod_ae (hY.prodMk hD) hZ,
    (indepFun_iff_map_prod_eq_prod_map_map hY hD).mp hi, Measure.prodAssoc_prod]

end DOZZ.Proofs
