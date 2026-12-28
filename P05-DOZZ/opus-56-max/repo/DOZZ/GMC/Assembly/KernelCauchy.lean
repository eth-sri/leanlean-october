module

public import DOZZ.GMC.Assembly.KernelLimit
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.FieldChaosConstantTrickConcave
import DOZZ.GMC.Moments.InversionKernelLaw
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.GMC.Assembly.KernelTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (U : Set ℂ) (dens : ℂ → ℝ) {ε₀ : ℝ}
  {Y : Ω → ℝ → ℂ → ℝ} (g : ℝ) (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) {gLo : ℝ} (a : ℝ)
  {gHi : ℝ} {K : Set ℂ} (hK : IsCompact K) {η : ℝ} (hKU : K ⊆ U) {κ : ℝ} (hgLo : 0 < gLo)
  (hgLoHi : gLo ≤ gHi) (ha2 : a < 2 * gLo) (ε : ℝ) (hη : 0 < η) (k₀ : ℕ) (hη1 : η < 1)
  (hε : 0 < ε)

include hY hε in
/-- The Wick pair expectation of one admissible regularization is the exponential of the
covariance of its two roots. -/
theorem admissible_wick_pair_lintegral {δ : ℝ} (hεcut : ε ≤ ε₀) (hδ : 0 < δ) (hδcut : δ ≤ ε₀) (x y : ℂ) :
    ∫⁻ ω, Proofs.admissibleLogWickWeight P Y g ε x ω * Proofs.admissibleLogWickWeight P Y g δ y ω ∂P =
      ENNReal.ofReal (Real.exp (g ^ 2 *
        gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ y))) := by
  let q (i : Fin 2) := if i = 0 then (ε, x) else (δ, y)
  let V : Ω → Fin 2 → ℝ := fun ω i => Y ω (q i).1 (q i).2
  have hV : IsCenteredJointlyGaussian P V := by
    apply hY.gaussian ..
    grind
  have h := Proofs.finite_gaussian_wick_pair_tilt (P := P) (Z := V) (F := (fun _ => (1 : ℝ≥0∞))) g hV 0 1 measurable_const
  have hP  := hV.1
  simp at h
  rw [show (fun ω => V ..) = fun ω => Y ω ε x by rfl, show (fun ω => V ..) = fun ω => Y ω δ y by rfl, show gaussianCovariance P _ (fun ω => Y ω ε x) =
      gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ y) by
      unfold gaussianCovariance
      grind, show g ^ 2 / 2 * (gaussianCovariance .. +
      gaussianCovariance ..) =
      g ^ 2 * gaussianCovariance .. by ring] at h
  assumption

/-- A coarse scale present in both growing barriers dominates the kernel by the one-scale
barrier expectation at the first root. -/
theorem growingPairKernel_le_one_scale {k : ℕ} (r s : ℝ) (hk₀ : k₀ ≤ k) (hkr : (k : ℝ) ≤ r) (p : ℂ × ℂ) :
    growingPairKernel P Y g a k₀ r s p ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp
          (g * Y ω (Real.exp (-r)) p.1 - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Y ω (Real.exp (-r)) p.1))) *
        ENNReal.ofReal (Real.exp
          (g * Y ω (Real.exp (-s)) p.2 - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Y ω (Real.exp (-s)) p.2))) *
        Set.indicator {ω | Y ω (Real.exp (-(k : ℝ))) p.1 ≤ a * (k : ℝ)}
          (fun _ => 1) ω ∂P := by
  apply lintegral_mono
  intro ω
  simp
  have hbar : Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ r)
      (fun _ => (1 : ℝ≥0∞)) (ω, p.1) ≤
      Set.indicator {ω | Y ω (Real.exp (-(k : ℝ))) p.1 ≤ a * (k : ℝ)}
        (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases hmem : (ω, p.1) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ r
    · have hk := hmem k hk₀ hkr
      simp_all
    simp_all
  have hone : Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ s)
      (fun _ => (1 : ℝ≥0∞)) (ω, p.2) ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  calc _ ≤ Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
        Proofs.admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω *
        Set.indicator {ω | Y ω (Real.exp (-(k : ℝ))) p.1 ≤ a * (k : ℝ)}
          (fun _ => (1 : ℝ≥0∞)) ω * 1 := by gcongr
    _ = _ := by rw [mul_one]; rfl

include hY hK hKU hgLo hgLoHi ha2 hη hη1 in
/-- Uniform integrable majorant of the growing-barrier two-root kernels. -/
theorem growingPairKernel_majorant [IsProbabilityMeasure P] (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 -  (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))  ≤ κ) :
    ∃ R₀ B₁ B₂ , 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ r s , R₀ ≤ r → R₀ ≤ s →
      ∀ g ∈ Icc gLo gHi, ∀ p ∈ K ×ˢ K, 0 < ‖p.1 - p.2‖ →
        growingPairKernel P Y g a k₀ r s p ≤
          ENNReal.ofReal (B₁ * ‖p.1 - p.2‖ ^ (-κ) + B₂) := by
  obtain ⟨C, hC, hnear⟩ := Proofs.compatible_two_root_wick_pair_good_barrier_power_bound_BarrierCauchyLocalEstimates hY hK hKU hY (isCompatibleAdmissibleRegularizations_self hY) true true
  obtain ⟨Cc, hCc, hcov⟩ := hY.covarianceBound K hK hKU
  obtain ⟨K₁', hK₁cut, hK₁C, hK₁η, hK₁off⟩ := Proofs.exists_natural_scale_after_covariance_errors (b := 2 * gLo - a) gHi (by linarith) C hC (by linarith) hη hY.cutoffPositive
  let K₁  := max K₁' k₀
  have hthr k (hk : K₁ ≤ k) :
      Real.exp (-k) ≤ ε₀ ∧ k₀ ≤ k ∧ C < (k : ℝ) ∧ C ≤ η * (k : ℝ) ∧
        ∀ g ∈ Icc gLo gHi, 2 * g * C + 1 ≤ η * (2 * g - a) * (k : ℝ) := by
    have hkK : (K₁' : ℝ) ≤ k := (show (K₁' : ℝ) ≤ K₁ by exact_mod_cast le_max_left K₁' k₀).trans (by gcongr)
    refine ⟨le_trans (Real.exp_le_exp.mpr (by linarith)) hK₁cut,
      le_trans (le_max_right _ _) hk, by linarith, hK₁η.trans (mul_le_mul_of_nonneg_left hkK hη.le), ?_⟩
    · intro g hg
      exact LE.le.trans (by linarith only [mul_le_mul_of_nonneg_right hg.2 hC]) ((hK₁off.trans (mul_le_mul_of_nonneg_left hkK (by positivity))).trans (by
have : η * (2 * gLo - a) ≤ η * (2 * g - a) :=
mul_le_mul_of_nonneg_left (by linarith [hg.1]) hη.le
gcongr))
  let ρ₀  := Real.exp (-((K₁ : ℝ) + 1))
  have hρ₀ : 0 < ρ₀ := Real.exp_pos _
  let B₁  := Real.exp (gHi ^ 2 * C + 2 * gHi ^ 2)
  let B₂  := Real.exp (gHi ^ 2 * max (Real.log (1 / ρ₀) + Cc) 0)
  refine ⟨(K₁ : ℝ) + 1, B₁, B₂, by positivity, by positivity, ?_⟩
  intro r s hr hs g hg p hp hpos
  have hgpos : 0 < g := lt_of_lt_of_le hgLo hg.1
  have hrcut : Real.exp (-r) ≤ ε₀ := le_trans (Real.exp_le_exp.mpr (by linarith)) (hthr K₁ le_rfl).1
  have hscut : Real.exp (-s) ≤ ε₀ := le_trans (Real.exp_le_exp.mpr (by linarith)) (hthr K₁ le_rfl).1
  have hpow_nonneg : 0 ≤ B₁ * ‖_‖ ^ (-κ) :=
    mul_nonneg (by positivity) (by positivity)
  set ρ : ℝ := max ‖p.1 - p.2‖ (max (Real.exp (-r)) (Real.exp (-s))) with hρdef
  have hρpos : 0 < ρ := lt_of_lt_of_le hpos (le_max_left _ _)
  by_cases hnearρ : ρ ≤ ρ₀
  · -- near the diagonal: barrier at the floor-log scale
    have hρ1  := hnearρ.trans (Real.exp_le_one_iff.mpr (by
           linarith))
    set k : ℕ := ⌊Real.log (1 / ρ)⌋₊ with hkdef
    have hkle  := Nat.floor_le (Real.log_nonneg (by
rw [le_div_iff₀ hρpos]; linarith) : 0 ≤ Real.log (1 / ρ))
    have hklt : Real.log _ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hexpk : ρ ≤ Real.exp (-k) := by
      have h1 : Real.exp (-Real.log (1 / ρ)) = ρ := by
        rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hρpos)]; field_simp
      exact h1.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    have hlogρ₀ : K₁ + 1 ≤ Real.log (1 / ρ) := by
      have h1 : Real.log (1 / ρ₀) = K₁ + 1 := by
        simp [ρ₀, Real.log_exp]
      have h2  :=
        Real.log_le_log (one_div_pos.mpr hρ₀) (one_div_le_one_div_of_le hρpos hnearρ)
      linarith
    obtain ⟨hkcut, hk₀k, hkC, hkη, hkoff⟩ := hthr k (by
        have : K₁ < (k : ℝ) + 1 := by linarith
        have : K₁ < k + 1 := by exact_mod_cast this
        omega)
    have hεk  :=
      ((le_max_left ..).trans (le_max_right ..)).trans hexpk
    have hag : 0 < 2 * g - a := by linarith [hg.1]
    have hbound := hnear k (by rwa [min_self]) _ _
      (Real.exp_pos _) (by rwa [min_self]) hεk (Real.exp_pos _)
      (by rwa [min_self]) (((le_max_right _ _).trans (le_max_right _ _)).trans hexpk) κ p.1 p.2 hp.1 hp.2 ((le_max_left _ _).trans hexpk) hpos ρ hρdef (by linarith)
      η g a hη hη1 hgpos (by linarith) hkC hkη (hkoff g hg) hκ (hκexp g hg)
    refine (growingPairKernel_le_one_scale   g a k₀ r s hk₀k (by
        have := Real.exp_le_exp.mp hεk
        linarith) p).trans
      (hbound.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hpre : g ^ 2 * C + ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ gHi ^ 2 * C + 2 * gHi ^ 2 := by
        have hgHi := hg.2
        have h1 : g ^ 2 * C ≤ gHi ^ 2 * C := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgpos.le hgHi 2) hC
        have hsq : (2 * g - a) ^ 2 ≤ (2 * gHi) ^ 2 := by
          apply pow_le_pow_left₀ hag.le
          linarith
        have hη' : (1 - η) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
        have hnum : (1 - η) ^ 2 * (2 * g - a) ^ 2 ≤ (2 * gHi) ^ 2 := by
          nlinarith
        have hden : 2 ≤ 2 * (1 + η) := by linarith
        have h2 : (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)) ≤ (2 * gHi) ^ 2 / 2 := by
          gcongr
        linarith
    have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpre) (Real.rpow_nonneg (norm_nonneg _) _ : 0 ≤ ‖p.1 - p.2‖ ^ (-κ))
    linarith [(Real.exp_pos _).le.trans (le_refl B₂), show _ ≤ B₂ from
      (Real.exp_pos _).le]
  · -- away from the diagonal: the barrier-free Wick pair bound
    refine (show growingPairKernel P Y g a k₀ r s p ≤ ENNReal.ofReal _ by
        rw [← admissible_wick_pair_lintegral U dens g hY _ (Real.exp_pos _) hrcut (Real.exp_pos _) hscut p.1 p.2]
        apply lintegral_mono
        intro ω
        simp
        calc _ ≤ Proofs.admissibleLogWickWeight P Y g _ p.1 ω *
              Proofs.admissibleLogWickWeight P Y g _ p.2 ω * 1 * 1 := by
              gcongr <;> exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
          _ = _ := by ring).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hc := (abs_le.mp (hcov _ _ (Real.exp_pos _) hrcut
      (Real.exp_pos _) hscut p.1 hp.1 p.2 hp.2)).2
    have hlogle  :=
      Real.log_le_log (one_div_pos.mpr hρpos) (one_div_le_one_div_of_le hρ₀ (by linarith))
    have hexp_le : Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Y ω (Real.exp (-r)) p.1)
        fun ω => Y ω (Real.exp (-s)) p.2) ≤ B₂ := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (by
          grind [le_max_left]) (sq_nonneg g)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgpos.le hg.2 2) (by positivity))
    linarith

/-- The product of the reference measure restricted to a compact chart with itself. -/
abbrev chartPairMeasure (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) :
    Measure (ℂ × ℂ) :=
  ((logRegularizationReference U dens).restrict K).prod
    ((logRegularizationReference U dens).restrict K)

/-- Symmetric truncated difference of two extended reals. -/
abbrev ennDist (x y : ℝ≥0∞) : ℝ≥0∞ := (x - y) + (y - x)

theorem ennDist_le_add {x y : ℝ≥0∞} : ennDist x y ≤ x + y := by
  bound

theorem ennDist_eq_ofReal_abs {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    ennDist x y = ENNReal.ofReal |x.toReal - y.toReal| := by
  unfold ennDist
  rcases le_total x y with h | h
  · have hle  := ENNReal.toReal_mono hy h
    rw [tsub_eq_zero_of_le h, zero_add, abs_of_nonpos (by linarith), neg_sub,
      ← ENNReal.toReal_sub_of_le h hy, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hy tsub_le_self)]
  simp [tsub_eq_zero_of_le h, ← ENNReal.toReal_sub_of_le h hx, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hx tsub_le_self)]

/-- The reference measure is s-finite. -/
instance instSFiniteLogRegularizationReference (U : Set ℂ) (dens : ℂ → ℝ) :
    SFinite (logRegularizationReference U dens) := by
  unfold logRegularizationReference
  infer_instance

/-- The chart pair measure is carried by `K × K` off the diagonal. -/
theorem chartPairMeasure_ae_offDiagonal (hK : MeasurableSet K) :
    ∀ᵐ p ∂chartPairMeasure U dens K, p ∈ K ×ˢ K ∧ p.1 ≠ p.2 := by
  have hcarry : ∀ᵐ p ∂chartPairMeasure U dens K, p ∈ K ×ˢ K := by
    rw [chartPairMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (hK.prod hK)
  have hdiag0 : chartPairMeasure U dens K (Set.diagonal ℂ) = 0 := by
    rw [chartPairMeasure, Measure.prod_apply measurableSet_diagonal]
    have hzero x : ((logRegularizationReference U dens).restrict K)
        (Prod.mk x ⁻¹' Set.diagonal ℂ) = 0 := by
      rw [show Prod.mk x ⁻¹' Set.diagonal ℂ = {x} by grind]
      simp [logRegularizationReference]
    simp [hzero]
  have hdiag : ∀ᵐ p ∂chartPairMeasure U dens K, p.1 ≠ p.2 := by
    rw [ae_iff]
    have hset : {p  | ¬ p.1 ≠ p.2} = Set.diagonal ℂ := by
      grind
    grind
  simp_all

include hY hK hKU

/-- The chart pair measure is finite. -/
theorem chartPairMeasure_univ_ne_top :
    chartPairMeasure U dens K univ ≠ ⊤ := by
  have hσK := Proofs.admissible_logRegularization_reference_measure_ne_top hY hK hKU
  rw [chartPairMeasure, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top hσK hσK

include hε hgLo hgLoHi ha2 hη hη1

/-- Growing-barrier kernels are Cauchy in `L¹` of the chart pair measure, uniformly for charges
in a compact interval below the barrier slope with subcritical two-root exponent. -/
theorem growingPairKernel_L1_uniform_cauchy [IsProbabilityMeasure P] (hga : gHi < a) (hκ : 0 < κ) (hκ2 : κ < 2) (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 -  (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))  ≤ κ) (hk₀cut : Real.exp (-k₀) ≤ ε₀) (hvar : ∀ k , k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P  fun ω => Y ω (Real.exp (-k)) x ) :
    ∃ R , ∀ r s r' s' , R ≤ r → R ≤ s → R ≤ r' → R ≤ s' → ∀ g ∈ Icc gLo gHi,
      ∫⁻ p, ennDist (growingPairKernel P Y g a k₀ r s p)
          (growingPairKernel P Y g a k₀ r' s' p) ∂chartPairMeasure U dens K <
        ENNReal.ofReal ε := by
  classical
  set μ := chartPairMeasure .. with hμdef
  have hμfin : μ univ ≠ ⊤ := chartPairMeasure_univ_ne_top U dens hY hK hKU
  have hcarry := chartPairMeasure_ae_offDiagonal U dens hK.measurableSet
  obtain ⟨R₀, B₁, B₂, hB₁, hB₂, hmaj⟩ := growingPairKernel_majorant U dens hY a hK hKU hgLo hgLoHi ha2 hη k₀ hη1 (by linarith) hκ.le hκexp
  let Maj (p : ℂ × ℂ) := ENNReal.ofReal (B₁ * ‖p.1 - p.2‖ ^ (-κ) + B₂)
  let N : ℕ → Set (ℂ × ℂ) := fun n => {p | ‖p.1 - p.2‖ < 1 / ((n : ℝ) + 1)}
  have hNmeas n : MeasurableSet (N n) :=
    measurableSet_lt (by fun_prop) measurable_const
  let ν  := μ.withDensity fun p => 2 * Maj p
  have hνN n : ν _ = _ := withDensity_apply _ (hNmeas n)
  have hlim := tendsto_measure_iInter_atTop  (fun n => (hNmeas n).nullMeasurableSet)
    (by
      intro n m hnm p hp
      simp only [N, Set.mem_ofPred_eq] at hp ⊢
      exact lt_of_lt_of_le hp (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1))) ⟨0, by
      rw [hνN]
      refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral ..)
      rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_ne_top (by norm_num) (by
          have hle : ∀ p, Maj p ≤ ENNReal.ofReal B₁ * ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) +
              ENNReal.ofReal B₂ := by
            grind [ENNReal.ofReal_mul, ENNReal.ofReal_add, mul_nonneg, Real.rpow_nonneg]
          refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
            lintegral_const]
          exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Proofs.admissible_logRegularization_reference_pair_kernel_lintegrable hY hK hKU hκ hκ2),
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin⟩)⟩
  rw [withDensity_absolutelyContinuous μ _ (measure_mono_null (by
     intro p hp
     simp at hp
     simp only [Set.mem_ofPred_eq, not_and, not_not]
     intro _
     by_contra hne
     obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
     exact absurd (hp n) (not_lt.mpr hn.le)) (ae_iff.mp hcarry))] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith) : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2)))).exists
  have hnear : ∫⁻ p in N n, 2 * Maj p ∂μ < ENNReal.ofReal (ε / 2) := by
    rwa [← hνN]
  -- the off-diagonal part
  set s₀ : ℝ := 1 / (n + 1) with hs₀def
  set T : ℝ := (μ univ).toReal with hTdef
  set η₀ : ℝ := ε / (2 * (T + 1)) with hη₀def
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨R₁, hR₁⟩ := growingPairKernel_offDiagonal_uniform_cauchy k₀ hY hk₀cut hK hKU hgLo hgLoHi hga hvar s₀ (by positivity) hη₀
  refine ⟨max R₀ R₁, ?_⟩
  intro r s r' s' hr hs hr' hs' g hg
  have hr₁  := le_trans (le_max_right ..) hr
  have hs₁  := le_trans (le_max_right ..) hs
  have hr₁'  := le_trans (le_max_right ..) hr'
  have hs₁' : R₁ ≤ s' := le_trans (le_max_right ..) hs'
  have hsplit := lintegral_add_compl (μ := μ) (fun p => ennDist
    (growingPairKernel P Y g a k₀ r s p) (growingPairKernel P Y g a k₀ r' s' p)) (hNmeas n)
  rw [← hsplit]
  have hfarBound : ∫⁻ p in (N n)ᶜ, ennDist (growingPairKernel P Y g a k₀ r s p)
      (growingPairKernel P Y g a k₀ r' s' p) ∂μ ≤ ENNReal.ofReal η₀ * μ univ := by
    calc _ ≤ _ := LE.le.trans_eq (by
            apply setLIntegral_mono_ae' (hNmeas n).compl
            filter_upwards [hcarry] with p hp hpN
            have hsep : p ∈ separatedPairs K s₀ := by
              refine ⟨hp.1, ?_⟩
              grind
            obtain ⟨htop, hclose⟩ := hR₁ r s r' s' hr₁ hs₁ hr₁' hs₁' g hg p hsep
            obtain ⟨htop', -⟩ := hR₁ r' s' r s hr₁' hs₁' hr₁ hs₁ g hg p hsep
            rw [ennDist_eq_ofReal_abs htop htop']
            exact ENNReal.ofReal_le_ofReal hclose.le) (setLIntegral_const _ _)
      _ ≤ _ := by gcongr; exact Set.subset_univ _
  have hfarSmall : ENNReal.ofReal η₀ * μ univ < ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_toReal hμfin, ← ENNReal.ofReal_mul hη₀.le, ← hTdef]
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
    rw [hη₀def, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hε]
  exact ((add_le_add (by
      apply setLIntegral_mono_ae' (hNmeas n)
      filter_upwards [hcarry] with p hp _
      have hpos  := norm_pos_iff.mpr (sub_ne_zero.mpr hp.2)
      exact ((ennDist_le_add).trans (add_le_add (hmaj r s (le_trans (by simp) hr) (le_trans (by simp) hs) g hg p hp.1 hpos) (hmaj r' s' (le_trans (by simp) hr') (le_trans (by simp) hs') g hg p hp.1 hpos))).trans_eq (by ring)) hfarBound).trans_lt (ENNReal.add_lt_add hnear hfarSmall)).trans_eq (by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring)

end DOZZ.Assembly
