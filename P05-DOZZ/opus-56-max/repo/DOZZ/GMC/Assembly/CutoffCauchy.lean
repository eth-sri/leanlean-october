module

public import DOZZ.GMC.Assembly.KernelCauchy
import DOZZ.GMC.FieldChaosConstantTrickConcave
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.Assembly.KernelLimit
import DOZZ.GMC.FieldGaussianCommonScalar
import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.GMC.Moments.InversionKernelLaw
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.GMC.Assembly.KernelTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Set ℂ}
  {dens : ℂ → ℝ} {ε₀ gLo : ℝ} {Y : Ω → ℝ → ℂ → ℝ} {gHi : ℝ} (K : Set ℂ)
  (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) {η : ℝ} {μ : Measure ℂ} (hK : IsCompact K)
  (k₀ : ℕ) {κ : ℝ} (a : ℝ) (hKU : K ⊆ U) (hgLo : 0 < gLo) [SFinite μ] (hgLoHi : gLo ≤ gHi)
  (hga : gHi < a) (ha2 : a < 2 * gLo) (g : ℝ) (hη : 0 < η) (r : ℝ) (hη1 : η < 1) (hκ : 0 < κ)
  {E : Set (Ω × ℂ)} (hκ2 : κ < 2) (hE : MeasurableSet E) {f : ℂ → ℝ} {L : ℝ} (hL : 0 ≤ L)
  (hf : Measurable f) (ε : ℝ) (hε : 0 < ε)

include hY in
/-- The Wick weight is jointly measurable in the sample and the point. -/
theorem admissibleLogWickWeight_measurable_joint :
    Measurable  fun q : Ω × ℂ => Proofs.admissibleLogWickWeight P Y g ε q.2 q.1  := by
  have hvar : Measurable  fun q : Ω × ℂ => gaussianVariance P _  :=
    (Proofs.admissibleLogRegularization_variance_measurable P hY ε).comp measurable_snd
  have hfield  := hY.measurableAtScale ε
  unfold Proofs.admissibleLogWickWeight
  fun_prop

/-- Cutoff Wick mass of a nonnegative test restricted to an event in sample and point. -/
def wickEventMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℂ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (E : Set (Ω × ℂ))
    (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) * Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
    Set.indicator E (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂μ

include hY hE hf

theorem wickEventMass_integrand_measurable :
    Measurable (fun q : Ω × ℂ => ENNReal.ofReal (f q.2) *
      Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) q.2 q.1 *
      Set.indicator E (fun _ => 1) q) :=
  ((ENNReal.measurable_ofReal.comp (hf.comp measurable_snd)).mul
    (admissibleLogWickWeight_measurable_joint hY g _)).mul
    (measurable_const.indicator hE)

theorem wickEventMass_measurable :
    Measurable (wickEventMass P μ Y g r E f) :=
  (wickEventMass_integrand_measurable hY g r hE hf).lintegral_prod_right'

omit hE

/-- Tonelli: the mixed second moment of two event masses is the spatial integral of the
two-root event kernel. -/
theorem lintegral_wickEventMass_mul (s : ℝ) {E₁ E₂ : Set (Ω × ℂ)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    ∫⁻ ω, wickEventMass P μ Y g r E₁ f ω * wickEventMass P μ Y g s E₂ f ω ∂P =
      ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
        ∫⁻ ω, Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
          Proofs.admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω *
          Set.indicator E₁ (fun _ => (1 : ℝ≥0∞)) (ω, p.1) *
          Set.indicator E₂ (fun _ => 1) (ω, p.2) ∂P ∂(μ.prod μ) := by
  let F (ω : Ω) (x : ℂ) := ENNReal.ofReal (f x) *
Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) x ω * Set.indicator E₁ (fun _ => 1) (ω, x)
  let G (ω : Ω) (x : ℂ) := ENNReal.ofReal (f x) *
Proofs.admissibleLogWickWeight P Y g (Real.exp (-s)) x ω * Set.indicator E₂ (fun _ => 1) (ω, x)
  have hF : Measurable  fun q : Ω × ℂ => F q.1 q.2  :=
    wickEventMass_integrand_measurable hY g r hE₁ hf
  have hG : Measurable  fun q : Ω × ℂ => G q.1 q.2  :=
    wickEventMass_integrand_measurable hY g s hE₂ hf
  have hFω ω : Measurable (F ω) :=
    hF.comp (f := fun x : ℂ => (ω, x)) (measurable_const.prodMk measurable_id)
  have hGω ω : Measurable (G ω) :=
    hG.comp (f := fun x : ℂ => (ω, x)) (measurable_const.prodMk measurable_id)
  calc _ =
        ∫⁻ ω, ∫⁻ p, F ω p.1 * G ω p.2 ∂ μ.prod μ  ∂P := by
          apply lintegral_congr
          intro ω
          rw [lintegral_prod_mul (hFω ω).aemeasurable (hGω ω).aemeasurable]
          rfl
    _ = _ := (lintegral_lintegral_swap (by fun_prop)).trans (by
          apply lintegral_congr
          intro p
          rw [← lintegral_const_mul _ (by
              have h1 := (admissibleLogWickWeight_measurable_joint hY g (Real.exp (-r))).comp (measurable_id.prodMk (measurable_const (a := p.1)))
              have h2 := (admissibleLogWickWeight_measurable_joint hY g (Real.exp (-s))).comp (measurable_id.prodMk (measurable_const (a := p.2)))
              fun_prop)]
          grind)

omit hY hf

/-- The squared symmetric difference plus twice the product is at most the sum of squares. -/
theorem ennDist_sq_add_two_mul_le (a b : ℝ≥0∞) :
    ennDist a b ^ 2 + 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (add_tsub_cancel_of_le h).symm⟩
    rw [show ennDist .. = d by
        unfold ennDist
        simp [tsub_eq_zero_of_le le_self_add, ENNReal.add_sub_cancel_left ha]]
    exact le_of_eq (by ring)
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, (add_tsub_cancel_of_le h).symm⟩
    rw [show ennDist .. = d by
        unfold ennDist
        simp [tsub_eq_zero_of_le le_self_add, ENNReal.add_sub_cancel_left hb]]
    exact le_of_eq (by ring)

omit [IsProbabilityMeasure P] in
/-- Abstract mean-square bound from comparison of the diagonal and mixed second moments. -/
theorem lintegral_ennDist_sq_le {A B : Ω → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) (hAB : ∫⁻ ω, A ω * B ω ∂P ≠ ⊤) {D₁ D₂ : ℝ≥0∞} (h₁ : ∫⁻ ω, A ω * A ω ∂P ≤ ∫⁻ ω, A ω * B ω ∂P + D₁) (h₂ : ∫⁻ ω, B ω * B ω ∂P ≤ ∫⁻ ω, A ω * B ω ∂P + D₂) :
    ∫⁻ ω, ennDist (A ω) (B ω) ^ 2 ∂P ≤ D₁ + D₂ := by
  have hpt ω : ennDist (A ω) (B ω) ^ 2 + 2 * (A ω * B ω) ≤ A ω * A ω + B ω * B ω := by
    simpa [pow_two] using  ennDist_sq_add_two_mul_le .. 
  have hint := lintegral_mono (μ := P) hpt
  have hABm : Measurable  fun ω => _ * B ω  := hA.mul hB
  have h2ABm  := hABm.const_mul 2
  have hAAm : Measurable  fun ω => _ * A ω  := hA.mul hA
  rw [lintegral_add_right _ h2ABm, lintegral_add_left hAAm, lintegral_const_mul 2 hABm] at hint
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) hAB)).mp (hint.trans ((add_le_add h₁ h₂).trans_eq (by ring)))

/-- The barrier-good cutoff mass of a test on the compact chart `K`. -/
abbrev goodMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ)
    (g a : ℝ) (k₀ : ℕ) (r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  wickEventMass P ((logRegularizationReference U dens).restrict K) Y g r
    (Proofs.admissibleGrowingBarrierSet Y a k₀ r) f ω

theorem ennDist_measurable {α : Type*} [MeasurableSpace α] {F G : α → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) : Measurable  fun x => ennDist (F x) (G x)  :=
  (hF.sub hG).add (hG.sub hF)

theorem le_add_ennDist {x y : ℝ≥0∞} : x ≤ y + ennDist x y := le_add_tsub.trans (by gcongr; norm_num)

include hY hK hKU hgLo hgLoHi hga ha2 hη hη1 hκ hκ2 hL hε in
/-- Barrier-good cutoff masses of tests with values in `[0, L]` are Cauchy in `L¹(P)` as both
cutoffs vanish, uniformly over such tests and charges in a compact interval. -/
theorem goodMass_L1_uniform_cauchy (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 -  (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))  ≤ κ) (hk₀cut : Real.exp (-k₀) ≤ ε₀) (hvar : ∀ k , k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P  fun ω => Y ω (Real.exp (-k)) x ) :
    ∃ R , ∀ r s , R ≤ r → R ≤ s → ∀ g ∈ Icc gLo gHi, ∀ f , Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) →
      ∫⁻ ω, ennDist (goodMass P U dens K Y g a k₀ r f ω)
        (goodMass P U dens K Y g a k₀ s f ω) ∂P < ENNReal.ofReal ε := by
  set μ := chartPairMeasure U dens K with hμdef
  set ε' : ℝ := ε ^ 2 / (2 * (L ^ 2 + 1)) with hε'def
  obtain ⟨R₁, hR₁⟩ := growingPairKernel_L1_uniform_cauchy U dens hY a hK hKU hgLo hgLoHi ha2 ε' hη k₀ hη1 (by positivity) hga hκ hκ2 hκexp hk₀cut hvar
  obtain ⟨R₀, Maj, hMajm, hMajInt, hle⟩ :=  show ∃ R₀ , ∃ Maj , Measurable Maj ∧ ∫⁻ p, Maj p ∂chartPairMeasure U dens K ≠ ⊤ ∧ ∀ r s : ℝ, R₀ ≤ r → R₀ ≤ s → ∀ g ∈ Icc gLo gHi, ∀ᵐ p ∂chartPairMeasure U dens K, growingPairKernel P Y g a k₀ r s p ≤ Maj p by
      obtain ⟨R₀, B₁, B₂, hB₁, hB₂, hmaj⟩ := growingPairKernel_majorant U dens hY a hK hKU hgLo hgLoHi ha2 hη k₀ hη1 (by linarith) hκ.le hκexp
      let Maj (p : ℂ × ℂ) := ENNReal.ofReal (B₁ * ‖p.1 - p.2‖ ^ (-κ) + B₂)
      refine ⟨R₀, Maj, by fun_prop, by
          have hle : ∀ p, Maj p ≤ ENNReal.ofReal B₁ * ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) +
              ENNReal.ofReal B₂ := by
            grind [ENNReal.ofReal_mul, ENNReal.ofReal_add, mul_nonneg, Real.rpow_nonneg]
          refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
            lintegral_const]
          exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Proofs.admissible_logRegularization_reference_pair_kernel_lintegrable hY hK hKU hκ hκ2),
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (chartPairMeasure_univ_ne_top U dens hY hK hKU)⟩, fun r s hr hs g hg => ?_⟩
      filter_upwards [ chartPairMeasure_ae_offDiagonal U dens hK.measurableSet ] with p hp
      exact hmaj r s hr hs g hg p hp.1 (norm_pos_iff.mpr (sub_ne_zero.mpr hp.2)) 
  refine ⟨max R₀ R₁, ?_⟩
  intro r s hr hs g hg f hf hf0 hfL
  have hbarr t  :=
    Proofs.admissibleGrowingBarrierSet_measurable P a t hY k₀
  have hmeasJ t : Measurable (goodMass P U dens K Y g a k₀ t f) :=
    wickEventMass_measurable hY g t (hbarr t) hf
  have hKer (t t' : ℝ) : Measurable (growingPairKernel P Y g a k₀ t t') := by
      show Measurable fun p : ℂ × ℂ => Proofs.compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ t t' p.1 p.2 true true
      classical
      let F (q : Ω ×  ℂ × ℂ) := Proofs.admissibleLogWickWeight P (if true then Y else Y) g (Real.exp (-t)) q.2.1 q.1 *
                                  Proofs.admissibleLogWickWeight P (if true then Y else Y) g (Real.exp (-t')) q.2.2 q.1 *
                                  Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ t)
                                    (fun _ => (1 : ℝ≥0∞)) (q.1, q.2.1) *
                                  Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ t')
                                    (fun _ => (1 : ℝ≥0∞)) (q.1, q.2.2)
      have hbar₁ : Measurable  fun q : Ω ×  ℂ × ℂ  =>
          Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ t)
            (fun _ => (1 : ℝ≥0∞)) (q.1, q.2.1)  := measurable_const.indicator
                                               (Proofs.admissibleGrowingBarrierSet_measurable P a t hY k₀ |>.preimage
                                                 (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      have hbar₂ : Measurable  fun q : Ω ×  ℂ × ℂ  =>
          Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ t')
            (fun _ => (1 : ℝ≥0∞)) (q.1, q.2.2)  := measurable_const.indicator
                                               (Proofs.admissibleGrowingBarrierSet_measurable P a t' hY k₀ |>.preimage
                                                 (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      have hwick₁ : Measurable  fun q : Ω ×  ℂ × ℂ  =>
          Proofs.admissibleLogWickWeight P _ g
            (Real.exp (-t)) q.2.1 q.1  := (Proofs.compatibleAdmissibleSelectedWickWeight_measurable g Y hY hY true).comp (f := fun q : Ω ×  ℂ × ℂ  => (q.1, q.2.1))
                                      (by fun_prop)
      have hwick₂ : Measurable  fun q : Ω ×  ℂ × ℂ  =>
          Proofs.admissibleLogWickWeight P _ g
            (Real.exp (-t')) q.2.2 q.1  := (Proofs.compatibleAdmissibleSelectedWickWeight_measurable g Y hY hY true).comp (f := fun q : Ω ×  ℂ × ℂ  => (q.1, q.2.2))
                                      (by fun_prop)
      rw [show (fun p  =>
          Proofs.compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel
            P Y Y g a k₀ t t' p.1 p.2 true true) =
          fun p => ∫⁻ ω, F (ω, p) ∂P by rfl]
      fun_prop
  have hffL (p : ℂ × ℂ) : ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) ≤
      ENNReal.ofReal L ^ 2 := by
    rw [pow_two]
    bound
  have hmom t t' : ∫⁻ ω, goodMass P U dens K Y g a k₀ t f ω *
      goodMass P U dens K Y g a k₀ t' f ω ∂P =
      ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
        growingPairKernel P Y g a k₀ t t' p ∂μ := by
    rw [lintegral_wickEventMass_mul hY g t hf t' (hbarr t) (hbarr t')]
    rfl
  have hcompare t₁ t₂ t₃ t₄ :
      ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
          growingPairKernel P Y g a k₀ t₁ t₂ p ∂μ ≤
        ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
          growingPairKernel P Y g a k₀ t₃ t₄ p ∂μ +
        ENNReal.ofReal L ^ 2 * ∫⁻ p, ennDist (growingPairKernel P Y g a k₀ t₁ t₂ p)
          (growingPairKernel P Y g a k₀ t₃ t₄ p) ∂μ := by
    have hm34 : Measurable  fun p : ℂ × ℂ => ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
        growingPairKernel P Y g a k₀ t₃ t₄ p  := ((ENNReal.measurable_ofReal.comp (hf.comp measurable_fst)).mul
                                                    (by fun_prop)).mul (by fun_prop)
    rw [← lintegral_const_mul _ (by fun_prop),
      ← lintegral_add_left hm34]
    apply lintegral_mono
    intro p
    calc ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * growingPairKernel P Y g a k₀ t₁ t₂ p
        ≤ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
            (growingPairKernel P Y g a k₀ t₃ t₄ p + ennDist (growingPairKernel P Y g a k₀ t₁ t₂ p)
              (growingPairKernel P Y g a k₀ t₃ t₄ p)) := by gcongr; exact le_add_ennDist
      _ = ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * growingPairKernel P Y g a k₀ t₃ t₄ p +
            ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * ennDist
              (growingPairKernel P Y g a k₀ t₁ t₂ p) (growingPairKernel P Y g a k₀ t₃ t₄ p) := by
            ring
      _ ≤ _ := by beta_reduce; gcongr; exact hffL p
  have hR₁r : R₁ ≤ r := le_trans (by simp) hr
  have hR₁s : R₁ ≤ s := le_trans (le_max_right _ _) hs
  have h₁ := hcompare r r r s
  have h₂ := hcompare s s r s
  rw [← hmom, ← hmom] at h₁
  rw [← hmom, ← hmom] at h₂
  calc _ ≤ _ := (by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two (ennDist_measurable (hmeasJ r) (hmeasJ s)).aemeasurable
        (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simp_all)
    _ < ENNReal.ofReal (ε ^ 2) ^ (1 / 2) :=
        ENNReal.rpow_lt_rpow (lt_of_le_of_lt (lintegral_ennDist_sq_le (hmeasJ r) (hmeasJ s) (by
                                      rw [hmom r s]
                                      refine ne_top_of_le_ne_top (b := ENNReal.ofReal L ^ 2 * ∫⁻ p, Maj p ∂μ)
                                        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hMajInt) ?_
                                      rw [← lintegral_const_mul _ hMajm]
                                      apply lintegral_mono_ae
                                      filter_upwards [ hle r s (le_trans (by simp) hr) (le_trans (by simp) hs) g hg ] with p hp
                                      apply mul_le_mul' <;> grind) h₁ h₂) (by
      calc _ ≤ ENNReal.ofReal (L ^ 2 * (2 * ε')) := (add_le_add (mul_le_mul_right (hR₁ r r r s hR₁r hR₁r hR₁r hR₁s g hg).le _) (mul_le_mul_right (hR₁ s s r s hR₁s hR₁s hR₁r hR₁s g hg).le _)).trans_eq (by
              rw [← ENNReal.ofReal_pow hL, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              ring)
        _ < ENNReal.ofReal (ε ^ 2) := by
            rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), hε'def, show L ^ 2 * (2 * (ε ^ 2 / (2 * (L ^ 2 + 1)))) = ε ^ 2 * (L ^ 2 / (L ^ 2 + 1)) by
              field_simp]
            exact (mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) (by positivity)).trans_eq (mul_one _))) (by norm_num)
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hε.le]

/-- The full cutoff mass of a test on the compact chart `K`. -/
abbrev chartMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ)
    (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  wickEventMass P ((logRegularizationReference U dens).restrict K) Y g r Set.univ f ω

/-- The barrier-bad cutoff mass of a test on the compact chart `K`. -/
abbrev badMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ)
    (g a : ℝ) (k₀ : ℕ) (r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  wickEventMass P ((logRegularizationReference U dens).restrict K) Y g r
    (Proofs.admissibleGrowingBarrierSet Y a k₀ r)ᶜ f ω

include hY hf in
/-- The full cutoff mass splits into its barrier-good and barrier-bad parts. -/
theorem chartMass_eq_good_add_bad (ω : Ω) :
    chartMass P U dens K Y g r f ω =
      goodMass P U dens K Y g a k₀ r f ω + badMass P U dens K Y g a k₀ r f ω := by
  have hA := Proofs.admissibleGrowingBarrierSet_measurable P a r hY k₀
  have hmeas : Measurable  fun x : ℂ => ENNReal.ofReal (f x) *
      Proofs.admissibleLogWickWeight P Y g _ x ω *
      Set.indicator _ _ (ω, x)  :=
    (wickEventMass_integrand_measurable hY g r hA hf).comp
      (measurable_const.prodMk measurable_id : Measurable _)
  unfold chartMass goodMass badMass wickEventMass
  rw [← lintegral_add_left hmeas]
  apply lintegral_congr
  intro x
  by_cases hx : (ω, x) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ r
  · simp_all
  simp_all

/-- The symmetric difference is subadditive under addition. -/
theorem ennDist_add_add_le {a b c d : ℝ≥0∞} :
    ennDist (a + b) (c + d) ≤ ennDist a c + ennDist b d := (add_le_add add_tsub_add_le_tsub_add_tsub add_tsub_add_le_tsub_add_tsub).trans_eq (by ring)

/-- Reindex a tail sum supported at or above `k₀`. -/
theorem tsum_indicator_ge_le_tsum_nat_add {T f : ℕ → ℝ≥0∞} {S : Set ℕ} (hS : S ⊆ {k | k₀ ≤ k}) (hT : ∀ k ∈ S, T k ≤ f k) :
    ∑' k , Set.indicator S T k ≤ ∑' j , f (j + k₀) := by
  classical
  have hle k : Set.indicator S T k ≤ Set.indicator {k | k₀ ≤ k} f k := by
    by_cases hk : k ∈ S
    · grind [Set.indicator_of_mem]
    simp_all
  refine (ENNReal.tsum_le_tsum hle).trans (le_of_eq ?_)
  have hinj : Function.Injective  fun j  => j + k₀  := fun i j h => by grind
  rw [← hinj.tsum_eq (by
      intro k hk
      have hkm : k₀ ≤ k := by
        simp_all
      exact ⟨k - k₀, by grind⟩)]
  simp

include hY hK hKU

/-- The expected bad mass on the chart is at most the test bound times the chart reference mass
times the omitted-barrier tail, uniformly for charges in `[gLo, gHi]`. -/
theorem lintegral_badMass_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ gLo gHi a, 0 < gLo → gHi < a → ∀ k₀ : ℕ,
      Real.exp (-k₀) ≤ ε₀ → C < k₀ → gHi * C ≤ (a - gHi) * k₀ / 2 →
      ∀ g ∈ Icc gLo gHi, ∀ r , ∀ L f, Measurable f → (∀ x, f x ≤ L) →
        ∫⁻ ω, badMass P U dens K Y g a k₀ r f ω ∂P ≤
          ENNReal.ofReal L * logRegularizationReference U dens K *
            ∑' j , ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * (j + k₀ : ℕ) / 16))) := by
  obtain ⟨C, hC, hviol⟩ := (show ∃ C , 0 ≤ C ∧ ∀ (gLo gHi a : ℝ), 0 < gLo → gHi < a → ∀ k₀ : ℕ, Real.exp (-(k₀ : ℝ)) ≤ ε₀ → C < (k₀ : ℝ) → gHi * C ≤ (a - gHi) * (k₀ : ℝ) / 2 → ∀ g ∈ Icc gLo gHi, ∀ r : ℝ, ∀ x ∈ K, ∫⁻ ω, Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) x ω * Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ r)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂P ≤ ∑' j , ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * ((j + k₀ : ℕ) : ℝ) / 16))) by
      obtain ⟨C, hC, htail⟩ := (show ∃ C , 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ ε₀ → C < (k : ℝ) → ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-(k : ℝ)) → ∀ g a : ℝ, 0 < g → g < a → g * C ≤ (a - g) * (k : ℝ) / 2 → ∫⁻ ω, ENNReal.ofReal (Real.exp (g * Y ω ε x - g ^ 2 / 2 * gaussianVariance P (fun ω => Y ω ε x))) * (Set.indicator {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x} _ ω) ∂P ≤ ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * (k : ℝ) / 16))) by
          obtain ⟨Cv, hCv, hvar⟩ := hY.coarseVarianceBound K hK hKU
          obtain ⟨Cm, hCm, hmix⟩ := hY.coarseMixedBound K hK hKU
          let C  := max Cv Cm
          have hCnonneg : 0 ≤ C := by positivity
          refine ⟨C, hCnonneg, ?_⟩
          intro k hkcut hCk x hx ε hε hεk g a hg hga hgap
          let p (i : Fin 2) := if i = 0 then (Real.exp (-k), x) else (ε, x)
          exact Proofs.finite_gaussian_tilt_coarse_barrier_tail_rate (P := P) (k := k) (a := a) (C := C) (fun ω i => Y ω (p i).1 (p i).2) (by
     apply hY.gaussian 2 p
     grind) g hg (by linarith) 1 0 hga hCk (by grind) (by grind) hgap)
      refine ⟨C, hC, ?_⟩
      intro gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg r x hx
      have hgpos  := lt_of_lt_of_le hgLo hg.1
      let w  := (Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) x)
      have hw : Measurable w := admissibleLogWickWeight_measurable_sample (P := P) (U := U) (dens := dens) (ε₀ := ε₀) (Y := Y) hY _ x g
      let bad : ℕ → Ω → Prop := fun k ω =>
        k₀ ≤ k ∧ k ≤ r ∧ a * k < Y ω (Real.exp (-k)) x
      have hset k : MeasurableSet {ω | bad k ω} := by
        by_cases hk : k₀ ≤ k ∧ k ≤ r
        · have hEq : {ω | bad k ω} = {ω | a * k < Y ω (Real.exp (-k)) x} := by
            grind
          rw [hEq]
          exact measurableSet_lt measurable_const
            (admissible_field_measurable_sample (P := P) (U := U) (dens := dens) (ε₀ := ε₀) (Y := Y) hY _ x)
        · have hEq : {ω | bad k ω} = ∅ :=
            Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩
          measurability
      have hunion := Proofs.lintegral_mul_indicator_exists_le_tsum P w bad
        (fun k => (hw.mul (measurable_const.indicator (hset k))).aemeasurable)
      have hevent ω : Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ r)ᶜ
          (fun _ => (1 : ℝ≥0∞)) (ω, x) = Set.indicator {ω | ∃ k, bad k ω}
          (fun _ => (1 : ℝ≥0∞)) ω := by
        have hiff : (ω, x) ∈ (Proofs.admissibleGrowingBarrierSet Y a k₀ r)ᶜ ↔ ω ∈ {ω | ∃ k, bad k ω} := by
          simp [Proofs.admissibleGrowingBarrierSet, bad]
        by_cases h : (ω, x) ∈ (Proofs.admissibleGrowingBarrierSet Y a k₀ r)ᶜ
        · simp_all
        simp_all
      calc ∫⁻ ω, Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
            Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ r)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂P
          = ∫⁻ ω, w ω * Set.indicator {ω | ∃ k, bad k ω} (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
            grind
        _ ≤ ∑' k, Set.indicator {k  | k₀ ≤ k ∧ k ≤ r} (fun k => ∫⁻ ω, w ω *
              Set.indicator {ω | a * k < Y ω (Real.exp (-k)) x}
                (fun _ => (1 : ℝ≥0∞)) ω ∂P) k := hunion.trans_eq (by
              apply tsum_congr
              intro k
              by_cases hk : k₀ ≤ k ∧ k ≤ r
              · have hEq : {ω | bad k ω} = {ω | a * k < Y ω (Real.exp (-k)) x} := by
                  grind
                simp_all
              · have hEq : {ω | bad k ω} = ∅ :=
                  Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩
                simp_all)
        _ ≤ ∑' j , ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * ((j + k₀ : ℕ) : ℝ) / 16))) := by
            apply tsum_indicator_ge_le_tsum_nat_add (f := fun k => ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * k / 16)))) k₀ fun k hk => hk.1
            intro k hk
            have hk₀k : (k₀ : ℝ) ≤ k := by exact_mod_cast hk.1
            have hkcut : Real.exp (-(k : ℝ)) ≤ ε₀ :=
              le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut
            have hrk : Real.exp (-r) ≤ Real.exp (-k) := Real.exp_le_exp.mpr (by linarith [hk.2])
            have hgapk : g * C ≤ (a - g) * k / 2 := by
              have h1  := mul_le_mul_of_nonneg_right hg.2 hC
              have h2 : (a - gHi) * k₀ ≤ (a - g) * k := by
                grind [mul_le_mul]
              linarith
            refine (htail k hkcut (lt_of_lt_of_le hk₀C hk₀k : C < (k : ℝ)) x hx _ (Real.exp_pos _) hrk g a hgpos (lt_of_le_of_lt hg.2 hga : g < a)
              hgapk).trans ?_
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.mpr
            have h1  := (sub_pos.mpr hga).le
            have h2 : a - gHi ≤ a - g := by linarith [hg.2]
            have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2) (Nat.cast_nonneg _ : (0 : ℝ) ≤ (k : ℝ))
            linarith)
  refine ⟨C, hC, ?_⟩
  intro gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg r L f hf hfL
  set τ := ∑' j , ENNReal.ofReal _
  have hAc  :=
    (Proofs.admissibleGrowingBarrierSet_measurable    (Y := Y) P a r hY k₀).compl
  unfold badMass wickEventMass
  rw [lintegral_lintegral_swap (μ := P)
(ν := (logRegularizationReference U dens).restrict K)
(f := fun ω x => ENNReal.ofReal (f x) * Proofs.admissibleLogWickWeight P Y g _ x ω *
Set.indicator _ _ (ω, x))
(wickEventMass_integrand_measurable (P := P) (U := U) (dens := dens) (ε₀ := ε₀) (Y := Y) (f := f) hY g r hAc hf).aemeasurable]
  calc _
      ≤ ∫⁻ _, ENNReal.ofReal L * τ ∂(logRegularizationReference U dens).restrict K := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hmeasω : Measurable (fun ω => Proofs.admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
            Set.indicator (Proofs.admissibleGrowingBarrierSet Y a k₀ r)ᶜ (fun _ => (1 : _)) (ω, x)) :=
          (admissibleLogWickWeight_measurable_sample      hY _ x g).mul
            (by fun_prop)
        exact Eq.trans_le (by grind [lintegral_const_mul]) (mul_le_mul' (ENNReal.ofReal_le_ofReal (hfL x))
                (hviol gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg r x hx))
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        ring

include hgLo hgLoHi hga ha2 hη hη1 hκ hκ2 hL hε

/-- Full cutoff masses of tests with values in `[0, L]` are Cauchy in `L¹(P)` as both cutoffs
vanish, uniformly over such tests and charges in a compact interval admitting barrier
parameters. -/
theorem chartMass_L1_uniform_cauchy_interval (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 -  (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))  ≤ κ) :
    ∃ R , ∀ r s , R ≤ r → R ≤ s → ∀ g ∈ Icc gLo gHi, ∀ f , Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) →
      ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P <
        ENNReal.ofReal ε := by
  obtain ⟨Cb, hCb, hbad⟩ := lintegral_badMass_le K hY hK hKU
  obtain ⟨Cv, hCv, hvarB⟩ := hY.coarseVarianceBound K hK hKU
  set τ : ℕ → ℝ≥0∞ := fun N => ∑' j : ℕ,
    ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * (j + N : ℕ) / 16))) with hτdef
  obtain ⟨k₀, hk₀cut, hk₀C, hk₀gap, hk₀var, hk₀bad⟩ := (show ∀ᶠ k₀ : ℕ in atTop, Real.exp (-k₀) ≤ ε₀ ∧ Cb < k₀ ∧
      gHi * Cb ≤ (a - gHi) * k₀ / 2 ∧ Cv + 1 ≤ (k₀ : ℝ) ∧
      ENNReal.ofReal L * logRegularizationReference U dens K * τ k₀ < ENNReal.ofReal _ by
      obtain ⟨N, hN⟩ := Proofs.exists_natural_scale_after_covariance_errors 1 one_pos (max Cb Cv + 1) (by positivity) one_pos one_pos hY.cutoffPositive
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (gHi * Cb) / (a - gHi))
      filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N₂,
        (show Tendsto (fun N => ENNReal.ofReal L * logRegularizationReference U dens K * τ N)
      atTop _ by
          have h := ENNReal.Tendsto.const_mul (Proofs.tendsto_compatible_mixed_double_root_barrier_tail_sum a hga) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Proofs.admissible_logRegularization_reference_measure_ne_top hY hK hKU) : ENNReal.ofReal L * logRegularizationReference U dens K ≠ ⊤))
          grind).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith) : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3)))] with k₀ hk₀N hk₀N₂ hk₀bad
      have hNk : (N : ℝ) ≤ k₀ := by gcongr
      have hN₂k : (N₂ : ℝ) ≤ k₀ := by gcongr
      refine ⟨le_trans (Real.exp_le_exp.mpr (by linarith)) hN.1, ?_, ?_, ?_, hk₀bad⟩
      · grind
      · have h := (div_lt_iff₀ (sub_pos.mpr hga)).mp (lt_of_lt_of_le hN₂ hN₂k)
        linarith
      grind).exists
  obtain ⟨R, hR⟩ := goodMass_L1_uniform_cauchy K hY hK k₀ a hKU hgLo hgLoHi hga ha2 hη hη1 hκ hκ2 hL (ε / 3) (by linarith) hκexp hk₀cut (by
      intro k hk x hx
      have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
      have hkcut : Real.exp (-(k : ℝ)) ≤ ε₀ := le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut
      grind)
  refine ⟨R, ?_⟩
  intro r s hr hs g hg f hf hf0 hfL
  have hA (t : ℝ) := Proofs.admissibleGrowingBarrierSet_measurable P a t hY k₀
  have hJm (t : ℝ) : Measurable (goodMass P U dens K Y g a k₀ t f) :=
    wickEventMass_measurable hY g t (hA t) hf
  have hBm (t : ℝ) : Measurable (badMass P U dens K Y g a k₀ t f) :=
    wickEventMass_measurable hY g t (hA t).compl hf
  have hpt (ω : Ω) : ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ≤
      ennDist (goodMass P U dens K Y g a k₀ r f ω) (goodMass P U dens K Y g a k₀ s f ω) +
        (badMass P U dens K Y g a k₀ r f ω + badMass P U dens K Y g a k₀ s f ω) := by
    rw [chartMass_eq_good_add_bad K hY k₀ a g r hf ω,
      chartMass_eq_good_add_bad K hY k₀ a g s hf ω]
    exact (ennDist_add_add_le).trans (add_le_add le_rfl (ennDist_le_add))
  calc _ < _ := ((lintegral_mono hpt).trans_eq (by rw [lintegral_add_left (by fun_prop), lintegral_add_left (hBm r)])).trans_lt (by
          have hle  :=
            add_le_add ((hbad gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg r L f hf hfL).trans hk₀bad.le) ((hbad gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg s L f hf hfL).trans hk₀bad.le)
          exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) hle) (hR r s hr hs g hg f hf hf0 hfL) hle)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

end DOZZ.Assembly
