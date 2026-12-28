module

public import OAI.NumberTheory.DirichletL.Poisson.EisensteinLattice

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField

open scoped FourierTransform SchwartzMap

namespace ActualEisensteinCubic

variable {ι : Type*} [Fintype ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (hc : Pairwise (Function.onFun IsCoprime P))

noncomputable def finiteSexticQuotientRow
    (hgood : ∀ i, lambda ∉ P i) (j : ι → ℕ)
    (x)  :=
  ∏ i, (canonicalSextic (P i) (hgood i) ^ j i)
    (IdealGaussCRT.quotientProdEquivPi P hc x i)

theorem canonical_finite_prime_gauss_transform_scalar
    [Fintype (O ⧸ ∏ i, P i)] [∀ i, Fintype (O ⧸ P i)]
    (hgood : ∀ i, lambda ∉ P i)
    (hchar : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (j) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6)
    (ψ : AddChar (O ⧸ ∏ i, P i) ℂ) (h : O ⧸ ∏ i, P i) :
    ∑ x : O ⧸ ∏ i, P i, finiteSexticQuotientRow P hc hgood j x * ψ (h * x) =
      (finiteSexticQuotientRow P hc hgood j h)⁻¹ *
        ∑ x : O ⧸ ∏ i, P i, finiteSexticQuotientRow P hc hgood j x * ψ x := by
  let (i : ι) : Field (O ⧸ P i) := Ideal.Quotient.field (P i)
  exact IdealGaussCRT.gauss_transform_finite_crt_scalar (fun i => O ⧸ P i)
    (IdealGaussCRT.quotientProdEquivPi P hc)
    (fun i => canonicalSextic (P i) (hgood i) ^ j i) ψ
    (fun i => canonicalSextic_pow_ne_one (P i) (hgood i) (hchar i) (hj0 i) (hj6 i)) h

theorem finiteSexticQuotientRow_inv_eq_star
    [∀ i, Fintype (O ⧸ P i)]
    (hgood : ∀ i, lambda ∉ P i) (j)
    (h : O ⧸ ∏ i, P i) :
    (finiteSexticQuotientRow P hc hgood j h)⁻¹ =
      star (finiteSexticQuotientRow P hc hgood j h) := by
  classical
  simp only [finiteSexticQuotientRow, star_prod]
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']

end ActualEisensteinCubic

namespace EisensteinSchwartzPoisson

def paperE (z)  := ShortDraftTrace.breveE (z / eisLam)

def paperFrequency (u)  :=
  2 * Complex.I / Real.sqrt 3 * starRingEnd ℂ u

theorem paperE_eq_exp (z) :
    paperE z = Complex.exp (4 * Real.pi * Complex.I * (z.im / Real.sqrt 3)) := ShortDraftTrace.breveE_div_lam_eq_e z

section
variable (z u : ℂ)

theorem inner_paperFrequency :
    inner ℝ z (paperFrequency u) = 2 * (z * u).im / Real.sqrt 3 := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  rw [Complex.inner]
  simp only [paperFrequency, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.normSq_ofReal]
  norm_num
  grind

theorem fourierChar_paperFrequency :
    Real.fourierChar (inner ℝ z (paperFrequency u)) = paperE (z * u) := by
  rw [inner_paperFrequency, paperE_eq_exp, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

end

theorem dualFrequencyEquiv_coordinates (p) :
    eisEmbedding (dualFrequencyEquiv p) =
      complexPoint (p.1 / 2 + p.2)
        (Real.sqrt 3 * p.1 / 2) := by
  change eisEmbedding (ActualEisensteinCoordinates.eval (p.1 + p.2) p.1) = _
  rw [eisEmbedding_eval]
  apply Complex.ext <;> norm_num [complexPoint, omega3] <;> ring

theorem explicitDualFrequency_eq_paperFrequency (c) (p) :
    explicitDualFrequency c p = paperFrequency (eisEmbedding (dualFrequencyEquiv p) / c) := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  unfold explicitDualFrequency paperFrequency
  rw [map_div₀, show complexPoint p.1 ((p.1 + 2 * p.2) / Real.sqrt 3) = 2 * Complex.I / (Real.sqrt 3 : ℂ) * starRingEnd ℂ (eisEmbedding (dualFrequencyEquiv p)) by
      rw [dualFrequencyEquiv_coordinates]
      apply Complex.ext <;>
        norm_num [complexPoint, Complex.div_re, Complex.div_im] <;>
        field_simp <;>
        simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
  ring

theorem explicitDualFrequency_phase (r c) (p) :
    Real.fourierChar (inner ℝ r (explicitDualFrequency c p)) =
      paperE (r * eisEmbedding (dualFrequencyEquiv p) / c) := by
  rw [explicitDualFrequency_eq_paperFrequency, fourierChar_paperFrequency]
  congr 1
  ring

theorem paperFrequency_norm_sq (u) :
    ‖paperFrequency u‖ ^ 2 = 4 / 3 * ‖u‖ ^ 2 := by
  rw [paperFrequency, norm_mul, mul_pow, Complex.norm_conj, show ‖(2 * Complex.I / Real.sqrt 3)‖ ^ 2 = 4 / 3 by
      rw [norm_div, norm_mul]
      norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
        div_pow, Real.sq_sqrt]]

theorem explicitDualFrequency_norm_sq (c) (p) :
    ‖explicitDualFrequency c p‖ ^ 2 =
      4 / 3 * ‖eisEmbedding (dualFrequencyEquiv p)‖ ^ 2 / ‖c‖ ^ 2 := by
  rw [explicitDualFrequency_eq_paperFrequency, paperFrequency_norm_sq, norm_div, div_pow]
  ring

section
variable (f : ℂ → ℂ) (u : ℂ)

def paperFourier  :=
  (2 / Real.sqrt 3) • ∫ z : ℂ, paperE (-(z * u)) * f z

theorem paperFourier_eq_standard :
    paperFourier f u = (2 / Real.sqrt 3) • 𝓕 f (paperFrequency u) := by
  unfold paperFourier
  congr 1
  rw [Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [Circle.smul_def, smul_eq_mul]
  have hp : (Real.fourierChar (-inner ℝ z (paperFrequency u)) : ℂ) =
      paperE (-(z * u)) := by
    simpa only [inner_neg_left, neg_mul] using fourierChar_paperFrequency (-z) u
  grind

end

section
variable (c : O) (hc : c ≠ 0)

theorem eisTraceModChar_eq_paperE (z) :
    eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc
      (Ideal.Quotient.mk (Ideal.span {c}) z) =
      paperE (eisEmbedding z / eisEmbedding c) := by
  rw [eisTraceModChar, IdealGaussCRT.traceModChar_mk]
  unfold paperE
  congr 1
  ring

theorem eisTraceModChar_frequency
    (h : O) (r : O ⧸ Ideal.span {c}) :
    eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc
      (Ideal.Quotient.mk (Ideal.span {c}) h * r) =
      paperE (eisEmbedding (GaussianShiftedPartition.representative c r) *
        eisEmbedding h / eisEmbedding c) := by
  conv_lhs => rw [← GaussianShiftedPartition.representative_spec c r, ← map_mul]
  rw [eisTraceModChar_eq_paperE, map_mul]
  congr 1
  ring

end

theorem actual_eisenstein_paper_poisson_trace (f : 𝓢(ℂ, ℂ)) (c : O) (hc : c ≠ 0)
    (P : O ⧸ Ideal.span {c} → ℂ) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    let ψ := eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc
    ∑' z : O, P (Ideal.Quotient.mk (Ideal.span {c}) z) * f (eisEmbedding z) =
      (1 / ‖eisEmbedding c‖ ^ 2 : ℝ) • ∑' h : O,
        (∑ r : O ⧸ Ideal.span {c}, P r *
          ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r)) *
          paperFourier f (eisEmbedding h / eisEmbedding c) := by
  classical
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  simpa only [eisTraceModChar_frequency] using by
      classical
      let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
      let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
      let A : O → ℂ := fun h => ∑ r : O ⧸ Ideal.span {c}, P r *
        paperE (eisEmbedding (GaussianShiftedPartition.representative c r) *
          eisEmbedding h / eisEmbedding c)
      have hp := actual_eisenstein_poisson_explicit f c hc P
      simp_rw [explicitDualFrequency_phase] at hp
      change _ = (1 / ‖eisEmbedding c‖ ^ 2) •
        ∑' h : O, A h * paperFourier f (eisEmbedding h / eisEmbedding c)
      rw [show ∑' h : O, A h * paperFourier f (eisEmbedding h / eisEmbedding c) = (2 / Real.sqrt 3) • ∑' p : ℤ × ℤ, A _ * (𝓕 f) (explicitDualFrequency (eisEmbedding c) p) by
          calc
            _ = _ :=
              (dualFrequencyEquiv.tsum_eq _).symm
            _ = ∑' p : ℤ × ℤ, (2 / Real.sqrt 3 : ℝ) •
                (A (dualFrequencyEquiv p) *
                  (𝓕 f) (explicitDualFrequency (eisEmbedding c) p)) := by
              apply tsum_congr
              intro p
              rw [paperFourier_eq_standard, ← explicitDualFrequency_eq_paperFrequency]
              change A (dualFrequencyEquiv p) *
                (2 / Real.sqrt 3 : ℝ) • (𝓕 f) (explicitDualFrequency (eisEmbedding c) p) = _
              simp only [Algebra.smul_def]
              ring
            _ = _ := tsum_const_smul'' _
          rfl, smul_smul]
      convert hp using 1
      congr 1
      ring

theorem paperFourier_comp_mul (f) (a) (ha : a ≠ 0) (u) :
    paperFourier (fun z => f (a * z)) u =
      (1 / ‖a‖ ^ 2) • paperFourier f (u / a) := by
  rw [paperFourier_eq_standard, paperFourier_eq_standard]
  have hF := fourier_comp_linearEquiv (complexMulEquiv a ha) f (paperFrequency u)
  simp only [Function.comp_def, complexMulEquiv_apply] at hF
  rw [hF, show dualMap (complexMulEquiv a ha) (paperFrequency u) = paperFrequency (u / a) by
      rw [dual_mul_apply]
      unfold paperFrequency
      rw [map_div₀]
      ring, show inverseJacobian (complexMulEquiv a ha) = 1 / ‖a‖ ^ 2 by
      rw [inverseJacobian, complexMulEquiv_det, abs_inv,
        abs_of_nonneg (Complex.normSq_nonneg a), Complex.sq_norm]
      ring, smul_smul, smul_smul]
  congr 1
  ring

section
variable (W : ℝ → ℂ)

def paperRadialFourier (t)  :=
  paperFourier (fun z => W (‖z‖ ^ 2)) (Real.sqrt t)

theorem paperFourier_radial (u) :
    paperFourier (fun z => W (‖z‖ ^ 2)) u =
      paperRadialFourier W (‖u‖ ^ 2) := by
  unfold paperRadialFourier
  rw [Real.sqrt_sq (norm_nonneg u)]
  by_cases hu : u = 0
  · simp [hu]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  let a : ℂ := u / ‖u‖
  have hna : ‖a‖ = 1 := by
    simp [a, Complex.norm_real, hn]
  have hF := paperFourier_comp_mul (fun z => W (‖z‖ ^ 2)) a (show a ≠ 0 from div_ne_zero hu (Complex.ofReal_ne_zero.mpr hn)) u
  rw [show (fun z => W _) = fun z => W _ by
      funext z
      rw [norm_mul, hna, one_mul], hna, show u / a = ‖u‖ by grind] at hF
  simpa using hF

end

section
variable (K : ℝ) (hK : 0 < K)
include hK

theorem inverseSqrt_ne_zero :
    (Real.sqrt K : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hK)))

theorem inverseSqrt_norm_sq :
    ‖(Real.sqrt K : ℂ)⁻¹‖ ^ 2 = 1 / K := by
  rw [norm_inv, inv_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg K), Real.sq_sqrt hK.le, one_div]

end

section
variable (W : 𝓢(ℝ, ℂ)) (K : ℝ) (hK : 0 < K)

def scaledRadialTest  :=
  affinePullback (radialTest W)
    (complexMulEquiv ((Real.sqrt K)⁻¹) (inverseSqrt_ne_zero K hK)) 0

@[simp] theorem scaledRadialTest_apply (z : ℂ) :
    scaledRadialTest W K hK z = W (‖z‖ ^ 2 / K) := by
  simp only [scaledRadialTest, affinePullback_apply, complexMulEquiv_apply,
    add_zero, radialTest_apply, norm_mul, mul_pow, inverseSqrt_norm_sq K hK]
  congr 1
  ring

theorem paperFourier_scaledRadialTest (u) :
    paperFourier (scaledRadialTest W K hK) u =
      K • paperRadialFourier W (K * ‖u‖ ^ 2) := by
  change paperFourier (fun z => scaledRadialTest W K hK z) u = _
  simp only [scaledRadialTest_apply]
  let a : ℂ := (Real.sqrt K : ℂ)⁻¹
  have hna := inverseSqrt_norm_sq K hK
  have hF := paperFourier_comp_mul (fun z => W (‖z‖ ^ 2)) a (inverseSqrt_ne_zero K hK) u
  rwa [show (fun z : ℂ => W _) = fun z => W (‖z‖ ^ 2 / K) by
      funext z
      rw [norm_mul, mul_pow, hna]
      congr 1
      ring, hna, one_div_one_div, paperFourier_radial, show ‖u / a‖ ^ 2 = K * ‖u‖ ^ 2 by
      rw [norm_div, div_pow, hna]
      field_simp] at hF

end

theorem actual_radial_paper_poisson_trace (W : 𝓢(ℝ, ℂ)) (K) (hK : 0 < K)
    (c : O) (hc : c ≠ 0) (P : O ⧸ Ideal.span {c} → ℂ) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    let ψ := eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc
    ∑' z : O, P (Ideal.Quotient.mk (Ideal.span {c}) z) * W (‖eisEmbedding z‖ ^ 2 / K) =
      (K / ‖eisEmbedding c‖ ^ 2 : ℝ) • ∑' h : O,
        (∑ r : O ⧸ Ideal.span {c}, P r *
          ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r)) *
          paperRadialFourier W (K * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  classical
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc
  let A : O → ℂ := fun h => ∑ r : O ⧸ Ideal.span {c}, P r *
    ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r)
  have hp := actual_eisenstein_paper_poisson_trace (scaledRadialTest W K hK) c hc P
  change ∑' z : O, P (Ideal.Quotient.mk (Ideal.span {c}) z) *
    scaledRadialTest W K hK (eisEmbedding z) =
    (1 / ‖eisEmbedding c‖ ^ 2 : ℝ) • ∑' h : O, A h *
      paperFourier (scaledRadialTest W K hK) (eisEmbedding h / eisEmbedding c) at hp
  rw [show ∑' h : O, A h * paperFourier (scaledRadialTest W K hK) (eisEmbedding h / eisEmbedding c) = K • ∑' h : O, A h * paperRadialFourier W (K * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) by
      calc
        _ = _ := by
          apply tsum_congr
          intro h
          rw [paperFourier_scaledRadialTest, norm_div, div_pow, show K * (‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) = K * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2 by ring]
          simp only [Algebra.smul_def]
          ring
        _ = _ := tsum_const_smul'' _, smul_smul] at hp
  simpa only [scaledRadialTest_apply, one_div_mul_eq_div] using hp

end EisensteinSchwartzPoisson

namespace ActualEisensteinCubic

open EisensteinSchwartzPoisson

section
variable {ι : Type*} [Fintype ι] (P : ι → Ideal O)

section
variable [∀ i, (P i).IsMaximal]

section
variable (hgood : ∀ i, lambda ∉ P i) (j : ι → ℕ) (a : O)

def finiteSexticRow  :=
  ∏ i, (canonicalSextic (P i) (hgood i) ^ j i) (Ideal.Quotient.mk (P i) a)

theorem finiteSexticRow_mul (b) :
    finiteSexticRow P hgood j (a * b) =
      finiteSexticRow P hgood j a * finiteSexticRow P hgood j b := by
  simp only [finiteSexticRow, map_mul, Finset.prod_mul_distrib]

end

theorem finite_prime_product_ne_bot :
    ∏ i, P i ≠ ⊥ := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact NeZero.ne (P i)

end

def finitePrimeModulus : O :=
  ConcretePrimeRowBridge.idealGenerator (∏ i, P i)

theorem span_finitePrimeModulus :
    Ideal.span {finitePrimeModulus P} = ∏ i, P i :=
  ConcretePrimeRowBridge.span_idealGenerator _

theorem finitePrimeModulus_ne_zero [∀ i, (P i).IsMaximal] :
    finitePrimeModulus P ≠ 0 := by
  intro hz
  have hspan := span_finitePrimeModulus P
  rw [hz] at hspan
  exact finite_prime_product_ne_bot P (by simpa using hspan.symm)

end

theorem eisEmbedding_norm_sq_eq_absNorm_span (a : O) :
    ‖eisEmbedding a‖ ^ 2 = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  open ActualEisensteinCoordinates ShortDraftLatticeCount in
    have hNatR := congrArg (fun n : ℤ => (n : ℝ)) (show qNat a = q (coords a) from Int.toNat_of_nonneg (qO_nonneg a))
    simp only [Int.cast_natCast] at hNatR
    rw [← qNat_eq_absNorm_span, hNatR]
    simpa only [eval_coords, q, pow_two] using
      eisEmbedding_eval_norm_sq (coords a).1 (coords a).2

variable {ι : Type*} [Fintype ι]

section
variable (P : ι → Ideal O)

theorem finitePrimeModulus_norm_sq :
    ‖eisEmbedding (finitePrimeModulus P)‖ ^ 2 = Ideal.absNorm (∏ i, P i) := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span, span_finitePrimeModulus]

section
variable [∀ i, (P i).IsMaximal]

section
variable (hcop : Pairwise (Function.onFun IsCoprime P))

section
variable (hgood : ∀ i, lambda ∉ P i) (j : ι → ℕ) (c : O) (hc : Ideal.span {c} = ∏ i, P i)

def principalSexticRow
    (r : O ⧸ Ideal.span {c})  :=
  finiteSexticQuotientRow P hcop hgood j (Ideal.quotEquivOfEq hc r)

@[simp] theorem principalSexticRow_mk (a : O) :
    principalSexticRow P hcop hgood j c hc (Ideal.Quotient.mk (Ideal.span {c}) a) =
      finiteSexticRow P hgood j a := by
  simp only [principalSexticRow, finiteSexticQuotientRow,
    Ideal.quotEquivOfEq_mk, IdealGaussCRT.quotientProdEquivPi_mk, finiteSexticRow]

end

theorem canonical_principal_gauss_transform
    [Fintype (O ⧸ ∏ i, P i)] [∀ i, Fintype (O ⧸ P i)]
    (hgood : ∀ i, lambda ∉ P i)
    (hchar : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (j) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6)
    (c) (hc : Ideal.span {c} = ∏ i, P i)
    [Fintype (O ⧸ Ideal.span {c})]
    (ψ : AddChar (O ⧸ Ideal.span {c}) ℂ) (h : O ⧸ Ideal.span {c}) :
    ∑ r : O ⧸ Ideal.span {c}, principalSexticRow P hcop hgood j c hc r * ψ (h * r) =
      star (principalSexticRow P hcop hgood j c hc h) *
        ∑ r : O ⧸ Ideal.span {c}, principalSexticRow P hcop hgood j c hc r * ψ r := by
  let e := Ideal.quotEquivOfEq hc
  let row := finiteSexticQuotientRow P hcop hgood j
  let φ : AddChar (O ⧸ ∏ i, P i) ℂ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  change ∑ r : O ⧸ Ideal.span {c}, row _ * ψ _ =
    star (row _) * ∑ r : O ⧸ Ideal.span {c}, row _ * ψ r
  rw [show ∑ r : O ⧸ Ideal.span {c}, row (e r) * ψ (h * r) = ∑ x : O ⧸ ∏ i, P i, row x * φ (e h * x) by
      rw [← Equiv.sum_comp e.toEquiv (fun x => row x * φ (e h * x))]
      apply Finset.sum_congr rfl
      intro r _
      change row (e r) * ψ (h * r) = row (e r) * ψ _
      simp, show ∑ r : O ⧸ Ideal.span {c}, row (e r) * ψ r = ∑ x : O ⧸ ∏ i, P i, row x * φ x by
      rw [← Equiv.sum_comp e.toEquiv (fun x => row x * φ x)]
      apply Finset.sum_congr rfl
      intro r _
      change row _ * ψ r = row _ * ψ _
      simp]
  rw [canonical_finite_prime_gauss_transform_scalar P hcop hgood hchar j hj0 hj6 φ,
    finiteSexticQuotientRow_inv_eq_star]

section
variable (hgood : ∀ i, lambda ∉ P i)

theorem canonical_radial_poisson
    (hchar : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (j) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6)
    (W : 𝓢(ℝ, ℂ)) (scale) (hscale : 0 < scale) :
    let c := finitePrimeModulus P
    let hc0 := finitePrimeModulus_ne_zero P
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    let row := principalSexticRow P hcop hgood j c (span_finitePrimeModulus P)
    let ψ := eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc0
    ∑' z : O, finiteSexticRow P hgood j z * W (‖eisEmbedding z‖ ^ 2 / scale) =
      (scale / ‖eisEmbedding c‖ ^ 2 : ℝ) • ∑' h : O,
        star (finiteSexticRow P hgood j h) * (∑ r, row r * ψ r) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  classical
  let c := finitePrimeModulus P
  have hc0 : c ≠ 0 := finitePrimeModulus_ne_zero P
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq (span_finitePrimeModulus P)
  let : Fintype (O ⧸ ∏ i, P i) := Fintype.ofEquiv (O ⧸ Ideal.span {c}) e.toEquiv
  let (i : ι) : Fintype (O ⧸ P i) := Fintype.ofFinite _
  let row := principalSexticRow P hcop hgood j c (span_finitePrimeModulus P)
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc0
  have ht (h : O) :
      ∑ r : O ⧸ Ideal.span {c}, row r * ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r) =
        star (finiteSexticRow P hgood j h) * ∑ r, row r * ψ r := by
    rw [canonical_principal_gauss_transform P hcop hgood hchar j hj0 hj6 c
      (span_finitePrimeModulus P) ψ, principalSexticRow_mk]
  have hp := actual_radial_paper_poisson_trace W scale hscale c hc0 row
  change ∑' z : O, row (Ideal.Quotient.mk (Ideal.span {c}) z) *
    W (‖eisEmbedding z‖ ^ 2 / scale) =
      (scale / ‖eisEmbedding c‖ ^ 2 : ℝ) • ∑' h : O,
        (∑ r : O ⧸ Ideal.span {c}, row r *
          ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r)) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) at hp
  simp_rw [ht] at hp
  simpa only [row, principalSexticRow_mk] using hp

section
variable (j : ι → ℕ)

def canonicalGaussSum : ℂ := by
  let c := finitePrimeModulus P
  have hc0 : c ≠ 0 := finitePrimeModulus_ne_zero P
  letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
  letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let row := principalSexticRow P hcop hgood j c (span_finitePrimeModulus P)
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc0
  exact ∑ r, row r * ψ r

def canonicalNormalizedGauss  :=
  canonicalGaussSum P hcop hgood j / ‖eisEmbedding (finitePrimeModulus P)‖

end

theorem canonical_radial_poisson_normalized
    (hchar : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (j) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6)
    (W : 𝓢(ℝ, ℂ)) (scale) (hscale : 0 < scale) :
    let c := finitePrimeModulus P
    ∑' z : O, finiteSexticRow P hgood j z * W (‖eisEmbedding z‖ ^ 2 / scale) =
      scale * canonicalNormalizedGauss P hcop hgood j / ‖eisEmbedding c‖ *
        ∑' h : O, star (finiteSexticRow P hgood j h) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  classical
  let c := finitePrimeModulus P
  let G := canonicalGaussSum P hcop hgood j
  let F : O → ℂ := fun h => star (finiteSexticRow P hgood j h) *
    paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2)
  have hp := canonical_radial_poisson P hcop hgood hchar j hj0 hj6 W scale hscale
  change ∑' z : O, finiteSexticRow P hgood j z * W _ =
    (scale / ‖eisEmbedding c‖ ^ 2) • ∑' h : O,
      star (finiteSexticRow P hgood j h) * G *
        paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) at hp
  rw [show ∑' h : O, star (finiteSexticRow P hgood j h) * G * paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) = G * ∑' h : O, F h by
      rw [← tsum_mul_left]
      grind] at hp
  rw [hp]
  change (scale / ‖eisEmbedding c‖ ^ 2 : ℝ) * (G * ∑' h : O, F h) =
    scale * (G / ‖eisEmbedding c‖) / ‖eisEmbedding c‖ *
      ∑' h : O, F h
  have hn : (‖eisEmbedding c‖ : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
      (eisEmbedding_ne_zero (finitePrimeModulus_ne_zero P)))
  push_cast
  field_simp

end

end

theorem finiteSexticRow_eq_zero_iff
    (hgood : ∀ i, lambda ∉ P i) (j) (a) :
    finiteSexticRow P hgood j a = 0 ↔ ∃ i, a ∈ P i := by
  classical
  let (i : ι) : Field (O ⧸ P i) := Ideal.Quotient.field (P i)
  simp only [finiteSexticRow, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    MulChar.apply_eq_zero_iff, isUnit_iff_ne_zero, not_not, Ideal.Quotient.eq_zero_iff_mem]

end

end

theorem finiteSexticRow_zero [Nonempty ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i) (j) :
    finiteSexticRow P hgood j 0 = 0 := by
  rw [finiteSexticRow_eq_zero_iff]
  simp
