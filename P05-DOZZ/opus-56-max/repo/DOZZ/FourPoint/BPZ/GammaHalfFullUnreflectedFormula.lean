module

public import DOZZ.FourPoint.BPZ.WirtingerMoment
public import DOZZ.FourPoint.Fusion.RootOnlyConvergence
public import DOZZ.Statements.FourPoint.DualCrossingL
import DOZZ.FourPoint.Reflected.FreezingInput
import DOZZ.FourPoint.BPZ.SoftLimitC
public import DOZZ.FourPoint.Fusion.OneRootedTaylor
public import DOZZ.FourPoint.BPZ.FourPointWardExt
public import DOZZ.FourPoint.BPZ.MomentLimitA
public import DOZZ.FourPoint.BPZ.MomentLimitB
public import DOZZ.FourPoint.BPZ.WardDefs
public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.BPZ.SoftLimitB
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.PrefactoredAnnularRemainder
import DOZZ.GMC.SharpMoments.CutoffConvergence
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.FourPoint.BPZ.UnreflectedB
public import DOZZ.FourPoint.BPZ.BPZAssemblyA
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.BPZ.RootedRemainder
public import DOZZ.FourPoint.GammaHalfTwoRootedTaylorIsLittleO
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.FourPoint.BPZ.MomentReg
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.FourPoint.Diagonal.Assembly

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal ComplexConjugate

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- The complex conjugate of an integrable function is integrable. -/
theorem bpzRH_integrable_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : Integrable (fun x => conj (f x)) μ :=
  hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (by simp)

/-- Linearity of the expectation for the six-term combination: `c₁ g₁ + c₂ g₂ + conj (c₁ g₁) +
c₄ g₄ + c₅ g₅ + conj (c₄ g₄)` for integrable `g₁, g₂, g₄, g₅`. -/
theorem bpzRH_integral_six {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g1 g2 g4 g5 : Ω → ℂ}
    (h1 : Integrable g1 P) (h2 : Integrable g2 P) (h4 : Integrable g4 P) (h5 : Integrable g5 P)
    (c1 c2 c4 c5 : ℂ) :
    ∫ ω,  c1 * g1 ω + c2 * g2 ω + star (c1 * g1 ω) + c4 * g4 ω + c5 * g5 ω +
        star (c4 * g4 ω)  ∂P =
      c1 * ∫ ω, g1 ω ∂P + c2 * ∫ ω, g2 ω ∂P + star (c1 * ∫ ω, g1 ω ∂P) +
        c4 * ∫ ω, g4 ω ∂P + c5 * ∫ ω, g5 ω ∂P + star (c4 * ∫ ω, g4 ω ∂P) := by
  have i1 := h1.const_mul c1
  have i2 := h2.const_mul c2
  have i4 := h4.const_mul c4
  have i5 := h5.const_mul c5
  have j1 : Integrable (fun ω => star (c1 * _)) P := bpzRH_integrable_conj i1
  have j4 : Integrable (fun ω => star (c4 * _)) P := bpzRH_integrable_conj i4
  have s2 : Integrable (fun ω => c1 * _ + c2 * _) P := i1.add i2
  have s3 : Integrable (fun ω => _ + star (c1 * _)) P := s2.add j1
  have s4 : Integrable (fun ω => _ + c4 * _) P :=
    s3.add i4
  have s5 : Integrable (fun ω => _ +
      c5 * _) P := s4.add i5
  rw [integral_add s5 j4, integral_add s4 i5, integral_add s3 i4, integral_add s2 j1,
    integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have e1 : ∫ ω, star (c1 * g1 ω) ∂P = star (c1 * ∫ ω, g1 ω ∂P) := by
    rw [← integral_const_mul]
    exact integral_conj
  have e4 : ∫ ω, star (c4 * g4 ω) ∂P = star (c4 * ∫ ω, g4 ω ∂P) := by
    rw [← integral_const_mul]
    exact integral_conj
  grind

section Pathwise

variable {a : ℝ} {w k : ℂ → ℝ} {m : Measure ℂ} {z : ℂ}

/-- `k / (x - z)` is integrable. -/
theorem bpzRH_integrable_div1 (H : BPZWMData a w k m z) :
    Integrable (fun x =>  k x  / (x - z)) m := by
  have h : Integrable (fun x => (Complex.normSq (x - z) ^ a * w x : ℝ) / (z - x)) m := by
      refine Integrable.mono' (bpzWM_integrable_w1 H) ?_ ?_
      · simpa using (bpz_measurable_div_root_pow a H.hw z 1).aestronglyMeasurable
      · filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
        have h := bpz_norm_div_root_pow a 1 (H.hw0 x) hx
        grind
  simp only [bpzWM_normSq_eq H] at h
  refine h.neg.congr (Eventually.of_forall fun x => ?_)
  simp
  grind

/-- `k / (x - z)^2` is integrable. -/
theorem bpzRH_integrable_div2 (H : BPZWMData a w k m z) :
    Integrable (fun x =>  k x  / (x - z) ^ 2) m := by
  have h : Integrable (fun x => ((Complex.normSq (x - z) ^ a * w x : ℝ) : ℂ) / (z - x) ^ 2) m := by
      refine Integrable.mono' (bpzWM_integrable_w2 H) (bpz_measurable_div_root_pow a H.hw ..).aestronglyMeasurable ?_
      · filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
        have h := bpz_norm_div_root_pow a 2 (H.hw0 x) hx
        linarith
  simp only [bpzWM_normSq_eq H] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  ring

/-- `k / conj (x - z)^2` is integrable. -/
theorem bpzRH_integrable_div2_conj (H : BPZWMData a w k m z) :
    Integrable (fun x =>  k x  / conj (x - z) ^ 2) m :=
  (bpzRH_integrable_conj (bpzRH_integrable_div2 H)).congr (by simp)

/-- The modulus of the mixed kernel `k / |x - z|²` is that of `k / (x - z)^2`. -/
theorem bpzRH_norm_mixed (x z : ℂ) (k : ℝ) :
    ‖k / ((‖x - z‖ ^ 2 : ℝ) : ℂ)‖ = ‖k / (x - z) ^ 2‖ := by
  simp

/-- `k / conj (x - z)` integrates to the conjugate of `∫ k / (x - z)`. -/
theorem bpzRH_integral_div1_conj (k : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ∫ x,  k x  / conj (x - z) ∂m = conj (∫ x,  k x  / (x - z) ∂m) := by
  rw [← integral_conj]
  simp

/-- `k / conj (x - z)^2` integrates to the conjugate of `∫ k / (x - z)^2`. -/
theorem bpzRH_integral_div2_conj (k : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ∫ x,  k x  / conj (x - z) ^ 2 ∂m =
      conj (∫ x,  k x  / (x - z) ^ 2 ∂m) := by
  rw [← integral_conj]
  simp

/-- The second moment field in the direction `(1, 1)`. -/
theorem bpzRH_momField2_apply (a s : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    bpzMomField2 a s 0 w w m z 1 1 =
      s * (s + 1) * bpzSoftMassReal a 0 w m z ^ (-s - 2) *
          (bpzSoftMassDeriv a 0 w m z 1 * bpzSoftMassDeriv a 0 w m z 1) +
        -s * bpzSoftMassReal a 0 w m z ^ (-s - 1) * bpzSoftMassDeriv2 a 0 w m z 1 1 := by
  rfl

/-- **The pathwise six-term identity.** For `ε = 0` and a measure without atom at the root, the
`(1, 1)` entry of the second moment field is the six-term expression in the meromorphic
integrals `Z = ∫ k/(x - z)`, `A = ∫ k/(x - z)²`, `B = ∫ k/|x - z|²` and the mass `I = ∫ k`. -/
theorem bpzRH_momField2_six (H : BPZWMData a w k m z) (s : ℝ) :
     bpzMomField2 a s 0 w w m z 1 1  =
      (-s * a * (a - 1) : ℝ) * (((∫ x, k x ∂m) ^ (-s - 1) : ℝ) *
          ∫ x,  k x  / (x - z) ^ 2 ∂m) +
      (-2 * s * a ^ 2 : ℝ) * (((∫ x, k x ∂m) ^ (-s - 1) : ℝ) *
          ∫ x,  k x  / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m) +
      star ((-s * a * (a - 1) : ℝ) * (((∫ x, k x ∂m) ^ (-s - 1) : ℝ) *
          ∫ x,  k x  / (x - z) ^ 2 ∂m)) +
      (s * (s + 1) * a ^ 2 : ℝ) * (((∫ x, k x ∂m) ^ (-s - 2) : ℝ) *
          (∫ x,  k x  / (x - z) ∂m) ^ 2) +
      (2 * s * (s + 1) * a ^ 2 : ℝ) * (((∫ x, k x ∂m) ^ (-s - 2) : ℝ) *
          (∫ x,  k x  / (x - z) ∂m) * conj (∫ x,  k x  / (x - z) ∂m)) +
      star ((s * (s + 1) * a ^ 2 : ℝ) * (((∫ x, k x ∂m) ^ (-s - 2) : ℝ) *
          (∫ x,  k x  / (x - z) ∂m) ^ 2)) := by
  rw [bpzRH_momField2_apply, bpzWM_softMassReal_eq H]
  have hD : (bpzSoftMassDeriv a 0 w m z 1 : ℝ) = -a * ( ∫ x, (k x : ℝ) / (x - z) ∂m  + conj (∫ x, (k x : ℝ) / (x - z) ∂m)) := by
      rw [show ∀ (h : ℂ), bpzSoftMassDeriv a 0 w m z h = ∫ x, w x * bpzSoftDeriv a 0 x z h ∂m by
          intro h
          unfold bpzSoftMassDeriv
          rw [ContinuousLinearMap.integral_apply (bpz_integrable_softDeriv_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w1 H)) h]
          rfl, ← integral_complex_ofReal, ← bpzRH_integral_div1_conj,
        ← integral_add (bpzRH_integrable_div1 H) ((bpzRH_integrable_conj (bpzRH_integrable_div1 H)).congr (by simp)),
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
      rw [show ( w x  * bpzSoftDeriv a 0 x z 1 : ℝ) = -a * ((Complex.normSq (x - z) ^ a *  w x  : ℝ) / (x - z) + (Complex.normSq (x - z) ^ a *  w x  : ℝ) / conj (x - z)) by
          have hv : x - z ≠ 0 := sub_ne_zero.mpr hx
          rw [bpzSoftDeriv_apply]
          simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          rw [Real.rpow_sub_one (Complex.normSq_pos.mpr hv).ne']
          generalize x - z = v at *
          have hc : conj v ≠ 0 := (map_ne_zero _).mpr hv
          have hNc : _ = v * _ := (Complex.mul_conj _).symm
          have hre : v.re = (v + _) / 2 := Complex.re_eq_add_conj _
          push_cast
          grind, bpzWM_normSq_eq H x]
  have hD2 : (bpzSoftMassDeriv2 a 0 w m z 1 1 : ℝ) = (a * (a - 1) : ℝ) * ( ∫ x, (k x : ℝ) / (x - z) ^ 2 ∂m  + conj (∫ x, (k x : ℝ) / (x - z) ^ 2 ∂m)) + (2 * a ^ 2 : ℝ) * ∫ x, (k x : ℝ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m := by
      rw [show ∀ (h l : ℂ), bpzSoftMassDeriv2 a 0 w m z h l = ∫ x, w x * bpzSoftDeriv2 a 0 x z h l ∂m by
          intro h l
          have hI := bpz_integrable_softDeriv2_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w2 H)
          unfold bpzSoftMassDeriv2
          rw [ContinuousLinearMap.integral_apply hI h,
            ContinuousLinearMap.integral_apply (hI.apply_continuousLinearMap h) l]
          rfl, ← integral_complex_ofReal, ← bpzRH_integral_div2_conj,
        ← integral_add (bpzRH_integrable_div2 H) (bpzRH_integrable_div2_conj H),
        ← integral_const_mul, ← integral_const_mul, ← integral_add]
      · refine integral_congr_ae ?_
        filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
        rw [show (( w x  * bpzSoftDeriv2 a 0 x z 1 1 : ℝ) : ℂ) = ((a * (a - 1) : ℝ) : ℂ) * (((Complex.normSq (x - z) ^ a *  w x  : ℝ) : ℂ) / (x - z) ^ 2 + ((Complex.normSq (x - z) ^ a *  w x  : ℝ) : ℂ) / conj (x - z) ^ 2) + ((2 * a ^ 2 : ℝ) : ℂ) * (((Complex.normSq (x - z) ^ a *  w x  : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ)) by
            have hv : x - z ≠ 0 := sub_ne_zero.mpr hx
            have hN : 0 < Complex.normSq _ := Complex.normSq_pos.mpr hv
            rw [bpzSoftDeriv2_apply]
            simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            rw [Real.rpow_sub_one hN.ne', Real.rpow_sub hN, Real.rpow_two, ← Complex.normSq_eq_norm_sq]
            generalize x - z = v at *
            have hc : conj v ≠ 0 := (map_ne_zero _).mpr hv
            have hNc : _ = v * _ := (Complex.mul_conj _).symm
            have hre : _ = (v + _) / 2 := Complex.re_eq_add_conj _
            push_cast
            grind, bpzWM_normSq_eq H x]
      · exact ((bpzRH_integrable_div2 H).add (bpzRH_integrable_div2_conj H)).const_mul _
      · exact ((bpzRH_integrable_div2 H).mono ((Complex.measurable_ofReal.comp (bpzWM_measurable_k H)).div
                                           (by fun_prop)).aestronglyMeasurable (by simp)).const_mul _
  generalize  ∫ x,  k x  / (x - z) ∂m  = Z at hD ⊢
  generalize  ∫ x,  k x  / (x - z) ^ 2 ∂m  = A at hD2 ⊢
  generalize  (∫ x, k x ∂m) ^ (-s - 1)  = I1
  generalize  (∫ x, k x ∂m) ^ (-s - 2)  = I2
  generalize bpzSoftMassDeriv a 0 w m z 1 = D at *
  generalize bpzSoftMassDeriv2 a 0 w m z 1 1 = D2 at *
  simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]
  push_cast at hD hD2 ⊢
  grind

/-- `|∫ k / |x - z|²| ≤ ∫ w |x - z|^{2a-2}`. -/
theorem bpzRH_norm_Jmixed_le (H : BPZWMData a w k m z) :
    ‖∫ x, ((k x : ℝ) : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂m‖ ≤
      ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := by
  refine norm_integral_le_of_norm_le (bpzWM_integrable_w2 H) ?_
  filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
  have h := bpz_norm_div_root_pow a 2 (H.hw0 x) hx
  grind [bpzWM_normSq_eq, bpzRH_norm_mixed]

end Pathwise

section Kernel

variable {γ α₁ α₂ α₃ : ℝ}

/-- Integrals against `gammaHalfKernel` are integrals against the degenerate weight, for a
measure without atoms at `0` and `1`. -/
theorem bpzRH_integral_kernel_eq {μ : Measure ℂ} (h0 : μ {0} = 0) (h1 : μ {1} = 0) (u : ℂ)
    (d : ℂ → ℂ) :
    ∫ x,  gammaHalfKernel γ α₁ α₂ α₃ u x  / d x ∂μ =
      ∫ x,  bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x  / d x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [bpz_ae_ne_of_atom h0, bpz_ae_ne_of_atom h1]
    with x hx0 hx1
  rw [show bpzSoftWeight .. = gammaHalfKernel γ α₁ α₂ .. by
      rw [bpzSoftWeight_zero]
      unfold bpzBaseWeight gammaHalfKernel
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), show γ * (γ / 2) = γ ^ 2 / 2 by ring]
      ring]

/-- The real powers of the Coulomb mass, for a measure without atoms at `u, 0, 1`. -/
theorem bpzRH_coulombMass_rpow_toReal {μ : Measure ℂ} {u : ℂ} (hu : μ {u} = 0) (h0 : μ {0} = 0)
    (h1 : μ {1} = 0) (r : ℝ) :
    ( coulombMass γ μ ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃  ^ r).toReal =
      (∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂μ) ^ r := by
  rw [← ENNReal.toReal_rpow, show (coulombMass γ μ ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃).toReal = ∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂μ by
      have h := coulombMass_eq_lintegral_bpzSoftWeight (γ := γ) (χ := γ / 2) (α₁ := α₁)
        (α₂ := α₂) (α₃ := α₃) μ u hu h0 h1
      rw [← neg_div] at h
      rw [h, ← bpzSoftI_eq_integral, bpzSoftI_eq_toReal]
      rfl]

/-- The root kernel integral `gammaHalfRootKernelZ` is `∫ k/(x - u)` for a measure without atoms
at `0` and `1`. -/
theorem bpzRH_Z_eq {Ω : Type*} {M : Ω → Measure ℂ} {ω : Ω} {u : ℂ} (h0 : M ω {0} = 0)
    (h1 : M ω {1} = 0) :
    gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u =
      ∫ x,  bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x  / (x - u) ∂M ω :=
  bpzRH_integral_kernel_eq h0 h1 u _

end Kernel

/-- The conjugate-root kernel integral is the conjugate of the root kernel integral. -/
theorem bpzRH_bar_eq_conj {Ω : Type*} (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) :
    gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω z = conj (gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω z) := by
  unfold gammaHalfRootKernelBar gammaHalfRootKernelZ
  rw [← integral_conj]
  simp

section Integrability

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- `∫ k/(z - x) = -∫ k/(x - z)`. -/
theorem bpzRH_integral_div_neg (k : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ∫ x,  k x  / (z - x) ∂m = -∫ x,  k x  / (x - z) ∂m := by
  rw [← integral_neg]
  grind

/-- `I^{-s-2} (∫ k/(x - z))²` is integrable. -/
theorem bpzRH_integrable_T2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) *
        (∫ x,  bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x  / (x - z) ∂M ω) ^ 2) P := by
  refine (bpzWM_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1).congr
    (Eventually.of_forall fun ω => ?_)
  simp [bpzRH_integral_div_neg]

end Integrability

/-- **The `(1, 1)` entry of the expected second moment field.** For the degenerate charge
`χ = γ/2` (so `a = γ²/4`) the `(1, 1)` entry of the expectation of the second moment field
`s(s+1) I^{-s-2} DI ⊗ DI - s I^{-s-1} D²I` of the softened mass at `ε = 0` is the six-term
combination of the fusion spatial expectations `fusionPureSpatial`, `fusionMixedSpatial`
(over the whole plane), the second-order moments of the root kernels `Z = gammaHalfRootKernelZ`,
`Z̄ = gammaHalfRootKernelBar`, and their conjugates. -/
theorem bpz_momField2_one_one_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMm : Measurable M) (α₁ α₂ α₃ : ℝ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {p : ℝ} (hp : 0 ≤ p) {u : ℂ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
     (∫ ω, bpzMomField2 (γ * (γ / 2) / 2) p 0 (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃)
        (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) u ∂P) 1 1  =
      (-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) *
          fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ u +
        (-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) * fusionMixedSpatial P M γ α₁ α₂ α₃ p Set.univ u +
        star ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) *
          fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ u) +
        (p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
           ∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P  +
        (2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
           ∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
              gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u ∂P  +
        star ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) *
           ∫ ω, (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P ) := by
  have hχ : 0 < γ / 2 := by positivity
  have ha1 : γ * (γ / 2) / 2 ≤ 1 := by
    nlinarith
  have hnoat := gmc_noAtoms_ae hX hγ hγ2 hM hMm
  have hint := (bpz_wirt2L_momField2_zero P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0
    hu1).1
  rw [show ((∫ ω, bpzMomField2 (γ * (γ / 2) / 2) p 0 (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃)
       (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) u ∂P) 1 1) =
      ∫ ω, bpzMomField2 (γ * (γ / 2) / 2) p 0 (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃)
        (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) u 1 1 ∂P by
      rw [ContinuousLinearMap.integral_apply hint 1,
        ContinuousLinearMap.integral_apply (hint.apply_continuousLinearMap 1) 1], ← integral_complex_ofReal]
  have e1 : ∀ ω, (∀ x, M ω {x} = 0) →
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
        (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x) / (x - u) ^ 2 ∂M ω) =
      ((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 1) : ℝ) *
        ∫ x, (bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) / (x - u) ^ 2 ∂M ω := by
    intro ω hω
    rw [bpzRH_coulombMass_rpow_toReal (hω u) (hω 0) (hω 1), Measure.restrict_univ,
      bpzRH_integral_kernel_eq (hω 0) (hω 1) u fun x => (x - u) ^ 2]
  have e2 : ∀ ω, (∀ x, M ω {x} = 0) →
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
        (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x : ℂ) / (‖x - u‖ ^ 2 : ℝ) ∂M ω) =
      (((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 1) : ℝ) : ℂ) *
        ∫ x, ((bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) : ℂ) / ((‖x - u‖ ^ 2 : ℝ) : ℂ) ∂M ω := by
    intro ω hω
    rw [bpzRH_coulombMass_rpow_toReal (hω u) (hω 0) (hω 1), Measure.restrict_univ,
      bpzRH_integral_kernel_eq (hω 0) (hω 1) u fun x => ((‖x - u‖ ^ 2 : ℝ) : ℂ)]
  have e4 : ∀ ω, (∀ x, M ω {x} = 0) →
      (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
         (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 =
      ((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 2) : ℝ) *
        (∫ x, (bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) / (x - u) ∂M ω) ^ 2 := by
    intro ω hω
    rw [bpzRH_Z_eq (hω 0) (hω 1)]
    exact congrArg (fun r : ℝ => (r : ℂ) * _)
      (bpzRH_coulombMass_rpow_toReal (hω u) (hω 0) (hω 1) (-p - 2))
  have e5 : ∀ ω, (∀ x, M ω {x} = 0) →
      (ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
         (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
        gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u =
      ((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 2) : ℝ) *
        (∫ x, ((bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) : ℂ) / (x - u) ∂M ω) *
        conj (∫ x, ((bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) : ℂ) / (x - u) ∂M ω) := by
    intro ω hω
    rw [bpzRH_bar_eq_conj, bpzRH_Z_eq (hω 0) (hω 1)]
    exact congrArg (fun r : ℝ => (r : ℂ) * _ * _)
      (bpzRH_coulombMass_rpow_toReal (hω u) (hω 0) (hω 1) (-p - 2))
  have hae : ∀ᵐ ω ∂P, (bpzMomField2 (γ * (γ / 2) / 2) p 0
       (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) u 1 1 :
       ℝ) =
      (-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) *
          ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
            (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x) / (x - u) ^ 2 ∂M ω)) +
        (-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) *
          ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal *
            (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x : ℂ) / (‖x - u‖ ^ 2 : ℝ) ∂M ω)) +
        star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
          (((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
            (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x : ℂ) / (x - u) ^ 2 ∂M ω))) +
        ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          (((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2) +
        ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          (((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
              gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u) +
        star (((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          (((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2)) := by
    filter_upwards [hnoat, (bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hu0 hu1)] with ω hω ⟨H, hI⟩
    rw [bpzRH_momField2_six H p, e1 ω hω, e2 ω hω, e4 ω hω, e5 ω hω, show γ ^ 2 / 4 = γ * (γ / 2) / 2 by ring]
  unfold fusionPureSpatial fusionMixedSpatial
  rw [integral_congr_ae hae]
  exact bpzRH_integral_six ((show Integrable (fun ω => (((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 1) : ℝ) : ℂ) * ∫ x, ((bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) : ℂ) / (x - u) ^ 2 ∂M ω) P by
      refine (bpzWM_integrable_T1 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).congr
        (Eventually.of_forall fun ω => ?_)
      ring_nf).congr (hnoat.mono fun ω hω => (e1 ω hω).symm)) ((show Integrable (fun ω => (((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 1) : ℝ) : ℂ) * ∫ x, ((bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) : ℂ) / ((‖x - u‖ ^ 2 : ℝ) : ℂ) ∂M ω) P by
      have hkm := measurable_bpzSoftWeight (γ := γ) (χ := (γ / 2)) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 u
      refine Integrable.mono' (bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
                    hMm hχ hα₁ hα₂ hα₃ (q := p + 1) (by linarith) hu0 hu1) ((Complex.measurable_ofReal.comp (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul
                                                                       ((bpz_stronglyMeasurable_integral_measure
    
                                                                          ((Complex.measurable_ofReal.comp hkm).div (Complex.measurable_ofReal.comp
                                                                            ((measurable_id.sub_const u).norm.pow_const 2))).stronglyMeasurable).measurable.comp hMm)).aestronglyMeasurable ?_
      · filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hu0 hu1]
          with ω ⟨H, hI⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hI.le _),
          show -(p + 1) = -p - 1 by ring]
        exact mul_le_mul_of_nonneg_left ((bpzRH_norm_Jmixed_le H).trans (bpzWM_n2_le H))
          (Real.rpow_nonneg hI.le _)).congr (hnoat.mono fun ω hω => (e2 ω hω).symm)) ((bpzRH_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).congr (hnoat.mono fun ω hω => (e4 ω hω).symm)) ((show Integrable (fun ω => (((∫ x, bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x ∂M ω) ^ (-p - 2) : ℝ) : ℂ) * (∫ x, ((bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) : ℂ) / (x - u) ∂M ω) * conj (∫ x, ((bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u x : ℝ) : ℂ) / (x - u) ∂M ω)) P by
      have hkm := measurable_bpzSoftWeight (γ := γ) (χ := (γ / 2)) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 u
      have hZ := (bpz_stronglyMeasurable_integral_measure 
                   ((Complex.measurable_ofReal.comp hkm).div
                     (measurable_id.sub_const u)).stronglyMeasurable).measurable.comp hMm
      refine (bpzRH_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).norm.mono' (((Complex.measurable_ofReal.comp (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul hZ).mul
                                                                                               (Complex.continuous_conj.measurable.comp hZ)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      grind [norm_mul, RCLike.norm_conj, norm_pow]).congr (hnoat.mono fun ω hω => (e5 ω hω).symm)) _ _ _ _

end DOZZ.Proofs

end

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {X : Ω → Distr} {f : ℝ → ℝ}
  (hf : Continuous f) {μ a : ℝ} (α₂ α₃ : ℝ) (hμ : 0 < μ) (hX : IsEquatorGFF P X) {γ₀ : ℝ}

/-- A vanishing charge at the first of three finite roots does not change the Coulomb mass: its
weight is `x ^ 0 = 1`. -/
theorem bpzSG_coulombMass_zero_first (m : Measure ℂ) (z : ℂ) (b c : ℝ) :
    coulombMass γ m ![0, a, b] ![z, 0, 1] c = coulombMass γ m ![a, b] ![0, 1] c := by
  refine lintegral_congr fun x => ?_
  simp [Fin.prod_univ_three]

/-- The four-point Seiberg exponent with a vanishing first charge is the three-point one. -/
theorem bpzSG_nPointSExp_zero_first (b c : ℝ) :
    nPointSExp γ ![0, a, b, c] = sExp γ a b c := by
  simp [nPointSExp, sExp, Fin.sum_univ_four]

include hf

/-- The Seiberg exponent is continuous in `γ` for a continuously varying first charge. -/
theorem bpzSG_continuousAt_sExp (hγ₀ : γ₀ ≠ 0) : ContinuousAt (fun γ => sExp γ (f γ) α₂ α₃) γ₀ := by
  fun_prop [Q, sExp]

include hμ hX

/-- Along a family of GMC measures, the structure constant with a continuously varying first
charge is continuous in `γ`. -/
theorem bpz_continuousAt_structureConstant_gamma (Mfam : ℝ → Ω → Measure ℂ) (hMfam : ∀ γ' ∈ Ioo 0 2, IsGMCOf P X γ' (Mfam γ')) (hγ₀ : γ₀ ∈ Ioo 0 2) (h1 : f γ₀ < Q γ₀) (h2 : α₂ < Q γ₀) (h3 : α₃ < Q γ₀) (hs : 0 < sExp γ₀ (f γ₀) α₂ α₃) :
    ContinuousAt (fun γ' => structureConstant P (Mfam γ') γ' μ (f γ') α₂ α₃) γ₀ := by
  obtain ⟨K₀, hK₀nhds, hK₀sub, hK₀cpt⟩ :=
    local_compact_nhds (show ∀ᶠ γ in 𝓝 γ₀, γ ∈ Ioo (0 : ℝ) 2 ∧ f γ < Q γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧ 0 < sExp γ (f γ) α₂ α₃ by
      have hQ : ContinuousAt Q γ₀ := (continuousAt_const.div continuousAt_id hγ₀.1.ne').add (continuousAt_id.div_const 2)
      filter_upwards [Ioo_mem_nhds hγ₀.1 hγ₀.2, hf.continuousAt.eventually_lt hQ h1,
        continuousAt_const.eventually_lt hQ h2, continuousAt_const.eventually_lt hQ h3,
        continuousAt_const.eventually_lt (bpzSG_continuousAt_sExp hf α₂ α₃ hγ₀.1.ne') hs] with
        γ hγ hf' h2' h3' hs'
      grind)
  let J : ℝ → ℝ × (Fin 4 → ℝ) := fun γ => (γ, ![0, f γ, α₂, α₃])
  have hJ : Continuous J := by
    fun_prop
  exact (show ContinuousAt _ γ₀ by
      have hγ₀ := hγ₀.1.ne'
      have hsc := bpzSG_continuousAt_sExp hf α₂ α₃ hγ₀
      have hpow  :=
        ContinuousAt.rpow continuousAt_const hsc.neg (Or.inl hμ.ne')
      have hG  :=
        (Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds hs)).continuousAt
      fun_prop).mul (by
      refine (((fourPointMoment_jointly_continuous_parameters 2 hX Mfam (by simp) (hK₀cpt.image hJ) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨hγ', hf', h2', h3', hs'⟩ := hK₀sub hγ
      exact ⟨hγ'.1, hγ'.2, by
          have hγ := hγ'.1
          have hQ : 0 < Q  (J γ).1  := by
            unfold Q
            positivity
          have hlt i :  ![0,  f γ , α₂, α₃]  i < Q  (J γ).1  := by
            fin_cases i
            · assumption
            · assumption
            · assumption
            assumption
          have hns : -nPointSExp  (J γ).1  ![0,  f γ , α₂, α₃] < 0 := by
            rw [bpzSG_nPointSExp_zero_first]
            linarith
          refine ⟨hlt, hns.trans (by positivity), fun i => hns.trans ?_⟩
          bound⟩) (by grind)).comp hJ.continuousOn (mapsTo_image ..)).continuousAt hK₀nhds).congr ?_
      filter_upwards [hK₀nhds] with γ hγ
      obtain ⟨hγ', -⟩ := hK₀sub hγ
      rw [show  ∫⁻ ω, rho γ ((Mfam γ) ω) (f γ) α₂ α₃ ^ (-sExp γ (f γ) α₂ α₃) ∂P  = ∫⁻ ω, ENNReal.rpow (coulombMass γ ((Mfam γ) ω) ![0,  f γ , α₂] ![(2 : ℂ), 0, 1] α₃) (-nPointSExp γ ![0,  f γ , α₂, α₃]) ∂P by
          refine lintegral_congr_ae ?_
          filter_upwards [gmc_rho_eq_coulombMass_ae γ hX hγ'.1 hγ'.2 (hMfam γ hγ') (f γ) α₂ α₃] with ω hω
          simp [hω, bpzSG_coulombMass_zero_first, bpzSG_nPointSExp_zero_first]]
      rfl)

end DOZZ.Proofs

section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- Structure constants only depend on the almost sure class of the measure. -/
theorem bpz_structureConstant_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : Ω → Measure ℂ} (hMN : ∀ᵐ ω ∂P, M ω = N ω) (γ μ α₁ α₂ α₃ : ℝ) :
    structureConstant P M γ μ α₁ α₂ α₃ = structureConstant P N γ μ α₁ α₂ α₃ := by
  unfold structureConstant
  have h :  ∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P  =
      ∫⁻ ω, rho γ (N ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P :=
    lintegral_congr_ae (hMN.mono fun ω h => by grind)
  grind

/-- A complex little-o at zero along the positive reals. -/
theorem bpz_littleO_along_reals {κ : ℝ} {f : ℂ → ℂ} (hf : IsComplexLittleOAtZero κ f) :
    Tendsto (fun t : ℝ => f t / (t ^ κ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hof : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (nhdsWithin (0 : ℂ) {z  | z ≠ 0}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => _) _ (𝓝 (_ : ℂ)) :=
        Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Complex.ofReal_ne_zero.mpr ht.ne'
  have h := hf.comp hof
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (Real.rpow_nonneg ht.le κ)]

/-- **The shift relation for `2 < γ² < 4`**, for a measurable GMC measure. -/
theorem bpz_shift_large_gamma_meas {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hγsq : 2 < γ ^ 2) (hμ : 0 < μ)
    (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hMm : Measurable M)
    (hdiag : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
        (‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
          gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
            ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2)) :
    gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  -- exponents
  set p : ℝ := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ with hp_def
  have hp : 0 < p := div_pos (by linarith) hγ
  set κ : ℝ := γ * (Q γ - α₁) with hκ
  have hκe : κ = 2 + γ ^ 2 / 2 - γ * α₁ := by grind
  have hκ1 : 1 < κ := by
    nlinarith
  set a' := gaussParameterA γ (γ / 2) α₁ α₂ α₃ with ha'
  set b' := gaussParameterB γ (γ / 2) α₁ α₂ α₃ with hb'
  set c' := gaussParameterC γ (γ / 2) α₁ with hc'
  set ρ := gaussCoefficientRatio a' b' c' with hρ
  set Cm := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ with hCm
  obtain ⟨hc0, hc1⟩ := bpz_gaussParameterC_half_mem _ hγ _ hαlo hαhi
  have h2c  := bpz_gaussParameterC_half γ α₁
  set φ : ℝ → ℝ := fun u => Complex.normSq (H a' b' c' u) with hφ
  set ψ : ℝ → ℝ := fun u => Complex.normSq (H (a' - c' + 1) (b' - c' + 1)
    (2 - (c' : ℂ)) (u : ℂ)) with hψ
  have hcφ : ∀ n : ℕ, (c' : ℂ) ≠ -(n : ℂ) := bpz_ne_neg_nat_of_pos hc0
  have hcψ : ∀ n : ℕ, (2 - (c' : ℂ)) ≠ -(n : ℂ) := by
    have h := bpz_ne_neg_nat_of_pos (c := 2 - c') (by linarith)
    simp_all
  have hφd : ContDiffOn ℝ 2 φ (Ioo (-1) 1) := bpzHG_contDiffOn_normSq hcφ hH
  have hψd : ContDiffOn ℝ 2 ψ (Ioo (-1) 1) := bpzHG_contDiffOn_normSq hcψ hH
  have hφ0 : φ 0 = 1 := by
    simp [hφ, bpzHG_eq_one_at_zero hcφ hH]
  set K : ℝ := 2 * μ ^ (-p) / γ * Real.Gamma p with hK
  have hKpos : 0 < K := by
    positivity
  set A₀ : ℝ := Cm / K with hA₀
  -- the negative moment and its derivatives
  have hχ : (0 : ℝ) < γ / 2 := by positivity
  have hγ4 : γ ^ 2 < 4 := by
    nlinarith
  have ha1 : γ * (γ / 2) / 2 ≤ 1 := by linarith
  have hα₁Q : α₁ < Q γ := by
    linarith
  obtain ⟨hd1, hd2⟩ := bpz_hasFDerivAt_moments P X hX hγ hγ2 M hM hMm hχ ha1 hα₁Q hα₂ hα₃ hp
  set F0 : ℂ → ℝ := fun z => ∫ ω, bpzSoftMassReal (γ * (γ / 2) / 2) 0
    (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) z ^ (-p) ∂P with hF0
  set F1 : ℂ → ℂ →L[ℝ] ℝ := fun z => ∫ ω, bpzMomField1 (γ * (γ / 2) / 2) p 0
    (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) z ∂P with hF1
  set F2 : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun z => ∫ ω, bpzMomField2 (γ * (γ / 2) / 2) p 0
    (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) z ∂P with hF2
  have hreg : ∀ u : ℝ, 0 < u → u < 1 → (u : ℂ) ∈ {z  | z ≠ 0 ∧ z ≠ 1} := by
    intro u hu0 hu1
    refine ⟨Complex.ofReal_ne_zero.mpr hu0.ne', fun h => ?_⟩
    simp_all
  -- (f1) the moment is the explicit profile on `(0, 1)`
  have hf2 : ∀ u : ℝ, 0 < u → u < 1 →
      HasDerivAt (fun v : ℝ => F0 v) (F1 u 1) u ∧
        HasDerivAt (fun v : ℝ => F1 v 1) (F2 u 1 1) u := by
    intro u hu0 hu1
    have hof : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    constructor
    · exact (hd1 u (hreg u hu0 hu1)).comp_hasDerivAt u hof
    · have h := ((hd2 u (hreg u hu0 hu1)).clm_apply (hasFDerivAt_const (1 : ℂ) (u : ℂ))).comp_hasDerivAt u hof
      simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h
      exact h
  -- (f3) the derivatives are the explicit ones
  have hf3 : ∀ u : ℝ, 0 < u → u < 1 →
      F2 u 1 1 = A₀ * (deriv (deriv φ) u + ρ * (κ * (κ - 1) * u ^ (κ - 2) * ψ u +
        2 * (κ * u ^ (κ - 1) * deriv ψ u) + u ^ κ * deriv (deriv ψ) u)) := by
    intro u hu0 hu1
    exact ((hf2 u hu0 hu1).2.congr_of_eventuallyEq (show (fun v : ℝ => F1 v 1) =ᶠ[𝓝 u]
        fun v => A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)) by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv using (show ∀ v : ℝ, 0 < v → v < 1 → F1 v 1 =
          A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)) by
            intro v hv0 hv1
            exact ((hf2 v hv0 hv1).1.congr_of_eventuallyEq (show (fun v : ℝ => F0 v) =ᶠ[𝓝 v] fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v)) by
                filter_upwards [Ioo_mem_nhds hv0 hv1] with w hw using (show ∀ u : ℝ, 0 < u → u < 1 → F0 u = A₀ * (φ u + ρ * (u ^ κ * ψ u)) by
                    intro u hu0 hu1
                    have hz : (u : ℂ) ∈ gaussCutPlane := by
                      tauto
                    have h1 := bpz_fourPointT_eq_moment P X hX hγ hγ2 M hM hMm hχ hα₁Q hα₂ hα₃ μ
                      (hreg u hu0 hu1).1 (hreg u hu0 hu1).2
                    rw [show fourPointSExp γ (-(γ / 2)) α₁ α₂ α₃ = p by
                        unfold fourPointSExp
                        ring] at h1
                    grind [bpzHG_norm_sq_eq_normSq, bpzHG_normSq_gaussFMinus, bpzHG_normSq_gaussFPlus]) w hw.1 hw.2).symm).unique
              (bpzEP_hasDerivAt_profile  hφd hψd A₀ ρ hv0 hv1)) v hv.1 hv.2).symm).unique
      (bpzEP_hasDerivAt_profile'  hφd hψd A₀ ρ hu0 hu1)
  -- the asymptotics of the rooted terms
  obtain ⟨r₁, hr₁, hr₁o⟩ := DOZZ.Proofs.gammaHalf_oneRooted_Taylor_asymptotic hγ hX α₁ α₂ α₃ hM hα₂ hα₃ hγ4 hαlo hγsq hαhi hs
  set A : ℝ := gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p with hA
  -- (f4)–(f6): the identity along `(0, 1/4]`, in real parts
  have hre : ∀ {f : ℂ → ℂ}, IsComplexLittleOAtZero κ f →
      Tendsto (fun t : ℝ => (f t).re / t ^ κ) (𝓝[>] 0) (𝓝 0) := by
    intro f hf
    simpa [Function.comp_def, Complex.div_ofReal_re] using ((Complex.continuous_re.tendsto 0).comp (bpz_littleO_along_reals hf))
  have hlim := tendsto_nhds_unique ((show Tendsto (fun t : ℝ => A₀ * ρ * ψ t) (𝓝[>] 0) (𝓝 (A₀ * ρ)) by
      simpa using (show Tendsto ψ (𝓝[>] 0) (𝓝 1) by
          rw [← show ψ 0 = 1 by simp [hψ, bpzHG_eq_one_at_zero hcψ hH]]
          exact ((bpzEP_continuousOn hψd).1.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds).const_mul (A₀ * ρ)).congr' (by
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
      exact (show ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      A₀ * ρ * ψ t = -(p * A) +
        ((r₁ t).re + (gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p t).re) / t ^ κ -
          A₀ * ((φ t - φ 0 - deriv φ 0 * t) / t ^ κ) by
          intro t ht0 ht
          have ht1 : t < 1 := by linarith only [ht]
          -- Taylor for the explicit profile
          have hRre := congrArg Complex.re (bpz_rootedTerms_eq_integral (g2 := fun v => A₀ * (deriv (deriv φ) v + ρ * (κ * (κ - 1) * v ^ (κ - 2) *
                                     ψ v + 2 * (κ * v ^ (κ - 1) * deriv ψ v) + v ^ κ * deriv (deriv ψ) v))) hX hγ hγ2 hM α₁ α₂ α₃ hγsq hαlo hα₂ hαhi hα₃ hp.le ht0 ht fun u hu0 hu => by
                                    grind [bpz_momField2_one_one_eq])
          rw [hr₁ (t : ℂ)] at hRre
          simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, mul_zero, sub_zero, zero_mul,
            add_zero, neg_zero, Complex.norm_real, Real.norm_of_nonneg ht0.le, ← hκ, ← hp_def]
            at hRre
          have hT' := bpz_taylor_singular (g := fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v)))
              (g' := fun v => A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)))
              (g'' := fun v => A₀ * (deriv (deriv φ) v + ρ * (κ * (κ - 1) * v ^ (κ - 2) * ψ v +
                2 * (κ * v ^ (κ - 1) * deriv ψ v) + v ^ κ * deriv (deriv ψ) v)))
              ht0 (fun u hu => bpzEP_hasDerivAt_profile (κ := κ) hφd hψd A₀ ρ hu.1 (by linarith only [hu.2, ht1]))
              (fun u hu => bpzEP_hasDerivAt_profile' (κ := κ) hφd hψd A₀ ρ hu.1 (by linarith only [hu.2, ht1]))
              (bpzEP_tendsto_profile hφd hψd A₀ ρ (by linarith only [hκ1]))
              (bpzEP_tendsto_profile' hφd hψd A₀ ρ hκ1)
              (bpzEP_integrableOn_profile'' hφd hψd A₀ ρ hκ1 ht0 ht1)
          rw [hφ0] at hT'
          grind [(Real.rpow_pos_of_pos ht0 κ).ne']) t ht.1 ht.2)) ((tendsto_const_nhds.add (by simpa [add_div] using (hre hr₁o).add (hre (DOZZ.Proofs.gammaHalf_twoRooted_Taylor_is_littleO α₁ hγ α₂ hX α₃ hγsq hM hγ2 hαlo hαhi hα₂ hα₃ hs)))).sub ((bpzEP_tendsto_taylor hφd (by nlinarith)).const_mul A₀))
  rw [add_zero, mul_zero, sub_zero] at hlim
  have hcoef := fusion_normalized_rootedCoefficient hX hγ hγ2 α₁ hM α₂ α₃ hμ hs
  have e1 : ρ * Cm = K * (A₀ * ρ) := by
    rw [hA₀]
    field_simp
  grind

end DOZZ.Proofs

end

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
  (hH : IsGaussHypergeometricFamily H) {P : Measure Ω} {γ : ℝ} {X : Ω → Distr} {M : Ω → Measure ℂ}
  {μ a α₁ : ℝ} (α₂ α₃ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) (hγ₂ : γ < 2) (hX : IsEquatorGFF P X)
  (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
  (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hM : IsGMCOf P X γ M)

include hH hγ hμ hγ₂ hX hαlo hαhi hα₂ hα₃ hs hM

/-- **The unreflected `γ/2` formula, conditional on the diagonal formula.** -/
theorem bpz_gammaHalf_full_unreflected_formula_of_diag (hdiag : ∀ M' γ' t, 0 < γ' → γ' < 2 → IsGMCOf P X γ' M' →
      γ' / 2 < t → t < 2 / γ' → α₂ < Q γ' → α₃ < Q γ' → 2 * Q γ' + γ' / 2 < t + α₂ + α₃ →
      ∀ z ∈ gaussCutPlane, fourPointT P M' γ' μ (-(γ' / 2)) t α₂ α₃ z =
        structureConstant P M' γ' μ (t - γ' / 2) α₂ α₃ *
          (‖gaussFMinus H (gaussParameterA γ' (γ' / 2) t α₂ α₃)
              (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) z‖ ^ 2 +
            gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) t α₂ α₃)
                (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) *
              ‖gaussFPlus H (gaussParameterA γ' (γ' / 2) t α₂ α₃)
                (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) z‖ ^ 2)) :
    let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
    let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
    let c := gaussParameterC γ (γ / 2) α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            ‖gaussFMinus H a b c z‖ ^ 2 +
           -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  *
            structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
              ‖gaussFPlus H a b c z‖ ^ 2 := by
  intro a b c
  exact bpz_unreflected_of_shift γ α₁ α₂ α₃ (hdiag M γ α₁ hγ hγ₂ hM hαlo hαhi hα₂ hα₃ hs) (by
      have hnc M' γ' : 0 < γ' → γ' < 2 → IsGMCOf P X γ' M' →
          γ' ^ 2 ≠ 2 → γ' / 2 < α₁ → α₁ < 2 / γ' → α₂ < Q γ' → α₃ < Q γ' →
          2 * Q γ' + γ' / 2 < α₁ + α₂ + α₃ →
          gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) α₁ α₂ α₃)
              (gaussParameterB γ' (γ' / 2) α₁ α₂ α₃) (gaussParameterC γ' (γ' / 2) α₁) *
                structureConstant P M' γ' μ (α₁ - γ' / 2) α₂ α₃ =
              -μ * (planarGaussConstant (γ' ^ 2 / 2) (γ' * α₁)).re *
                structureConstant P M' γ' μ (α₁ + γ' / 2) α₂ α₃ := by
        intro h0 h2 hM' hne hlo hhi h₂ h₃ hs'
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · grind [bpz_shift_small_gamma]
        · obtain ⟨N, hNm, hNfin, hMN⟩ := equatorGFF_GMC_measurable_version hX h0 h2 hM'
          rw [bpz_structureConstant_congr P hMN, bpz_structureConstant_congr P hMN]
          grind [bpz_shift_large_gamma_meas, bpz_isGMCOf_congr]
      by_cases hcrit : γ ^ 2 ≠ 2
      · grind
      push Not at hcrit
      -- a family of GMC measures
      let Mfam : ℝ → Ω → Measure ℂ := fun γ' =>
        if h : γ' ∈ Ioo (0 : ℝ) 2 then Classical.choose ((show ∀ γ' ∈ Ioo (0 : ℝ) 2, ∃ M' , IsGMCOf P X γ' M' by
          intro γ' hγ'
          obtain ⟨_, M', -, hM'⟩ := equatorGFF_circle_average_GMC_exists P X hX γ' hγ'.1 hγ'.2
          grind) γ' h) else M
      have hMfam : ∀ γ' ∈ Ioo (0 : ℝ) 2, IsGMCOf P X γ' (Mfam γ') := by
        grind
      have hγmem : γ ∈ Ioo _ 2 := ⟨hγ, hγ₂⟩
      have hMγ  :=
        equatorGFF_GMC_unique_ae P hX γ (hMfam γ hγmem) hM
      -- the two sides along the family
      set L : ℝ → ℝ := fun γ' => gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) α₁ α₂ α₃)
          (gaussParameterB γ' (γ' / 2) α₁ α₂ α₃) (gaussParameterC γ' (γ' / 2) α₁) *
        structureConstant P (Mfam γ') γ' μ (α₁ - γ' / 2) α₂ α₃ with hL
      set R : ℝ → ℝ := fun γ' => -μ * (planarGaussConstant (γ' ^ 2 / 2) (γ' * α₁)).re *
        structureConstant P (Mfam γ') γ' μ (α₁ + γ' / 2) α₂ α₃ with hR
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      obtain ⟨hρc, hPc⟩ := (show ContinuousAt (fun γ => gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁)) γ ∧ ContinuousAt (fun γ => (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) γ by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
            bpz_gauss_args_pos hγ hα₂ hα₃ hαlo hαhi hs
          have hQa : AnalyticAt ℝ Q γ := by
            show AnalyticAt ℝ (fun γ => 2 / γ + γ / 2) γ
            exact (analyticAt_const.div analyticAt_id hγ.ne').add (by fun_prop)
          have hC : AnalyticAt ℝ (fun γ => gaussParameterC γ (γ / 2) α₁) γ := by
            unfold gaussParameterC
            fun_prop
          refine ⟨(bpz_analyticAt_gaussCoefficientRatio (by
              unfold gaussParameterA
              fun_prop) (by
              unfold gaussParameterB
              fun_prop) hC h1 h2 h3 h4 h5 h6 h7 h8 h9
            h10).continuousAt, ?_⟩
          obtain ⟨g1, g2, g3⟩ := (show (∀ n : ℤ, γ * α₁ / 2 ≠ n) ∧ (∀ n : ℤ, -(γ ^ 2 / 2) / 2 ≠ n) ∧ ∀ n : ℤ, 2 - γ * α₁ / 2 + γ ^ 2 / 2 / 2 ≠ n by
              have hγt1 : γ * α₁ / 2 < 1 := by
                have := mul_lt_mul_of_pos_left hαhi hγ
                grind
              have hγt0 : γ ^ 2 / 4 < γ * α₁ / 2 := by
                have := mul_lt_mul_of_pos_left hαlo hγ
                nlinarith
              refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
              · have h0 : (0 : ℝ) < n := by linarith
                have h1 : (n : ℝ) < 1 := by linarith
                have : (0 : ℤ) < n := by exact_mod_cast h0
                have : n < (1 : ℤ) := by exact_mod_cast h1
                omega
              · have h0 : (-1 : ℝ) < n := by linarith
                have h1 : (n : ℝ) < 0 := by linarith
                have :  -1  < n := by exact_mod_cast h0
                have : n < (0 : ℤ) := by exact_mod_cast h1
                omega
              · have h0 : (1 : ℝ) < n := by linarith
                have h1 : (n : ℝ) < 2 := by linarith
                have : (1 : ℤ) < n := by exact_mod_cast h0
                have : n < (2 : ℤ) := by exact_mod_cast h1
                omega)
          have hPGC := bpz_analyticAt_re_planarGaussConstant (k := fun γ => γ ^ 2 / 2)
            (β := fun γ => γ * α₁) (x₀ := γ) (by fun_prop) (by fun_prop)
            (by assumption) (by assumption) (by assumption)
          exact hPGC.continuousAt)
      have hLc : ContinuousAt L γ := hρc.mul (bpz_continuousAt_structureConstant_gamma (f := fun γ' => α₁ - γ' / 2) (by fun_prop) α₂ α₃ hμ hX Mfam hMfam hγmem (by linarith) hα₂ hα₃ (by unfold sExp; apply div_pos <;> grind))
      have hRc : ContinuousAt R γ := (continuousAt_const.mul hPc).mul (bpz_continuousAt_structureConstant_gamma (f := fun γ' => α₁ + γ' / 2) (by fun_prop) α₂ α₃ hμ hX Mfam hMfam hγmem (by linarith) hα₂ hα₃ (by unfold sExp; apply div_pos <;> grind))
      -- equality off the critical point
      have hev : L =ᶠ[𝓝[≠] γ] R := by
        filter_upwards [nhdsWithin_le_nhds (show ∀ᶠ γ in 𝓝 γ, 0 < γ ∧ γ < 2 ∧ γ / 2 < α₁ ∧ α₁ < 2 / γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧ 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ by
            have hQc : ContinuousAt Q γ := by
              show ContinuousAt (fun γ => 2 / γ + γ / 2) γ
              exact (continuousAt_const.div continuousAt_id hγ.ne').add (continuousAt_id.div_const 2)
            filter_upwards [continuousAt_const.eventually_lt continuousAt_id hγ,
              continuousAt_id.eventually_lt continuousAt_const hγ₂,
              (continuousAt_id.div_const 2).eventually_lt continuousAt_const hαlo,
              continuousAt_const.eventually_lt (continuousAt_const.div continuousAt_id hγ.ne') hαhi,
              continuousAt_const.eventually_lt hQc hα₂, continuousAt_const.eventually_lt hQc hα₃,
              ((hQc.const_mul 2).add (continuousAt_id.div_const 2)).eventually_lt continuousAt_const hs]
              with γ h1 h2 h3 h4 h5 h6 h7
            tauto), self_mem_nhdsWithin] with γ' h hne
        grind
      have hLR  := tendsto_nhds_unique
        ((hLc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
        (hRc.tendsto.mono_left nhdsWithin_le_nhds)
      simp_all [bpz_structureConstant_congr P hMγ])

/-- **The unreflected `γ/2` formula** ([KRV, Theorem 9.1]). -/
theorem gammaHalf_full_unreflected_formula :
    let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
    let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
    let c := gaussParameterC γ (γ / 2) α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            ‖gaussFMinus H a b c z‖ ^ 2 +
           -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  *
            structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
              ‖gaussFPlus H a b c z‖ ^ 2 := bpz_gammaHalf_full_unreflected_formula_of_diag hH α₂ α₃ hγ hμ hγ₂ hX hαlo hαhi hα₂ hα₃ hs hM fun M' γ' t h0 h2 hM' hlo hhi h₂ h₃ hs' =>
                                          degenerateFourPoint_diagonal_classification hH h0 h2 hμ (Or.inl rfl) (by
                                              have hQ : Q γ' = 2 / γ' + γ' / 2 := rfl
                                              linarith) h₂ h₃ hs' hX hM'

end DOZZ.Proofs
