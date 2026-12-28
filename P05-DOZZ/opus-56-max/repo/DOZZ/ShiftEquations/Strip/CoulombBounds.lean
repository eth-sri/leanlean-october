module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.DiscreteSubset
import DOZZ.ShiftEquations.Shift.ShiftGluing
import DOZZ.ShiftEquations.Shift.Reflection
public import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.Complex.Basic
public import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.Statements.Complex.RealUpperTail
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DOZZ.ShiftEquations.PoleSubtracted.Masses
public import DOZZ.ShiftEquations.PoleSubtracted.MomentBounds
import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.Construction.RootedAllRootFinite
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Correlations.Residue.TailMoments
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

/-- The cut-off of `F` outside the strip `S_k`. -/
def cutoffStrip (k : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if |z.im| < k then F z else 0

variable (γ : ℝ) {F : ℂ → ℂ} {a k h r : ℝ} {N : ℕ} {w z : ℂ} (hγ : 0 < γ) {s t : ℝ}
  (α : Fin N → ℝ)

theorem cutoffStrip_of_lt (hz : |z.im| < k) :
    cutoffStrip k F z = F z := by
  simp [cutoffStrip, hz]

theorem cutoffStrip_of_not_lt (hz : ¬ |z.im| < k) :
    cutoffStrip k F z = 0 := by
  simp [cutoffStrip, hz]

theorem abs_im_add_ofReal : |(z + t).im| = |z.im| := by
  simp

/-- **Cut-off representatives.** A relation `F (z + t₁) = m z * F (z + t₂)` with real `t₁, t₂`,
holding near every point of `S_h`, holds along the codiscrete filter of `ℂ` for the cut-off of
`F` outside `S_{h/2}`. -/
theorem cutoff_relation_codiscrete {m : ℂ → ℂ} (hh : 0 < h) {t₁ t₂ : ℝ} (hrel : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w, F (z + t₁) = m z * F (z + t₂)) :
    ∀ᶠ z in codiscrete ℂ,
      cutoffStrip (h / 2) F (z + t₁) = m z * cutoffStrip (h / 2) F (z + t₂) := by
  have hzero : ∀ z : ℂ, ¬ _ < h / 2 →
      cutoffStrip _ F (z + t₁) = m z * cutoffStrip _ F (z + t₂) := fun z hz => by
    rw [cutoffStrip_of_not_lt (by rwa [abs_im_add_ofReal]),
      cutoffStrip_of_not_lt (by rwa [abs_im_add_ofReal]), mul_zero]
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
  intro x
  by_cases hx : |x.im| < h
  · filter_upwards [hrel x hx] with z hz
    by_cases hzk : |z.im| < h / 2
    · grind [cutoffStrip_of_lt, abs_im_add_ofReal]
    grind
  · have hopen : IsOpen {w : ℂ | h / 2 < |w.im|} :=
      isOpen_lt continuous_const Complex.continuous_im.abs
    have hxo : h / 2 < |x.im| := by
      linarith
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hxo)] with z hz
    grind

/-- The cut-off is meromorphic on the thinner strip. -/
theorem meromorphicOn_cutoffStrip (hF : MeromorphicOn F (horizontalStrip h)) (hk : k ≤ h) : MeromorphicOn (cutoffStrip k F) (horizontalStrip k) := by
  intro z hz
  refine (hF z (lt_of_lt_of_le hz hk)).congr ?_
  filter_upwards [nhdsWithin_le_nhds ((isOpen_horizontalStrip k).mem_nhds hz)] with w hw
  exact (cutoffStrip_of_lt hw).symm

/-- The real form of the `formulaforbarR` coefficient. -/
def rbarCoefficientReal (γ α : ℝ) : ℝ :=
  2 * Real.pi / γ * lR (γ / 2 * α - γ ^ 2 / 4 - 1) /
    (lR (1 + γ / 2 * (α - Q γ)) * lR (-(γ ^ 2) / 4) * lR (γ ^ 2 / 4))

/-- **The coefficient is real at real charges.** -/
theorem rbarCoefficient_ofReal (α : ℝ) :
    rbarCoefficient γ α =  rbarCoefficientReal γ α  := by
  unfold rbarCoefficient rbarCoefficientReal
  rw [show (γ : ℂ) / 2 * α - (γ : ℂ) ^ 2 / 4 - 1 = ((γ / 2 * α - γ ^ 2 / 4 - 1 : ℝ) : ℂ) by
      simp,
    show 1 + γ / 2 * (α -  Q γ ) = ((1 + γ / 2 * (α - Q γ) : ℝ) : ℂ) by
      simp,
    show - (γ : ℂ) ^ 2  / 4 = ((- γ ^ 2  / 4 : ℝ) : ℂ) by simp,
    show (γ : ℂ) ^ 2 / 4 = ((γ ^ 2 / 4 : ℝ) : ℂ) by simp,
    lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR]
  simp

/-- `Real.Gamma` is continuous at points off its poles. -/
theorem continuousAt_realGamma (h : ∀ m : ℕ, r ≠ -m) : ContinuousAt Real.Gamma r :=
  (Real.differentiableAt_Gamma h).continuousAt

/-- `l` is continuous on `(0, 1)`. -/
theorem continuousAt_lR (h0 : 0 < r) (h1 : r < 1) : ContinuousAt lR r := by
  have h1r : ∀ m : ℕ, 1 - r ≠ _ := real_ne_neg_nat_of_frac (k := 0) (by grind)
    (by grind)
  exact (continuousAt_realGamma (real_ne_neg_nat_of_frac (k := 0) (by grind)
      (by grind))).div ((continuousAt_realGamma h1r).comp
    (by fun_prop)) (Real.Gamma_ne_zero h1r)

/-- A complex number with real part in `(-1, 0)` is not a non-positive integer. -/
theorem ne_neg_nat_of_re_mem_neg (h1 : -1 < w.re) (h2 : w.re < 0) :
    ∀ m : ℕ, w ≠ -m := by
  aesop

/-- `Γ ∘ φ` converges where `φ` does, off the poles. -/
theorem tendsto_realGamma_comp {l : Filter ℝ} {φ : ℝ → ℝ} (hφ : Tendsto φ l (𝓝 s)) (h : ∀ m : ℕ, s ≠ -m) : Tendsto (fun ε => Real.Gamma (φ ε)) l (𝓝 (Real.Gamma s)) :=
  (continuousAt_realGamma h).tendsto.comp hφ

include hγ

/-- `(ε - γ/2) l((γ/4)(ε - γ/2)) = (4/γ) Γ(B+1)/Γ(1-B)`. -/
theorem sub_mul_lR_eq {ε : ℝ} (hε : γ / 2 < ε) :
    (ε - γ / 2) * lR (γ / 4 * (ε - γ / 2)) =
      4 / γ * (Real.Gamma (γ / 4 * (ε - γ / 2) + 1) / Real.Gamma (1 - γ / 4 * (ε - γ / 2))) := by
  rw [Real.Gamma_add_one (by positivity)]
  unfold lR
  field_simp

/-- The Gauss parameter `A` at `ε = γ/2`. -/
theorem crossA_real_at_half :
    γ ^ 2 / 4 * ((2 * a + γ / 2 - γ / 2 - 2 * Q γ) / γ) = γ / 2 * a - γ ^ 2 / 4 - 1 := by
  rw [Q]
  grind

omit hγ

/-- Real powers on a positive interval are bounded by the sum of the endpoint values. -/
theorem rpow_le_add_of_mem_Icc {L B : ℝ} (hL : 0 < L) (ht : t ∈ Icc L B) :
    t ^ s ≤ B ^ s + L ^ s := by
  have hBs  := Real.rpow_pos_of_pos (hL.trans_le (ht.1.trans ht.2)) s
  have hLs  := Real.rpow_pos_of_pos hL s
  rcases le_total 0 s with hs | hs
  · have h := Real.rpow_le_rpow (hL.le.trans ht.1) ht.2 hs
    linarith
  · have h := Real.rpow_le_rpow_of_nonpos hL ht.1 hs
    linarith

/-- `exp (a u)` on `[a₁, a₂]` is bounded by its endpoint values. -/
theorem exp_mul_le_add_of_mem_Icc {a₁ a₂ : ℝ} (ha : a ∈ Icc a₁ a₂) (u : ℝ) :
    Real.exp (a * u) ≤ Real.exp (a₁ * u) + Real.exp (a₂ * u) := by
  have h₁ : 0 < Real.exp (a₁ * u) := Real.exp_pos _
  have h₂ : 0 < Real.exp (a₂ * u) := Real.exp_pos _
  rcases le_total 0 u with hu | hu
  · have h := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha.2 hu)
    linarith
  · have h := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right ha.1 hu)
    linarith

/-- **Complex powers of two positive reals** differ by at most `‖w‖ (B - L)` times the sum of
the endpoint values of `t ^ (Re w - 1)`. -/
theorem norm_ofReal_cpow_sub_ofReal_cpow_le {L B : ℝ} (hL : 0 < L) (hLB : L ≤ B) :
    ‖(B : ℂ) ^ w - L ^ w‖ ≤ ‖w‖ * (B - L) * (B ^ (w.re - 1) + L ^ (w.re - 1)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hasDerivAt_ofReal_cpow_const (hL.trans_le ht.1).ne' hw).hasDerivWithinAt)
    (fun t ht => (by
      have ht := (Ico_subset_Icc_self ht)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hL.trans_le ht.1), Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left (rpow_le_add_of_mem_Icc hL ht) (norm_nonneg w))) B ⟨hLB, le_rfl⟩
  linarith

end DOZZ.Proofs

section

open MeasureTheory Filter Topology Set

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real base mass `B_n(ω) = Z_{C_n}(0)`. -/
def baseMassReal (M : Ω → Measure ℂ) (γ η : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (poleCutoffBaseMass M γ η n ω).toReal

/-- The real local mass `R₁(ω)`. -/
def localMassReal (M : Ω → Measure ℂ) (γ η : ℝ) (ω : Ω) : ℝ :=
  (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal

/-- The cutoff integrand `e^{z X_m(0) - m z²/2} (B_n^{1-z/γ} - R₁^{1-z/γ})`. -/
def cutoffIntegrand (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (z : ℂ) (ω : Ω) : ℂ :=
  Complex.exp (z * (Xc ω 0 m : ℂ) - (m : ℂ) * z ^ 2 / 2) *
    ((baseMassReal M γ η n ω : ℂ) ^ (1 - z / γ) - (localMassReal M γ η ω : ℂ) ^ (1 - z / γ))

/-- `G_{m,n}(z)`, the expectation of the cutoff integrand. -/
def cutoffFamily (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ)
    (γ η : ℝ) (m n : ℕ) (z : ℂ) : ℂ :=
  ∫ ω, cutoffIntegrand Xc M γ η m n z ω ∂P

/-- The cutoff observable `poleSubtractedCutoff` is the diagonal `G_{n,n}`. -/
theorem poleSubtractedCutoff_eq_cutoffFamily (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (M : Ω → Measure ℂ) (γ η : ℝ) (n : ℕ) :
    poleSubtractedCutoff P Xc M γ η n = cutoffFamily P Xc M γ η n n := rfl

/-- The `a`-dependent factor `e^{a X} (B^{-a/γ} + R^{-a/γ})` of the bound. -/
def cutoffWeight (γ X B L a : ℝ) : ℝ :=
  Real.exp (a * X) * (B ^ (-a / γ) + L ^ (-a / γ))

/-- The real part of the Gaussian exponent. -/
theorem re_cutoffExponent (z : ℂ) (X : ℝ) (m : ℕ) :
    (z * X - m * z ^ 2 / 2).re = z.re * X - m * (z.re ^ 2 - z.im ^ 2) / 2 := by
  simp [sq]

theorem re_one_sub_div (z : ℂ) (γ : ℝ) : (1 - z / γ).re = 1 - z.re / γ := by
  simp

end DOZZ.Proofs

end

namespace DOZZ.Proofs

variable {Ω : Type*} {x : ℝ≥0∞} (γ : ℝ) [MeasurableSpace Ω] {P : Measure Ω} {a k r : ℝ} {N : ℕ}
  {w z : ℂ} {c : ℝ} (hγ : 0 < γ) {s : ℝ} {f : ℂ → Ω → ℂ} (α : Fin N → ℝ)

theorem ennrpow_le_one_add_rpow (hs : 0 ≤ s) (hsc : s ≤ c) :
    x ^ s ≤ 1 + x ^ c := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx hs).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le hsc).trans le_add_self

theorem ennrpow_le_one_add_rpow_neg (hs : s ≤ 0) (hcs : -c ≤ s) :
    x ^ s ≤ 1 + x ^ (-c) := by
  rcases le_or_gt 1 x with hx | hx
  · exact ((ENNReal.rpow_le_rpow_of_exponent_le hx hs).trans_eq ENNReal.rpow_zero).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx.le hcs).trans le_add_self

/-- Hölder with a decaying `r`-th moment and a fixed finite conjugate moment. -/
theorem holder_decay {U : ℕ → Ω → ℝ≥0∞} {V : Ω → ℝ≥0∞} (hU : ∀ n, AEMeasurable (U n) P) (hV : AEMeasurable V P) (hr : 1 < r) {C ζ : ℝ} (hUr : ∀ n , ∫⁻ ω, U n ω ^ r ∂P ≤ ENNReal.ofReal (C * Real.exp (-n * ζ))) (hVr : ∫⁻ ω, V ω ^ (r / (r - 1)) ∂P < ⊤) :
    ∃ K , 0 ≤ K ∧ ∀ n ,
      ∫⁻ ω, U n ω * V ω ∂P ≤ ENNReal.ofReal (K * Real.exp (-(ζ / r) * n)) := by
  set q : ℝ := r / (r - 1) with hqdef
  set I : ℝ := (∫⁻ ω, V ω ^ q ∂P).toReal with hI
  refine ⟨max C 0 ^ (1 / r) * I ^ (1 / q), by positivity, fun n => ?_⟩
  refine (lintegral_mul_le_holder hr (hU n) hV).trans ?_
  have h1 : (∫⁻ ω, U n ω ^ r ∂P) ^ (1 / r) ≤
      ENNReal.ofReal ((max C 0 * Real.exp (-n * ζ)) ^ (1 / r)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.rpow_le_rpow ((hUr n).trans (ENNReal.ofReal_le_ofReal ?_)) (by positivity)
    bound
  have h2 : (∫⁻ ω, V ω ^ q ∂P) ^ (1 / q) = ENNReal.ofReal (I ^ (1 / q)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hVr.ne]
  rw [h2]
  exact (mul_le_mul_left h1 _).trans_eq (by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
          ring_nf)

/-- Under the same local domination every section is integrable. -/
theorem integrable_of_locally_dominated {U : Set ℂ} (hmeas : ∀ z ∈ U, AEStronglyMeasurable (f z) P) (hdom : ∀ z ∈ U, ∃ r > 0, closedBall z r ⊆ U ∧ ∃ g : Ω → ℝ, Integrable g P ∧
      ∀ᵐ ω ∂P, ∀ ζ ∈ closedBall z r, ‖f ζ ω‖ ≤ g ω) :
    ∀ z ∈ U, Integrable (f z) P := by
  intro z hz
  obtain ⟨r, hr, -, g, hg, hbound⟩ := hdom z hz
  refine hg.mono' (by fun_prop) ?_
  filter_upwards [hbound] with ω hω using hω z (mem_closedBall_self hr.le)

/-- The `z`-derivative at `z₀` of a family which is measurable in `ω` for `z` near `z₀`, and
almost surely differentiable at `z₀`, is almost everywhere strongly measurable: it is the limit
of the difference quotients along the sequence `z₀ + r / (2 (n + 1))`. -/
theorem aestronglyMeasurable_deriv_of_ae_differentiableAt {z₀ : ℂ} (hr : 0 < r) (hmeas : ∀ z ∈ ball z₀ r, AEStronglyMeasurable (f z) P) (hdiff : ∀ᵐ ω ∂P, DifferentiableAt ℂ (fun z => f z ω) z₀) :
    AEStronglyMeasurable (fun ω => deriv (fun z => f z ω) z₀) P := by
  obtain ⟨t, ht_pos, ht_le, ht_zero⟩ : ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ (∀ n, t n ≤ r / 2) ∧
      Tendsto t atTop (𝓝 0) := by
    refine ⟨fun n => r / 2 / (n + 1), fun n => by positivity, fun n => ?_, ?_⟩
    · bound
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat ).const_mul (r / 2)
      grind
  have hh_mem : ∀ n, z₀ + _ ∈ ball z₀ r := fun n => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (ht_pos n).le]
    grind
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω =>  (t n : ℂ) ⁻¹ • (f (z₀ + (t n : ℂ)) ω - f z₀ ω)) (fun n => ?_) ?_
  · measurability
  · filter_upwards [hdiff] with ω hω
    exact hω.hasDerivAt.tendsto_slope_zero.comp (by
        refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp ht_zero, Eventually.of_forall fun n => ?_⟩
        · simpa using (ht_pos n).ne')

/-- The ratio at a nonzero root `w` becomes the ratio at the root `w⁻¹`, divided by `|w|`. -/
theorem inversionZero_root_ratio {y : ℂ} (hy : y ≠ 0) (hw : w ≠ 0) (hyw : y ≠ w⁻¹) :
    normPlus y⁻¹ / ‖y⁻¹ - w‖ = normPlus y / (‖w‖ * ‖y - w⁻¹‖) := by
  rw [normPlus_inv_identity hy, show ‖y⁻¹ - w‖ = ‖w‖ * ‖y - w⁻¹‖ / ‖y‖ by rw [show y⁻¹ - w = -w * (y - w⁻¹) / y by grind, norm_div, norm_mul, norm_neg]]
  field_simp

/-- The factor `|w|` of the distance to a root splits off with the opposite exponent. -/
theorem inversionZero_rpow_factor {n d : ℝ} (ha : 0 < a) (hn : 0 < n) (hd : 0 < d) {e : ℝ} :
    ENNReal.rpow (ENNReal.ofReal (a / (n * d))) e =
      ENNReal.rpow (ENNReal.ofReal n) (-e) * ENNReal.rpow (ENNReal.ofReal (a / d)) e := by
  rw [ fun e => coulombWeight_rpow_ofReal_div (mul_pos hn hd) e ha ,  fun e => coulombWeight_rpow_ofReal_div hd e ha ]
  simp
  rw [ENNReal.ofReal_mul hn.le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  ring

/-- The constant of the inversion identity is finite. -/
theorem inversionZero_const_ne_top {z : Fin N → ℂ} (hz : ∀ k, z k ≠ 0) :
     ∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))  ≠ ⊤ :=
  ENNReal.prod_ne_top fun k _ => ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hz k))).ne' ENNReal.ofReal_ne_top

include hγ in
/-- **Coulomb moments through inversion**, exchanging the charges at `0` and `∞`. -/
theorem coulombMass_inv_moment_cons {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (β₀ βinf : ℝ) (z : Fin N → ℂ) (hz : ∀ k, z k ≠ 0) (q : ℝ) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) (Fin.cons β₀ α)
        (Fin.cons 0 z) βinf) q ∂P =
      ENNReal.rpow (∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) q *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) (Fin.cons βinf α)
          (Fin.cons 0  fun k => (z k)⁻¹ ) β₀) q ∂P := by
  have hc0 :  ∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))  ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      simp_all
  have hct := inversionZero_const_ne_top γ α hz
  have hH : Measurable fun μ : _ =>
      ENNReal.rpow (∫⁻ x, coulombWeight γ (Fin.cons β₀ α : _)
        (Fin.cons 0 z : _) βinf x ∂μ) q :=
    (Measure.measurable_lintegral (measurable_coulombWeight ..)).pow_const q
  have hatoms : ∀ᵐ ω ∂P, M ω {0} = 0 ∧ ∀ k, M ω {(z k)⁻¹} = 0 := by
    have h0 := gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0
    have hk  :=
      ae_all_iff.2 fun k => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z k)⁻¹
    simp_all
  calc
    _
        = ∫⁻ ω, ENNReal.rpow (∫⁻ x, coulombWeight γ (Fin.cons β₀ α)
            (Fin.cons 0 z) βinf x ∂M ω) q ∂P := by
      rfl
    _ = ∫⁻ ω, ENNReal.rpow ((∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) *
          coulombMass γ (M ω) (Fin.cons βinf α)
            (Fin.cons 0 fun k => (z k)⁻¹) β₀) q ∂P := by
      rw [← equatorGFF_GMC_inversion_law hX hγ hγ2 hM _ hH]
      apply lintegral_congr_ae
      filter_upwards [hatoms] with ω hω
      rw [show ∫⁻ x, coulombWeight .. ∂( M ω  : Measure ℂ).map _ = (∏ k, ENNReal.rpow ..) * coulombMass γ _ (Fin.cons βinf α : Fin (N + 1) → ℝ) (Fin.cons 0  fun k => (z k)⁻¹  : Fin (N + 1) → ℂ) β₀ by
          rw [lintegral_map (measurable_coulombWeight ..) measurable_inv,
            coulombMass_eq_lintegral_coulombWeight,
            ← lintegral_const_mul' _ _ (inversionZero_const_ne_top γ α hz)]
          apply lintegral_congr_ae
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_union_null hω.1 (measure_iUnion_null hω.2))] with y hy
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at hy
          unfold coulombWeight
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [show ∏ k, ENNReal.rpow .. =
              (∏ k, ENNReal.rpow ..) *
                ∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus y / ‖y - (z k)⁻¹‖)) _ by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun k _ => ?_
              rw [inversionZero_root_ratio hy.1 (hz k) (hy.2 k)]
              exact inversionZero_rpow_factor (lt_of_lt_of_le one_pos (le_max_left ..)) (norm_pos_iff.mpr (hz k)) (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.2 k))), show normPlus _ / ‖y⁻¹ - 0‖ = normPlus y by
              have hy : y ≠ 0 := hy.1
              rw [normPlus_inv_identity hy, sub_zero, norm_inv]
              field_simp, normPlus_inv_identity hy.1, sub_zero]
          ring]
    _ = _ := Eq.trans (by
          congr 1
          funext ω
          exact inversionMoment_mul_rpow hc0 hct) (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hc0 hct))

/-- The normalized root factor on the unit disk is the singular radial weight. -/
theorem lastone_root_factor_unit {x : ℂ} (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 0‖)) (γ * a) =
      ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * a) := by
  simp_all [normPlus, max_eq_left hx.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg]

/-- The Coulomb mass lies between a multiple of the origin mass and that mass plus a
fixed one-root subcritical mass. Only the origin's zero atom is required. -/
theorem lastone_coulombMass_bounds {b : ℝ} (hγa : 0 < γ * a) (hγb : 0 ≤ γ * b) (haQ : γ * a ≤ γ * Q γ) {M : Measure ℂ} (hM0 : M {0} = 0) :
    ENNReal.ofReal (1 / 2 : ℝ) ^ (γ * b) *
        localSingularMass (fun _ : Unit => M) (fun _ => 1) 0 γ a () ≤
      coulombMass γ M ![a, b] ![0, 1] c ∧
      coulombMass γ M ![a, b] ![0, 1] c ≤
        (2 : ℝ≥0∞) ^ (γ * b) * localSingularMass (fun _ : Unit => M) (fun _ => 1) 0 γ a () +
        2 ^ (γ * Q γ) * coulombMass γ M ![b] ![1] c := by
  rw [show localSingularMass .. =
      ∫⁻ x,  if ‖x‖ < 1 then ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * a) else 0  ∂M by
      simp [localSingularMass], coulombMass_eq_lintegral_coulombWeight]
  constructor
  · rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono_ae
    have hne : ∀ᵐ x ∂M, x ≠ 0 := by simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using hM0
    filter_upwards [hne] with x hx0
    by_cases hx : ‖x‖ < 1
    · rw [ite_eq_left hx]
      have hnp : normPlus x = 1 := max_eq_left hx.le
      have hx1 : x ≠ 1 := by intro he; simp [he] at hx
      have hs  := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
      have hs2 : ‖x - 1‖ ≤ 2 := by
        have h := norm_sub_le x 1
        norm_num at h
        linarith
      have hratio :  1 / 2  ≤ normPlus x / ‖x - 1‖ := by
        rw [hnp, le_div_iff₀ hs]
        linarith
      have hfac := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) hγb
      unfold coulombWeight
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ]
      grind [lastone_root_factor_unit, ENNReal.rpow_eq_pow, ENNReal.ofReal_one, ENNReal.one_rpow, mul_comm, mul_le_mul_left]
    bound
  · rw [coulombMass_eq_lintegral_coulombWeight,
      ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_add_left (by
        apply measurable_const.mul
        apply Measurable.ite (by measurability)
        · exact  ENNReal.continuous_rpow_const.measurable.comp
            (ENNReal.measurable_ofReal.comp continuous_norm.measurable) 
        fun_prop)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : ‖x‖ < 1 / 2
    · rw [ite_eq_left (by linarith)]
      exact (show coulombWeight γ _ _ c x ≤ (2 : ℝ≥0∞) ^ (γ * b) * ENNReal.rpow _ _ by
          by_cases hx0 : x = 0
          · simp_all
          have hxunit : ‖x‖ < 1 := by linarith
          have hnp : normPlus x = 1 := max_eq_left hxunit.le
          have hs : 1 / 2 ≤ ‖x - 1‖ := by
            have h := norm_sub_le x (x - 1)
            rw [sub_sub_cancel] at h
            norm_num at h
            linarith
          have hs0 : 0 < ‖x - 1‖ := by linarith
          have hratio : normPlus x / ‖x - 1‖ ≤ 2 := by
            rw [hnp, div_le_iff₀ hs0]
            linarith
          have hfac := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) hγb
          unfold coulombWeight
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            ]
          rw [lastone_root_factor_unit (a := a) γ hxunit hx0]
          simp only [hnp, ENNReal.rpow_eq_pow, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
          norm_num only [ENNReal.ofReal_ofNat] at hfac
          grind [mul_comm, mul_le_mul_left]).trans (le_add_right le_rfl)
    · exact (show coulombWeight γ ![a, b] ![0, 1] c x ≤ (2 : ℝ≥0∞) ^ (γ * Q γ) * coulombWeight γ ![b] ![1] c x by
          have hr0 : 0 < ‖x‖ := by linarith
          have hratio : normPlus x / ‖x‖ ≤ 2 := by
            rw [div_le_iff₀ hr0]
            apply max_le <;> grind
          have hfac := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) hγa.le
          norm_num only [ENNReal.ofReal_ofNat] at hfac
          have hfac' : ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 0‖)) (γ * a) ≤
              (2 : ℝ≥0∞) ^ (γ * Q γ) := by
            rw [sub_zero]
            exact hfac.trans (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) haQ)
          rw [residue_coulombWeight_two_split]
          gcongr).trans
        (le_add_left le_rfl)

end DOZZ.Proofs
