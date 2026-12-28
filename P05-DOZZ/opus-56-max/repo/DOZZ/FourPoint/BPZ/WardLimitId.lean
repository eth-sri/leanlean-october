module

public import DOZZ.FourPoint.BPZ.WardLimitConvA
public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.WardLimitBounds
public import DOZZ.FourPoint.BPZ.WardLimitKernel
public import DOZZ.FourPoint.BPZ.WardPsiPath
public import DOZZ.FourPoint.BPZ.WardStar
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.FourPoint.BPZ.WardStarC

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
  {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

theorem bpz_abs_mul_sub_mul_le {p p' u u' A B : ℝ} (hp : |p'| ≤ A) (hu : |u| ≤ B) :
    |p * u - p' * u'| ≤ |p - p'| * B + A * |u - u'| := by
  rw [show p * u - p' * u' = (p - p') * u + p' * (u - u') by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; gcongr
  · rw [abs_mul]; gcongr

theorem bpz_frac_mul_le_one {S V : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V) :
    S * V / ((S + 1) * (V + 1)) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith

theorem bpz_three_frac_mul_le_one {S K V : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) (hV : 0 ≤ V) :
    S * K * V / ((S + 1) * (K + 1) * (V + 1)) ≤ 1 := by
  bound

/-- The antisymmetrized limit kernel is uniformly continuous in the first variable away from
the diagonal. -/
theorem bpz_antisym_kern_cont {a b : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) (hbc : HasCompactSupport b) (v : ℂ) :
    ∀ η , 0 < η → ∀ ε , 0 < ε → ∃ δ , 0 < δ ∧ ∀ x x' y, η ≤ ‖x - y‖ →
      ‖x - x'‖ ≤ δ → |(a x * b y - a y * b x) / 2 * bpzKern v (x - y) -
        (a x' * b y - a y * b x') / 2 * bpzKern v (x' - y)| ≤ ε := by
  intro η hη ε hε
  obtain ⟨Ba, hBa⟩ := ha.bounded_above_of_compact_support hac
  obtain ⟨Bb, hBb⟩ := hb.bounded_above_of_compact_support hbc
  set A : ℝ := max Ba 0 with hA
  set B : ℝ := max Bb 0 with hB
  have hA0 : 0 ≤ A := le_max_right _ _
  have hAx : ∀ x, |a x| ≤ A := fun x => by
    bound
  have hBx : ∀ x, |b x| ≤ B := fun x => by
    bound
  set V : ℝ := ‖v‖ with hVdef
  have hV0  := norm_nonneg v
  set e₀ : ℝ := ε * η / ((A + B + 1) * (V + 1)) with he₀
  obtain ⟨δa, hδa, hua⟩ := bpz_unifCont_of_compact ha hac e₀ (by positivity)
  obtain ⟨δb, hδb, hub⟩ := bpz_unifCont_of_compact hb hbc e₀ (by positivity)
  set δk : ℝ := ε * (η / 2) ^ 2 / (6 * ((A * B + 1) * (V + 1))) with hδk
  refine ⟨min (min δa δb) (min (η / 2) δk), by positivity, fun x x' y hxy hxx' => ?_⟩
  have h3  := hxx'.trans ((min_le_right ..).trans (min_le_left ..))
  have h4  := hxx'.trans ((min_le_right ..).trans (min_le_right ..))
  have hx'y : η / 2 ≤ ‖x' - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x x' y
    linarith
  have hxy2 : η / 2 ≤ ‖x - y‖ := by linarith
  have hPb : |(a x' * b y - a y * b x') / 2| ≤ A * B := by
    rw [abs_div, abs_two]
    have e1 := mul_le_mul (hAx x') (hBx y) (abs_nonneg _) hA0
    have e2 := mul_le_mul (hAx y) (hBx x') (abs_nonneg _) hA0
    have : |a x' * b y - a y * b x'| ≤ 2 * (A * B) := by
      refine (abs_sub ..).trans ?_
      grind
    linarith
  have hKb  :=
    (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left (norm_nonneg v) hη hxy)
  have hPd : |(a x * b y - a y * b x) / 2 - (a x' * b y - a y * b x') / 2| ≤
      e₀ * (A + B) / 2 := by
    rw [show (a x * b y - a y * b x) / 2 - (a x' * b y - a y * b x') / 2 =
        ((a x - a x') * b y - a y * (b x - b x')) / 2 by ring, abs_div, abs_two]
    have e1 : |(a x - a x') * b y| ≤ e₀ * B := by
      rw [abs_mul]; apply mul_le_mul <;> grind
    have e2 : |a y * (b x - b x')| ≤ A * e₀ := by
      rw [abs_mul]; apply mul_le_mul <;> grind
    grind
  have hKd : |bpzKern v (x - y) - bpzKern v (x' - y)| ≤ 3 * V * ‖x - x'‖ / (η / 2) ^ 2 := by
    have := abs_bpzKern_sub_le v (by positivity) hxy2 hx'y
    rwa [show x - y - (x' - y) = x - x' by ring] at this
  have hfirst : e₀ * (A + B) / 2 * (V / η) ≤ ε / 2 := by
    rw [show e₀ * (A + B) / 2 * (V / η) = ε / 2 * ((A + B) * V / ((A + B + 1) * (V + 1))) by rw [he₀]; field_simp]
    exact (mul_le_mul_of_nonneg_left (bpz_frac_mul_le_one (by positivity) hV0) (by positivity)).trans_eq (mul_one _)
  have hsecond : A * B * (3 * V * δk / (η / 2) ^ 2) ≤ ε / 2 := by
    rw [show A * B * (3 * V * δk / (η / 2) ^ 2) =
        ε / 2 * (A * B * V / ((A * B + 1) * (V + 1))) by rw [hδk]; field_simp; ring]
    exact (mul_le_mul_of_nonneg_left (bpz_frac_mul_le_one (by positivity) hV0) (by positivity)).trans_eq (mul_one _)
  exact ((bpz_abs_mul_sub_mul_le hPb hKb).trans (add_le_add (mul_le_mul_of_nonneg_right hPd (by positivity))
(mul_le_mul_of_nonneg_left (hKd.trans (by gcongr)) (by positivity)))).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

namespace BPZLimitData

theorem rho_abs_cutWeight_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {K : ℝ}
    (hK : ∀ r , 0 ≤ r → ∀ y, ρ y ≠ 0 →
      bpzWardCutWeight γ q r kt y ≤ K ∧ kt y * normPlus y ^ (4 + γ ^ 2 * q) ≤ K)
    (hK0 : 0 ≤ K) (n : ℕ) (y : ℂ) :
    ρ y * |bpzWardCutWeight γ q n kt y| ≤ K ∧ ρ y * |k₂ y| ≤ K := by
  by_cases hy : ρ y = 0
  · simp_all
  have hw0 : 0 ≤ bpzWardCutWeight γ q n kt y := by
    unfold bpzWardCutWeight
    have := hd.kt_nonneg y
    have := Real.rpow_nonneg (bpz_normPlus_pos y).le (4 : ℝ)
    positivity
  obtain ⟨h1, h2⟩ := hK n (Nat.cast_nonneg n) y hy
  rw [← hd.k₂_eq] at h2
  rw [abs_of_nonneg hw0, abs_of_nonneg (hd.k₂_nonneg y)]
  exact ⟨(mul_le_mul (hd.ρ_le_one y) h1 hw0 zero_le_one).trans (by linarith),
    (mul_le_mul (hd.ρ_le_one y) h2 (hd.k₂_nonneg y) zero_le_one).trans (by linarith)⟩

theorem symKer_eq_zero (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {R : ℝ}
    (hR : ∀ y, R < ‖y‖ → ρ y = 0) (k L : ℂ → ℝ) {x y : ℂ} (h : R < ‖x‖ ∨ R < ‖y‖) :
    bpzSymKer φ ρ k L x y = 0 := by
  unfold bpzSymKer
  rcases h with h | h
  · simp [hR x h, hd.phi_zero_of_rho_zero (hR x h)]
  simp [hR y h, hd.phi_zero_of_rho_zero (hR y h)]

theorem symKer_eq_antisym (k L : ℂ → ℝ) (x y : ℂ) :
    bpzSymKer φ ρ k L x y = ( φ x * k x  * (ρ y * k y) -  φ y * k y  * (ρ x * k x)) / 2 * L (x - y) := by
  unfold bpzSymKer; ring

/-- The cutoff kernels converge uniformly away from the diagonal. -/
theorem symKer_unif (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    ∀ η , 0 < η → ∀ ε , 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y, η ≤ ‖x - y‖ →
      |bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (fun w => bpzLamDeriv n w v) x y -
        bpzSymKer φ ρ k₂ (bpzKern v) x y| ≤ ε := by
  intro η hη ε hε
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  set V : ℝ := ‖v‖ with hVdef
  set ε' : ℝ := ε * η / (2 * ((B + 1) * (K + 1) * (V + 1))) with hε'
  filter_upwards [hd.cutWeight_tendsto ε' (by positivity),  ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
                                                      2).eventually (gt_mem_nhds (show (2 : ℝ) * 0 < η by linarith)) ] with n hn htn x y hxy
  have hL  :=
    bpzLamDeriv_apply_eq_kern n (lt_of_lt_of_le htn hxy) v
  rw [show bpzSymKer .. -
      bpzSymKer .. =
        (φ x * ρ y - φ y * ρ x) * (bpzWardCutWeight γ q n kt x * bpzWardCutWeight γ q n kt y -
          k₂ x * k₂ y) * bpzKern v (x - y) / 2 by
      unfold bpzSymKer
      grind]
  by_cases hρ0 : ρ x = 0 ∨ ρ y = 0
  · rcases hρ0 with h | h
    · rw [h, hd.phi_zero_of_rho_zero h]; grind
    · rw [h, hd.phi_zero_of_rho_zero h]; grind
  push Not at hρ0
  obtain ⟨hx0, hy0⟩ := hρ0
  have hdx := hn x hx0
  have hdy := hn y hy0
  rw [← hd.k₂_eq] at hdx hdy
  have hk2y := (hK n (Nat.cast_nonneg n) y hy0).2
  rw [← hd.k₂_eq] at hk2y
  have hprod : |bpzWardCutWeight γ q n kt x * bpzWardCutWeight γ q n kt y - k₂ x * k₂ y| ≤
      2 * (K * ε') := by
    rw [show bpzWardCutWeight .. * bpzWardCutWeight .. - k₂ x * k₂ y =
        bpzWardCutWeight .. * (bpzWardCutWeight γ q n kt y - k₂ y) +
          k₂ y * (bpzWardCutWeight .. - k₂ x) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by
        unfold bpzWardCutWeight
        have := hd.kt_nonneg x
        have := Real.rpow_nonneg (bpz_normPlus_pos x).le (4 : ℝ)
        positivity), abs_of_nonneg (hd.k₂_nonneg y)]
    have e1 := mul_le_mul (hK n (Nat.cast_nonneg n) x hx0).1 hdy (abs_nonneg _) hK0
    have e2 := mul_le_mul hk2y hdx (abs_nonneg _) hK0
    linarith
  have hφρ : |φ x * ρ y - φ y * ρ x| ≤ 2 * B := by
    have e1 : |φ x * ρ y| ≤ B := by
      rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg y)]
      exact (mul_le_mul (hB x) (hd.ρ_le_one y) (hd.ρ_nonneg y) hB0).trans (by linarith)
    have e2 : |φ y * ρ x| ≤ B := by
      rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg x)]
      exact (mul_le_mul (hB y) (hd.ρ_le_one x) (hd.ρ_nonneg x) hB0).trans (by linarith)
    grind
  have hKb  :=
    (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left (norm_nonneg v) hη hxy)
  rw [abs_div, abs_two, abs_mul, abs_mul]
  have hfin : 2 * B * (2 * (K * ε')) * (V / η) / 2 ≤ ε := by
    have := bpz_three_frac_mul_le_one hB0 hK0 (norm_nonneg v)
    have hrw : 2 * B * (2 * (K * ε')) * (V / η) / 2 =
        ε * (B * K * V / ((B + 1) * (K + 1) * (V + 1))) := by
      rw [hε']; field_simp
    nlinarith
  exact LE.le.trans (by gcongr) hfin

/-- The symmetric double integrals converge. -/
theorem conv_sym (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, ∫ y, bpzSymKer φ ρ (bpzWardCutWeight γ q n kt)
        (fun w => bpzLamDeriv n w v) x y ∂bpzCutChaos P Xc γ n ω ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ x, ∫ y, bpzSymKer φ ρ k₂ (bpzKern v) x y ∂M ω ∂M ω) := by
  have  := hp.hX.1
  have hμ := bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨R, hR0, hR⟩ := hd.rho_zero_of_norm
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  obtain ⟨Lφ, hLφ⟩ := hd.φ_lip
  have hδ := hd.δ_pos
  set Cs : ℝ := 2 * ‖v‖ * (Lφ + B / δ) with hCs
  have hbd (n : ℕ) x y : |bpzSymKer φ ρ (bpzWardCutWeight γ q n kt)
      (fun w => bpzLamDeriv n w v) x y| ≤ Cs * (K * K) := by
    refine (hd.abs_symKer_le hB hLφ zero_le_two v ((fun n w =>
abs_bpzLamDeriv_apply_le n w v) n) ..).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hd.rho_abs_cutWeight_le hK hK0 ..).1
      (hd.rho_abs_cutWeight_le hK hK0 ..).1 (mul_nonneg (hd.ρ_nonneg y) (abs_nonneg _)) hK0)
      (by positivity)
  have hbd₀ x y : |bpzSymKer φ ρ k₂ (bpzKern v) x y| ≤ Cs * (K * K) := by
    refine (hd.abs_symKer_le hB hLφ zero_le_two v (fun w =>
    (abs_bpzKern_le ..).trans (div_le_div_of_nonneg_right (by linarith [norm_nonneg v])
      (norm_nonneg w))) x y).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hd.rho_abs_cutWeight_le hK hK0 0 x).2
      (hd.rho_abs_cutWeight_le hK hK0 0 y).2 (mul_nonneg (hd.ρ_nonneg y) (abs_nonneg _)) hK0)
      (by positivity)
  have hac : Continuous fun x => φ x * k₂ x := by
    rw [show (fun x => φ x * k₂ x) = fun x => (φ x * kt x) * normPlus x ^ (4 + γ ^ 2 * q) by funext x; rw [hd.k₂_eq]; ring]
    exact hd.f_C1.continuous.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
      (bpz_normPlus_pos x).ne')
  refine hμ.tendstoInMeasure_double (gmc_noAtoms_ae hp.hX hd.γ_pos hp.γ2 hp.hM hp.hMm)
    _
    _
    (fun n => measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas
      (hd.measurable_cutWeight n) ((fun n =>
(ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv n)) n))
    (measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas hd.k₂_meas (measurable_bpzKern v))
    hR0 hbd hbd₀ (fun n x y => hd.symKer_eq_zero hR _ _)
    (fun x y => hd.symKer_eq_zero hR _ _) ?_ (hd.symKer_unif v)
  intro η hη ε hε
  obtain ⟨δ', hδ', h⟩ := bpz_antisym_kern_cont hac (bpz_hasCompactSupport_of_ball 
 fun x hx => by rw [hd.phi_zero_of_rho_zero (hR x hx), zero_mul]) hd.rho_k₂_cont (bpz_hasCompactSupport_of_ball (R := R)
                     fun x hx => by grind : HasCompactSupport _) v η hη ε hε
  grind [symKer_eq_antisym]

end BPZLimitData

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
  {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- A kernel weighted by a function vanishing near the singularity is Lipschitz-continuous in
the first variable, with constants depending on the separation. -/
theorem bpz_weighted_kern_sub_le {a : ℂ → ℝ} {Ba η : ℝ} (hη : 0 < η)
    (hBa : ∀ z, |a z| ≤ Ba) (v y : ℂ) (hsep : ∀ z, a z ≠ 0 → η ≤ ‖z - y‖) (x x' : ℂ) :
    |a x * bpzKern v (x - y) - a x' * bpzKern v (x' - y)| ≤
      |a x - a x'| * (‖v‖ / η) + Ba * (3 * ‖v‖ * ‖x - x'‖ / η ^ 2) := by
  have hBa0  := (abs_nonneg _).trans (hBa 0)
  have hK z : η ≤ ‖z - y‖ → _ ≤ _ / η := fun hz => (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left (norm_nonneg v) hη hz)
  have hR0 : 0 ≤ |a x - a x'| * (‖v‖ / η) + Ba * (3 * ‖v‖ * ‖x - x'‖ / η ^ 2) := by positivity
  by_cases hx : a x = 0
  · by_cases hx' : a x' = 0
    · grind
    · have hL : |a x * bpzKern v (x - y) - a x' * bpzKern v (x' - y)| =
          |a x - a x'| * |bpzKern v (x' - y)| := by
        simp_all
      rw [hL]
      have := mul_le_mul_of_nonneg_left (hK x' (hsep x' hx')) (abs_nonneg (a x - a x'))
      have h2 : 0 ≤ Ba * (3 * ‖v‖ * ‖x - x'‖ / η ^ 2) := by positivity
      linarith
  · by_cases hx' : a x' = 0
    · have hL : |a x * bpzKern v (x - y) - a x' * bpzKern v (x' - y)| =
          |a x - a x'| * |bpzKern v (x - y)| := by
        simp_all
      rw [hL]
      have := mul_le_mul_of_nonneg_left (hK x (hsep x hx)) (abs_nonneg (a x - a x'))
      have h2 : 0 ≤ Ba * (3 * ‖v‖ * ‖x - x'‖ / η ^ 2) := by positivity
      linarith
    · have hxy := hsep x hx
      exact (bpz_abs_mul_sub_mul_le (hBa x') (hK x hxy)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
          have := abs_bpzKern_sub_le v hη hxy (hsep x' hx')
          simp_all) hBa0))

namespace BPZLimitData

/-- The far-region integrand is dominated by the far weight. -/
theorem abs_mixIntegrand_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) {c : ℝ} (hc : 0 ≤ c) (v : ℂ) {k L : ℂ → ℝ}
    (hL : ∀ w, |L w| ≤ c * ‖v‖ / ‖w‖) {Kk : ℝ} (hk : ∀ x, ρ x * |k x| ≤ Kk) (x y : ℂ) :
    |(1 - ρ y) * k₂ y * (φ x * k x * L (x - y))| ≤
      c * ‖v‖ / (2 * δ) * B * Kk * ((1 - ρ y) * k₂ y) := by
  have hδ := hd.δ_pos
  have hB0  := (abs_nonneg _).trans (hB 0)
  have hw : 0 ≤ (1 - ρ y) * _ := mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
  have hKk : 0 ≤ Kk := (mul_nonneg (hd.ρ_nonneg x) (abs_nonneg _)).trans (hk x)
  have hR0 : 0 ≤ c * ‖v‖ / (2 * δ) * B * Kk * ((1 - ρ y) * k₂ y) := by positivity
  rw [abs_mul _, abs_of_nonneg hw]
  by_cases hφx : φ x = 0
  · simp_all
  by_cases hρy : ρ y = 1
  · rw [hρy]; simp
  have hxt := subset_tsupport φ hφx
  have hsep := hd.sep x hxt y (lt_of_le_of_ne (hd.ρ_le_one y) hρy)
  have hLb  :=
    (hL _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsep)
  have hρx := hd.rho_eq_one hxt
  have hkx : |k x| ≤ Kk := by have := hk x; simp_all
  have hφb := hB x
  rw [abs_mul, abs_mul]
  calc _
      ≤ (1 - ρ y) * k₂ y * (B * Kk * (c * ‖v‖ / (2 * δ))) := by gcongr
    _ = _ := by ring

theorem integrable_mixIntegrand (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) {c : ℝ} (hc : 0 ≤ c) (v : ℂ) {k L : ℂ → ℝ}
    (hLm : Measurable L) (hL : ∀ w, |L w| ≤ c * ‖v‖ / ‖w‖) {Kk : ℝ}
    (hk : ∀ x, ρ x * |k x| ≤ Kk) {m : Measure ℂ}
    (hint : Integrable (fun y => (1 - ρ y) * k₂ y) m) (x : ℂ) :
    Integrable (fun y => (1 - ρ y) * k₂ y * (φ x * k x * L (x - y))) m := by
  refine (hint.const_mul (c * ‖v‖ / (2 * δ) * B * Kk)).mono' (((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas).mul
                                                         (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs]
    apply hd.abs_mixIntegrand_le <;> assumption

/-- The far-region test functions converge. -/
theorem conv_mix (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂
        (fun w => bpzTruncLogDeriv n w v) (M ω) x ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ x, bpzMixTest φ ρ k₂ k₂ (bpzKern v) (M ω) x ∂M ω) := by
  have  := hp.hX.1
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨R, hR0, hR⟩ := hd.rho_zero_of_norm
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  have hδ := hd.δ_pos
  set I₂ : Ω → ℝ := fun ω => ∫ y, (1 - ρ y) * k₂ y ∂M ω with hI₂
  have hI₂0 ω : 0 ≤ I₂ ω := integral_nonneg fun y =>
mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
  set C₀ : ℝ := ‖v‖ / (2 * δ) * B * K + 1 with hC₀
  have hC₀1 : 1 ≤ C₀ := by
    bound
  set V : Ω → ℝ := fun ω => C₀ * I₂ ω with hV
  have hTn : ∀ (n : ℕ) w, |bpzTruncLogDeriv n w v| ≤ 1 * ‖v‖ / ‖w‖ := fun n w => by
    grind [abs_bpzTruncLogDeriv_apply_le]
  have hKv : ∀ w, |bpzKern v w| ≤ 1 * ‖v‖ / ‖w‖ := fun w => by
    grind [abs_bpzKern_le]
  have hk₁ (n : ℕ) x  := (hd.rho_abs_cutWeight_le hK hK0 n x).1
  have hk₂ x  := (hd.rho_abs_cutWeight_le hK hK0 0 x).2
  have hTm (n : ℕ) : Measurable fun w => bpzTruncLogDeriv n w v := (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzTruncLogDeriv n)
  -- the joint measurability of the random test functions
  have hjoint : ∀ (k L : ℂ → ℝ), Measurable k → Measurable L →
      Measurable (fun p : Ω × ℂ => bpzMixTest φ ρ k k₂ L (M p.1) p.2) := by
    intro k L hk hL
    unfold bpzMixTest
    exact measurable_integral_finite_family (m := M) (g := fun x y => (1 - ρ y) * k₂ y * (φ x * k x * L (x - y))) hp.hMm hp.hM.1 ((((measurable_const.sub (hd.ρ_meas.comp measurable_snd)).mul
        (hd.k₂_meas.comp measurable_snd)).mul
        (((hd.phi_cont.measurable.comp measurable_fst).mul (hk.comp measurable_fst)).mul
          (by fun_prop))))
  -- bounds by the far mass
  have hbound : ∀ (k L : ℂ → ℝ), (∀ w, |L w| ≤ 1 * ‖v‖ / ‖w‖) → (∀ x, ρ x * |k x| ≤ K) →
      ∀ᵐ ω ∂P, ∀ x, |bpzMixTest φ ρ k k₂ L (M ω) x| ≤ V ω := by
    intro k L hL hk
    filter_upwards [hp.k₂_int] with ω hω x
    refine (hd.abs_mixTest_le hB zero_le_one v hL hω x).trans ?_
    have h1 : 1 * ‖v‖ / (2 * δ) * B * (ρ x * |k x|) ≤ C₀ := (mul_le_mul_of_nonneg_left (hk x) (by positivity)).trans (by grind)
    bound
  have hsupp : ∀ (k L : ℂ → ℝ) ω x, R < ‖x‖ → bpzMixTest φ ρ k k₂ L (M ω) x = 0 := by
    intro k L ω x hx
    unfold bpzMixTest
    simp [hd.phi_zero_of_rho_zero (hR x hx)]
  refine (bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc).tendstoInMeasure_random_test
    (fun n ω => bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂ (fun w => bpzTruncLogDeriv n w v)
      (M ω))
    (fun ω => bpzMixTest φ ρ k₂ k₂ (bpzKern v) (M ω))
    (fun n => hjoint _ _ (hd.measurable_cutWeight n) (hTm n))
    (hjoint _ _ hd.k₂_meas (measurable_bpzKern v)) hR0  (((measurable_integral_measure ((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas)).comp hp.hMm).const_mul C₀)
    (fun ω => mul_nonneg (by linarith) (hI₂0 ω))
    (fun n => hbound _ _ (hTn n) (hk₁ n)) (hbound _ _ hKv hk₂)
    (fun n ω x hx => hsupp _ _ ω x hx) (fun ω x hx => hsupp _ _ ω x hx) ?_ ?_
  · -- equicontinuity
    intro ε hε
    set a : ℂ → ℝ := fun x => φ x * k₂ x with ha
    have hac : Continuous a := by
      rw [show a = fun x => (φ x * kt x) * normPlus x ^ (4 + γ ^ 2 * q) by funext x; simp only [ha]; rw [hd.k₂_eq]; ring]
      exact hd.f_C1.continuous.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
        (bpz_normPlus_pos x).ne')
    have has : HasCompactSupport a := bpz_hasCompactSupport_of_ball  fun x hx => by
      simp only [ha]; rw [hd.phi_zero_of_rho_zero (hR x hx), zero_mul]
    obtain ⟨Ba, hBa⟩ := hac.bounded_above_of_compact_support has
    set Ba' : ℝ := max Ba 0
    have hBa' : ∀ z, |a z| ≤ Ba' := fun z => by
      bound
    have hη : 0 < 2 * δ := by positivity
    set e : ℝ := ε / 2 * (2 * δ) / (‖v‖ + 1) with he
    obtain ⟨δa, hδa, hua⟩ := bpz_unifCont_of_compact hac has e (by positivity)
    set δk : ℝ := ε / 2 * (2 * δ) ^ 2 / (3 * (Ba' + 1) * (‖v‖ + 1)) with hδk
    refine ⟨min δa δk, by positivity, ?_⟩
    filter_upwards [hp.k₂_int] with ω hω x x' hxx'
    have h2  := hxx'.trans (min_le_right _ _)
    have hpt : ∀ y, |(1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y)) -
        (1 - ρ y) * k₂ y * (φ x' * k₂ x' * bpzKern v (x' - y))| ≤ ε * ((1 - ρ y) * k₂ y) := by
      intro y
      have hw : 0 ≤ (1 - ρ y) * k₂ y :=
        mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
      by_cases hρy : ρ y = 1
      · grind
      have hsep : ∀ z, a z ≠ 0 → 2 * δ ≤ ‖z - y‖ := fun z hz => by
        have hφz : φ z ≠ 0 := fun h => hz (by simp [ha, h])
        exact hd.sep z (subset_tsupport φ hφz) y (lt_of_le_of_ne (hd.ρ_le_one y) hρy)
      have hk := bpz_weighted_kern_sub_le hη hBa' v y hsep x x'
      rw [show (1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y)) -
          (1 - ρ y) * k₂ y * (φ x' * k₂ x' * bpzKern v (x' - y)) =
          (1 - ρ y) * k₂ y * (a x * bpzKern v (x - y) - a x' * bpzKern v (x' - y)) by ring, abs_mul, abs_of_nonneg hw, mul_comm ε]
      apply mul_le_mul_of_nonneg_left _ hw
      refine hk.trans ?_
      have hA : |a x - a x'| * (‖v‖ / (2 * δ)) ≤ ε / 2 := by
        calc |a x - a x'| * (‖v‖ / (2 * δ)) ≤ ε / 2 * (‖v‖ / (‖v‖ + 1)) := (mul_le_mul_of_nonneg_right (hua x x' (hxx'.trans (by simp))) (by positivity)).trans_eq (by rw [he]; field_simp)
          _ ≤ ε / 2 := (mul_le_mul_of_nonneg_left
 ((div_le_one (by positivity)).2 (by linarith)) (by positivity)).trans_eq (mul_one _)
      have hB : Ba' * (3 * ‖v‖ * ‖x - x'‖ / (2 * δ) ^ 2) ≤ ε / 2 := by
        calc Ba' * (3 * ‖v‖ * ‖x - x'‖ / (2 * δ) ^ 2) ≤ Ba' * (3 * ‖v‖ * δk / (2 * δ) ^ 2) := by
              gcongr
          _ ≤ ε / 2 := Eq.trans_le (by rw [hδk]; field_simp) ((mul_le_mul_of_nonneg_left (bpz_frac_mul_le_one (by positivity) (norm_nonneg v)) (by positivity)).trans_eq (mul_one _))
      linarith
    unfold bpzMixTest
    rw [← integral_sub (hd.integrable_mixIntegrand hB zero_le_one v (measurable_bpzKern v)
              hKv hk₂ hω x) (hd.integrable_mixIntegrand hB zero_le_one v (measurable_bpzKern v)
                  hKv hk₂ hω x'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hω.const_mul ε) (Eventually.of_forall fun y => ?_)).trans
      ?_
    · grind [Real.norm_eq_abs]
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left
(le_mul_of_one_le_left (hI₂0 ω) hC₀1) hε.le).trans_eq rfl
  · -- uniform convergence
    intro ε hε
    set ε' : ℝ := ε * (2 * δ) / ((B + 1) * (‖v‖ + 1)) with hε'
    have htail : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) < 2 * δ :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by positivity))
    filter_upwards [hd.cutWeight_tendsto ε' (by positivity), htail] with n hn htn
    filter_upwards [hp.k₂_int] with ω hω x
    have hpt : ∀ y, |(1 - ρ y) * k₂ y * (φ x * bpzWardCutWeight γ q n kt x *
        bpzTruncLogDeriv n (x - y) v) - (1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y))| ≤
        ε * ((1 - ρ y) * k₂ y) := by
      intro y
      have hw : 0 ≤ (1 - ρ y) * k₂ y :=
        mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
      by_cases hφx : φ x = 0
      · simp_all
      by_cases hρy : ρ y = 1
      · rw [hρy]; simp
      have hxt := subset_tsupport φ hφx
      have hsep := hd.sep x hxt y (lt_of_le_of_ne (hd.ρ_le_one y) hρy)
      have hT  :=
        bpzTruncLogDeriv_apply_eq_kern n (by linarith) v
      have hdk := hn x (by simp [hd.rho_eq_one hxt])
      rw [← hd.k₂_eq] at hdk
      have hKb  :=
        (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left (norm_nonneg v) (by positivity)
          hsep)
      rw [hT, show (1 - ρ y) * k₂ y * (φ x * bpzWardCutWeight γ q n kt x * bpzKern v (x - y)) -
          (1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y)) =
          (1 - ρ y) * k₂ y * (φ x * (bpzWardCutWeight γ q n kt x - k₂ x) * bpzKern v (x - y)) by ring, abs_mul, abs_of_nonneg hw, mul_comm ε]
      apply mul_le_mul_of_nonneg_left _ hw
      rw [abs_mul, abs_mul]
      have hφb := hB x
      calc |φ x| * |bpzWardCutWeight γ q n kt x - k₂ x| * |bpzKern v (x - y)|
          ≤ B * ε' * (‖v‖ / (2 * δ)) := by gcongr
        _ ≤ ε := (Eq.trans_le (by rw [hε']; field_simp) (mul_le_mul_of_nonneg_left (bpz_frac_mul_le_one hB0 (norm_nonneg v)) hε.le)).trans_eq (mul_one _)
    unfold bpzMixTest
    rw [← integral_sub (hd.integrable_mixIntegrand hB zero_le_one v (hTm n)
              (hTn n) (hk₁ n) hω x) (hd.integrable_mixIntegrand hB zero_le_one v (measurable_bpzKern v)
                  hKv hk₂ hω x), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hω.const_mul ε) (Eventually.of_forall fun y => ?_)).trans
      ?_
    · grind [Real.norm_eq_abs]
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left
(le_mul_of_one_le_left (hI₂0 ω) hC₀1) hε.le).trans_eq rfl

end BPZLimitData

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
  {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

namespace BPZLimitData

/-- The cutoff Ward identity in symmetrized form, with the finite cutoff chaos. -/
theorem cutoff_identity_sym (hd : BPZLimitData γ q δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) {n : ℕ}
    (hn : BPZWardData γ q n δ ρ kt k₂ φ D) :
    ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q n kt) k₂ (bpzCutChaos P Xc γ n ω) (M ω) ^ (-q) *
        ∫ x, bpzWardLeftWeight γ q n kt φ v x ∂bpzCutChaos P Xc γ n ω ∂P =
      ∫ ω, q * (bpzMixedReal ρ (bpzWardCutWeight γ q n kt) k₂ (bpzCutChaos P Xc γ n ω) (M ω) ^
        (-q - 1) * (γ ^ 2 * ((∫ x, ∫ y, bpzSymKer φ ρ (bpzWardCutWeight γ q n kt)
          (fun w => bpzLamDeriv n w v) x y ∂bpzCutChaos P Xc γ n ω ∂bpzCutChaos P Xc γ n ω) +
          ∫ x, bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂ (fun w => bpzTruncLogDeriv n w v)
            (M ω) x ∂bpzCutChaos P Xc γ n ω))) ∂P := by
  have hid := bpzWard_cutoff_identity hn hp v
  rw [← integral_const_mul] at hid
  have hae := bpzCutChaos_ae_eq P X hp.hX Xc hp.hXc γ n
  obtain ⟨C, hC0, hC⟩ :=  show ∃ C , 0 ≤ C ∧ ∀ (n : ℕ) x, |φ x * bpzWardCutWeight γ q n kt x| ≤ C ∧ |ρ x * bpzWardCutWeight γ q n kt x| ≤ C by
      obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
      obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
      refine ⟨(B + 1) * K, by positivity, fun n x => ?_⟩
      have h := (hd.rho_abs_cutWeight_le hK hK0 n x).1
      constructor
      · rw [abs_mul]
        exact ((mul_le_mul_of_nonneg_right (hd.abs_phi_le hB x) (abs_nonneg _)).trans (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left h hB0))).trans (by nlinarith)
      · rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg x)]
        nlinarith 
  exact (Eq.trans (by
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  grind) hid).trans (by
          refine integral_congr_ae ?_
          filter_upwards [hae, hp.k₂_int] with ω hω h2
          have := bpzCutChaos_isFiniteMeasure P Xc γ n ω
          have := hp.hM.1 ω
          rw [← hω, bpz_cutoff_sym_identity hd.phi_cont.measurable hd.ρ_meas
            (hd.measurable_cutWeight n) hd.k₂_meas (fun x => (hC ..).1) (fun x => (hC ..).2) h2 v])

end BPZLimitData

end DOZZ.Proofs

end
