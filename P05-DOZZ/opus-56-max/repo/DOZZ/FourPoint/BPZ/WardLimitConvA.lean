module

public import DOZZ.FourPoint.BPZ.WardLimitBounds
public import DOZZ.FourPoint.BPZ.WardLimitKernel
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.BPZ.WardStar
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
  {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

theorem bpz_hasCompactSupport_of_ball {f : ℂ → ℝ} {R : ℝ} (hf : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => hf x (by
    simp_all)

namespace BPZLimitData

theorem rho_k₂_cont (hd : BPZLimitData γ q δ ρ kt k₂ φ D) : Continuous fun y => ρ y * k₂ y := by
  rw [show (fun y => ρ y * k₂ y) = fun y =>  ρ y * kt y  * normPlus y ^ (4 + γ ^ 2 * q) by grind [hd.k₂_eq]]
  exact hd.ρkt_cont.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
    (bpz_normPlus_pos x).ne')

theorem rho_zero_of_norm (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∃ R , 0 ≤ R ∧ ∀ y, R < ‖y‖ → ρ y = 0 := by
  obtain ⟨R, hR⟩ := hd.ρ_bdd
  exact ⟨max R 0, by positivity, fun y hy => hR y (lt_of_le_of_lt (by simp) hy)⟩

theorem phi_zero_of_rho_zero (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {x : ℂ} (hx : ρ x = 0) :
    φ x = 0 := by
  by_contra h
  rw [hd.rho_eq_one (subset_tsupport φ h)] at hx
  grind

theorem measurable_cutWeight (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (r : ℝ) :
    Measurable (bpzWardCutWeight γ q r kt) := (hd.kt_meas.mul (bpz_measurable_normPlus.pow_const _)).mul
                                          (Real.measurable_exp.comp ((continuous_bpzPin r).measurable.const_mul _))

/-- The cutoff part of the mixed mass converges. -/
theorem conv_cut (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ y, ρ y * bpzWardCutWeight γ q n kt y ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ y, ρ y * k₂ y ∂M ω) := by
  have  := hp.hX.1
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨R, hR0, hR⟩ := hd.rho_zero_of_norm
  refine (bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc).tendstoInMeasure_random_test _
    _
    (fun n => (hd.ρ_meas.comp measurable_snd).mul ((hd.measurable_cutWeight n).comp measurable_snd))
    ((hd.ρ_meas.comp measurable_snd).mul (hd.k₂_meas.comp measurable_snd)) hR0
     measurable_const (fun _ => (show 0 < K + 1 by linarith).le)
    (fun n => Eventually.of_forall fun _ => (show ∀ (n : ℕ) y, |ρ y * bpzWardCutWeight γ q n kt y| ≤ K + 1 by
      intro n y
      by_cases hy : ρ y = 0
      · grind
      · have hw0 : 0 ≤ bpzWardCutWeight γ q n kt y := by
          unfold bpzWardCutWeight
          have := hd.kt_nonneg y
          have := Real.rpow_nonneg (bpz_normPlus_pos y).le (4 : ℝ)
          positivity
        rw [abs_of_nonneg (mul_nonneg (hd.ρ_nonneg y) hw0)]
        exact (mul_le_mul (hd.ρ_le_one y) (hK n (Nat.cast_nonneg n) y hy).1 hw0 zero_le_one).trans (by linarith)) n)
    (Eventually.of_forall fun _ => (by
      intro y
      by_cases hy : ρ y = 0
      · grind
      · have h2 := (hK 0 le_rfl y hy).2
        rw [← hd.k₂_eq] at h2
        rw [abs_of_nonneg (mul_nonneg (hd.ρ_nonneg y) (hd.k₂_nonneg y))]
        exact (mul_le_mul (hd.ρ_le_one y) h2 (hd.k₂_nonneg y) zero_le_one).trans (by linarith)))
    (fun n _ y hy => by grind)
    (fun _ y hy => by grind) ?_ ?_
  · intro ε hε
    obtain ⟨δ', hδ', h⟩ := bpz_unifCont_of_compact hd.rho_k₂_cont
      (bpz_hasCompactSupport_of_ball (R := R) fun y hy => by grind)
      (ε * (K + 1)) (by positivity)
    grind [Eventually.of_forall]
  · intro ε hε
    filter_upwards [hd.cutWeight_tendsto (ε * (K + 1)) (by positivity)] with n hn
    refine Eventually.of_forall fun _ y => ?_
    by_cases hy : ρ y = 0
    · rw [hy, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
    · have h := hn y hy
      rw [← hd.k₂_eq] at h
      rw [← mul_sub, abs_mul, abs_of_nonneg (hd.ρ_nonneg y)]
      exact (mul_le_mul (hd.ρ_le_one y) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end BPZLimitData

theorem bpz_fderiv_mul_zero_of_notMem {φ kt : ℂ → ℝ} (v : ℂ) {x : ℂ}
    (hx : x ∉ tsupport φ) : fderiv ℝ (fun x => φ x * kt x) x v = 0 := by
  have : fderiv ℝ (fun x => φ x * kt x) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx ((tsupport_fderiv_subset ℝ).trans
       tsupport_mul_subset_left  h)
  grind

namespace BPZLimitData

theorem continuous_fderiv_apply (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    Continuous fun x => fderiv ℝ (fun x => φ x * kt x) x v :=
  (hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The left integral converges. -/
theorem conv_left (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, bpzWardLeftWeight γ q n kt φ v x ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 + γ ^ 2 * q) ∂M ω) := by
  have  := hp.hX.1
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨c, hc, hck⟩ := hd.kt_pos
  set f' : ℂ → ℝ := fun x => fderiv ℝ (fun x => φ x * kt x) x v with hf'
  have hf'c : Continuous f' := hd.continuous_fderiv_apply v
  obtain ⟨Rφ, hRφ⟩ := hd.φ_compact.isCompact.isBounded.exists_norm_le
  set R : ℝ := max Rφ 0 with hRdef
  have hf's x : R < ‖x‖ → f' x = 0 := fun hx => bpz_fderiv_mul_zero_of_notMem v fun h =>
by grind
  obtain ⟨B₁, hB₁⟩ := hf'c.bounded_above_of_compact_support (bpz_hasCompactSupport_of_ball hf's)
  set A : ℝ := max B₁ 0 / c * K with hA
  have hA0 : 0 ≤ A := by positivity
  have hV : 0 < A + 1 := by linarith
  -- the relation with the cutoff weights on the support of `φ`
  have hrel r x : x ∈ tsupport φ →
      bpzWardLeftWeight γ q r kt φ v x = f' x / kt x * bpzWardCutWeight γ q r kt x := by
    intro hx
    unfold bpzWardLeftWeight bpzWardCutWeight
    grind
  have hrel₀ : ∀ x, x ∈ tsupport φ →
      f' x * normPlus x ^ (4 + γ ^ 2 * q) = f' x / kt x * (kt x * normPlus x ^ (4 + γ ^ 2 * q)) := by
    grind
  have hratio x : x ∈ tsupport φ → |f' x / kt x| ≤ max B₁ 0 / c := by
    intro hx
    have hkt : 0 < kt x := lt_of_lt_of_le hc (hck x hx)
    rw [abs_div, abs_of_pos hkt, div_le_div_iff₀ hkt hc]
    bound
  have hg₀c : Continuous fun x => _ * normPlus x ^ (4 + γ ^ 2 * q) :=
    hf'c.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl (bpz_normPlus_pos x).ne')
  refine (bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc).tendstoInMeasure_random_test _
    (fun _ x => f' x * normPlus x ^ (4 + γ ^ 2 * q))
    (fun n => ((show ∀ n : ℕ, Measurable (bpzWardLeftWeight γ q n kt φ v) by
      intro n
      exact (hf'c.measurable.mul (bpz_measurable_normPlus.pow_const _)).mul
        (Real.measurable_exp.comp ((continuous_bpzPin _).measurable.const_mul _))) n).comp measurable_snd) (hg₀c.measurable.comp measurable_snd) (le_max_right _ _)
     measurable_const (fun _ => hV.le)
    (fun n => Eventually.of_forall fun _ => (show ∀ (n : ℕ) x, |bpzWardLeftWeight γ q n kt φ v x| ≤ A + 1 by
      intro n x
      by_cases hx : x ∈ tsupport φ
      · rw [hrel n x hx, abs_mul]
        have hw0 : 0 ≤ bpzWardCutWeight γ q n kt x := by
          unfold bpzWardCutWeight
          have := hd.kt_nonneg x
          have := Real.rpow_nonneg (bpz_normPlus_pos x).le (4 : ℝ)
          positivity
        rw [abs_of_nonneg hw0]
        exact (mul_le_mul (hratio x hx) (hK n (Nat.cast_nonneg n) x (by rw [hd.rho_eq_one hx]; positivity)).1 hw0 (by positivity)).trans (by linarith)
      · unfold bpzWardLeftWeight
        rw [bpz_fderiv_mul_zero_of_notMem v hx]
        simp
        exact hV.le) n)
    (Eventually.of_forall fun _ => (by
      intro x
      by_cases hx : x ∈ tsupport φ
      · rw [hrel₀ x hx, abs_mul]
        have hw0 : 0 ≤ kt x * normPlus x ^ (4 + γ ^ 2 * q) :=
          mul_nonneg (hd.kt_nonneg x) (Real.rpow_nonneg (bpz_normPlus_pos x).le _)
        rw [abs_of_nonneg hw0]
        exact (mul_le_mul (hratio x hx) (hK 0 le_rfl x (by rw [hd.rho_eq_one hx]; exact one_ne_zero)).2 hw0 (by positivity)).trans (by linarith)
      · rw [show f' x = 0 from bpz_fderiv_mul_zero_of_notMem v hx, zero_mul, abs_zero]
        exact hV.le))
    (fun n _ x hx => by
      unfold bpzWardLeftWeight
      rw [show fderiv ℝ (fun x => φ x * kt x) x v = 0 from hf's x hx]
      simp)
    (fun _ x hx => by rw [hf's x hx, zero_mul]) ?_ ?_
  · intro ε hε
    obtain ⟨δ', hδ', h⟩ := bpz_unifCont_of_compact hg₀c
      (bpz_hasCompactSupport_of_ball  fun x hx => by
        rw [hf's x hx, zero_mul])
      (ε * (A + 1)) (by positivity)
    grind [Eventually.of_forall]
  · intro ε hε
    have hεc : 0 < ε * (A + 1) / (max B₁ 0 / c + 1) := by positivity
    filter_upwards [hd.cutWeight_tendsto _ hεc] with n hn
    refine Eventually.of_forall fun _ x => ?_
    by_cases hx : x ∈ tsupport φ
    · have hρ1 : ρ x ≠ 0 := by simp [hd.rho_eq_one hx]
      rw [hrel n x hx, hrel₀ x hx, ← mul_sub, abs_mul]
      have h1 := hratio x hx
      calc _
          ≤ (max B₁ 0 / c + 1) * (ε * (A + 1) / (max B₁ 0 / c + 1)) :=
            mul_le_mul (by linarith) (hn x hρ1) (abs_nonneg _) (by positivity)
        _ = ε * (A + 1) := by field_simp
    · simp only [bpzWardLeftWeight, hf', bpz_fderiv_mul_zero_of_notMem v hx, zero_mul, sub_zero, abs_zero]
      positivity

end BPZLimitData

end DOZZ.Proofs

end
