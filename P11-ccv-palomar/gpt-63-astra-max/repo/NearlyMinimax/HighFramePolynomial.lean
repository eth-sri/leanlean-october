module

public import NearlyMinimax.HighObservationLaw
public import NearlyMinimax.AnchoredFeatures
public import RoughRegime.CombinedAnalytic

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Smooth compact normalized lattice windows for the high-smoothness prior.
The denominator is an actual locally finite sum of integer translates. -/

open Function
open scoped ContDiff

attribute [local instance] Classical.propDecidable

def highWindowBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def highWindowSeed : ℝ → ℝ := highWindowBump

theorem highWindowSeed_contDiff : ContDiff ℝ ∞ highWindowSeed :=
  highWindowBump.contDiff

section
variable (x : ℝ)

theorem highWindowSeed_eq_zero (hx : 3 / 4 ≤ |x|) : highWindowSeed x = 0 := by
  apply highWindowBump.zero_of_le_dist
  simpa [Real.dist_eq, highWindowBump] using hx

/-- Any family of unit-radius integer translates is locally finite. -/
theorem integerTranslate_locallyFinite (g : ℝ → ℝ)
    (hg : ∀ x, 1 ≤ |x| → g x = 0) :
    LocallyFinite (fun j : ℤ => support (fun x : ℝ => g (x - j))) := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  apply (finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset
  intro j hj
  obtain ⟨y, hy, hnear⟩ := hj
  have hdist : |y - j| < 1 := by
    by_contra h
    exact hy (hg _ (not_lt.mp h))
  have hfloor := Int.floor_le x
  have hceil := Int.lt_floor_add_one x
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    grind
  · apply (Int.cast_le (R := ℝ)).mp
    grind

def highWindowEnergy : ℝ := ∑ᶠ j : ℤ, highWindowSeed (x - j) ^ 2

end

theorem highWindowEnergy_locallyFinite :
    LocallyFinite (fun j : ℤ => support (fun x : ℝ => highWindowSeed (x - j) ^ 2)) := by
  apply integerTranslate_locallyFinite (fun x => highWindowSeed x ^ 2)
  intro x hx
  rw [highWindowSeed_eq_zero x (by linarith)]
  norm_num

theorem highWindowEnergy_contDiff : ContDiff ℝ ∞ highWindowEnergy := by
  unfold highWindowEnergy
  apply ContMDiff.contDiff
  apply contMDiff_finsum _ highWindowEnergy_locallyFinite
  intro j
  apply ContDiff.contMDiff
  exact (highWindowSeed_contDiff.comp (contDiff_id.sub contDiff_const)).pow 2

section
variable (x : ℝ)

theorem highWindowEnergy_lower : 1 ≤ highWindowEnergy x := by
  let j := ⌊x + 1 / 2⌋
  have hj0 := Int.floor_le (x + 1 / 2)
  have hj1 := Int.lt_floor_add_one (x + 1 / 2)
  have hone : highWindowSeed (x - j) = 1 := by
    apply highWindowBump.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq, highWindowBump] using abs_le.mpr ⟨by linarith,
        by linarith⟩
  simpa [highWindowEnergy, hone] using single_le_finsum j (highWindowEnergy_locallyFinite.point_finite x)
      (fun z : ℤ => sq_nonneg (highWindowSeed (x - z)))

theorem highWindowEnergy_pos : 0 < highWindowEnergy x :=
  lt_of_lt_of_le (by norm_num) (highWindowEnergy_lower x)

theorem highWindowEnergy_integer_periodic (k : ℤ) :
    highWindowEnergy (x + k) = highWindowEnergy x := by
  unfold highWindowEnergy
  refine Eq.trans ?_ (finsum_comp (g := fun j : ℤ => highWindowSeed (x - j) ^ 2)
    (fun j : ℤ => j - k) (by
    constructor
    · intro i j h
      linarith
    · intro j
      exact ⟨j + k, by simp⟩))
  grind

def highWindowProfile : ℝ := highWindowSeed x / Real.sqrt (highWindowEnergy x)

end

theorem highWindowProfile_contDiff : ContDiff ℝ ∞ highWindowProfile := highWindowSeed_contDiff.div
    (highWindowEnergy_contDiff.sqrt (fun x => (highWindowEnergy_pos x).ne'))
    (fun x => (Real.sqrt_pos.mpr (highWindowEnergy_pos x)).ne')

section
variable {x : ℝ}

theorem highWindowProfile_nonneg : 0 ≤ highWindowProfile x :=
  div_nonneg (highWindowBump.nonneg) (Real.sqrt_nonneg _)

theorem highWindowProfile_eq_zero (hx : 3 / 4 ≤ |x|) :
    highWindowProfile x = 0 := by
  simp [highWindowProfile, highWindowSeed_eq_zero x hx]

end

theorem highWindowProfile_locallyFinite :
    LocallyFinite (fun j : ℤ => support (fun x : ℝ => highWindowProfile (x - j))) := by
  apply integerTranslate_locallyFinite highWindowProfile
  intro x hx
  exact highWindowProfile_eq_zero (by linarith)

section
variable (d : ℕ)

/-- Tensor profile supported strictly inside the manuscript's chart Q. -/
def highWindowTensor (x : Covariate d) : ℝ :=
  ∏ i, highWindowProfile (x i)

theorem highWindowTensor_contDiff : ContDiff ℝ ∞ (highWindowTensor d) := by
  apply contDiff_prod
  intro i hi
  exact highWindowProfile_contDiff.comp (contDiff_apply ℝ ℝ i)

theorem highWindowTensor_support_bound {d : ℕ} {x : Covariate d}
    (hx : highWindowTensor d x ≠ 0) : ∀ i, |x i| < 3 / 4 := by
  intro i
  by_contra hi
  apply hx
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (highWindowProfile_eq_zero (not_lt.mp hi))

theorem highWindowTensor_hasCompactSupport : HasCompactSupport (highWindowTensor d) := by
  apply (isCompact_closedBall (0 : Covariate d) (3 / 4 : ℝ)).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)).mpr
  intro i
  simpa only [Real.norm_eq_abs] using (highWindowTensor_support_bound hx i).le

end

section
variable (d : ℕ) {k : ℕ} (hk : 2 ≤ k) (j : ZMod k) (x : ℝ)

/-- A finite-period window is the actual sum over its integer residue class. -/
def highPeriodicWindow : ℝ :=
  ∑ᶠ z : ℤ, if (z : ZMod k) = j then highWindowProfile ((k : ℝ) * x - z) else 0

theorem highPeriodicWindow_locallyFinite :
    LocallyFinite (fun z : ℤ => support (fun x : ℝ =>
      if (z : ZMod k) = j then highWindowProfile ((k : ℝ) * x - z) else 0)) := by
  apply (highWindowProfile_locallyFinite.preimage_continuous
    (continuous_const.mul continuous_id)).subset
  intro z x hx
  by_cases hz : (z : ZMod k) = j
  · simpa [hz] using hx
  · simp [hz] at hx

theorem highPeriodicWindow_contDiff :
    ContDiff ℝ ∞ (highPeriodicWindow j) := by
  unfold highPeriodicWindow
  apply ContMDiff.contDiff
  apply contMDiff_finsum _ (highPeriodicWindow_locallyFinite j)
  intro z
  apply ContDiff.contMDiff
  by_cases hz : (z : ZMod k) = j
  · simp only [if_pos hz]
    exact highWindowProfile_contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  · simp only [if_neg hz]
    exact contDiff_const

variable {j x}

theorem highPeriodicWindow_nonneg :
    0 ≤ highPeriodicWindow j x := by
  apply finsum_nonneg
  intro z
  split_ifs
  · exact highWindowProfile_nonneg
  order

include hk in
theorem highPeriodicWindow_support_subsingleton :
    (support (fun z : ℤ => if (z : ZMod k) = j then
      highWindowProfile ((k : ℝ) * x - z) else 0)).Subsingleton := by
  intro z hz q hq
  have hzj : (z : ZMod k) = j := by
    by_contra h
    exact hz (by simp [h])
  have hqj : (q : ZMod k) = j := by
    by_contra h
    exact hq (by simp [h])
  have hzd : |(k : ℝ) * x - z| < 3 / 4 := by
    by_contra h
    exact hz (by simp [highWindowProfile_eq_zero (not_lt.mp h)])
  have hqd : |(k : ℝ) * x - q| < 3 / 4 := by
    by_contra h
    exact hq (by simp [highWindowProfile_eq_zero (not_lt.mp h)])
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z q k).mp
      (hzj.trans hqj.symm)
  have hdiff : |(q : ℝ) - z| < 3 / 2 := by
    have h1 := abs_lt.mp hzd
    have h2 := abs_lt.mp hqd
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdiffZ : |q - z| < (2 : ℤ) := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith
  have hkZ : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hl0 : l = 0 := by
    by_contra h
    have habsl : (1 : ℤ) ≤ |l| := by
      have hpos := abs_pos.mpr h
      omega
    have hm : (2 : ℤ) ≤ |(k : ℤ) * l| := by
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ k)]
      nlinarith
    rw [← hl] at hm
    omega
  grind

theorem finsum_sq_of_subsingleton_support {f : ℤ → ℝ} (hs : (support f).Subsingleton) :
    (∑ᶠ z, f z) ^ 2 = ∑ᶠ z, f z ^ 2 := by
  by_cases hn : ∃ z, f z ≠ 0
  · obtain ⟨z, hz⟩ := hn
    have hzero : ∀ q, q ≠ z → f q = 0 := by
      intro q hq
      by_contra h
      solve_by_elim
    rw [finsum_eq_single f z hzero, finsum_eq_single (fun q => f q ^ 2) z
      (fun q hq => by simp [*])]
  · have hzero : ∀ z, f z = 0 := by simpa using hn
    simp [*]

theorem highPeriodicWindow_sq_partition [NeZero k] (hk : 2 ≤ k) {x : ℝ} :
    (∑ j : ZMod k, highPeriodicWindow j x ^ 2) = 1 := by
  have hs (j : ZMod k) : highPeriodicWindow j x ^ 2 =
      ∑ᶠ z : ℤ, if (z : ZMod k) = j then highWindowProfile ((k : ℝ) * x - z) ^ 2 else 0 := by
    rw [highPeriodicWindow, finsum_sq_of_subsingleton_support
      (highPeriodicWindow_support_subsingleton hk)]
    simp
  simp only [hs]
  rw [sum_finsum_comm]
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    let x := (↑k) * x
    have hE := (highWindowEnergy_pos x).ne'
    refine Eq.trans ?_ <| Eq.trans (finsum_mul (fun j : ℤ => highWindowSeed (x - j) ^ 2) _).symm
      (mul_inv_cancel₀ hE)
    apply finsum_congr
    intro j
    have hp : highWindowEnergy (x - j) = highWindowEnergy x := by
      simpa [sub_eq_add_neg] using highWindowEnergy_integer_periodic x (-j)
    rw [highWindowProfile, div_pow, hp, Real.sq_sqrt (highWindowEnergy_pos x).le]
    rfl
  · intro j hj
    apply (highPeriodicWindow_locallyFinite j).point_finite x |>.subset
    simp

theorem highPeriodicWindow_support_lift
    (hx : highPeriodicWindow j x ≠ 0) :
    ∃ z : ℤ, (z : ZMod k) = j ∧ |(k : ℝ) * x - z| < 3 / 4 := by
  have hterm : ∃ z : ℤ, (if (z : ZMod k) = j then
      highWindowProfile ((k : ℝ) * x - z) else 0) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (by simp only [highPeriodicWindow, h, finsum_zero])
  obtain ⟨z, hz⟩ := hterm
  refine ⟨z, ?_, ?_⟩
  · grind
  · by_contra h
    exact hz (by simp [highWindowProfile_eq_zero (not_lt.mp h)])

variable (k)

abbrev HighWindowLabels := Fin d → ZMod k

end

variable {d k : ℕ} (j : HighWindowLabels d k) (x : Covariate d)

/-- The actual finite periodic squared partition in d dimensions. -/
def highPeriodicTensor : ℝ :=
  ∏ i, highPeriodicWindow (j i) (x i)

theorem highPeriodicTensor_contDiff :
    ContDiff ℝ ∞ (highPeriodicTensor j) := by
  apply contDiff_prod
  intro i hi
  exact (highPeriodicWindow_contDiff (j i)).comp (contDiff_apply ℝ ℝ i)

theorem highPeriodicTensor_nonneg :
    0 ≤ highPeriodicTensor j x :=
  Finset.prod_nonneg (fun i _ => highPeriodicWindow_nonneg)

theorem highPeriodicTensor_le_one [NeZero k] (hk : 2 ≤ k)
    {j : HighWindowLabels d k} {x : Covariate d} : highPeriodicTensor j x ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro i hi
    exact highPeriodicWindow_nonneg
  · intro i hi
    let j := j i
    let x := x i
    have hsq : highPeriodicWindow j x ^ 2 ≤ 1 := by
      rw [← highPeriodicWindow_sq_partition hk]
      exact Finset.single_le_sum (fun z _ => sq_nonneg (highPeriodicWindow z x))
        (Finset.mem_univ j)
    nlinarith

theorem highPeriodicTensor_sq_partition [NeZero k] (hk : 2 ≤ k)
    {x : Covariate d} : (∑ j : HighWindowLabels d k, highPeriodicTensor j x ^ 2) = 1 := by
  simp only [highPeriodicTensor, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i (j : ZMod k) => highPeriodicWindow j (x i) ^ 2)]
  simp only [highPeriodicWindow_sq_partition hk, Finset.prod_const_one]

/-- Around every point, a periodized window agrees with one compact chart
profile, including points where the window is zero. -/
theorem highPeriodicWindow_eventuallyEq_single [NeZero k] (hk : 4 ≤ k)
    {j : ZMod k} (x : ℝ) :
    ∃ z : ℤ, (z : ZMod k) = j ∧ highPeriodicWindow j =ᶠ[𝓝 x]
      (fun y => highWindowProfile ((k : ℝ) * y - z)) := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  let l := ⌊x - (j.val : ℝ) / k + 1 / 2⌋
  let z := (j.val : ℤ) + (k : ℤ) * l
  have hzj : (z : ZMod k) = j := by simp [z, ZMod.natCast_zmod_val]
  have hdiv : (k : ℝ) * ((j.val : ℝ) / k) = j.val := by field_simp
  have hclose : |(k : ℝ) * x - z| ≤ (k : ℝ) / 2 := by
    dsimp [z]
    push_cast
    apply abs_le.mpr
    dsimp [l]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (Int.floor_le (x - (j.val : ℝ) / k + 1 / 2)) hk0.le,
      mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x - (j.val : ℝ) / k + 1 / 2)) hk0]
  refine ⟨z, hzj, ?_⟩
  have hradius : 0 < 1 / (4 * (k : ℝ)) := by positivity
  filter_upwards [Metric.ball_mem_nhds x hradius] with y hy
  have hxy : |(k : ℝ) * y - (k : ℝ) * x| < 1 / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos hk0]
    have h := mul_lt_mul_of_pos_left (by
        simpa only [Metric.mem_ball, Real.dist_eq] using hy) hk0
    grind
  rw [highPeriodicWindow, finsum_eq_single _ z]
  · simp [*]
  · intro q hq
    by_cases hqj : (q : ZMod k) = j
    · simp only [hqj, ite_true]
      apply highWindowProfile_eq_zero
      by_contra hdist
      have hqclose : |(k : ℝ) * y - q| < 3 / 4 := not_le.mp hdist
      obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z q k).mp
          (hzj.trans hqj.symm)
      have hb0 : b ≠ 0 := by
        intro hb0
        simp only [hb0, mul_zero] at hb
        exact hq (by omega)
      have habs : (1 : ℤ) ≤ |b| := by
        have hpos := abs_pos.mpr hb0
        omega
      have hsepZ : (k : ℤ) ≤ |q - z| := by
        rw [hb, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ k)]
        nlinarith
      have hsep : (k : ℝ) ≤ |(q : ℝ) - z| := by exact_mod_cast hsepZ
      have htri : |(q : ℝ) - z| ≤ |(k : ℝ) * y - q| +
          |(k : ℝ) * y - (k : ℝ) * x| + |(k : ℝ) * x - z| := by
        calc
          _ = |(q - (k : ℝ) * y) + ((k : ℝ) * y - (k : ℝ) * x) +
              ((k : ℝ) * x - z)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ |q - (k : ℝ) * y| + |(k : ℝ) * y - (k : ℝ) * x| +
              |(k : ℝ) * x - z| := by
                gcongr
                exact abs_add_le _ _
          _ = _ := by rw [abs_sub_comm (q : ℝ) ((k : ℝ) * y)]
      linarith
    simp [*]

theorem highWindowTensor_tsupport_bound {d : ℕ} {x : Covariate d}
    (hx : x ∈ tsupport (highWindowTensor d)) : ∀ i, |x i| ≤ 3 / 4 := by
  have hsub : tsupport (highWindowTensor d) ⊆ Metric.closedBall (0 : Covariate d) (3 / 4 : ℝ) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)).mpr
    intro i
    simpa only [Real.norm_eq_abs] using (highWindowTensor_support_bound hy i).le
  have hnorm := hsub hx
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hnorm
  solve_by_elim

theorem integer_close_three_quarters {t : ℝ} {z : ℤ} (hz : |t - z| ≤ 3 / 4) :
    z = ⌊t⌋ ∨ z = ⌊t⌋ + 1 := by
  have hf := Int.floor_le t
  have hc := Int.lt_floor_add_one t
  have hclose := abs_le.mp hz
  have hlo : ⌊t⌋ ≤ z := by
    by_contra h
    have hcast : (z : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast (by omega : z + 1 ≤ ⌊t⌋)
    linarith
  have hhi : z ≤ ⌊t⌋ + 1 := by
    by_contra h
    have hcast : (⌊t⌋ : ℝ) + 2 ≤ z := by exact_mod_cast (by omega : ⌊t⌋ + 2 ≤ z)
    linarith
  omega

variable (k)

def highActiveLabelBox : Finset (HighWindowLabels d k) :=
  Fintype.piFinset (fun r => {((⌊(k : ℝ) * x r⌋ : ℤ) : ZMod k),
    ((⌊(k : ℝ) * x r⌋ + 1 : ℤ) : ZMod k)})

end

section
/-! Resolution-independent derivative and Hölder estimates for actual
periodic window fields. -/

open scoped ContDiff

attribute [local instance] Classical.propDecidable

/-- Combining the uniform derivative bound and the next-derivative
Lipschitz bound preserves the fractional exponent, uniformly in resolution. -/
theorem holder_of_scaled_sup_and_lipschitz {k r A α q : ℝ}
    (hk : 0 < k) (hr : 0 ≤ r) (hA : 0 ≤ A) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsup : q ≤ 2 * A * k ^ (-α))
    (hlip : q ≤ A * k ^ (1 - α) * r) :
    q ≤ 2 * A * r ^ α := by
  by_cases hr0 : r = 0
  · subst r
    simpa only [mul_zero, Real.zero_rpow hα0.ne'] using hlip
  by_cases hkr : k * r ≤ 1
  · have hp :=
      Real.rpow_le_one (mul_nonneg hk.le hr) hkr (sub_nonneg.mpr hα1)
    have hid : k ^ (1 - α) * r = (k * r) ^ (1 - α) * r ^ α := by
      rw [Real.mul_rpow hk.le hr, mul_assoc, ← Real.rpow_add (lt_of_le_of_ne hr (Ne.symm hr0))]
      simp only [sub_add_cancel, Real.rpow_one]
    have hsmall : A * k ^ (1 - α) * r ≤ A * r ^ α := by
      calc
        _ = A * ((k * r) ^ (1 - α) * r ^ α) := by rw [← hid]; ring
        _ ≤ A * (1 * r ^ α) := by gcongr
        _ = _ := by ring
    have hpositive : 0 ≤ A * r ^ α := mul_nonneg hA (Real.rpow_nonneg hr _)
    linarith
  · have hkinv : k ^ (-α) ≤ r ^ α := by
      rw [Real.rpow_neg hk.le, ← one_div]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hk α)).mpr
      simpa only [Real.mul_rpow hk.le hr, one_mul, mul_comm] using Real.one_le_rpow (le_of_not_ge hkr) hα0.le
    nlinarith

variable {d : ℕ} {C : ModelConstants d} (U : Set (Covariate d)) {F : Covariate d → ℝ}
  (hF : ContDiff ℝ ∞ F) {k A : ℝ} (hk : 1 ≤ k) (hA : 0 ≤ A)
  (hbound : ∀ q ≤ C.order + 1, ∀ x,
      ‖iteratedFDeriv ℝ q F x‖ ≤ A * k ^ ((q : ℝ) - C.smoothness)) {γ : Fin d → ℕ}
  (x : Covariate d)

theorem multiIndexBasis_norm (j : Fin (∑ r, γ r)) :
    ‖multiIndexBasis γ j‖ = 1 := by
  simp [multiIndexBasis, wordBasis, Pi.norm_single]

include hF

theorem multiPartial_norm_le_iterated :
    |multiPartial F γ x| ≤ ‖iteratedFDeriv ℝ (∑ r, γ r) F x‖ := by
  rw [multiPartial_eq_iteratedFDeriv isOpen_univ
    (hF.of_le (by simp)).contDiffOn γ le_rfl (mem_univ x)]
  simpa only [Real.norm_eq_abs, multiIndexBasis_norm, Finset.prod_const_one, mul_one] using (iteratedFDeriv ℝ (∑ r, γ r) F x).le_opNorm (multiIndexBasis γ)

omit hF

include hF hk hA hbound

/-- The actual scaled Fréchet bounds imply the manuscript's sorted mixed
partial bounds and top-order Euclidean Hölder modulus. -/
theorem mixed_bounds_of_scaled_derivatives :
    (∀ γ : Fin d → Fin (C.order + 1), (∑ r, (γ r).val) ≤ C.order → ∀ x,
      |multiPartial F (fun r => (γ r).val) x| ≤ A) ∧
    (∀ γ : Fin d → Fin (C.order + 1), (∑ r, (γ r).val) = C.order → ∀ x y,
      |multiPartial F (fun r => (γ r).val) x - multiPartial F (fun r => (γ r).val) y| ≤
        (2 * A) * euclideanNorm (x - y) ^ C.alpha) := by
  constructor
  · intro γ hγ x
    apply (multiPartial_norm_le_iterated hF x).trans
    apply (hbound _ (by omega) x).trans
    have hcast : ((∑ r, (γ r).val : ℕ) : ℝ) ≤ C.order := by exact_mod_cast hγ
    have hp : k ^ (((∑ r, (γ r).val : ℕ) : ℝ) - C.smoothness) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk (by linarith [C.order_lt])
    nlinarith
  · intro γ hγ x y
    have hsup (z : Covariate d) : ‖iteratedFDeriv ℝ C.order F z‖ ≤ A * k ^ (-C.alpha) := by
      have he : (C.order : ℝ) - C.smoothness = -C.alpha := by unfold ModelConstants.alpha; ring
      grind
    have hsmall : ‖iteratedFDeriv ℝ C.order F x - iteratedFDeriv ℝ C.order F y‖ ≤
        A * k ^ (1 - C.alpha) * ‖x - y‖ := by
      have hfFinite : ContDiff ℝ (C.order + 1) F := hF.of_le (by simp)
      refine Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z (_hz : z ∈ (univ : Set (Covariate d))) =>
          hfFinite.contDiffAt.differentiableAt_iteratedFDeriv
            (by exact_mod_cast Nat.lt_succ_self C.order))
        (fun z _ => ?_) convex_univ (mem_univ y) (mem_univ x)
      rw [norm_fderiv_iteratedFDeriv]
      have he : ((C.order + 1 : ℕ) : ℝ) - C.smoothness = 1 - C.alpha := by
        unfold ModelConstants.alpha
        push_cast
        ring
      grind
    have hh := holder_of_scaled_sup_and_lipschitz
      (lt_of_lt_of_le (by norm_num) hk) (norm_nonneg _) hA C.alpha_pos C.alpha_le_one ((norm_sub_le _ _).trans (by grind)) hsmall
    let γ' := fun r => (γ r).val
    have heval :
        |multiPartial F γ' x - multiPartial F γ' y| ≤
          ‖iteratedFDeriv ℝ (∑ r, γ' r) F x - iteratedFDeriv ℝ (∑ r, γ' r) F y‖ := by
      rw [multiPartial_eq_iteratedFDeriv isOpen_univ
        (hF.of_le (by simp)).contDiffOn γ' le_rfl (mem_univ x),
        multiPartial_eq_iteratedFDeriv isOpen_univ
        (hF.of_le (by simp)).contDiffOn γ' le_rfl (mem_univ y)]
      simpa only [ContinuousMultilinearMap.sub_apply, Real.norm_eq_abs, multiIndexBasis_norm,
        Finset.prod_const_one, mul_one] using (iteratedFDeriv ℝ (∑ r, γ' r) F x -
            iteratedFDeriv ℝ (∑ r, γ' r) F y).le_opNorm (multiIndexBasis γ')
    rw [hγ] at heval
    exact (heval.trans hh).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by
          apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
          intro r
          simpa only [Real.norm_eq_abs, euclideanNorm] using abs_coordinate_le_euclideanNorm) C.alpha_pos.le)
      (by positivity))

theorem holderNorm_of_scaled_derivatives :
    holderNorm U F C.order C.alpha ≤
      ENNReal.ofReal ((((C.order + 1 : ℕ) : ℝ) ^ d + 2) * A) := by
  obtain ⟨hs, hm⟩ := mixed_bounds_of_scaled_derivatives hF hk hA hbound
  let L := 2 * A
  have hh :
      holderNorm U F C.order C.alpha ≤ ENNReal.ofReal (((C.order + 1 : ℕ) : ℝ) ^ d * A + L) := by
    have hsum : (∑ γ : Fin d → Fin (C.order + 1),
        if (∑ i, (γ i).val) ≤ C.order then
          derivativeSup U (multiPartial F (fun i => (γ i).val)) else 0) ≤
        ENNReal.ofReal (((C.order + 1 : ℕ) : ℝ) ^ d * A) := by
      calc
        _ ≤ ∑ _γ : Fin d → Fin (C.order + 1), ENNReal.ofReal A := by
          apply Finset.sum_le_sum
          intro γ hγ
          split_ifs with h
          · apply iSup_le
            intro x
            exact ENNReal.ofReal_le_ofReal (hs γ h x)
          · exact bot_le
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hA)]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hsem : (⨆ γ : Fin d → Fin (C.order + 1), if (∑ i, (γ i).val) = C.order then
        holderSeminorm U (multiPartial F (fun i => (γ i).val)) C.alpha else 0) ≤ ENNReal.ofReal L := by
      apply iSup_le
      intro γ
      split_ifs with h
      · apply iSup_le
        intro x
        apply iSup_le
        intro y
        by_cases hxy : (x : Covariate d) = y
        · simp [hxy]
        · simp only [ite_eq_right_iff.mpr (fun h => False.elim (hxy h))]
          apply ENNReal.ofReal_le_ofReal
          apply (div_le_iff₀ (Real.rpow_pos_of_pos
            (euclideanNorm_pos_of_ne_zero (sub_ne_zero.mpr hxy)) C.alpha)).mpr
          exact hm γ h x y
      · exact bot_le
    unfold holderNorm
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) hA) (by positivity)]
    gcongr
  convert hh using 1
  congr 1
  ring
end

section
/-! Degree-independent bounds for the manuscript's polynomial chart frame.
The factor 1/8 provides a fixed complex neighborhood at every real chart point. -/

open scoped ContDiff
open RoughRegime.ComplexDerivativeBridge

section
variable {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {m : ℕ} (u : Covariate d) (hu : ‖u‖ ≤ 1)
  {q : ℕ} (z : Fin d → ℂ)

def frameCoefficientL1 : ℝ :=
  ∑ β ∈ P.support, |P.coeff β|

theorem frameCoefficientL1_nonneg :
    0 ≤ frameCoefficientL1 P := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

def frameScaledPolynomial : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.bind₁ (fun r => MvPolynomial.C (1 / 8 : ℝ) * MvPolynomial.X r) P

theorem frameScaledPolynomial_eval (x : Covariate d) :
    MvPolynomial.eval x (frameScaledPolynomial P) = MvPolynomial.eval (fun r => x r / 8) P := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) x _ = MvPolynomial.eval₂Hom (RingHom.id ℝ) _ P
  rw [frameScaledPolynomial, MvPolynomial.eval₂Hom_bind₁]
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
  ring

theorem frameScaledPolynomial_complex_eval : MvPolynomial.eval z (complexify (frameScaledPolynomial P)) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun r => z r / 8) P := by
  rw [complexify, MvPolynomial.eval_map]
  change MvPolynomial.eval₂Hom Complex.ofRealHom z _ =
    MvPolynomial.eval₂Hom Complex.ofRealHom _ P
  rw [frameScaledPolynomial, MvPolynomial.eval₂Hom_bind₁]
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  change MvPolynomial.eval₂Hom Complex.ofRealHom (fun r => ((1 / 8 : ℝ) : ℂ) * z r) P = _
  have he : (fun r => ((1 / 8 : ℝ) : ℂ) * z r) = (fun r => z r / 8) := by
    funext r
    push_cast
    ring
  rw [he]

theorem frame_complex_eval_norm_le_l1
    (hz : ∀ r, ‖z r‖ ≤ 1) :
    ‖MvPolynomial.eval₂ Complex.ofRealHom z P‖ ≤ frameCoefficientL1 P := by
  rw [MvPolynomial.eval₂_eq']
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro β hβ
  rw [norm_mul]
  change ‖(P.coeff β : ℂ)‖ * ‖∏ r, z r ^ β r‖ ≤ |P.coeff β|
  rw [Complex.norm_real]
  have hp : ‖∏ r, z r ^ β r‖ ≤ 1 := by
    rw [norm_prod]
    apply Finset.prod_le_one₀
    · intro r hr
      exact norm_nonneg _
    · intro r hr
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz r)
  bound

include hu

theorem frameScaledPolynomial_complex_bound
    (hz : ‖z - (fun r => (u r : ℂ))‖ < 1) :
    ‖MvPolynomial.eval z (complexify (frameScaledPolynomial P))‖ ≤ frameCoefficientL1 P := by
  rw [frameScaledPolynomial_complex_eval]
  apply frame_complex_eval_norm_le_l1
  intro r
  have hcoord : ‖z r - (u r : ℂ)‖ < 1 := (norm_le_pi_norm
    (z - fun r => (u r : ℂ)) r).trans_lt hz
  have hucoord : ‖(u r : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real] using (norm_le_pi_norm u r).trans hu
  have hzcoord : ‖z r‖ ≤ 2 := by
    have htri := norm_sub_norm_le (z r) (u r : ℂ)
    linarith
  rw [norm_div]
  norm_num
  linarith

omit hu in
theorem frameScaledPolynomial_contDiff :
    ContDiff ℝ ∞ (fun x => MvPolynomial.eval x (frameScaledPolynomial P)) :=
  (RoughRegime.PolynomialDerivatives.polynomial_contDiff).of_le le_top

omit hu

/-- A bound for every derivative through a fixed order, independent of the
polynomial degree and the number of frame coefficients. -/
theorem frameScaledPolynomial_derivatives_bound
    (hq : q ≤ m) {u : Covariate d} (hu : ‖u‖ ≤ 1) :
    ‖iteratedFDeriv ℝ q (fun x => MvPolynomial.eval x (frameScaledPolynomial P)) u‖ ≤
      frameCoefficientL1 P * (m.factorial : ℝ) * (Real.exp 1) ^ m := by
  have hf : (q.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hq
  have hL1 := frameCoefficientL1_nonneg P
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  by_cases hq0 : q = 0
  · subst q
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have frameScaledPolynomial_value_bound :
        |MvPolynomial.eval u (frameScaledPolynomial P)| ≤ frameCoefficientL1 P := by
      have hc := frameScaledPolynomial_complex_bound P u hu (fun r => (u r : ℂ)) (by simp)
      rw [complexify, MvPolynomial.eval_map] at hc
      change ‖MvPolynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom ∘ u)
        (frameScaledPolynomial P)‖ ≤ frameCoefficientL1 P at hc
      rw [← MvPolynomial.eval₂_comp] at hc
      change ‖(MvPolynomial.eval u (frameScaledPolynomial P) : ℂ)‖ ≤ frameCoefficientL1 P at hc
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hc
    apply frameScaledPolynomial_value_bound.trans
    have hmfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hmexp : (1 : ℝ) ≤ (Real.exp 1) ^ m := one_le_pow₀ he
    have hh : (1 : ℝ) ≤ (m.factorial : ℝ) * (Real.exp 1) ^ m := by nlinarith
    nlinarith
  · have frameScaledPolynomial_derivative_bound :
        ‖iteratedFDeriv ℝ q (fun x => MvPolynomial.eval x (frameScaledPolynomial P)) u‖ ≤
          frameCoefficientL1 P * (q.factorial : ℝ) * (Real.exp 1) ^ q := by
      simpa only [div_one] using real_polynomial_derivative_norm_bound (by norm_num)
        (frameCoefficientL1_nonneg P) (frameScaledPolynomial_complex_bound P u hu) (Nat.pos_of_ne_zero hq0)
    apply frameScaledPolynomial_derivative_bound.trans
    gcongr

def highFrameProfile : ℝ :=
  highWindowTensor d u * MvPolynomial.eval u (frameScaledPolynomial P)

variable {P}

theorem highFrameProfile_contDiff :
    ContDiff ℝ ∞ (highFrameProfile P) :=
  (highWindowTensor_contDiff d).mul (frameScaledPolynomial_contDiff P)

theorem highFrameProfile_tsupport_subset :
    tsupport (highFrameProfile P) ⊆ tsupport (highWindowTensor d) :=
  tsupport_mul_subset_left (f := highWindowTensor d)
    (g := fun u => MvPolynomial.eval u (frameScaledPolynomial P))

end

/-- Fixed-order compact frame derivative bounds are uniform over all
polynomial degrees; only the coefficient ℓ¹ norm occurs. -/
theorem highFrameProfile_derivative_bound (d m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : MvPolynomial (Fin d) ℝ, ∀ q ≤ m, ∀ u : Covariate d,
      ‖iteratedFDeriv ℝ q (highFrameProfile P) u‖ ≤ K * frameCoefficientL1 P := by
  obtain ⟨B, hB0, hB⟩ := (highWindowTensor_hasCompactSupport d).exists_bound_iteratedFDeriv
    (highWindowTensor_contDiff d) m
  let B' := max B 1
  let Cp := (m.factorial : ℝ) * (Real.exp 1) ^ m
  let K := (2 : ℝ) ^ m * B' * Cp
  have hCp : 0 < Cp := by positivity
  have hK : 0 < K := by positivity
  refine ⟨K, hK, ?_⟩
  intro P q hq u
  have hL1 := frameCoefficientL1_nonneg P
  by_cases hu : u ∈ tsupport (highWindowTensor d)
  · have hder := norm_iteratedFDeriv_mul_le (highWindowTensor_contDiff d)
      (frameScaledPolynomial_contDiff P) u (n := q) (by simp)
    change ‖iteratedFDeriv ℝ q (highFrameProfile P) u‖ ≤ _ at hder
    calc
      _ ≤ _ := hder
      _ ≤ ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * B' *
          (frameCoefficientL1 P * Cp) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjq : j ≤ q := by grind
        have hjm := hjq.trans hq
        gcongr
        · grind
        · simpa only [Cp, mul_assoc] using
            frameScaledPolynomial_derivatives_bound P ((Nat.sub_le _ _).trans hq) (by
                  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
                  intro r
                  rw [Real.norm_eq_abs]
                  exact (highWindowTensor_tsupport_bound hu r).trans (by norm_num))
      _ = (2 : ℝ) ^ q * B' * (frameCoefficientL1 P * Cp) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ m * B' * (frameCoefficientL1 P * Cp) := by
        gcongr
        norm_num
      _ = _ := by ring
  · have hzero : iteratedFDeriv ℝ q (highFrameProfile P) u = 0 := by
      by_contra hn
      exact hu (highFrameProfile_tsupport_subset
        (support_iteratedFDeriv_subset (𝕜 := ℝ) q (show u ∈ Function.support (iteratedFDeriv ℝ q (highFrameProfile P)) from hn)))
    simp [*]
end

section
/-! Actual periodization and smooth local charts for polynomial frame fields. -/

open Function
open scoped ContDiff

attribute [local instance] Classical.propDecidable

section
variable {d k : ℕ} (j : HighWindowLabels d k) (G : Covariate d → ℝ)

theorem integerLatticeTranslate_locallyFinite
    (hG : ∀ u, G u ≠ 0 → ∀ r, |u r| < 1) :
    LocallyFinite (fun z : Fin d → ℤ => support (fun x : Covariate d =>
      G (fun r => x r - z r))) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  apply (Fintype.piFinset (fun r => Finset.Icc (⌊x r⌋ - 3) (⌊x r⌋ + 3))).finite_toSet.subset
  intro z hz
  obtain ⟨y, hy, hnear⟩ := hz
  apply Fintype.mem_piFinset.mpr
  intro r
  have hclose := abs_lt.mp (hG (fun r => y r - z r) hy r)
  have hnorm : ‖y - x‖ < 1 := by bound
  have hcoord' := abs_lt.mp
    ((show |y r - x r| ≤ ‖y - x‖ from by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y - x) r).trans_lt hnorm)
  have hfloor := Int.floor_le (x r)
  have hceil := Int.lt_floor_add_one (x r)
  apply Finset.mem_Icc.mpr
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith

def highPeriodizedChart
    (x : Covariate d) : ℝ :=
  ∑ᶠ z : Fin d → ℤ, if (∀ r, (z r : ZMod k) = j r) then
    G (fun r => (k : ℝ) * x r - z r) else 0

variable {G}

theorem highPeriodizedChart_locallyFinite
    (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) :
    LocallyFinite (fun z : Fin d → ℤ => support (fun x : Covariate d =>
      if (∀ r, (z r : ZMod k) = j r) then G (fun r => (k : ℝ) * x r - z r) else 0)) := by
  have hlf := integerLatticeTranslate_locallyFinite G (by
    intro u hu r
    exact (highWindowTensor_support_bound (fun h => hu (hG0 u h)) r).trans (by norm_num))
  have hc : Continuous (fun x : Covariate d => fun r => (k : ℝ) * x r) := by fun_prop
  apply (hlf.preimage_continuous hc).subset
  simp

theorem highPeriodizedChart_contDiff
    (hG : ContDiff ℝ ∞ G)
    (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) :
    ContDiff ℝ ∞ (highPeriodizedChart j G) := by
  unfold highPeriodizedChart
  apply ContMDiff.contDiff
  apply contMDiff_finsum _ (highPeriodizedChart_locallyFinite j hG0)
  intro z
  apply ContDiff.contMDiff
  by_cases hz : ∀ r, (z r : ZMod k) = j r
  · simp only [ite_eq_left hz]
    fun_prop
  · simp only [ite_eq_right hz]
    exact contDiff_const

end

section
variable {d k : ℕ} [NeZero k] (hk : 4 ≤ k) (j : HighWindowLabels d k)
  {G : Covariate d → ℝ} (hG : ContDiff ℝ ∞ G)
  (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) {q : ℕ} {B : ℝ}
  (hB : ∀ u, ‖iteratedFDeriv ℝ q G u‖ ≤ B) (x : Covariate d)
include hk hG0

/-- Any chart supported by the compact profile has one smooth chart formula
in a neighborhood, including points where that formula is zero. -/
theorem highPeriodizedChart_eventuallyEq_single :
    ∃ z : Fin d → ℤ, (∀ r, (z r : ZMod k) = j r) ∧
      highPeriodizedChart j G =ᶠ[𝓝 x]
        (fun y => G (fun r => (k : ℝ) * y r - z r)) := by
  choose z hz he using fun r => highPeriodicWindow_eventuallyEq_single hk (x r)
  refine ⟨z, hz, ?_⟩
  have hcoord (r : Fin d) :=
    (continuous_apply r).continuousAt.eventually (he r)
  filter_upwards [Filter.eventually_all.mpr hcoord] with y hy
  rw [highPeriodizedChart, finsum_eq_single _ z]
  · simp [*]
  · intro q hq
    by_cases hqj : ∀ r, (q r : ZMod k) = j r
    · simp only [ite_eq_left hqj]
      by_contra hnonzero
      have hqeq : q = z := by
        funext r
        have hqr : highWindowProfile ((k : ℝ) * y r - q r) ≠ 0 := fun hh =>
          (fun h => hnonzero (hG0 _ h)) (Finset.prod_eq_zero (Finset.mem_univ r) hh)
        have hzpositive : 0 < highWindowProfile ((k : ℝ) * y r - z r) := by
          have hh :
              highWindowProfile ((k : ℝ) * (y r) - (q r)) ≤ highPeriodicWindow (j r) (y r) := by
            simpa only [ite_eq_left (hqj r), highPeriodicWindow] using single_le_finsum (q r) (highPeriodicWindow_locallyFinite (j r) |>.point_finite (y r))
                (fun q : ℤ => show 0 ≤ (if (q : ZMod k) = (j r) then
                  highWindowProfile ((k : ℝ) * (y r) - q) else 0) from by
                  split_ifs
                  · exact highWindowProfile_nonneg
                  order)
          rw [hy r] at hh
          exact (lt_of_le_of_ne (highWindowProfile_nonneg) (Ne.symm hqr)).trans_le hh
        have hqs : q r ∈ support (fun a : ℤ => if (a : ZMod k) = j r then
            highWindowProfile ((k : ℝ) * y r - a) else 0) := by
          simpa only [mem_support, ite_eq_left (hqj r)] using hqr
        apply highPeriodicWindow_support_subsingleton (by omega) hqs
        simpa only [mem_support, ite_eq_left (hz r)] using hzpositive.ne'
      exact hq hqeq
    simp [*]

include hG hB

theorem highPeriodizedChart_derivative_bound :
    ‖iteratedFDeriv ℝ q (highPeriodizedChart j G) x‖ ≤ B * (k : ℝ) ^ q := by
  obtain ⟨z, hz, he⟩ := highPeriodizedChart_eventuallyEq_single hk j hG0 x
  rw [(he.iteratedFDeriv ℝ q).eq_of_nhds]
  let k' := (k : ℝ)
  let z' := (fun r => (z r : ℝ))
  have hh : ‖iteratedFDeriv ℝ q (fun y => G (k' • y - z')) x‖ ≤ B * |k'| ^ q := by
    let g := k' • ContinuousLinearMap.id ℝ (Covariate d)
    let G := fun y => G (y - z')
    have hG : ContDiff ℝ q G := (hG.of_le (by simp)).comp
      (contDiff_id.sub contDiff_const)
    have hid := g.iteratedFDerivWithin_comp_right hG.contDiffOn uniqueDiffOn_univ
      (by simp)
      (x := x) (mem_univ _) (i := q) le_rfl
    simp only [preimage_univ, iteratedFDerivWithin_univ] at hid
    change ‖iteratedFDeriv ℝ q (G ∘ g) x‖ ≤ _
    rw [hid]
    have hGF : ‖iteratedFDeriv ℝ q G (g x)‖ ≤ B := by
      simpa only [G, iteratedFDeriv_comp_sub] using hB (g x - z')
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul hGF (pow_le_pow_left₀ (norm_nonneg g) ?_ q)
      (pow_nonneg (norm_nonneg g) _) ((norm_nonneg _).trans hGF)
    dsimp [g]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg k')).trans_eq
      (mul_one _)
  change ‖iteratedFDeriv ℝ q (fun y => G (fun r => (k : ℝ) * y r - z r)) x‖ ≤
    B * |(k : ℝ)| ^ q at hh
  rwa [abs_of_nonneg (show (0 : ℝ) ≤ k from Nat.cast_nonneg k)] at hh

omit hk hG hB

theorem highPeriodizedChart_tsupport_profile :
    tsupport G ⊆ tsupport (highWindowTensor d) := by
  apply closure_mono
  intro u hu
  solve_by_elim

include hk

theorem highPeriodizedChart_derivative_support_lift
    (hx : iteratedFDeriv ℝ q (highPeriodizedChart j G) x ≠ 0) :
    ∃ z : Fin d → ℤ, (∀ r, (z r : ZMod k) = j r) ∧
      ∀ r, |(k : ℝ) * x r - z r| ≤ 3 / 4 := by
  obtain ⟨z, hz, he⟩ := highPeriodizedChart_eventuallyEq_single hk j hG0 x
  let A : Covariate d → ℝ := fun y => G (fun r => (k : ℝ) * y r - z r)
  have hn : iteratedFDeriv ℝ q A x ≠ 0 := by
    rwa [← (he.iteratedFDeriv ℝ q).eq_of_nhds]
  have hs := support_iteratedFDeriv_subset (𝕜 := ℝ) q (show x ∈ support (iteratedFDeriv ℝ q A) from hn)
  have ht :=
    (tsupport_comp_subset_preimage G (by
        fun_prop)) hs
  exact ⟨z, hz, highWindowTensor_tsupport_bound
    (highPeriodizedChart_tsupport_profile hG0 ht)⟩

end

section
variable (d k : ℕ) [NeZero k] (η : ℝ) (P : HighWindowLabels d k → MvPolynomial (Fin d) ℝ)
  (hk : 4 ≤ k) {G : HighWindowLabels d k → Covariate d → ℝ}
  (hG0 : ∀ j u, highWindowTensor d u = 0 → G j u = 0) (q : ℕ) (x : Covariate d)
include hk hG0

theorem highPeriodizedChart_derivative_overlap :
    (Finset.univ.filter (fun j => iteratedFDeriv ℝ q (highPeriodizedChart j (G j)) x ≠ 0)).card ≤
      2 ^ d :=
  (Finset.card_le_card (by
      intro j hj
      obtain ⟨z, hz, hclose⟩ := highPeriodizedChart_derivative_support_lift hk j
        (hG0 j) x (Finset.mem_filter.mp hj).2
      apply Fintype.mem_piFinset.mpr
      intro r
      have he := integer_close_three_quarters (hclose r)
      rcases he with he | he
      · grind
      · simp only [← hz r, he, Finset.mem_insert, Finset.mem_singleton, or_true])).trans
    (show (highActiveLabelBox k x).card ≤ 2 ^ d by
      unfold highActiveLabelBox
      rw [Fintype.card_piFinset]
      trans ∏ _r : Fin d, 2
      · apply Finset.prod_le_prod'
        grind
      simp)

def highFrameField : ℝ :=
  η * ∑ j, highPeriodizedChart j (highFrameProfile (P j)) x

omit hk hG0

theorem highFrameProfile_zero_of_window_zero {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (u : Covariate d) (hu : highWindowTensor d u = 0) : highFrameProfile P u = 0 := by
  simp only [highFrameProfile, hu, zero_mul]

theorem highFrameField_contDiff :
    ContDiff ℝ ∞ (highFrameField d k η P) := by
  unfold highFrameField
  change ContDiff ℝ ∞ (fun x => η • ∑ j, highPeriodizedChart j (highFrameProfile (P j)) x)
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro j hj
  exact highPeriodizedChart_contDiff j (highFrameProfile_contDiff)
    (highFrameProfile_zero_of_window_zero)

/-- The coefficient ball is independent of the polynomial degree.  Its
normalization makes every derivative through the fixed order at most one
before the spatial rescaling. -/
theorem highFrameField_derivative_bound (m : ℕ) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ k : ℕ, ∀ (_ : NeZero k), 4 ≤ k → ∀ η : ℝ,
      ∀ P : HighWindowLabels d k → MvPolynomial (Fin d) ℝ,
      (∀ j, frameCoefficientL1 (P j) ≤ Cfr⁻¹) → ∀ q ≤ m, ∀ x : Covariate d,
      ‖iteratedFDeriv ℝ q (highFrameField d k η P) x‖ ≤
        |η| * (2 : ℝ) ^ d * (k : ℝ) ^ q := by
  obtain ⟨B, hB0, hB⟩ := highFrameProfile_derivative_bound d m
  let Cfr := max B 1
  have hCfr1 : 1 ≤ Cfr := le_max_right _ _
  have hCfr0 : 0 < Cfr := lt_of_lt_of_le (by norm_num) hCfr1
  refine ⟨Cfr, hCfr1, ?_⟩
  intro k hk0 hk η P hP q hq x
  letI := hk0
  have hprofile (j : HighWindowLabels d k) (u : Covariate d) :
      ‖iteratedFDeriv ℝ q (highFrameProfile (P j)) u‖ ≤ 1 := by
    apply le_trans (hB (P j) q hq u)
    apply LE.le.trans_eq (mul_le_mul (le_max_left _ _) (hP j)
      (frameCoefficientL1_nonneg _) hCfr0.le)
    exact mul_inv_cancel₀ hCfr0.ne'
  have hsmooth (j : HighWindowLabels d k) :
      ContDiffAt ℝ q (highPeriodizedChart j (highFrameProfile (P j))) x :=
    ((highPeriodizedChart_contDiff j (highFrameProfile_contDiff)
      (highFrameProfile_zero_of_window_zero)).of_le (by simp)).contDiffAt
  have he : iteratedFDeriv ℝ q (highFrameField d k η P) x =
      η • ∑ j, iteratedFDeriv ℝ q (highPeriodizedChart j (highFrameProfile (P j))) x := by
    change iteratedFDeriv ℝ q
      (fun y => η • ∑ j, highPeriodizedChart j (highFrameProfile (P j)) y) x = _
    rw [iteratedFDeriv_const_smul_apply' (by
      apply ContDiffAt.sum
      intro j hj
      exact hsmooth j), iteratedFDeriv_fun_sum_apply (fun j _ => hsmooth j)]
  rw [he, norm_smul, Real.norm_eq_abs]
  let g := fun j => iteratedFDeriv ℝ q (highPeriodizedChart j (highFrameProfile (P j))) x
  let B' := ((k : ℝ) ^ q)
  have hh : ‖∑ j, g j‖ ≤ ((2 ^ d) : ℝ) * B' := by
    let A := Finset.univ.filter (fun j => g j ≠ 0)
    have hsum : (∑ j, ‖g j‖) = ∑ j ∈ A, ‖g j‖ := by
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hg : g j = 0 <;> simp [hg]
    calc
      _ ≤ ∑ j, ‖g j‖ := norm_sum_le _ _
      _ = _ := hsum
      _ ≤ ∑ _j ∈ A, B' := Finset.sum_le_sum (fun j _ => by
        simpa only [one_mul] using highPeriodizedChart_derivative_bound hk j
          (highFrameProfile_contDiff) (highFrameProfile_zero_of_window_zero) (hprofile j) x)
      _ = (A.card : ℝ) * B' := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (highPeriodizedChart_derivative_overlap d k hk (fun j => highFrameProfile_zero_of_window_zero) q x)) (pow_nonneg
        (Nat.cast_nonneg k) _)
  have hh' := mul_le_mul_of_nonneg_left hh (abs_nonneg η)
  grind

end

/-- Original mixed partials, Euclidean Hölder modulus, and the full original
norm of the actual frame field, uniformly in degree and resolution. -/
theorem highFrameField_model_bounds {d : ℕ} (C : ModelConstants d) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ k : ℕ, ∀ (_ : NeZero k), 4 ≤ k →
      ∀ cf : ℝ, 0 ≤ cf → ∀ P : HighWindowLabels d k → MvPolynomial (Fin d) ℝ,
      (∀ j, frameCoefficientL1 (P j) ≤ Cfr⁻¹) →
      let F := highFrameField d k (cf * (k : ℝ) ^ (-C.smoothness)) P
      (∀ x, |F x| ≤ (2 : ℝ) ^ d * (cf * (k : ℝ) ^ (-C.smoothness))) ∧
      (∀ γ : Fin d → Fin (C.order + 1), (∑ r, (γ r).val) ≤ C.order → ∀ x,
        |multiPartial F (fun r => (γ r).val) x| ≤ (2 : ℝ) ^ d * cf) ∧
      (∀ γ : Fin d → Fin (C.order + 1), (∑ r, (γ r).val) = C.order → ∀ x y,
        |multiPartial F (fun r => (γ r).val) x - multiPartial F (fun r => (γ r).val) y| ≤
          (2 * ((2 : ℝ) ^ d * cf)) * euclideanNorm (x - y) ^ C.alpha) ∧
      (∀ U : Set (Covariate d), holderNorm U F C.order C.alpha ≤
        ENNReal.ofReal (((((C.order + 1 : ℕ) : ℝ) ^ d + 2) * (2 : ℝ) ^ d) * cf)) := by
  obtain ⟨Cfr, hCfr1, hCfr⟩ := highFrameField_derivative_bound d (C.order + 1)
  refine ⟨Cfr, hCfr1, ?_⟩
  intro k hk0 hk cf hcf P hP
  letI := hk0
  let F := highFrameField d k (cf * (k : ℝ) ^ (-C.smoothness)) P
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hA : 0 ≤ (2 : ℝ) ^ d * cf := by positivity
  have hbound : ∀ q ≤ C.order + 1, ∀ x,
      ‖iteratedFDeriv ℝ q F x‖ ≤ ((2 : ℝ) ^ d * cf) *
        (k : ℝ) ^ ((q : ℝ) - C.smoothness) := by
    intro q hq x
    have hh := hCfr k hk0 hk (cf * (k : ℝ) ^ (-C.smoothness)) P hP q hq x
    rw [abs_of_nonneg (by positivity)] at hh
    have hp : (k : ℝ) ^ (-C.smoothness) * (k : ℝ) ^ q =
        (k : ℝ) ^ ((q : ℝ) - C.smoothness) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (lt_of_lt_of_le (by norm_num) hkR)]
      congr 1
      ring
    convert hh using 1
    rw [← hp]
    ring
  obtain ⟨hs, hm⟩ := mixed_bounds_of_scaled_derivatives
    (highFrameField_contDiff _ _ _ _) hkR hA hbound
  have hvalue (x : Covariate d) :
      |F x| ≤ (2 : ℝ) ^ d * (cf * (k : ℝ) ^ (-C.smoothness)) := by
    have hh := hCfr k hk0 hk (cf * (k : ℝ) ^ (-C.smoothness)) P hP 0 (by omega) x
    have hη : 0 ≤ cf * (k : ℝ) ^ (-C.smoothness) := by positivity
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hη, pow_zero,
      mul_one] at hh
    simpa only [F, mul_comm] using hh
  refine ⟨hvalue, hs, hm, ?_⟩
  intro U
  have hh := holderNorm_of_scaled_derivatives U (highFrameField_contDiff _ _ _ _) hkR hA hbound
  grind
end

section
/-! Stars-and-bars bound for the manuscript's distinct mixed partials. -/

attribute [local instance] Classical.propDecidable

section
variable (d ℓ : ℕ) (γ : Fin d → Fin (ℓ + 1))

def boundedMultiIndexMultiset : Multiset (Fin (d + 1)) :=
  (∑ r, Multiset.replicate (γ r).val r.castSucc) +
    Multiset.replicate (ℓ - ∑ r, (γ r).val) (Fin.last d)

theorem boundedMultiIndexMultiset_card
    (hγ : (∑ r, (γ r).val) ≤ ℓ) :
    (boundedMultiIndexMultiset d ℓ γ).card = ℓ := by
  simp only [boundedMultiIndexMultiset, Multiset.card_add, Multiset.card_sum,
    Multiset.card_replicate]
  omega

theorem boundedMultiIndexMultiset_count (r : Fin d) :
    (boundedMultiIndexMultiset d ℓ γ).count r.castSucc = (γ r).val := by
  simp only [boundedMultiIndexMultiset, Multiset.count_add, Multiset.count_sum',
    Multiset.count_replicate]
  have hlast : Fin.last d ≠ r.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_last, Fin.val_castSucc] at hv
    omega
  simp [*]

theorem bounded_multiIndex_count_le :
    (Finset.univ.filter (fun γ : Fin d → Fin (ℓ + 1) => (∑ r, (γ r).val) ≤ ℓ)).card ≤
      (d + ℓ).choose d := by
  let encode : Finset.univ.filter (fun γ : Fin d → Fin (ℓ + 1) => (∑ r, (γ r).val) ≤ ℓ) → Sym (Fin (d + 1)) ℓ := fun γ =>
    ⟨boundedMultiIndexMultiset d ℓ γ, boundedMultiIndexMultiset_card d ℓ γ
      (Finset.mem_filter.mp γ.property).2⟩
  have hinj : Function.Injective encode := by
    intro γ δ he
    apply Subtype.ext
    funext r
    apply Fin.ext
    have hm := congrArg (fun s : Sym (Fin (d + 1)) ℓ => s.val.count r.castSucc) he
    change (boundedMultiIndexMultiset d ℓ γ).count r.castSucc =
      (boundedMultiIndexMultiset d ℓ δ).count r.castSucc at hm
    simpa only [boundedMultiIndexMultiset_count] using hm
  have hc := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_fin] at hc
  have hsum : d + 1 + ℓ - 1 = d + ℓ := by omega
  rw [hsum, ← Nat.choose_symm (by omega : ℓ ≤ d + ℓ)] at hc
  grind

end

end

section
/-! Original-model legality of the actual high-regime polynomial frame fields. -/

open scoped ContDiff

attribute [local instance] Classical.propDecidable

variable {d : ℕ} (C : ModelConstants d)

def highWindowHolderConstant : ℝ :=
  (2 : ℝ) ^ d * (((d + C.order).choose d : ℝ) + 2)

theorem highWindowHolderConstant_pos :
    0 < highWindowHolderConstant C := by
  unfold highWindowHolderConstant
  positivity

/-- With the original binomial count, the full norm constant is exactly
the manuscript's C_w. -/
theorem highFrameField_original_model_bounds :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ k : ℕ, ∀ (_ : NeZero k), 4 ≤ k →
      ∀ cf : ℝ, 0 ≤ cf → ∀ P : HighWindowLabels d k → MvPolynomial (Fin d) ℝ,
      (∀ j, frameCoefficientL1 (P j) ≤ Cfr⁻¹) →
      let F := highFrameField d k (cf * (k : ℝ) ^ (-C.smoothness)) P
      (∀ x, |F x| ≤ (2 : ℝ) ^ d * (cf * (k : ℝ) ^ (-C.smoothness))) ∧
      (∀ γ : Fin d → Fin (C.order + 1), (∑ r, (γ r).val) ≤ C.order → ∀ x,
        |multiPartial F (fun r => (γ r).val) x| ≤ (2 : ℝ) ^ d * cf) ∧
      (∀ γ : Fin d → Fin (C.order + 1), (∑ r, (γ r).val) = C.order → ∀ x y,
        |multiPartial F (fun r => (γ r).val) x - multiPartial F (fun r => (γ r).val) y| ≤
          (2 * ((2 : ℝ) ^ d * cf)) * euclideanNorm (x - y) ^ C.alpha) ∧
      (∀ U : Set (Covariate d), holderNorm U F C.order C.alpha ≤
        ENNReal.ofReal (highWindowHolderConstant C * cf)) := by
  obtain ⟨Cfr, hCfr, hbound⟩ := highFrameField_model_bounds C
  refine ⟨Cfr, hCfr, ?_⟩
  intro k hk0 hk cf hcf P hP
  letI := hk0
  obtain ⟨hv, hs, hm, _⟩ := hbound k hk0 hk cf hcf P hP
  refine ⟨hv, hs, hm, ?_⟩
  intro U
  let F' := highFrameField d k (cf * ((↑k) ^ (-C.smoothness))) P
  let B := ((2 : ℝ) ^ d * cf)
  let L := (2 * ((2 : ℝ) ^ d * cf))
  have hB : 0 ≤ B := by positivity
  have hh :
      holderNorm U F' C.order C.alpha ≤ ENNReal.ofReal (((d + C.order).choose d : ℝ) * B + L) := by
    have hs (γ : Fin d → Fin (C.order + 1)) (hγ : (∑ i, (γ i).val) ≤ C.order) :
        derivativeSup U (multiPartial F' (fun i => (γ i).val)) ≤ ENNReal.ofReal B := by
      apply iSup_le
      intro x
      exact ENNReal.ofReal_le_ofReal (hs γ hγ x)
    let A := Finset.univ.filter (fun γ : Fin d → Fin (C.order + 1) => (∑ i, (γ i).val) ≤ C.order)
    have hsum : (∑ γ : Fin d → Fin (C.order + 1),
        if (∑ i, (γ i).val) ≤ C.order then
          derivativeSup U (multiPartial F' (fun i => (γ i).val)) else 0) ≤
        ENNReal.ofReal (((d + C.order).choose d : ℝ) * B) := by
      calc
        _ = ∑ γ ∈ A, derivativeSup U (multiPartial F' (fun i => (γ i).val)) := by
          dsimp only [A]
          rw [Finset.sum_filter]
        _ ≤ ∑ _γ ∈ A, ENNReal.ofReal B := by
          apply Finset.sum_le_sum
          intro γ hγ
          exact hs γ (Finset.mem_filter.mp hγ).2
        _ = ENNReal.ofReal ((A.card : ℝ) * B) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB)]
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by exact_mod_cast bounded_multiIndex_count_le d C.order) hB)
    have hsem : (⨆ γ : Fin d → Fin (C.order + 1), if (∑ i, (γ i).val) = C.order then
        holderSeminorm U (multiPartial F' (fun i => (γ i).val)) C.alpha else 0) ≤ ENNReal.ofReal L := by
      apply iSup_le
      intro γ
      split_ifs with h
      · apply iSup_le
        intro x
        apply iSup_le
        intro y
        by_cases hxy : (x : Covariate d) = y
        · simp [hxy]
        · simp only [ite_eq_right_iff.mpr (fun h => False.elim (hxy h))]
          apply ENNReal.ofReal_le_ofReal
          apply (div_le_iff₀ (Real.rpow_pos_of_pos
            (euclideanNorm_pos_of_ne_zero (sub_ne_zero.mpr hxy)) C.alpha)).mpr
          exact hm γ h x y
      · exact bot_le
    unfold holderNorm
    rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hB) (by positivity)]
    gcongr
  convert hh using 1
  congr 1
  unfold highWindowHolderConstant
  ring

theorem highFrame_ternary_amplitude_guards {C : ModelConstants d}
    (Q : LowSmoothnessTernaryConstants C) :
    ∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 ≤ η → η ≤ η0 →
      η ^ 2 ≤ Q.ρ ∧ (2 : ℝ) ^ d * η ≤ Q.ρ / 2 := by
  let η0 := min (Real.sqrt Q.ρ) (Q.ρ / (2 * (2 : ℝ) ^ d))
  refine ⟨η0, by
      dsimp [η0]
      exact lt_min (Real.sqrt_pos.2 Q.ρ_pos) (div_pos Q.ρ_pos (by positivity)), ?_⟩
  intro η hη hηU
  have hηsqrt := hηU.trans (min_le_left _ _)
  constructor
  · nlinarith [Real.sq_sqrt Q.ρ_pos.le, Real.sqrt_nonneg Q.ρ]
  · have h := (le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ d)).mp (hηU.trans (min_le_right _ _))
    nlinarith
end

section
/-! Genuine torus patch volume and finite overlap graph bounds. -/

open Function

attribute [local instance] Classical.propDecidable

variable (d k : ℕ) (j : HighWindowLabels d k)

def highTorusPatch : Set (Covariate d) :=
  {x | ∃ z : Fin d → ℤ, (∀ r, (z r : ZMod k) = j r) ∧
    ∀ r, |(k : ℝ) * x r - z r| < 1}

variable {d k}

theorem highTorusPatch_measurableSet :
    MeasurableSet (highTorusPatch d k j) := by
  unfold highTorusPatch
  measurability

def highPatchCoordinate (j : ZMod k) : Set ℝ :=
  if j = 0 then Icc 0 (1 / (k : ℝ)) ∪ Icc (1 - 1 / (k : ℝ)) 1 else
    Icc (((j.val : ℝ) - 1) / k) (((j.val : ℝ) + 1) / k)

theorem highPatchCoordinate_contains_lift [NeZero k] (hk : 2 ≤ k)
    {j : ZMod k} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {z : ℤ}
    (hz : (z : ZMod k) = j) (hclose : |(k : ℝ) * x - z| < 1) :
    x ∈ highPatchCoordinate j := by
  have hkR : (0 : ℝ) < k := by positivity
  have hkv : (j.val : ℤ) < k := by exact_mod_cast ZMod.val_lt j
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_iff k z j).mp hz
  have hzz : 0 ≤ z ∧ z ≤ (k : ℤ) := by
    have h := abs_lt.mp hclose
    have hzL : (-1 : ℝ) < z := by nlinarith [mul_nonneg hkR.le hx.1]
    have hzU : (z : ℝ) < k + 1 := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hkR.le]
    have hzLZ : (-1 : ℤ) < z := by exact_mod_cast hzL
    have hzUZ : z < (k : ℤ) + 1 := by exact_mod_cast hzU
    omega
  have hqs : q = 0 ∨ q = 1 := by
    have hj0 : (0 : ℤ) ≤ j.val := Int.natCast_nonneg _
    have hkZ : (0 : ℤ) < k := by order
    have hqL : 0 ≤ q := by
      by_contra h
      have hqneg : q ≤ -1 := by omega
      nlinarith
    have hqU : q ≤ 1 := by
      by_contra h
      have hqbig : 2 ≤ q := by omega
      nlinarith
    omega
  have hcl := abs_lt.mp hclose
  rcases hqs with hq0 | hq1
  · have hzvalR : (z : ℝ) = j.val := by exact_mod_cast by simp [*]
    unfold highPatchCoordinate
    split_ifs with hj
    · apply Or.inl
      rw [hj] at hzvalR
      simp only [ZMod.val_zero, Nat.cast_zero] at hzvalR
      refine ⟨hx.1, ?_⟩
      apply (le_div_iff₀ hkR).mpr
      nlinarith
    · constructor
      · apply (div_le_iff₀ hkR).mpr
        nlinarith
      · apply (le_div_iff₀ hkR).mpr
        nlinarith
  · have hjval : j.val = 0 := by grind
    have hzR : (z : ℝ) = k := by
      simp [*]
    unfold highPatchCoordinate
    rw [ite_eq_left (by
        have hv := ZMod.natCast_zmod_val j
        rw [hjval, Nat.cast_zero] at hv
        exact hv.symm)]
    apply Or.inr
    refine ⟨?_, hx.2⟩
    have hr : ((k : ℝ) - 1) / k ≤ x := (div_le_iff₀ hkR).mpr (by nlinarith)
    convert hr using 1
    field_simp

/-- The genuine torus patch, including patches wrapping across the
boundary of the unit cube, has the manuscript's volume bound. -/
theorem highTorusPatch_volume_le [NeZero k] (hk : 2 ≤ k)
    {j : HighWindowLabels d k} :
    cubeVolume d (highTorusPatch d k j) ≤ ENNReal.ofReal (2 / (k : ℝ)) ^ d := by
  rw [cubeVolume, Measure.restrict_apply (highTorusPatch_measurableSet j)]
  calc
    _ ≤ volume (Set.pi Set.univ (fun r => highPatchCoordinate (j r))) :=
      measure_mono (by
          intro x hx r hr
          obtain ⟨z, hz, hclose⟩ := hx.1
          exact highPatchCoordinate_contains_lift hk (hx.2 r) (hz r) (hclose r))
    _ = ∏ r, volume (highPatchCoordinate (j r)) := volume_pi_pi _
    _ ≤ ∏ _r : Fin d, ENNReal.ofReal (2 / (k : ℝ)) :=
      Finset.prod_le_prod (fun r _ => by
        unfold highPatchCoordinate
        split_ifs
        · apply LE.le.trans_eq (measure_union_le _ _)
          simp [*]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring
        · rw [Real.volume_Icc]
          apply ENNReal.ofReal_le_ofReal
          ring_nf
          order)
    _ = _ := by simp

def highNeighborLabels : Finset (HighWindowLabels d k) :=
  Fintype.piFinset (fun r => {j r - 1, j r, j r + 1})

theorem highNeighborLabels_card_le [NeZero k] (j : HighWindowLabels d k) :
    (highNeighborLabels j).card ≤ 3 ^ d := by
  rw [highNeighborLabels, Fintype.card_piFinset]
  apply LE.le.trans_eq (Finset.prod_le_prod' (fun r _ => Finset.card_le_three))
  simp

theorem highNeighborLabels_self_mem :
    j ∈ highNeighborLabels j := by
  apply Fintype.mem_piFinset.mpr
  simp

variable {j}

theorem highNeighborLabels_symmetric {l : HighWindowLabels d k}
    (h : l ∈ highNeighborLabels j) : j ∈ highNeighborLabels l := by
  apply Fintype.mem_piFinset.mpr
  intro r
  have hr := Fintype.mem_piFinset.mp h r
  grind

theorem highTorusPatch_intersects_neighbor [NeZero k]
    {j l : HighWindowLabels d k} (h : (highTorusPatch d k j ∩ highTorusPatch d k l).Nonempty) :
    l ∈ highNeighborLabels j := by
  obtain ⟨x, ⟨z, hz, hc⟩, ⟨q, hq, hd⟩⟩ := h
  apply Fintype.mem_piFinset.mpr
  intro r
  have hdiff : |(q r : ℝ) - z r| < 2 := by
    grind
  have hdiffZ : -1 ≤ q r - z r ∧ q r - z r ≤ 1 := by
    have hh := abs_lt.mp hdiff
    have hL : (-2 : ℤ) < q r - z r := by exact_mod_cast hh.1
    have hU : q r - z r < (2 : ℤ) := by exact_mod_cast hh.2
    omega
  have hqcases : q r = z r - 1 ∨ q r = z r ∨ q r = z r + 1 := by omega
  rcases hqcases with he | he | he
  · have he' : l r = j r - 1 := by rw [← hq r, he, Int.cast_sub, ← hz r]; simp
    simp [*]
  · grind
  · have he' : l r = j r + 1 := by rw [← hq r, he, Int.cast_add, ← hz r]; simp
    simp [*]

theorem highTorusPatch_disjoint_of_not_neighbor [NeZero k]
    {j l : HighWindowLabels d k} (h : l ∉ highNeighborLabels j) :
    Disjoint (highTorusPatch d k j) (highTorusPatch d k l) := Set.disjoint_left.mpr (fun x hj hl =>
    h (highTorusPatch_intersects_neighbor ⟨x, hj, hl⟩))

theorem highPeriodicTensor_supported_patch :
    support (highPeriodicTensor j) ⊆ highTorusPatch d k j := by
  intro x hx
  obtain ⟨z, hz, hclose⟩ :
      ∃ z : Fin d → ℤ, (∀ i, (z i : ZMod k) = j i) ∧
        ∀ i, |(k : ℝ) * x i - z i| < 3 / 4 := by
    choose z hz using fun i => highPeriodicWindow_support_lift
      (fun h =>
        hx (Finset.prod_eq_zero (Finset.mem_univ i) h))
    exact ⟨z, fun i => (hz i).1, fun i => (hz i).2⟩
  refine ⟨z, hz, ?_⟩
  grind
end

end NearlyMinimax
