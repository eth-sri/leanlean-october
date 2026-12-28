module

public import OAI.NumberTheory.DirichletL.GaussSum.SexticRadialPoisson
public import OAI.NumberTheory.DirichletL.Fourier.PositiveLogProfiles

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField

open scoped FourierTransform SchwartzMap ContDiff

namespace EisensteinSchwartzPoisson

def radialTestCLM : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℂ, ℂ) :=
  SchwartzMap.compCLM ℝ (Function.hasTemperateGrowth_norm_sq ℂ)
    ⟨1, 1, fun z => by
      simp only [pow_one, one_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg z)]
      nlinarith⟩

@[simp] theorem radialTestCLM_apply (W : 𝓢(ℝ, ℂ)) : radialTestCLM W = radialTest W := by
  ext z
  rfl

def radialFourierCLM : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℂ, ℂ) :=
  (FourierTransform.fourierCLM ℝ 𝓢(ℂ, ℂ)).comp radialTestCLM

@[simp] theorem radialFourierCLM_apply (W : 𝓢(ℝ, ℂ)) :
    radialFourierCLM W = 𝓕 (radialTest W) := by
  simp [radialFourierCLM]

theorem paperRadialFourier_eq_plane (W : 𝓢(ℝ, ℂ)) (t) :
    paperRadialFourier W t =
      (2 / Real.sqrt 3 : ℝ) • radialFourierCLM W (paperFrequency (Real.sqrt t : ℂ)) := by
  rw [paperRadialFourier, paperFourier_eq_standard, radialFourierCLM_apply]
  rfl

theorem schwartzCLM_finite_seminorm_control
    {E } [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(E, ℂ)) (S : Finset (ℕ × ℕ)) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ W : 𝓢(ℝ, ℂ),
      S.sup (schwartzSeminormFamily ℝ E ℂ) (T W) ≤
        C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  let q : Seminorm ℝ 𝓢(ℝ, ℂ) :=
    (S.sup (schwartzSeminormFamily ℝ E ℂ)).comp T.toLinearMap
  obtain ⟨s, C, hC, hbound⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℝ ℂ) q ((((schwartz_withSeminorms ℝ E ℂ).finset_sups).continuous_seminorm S).comp T.continuous)
  refine ⟨s, C, ?_, Seminorm.le_def.mp hbound⟩
  · positivity

theorem paperRadialFourier_source_weighted_bound (A) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝓢(ℝ, ℂ)) (t : ℝ), 0 ≤ t →
        (1 + t) ^ A * ‖paperRadialFourier W t‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨s, C, hC, hbound⟩ :=
    schwartzCLM_finite_seminorm_control radialFourierCLM (Finset.Iic (2 * A, 0))
  refine ⟨s, 2 / Real.sqrt 3 * 2 ^ (2 * A) * C, by positivity, ?_⟩
  intro W t ht
  apply (show (1 + t) ^ A * ‖paperRadialFourier W t‖ ≤ (2 / Real.sqrt 3 : ℝ) * 2 ^ (2 * A) * (Finset.Iic (2 * A, 0)).sup (schwartzSeminormFamily ℝ ℂ ℂ) (radialFourierCLM W) by
      let ξ : ℂ := paperFrequency (Real.sqrt t)
      have hn : ‖ξ‖ ^ 2 = 4 / 3 * t := by
          rw [paperFrequency_norm_sq]
          simp only [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg t), Real.sq_sqrt ht]
      have hscale : 0 ≤ 2 / Real.sqrt 3 := by positivity
      have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (2 * A, 0)) (k := 2 * A) (n := 0) le_rfl le_rfl (radialFourierCLM W) ξ
      simp only [norm_iteratedFDeriv_zero] at hb
      rw [paperRadialFourier_eq_plane, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
      change (1 + t) ^ A * (2 / Real.sqrt 3 * ‖radialFourierCLM W ξ‖) ≤ _
      calc
        _ = 2 / Real.sqrt 3 * ((1 + t) ^ A * ‖radialFourierCLM W ξ‖) := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by
                calc
                  _ ≤ _ := pow_le_pow_left₀ (by positivity) (show 1 + t ≤ (1 + ‖ξ‖) ^ 2 by nlinarith [norm_nonneg ξ]) A
                  _ = _ := by rw [← pow_mul]) (norm_nonneg _)) hscale
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left hb hscale using 1
          ring_nf
          rfl).trans
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hbound W)
      (show 0 ≤ 2 / Real.sqrt 3 * 2 ^ (2 * A) by positivity)

def halfEulerCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (fun x => ((x / 2 : ℝ) : ℂ))).comp
    (SchwartzMap.derivCLM ℂ ℂ)

@[simp] theorem halfEulerCLM_apply (g : 𝓢(ℝ, ℂ)) (s : ℝ) :
    halfEulerCLM g s = (s / 2 : ℝ) • deriv g s := by
  simp only [halfEulerCLM, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (show (fun x : ℝ => ((x / 2 : ℝ) : ℂ)).HasTemperateGrowth by
        simp only [div_eq_mul_inv]
        fun_prop), SchwartzMap.derivCLM_apply]
  rfl

theorem iteratedDeriv_halfFlow (g) (a) (j) (t) :
    iteratedDeriv j (fun y => g (a * Real.exp (y / 2))) t =
      (halfEulerCLM ^[j] g) (a * Real.exp (t / 2)) := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', funext (fun y => (show HasDerivAt (fun y : ℝ => g (a * Real.exp (y / 2))) (halfEulerCLM g (a * Real.exp (y / 2))) y by
        simpa only [halfEulerCLM_apply, Function.comp_def] using
          (g.hasDerivAt (a * Real.exp (y / 2))).scomp y (by
              convert ((hasDerivAt_id y).div_const 2).exp.const_mul a using 1 <;> simp only [id_eq]
              ring)).deriv), ih _,
      Function.iterate_succ_apply]

theorem sqrt_exp_half (t) : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
  rw [Real.sqrt_eq_iff_eq_sq (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)), ← Real.exp_nat_mul]
  congr 1
  ring

theorem paperFrequency_real_temperate :
    (fun s : ℝ => paperFrequency s).HasTemperateGrowth := by
  rw [show (fun s : ℝ => paperFrequency s) = fun s : ℝ => 2 * Complex.I / Real.sqrt 3 * s by
      funext s
      simp [paperFrequency]]
  fun_prop

theorem paperFrequency_real_growth (s : ℝ) :
    ‖s‖ ≤ 1 + ‖paperFrequency (s : ℂ)‖ := by
  have hn := paperFrequency_norm_sq s
  rw [show ‖(s : ℂ)‖ = ‖s‖ by simp] at hn
  nlinarith [norm_nonneg s, norm_nonneg (paperFrequency s)]

def paperRealRayCLM : 𝓢(ℂ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℝ paperFrequency_real_temperate
    ⟨1, 1, by simpa using paperFrequency_real_growth⟩

@[simp] theorem paperRealRayCLM_apply (g : 𝓢(ℂ, ℂ)) (s : ℝ) :
    paperRealRayCLM g s = g (paperFrequency (s : ℂ)) := rfl

def halfEulerIterateCLM : ℕ → 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ)
  | 0 => ContinuousLinearMap.id ℝ _
  | j + 1 => (halfEulerCLM.restrictScalars ℝ).comp (halfEulerIterateCLM j)

@[simp] theorem halfEulerIterateCLM_apply (j : ℕ) (g : 𝓢(ℝ, ℂ)) :
    halfEulerIterateCLM j g = (halfEulerCLM : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ))^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [halfEulerIterateCLM, ContinuousLinearMap.comp_apply,
      ih, Function.iterate_succ_apply']
    rfl

def paperFourierRayCLM  :=
  (2 / Real.sqrt 3) • paperRealRayCLM.comp radialFourierCLM

@[simp] theorem paperFourierRayCLM_apply (W : 𝓢(ℝ, ℂ)) (s : ℝ) :
    paperFourierRayCLM W s =
      (2 / Real.sqrt 3 : ℝ) • radialFourierCLM W (paperFrequency (s : ℂ)) := by
  simp [paperFourierRayCLM]

theorem paperRadialFourier_eq_ray (W : 𝓢(ℝ, ℂ)) :
    paperRadialFourier W = fun x : ℝ => paperFourierRayCLM W (Real.sqrt x) := by
  funext x
  rw [paperRadialFourier_eq_plane, paperFourierRayCLM_apply]

def paperEulerCLM (j : ℕ) : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  (halfEulerIterateCLM j).comp paperFourierRayCLM

theorem paperRadialFourier_contDiffOn (W : 𝓢(ℝ, ℂ)) :
    ContDiffOn ℝ ∞ (paperRadialFourier W) (Set.Ioi 0) := by
  rw [paperRadialFourier_eq_ray]
  intro x hx
  exact (((OAI.EisensteinSchwartzPoisson.paperFourierRayCLM W).smooth ⊤).contDiffAt.comp x
    (Real.contDiffAt_sqrt (ne_of_gt hx))).contDiffWithinAt

theorem paperRadialFourier_euler_source_weighted_bound (A K) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝓢(ℝ, ℂ)) (j : ℕ), j ≤ K → ∀ (x : ℝ), 0 ≤ x →
        (1 + x) ^ A * ‖LocalLogFourier.eulerDeriv (paperRadialFourier W) j x‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨s, C, hC, hbound⟩ :=
    show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ (W : 𝓢(ℝ, ℂ)) (j : ℕ), j ≤ K → SchwartzMap.seminorm ℝ 0 0 (paperEulerCLM j W) + SchwartzMap.seminorm ℝ (2 * A) 0 (paperEulerCLM j W) ≤ C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W by
        let qj : ℕ → Seminorm ℝ 𝓢(ℝ, ℂ) := fun j =>
          (SchwartzMap.seminorm ℝ 0 0 + SchwartzMap.seminorm ℝ (2 * A) 0).comp
            (paperEulerCLM j).toLinearMap
        let q : Seminorm ℝ 𝓢(ℝ, ℂ) := ∑ j ∈ Finset.range (K + 1), qj j
        have hqfun : q = fun W => ∑ j ∈ Finset.range (K + 1),
            (SchwartzMap.seminorm ℝ 0 0 (paperEulerCLM j W) +
              SchwartzMap.seminorm ℝ (2 * A) 0 (paperEulerCLM j W)) := by
          funext W
          simp [q, qj]
        obtain ⟨s, C, hC, hbound⟩ :=
          Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℝ ℂ) q (by
              rw [hqfun]
              apply continuous_finsetSum
              intro j hj
              exact (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (0, 0)).comp
                  (paperEulerCLM j).continuous).add
                (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (2 * A, 0)).comp
                  (paperEulerCLM j).continuous))
        refine ⟨s, C, ?_, ?_⟩
        · positivity
        · intro W j hj
          apply le_trans ?_ (Seminorm.le_def.mp hbound W)
          rw [hqfun]
          exact Finset.single_le_sum (f := fun i =>
            SchwartzMap.seminorm ℝ 0 0 (paperEulerCLM i W) +
              SchwartzMap.seminorm ℝ (2 * A) 0 (paperEulerCLM i W))
            (by intro i hi; positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨s, 2 ^ A * C, by positivity, ?_⟩
  intro W j hj x hx
  apply (show (1 + x) ^ A * ‖LocalLogFourier.eulerDeriv (paperRadialFourier W) j x‖ ≤ 2 ^ A * (SchwartzMap.seminorm ℝ 0 0 (paperEulerCLM j W) + SchwartzMap.seminorm ℝ (2 * A) 0 (paperEulerCLM j W)) by
      rw [show LocalLogFourier.eulerDeriv (paperRadialFourier W) j x = paperEulerCLM j W (Real.sqrt x) by
          rw [paperRadialFourier_eq_ray, show LocalLogFourier.eulerDeriv (fun s => (OAI.EisensteinSchwartzPoisson.paperFourierRayCLM W) (Real.sqrt s)) j x = ((halfEulerCLM : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ))^[j] (OAI.EisensteinSchwartzPoisson.paperFourierRayCLM W)) (Real.sqrt x) by
              unfold LocalLogFourier.eulerDeriv
              rw [show (fun t => (OAI.EisensteinSchwartzPoisson.paperFourierRayCLM W) _) = fun t => (OAI.EisensteinSchwartzPoisson.paperFourierRayCLM W) _ by
                  funext t
                  rw [Real.sqrt_mul hx, sqrt_exp_half], iteratedDeriv_halfFlow]
              simp]
          simp only [paperEulerCLM, ContinuousLinearMap.comp_apply, halfEulerIterateCLM_apply]]
      have hsmall := SchwartzMap.norm_le_seminorm ℝ ((OAI.EisensteinSchwartzPoisson.paperEulerCLM j) W) (Real.sqrt x)
      have hlarge := SchwartzMap.norm_pow_mul_le_seminorm ℝ ((OAI.EisensteinSchwartzPoisson.paperEulerCLM j) W) (2 * A) (Real.sqrt x)
      rw [show ‖Real.sqrt x‖ ^ (2 * A) = x ^ A by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
            pow_mul, Real.sq_sqrt hx]] at hlarge
      have hs0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 ((OAI.EisensteinSchwartzPoisson.paperEulerCLM j) W) := by positivity
      have hsA : 0 ≤ SchwartzMap.seminorm ℝ (2 * A) 0 ((OAI.EisensteinSchwartzPoisson.paperEulerCLM j) W) := by positivity
      by_cases hx1 : x ≤ 1
      · calc
          _ ≤ _ := mul_le_mul_of_nonneg_right (show (1 + x) ^ A ≤ 2 ^ A by
              gcongr
              linarith) (norm_nonneg _)
          _ ≤ 2 ^ A * SchwartzMap.seminorm ℝ 0 0 ((OAI.EisensteinSchwartzPoisson.paperEulerCLM j) W) := by gcongr
          _ ≤ _ := by gcongr; linarith
      · calc
          _ ≤ _ := mul_le_mul_of_nonneg_right (show (1 + x) ^ A ≤ (2 * x) ^ A by
              gcongr
              linarith) (norm_nonneg _)
          _ = 2 ^ A * (x ^ A * ‖((OAI.EisensteinSchwartzPoisson.paperEulerCLM j) W) _‖) := by ring
          _ ≤ 2 ^ A * SchwartzMap.seminorm ℝ (2 * A) 0 ((OAI.EisensteinSchwartzPoisson.paperEulerCLM j) W) := by gcongr
          _ ≤ _ := by gcongr; linarith).trans
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hbound W j hj) (by positivity)

theorem paperRadialFourier_euler_bound (W : 𝓢(ℝ, ℂ)) (A K) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∀ j ≤ K, ∀ x : ℝ, 0 < x →
      (1 + x) ^ A * ‖LocalLogFourier.eulerDeriv (paperRadialFourier W) j x‖ ≤ CF := by
  obtain ⟨s, C, hC, hbound⟩ := paperRadialFourier_euler_source_weighted_bound A K
  refine ⟨C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W, by positivity, ?_⟩
  grind

theorem inverse_square_le_cauchy_product (a b q : ℝ) (hq : 0 ≤ q)
    (hQ : (a ^ 2 + b ^ 2) / 2 ≤ q) :
    ((1 + q) ^ 2)⁻¹ ≤
      4 * ((1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹) := by
  have hsum : 1 + a ^ 2 + b ^ 2 ≤ 2 * (1 + q) := by linarith
  have hsquare : (1 + a ^ 2 + b ^ 2) ^ 2 ≤ (2 * (1 + q)) ^ 2 := by
    gcongr
  calc
    _ = 1 / (1 + q) ^ 2 := by simp
    _ ≤ 4 / ((1 + a ^ 2) * (1 + b ^ 2)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using by nlinarith)
    _ = _ := by grind

theorem eisenstein_cauchy_summable :
    Summable (fun h : O => ((1 + ‖eisEmbedding h‖ ^ 2) ^ 2)⁻¹) := by
  apply (latticeCoordEquiv.symm.summable_iff).mp
  apply Summable.of_nonneg_of_le (fun _ => inv_nonneg.mpr (sq_nonneg _)) _
    (summable_int_cauchy_product.mul_left 4)
  intro p
  apply inverse_square_le_cauchy_product (p.1 : ℝ) p.2
    (‖eisEmbedding (latticeCoordEquiv.symm p)‖ ^ 2) (sq_nonneg _)
  change ((p.1 : ℝ) ^ 2 + p.2 ^ 2) / 2 ≤
    ‖eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2)‖ ^ 2
  rw [eisEmbedding_eval_norm_sq]
  push_cast
  nlinarith [sq_nonneg ((p.1 : ℝ) - p.2)]

def eisensteinCauchyMass  :=
  ∑' h : O, ((1 + ‖eisEmbedding h‖ ^ 2) ^ 2)⁻¹

theorem eisensteinCauchyMass_nonneg : 0 ≤ eisensteinCauchyMass :=
  tsum_nonneg (fun _ => by positivity)

theorem eisensteinCauchyMass_subtype (S : Set O) :
    ∑' h : S, ((1 + ‖eisEmbedding h.val‖ ^ 2) ^ 2)⁻¹ ≤ eisensteinCauchyMass := (eisenstein_cauchy_summable.subtype S).tsum_le_tsum_of_inj
    Subtype.val Subtype.val_injective (fun _ _ => by positivity) (fun _ => le_rfl)
    eisenstein_cauchy_summable

theorem polynomial_tail_majorant (A) (K T q B f : ℝ)
    (hK : 0 < K) (hT : 0 ≤ T) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (htail : T ≤ K * q) (hbound : (1 + K * q) ^ (A + 2) * f ≤ B) :
    f ≤ B / (min 1 K ^ 2 * (1 + T) ^ A) * ((1 + q) ^ 2)⁻¹ := by
  have hm : 0 < min 1 K := by positivity
  have hm1 : min 1 K ≤ 1 := min_le_left _ _
  have hmK : min 1 K ≤ K := min_le_right _ _
  have hbase : min 1 K * (1 + q) ≤ 1 + K * q := by
    nlinarith
  have htwo : min 1 K ^ 2 * (1 + q) ^ 2 ≤ (1 + K * q) ^ 2 := by
    rw [← mul_pow]
    gcongr
  have hpow : (1 + T) ^ A ≤ (1 + K * q) ^ A :=
    by gcongr
  have hden : min 1 K ^ 2 * (1 + T) ^ A * (1 + q) ^ 2 ≤
      (1 + K * q) ^ (A + 2) := by
    rw [pow_add]
    nlinarith [mul_le_mul hpow htwo (by positivity) (by positivity)]
  have hprod : f * (min 1 K ^ 2 * (1 + T) ^ A * (1 + q) ^ 2) ≤ B := by
    nlinarith
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using (le_div_iff₀ (by positivity)).mpr hprod

theorem paperRadialFourier_lattice_summable_norm (W : 𝓢(ℝ, ℂ)) (K) (hK : 0 < K) :
    Summable (fun h : O => ‖paperRadialFourier W (K * ‖eisEmbedding h‖ ^ 2)‖) := by
  obtain ⟨s, C, hC, hb⟩ := paperRadialFourier_source_weighted_bound 2
  let B := C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  let D := min 1 K ^ 2 * (1 + 0) ^ 0
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (eisenstein_cauchy_summable.mul_left (B / D))
  intro h
  exact polynomial_tail_majorant 0 K 0 _ B _ hK (by norm_num)
    (sq_nonneg _) (norm_nonneg _) (by positivity) (hb W _ (by positivity))

theorem paperRadialFourier_lattice_tail (A) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝓢(ℝ, ℂ)) (K T : ℝ), 0 < K → 0 ≤ T →
        ∑' h : {h : O // T ≤ K * ‖eisEmbedding h‖ ^ 2},
          ‖paperRadialFourier W (K * ‖eisEmbedding h.val‖ ^ 2)‖ ≤
        C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /
          (min 1 K ^ 2 * (1 + T) ^ A) := by
  obtain ⟨s, C, hC, hb⟩ := paperRadialFourier_source_weighted_bound (A + 2)
  refine ⟨s, C * (eisensteinCauchyMass + 1), by
    have := eisensteinCauchyMass_nonneg
    positivity, ?_⟩
  intro W K T hK hT
  let B := C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  let D := min 1 K ^ 2 * (1 + T) ^ A
  let S := {h : O | T ≤ K * ‖eisEmbedding h‖ ^ 2}
  have hp (h : S) :
      ‖paperRadialFourier W (K * ‖eisEmbedding h.val‖ ^ 2)‖ ≤
        B / D * ((1 + ‖eisEmbedding h.val‖ ^ 2) ^ 2)⁻¹ := polynomial_tail_majorant A K T _ B _ hK hT (sq_nonneg _)
      (norm_nonneg _) h.property (hb W _ (by positivity))
  have hmajor := (eisenstein_cauchy_summable.subtype S).mul_left (B / D)
  calc
    _ ≤ _ :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hmajor).tsum_le_tsum hp hmajor
    _ = _ := tsum_mul_left
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (eisensteinCauchyMass_subtype S) (div_nonneg (by positivity) (show 0 < D by positivity).le)
    _ ≤ B / D * (eisensteinCauchyMass + 1) := by
      gcongr
      linarith
    _ = _ := by ring

end EisensteinSchwartzPoisson

namespace ConcretePrimeRowBridge

open ShortDraftHeckeBridge

theorem idealSupport_injective_on_squarefree
    (F) {I J } (hI : I ∈ F) (hJ : J ∈ F)
    (hsI : Squarefree I) (hsJ : Squarefree J)
    (h : idealSupport F I = idealSupport F J) : I = J := by
  rw [← Ideal.prod_normalizedFactors_eq_self hsI.ne_zero,
    ← Ideal.prod_normalizedFactors_eq_self hsJ.ne_zero, show UniqueFactorizationMonoid.normalizedFactors I = UniqueFactorizationMonoid.normalizedFactors J by
        rw [Multiset.Nodup.ext
          ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hsI.ne_zero).mp hsI)
          ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hsJ.ne_zero).mp hsJ)]
        intro P
        constructor
        · intro hP
          let p : primePool F := ⟨P, mem_primePool_iff.mpr ⟨I, hI, hP⟩⟩
          have hp := (mem_idealSupport_iff F I p).mpr hP
          rw [h] at hp
          exact (mem_idealSupport_iff F J p).mp hp
        · intro hP
          let p : primePool F := ⟨P, mem_primePool_iff.mpr ⟨J, hJ, hP⟩⟩
          have hp := (mem_idealSupport_iff F J p).mpr hP
          rw [← h] at hp
          exact (mem_idealSupport_iff F I p).mp hp]
