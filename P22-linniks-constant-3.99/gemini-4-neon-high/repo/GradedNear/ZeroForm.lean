module

public import GradedNear.Defs
public import GradedNear.Cert.Sound

open Complex Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section

namespace GradedNear

def tn (q n : ℕ) : ℝ := Real.log n / Real.log q

def sieveNu (V : ℝ) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, grahamWeight V d) ^ 2

lemma log_q_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log q :=
  Real.log_pos (Nat.one_lt_cast.2 (by omega))

lemma tn_nonneg (q n : ℕ) (hq : 2 ≤ q) : 0 ≤ tn q n :=
  div_nonneg (Real.log_natCast_nonneg n) (log_q_pos hq).le

lemma natCast_cpow_tn {q n : ℕ} (hn : 1 ≤ n) (σ γ : ℝ) :
    (n : ℂ) ^ (-(((1 - σ / Real.log q : ℝ) : ℂ) + (γ : ℂ) * I)) =
      ((1 / n * Real.exp (σ * tn q n) : ℝ) : ℂ) * cexp (-((γ * Real.log n : ℝ) : ℂ) * I) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast (by omega : n ≠ 0)), ← natCast_log, ofReal_mul,
    show ((1 / n : ℝ) : ℂ) = cexp (-(Real.log n : ℂ)) by rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log (Nat.cast_pos.2 hn), one_div],
    ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; unfold tn; push_cast; ring

lemma tn_ge_of_gt {q n : ℕ} (hq : 2 ≤ q) {X : ℝ} (hn : ⌊(q : ℝ) ^ X⌋₊ < n) : X ≤ tn q n := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  rw [tn, le_div_iff₀ (log_q_pos hq), ← Real.log_rpow hq0]
  exact Real.log_le_log (Real.rpow_pos_of_pos hq0 X) (Nat.lt_of_floor_lt hn).le

lemma primeSum_eq_sum {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) (f : ℝ → ℝ) {X : ℝ}
    (hf : ∀ t, X ≤ t → f t = 0) (s : ℂ) :
    primeSum χ f s = ∑ n ∈ Icc 1 ⌊(q : ℝ) ^ X⌋₊,
      (Λ n : ℂ) * χ n * (n : ℂ) ^ (-s) * (f (tn q n) : ℂ) :=
  tsum_eq_sum fun n hn => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · cases Nat.lt_one_iff.1 hn; simp
    · have := hf _ (tn_ge_of_gt hq hn); simp [tn] at this; simp [this]

lemma eventually_loglog_ge (K : ℝ) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    K ≤ Real.sqrt (Real.log (Real.log q)) ∧ K ≤ Real.log (Real.log q) ∧ 2 ≤ q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop (max (K ^ 2) K))
  exact ⟨max N 2, fun q hq =>
    ⟨Real.le_sqrt_of_sq_le ((le_max_left _ _).trans (hN q (le_of_max_le_left hq))),
     (le_max_right _ _).trans (hN q (le_of_max_le_left hq)), by omega⟩⟩

lemma sum_Ioc_ite_dvd {M : Type*} [AddCommMonoid M] (f : ℕ → M) {l : ℕ} (hl : 0 < l)
    (a b : ℕ) : ∑ k ∈ Ioc a b, (if l ∣ k then f k else 0) = ∑ m ∈ Ioc (a / l) (b / l), f (l * m) := by
  rw [← sum_filter]; symm
  exact sum_nbij' (· * l) (· / l)
    (fun m hm => by
      simp only [mem_Ioc, mem_filter] at hm ⊢
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hl).1 hm.1, (Nat.le_div_iff_mul_le hl).1 hm.2⟩, dvd_mul_left _ _⟩)
    (fun k hk => by
      simp only [mem_filter, mem_Ioc] at hk ⊢
      exact ⟨(Nat.div_lt_iff_lt_mul hl).2 (by rw [Nat.div_mul_cancel hk.2]; exact hk.1.1),
        Nat.div_le_div_right hk.1.2⟩)
    (fun m _ => Nat.mul_div_cancel m hl)
    (fun k hk => Nat.div_mul_cancel (mem_filter.1 hk).2) (fun _ _ => by rw [mul_comm])

lemma burgess_any_length {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ N H : ℕ, 1 ≤ H → H ≤ q → ‖∑ n ∈ Ioc N (N + H), χ n‖ ≤ K * (H : ℝ) ^ (2 / 3 : ℝ)) :
    ∀ N H : ℕ, ‖∑ n ∈ Ioc N (N + H), χ n‖ ≤ K * (H : ℝ) ^ (2 / 3 : ℝ) := by
  cases q with | zero => omega | succ q =>
  have hper (N : ℕ) : ∑ n ∈ Ioc N (N + (q + 1)), χ n = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ, ← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range,
      Nat.add_right_comm, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
    exact (sum_congr rfl fun (x : ZMod (q + 1)) _ => by
      push_cast; exact congrArg χ (by rw [show ((Fin.val x : ℕ) : ZMod (q + 1)) = x from ZMod.natCast_zmod_val x]; rfl)).trans
      (Equiv.sum_comp (Equiv.addLeft ((N + 1 : ℕ) : ZMod (q + 1))) (fun x => χ x))
  intro N H
  induction H using Nat.strong_induction_on generalizing N with
  | _ H ih =>
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · simp
    by_cases hHq : H ≤ q + 1
    · exact h N H hH hHq
    · rw [show N + H = N + (q + 1) + (H - (q + 1)) by omega,
        ← sum_Ioc_consecutive (n := N + (q + 1)) _ (by omega) (by omega), hper, zero_add]
      exact (ih (H - (q + 1)) (by omega) _).trans (by gcongr; exact_mod_cast Nat.sub_le H (q + 1))

public theorem burgessBound_of_primitive (hB : BurgessPrimitive) : BurgessBound := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := hB (ε / 2) (by positivity)
  set C₁' := max C₁ 0; set ε₂ := ε / 2
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  have hε₂ : 0 < ε₂ := by positivity
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε₂)⌉₊
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε₂ - 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hτ (n : ℕ) (hn : n ≠ 0) : (n.divisors.card : ℝ) ≤ M ^ K * (n : ℝ) ^ ε₂ := by
    let g (p : ℕ) : ℝ := if p < K then M else 1
    rw [Nat.card_divisors hn, Nat.cast_prod]
    refine (prod_le_prod₀ (g := fun p => g p * ((p : ℝ) ^ ε₂) ^ n.factorization p) (fun _ _ => by positivity) fun p hp => ?_).trans ?_
    · push_cast; set e := n.factorization p
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      dsimp [g]; split_ifs with hpK
      · set b := (2 : ℝ) ^ ε₂
        have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε₂
        have h1 : 1 + (e : ℝ) * (b - 1) ≤ b ^ e := by simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b - 1) e
        refine le_trans (b := M * b ^ e) (by
          nlinarith [mul_nonneg (Nat.cast_nonneg e) (sub_nonneg.2 ((div_le_iff₀ (by linarith)).1 (le_max_right (1 : ℝ) (1 / (b - 1)))))]) ?_
        have : b ≤ (p : ℝ) ^ ε₂ := by dsimp [b]; gcongr
        gcongr
      · rw [one_mul]
        refine (by exact_mod_cast Nat.lt_two_pow_self (n := e) : (e : ℝ) + 1 ≤ 2 ^ e).trans (pow_le_pow_left₀ (by norm_num) ?_ e)
        rw [← Real.rpow_one (2 : ℝ), ← one_div_mul_cancel hε₂.ne', Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 hpK)) hε₂.le
    · rw [prod_mul_distrib]; refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity)
      · simp only [g, prod_ite, prod_const_one, mul_one, prod_const]
        exact pow_le_pow_right₀ hM1 ((card_le_card fun p hp => by simp_all).trans_eq (card_range K))
      · conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
        push_cast; rw [← Real.finsetProd_rpow _ _ fun _ _ => by positivity]
        exact prod_congr rfl fun _ _ => Real.rpow_pow_comm (Nat.cast_nonneg _) _ _
  refine ⟨C₁' * M ^ K, fun q χ hχ N H hH hHq => ?_⟩
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  set r := χ.conductor; set ψ := χ.primitiveCharacter
  have hψ1 : ψ ≠ 1 := fun h => hχ (by dsimp [ψ] at h; rw [← χ.changeLevel_primitiveCharacter, h, map_one])
  have hr0 : 0 < r := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have key (n : ℕ) : χ n = ∑ d ∈ q.divisors, if d ∣ n then (μ d : ℂ) * ψ n else 0 := by
    rw [← sum_filter, show q.divisors.filter (· ∣ n) = (Nat.gcd n q).divisors by
      ext d; simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hq0]; tauto, ← sum_mul,
      show ∑ d ∈ (Nat.gcd n q).divisors, (μ d : ℂ) = if Nat.gcd n q = 1 then 1 else 0 by
        rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
        simp [ArithmeticFunction.one_apply]]
    by_cases h : n.Coprime q
    · simp only [Nat.coprime_iff_gcd_eq_one.1 h, ite_true, one_mul]
      simpa using (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.2 h)).symm
    · rw [ite_eq_right (fun h' => h (Nat.coprime_iff_gcd_eq_one.2 h')), zero_mul]
      exact χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
  set B := C₁' * (q : ℝ) ^ (1 / 9 + ε₂) * (H : ℝ) ^ (2 / 3 : ℝ)
  rw [sum_congr rfl fun n _ => key n, sum_comm]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_ : _ ≤ ∑ _ ∈ q.divisors, B)).trans ?_
  · have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [sum_Ioc_ite_dvd (fun n => (μ d : ℂ) * ψ n) hd0]
    simp only [Nat.cast_mul, map_mul, ← mul_assoc, ← mul_sum]
    rw [(Nat.add_sub_of_le (Nat.div_le_div_right (c := d) (Nat.le_add_right N H))).symm, norm_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
      (by rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one)) (norm_nonneg _)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans ?_)
    refine (burgess_any_length hr0 ψ hψ1 (by positivity : 0 ≤ C₁' * (r : ℝ) ^ (1 / 9 + ε₂)) (fun N' H' hH' hHr => by
      rw [show ∑ n ∈ Ioc N' (N' + H'), ψ n = ∑ n ∈ Ioc (N' + r) (N' + r + H'), ψ n by
        simp only [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, add_right_comm _ H' 1, Nat.add_sub_cancel_left]
        exact sum_congr rfl fun _ _ => by push_cast; simp]
      exact (hC₁ _ hr0 _ χ.primitiveCharacter_isPrimitive _ _ (by omega) hH' hHr).trans (by gcongr; exact le_max_left C₁ 0)) _ _).trans ?_
    dsimp [B]; gcongr
    · exact_mod_cast Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    · exact_mod_cast Nat.sub_le_of_le_add ((Nat.div_le_div_right (by nlinarith : N + H ≤ d * H + N)).trans_eq (Nat.mul_add_div hd0 H N))
  · rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hτ q hq0) (by positivity)).trans_eq ?_
    dsimp [B]; rw [show (1 : ℝ) / 9 + ε = ε₂ + (1 / 9 + ε₂) by dsimp [ε₂]; ring,
      Real.rpow_add (Nat.cast_pos.2 (by omega)) ε₂ (1 / 9 + ε₂)]; ring

lemma laplace_eq_intervalIntegral {f : ℝ → ℝ} {x₀ B : ℝ} (hf : Condition1 f x₀ B) (z : ℂ) :
    laplace f z = ∫ t in (0 : ℝ)..x₀, (f t : ℂ) * cexp (-(z * t)) := by
  rw [intervalIntegral.integral_of_le hf.pos.le, laplace]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self fun t ht => by
    simp [hf.vanish t (by by_contra h; exact ht.2 ⟨ht.1, (not_le.1 h).le⟩)]

lemma laplace_re_conj (g : ℝ → ℝ) (z : ℂ) :
    (laplace g ((starRingEnd ℂ) z)).re = (laplace g z).re := by
  rw [← conj_re, laplace, laplace, ← integral_conj]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
    simp only [map_mul, conj_ofReal, ← Complex.exp_conj, map_neg, conj_conj]

lemma laplace_decay {f : ℝ → ℝ} {x₀ B : ℝ} (hf : Condition1 f x₀ B) (X : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Set.Icc (-X) X, ∀ Y : ℝ, M ≤ |Y| →
      ‖laplace f ((x : ℂ) + (Y : ℂ) * I)‖ ≤ ε := by
  have hx₀ := hf.pos
  have hmid : x₀ / 2 ∈ Set.Ioo (0 : ℝ) x₀ := ⟨by linarith, by linarith⟩
  set K := max (|deriv f (x₀ / 2)| + B * x₀) |deriv f x₀|
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (le_max_right _ _)
  have hK {t} (ht : t ∈ Set.Ioc 0 x₀) : |deriv f t| ≤ K := by
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · exact le_max_right _ _
    · have hmv := (convex_Ioo (0 : ℝ) x₀).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => ((hf.smooth.deriv_of_isOpen (m := 1) isOpen_Ioo le_rfl).differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioo.mem_nhds hu))
        (fun u hu => by rw [Real.norm_eq_abs]; exact hf.bound u hu) hmid ⟨ht.1, h⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      exact le_trans (by
        linarith [abs_sub_abs_le_abs_sub (deriv f t) (deriv f (x₀ / 2)),
          mul_le_mul_of_nonneg_left (show |t - x₀ / 2| ≤ x₀ from abs_le.2 ⟨by linarith [ht.1], by linarith⟩)
            ((abs_nonneg _).trans (hf.bound _ hmid))]) (le_max_left _ _)
  set C := |f 0| + K * Real.exp (X * x₀) * x₀
  refine ⟨C / ε + 1, by positivity, fun x hx Y hY => ?_⟩
  set z : ℂ := (x : ℂ) + (Y : ℂ) * I
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => (f t : ℂ)) (v := fun t : ℝ => cexp (-(z * t)))
    (u' := fun t : ℝ => ((deriv f t : ℝ) : ℂ)) (v' := fun t : ℝ => -z * cexp (-(z * t)))
    (a := 0) (b := x₀)
    (by rw [Set.uIcc_of_le hx₀.le]; exact continuous_ofReal.comp_continuousOn (hf.cont.mono Set.Icc_subset_Ici_self))
    (by fun_prop : Continuous _).continuousOn
    (fun t ht => by
      rw [min_eq_left hx₀.le, max_eq_right hx₀.le] at ht
      exact ((hf.smooth.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt.ofReal_comp)
    (fun t _ => (((hasDerivAt_id' t).ofReal_comp.const_mul z).neg.cexp).congr_deriv (by simp; ring))
    ((intervalIntegrable_const (c := K)).mono_fun'
      (measurable_ofReal.comp (measurable_deriv f)).aestronglyMeasurable
      (by rw [Set.uIoc_of_le hx₀.le]; exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by simpa using hK ht))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [show (∫ t in (0 : ℝ)..x₀, (f t : ℂ) * (-z * cexp (-(z * t)))) = -z * laplace f z by
    rw [laplace_eq_intervalIntegral hf, ← intervalIntegral.integral_const_mul]; congr 1; ext; ring,
    hf.vanish x₀ le_rfl] at hibp
  simp only [ofReal_zero, zero_mul, mul_zero, neg_zero, Complex.exp_zero, mul_one, zero_sub] at hibp
  have hMz : C / ε + 1 ≤ ‖z‖ := hY.trans (by simpa [z] using abs_im_le_norm z)
  refine le_of_mul_le_mul_left (le_trans (b := C) ?_ ((div_le_iff₀ hε).1 (by linarith)))
    (lt_of_lt_of_le (by positivity) hMz)
  rw [← norm_mul, show z * laplace f z = (f 0 : ℂ) + ∫ t in (0 : ℝ)..x₀, ((deriv f t : ℝ) : ℂ) * cexp (-(z * t)) by
    linear_combination -hibp]
  exact (norm_add_le _ _).trans (add_le_add (by simp)
    ((intervalIntegral.norm_integral_le_of_norm_le_const (C := K * Real.exp (X * x₀)) fun t ht => by
      rw [Set.uIoc_of_le hx₀.le] at ht
      rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp]
      refine mul_le_mul (hK ht) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hK0
      rw [show (-(z * t)).re = -(x * t) by simp [z]]; nlinarith [ht.1, ht.2, hx.1, hx.2]).trans_eq
      (by rw [sub_zero, abs_of_pos hx₀])))

public theorem response_lemma (hX32 : XylourisLemma32) {f : ℝ → ℝ} {x₀ B : ℝ}
    (hf1 : Condition1 f x₀ B) (hf2 : Condition2 f) (σmax : ℝ) (K₀ : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ q₀ : ℕ, ∀ q : ℕ, [NeZero q] → q₀ ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ σ γ : ℝ, |σ| ≤ σmax → |γ| ≤ Real.log q →
      ∀ Sz : Finset ℂ,
        (∀ ρ ∈ Sz, DirichletCharacter.LFunction χ ρ = 0 ∧ ‖(1 + (γ : ℂ) * I) - ρ‖ ≤ δ) →
        (∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ‖(1 + (γ : ℂ) * I) - ρ‖ ≤ δ →
          ρ ∉ Sz → (1 - ρ.re) * Real.log q < σ → M ≤ |γ - ρ.im| * Real.log q) →
        (∑ᶠ ρ ∈ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
            ‖(1 + (γ : ℂ) * I) - ρ‖ ≤ δ ∧ ρ ∉ Sz ∧ (1 - ρ.re) * Real.log q < σ},
          zmult χ ρ) ≤ K₀ →
        ∑ ρ ∈ Sz, zmult χ ρ * zeroTerm f q σ γ ρ - f 0 / 6 - η ≤ responseAt χ f σ γ := by
  obtain ⟨δ, hδ0, hδ1, q₁, hq₁⟩ := hX32 f x₀ B hf1 (hf2.nonneg 0 le_rfl) (η / 2) (half_pos hη)
  set ε' := η / 2 / ((K₀ : ℝ) + 1)
  obtain ⟨M, hM, hdecay⟩ := laplace_decay hf1 σmax (by positivity : 0 < ε')
  obtain ⟨q₂, hq₂⟩ := eventually_loglog_ge σmax
  refine ⟨M, hM, δ, hδ0, hδ1, max q₁ q₂, fun q _ hq χ hχ σ γ hσ hγ Sz hSz hsep hK => ?_⟩
  obtain ⟨hsq, -, hq2⟩ := hq₂ q ((le_max_right _ _).trans hq)
  set ℓ := Real.log q; have hℓ : 0 < ℓ := log_q_pos hq2
  set s : ℂ := ((1 - σ / ℓ : ℝ) : ℂ) + (γ : ℂ) * I
  have hsim : s.im = γ := by simp [s]
  have hX := hq₁ q ((le_max_left _ _).trans hq) χ hχ s
    ⟨by simp [s, abs_div, abs_of_pos hℓ]; exact div_le_div_of_nonneg_right (hσ.trans hsq) hℓ.le, by rwa [hsim]⟩
  set Z : Set ℂ := {ρ : ℂ | ‖(1 + (s.im : ℂ) * I) - ρ‖ ≤ δ ∧ DirichletCharacter.LFunction χ ρ = 0}
  have hZfin : Z.Finite := by
    rcases (analyticOnNhd_univ_iff_differentiable.2 (DirichletCharacter.differentiable_LFunction hχ)).eqOn_zero_or_eventually_ne_zero_of_preconnected
        isPreconnected_univ with h | h
    · exact absurd (h (Set.mem_univ 2)) (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num))
    · exact ((isCompact_closedBall (1 + (s.im : ℂ) * I) δ).finite_sdiff_of_mem_codiscreteWithin
        (codiscreteWithin_mono (Set.subset_univ _) h)).subset fun ρ ⟨hρ, hL⟩ =>
        ⟨by rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm], by simp [hL]⟩
  let g (ρ : ℂ) := zmult χ ρ * zeroTerm f q σ γ ρ
  have hmem (ρ) : ρ ∈ hZfin.toFinset ↔ DirichletCharacter.LFunction χ ρ = 0 ∧ ‖(1 + (γ : ℂ) * I) - ρ‖ ≤ δ := by
    rw [Set.Finite.mem_toFinset]; simp only [Z, Set.mem_ofPred_eq, hsim, and_comm]
  set T := hZfin.toFinset \ Sz
  set A := T.filter fun ρ => (1 - ρ.re) * ℓ < σ
  rw [show {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ ‖(1 + (γ : ℂ) * I) - ρ‖ ≤ δ ∧
      ρ ∉ Sz ∧ (1 - ρ.re) * ℓ < σ} = ↑A by ext ρ; simp only [Set.mem_ofPred_eq, A, coe_filter, T, Finset.mem_sdiff, hmem]; tauto,
    finsum_mem_coe_finset] at hK
  rw [responseAt, le_div_iff₀ hℓ]
  suffices ∑ ρ ∈ Sz, g ρ - η / 2 ≤ zeroSum χ f s δ by nlinarith [mul_le_mul_of_nonneg_left this hℓ.le]
  rw [zeroSum, finsum_mem_eq_finite_toFinset_sum _ hZfin,
    show ∑ ρ ∈ hZfin.toFinset, zmult χ ρ * (laplace f ((s - ρ) * Real.log q)).re = ∑ ρ ∈ hZfin.toFinset, g ρ from
      sum_congr rfl fun ρ _ => by
        rw [show (s - ρ) * (ℓ : ℂ) = (((1 - ρ.re) * ℓ - σ : ℝ) : ℂ) + (((γ - ρ.im) * ℓ : ℝ) : ℂ) * I from
          Complex.ext (by simp [s]; field_simp [hℓ.ne']; ring) (by simp [s])]
        rfl]
  rw [← sum_sdiff (s₁ := Sz) fun ρ hρ => (hmem ρ).2 (hSz ρ hρ),
    ← sum_filter_add_sum_filter_not T (fun ρ => (1 - ρ.re) * ℓ < σ), sub_eq_add_neg, add_comm (∑ ρ ∈ Sz, g ρ)]
  refine add_le_add (le_add_of_le_of_nonneg (le_trans (b := (∑ ρ ∈ A, zmult χ ρ) * (-ε')) ?_ ?_) (sum_nonneg fun ρ hρ =>
    mul_nonneg (Nat.cast_nonneg _) (hf2.re_nonneg _ (by
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; linarith [not_lt.1 (mem_filter.1 hρ).2])))) le_rfl
  · have : (K₀ : ℝ) * ε' ≤ η / 2 := by dsimp [ε']; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ ε' by positivity)]
  · rw [sum_mul]; refine sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [A, T, mem_filter, Finset.mem_sdiff, hmem] at hρ
    obtain ⟨⟨⟨hL, hd⟩, hρS⟩, hρadv⟩ := hρ
    have hr1 : ρ.re < 1 := lt_of_not_ge fun h => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) h hL
    exact (abs_le.1 ((abs_re_le_norm _).trans (hdecay _
      ⟨by linarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ.re) hℓ.le, le_abs_self σ], by linarith [abs_nonneg σ]⟩
      _ (by rw [abs_mul, abs_of_pos hℓ]; exact hsep ρ hL hd hρS hρadv)))).1

def ycomp {q : ℕ} {ι : Type*} (E : Entries q ι) (a : ι → ℝ) (j : ι) (n : ℕ) : ℂ :=
  (a j : ℂ) * ((Real.exp (-(E.δ j) * tn q n) : ℂ) * E.χ j n *
    cexp (-((E.γ j * Real.log n : ℝ) : ℂ) * I))

def Yn {q : ℕ} {ι : Type*} [Fintype ι] (E : Entries q ι) (a : ι → ℝ) (n : ℕ) : ℂ := ∑ j, ycomp E a j n

lemma prime_term {q : ℕ} (F : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (χ : DirichletCharacter ℂ q) (σ γ : ℝ) :
    (Λ n : ℂ) * χ n * (n : ℂ) ^ (-(((1 - σ / Real.log q : ℝ) : ℂ) + (γ : ℂ) * I)) * (F (tn q n) : ℂ) =
      ((Λ n / n * Real.exp (σ * tn q n) * F (tn q n) : ℝ) : ℂ) *
        (χ n * cexp (-((γ * Real.log n : ℝ) : ℂ) * I)) := by
  rw [natCast_cpow_tn hn]; push_cast; ring

lemma ycomp_mul_conj {q : ℕ} {ι : Type*} (E : Entries q ι) (a : ι → ℝ) (j k : ι) (n : ℕ) :
    ycomp E a j n * (starRingEnd ℂ) (ycomp E a k n) =
      ((a j * a k * Real.exp (-(E.δ j + E.δ k) * tn q n) : ℝ) : ℂ) *
        ((E.χ j * (E.χ k)⁻¹) n * cexp (-(((E.γ j - E.γ k) * Real.log n : ℝ) : ℂ) * I)) := by
  simp only [ycomp, map_mul, conj_ofReal, ← Complex.exp_conj, map_neg, conj_I, neg_mul_neg,
    MulChar.coeToFun_mul, Pi.mul_apply, show (starRingEnd ℂ) (E.χ k n) = (E.χ k)⁻¹ n from MulChar.star_apply' _ _]
  rw [neg_add, add_mul, Real.exp_add, sub_mul, ofReal_sub, neg_sub, sub_eq_add_neg, add_mul, Complex.exp_add]
  push_cast; ring

lemma norm_Yn_sq {q : ℕ} {ι : Type*} [Fintype ι] (E : Entries q ι) (a : ι → ℝ) (n : ℕ) :
    ‖Yn E a n‖ ^ 2 = ∑ j, ∑ k, (ycomp E a j n * (starRingEnd ℂ) (ycomp E a k n)).re := by
  rw [← ofReal_re (‖Yn E a n‖ ^ 2), ← normSq_eq_norm_sq, ← mul_conj, Yn, map_sum, sum_mul_sum, re_sum]
  simp_rw [re_sum]

abbrev r13 : ℝ := 1 / 3
abbrev r23 : ℝ := 2 / 3

lemma sieve_diagonal (hGr : GrahamEstimate) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ ∀ V A B : ℝ, V₀ ≤ V → V ≤ A → A ≤ B →
      ∑ n ∈ Ico ⌈A⌉₊ ⌈B⌉₊, Real.log n / n * sieveNu V n ≤
        (Real.log B ^ 2 - Real.log A ^ 2) / (2 * Real.log V) +
          C * (Real.log B ^ 2 + 1) / Real.log V ^ 2 := by
  obtain ⟨C₀, V₁, hC₀⟩ := hGr
  set C₁ := max C₀ 0; have hC₁ : 0 ≤ C₁ := le_max_right _ _
  refine ⟨3 + 3 * C₁, max V₁ (Real.exp 1), by positivity, fun V A B hV hVA hAB => ?_⟩
  have hVe : Real.exp 1 ≤ V := (le_max_right _ _).trans hV
  have hV0 : 0 < V := (Real.exp_pos 1).trans_le hVe
  have hA2 : 2 ≤ A := ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hVe).trans hVA
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  set L := Real.log V; set a := Real.log A; set b := Real.log B; set R := 1 / L + C₁ / L ^ 2
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hVe
  have hLA : L ≤ a := Real.log_le_log hV0 hVA
  have hlogAB : a ≤ b := Real.log_le_log hA0 hAB
  let S (N : ℝ) := ∑ k ∈ Icc 0 ⌊N⌋₊, sieveNu V k
  let g (t : ℝ) := Real.log t / t
  have hS (N : ℝ) (hN : V ≤ N) : S N ≤ N * R := by
    rw [show S N = ∑ k ∈ Icc 1 ⌊N⌋₊, sieveNu V k from
      (sum_subset (Icc_subset_Icc_left zero_le_one) fun k hk h1 => by
        simp only [mem_Icc] at hk h1; simp [show k = 0 by omega, sieveNu]).symm]
    simp only [sieveNu]; dsimp [R]; rw [mul_add, mul_one_div, mul_div_assoc', mul_comm N C₁]
    linarith [(abs_le.1 ((hC₀ V N ((le_max_left _ _).trans hV) hN).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by linarith)) (sq_nonneg _)))).2]
  have hd {t : ℝ} (ht : t ≠ 0) : HasDerivAt g ((1 - Real.log t) / t ^ 2) t := by
    convert (Real.hasDerivAt_log ht).div (hasDerivAt_id' t) ht using 1; field_simp
  have hpos (t : ℝ) (ht : t ∈ Set.Icc A B) : t ≠ 0 := (hA0.trans_le ht.1).ne'
  have hlogc : ContinuousOn Real.log (Set.Icc A B) := Real.continuousOn_log.mono hpos
  have hcont : ContinuousOn g (Set.Icc A B) := hlogc.div continuousOn_id hpos
  have hint : IntegrableOn (deriv g) (Set.Icc A B) :=
    ((continuousOn_const.sub hlogc).div (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (hpos t ht)).integrableOn_Icc.congr_fun
      (fun t ht => (hd (hpos t ht)).deriv.symm) measurableSet_Icc
  refine le_trans (b := 2 * a * R + b * R + R * ((b ^ 2 - a ^ 2) / 2)) ?_ (by
    dsimp [R]; field_simp
    nlinarith [sq_nonneg (b - 1), mul_nonneg hC₁ (by nlinarith [sq_nonneg (b - 1)] : 0 ≤ 5 * b ^ 2 + a ^ 2 + 6 - 4 * a - 2 * b)])
  refine ((sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => g n * sieveNu V n) (fun _ hn => mem_Icc.2 ⟨(Nat.floor_le_ceil A).trans (mem_Ico.1 hn).1,
      Nat.le_floor (Nat.lt_ceil.1 (mem_Ico.1 hn).2).le⟩) fun n _ _ =>
    mul_nonneg (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)) (sq_nonneg _)).trans_eq
    (by rw [Icc_eq_cons_Ioc (Nat.floor_le_floor hAB), sum_cons])).trans ?_
  rw [sum_mul_eq_sub_sub_integral_mul (sieveNu V) hA0.le hAB (fun t ht => (hd (hpos t ht)).differentiableAt) hint]
  refine (add_le_add le_rfl (sub_le_sub_right (sub_le_self _ (mul_nonneg (div_nonneg (by linarith) hA0.le)
    (sum_nonneg fun _ _ => sq_nonneg _))) _)).trans ?_
  rw [sub_eq_add_neg, ← add_assoc]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hm1 : 1 ≤ ⌊A⌋₊ := (Nat.one_le_floor_iff A).2 (by linarith)
    have hm0 : (0 : ℝ) < ⌊A⌋₊ := Nat.cast_pos.2 hm1
    refine (mul_le_mul_of_nonneg_left ((single_le_sum (f := sieveNu V) (fun _ _ => sq_nonneg _)
      (mem_Icc.2 ⟨Nat.zero_le _, le_rfl⟩)).trans (hS A hVA)) (div_nonneg (Real.log_natCast_nonneg _) hm0.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (Real.log_le_log hm0 (Nat.floor_le (by linarith)))
      (by linarith [Nat.lt_floor_add_one A, show (1 : ℝ) ≤ ⌊A⌋₊ from Nat.one_le_cast.2 hm1] : A ≤ 2 * ⌊A⌋₊)
      (by linarith) (by linarith)) (show 0 ≤ R by dsimp [R]; positivity)]
  · exact (mul_le_mul_of_nonneg_left (hS B (hVA.trans hAB)) (div_nonneg (by linarith) (by linarith))).trans_eq (by dsimp [g, b]; field_simp)
  · rw [← integral_neg, ← show ∫ t in Set.Ioc A B, g t = (b ^ 2 - a ^ 2) / 2 by
      rw [← intervalIntegral.integral_of_le hAB,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log t ^ 2 / 2)
          (fun x hx => by
            rw [Set.uIcc_of_le hAB] at hx
            convert ((Real.hasDerivAt_log (hpos x hx)).pow 2).div_const 2 using 1; dsimp [g]; field_simp)
          (hcont.intervalIntegrable_of_Icc hAB)]; dsimp [a, b]; ring, ← integral_const_mul]
    refine setIntegral_mono_on
      (((integrableOn_mul_sum_Icc (m := 0) (sieveNu V) hA0.le hint).mono_set Set.Ioc_subset_Icc_self).neg)
      ((hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := hA0.trans ht.1
    have hS0 : 0 ≤ S t := sum_nonneg fun _ _ => sq_nonneg _
    rw [(hd ht0.ne').deriv]; dsimp [g]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left (hS t (hVA.trans ht.1.le)) (Real.log_nonneg (by linarith [ht.1] : 1 ≤ t))]

lemma sieve_offdiag (hBur : BurgessBound) {ε' tmax : ℝ} (hε' : 0 < ε') :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ q : ℕ, 2 ≤ q →
      ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 →
      ∀ t t' β τ : ℝ, 1 / 3 + 2 * ε' < t → t ≤ t' → t' ≤ tmax → 0 ≤ β → β ≤ 1 →
        |τ| ≤ Real.log q →
        ‖∑ n ∈ Ico ⌈(q : ℝ) ^ t⌉₊ ⌈(q : ℝ) ^ t'⌉₊,
            (sieveNu ((q : ℝ) ^ ((t - 1 / 3) / 2 - ε')) n : ℂ) * ψ n * (Real.log n : ℂ) *
              (n : ℂ) ^ (-((1 + β : ℝ) + (τ : ℂ) * I))‖ ≤ C * (q : ℝ) ^ (-κ) := by
  obtain ⟨CB, hCB⟩ := hBur (ε' / 3) (by positivity)
  set C₀ := max CB 0; set c₁ := max 1 tmax; set M := 1 + 24 / ε'
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have hc₁1 : 1 ≤ c₁ := le_max_left _ _
  have hc₁t : tmax ≤ c₁ := le_max_right _ _
  refine ⟨C₀ * (99 * c₁ ^ 3 * M ^ 4), ε' / 6, by positivity, by positivity, fun q hq ψ hψ t t' β τ ht htt' ht'max hβ0 hβ1 hτ => ?_⟩
  set Q : ℝ := ↑q
  have hq1 : 1 ≤ Q := Nat.one_le_cast.2 (by omega)
  have hq0 : 0 < Q := by linarith
  have hℓ0 : 0 ≤ Real.log Q := Real.log_nonneg hq1
  set Kq := C₀ * Q ^ (1 / 9 + ε' / 3)
  have hBurq := burgess_any_length (K := Kq) (by omega : 0 < q) ψ hψ (by positivity) fun N H hH1 hHq =>
    (hCB q ψ hψ N H hH1 hHq).trans (by dsimp [Kq]; gcongr; exact le_max_left CB 0)
  set s : ℂ := ((1 + β : ℝ) : ℂ) + (τ : ℂ) * I
  have hs : 1 ≤ s.re := by simp [s]; linarith
  let wt (n : ℕ) : ℂ := (Real.log n : ℂ) * (n : ℂ) ^ (-s)
  set P := 1 + Real.log Q
  have hP1 : 1 ≤ P := by dsimp [P]; linarith
  set δ := (t - 1 / 3) / 2 - ε'; set V := Q ^ δ; set A := Q ^ t; set B := Q ^ t'
  have hV1 : 1 ≤ V := Real.one_le_rpow hq1 (by dsimp [δ]; linarith)
  have hA1 : 1 ≤ A := Real.one_le_rpow hq1 (by linarith)
  have hB1 : 1 ≤ B := Real.one_le_rpow hq1 (by linarith)
  have hN₀ : 1 ≤ ⌈A⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hN₁ : 1 ≤ ⌈B⌉₊ := Nat.ceil_pos.2 (by linarith)
  set a := ⌈A⌉₊ - 1; set b := ⌈B⌉₊ - 1; set S := Ioc 0 ⌊V⌋₊
  let g := grahamWeight V
  have hinv (a b : ℕ) : ∑ n ∈ Ioc a b, (1 : ℝ) / n ≤ 1 + Real.log b :=
    (sum_le_sum_of_subset_of_nonneg (t := Icc 1 b) (fun _ h => by simp_all; omega) (by intros; positivity)).trans
      ((by simp [harmonic_eq_sum_Icc] : _ = (harmonic b : ℝ)).trans_le (harmonic_le_one_add_log b))
  rw [show Ico ⌈A⌉₊ ⌈B⌉₊ = Ioc a b by ext n; simp only [mem_Ico, mem_Ioc, a, b]; omega,
    sum_congr rfl fun n hn => show (sieveNu V n : ℂ) * ψ n * (Real.log n : ℂ) * (n : ℂ) ^ (-s) =
        ∑ d ∈ S, ∑ e ∈ S, ((g d * g e : ℝ) : ℂ) * (if d.lcm e ∣ n then ψ n * wt n else 0) by
      have hn0 : n ≠ 0 := by rw [mem_Ioc] at hn; omega
      have hdiv : ∑ d ∈ n.divisors, g d = ∑ d ∈ S, (if d ∣ n then g d else 0) := by
        rw [← sum_filter]; symm
        refine sum_subset (fun d hd => by simp_all [Nat.mem_divisors]) fun d hd hnot =>
          ite_eq_right (not_le.2 (Nat.lt_of_floor_lt (by have := Nat.pos_of_mem_divisors hd; simp_all [S, Nat.mem_divisors])))
      simp_rw [mul_assoc]; rw [sieveNu, hdiv, sq, sum_mul_sum, ofReal_sum, sum_mul]
      refine sum_congr rfl fun d _ => by
        rw [ofReal_sum, sum_mul]; exact sum_congr rfl fun e _ => by
          by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [wt, hd, he, Nat.lcm_dvd_iff],
    sum_comm, sum_congr rfl fun _ _ => sum_comm]
  set L := Real.log (↑b + 1); set U := L + (1 + 2 * ‖s‖ * L) * (1 + L)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hg1 {d : ℕ} (hd : 0 < d) : |g d| ≤ 1 := by
    dsimp [g, grahamWeight]; split_ifs with h
    · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
      have hlogV := Real.log_nonneg (hd1.trans h)
      have h1 := Real.log_nonneg ((one_le_div (by linarith)).2 h)
      rw [abs_div, abs_mul, abs_of_nonneg h1, abs_of_nonneg hlogV]
      exact div_le_one_of_le₀ ((mul_le_of_le_one_left h1 (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))).trans
        (Real.log_le_log (by positivity) (div_le_self (by linarith) hd1))) hlogV
    · simp
  have hpow_bd {k : ℕ} (hk : 0 < k) : ‖(k : ℂ) ^ (-s)‖ ≤ 1 / k := by
    rw [norm_natCast_cpow_of_pos hk, neg_re, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hk) (by linarith)
  refine (show _ ≤ Kq * (↑a + 1) ^ (-r13) * U * ∑ d ∈ S, ∑ e ∈ S, (↑(d.lcm e) : ℝ) ^ (-r23) by
    rw [mul_sum]; refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [mul_sum]; refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
    rw [← mul_sum, norm_mul, norm_real, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (mul_le_mul (hg1 (mem_Ioc.1 hd).1) (hg1 (mem_Ioc.1 he).1) (abs_nonneg _) zero_le_one)
      (d := Kq * (↑(d.lcm e) : ℝ) ^ (-r23) * (↑a + 1) ^ (-r13) * U) ?_ (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    set l := d.lcm e; have hl : 0 < l := Nat.lcm_pos (mem_Ioc.1 hd).1 (mem_Ioc.1 he).1
    set lr : ℝ := ↑l; have hl0 : 0 < lr := Nat.cast_pos.2 hl
    set E := Kq * lr ^ (-r23) * (↑a + 1) ^ (-r13); have hE0 : 0 ≤ E := by positivity
    let f (k : ℕ) := if l ∣ k then ψ k else 0
    have hparts (b' : ℕ) : ∑ n ∈ Ioc a b', f n * wt n = (∑ k ∈ Ioc a b', f k) * wt (b' + 1) +
        ∑ n ∈ Ioc a b', (∑ k ∈ Ioc a n, f k) * (wt n - wt (n + 1)) := by
      induction b' with
      | zero => simp
      | succ b' ih =>
        by_cases hab : a ≤ b'
        · simp only [sum_Ioc_succ_top hab, ih]; ring
        · simp [Ioc_eq_empty (by omega : ¬ a < b' + 1)]
    rw [sum_congr rfl fun n _ => show (if l ∣ n then ψ n * wt n else 0) = f n * wt n by
      dsimp [f]; split_ifs <;> simp, hparts]
    rcases le_or_gt b a with hab | hab
    · rw [Ioc_eq_empty (by omega)]; simp; positivity
    have hkey (x : ℕ) (hx : a < x) : ‖∑ k ∈ Ioc a x, f k‖ ≤ E * x := by
      dsimp [f]; rw [sum_Ioc_ite_dvd (fun k => ψ k) hl]
      simp only [Nat.cast_mul, map_mul, ← mul_sum, norm_mul]
      set xr : ℝ := ↑x; have hx0 : 0 < xr := Nat.cast_pos.2 (by omega)
      refine (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
      rw [(Nat.add_sub_of_le (Nat.div_le_div_right (c := l) hx.le)).symm]
      refine ((hBurq _ _).trans (c := Kq * (xr / lr) ^ r23)
        (by gcongr; exact le_trans (by exact_mod_cast Nat.sub_le (x / l) (a / l)) Nat.cast_div_le)).trans ?_
      rw [Real.div_rpow hx0.le hl0.le, div_eq_mul_inv, ← Real.rpow_neg hl0.le,
        show xr ^ r23 = xr * xr ^ (-r13) by rw [show r23 = 1 + -r13 by norm_num, Real.rpow_add hx0, Real.rpow_one],
        show E * xr = Kq * (xr * (↑a + 1) ^ (-r13) * lr ^ (-r23)) by dsimp [E]; ring]
      have : xr ^ (-r13) ≤ (↑a + 1) ^ (-r13) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp [xr]; exact_mod_cast hx) (by norm_num)
      gcongr
    refine ((norm_add_le _ _).trans (add_le_add (b := E * L) (d := E * (1 + 2 * ‖s‖ * L) * (1 + L))
      ?_ ((norm_sum_le _ _).trans ?_))).trans_eq (by dsimp [U]; ring)
    · rw [norm_mul]
      refine (mul_le_mul (hkey b hab) (by
        dsimp only [wt]; rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.log_nonneg (Nat.one_le_cast.2 (Nat.succ_pos b)))]
        exact (mul_le_mul_of_nonneg_left (hpow_bd (Nat.succ_pos b)) (by rw [Nat.cast_succ]; exact hL0)).trans_eq (by rw [Nat.cast_succ]; ring) :
          ‖wt (b + 1)‖ ≤ L / (↑b + 1)) (norm_nonneg _) (by positivity)).trans
        (by rw [mul_assoc]; gcongr; rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_add, mul_one]; linarith)
    · refine (sum_le_sum fun n hn => ?_ : _ ≤ ∑ n ∈ Ioc a b, E * (1 + 2 * ‖s‖ * L) * (1 / (n : ℝ))).trans ?_
      · rw [mem_Ioc] at hn; rw [norm_mul]
        refine (mul_le_mul (hkey n hn.1) (d := (1 + 2 * ‖s‖ * L) / (n : ℝ) ^ 2) ?_ (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        set d : ℝ := Real.log ((↑n + 1) / n)
        have hd0 : 0 ≤ d := Real.log_nonneg ((one_le_div hn0).2 (by linarith))
        have hd1 : d ≤ 1 / n := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
        have hsub : Real.log (↑n + 1) - Real.log n = d := (Real.log_div (by linarith) hn0.ne').symm
        rw [show wt n - wt (n + 1) = (n : ℂ) ^ (-s) * (-(d : ℂ) + (Real.log (↑n + 1) : ℂ) * (1 - cexp (-(d : ℂ) * s))) by
          have hc : ((n + 1 : ℕ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * cexp (-(d : ℂ) * s) := by
            rw [cpow_def_of_ne_zero (by exact_mod_cast Nat.succ_ne_zero n), cpow_def_of_ne_zero (by exact_mod_cast (by omega : n ≠ 0)),
              ← Complex.exp_add]; congr 1; rw [← natCast_log, ← natCast_log, Nat.cast_succ, ← hsub]; push_cast; ring
          dsimp only [wt]; rw [hc, Nat.cast_succ, ← hsub]; push_cast; ring, norm_mul]
        refine (mul_le_mul (hpow_bd (by omega)) (d := 1 / (n : ℝ) + L * (2 * (1 / (n : ℝ) * ‖s‖)))
          ((norm_add_le _ _).trans (add_le_add (by rw [norm_neg, norm_real, Real.norm_of_nonneg hd0]; exact hd1) (by
            rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
            refine mul_le_mul (Real.log_le_log (by positivity) (by linarith [show (n : ℝ) ≤ b from Nat.cast_le.2 hn.2]))
              (?_ : ‖1 - cexp (-(d : ℂ) * s)‖ ≤ 2 * (1 / (n : ℝ) * ‖s‖)) (norm_nonneg _) hL0
            rw [norm_sub_rev]
            have hre : (-(d : ℂ) * s).re ≤ 0 := by simp; nlinarith [hs, hd0]
            have hnrm : ‖-(d : ℂ) * s‖ ≤ 1 / (n : ℝ) * ‖s‖ := by
              rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hd0]; gcongr
            by_cases h1 : ‖-(d : ℂ) * s‖ ≤ 1
            · exact (Complex.norm_exp_sub_one_le h1).trans (by linarith)
            · exact (norm_sub_le _ _).trans (by rw [norm_exp, norm_one]; linarith [Real.exp_le_one_iff.2 hre]))))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((hinv a b).trans
          (by gcongr; exact Real.log_le_log (Nat.cast_pos.2 (by omega)) (by linarith))) (by positivity)).trans ?_
  have : 0 ≤ A ^ (-r13) := Real.rpow_nonneg (by linarith) _
  have : 0 ≤ V ^ r23 := Real.rpow_nonneg (by linarith) _
  have : 0 ≤ 1 + Real.log (⌊V⌋₊ : ℝ) := by linarith [Real.log_natCast_nonneg ⌊V⌋₊]
  have hA13 : (↑a + 1 : ℝ) ^ (-r13) ≤ A ^ (-r13) := by
    rw [show (a : ℝ) + 1 = ⌈A⌉₊ by exact_mod_cast Nat.sub_add_cancel hN₀]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (Nat.le_ceil A) (by norm_num)
  refine ((mul_le_mul_of_nonneg_left (c := 9 * (⌊V⌋₊ : ℝ) ^ r23 * (1 + Real.log (⌊V⌋₊ : ℝ))) ?_ (by positivity)).trans
    (show _ ≤ Kq * A ^ (-r13) * (11 * c₁ ^ 2 * P ^ 3) * (9 * V ^ r23 * (c₁ * P)) by
      gcongr
      · have hLle : L ≤ c₁ * P := by
          have h2 := Real.log_le_log (Nat.cast_pos.2 hN₁)
            (by linarith [Nat.ceil_lt_add_one (show 0 ≤ B by linarith)] : (⌈B⌉₊ : ℝ) ≤ 2 * B)
          rw [Real.log_mul (by norm_num) (by linarith), Real.log_rpow hq0] at h2
          dsimp [L, P]
          rw [show (b : ℝ) + 1 = ⌈B⌉₊ by exact_mod_cast Nat.sub_add_cancel hN₁, mul_add, mul_one]
          linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num),
            mul_le_mul_of_nonneg_right (show t' ≤ c₁ by linarith) hℓ0]
        have h1 : 1 ≤ c₁ * P := by nlinarith only [hc₁1, hP1]
        have h2 : c₁ * P ≤ c₁ * P ^ 2 := by nlinarith only [h1, hP1]
        have h3 : c₁ * P ^ 2 ≤ c₁ ^ 2 * P ^ 3 := by nlinarith only [h1, h2]
        refine (show U ≤ c₁ * P + (1 + 2 * (2 * P) * (c₁ * P)) * (1 + c₁ * P) by
          dsimp [U]; gcongr
          exact (norm_add_le _ _).trans (by
            simp only [norm_real, norm_mul, norm_I, mul_one, Real.norm_eq_abs,
              abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + β)]; dsimp [P]; linarith)).trans
          (by ring_nf; linarith only [h1, h2, h3])
      · exact Nat.floor_le (by linarith)
      · have h1 := (Real.log_le_log (Nat.cast_pos.2 (Nat.floor_pos.2 hV1)) (Nat.floor_le (by linarith))).trans_eq (Real.log_rpow hq0 δ)
        dsimp [P]; rw [mul_add, mul_one]; linarith [mul_le_mul_of_nonneg_right (show δ ≤ c₁ by dsimp [δ]; linarith) hℓ0])).trans ?_
  · set K := ⌊V⌋₊; set Kr : ℝ := ↑K
    have hsum13 (Y : ℕ) : ∑ j ∈ Ioc 0 Y, (j : ℝ) ^ (-r23) ≤ 3 * (Y : ℝ) ^ r13 := by
      induction Y with
      | zero => simp
      | succ Y ih =>
        rw [sum_Ioc_succ_top (Nat.zero_le Y), Nat.cast_add, Nat.cast_one]
        set a := (↑Y + 1 : ℝ) ^ r13; set b := (Y : ℝ) ^ r13
        have ha3 : a ^ 3 = ↑Y + 1 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hb3 : b ^ 3 = Y := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hlhs : a ^ 2 * (↑Y + 1 : ℝ) ^ (-r23) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]; norm_num
        linarith only [ih, le_of_mul_le_mul_left
          (by nlinarith only [ha3, hb3, hlhs, sq_nonneg (a - b), show 0 ≤ a by positivity, show 0 ≤ b by positivity] :
            a ^ 2 * (↑Y + 1 : ℝ) ^ (-r23) ≤ a ^ 2 * (3 * (a - b))) (by positivity : 0 < a ^ 2)]
    let F (g d : ℕ) : ℝ := if g ∣ d then (d : ℝ) ^ (-r23) else 0
    have hF0 (g d : ℕ) : 0 ≤ F g d := by dsimp [F]; split_ifs <;> positivity
    refine (sum_le_sum fun d hd => sum_le_sum fun e he => show (↑(d.lcm e) : ℝ) ^ (-r23) ≤ ∑ g ∈ S, (g : ℝ) ^ r23 * (F g d * F g e) by
      rw [mem_Ioc] at hd he; set g := d.gcd e; set gr : ℝ := ↑g
      have hg0' := Nat.gcd_pos_of_pos_left e hd.1; have hg0 : 0 < gr := Nat.cast_pos.2 hg0'
      rw [show (↑(d.lcm e) : ℝ) ^ (-r23) = gr ^ r23 * (F g d * F g e) by
        simp only [F, g, Nat.gcd_dvd_left, Nat.gcd_dvd_right, ite_true]
        rw [← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg e),
          ← (by dsimp [gr]; exact_mod_cast Nat.gcd_mul_lcm d e : gr * ↑(d.lcm e) = ↑d * ↑e),
          Real.mul_rpow hg0.le (Nat.cast_nonneg _), ← mul_assoc, ← Real.rpow_add hg0]; norm_num]
      exact single_le_sum (f := fun g : ℕ => (g : ℝ) ^ r23 * (F g d * F g e))
        (fun g _ => by have := hF0 g d; have := hF0 g e; positivity)
        (mem_Ioc.2 ⟨hg0', (Nat.gcd_le_left e hd.1).trans hd.2⟩)).trans ?_
    rw [sum_congr rfl fun d _ => sum_comm, sum_comm]
    refine (sum_le_sum fun g hg => ?_ : _ ≤ ∑ g ∈ S, 9 * Kr ^ r23 * (1 / (g : ℝ))).trans (by rw [← mul_sum]; gcongr; exact hinv 0 K)
    set gr : ℝ := ↑g; have hg1' := (mem_Ioc.1 hg).1; have hg0 : 0 < gr := Nat.cast_pos.2 hg1'
    simp_rw [← mul_sum, ← sum_mul, ← sq]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun d _ => hF0 g d) (b := 3 * Kr ^ r13 * gr⁻¹) (by
      simp only [F, S]; rw [sum_Ioc_ite_dvd (fun d => (d : ℝ) ^ (-r23)) hg1', Nat.zero_div]
      simp_rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg g) (Nat.cast_nonneg _), ← mul_sum]
      refine (mul_le_mul_of_nonneg_left ((hsum13 _).trans
        (show _ ≤ 3 * (Kr / gr) ^ r13 by gcongr; exact Nat.cast_div_le)) (by positivity)).trans_eq ?_
      rw [Real.div_rpow (Nat.cast_nonneg _) hg0.le, ← Real.rpow_neg_one gr, show (-1 : ℝ) = -r23 - r13 by norm_num, Real.rpow_sub hg0]; ring) 2)
      (by positivity)).trans ?_
    rw [mul_pow, mul_pow, show (Kr ^ r13) ^ 2 = Kr ^ r23 by dsimp [Kr]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg K)]; norm_num]
    exact (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hg1') (by norm_num)).trans_eq (Real.rpow_one _))
      (by positivity)).trans_eq (by field_simp; ring)
  · refine (le_trans (by dsimp [Kq]; linear_combination : _ ≤ 99 * c₁ ^ 3 * C₀ * (Q ^ (1 / 9 + ε' / 3) * A ^ (-r13) * V ^ r23) * P ^ 4)
      (mul_le_mul_of_nonneg_left (c := M ^ 4 * Q ^ (ε' / 6)) (by
        have hlog := Real.log_le_rpow_div hq0.le (show 0 < ε' / 24 by positivity)
        have hq24 : 1 ≤ Q ^ (ε' / 24) := Real.one_le_rpow hq1 (by positivity)
        rw [div_eq_mul_inv, inv_div, mul_comm] at hlog
        refine (pow_le_pow_left₀ (by linarith) (by dsimp [P, M]; linarith : P ≤ M * Q ^ (ε' / 24)) 4).trans_eq ?_
        rw [mul_pow]; congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring) (by positivity))).trans_eq ?_
    have hexp : Q ^ (1 / 9 + ε' / 3) * A ^ (-r13) * V ^ r23 * Q ^ (ε' / 6) = Q ^ (-(ε' / 6)) := by
      simp only [A, V, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]; congr 1; dsimp [δ]; ring
    linear_combination C₀ * (99 * c₁ ^ 3 * M ^ 4) * hexp

lemma one_le_zmult {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) : 1 ≤ zmult χ ρ := by
  have ha : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h =>
    analyticOrderAt_ne_zero.2 ⟨ha ρ trivial, hρ⟩ (by
      rw [← Nat.cast_analyticOrderNatAt (ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 2) trivial
        (by rw [analyticOrderAt_eq_zero.2 (Or.inr (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num)))]; exact ENat.zero_ne_top)), h]; rfl)

section Kept
variable {q : ℕ} {ι : Type*} [NeZero q] (D : NearData) (hD : D.Valid) (hf2 : Condition2 D.f)
  (E : Entries q ι) (Sz : ι → Finset ℂ)
include hD hf2

omit [NeZero q] in
lemma zth {j : ι} {hi : ℝ} {ρ : ℂ} (hγ : ρ.im = E.γ j) (hhi : (1 - ρ.re) * Real.log q ≤ hi) :
    (laplace D.f ((hi - (D.s - E.δ j) : ℝ) : ℂ)).re ≤ zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ ∧
      0 ≤ zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ := by
  have hreal (x : ℝ) : (laplace D.f x).re = ∫ t in (0 : ℝ)..D.xf, D.f t * Real.exp (-(x * t)) := by
    rw [laplace_eq_intervalIntegral hD.f_cond]; simp_rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul]
    rw [intervalIntegral.integral_ofReal, ofReal_re]
  rw [show zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ = (laplace D.f (((1 - ρ.re) * Real.log q - (D.s - E.δ j) : ℝ) : ℂ)).re by
    simp [zeroTerm, hγ], hreal, hreal]
  have hc (z : ℝ) : ContinuousOn (fun t => D.f t * Real.exp (-(z * t))) (Set.uIcc 0 D.xf) := by
    rw [Set.uIcc_of_le hD.f_cond.pos.le]; exact (hD.f_cond.cont.mono Set.Icc_subset_Ici_self).mul (by fun_prop)
  exact ⟨intervalIntegral.integral_mono_on hD.f_cond.pos.le (hc _).intervalIntegrable (hc _).intervalIntegrable fun t ht =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [ht.1])) (hf2.nonneg t ht.1),
    intervalIntegral.integral_nonneg hD.f_cond.pos.le fun t ht => mul_nonneg (hf2.nonneg t ht.1) (Real.exp_pos _).le⟩

public theorem keptBound_single (η : ℝ) (j : ι) (hχ : E.χ j ≠ 1) {ρ : ℂ} {hi : ℝ}
    (hS : Sz j = {ρ}) (hρ : DirichletCharacter.LFunction (E.χ j) ρ = 0) (hγ : ρ.im = E.γ j)
    (hhi : (1 - ρ.re) * Real.log q ≤ hi) :
    (laplace D.f ((hi - (D.s - E.δ j) : ℝ) : ℂ)).re - D.f 0 / 6 - η ≤ keptBound D E Sz η j := by
  rw [keptBound, hS, sum_singleton]
  obtain ⟨h1, h0⟩ := zth D hD hf2 E hγ hhi
  nlinarith [one_le_zmult hχ hρ]

public theorem keptBound_pair (η : ℝ) (j : ι) (hχ : E.χ j ≠ 1) {ρ ρ' : ℂ} {hi : ℝ}
    (hne : ρ ≠ ρ') (hS : Sz j = {ρ, ρ'}) (hρ : DirichletCharacter.LFunction (E.χ j) ρ = 0)
    (hγ : ρ.im = E.γ j) (hhi : (1 - ρ.re) * Real.log q ≤ hi)
    (hρ' : DirichletCharacter.LFunction (E.χ j) ρ' = 0)
    (hleft : D.s - E.δ j ≤ (1 - ρ'.re) * Real.log q) :
    (laplace D.f ((hi - (D.s - E.δ j) : ℝ) : ℂ)).re +
        zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ' - D.f 0 / 6 - η ≤ keptBound D E Sz η j := by
  rw [keptBound, hS, sum_pair hne]
  obtain ⟨h1, h0⟩ := zth D hD hf2 E hγ hhi
  have h0' : 0 ≤ zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ' := hf2.re_nonneg _ (by simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; linarith)
  nlinarith [one_le_zmult hχ hρ, one_le_zmult hχ hρ']

public theorem keptBound_double (η : ℝ) (j : ι) {ρ : ℂ} {hi : ℝ}
    (hS : Sz j = {ρ}) (hm : 2 ≤ zmult (E.χ j) ρ) (hγ : ρ.im = E.γ j)
    (hhi : (1 - ρ.re) * Real.log q ≤ hi) :
    (laplace D.f ((hi - (D.s - E.δ j) : ℝ) : ℂ)).re +
        zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ - D.f 0 / 6 - η ≤ keptBound D E Sz η j := by
  rw [keptBound, hS, sum_singleton]
  obtain ⟨h1, h0⟩ := zth D hD hf2 E hγ hhi
  nlinarith

public theorem keptBound_pair_neg (j : ι) (hχ : E.χ j ≠ 1) {ρ ρ' : ℂ} {hi C : ℝ}
    (hne : ρ ≠ ρ') (hS : Sz j = {ρ, ρ'}) (hγ : ρ.im = E.γ j)
    (hhi : (1 - ρ.re) * Real.log q ≤ hi)
    (hρ' : DirichletCharacter.LFunction (E.χ j) ρ' = 0)
    (hm : zmult (E.χ j) ρ' ≤ zmult (E.χ j) ρ)
    (hC : -C ≤ zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ') :
    (laplace D.f ((hi - (D.s - E.δ j) : ℝ) : ℂ)).re - C - D.f 0 / 6 ≤ keptBound D E Sz 0 j ∨
      (laplace D.f ((hi - (D.s - E.δ j) : ℝ) : ℂ)).re - C - D.f 0 / 6 ≤ 0 := by
  rw [keptBound, hS, sum_pair hne]
  obtain ⟨hA, hA0⟩ := zth D hD hf2 E hγ hhi
  by_cases hAB : 0 ≤ zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ + zeroTerm D.f q (D.s - E.δ j) (E.γ j) ρ'
  · left; nlinarith [mul_le_mul_of_nonneg_right hm hA0, mul_le_mul_of_nonneg_left (one_le_zmult hχ hρ') hAB]
  · right; linarith [hf2.nonneg 0 le_rfl]

end Kept

public lemma zeroTerm_conj (f : ℝ → ℝ) (q : ℕ) (σ γ : ℝ) (ρ : ℂ) :
    zeroTerm f q σ (-γ) ((starRingEnd ℂ) ρ) = zeroTerm f q σ γ ρ := by
  unfold zeroTerm; rw [← laplace_re_conj f]; congr 2
  rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, conj_re, conj_im]; push_cast; ring

public theorem pairExcess_eq_zero (D : NearData) (hD : D.Valid) (hg0 : 0 < D.g 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ {q : ℕ} {ι : Type} [Fintype ι] (E : Entries q ι), (∀ j, E.δ j ∈ D.Δ) →
      ∀ j, (∀ k, k ≠ j → E.χ k = E.χ j → M ≤ |E.γ j - E.γ k| * Real.log q) →
        pairExcess D E j = 0 := by
  classical
  obtain ⟨M, hM, hdec⟩ := laplace_decay hD.g_cond1 (|D.s₁| + 2 * ∑ δ ∈ D.Δ, |δ|) (ε := D.d₁) (by unfold NearData.d₁; linarith)
  refine ⟨M, hM, fun {q} {ι} _ E hΔ j hsep => sum_eq_zero fun k hk => ?_⟩
  have hk' := (mem_filter.1 hk).2
  have h1 (i : ι) := single_le_sum (f := fun δ => |δ|) (fun _ _ => abs_nonneg _) (hΔ i)
  exact max_eq_left (sub_nonpos.2 ((re_le_norm _).trans (hdec _
    (by rw [Set.mem_Icc, ← abs_le, abs_neg]; linarith [abs_sub (D.s₁ - E.δ j) (E.δ k), abs_sub D.s₁ (E.δ j), h1 j, h1 k])
    _ (by rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg q)]; exact hsep k hk'.1 hk'.2))))

section Conj
variable {q : ℕ} [NeZero q]

public theorem zmult_conj {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hreal : ∀ a : ZMod q, conj (χ a) = χ a) (ρ : ℂ) :
    zmult χ (conj ρ) = zmult χ ρ := by
  let L := DirichletCharacter.LFunction χ
  have hL := DirichletCharacter.differentiable_LFunction hχ
  have heq : (fun z => conj (L (conj z))) = L :=
    (analyticOnNhd_univ_iff_differentiable.2 fun z => differentiableAt_conj_conj_iff.2 (hL _)).eq_of_eventuallyEq
      (analyticOnNhd_univ_iff_differentiable.2 hL) (z₀ := 2) <|
      eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
        fun z hz => by
          dsimp only [Function.comp_apply, L]
          rw [DirichletCharacter.LFunction_eq_LSeries χ (by rwa [conj_re]),
            DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries, LSeries, conj_tsum]
          refine tsum_congr fun n => ?_
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, hreal,
              ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]
  have hT : Tendsto (starRingEnd ℂ) (𝓝 (conj ρ)) (𝓝 ρ) := by simpa using continuous_conj.tendsto (conj ρ)
  have han {g : ℂ → ℂ} (hg : AnalyticAt ℂ g ρ) : AnalyticAt ℂ (fun z => conj (g (conj z))) (conj ρ) := by
    rw [analyticAt_iff_eventually_differentiableAt] at hg ⊢
    filter_upwards [hT.eventually hg] with z hz; exact differentiableAt_conj_conj_iff.2 hz
  simp only [zmult, analyticOrderNatAt]; congr 2
  change analyticOrderAt L (conj ρ) = analyticOrderAt L ρ
  conv_lhs => rw [← heq]
  have hf := hL.analyticAt ρ
  rcases eq_or_ne (analyticOrderAt L ρ) ⊤ with htop | htop
  · rw [htop, analyticOrderAt_eq_top]
    filter_upwards [hT.eventually (analyticOrderAt_eq_top.1 htop)] with z hz; rw [hz, map_zero]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hn]; obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 hn.symm
    refine (han hf).analyticOrderAt_eq_natCast.2 ⟨fun z => conj (g (conj z)), han hg, by simpa using hg0, ?_⟩
    filter_upwards [hT.eventually hfg] with z hz; simp [hz, smul_eq_mul]

variable {ι : Type*}

public theorem keptBound_pair_neg_real (D : NearData) (hD : D.Valid) (hf2 : Condition2 D.f)
    (E : Entries q ι) (Sz : ι → Finset ℂ) (j : ι) (hχ : E.χ j ≠ 1)
    (hreal : ∀ a : ZMod q, starRingEnd ℂ (E.χ j a) = E.χ j a) {ρ : ℂ} {hi C : ℝ}
    (hne : ρ ≠ starRingEnd ℂ ρ) (hS : Sz j = {ρ, starRingEnd ℂ ρ}) (hγ : ρ.im = E.γ j)
    (hhi : (1 - ρ.re) * Real.log q ≤ hi)
    (hρ' : DirichletCharacter.LFunction (E.χ j) (starRingEnd ℂ ρ) = 0)
    (hC : -C ≤ zeroTerm D.f q (D.s - E.δ j) (E.γ j) (starRingEnd ℂ ρ)) :
    (laplace D.f ((hi - (D.s - E.δ j) : ℝ) : ℂ)).re - C - D.f 0 / 6 ≤ keptBound D E Sz 0 j ∨
      (laplace D.f ((hi - (D.s - E.δ j) : ℝ) : ℂ)).re - C - D.f 0 / 6 ≤ 0 :=
  keptBound_pair_neg D hD hf2 E Sz j hχ hne hS hγ hhi hρ' (zmult_conj hχ hreal ρ).le hC

end Conj

lemma first_factor_bound (D : NearData) (hD : D.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      (∑ n ∈ Icc 1 ⌊(q : ℝ) ^ D.xf⌋₊, Λ n / n *
          (Real.exp (2 * D.s * tn q n) * D.f (tn q n) ^ 2 / D.omega (tn q n))) /
        Real.log q ≤ D.IB + ε := by
  obtain ⟨c, hc, hcω⟩ := hD.omega_lb
  let φ (u : ℝ) := Real.exp (2 * D.s * u) * D.f u ^ 2 / max c (D.omega u)
  have hφeq {u} (hu : 0 ≤ u) : Real.exp (2 * D.s * u) * D.f u ^ 2 / D.omega u = φ u := by
    dsimp [φ]; by_cases hf : D.f u = 0; · simp [hf]
    rw [max_eq_right (hcω u hu hf)]
  have hφ0 (v) : 0 ≤ φ v := div_nonneg (by positivity) (hc.le.trans (le_max_left _ _))
  obtain ⟨M, hM'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := D.xf)).exists_bound_of_continuousOn
    (f := fun v => Real.exp (2 * D.s * v) * D.f v ^ 2 / c) (by
      have : ContinuousOn D.f (Set.Icc 0 D.xf) := hD.f_cond.cont.mono Set.Icc_subset_Ici_self; fun_prop)
  set X := D.xf; have hX : 0 < X := hD.f_cond.pos
  set P := (range (D.m + 1)).image D.t
  have hbd (u) (hu : u ∈ Set.Icc 0 X) : φ u ≤ M :=
    (div_le_div_of_nonneg_left (by positivity) hc (le_max_left _ _)).trans
      ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hM' u hu))
  let J (h : ℝ) (i : ℕ) := Set.Icc ((i : ℝ) * h) ((i + 1) * h)
  let cell (h : ℝ) (i : ℕ) := sSup (φ '' J h i)
  let stepFn (K : ℕ) (t : ℝ) := ∑ i ∈ range K, (Set.Ioc ((i : ℝ) * (X / K)) ((i + 1) * (X / K))).indicator (fun _ => cell (X / K) i) t
  have hhK {K : ℕ} (hK : 0 < K) : 0 < X / K := div_pos hX (Nat.cast_pos.2 hK)
  have hsub {K : ℕ} (hK : 0 < K) {i : ℕ} (hi : i < K) {v : ℝ} (hv : v ∈ J (X / K) i) : v ∈ Set.Icc 0 X :=
    ⟨le_trans (by have := hhK hK; positivity) hv.1,
      hv.2.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi : (i : ℝ) + 1 ≤ K) (hhK hK).le).trans_eq (by field_simp))⟩
  have hle_cell {K : ℕ} (hK : 0 < K) {i : ℕ} (hi : i < K) {t : ℝ} (ht : t ∈ J (X / K) i) : φ t ≤ cell (X / K) i :=
    le_csSup (s := φ '' _) ⟨M, fun _ ⟨v, hv, e⟩ => e ▸ hbd v (hsub hK hi hv)⟩ ⟨_, ht, rfl⟩
  have hcell_bd {K : ℕ} (hK : 0 < K) {i : ℕ} (hi : i < K) : 0 ≤ cell (X / K) i ∧ cell (X / K) i ≤ M := by
    have hm : (i : ℝ) * (X / K) ∈ J (X / K) i := ⟨le_rfl, by nlinarith [hhK hK]⟩
    exact ⟨(hφ0 _).trans (hle_cell hK hi hm),
      csSup_le ⟨φ _, _, hm, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hbd v (hsub hK hi hv))⟩
  have hstep_eq {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : t ∈ Set.Ioc 0 X) :
      ∃ i < K, t ∈ J (X / K) i ∧ stepFn K t = cell (X / K) i := by
    have hh := hhK hK; set h := X / K; set m := ⌈t / h⌉₊; set i := m - 1
    have hm1 : 1 ≤ m := Nat.ceil_pos.2 (div_pos ht.1 hh)
    have hmK : m ≤ K := Nat.ceil_le.2 ((div_le_iff₀ hh).2 (by rw [show (K : ℝ) * h = X by dsimp [h]; field_simp]; exact ht.2))
    have hmem (j : ℕ) : t ∈ Set.Ioc ((j : ℝ) * h) ((j + 1) * h) ↔ j = i := by
      rw [Set.mem_Ioc, ← lt_div_iff₀ hh, ← div_le_iff₀ hh, ← Nat.lt_ceil, ← Nat.cast_succ, ← Nat.ceil_le]; omega
    refine ⟨i, by omega, Set.Ioc_subset_Icc_self ((hmem i).2 rfl), ?_⟩
    dsimp [stepFn]; rw [sum_eq_single i (fun j _ hj => Set.indicator_of_notMem ((hmem j).not.2 hj) _) (by simp; omega)]
    exact Set.indicator_of_mem ((hmem i).2 rfl) _
  have htend : Tendsto (fun K : ℕ => ∫ t in (0 : ℝ)..X, stepFn K t) atTop (𝓝 (∫ u in (0 : ℝ)..X, φ u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun K => aestronglyMeasurable_fun_sum _ fun _ _ => aestronglyMeasurable_const.indicator measurableSet_Ioc)
      (eventually_atTop.2 ⟨1, fun K hK => Eventually.of_forall fun t ht => by
        rw [Set.uIoc_of_le hX.le] at ht; obtain ⟨i, hi, -, hst⟩ := hstep_eq hK ht
        rw [hst, Real.norm_of_nonneg (hcell_bd hK hi).1]; exact (hcell_bd hK hi).2⟩)
      intervalIntegrable_const ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((P.finite_toSet.union (Set.finite_singleton X)).measure_zero _)] with t ht htI
    rw [Set.uIoc_of_le hX.le] at htI
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or, mem_coe] at ht
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.1 (show ContinuousAt φ t by
      have hne (k) (hk : k ≤ D.m) (h : t = D.t k) : False := ht.1 (mem_image.2 ⟨k, mem_range.2 (by omega), h.symm⟩)
      have hf : ContinuousAt D.f t := hD.f_cond.cont.continuousAt (Ici_mem_nhds htI.1)
      exact (by fun_prop : ContinuousAt (fun v => Real.exp (2 * D.s * v) * D.f v ^ 2) t).div
        (continuousAt_const.max (((hD.g_cond1.cont.continuousAt (Ici_mem_nhds htI.1)).mul (by fun_prop)).add
          (tendsto_finsetSum (f := fun k v => if D.t k ≤ v ∧ v < D.t (k + 1) then D.h k else 0) _ fun k hk => by
            rcases lt_or_gt_of_ne (hne k (by simp at hk; omega)) with ha | ha
            · exact continuousAt_const.congr (eventually_of_mem (Iio_mem_nhds ha) fun v hv => by simp [not_le.2 hv]; rfl)
            · rcases lt_or_gt_of_ne (hne (k + 1) (by simp at hk; omega)) with hb | hb
              · exact continuousAt_const.congr (eventually_of_mem (Ioo_mem_nhds ha hb) fun v hv => by simp [hv.1.le, hv.2]; rfl)
              · exact continuousAt_const.congr (eventually_of_mem (Ioi_mem_nhds hb) fun v hv => by simp [not_lt.2 hv.le]; rfl))))
        (hc.trans_le (le_max_left _ _)).ne') (η / 2) (by linarith)
    refine ⟨⌈X / δ⌉₊ + 1, fun K hK => ?_⟩
    have hK0 : 0 < K := by omega
    have hhδ : X / K < δ := (div_lt_iff₀ (Nat.cast_pos.2 hK0)).2 (by
      rw [← div_lt_iff₀' hδ]; linarith [Nat.le_ceil (X / δ), show (⌈X / δ⌉₊ : ℝ) + 1 ≤ K by exact_mod_cast hK])
    obtain ⟨i, hi, hiJ, hst⟩ := hstep_eq hK0 htI
    rw [Real.dist_eq, abs_lt, hst]
    refine ⟨by linarith [hle_cell hK0 hi hiJ], ?_⟩
    linarith [csSup_le (s := φ '' J (X / K) i) (a := φ t + η / 2) ⟨φ t, t, hiJ, rfl⟩ (by
      rintro _ ⟨v, hv, rfl⟩
      have := hδφ (x := v) (by dsimp only [J] at hv hiJ; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2, hiJ.1, hiJ.2])
      rw [Real.dist_eq, abs_lt] at this; linarith [this.2])]
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 _ (lt_add_of_pos_right _ (half_pos hε)))
  set K := K₁ + 1; have hK : 0 < K := Nat.succ_pos _
  set h := X / K; have hh : 0 < h := hhK hK
  have hK1 := hK₁ K (Nat.le_succ _)
  rw [show ∫ t in (0 : ℝ)..X, stepFn K t = ∑ i ∈ range K, cell h i * h by
      rw [intervalIntegral.integral_of_le hX.le]; dsimp only [stepFn]
      rw [integral_finsetSum _ fun i _ => (integrableOn_const (C := cell h i) (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc]
      refine sum_congr rfl fun i hi => ?_
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
          (Set.Ioc_subset_Ioc (by positivity) (hsub hK (mem_range.1 hi) ⟨by nlinarith, le_rfl⟩).2),
        setIntegral_const, smul_eq_mul, mul_comm, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      ring,
    show (∫ u in (0 : ℝ)..X, φ u) = D.IB by
      rw [intervalIntegral.integral_of_le hX.le]; symm
      exact (setIntegral_congr_fun measurableSet_Ioi fun v hv => hφeq hv.le).trans
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self fun v hv => by
          simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hv
          simp [φ, hD.f_cond.vanish v (hv.2 hv.1).le])] at hK1
  refine ⟨⌈Real.exp (18 * K * M / ε)⌉₊ + 2, fun q hq => ?_⟩
  have hqR : (1 : ℝ) < q := Nat.one_lt_cast.2 (by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  have hℓ : 0 < Real.log q := Real.log_pos hqR
  have hℓbig : 18 * K * M < ε * Real.log q := by
    rw [← div_lt_iff₀' hε, Real.lt_log_iff_exp_lt hq0]
    linarith [Nat.le_ceil (Real.exp (18 * K * M / ε)), show (⌈Real.exp (18 * K * M / ε)⌉₊ : ℝ) + 2 ≤ q by exact_mod_cast hq]
  simp_rw [hφeq (tn_nonneg q _ (by omega))]
  let qx (i : ℕ) := (q : ℝ) ^ ((i : ℝ) * h)
  let mS (y : ℝ) := ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n / n
  let dm (i : ℕ) := mS (qx (i + 1)) - mS (qx i)
  have hpart (j) (hj : j ≤ K) : ∑ n ∈ Ioc 0 ⌊qx j⌋₊, Λ n / n * φ (tn q n) ≤ ∑ i ∈ range j, cell h i * dm i := by
    induction j with
    | zero => simp [qx, show Ioc 0 1 = {1} from rfl]
    | succ j ih =>
      have hmonoF : ⌊qx j⌋₊ ≤ ⌊qx (j + 1)⌋₊ :=
        Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hqR.le (by push_cast; nlinarith))
      rw [sum_range_succ, ← sum_Ioc_consecutive _ (Nat.zero_le _) hmonoF,
        show dm j = ∑ n ∈ Ioc ⌊qx j⌋₊ ⌊qx (j + 1)⌋₊, Λ n / n by
          dsimp [dm, mS]; rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hmonoF]; ring, mul_sum]
      refine add_le_add (ih (by omega)) (sum_le_sum fun n hn => ?_)
      rw [mem_Ioc] at hn; have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      rw [mul_comm (cell h j)]
      refine mul_le_mul_of_nonneg_left (hle_cell hK (by omega) ⟨?_, ?_⟩)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hnR.le)
      · exact (le_div_iff₀ hℓ).2 (by rw [← Real.log_rpow hq0]; exact Real.log_le_log (Real.rpow_pos_of_pos hq0 _) (Nat.lt_of_floor_lt hn.1).le)
      · exact (div_le_iff₀ hℓ).2 (by rw [← Nat.cast_succ, ← Real.log_rpow hq0]; exact Real.log_le_log hnR ((Nat.le_floor_iff (Real.rpow_pos_of_pos hq0 _).le).1 hn.2))
  have hm (j : ℕ) : (j : ℝ) * h * Real.log q - 2 ≤ mS (qx j) ∧ mS (qx j) ≤ (j : ℝ) * h * Real.log q + 7 := by
    rw [← Real.log_rpow hq0]; set y := qx j; set N := ⌊y⌋₊
    have hy : 1 ≤ y := Real.one_le_rpow hqR.le (by positivity)
    have hN : 1 ≤ N := Nat.le_floor (by simpa using hy)
    have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hlogsum : ∑ n ∈ Ioc 0 N, Real.log n = ∑ n ∈ Ioc 0 N, Λ n * ↑(N / n) := by
      simpa [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using
        ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (R := ℝ) Λ N
    have hlo : Real.log N - 1 ≤ mS y := le_of_mul_le_mul_left (by
      linarith [Real.le_sum_log_nat N, show ∑ n ∈ Ioc 0 N, Λ n * (N / n : ℕ) ≤ N * mS y by
        dsimp [mS]; rw [mul_sum]
        exact sum_le_sum fun n _ => (mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)]) hNR
    have hup : mS y ≤ Real.log N + (Real.log 4 + 4) := le_of_mul_le_mul_left (by
      have h1 := Real.sum_log_le' (x := (N : ℝ)) (Nat.one_le_cast.2 hN); rw [Nat.floor_natCast] at h1
      have h2 : N * mS y - Chebyshev.psi N ≤ ∑ n ∈ Ioc 0 N, Λ n * ↑(N / n) := by
        rw [Chebyshev.psi, Nat.floor_natCast]; dsimp [mS]; rw [mul_sum, ← sum_sub_distrib]
        refine sum_le_sum fun n _ => (by ring : (N : ℝ) * (Λ n / n) - Λ n = Λ n * ((N : ℝ) / n - 1)).trans_le
          (mul_le_mul_of_nonneg_left (by rw [← Nat.floor_div_eq_div (K := ℝ)]; linarith [Nat.lt_floor_add_one ((N : ℝ) / n)])
            ArithmeticFunction.vonMangoldt_nonneg)
      nlinarith [Chebyshev.psi_le_const_mul_self hNR.le]) hNR
    constructor <;> linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num),
      Real.log_le_log hNR (Nat.floor_le (by linarith)),
      (Real.log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one y, show (1 : ℝ) ≤ N from Nat.one_le_cast.2 hN] : y ≤ 2 * N)).trans_eq
        (Real.log_mul (by norm_num) hNR.ne')]
  rw [show Icc 1 ⌊(q : ℝ) ^ X⌋₊ = Ioc 0 ⌊qx K⌋₊ by
      rw [show qx K = (q : ℝ) ^ X by dsimp [qx, h]; congr 1; field_simp]; ext; simp; omega, div_le_iff₀ hℓ]
  refine (hpart K le_rfl).trans ((sum_le_sum fun i hi => show cell h i * dm i ≤ cell h i * h * Real.log q + 9 * M by
    have h1 := (hm (i + 1)).2; push_cast at h1; obtain ⟨hc0, hcM⟩ := hcell_bd hK (mem_range.1 hi)
    dsimp [dm]; nlinarith [(hm i).1]).trans ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
  nlinarith [mul_lt_mul_of_pos_right hK1 hℓ]

section Threshold
variable (hX31 : XylourisLemma31) (hX32 : XylourisLemma32) (hBur : BurgessPrimitive)
  (hGr : GrahamEstimate) (D : NearData) (hD : D.Valid)
include hX31 hX32 hBur hGr hD

public theorem graded_near_lemma {η : ℝ} (hη : 0 < η) :
    ∃ q₀ : ℕ, ∀ q : ℕ, [NeZero q] → q₀ ≤ q → ∀ T : ℝ, 0 ≤ T → T ≤ Real.log q / 3 →
      SafeAnchor q D.s₁ (2 * T + 1) →
      ∀ (ι : Type) [Fintype ι] (E : Entries q ι),
        (∀ j, E.χ j ≠ 1) → (∀ j, |E.γ j| ≤ T) → (∀ j, E.δ j ∈ D.Δ) →
        ((∃ k < D.m, D.h k ≠ 0) → Function.Injective E.χ) →
        ∀ a : ι → ℝ, (∀ j, 0 ≤ a j) →
          (max 0 (∑ j, a j * response D E j)) ^ 2 ≤
            (1 + η) * D.IB *
              (∑ j, (D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) * a j ^ 2 +
                (D.d₁ + η) * (∑ j, a j) ^ 2) := by
  classical
  obtain ⟨c, hc, hωc⟩ := hD.omega_lb
  obtain ⟨qF, hqF⟩ := first_factor_bound D hD (ε := η * D.IB) (mul_pos hη hD.IB_pos)
  set Kg : ℝ := |D.s₁| + 2 * ∑ δ ∈ D.Δ, δ
  obtain ⟨Cg, q₁, hCg⟩ := hX31 D.g D.xg D.Bg hD.g_cond1
  obtain ⟨δg, hδg0, hδg1, q₂, hq₂⟩ := hX32 D.g D.xg D.Bg hD.g_cond1 (hD.g_cond2.nonneg 0 le_rfl) (η / 2) (half_pos hη)
  obtain ⟨q₃, hq₃⟩ := eventually_loglog_ge (max Kg (|Cg| / (η / 2) + 1))
  obtain ⟨CB, V₀, hCB0, hdiagG⟩ := sieve_diagonal hGr
  obtain ⟨CC, κ, hCC0, hκ, hoffC⟩ := sieve_offdiag (burgessBound_of_primitive hBur) (tmax := D.t D.m) hD.ε'_pos
  have ht_mono {k l} (hkl : k ≤ l) (hl : l ≤ D.m) : D.t k ≤ D.t l :=
    Nat.le_induction (fun _ => le_rfl) (fun m _ ih h => (ih (by omega)).trans (hD.t_lt m (by omega)).le) l hkl hl
  have ht0k (k) (hk : k < D.m) : 1 / 3 + 2 * D.ε' < D.t k := hD.t_zero.trans_le (ht_mono (Nat.zero_le k) hk.le)
  have hlev_pos (k) (hk : k < D.m) : 0 < D.level k := by unfold NearData.level; linarith [ht0k k hk]
  have hlev_lt (k) (hk : k < D.m) : D.level k < D.t k := by unfold NearData.level; linarith [ht0k k hk, hD.ε'_pos]
  have htlog : Tendsto (fun q : ℕ => Real.log q) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun q : ℕ => (Real.log q)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htlog
  let err (q k : ℕ) : ℝ := CB * (D.t (k + 1) ^ 2 + 1) / D.level k ^ 2 * (Real.log q)⁻¹ +
    CC * (q : ℝ) ^ (-κ) * (Real.log q)⁻¹ + 2 * D.level k * (q : ℝ) ^ (-(D.t k - D.level k))
  have hqE_T : Tendsto (fun q : ℕ => ∑ k ∈ range D.m, D.h k * err q k) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ k ∈ range D.m, D.h k * (0 + 0 + 0) by simp]
    refine tendsto_finsetSum _ fun k hk => Tendsto.const_mul _ (Tendsto.add (Tendsto.add ?_ ?_) ?_)
    · simpa only [mul_zero] using hinv.const_mul (CB * (D.t (k + 1) ^ 2 + 1) / D.level k ^ 2)
    · simpa only [mul_zero, mul_assoc, Function.comp_apply] using (((tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop).mul hinv).const_mul CC
    · simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by linarith [hlev_lt k (mem_range.1 hk)])).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * D.level k)
  obtain ⟨qE, hqE⟩ := eventually_atTop.1 ((tendsto_order.1 hqE_T).2 (η / 2) (half_pos hη))
  obtain ⟨qV, hqV⟩ := eventually_atTop.1 ((Finset.eventually_all (range D.m)).2 fun k hk =>
    ((tendsto_rpow_atTop (hlev_pos k (mem_range.1 hk))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop V₀)
  refine ⟨max (max (max qF q₁) (max q₂ q₃)) (max (max qE qV) 3), fun q _ hq T hT hTq hsafe ι _ E _ hγ hΔ hinj a ha => ?_⟩
  have hq2 : 2 ≤ q := by omega
  set Q : ℝ := ↑q; set ℓ := Real.log Q; have hℓ : 0 < ℓ := log_q_pos hq2
  have hqR : (1 : ℝ) < Q := Nat.one_lt_cast.2 (by omega)
  have hq0 : 0 < Q := by linarith
  have hq1 : 1 ≤ Q := hqR.le
  have hℓ1 : 1 ≤ ℓ := (Real.le_log_iff_exp_le hq0).2 (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ Q from Nat.cast_le.2 (show 3 ≤ q by omega)])
  set Sf := Icc 1 ⌊Q ^ D.xf⌋₊; set N := max ⌊Q ^ D.xf⌋₊ ⌊Q ^ D.xg⌋₊
  let w (n : ℕ) := Λ n / n * D.omega (tn q n)
  let cw (n : ℕ) := Λ n / n * Real.exp (D.s * tn q n) * D.f (tn q n)
  let gD (δ : ℝ) := ∫ u in Set.Ioi (0 : ℝ), D.g u * Real.exp ((D.s₁ - 2 * δ) * u)
  let maink (k : ℕ) := (D.t (k + 1) ^ 2 - D.t k ^ 2) / (2 * D.level k)
  let sD (δ : ℝ) := ∑ k ∈ range D.m, D.h k * Real.exp (-2 * δ * D.t k) * maink k
  have hw0 (n) : 0 ≤ w n := mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
    (add_nonneg (mul_nonneg (hD.g_cond2.nonneg _ (tn_nonneg q n hq2)) (Real.exp_pos _).le)
      (sum_nonneg fun k hk => by split_ifs; exacts [hD.h_nonneg k (mem_range.1 hk), le_rfl]))
  refine (show (max 0 (∑ j, a j * response D E j)) ^ 2 ≤ (∑ j, a j * response D E j) ^ 2 by
    rw [max_def]; split_ifs <;> simp [sq_nonneg]).trans ?_
  rw [show ∑ j, a j * response D E j = -(∑ n ∈ Sf, (cw n : ℂ) * Yn E a n).re / ℓ by
    rw [sum_congr rfl fun j _ => show a j * response D E j = -(∑ n ∈ Sf, (cw n : ℂ) * ycomp E a j n).re / ℓ by
      unfold response
      rw [primeSum_eq_sum hq2 _ _ hD.f_cond.vanish, ← mul_div_assoc, mul_neg, ← re_ofReal_mul, mul_sum]
      congr 3; refine sum_congr rfl fun n hn => ?_
      rw [prime_term D.f (mem_Icc.1 hn).1, ycomp, show Real.exp ((D.s - E.δ j) * tn q n) =
        Real.exp (D.s * tn q n) * Real.exp (-E.δ j * tn q n) by rw [← Real.exp_add]; congr 1; ring]
      dsimp [cw]; push_cast; ring, ← sum_div, sum_neg_distrib, ← re_sum]
    congr 3; rw [sum_comm]; exact sum_congr rfl fun n _ => by rw [Yn, mul_sum], neg_div, neg_sq, div_pow]
  refine (div_le_div_of_nonneg_right (((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_re_le_norm (∑ n ∈ Sf, (cw n : ℂ) * Yn E a n)).trans ((norm_sum_le _ _).trans_eq
      (sum_congr rfl fun _ _ => by rw [norm_mul, norm_real, Real.norm_eq_abs]))) 2)).trans
    (show _ ≤ (∑ n ∈ Sf, cw n ^ 2 / w n) * (∑ n ∈ Sf, w n * ‖Yn E a n‖ ^ 2) by
      rw [sum_congr rfl fun n hn => show |cw n| * ‖Yn E a n‖ = (|cw n| / Real.sqrt (w n)) * (Real.sqrt (w n) * ‖Yn E a n‖) by
        by_cases hne : cw n = 0; · simp [hne]
        have : Real.sqrt (w n) ≠ 0 := (Real.sqrt_pos.2 (mul_pos (div_pos
          (lt_of_le_of_ne ArithmeticFunction.vonMangoldt_nonneg fun h => hne (by simp [cw, ← h]))
          (Nat.cast_pos.2 (mem_Icc.1 hn).1)) (hc.trans_le (hωc _ (tn_nonneg q n hq2) fun h => hne (by simp [cw, h]))))).ne'
        field_simp]
      exact (sum_mul_sq_le_sq_mul_sq Sf _ _).trans_eq (by simp_rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (hw0 _)]))) (sq_nonneg _)).trans ?_
  rw [sq, ← div_mul_div_comm]
  refine mul_le_mul ?_ ?_ (div_nonneg (sum_nonneg fun n _ => mul_nonneg (hw0 n) (sq_nonneg _)) hℓ.le) (by have := hD.IB_pos; positivity)
  · rw [sum_congr rfl fun n hn => show cw n ^ 2 / w n =
        Λ n / n * (Real.exp (2 * D.s * tn q n) * D.f (tn q n) ^ 2 / D.omega (tn q n)) by
      dsimp [cw, w]; by_cases hΛ : Λ n = 0; · simp [hΛ]
      by_cases hω : D.omega (tn q n) = 0; · simp [hω]
      have : (0 : ℝ) < n := Nat.cast_pos.2 (mem_Icc.1 hn).1
      rw [two_mul, add_mul, Real.exp_add]; field_simp]
    linarith [hqF q (by omega)]
  · refine (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (le_max_left _ ⌊Q ^ D.xg⌋₊))
      fun n _ _ => mul_nonneg (hw0 n) (sq_nonneg _)) hℓ.le).trans ?_
    rw [show D.d₁ + η = (D.d₁ + η / 2) + η / 2 by ring]
    simp_rw [w, NearData.omega, mul_add,
      show ∀ δ, D.Dδ δ = gD δ + sD δ from fun δ => by simp only [NearData.Dδ, gD, sD, maink, mul_div_assoc],
      add_sub_right_comm, add_right_comm _ (sD _), add_mul, sum_add_distrib, add_div]
    rw [add_add_add_comm]
    obtain ⟨hsq, hll, -⟩ := hq₃ q (by omega)
    refine add_le_add ?_ ?_
    · clear hdiagG hoffC ht_mono ht0k hlev_pos hlev_lt htlog hinv hqE_T hqE hqV hqF hw0
      let s (j k : ι) : ℂ := ((1 - (D.s₁ - E.δ j - E.δ k) / ℓ : ℝ) : ℂ) + ((E.γ j - E.γ k : ℝ) : ℂ) * I
      rw [show ∑ n ∈ Icc 1 N, Λ n / n * (D.g (tn q n) * Real.exp (D.s₁ * tn q n)) * ‖Yn E a n‖ ^ 2 =
          ∑ j, ∑ k, a j * a k * (primeSum (E.χ j * (E.χ k)⁻¹) D.g (s j k)).re by
        rw [← sum_subset (Icc_subset_Icc le_rfl (le_max_right _ _)) fun n hn hn' => by
          rw [hD.g_cond1.vanish _ (tn_ge_of_gt hq2 (by simp only [mem_Icc, not_and, not_le] at hn hn'; exact hn' hn.1))]; simp]
        simp_rw [primeSum_eq_sum hq2 _ _ hD.g_cond1.vanish, re_sum, norm_Yn_sq, mul_sum]
        refine (sum_congr rfl fun n hn => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_).trans
          (by rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm)
        rw [ycomp_mul_conj, prime_term D.g (mem_Icc.1 hn).1, re_ofReal_mul, re_ofReal_mul,
          show (D.s₁ - E.δ j - E.δ k) * tn q n = D.s₁ * tn q n + -(E.δ j + E.δ k) * tn q n by ring, Real.exp_add]; ring]
      have hsre (j k) : (s j k).re = 1 - (D.s₁ - E.δ j - E.δ k) / ℓ := by simp [s]
      have him (j k) : |(s j k).im| ≤ 2 * T := by simp [s]; linarith [abs_sub (E.γ j) (E.γ k), hγ j, hγ k]
      have hreg (j k) : LemmaRegion q (s j k) := by
        refine ⟨?_, by linarith [him j k]⟩
        rw [hsre, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hℓ]
        have h1 (i : ι) := single_le_sum hD.Δ_nonneg (hΔ i)
        exact div_le_div_of_nonneg_right ((show |D.s₁ - E.δ j - E.δ k| ≤ Kg by
          linarith [abs_sub (D.s₁ - E.δ j) (E.δ k), abs_sub D.s₁ (E.δ j),
            abs_of_nonneg (hD.Δ_nonneg _ (hΔ j)), abs_of_nonneg (hD.Δ_nonneg _ (hΔ k)), h1 j, h1 k]).trans
          ((le_max_left _ _).trans hsq)) hℓ.le
      let M (j k : ι) := (primeSum (E.χ j * (E.χ k)⁻¹) D.g (s j k)).re / ℓ
      let R (j k : ι) := (laplace D.g (((-(D.s₁ - E.δ j - E.δ k) : ℝ) : ℂ) + (((E.γ j - E.γ k) * ℓ : ℝ) : ℂ) * I)).re
      have hsame (j k) (hjk : E.χ j = E.χ k) : M j k ≤ R j k + η / 2 := by
        dsimp [M, R]
        have hb := (re_le_norm _).trans (hCg q (by omega) (s j k) (hreg j k))
        rw [sub_re, re_ofReal_mul, show (s j k - 1) * (ℓ : ℂ) =
            ((-(D.s₁ - E.δ j - E.δ k) : ℝ) : ℂ) + (((E.γ j - E.γ k) * ℓ : ℝ) : ℂ) * I from
          Complex.ext (by simp [s]; field_simp [hℓ.ne']; ring) (by simp [s])] at hb
        have h2 : |Cg| + η / 2 ≤ η / 2 * Real.log ℓ := by
          have := (le_max_right Kg _).trans hll; rw [div_add_one (half_pos hη).ne', div_le_iff₀ (half_pos hη)] at this; linarith
        rw [hjk, mul_inv_cancel, div_le_iff₀ hℓ]
        linarith [(div_le_iff₀ (by nlinarith only [h2, hη, abs_nonneg Cg])).2 (by nlinarith only [h2, hη, hℓ, le_abs_self Cg] : Cg * ℓ ≤ η / 2 * ℓ * Real.log ℓ)]
      let P (j k : ι) := if k ≠ j ∧ E.χ k = E.χ j then max 0 (R j k - D.d₁) else 0
      rw [sum_div]; simp_rw [sum_div, mul_div_assoc]
      refine (sum_le_sum fun j _ => sum_le_sum fun k _ => show a j * a k * M j k ≤
          a j * a k * (D.d₁ + η / 2) + (if k = j then a j * a k * (R j k - D.d₁) else 0) + a j * a k * P j k by
        have hajk : 0 ≤ a j * a k := mul_nonneg (ha j) (ha k)
        dsimp only [P]; split_ifs with h1 h2 h2
        · exact absurd h1 h2.1
        · subst h1; linarith [mul_le_mul_of_nonneg_left (hsame k k rfl) hajk]
        · linarith [mul_le_mul_of_nonneg_left (hsame j k h2.2.symm) hajk,
            mul_le_mul_of_nonneg_left (le_max_right 0 (R j k - D.d₁)) hajk]
        · have h1' : E.χ j * (E.χ k)⁻¹ ≠ 1 := fun h => h2 ⟨h1, (mul_inv_eq_one.1 h).symm⟩
          refine (mul_le_mul_of_nonneg_left (c := D.d₁ + η / 2) (by
            dsimp [M, NearData.d₁]; rw [div_le_iff₀ hℓ]
            linarith [hq₂ q (by omega) _ h1' (s j k) (hreg j k), mul_nonneg hℓ.le (show 0 ≤ zeroSum (E.χ j * (E.χ k)⁻¹) D.g (s j k) δg from
              finsum_nonneg fun ρ => finsum_nonneg fun hρ => mul_nonneg (Nat.cast_nonneg _)
                (hD.g_cond2.re_nonneg _ (by
                  have hρim : |ρ.im| ≤ 2 * T + 1 := by
                    have h2 := abs_im_le_norm (1 + ((s j k).im : ℂ) * I - ρ)
                    simp at h2; rw [abs_sub_comm] at h2
                    linarith [abs_sub_abs_le_abs_sub ρ.im (s j k).im, him j k, hρ.1]
                  rw [mul_comm, re_ofReal_mul, sub_re, hsre]
                  exact mul_nonneg hℓ.le (by linarith [hsafe _ h1' ρ hρ.2 hρim,
                    div_le_div_of_nonneg_right (by linarith [hD.Δ_nonneg _ (hΔ j), hD.Δ_nonneg _ (hΔ k)] : D.s₁ - E.δ j - E.δ k ≤ D.s₁) hℓ.le]))))]) hajk).trans_eq (by ring)).trans ?_
      have hRself (j) : R j j = gD (E.δ j) := by
        dsimp [R, laplace]; rw [sub_self, zero_mul, ofReal_zero, zero_mul, add_zero, ← ofReal_re (gD (E.δ j)), ← integral_complex_ofReal]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [ofReal_mul, ofReal_exp]; congr 2; push_cast; ring
      have hPsum (j) : ∑ k, P j k = pairExcess D E j := by
        rw [pairExcess, sameCharOthers, sum_filter]; exact sum_congr rfl fun k _ => by dsimp [P, R]; split_ifs <;> rfl
      simp_rw [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hRself, ← sum_mul, ← mul_sum, ← sum_mul,
        ← sq, ← hPsum, mul_comm (a _ ^ 2)]
      rw [← add_mul, mul_comm (D.d₁ + η / 2), add_comm ((∑ j, a j) ^ 2 * _), add_right_comm]
      refine add_le_add (add_le_add le_rfl ?_) le_rfl
      refine (sum_le_sum fun j _ => sum_le_sum fun k _ => show a j * a k * P j k ≤ (a j ^ 2 * P j k + a k ^ 2 * P j k) / 2 by
        linarith [mul_le_mul_of_nonneg_right (two_mul_le_add_sq (a j) (a k)) (by dsimp [P]; split_ifs <;> simp : 0 ≤ P j k)]).trans_eq ?_
      simp_rw [← sum_div, sum_add_distrib]
      rw [show ∑ j, ∑ k, a k ^ 2 * P j k = ∑ j, ∑ k, a j ^ 2 * P j k by
        rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
          congr 1; simp only [P, ne_comm (a := j), eq_comm (a := E.χ j)]
          rw [show R k j = R j k by
            dsimp [R]; rw [← laplace_re_conj]; congr 2
            rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]; push_cast; ring], add_self_div_two]
      simp_rw [sum_mul, mul_comm (a _ ^ 2)]
    · clear hCg hq₂ hq₃ hw0 hsafe htlog hinv hqE_T
      have hδ (j) : 0 ≤ E.δ j := hD.Δ_nonneg _ (hΔ j)
      by_cases hH : ∃ k < D.m, D.h k ≠ 0
      swap
      · push Not at hH
        have hS0 (u) : D.sieveH u = 0 := sum_eq_zero fun k hk => by simp [hH k (mem_range.1 hk)]
        have hD0 (δ) : sD δ = 0 := sum_eq_zero fun k hk => by simp [hH k (mem_range.1 hk)]
        simp only [hS0, hD0, mul_zero, zero_mul, sum_const_zero, zero_div, zero_add]; positivity
      have hinj' := hinj hH
      have hrpow_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : Q ^ t ≤ n ↔ t ≤ tn q n := by
        rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hq0 t) (Nat.cast_pos.2 hn), Real.log_rpow hq0, tn, le_div_iff₀ hℓ]
      have hy (j n) : ‖ycomp E a j n‖ ≤ a j * Real.exp (-E.δ j * tn q n) := by
        simp only [ycomp, norm_mul, norm_real, Real.norm_of_nonneg (ha j),
          Real.norm_of_nonneg (Real.exp_pos _).le, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le ((E.χ j).norm_le_one _)) (ha j)
      let Z (j j' : ι) (n : ℕ) := (ycomp E a j n * (starRingEnd ℂ) (ycomp E a j' n)).re
      let cellF (k : ℕ) := (Icc 1 N).filter fun n => D.t k ≤ tn q n ∧ tn q n < D.t (k + 1)
      rw [show ∑ n ∈ Icc 1 N, Λ n / n * D.sieveH (tn q n) * ‖Yn E a n‖ ^ 2 =
          ∑ k ∈ range D.m, D.h k * ∑ n ∈ cellF k, Λ n / n * ‖Yn E a n‖ ^ 2 by
        unfold NearData.sieveH; simp_rw [mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [sum_filter]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring,
        sum_div]
      refine (sum_le_sum fun k hk => ?_ : _ ≤ ∑ k ∈ range D.m,
          D.h k * ((∑ j, Real.exp (-2 * E.δ j * D.t k) * maink k * a j ^ 2) + err q k * (∑ j, a j) ^ 2)).trans ?_
      · have hk' := mem_range.1 hk
        set V := Q ^ D.level k; set A := Q ^ D.t k; set B := Q ^ D.t (k + 1); set C := Ico ⌈A⌉₊ ⌈B⌉₊
        have hVpos : 1 < V := Real.one_lt_rpow hqR (hlev_pos k hk')
        have hA1 : 1 ≤ A := Real.one_le_rpow hq1 (by linarith [hlev_lt k hk', hlev_pos k hk'])
        have hC1 (n) (hn : n ∈ C) : 1 ≤ n := (Nat.ceil_pos.2 (by linarith : 0 < A)).trans_le (mem_Ico.1 hn).1
        set e1 := CB * (D.t (k + 1) ^ 2 + 1) / D.level k ^ 2 * ℓ⁻¹
        set Ok := CC * Q ^ (-κ)
        let ws (n : ℕ) := Real.log n / n * sieveNu V n
        set S := C.filter fun n => IsPrimePow n ∧ (Nat.minFac n : ℝ) ≤ V
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hℓ).2 ?_) (hD.h_nonneg k hk')
        refine (sum_le_sum_of_subset_of_nonneg (f := fun n => Λ n / n * ‖Yn E a n‖ ^ 2) (fun n hn => by
          obtain ⟨⟨hn1, -⟩, ht, ht'⟩ := by simpa only [cellF, mem_filter, mem_Icc] using hn
          exact mem_Ico.2 ⟨Nat.ceil_le.2 ((hrpow_iff hn1 _).2 ht),
            Nat.lt_ceil.2 (lt_of_not_ge fun h => not_le.2 ht' ((hrpow_iff hn1 _).1 h))⟩) fun n _ _ =>
          mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)) (sq_nonneg _)).trans ?_
        refine le_trans (b := ∑ n ∈ C, ws n * ‖Yn E a n‖ ^ 2 + ∑ n ∈ S, Λ n / n * ‖Yn E a n‖ ^ 2) ?_ ?_
        · rw [sum_filter, ← sum_add_distrib]
          refine sum_le_sum fun n _ => ?_
          have hws0 : 0 ≤ ws n * ‖Yn E a n‖ ^ 2 := mul_nonneg (mul_nonneg (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)) (sq_nonneg _)) (sq_nonneg _)
          by_cases hpp : IsPrimePow n
          · by_cases hmin : (Nat.minFac n : ℝ) ≤ V
            · simp [hpp, hmin, hws0]
            · simp only [hpp, hmin, and_false, ite_false, add_zero]
              dsimp [ws]
              rw [show sieveNu V n = 1 by
                rw [sieveNu, sum_eq_single 1 (fun d hd hd1 => by
                  have : (Nat.minFac n : ℝ) ≤ d := by
                    exact_mod_cast Nat.minFac_le_of_dvd (by have := Nat.pos_of_mem_divisors hd; omega) (Nat.dvd_of_mem_divisors hd)
                  rw [grahamWeight, ite_eq_right (by linarith)])
                  (fun h => absurd (Nat.one_mem_divisors.2 hpp.ne_zero) h)]
                simp [grahamWeight, hVpos.le, (Real.log_pos hVpos).ne'], mul_one]
              gcongr; exact ArithmeticFunction.vonMangoldt_le_log
          · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp, hpp, hws0]
        · refine (add_le_add (b := ℓ * ∑ j, Real.exp (-2 * E.δ j * D.t k) * maink k * a j ^ 2 + (ℓ * e1 + Ok) * (∑ j, a j) ^ 2)
            (d := 2 * V * Real.log V / A * (∑ j, a j) ^ 2) ?_ ?_).trans_eq ?_
          · rw [show ∑ n ∈ C, ws n * ‖Yn E a n‖ ^ 2 = ∑ j, ∑ j', ∑ n ∈ C, ws n * Z j j' n by
              simp_rw [norm_Yn_sq, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm]
            have he1_0 : 0 ≤ e1 := by dsimp [e1]; positivity
            refine (sum_le_sum fun j _ => sum_le_sum fun j' _ => show ∑ n ∈ C, ws n * Z j j' n ≤
              (if j' = j then ℓ * (Real.exp (-2 * E.δ j * D.t k) * maink k * a j ^ 2) else 0) + a j * a j' * (ℓ * e1 + Ok) by
              split_ifs with h
              · subst h
                refine le_trans (b := Real.exp (-2 * E.δ j' * D.t k) * (ℓ * (maink k + e1)) * a j' ^ 2) ?_ (by
                  nlinarith only [mul_le_mul_of_nonneg_left
                    (Real.exp_le_one_iff.2 (by nlinarith only [hδ j', ht0k k hk', hD.ε'_pos] : -2 * E.δ j' * D.t k ≤ 0))
                    (mul_nonneg (mul_nonneg hℓ.le he1_0) (sq_nonneg (a j'))),
                    mul_nonneg (sq_nonneg (a j')) (show 0 ≤ Ok by positivity)])
                refine (sum_le_sum fun n hn => ?_ : _ ≤ ∑ n ∈ C, ws n * (a j' ^ 2 * Real.exp (-2 * E.δ j' * D.t k))).trans
                  (by
                    rw [← sum_mul]
                    refine (mul_le_mul_of_nonneg_right (c := ℓ * (maink k + e1)) ?_ (by positivity)).trans_eq (by ring)
                    refine (hdiagG V A B (hqV q (by omega) k hk) (Real.rpow_le_rpow_of_exponent_le hq1 (hlev_lt k hk').le)
                      (Real.rpow_le_rpow_of_exponent_le hq1 (hD.t_lt k hk').le)).trans ?_
                    simp only [V, A, B, Real.log_rpow hq0, maink, e1, ℓ]
                    exact (add_le_add le_rfl (div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (by nlinarith only [hℓ1, sq_nonneg (D.t (k + 1))] :
                        (D.t (k + 1) * Real.log Q) ^ 2 + 1 ≤ (D.t (k + 1) ^ 2 + 1) * Real.log Q ^ 2) hCB0)
                      (by positivity))).trans_eq (by field_simp [show Real.log Q ≠ 0 from hℓ.ne']))
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)) (sq_nonneg _))
                dsimp only [Z]; rw [mul_conj, ofReal_re, normSq_eq_norm_sq]
                refine (pow_le_pow_left₀ (norm_nonneg _) ((hy j' n).trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp (y := -E.δ j' * D.t k)).2
                  (by nlinarith only [hδ j', (hrpow_iff (hC1 n hn) _).1 (Nat.ceil_le.1 (mem_Ico.1 hn).1)])) (ha j'))) 2).trans_eq ?_
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
              · rw [zero_add]
                set δs := E.δ j + E.δ j'; set γd := E.γ j - E.γ j'; set ψ := E.χ j * (E.χ j')⁻¹
                rw [sum_congr rfl fun n hn => show ws n * Z j j' n = a j * a j' * ((sieveNu V n : ℂ) * ψ n * (Real.log n : ℂ) *
                    (n : ℂ) ^ (-(((1 + δs / ℓ : ℝ) : ℂ) + (γd : ℂ) * I))).re by
                  dsimp only [ws, Z]
                  rw [ycomp_mul_conj, show (1 + δs / ℓ : ℝ) = 1 - (-δs) / Real.log q by dsimp [ℓ, Q]; ring,
                    natCast_cpow_tn (hC1 n hn)]
                  simp only [mul_assoc, mul_left_comm (ψ n), re_ofReal_mul]; ring, ← mul_sum, ← re_sum]
                exact mul_le_mul_of_nonneg_left (((re_le_norm _).trans (hoffC q hq2 ψ
                  (fun h0 => Ne.symm h (hinj' (mul_inv_eq_one.1 h0))) (D.t k) (D.t (k + 1)) (δs / ℓ) γd
                  (ht0k k hk') (hD.t_lt k hk').le (ht_mono (by omega) le_rfl) (by have := hδ j; have := hδ j'; positivity)
                  ((div_le_one hℓ).2 (by
                    linarith [single_le_sum hD.Δ_nonneg (hΔ j), single_le_sum hD.Δ_nonneg (hΔ j'),
                      (le_max_left Kg _).trans hll, Real.log_le_sub_one_of_pos hℓ, abs_nonneg D.s₁]))
                  (by linarith [abs_sub (E.γ j) (E.γ j'), hγ j, hγ j']))).trans
                  (le_add_of_nonneg_left (mul_nonneg hℓ.le he1_0))) (mul_nonneg (ha j) (ha j'))).trans_eq ?_
            simp_rw [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul, ← mul_sum, ← sum_mul, ← sq, mul_comm _ (ℓ * e1 + Ok)]
          · refine (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (hy j n).trans
                  (mul_le_of_le_one_right (ha j) (Real.exp_le_one_iff.2 (by nlinarith only [hδ j, tn_nonneg q n hq2]))))) 2)
              (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))).trans ?_
            rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            clear hdiagG hoffC ht_mono ht0k hlev_pos hlev_lt hqE hqV hC1 hy hinj' hrpow_iff hδ hγ hΔ ha hT hTq
            rw [← sum_fiberwise_of_maps_to (g := Nat.minFac) (t := Icc 1 ⌊V⌋₊) fun n hn =>
                mem_Icc.2 ⟨Nat.minFac_pos n, Nat.le_floor (mem_filter.1 hn).2.2⟩]
            refine (sum_le_sum (g := fun _ => 2 * Real.log V / A) fun p hp => ?_).trans ?_
            · set Tp := S.filter (fun n => Nat.minFac n = p)
              rcases Tp.eq_empty_or_nonempty with h | ⟨n₀, hn₀⟩
              · rw [h, sum_empty]; have := Real.log_nonneg hVpos.le; positivity
              have hTp (n) (hn : n ∈ Tp) : IsPrimePow n ∧ Nat.minFac n = p ∧ A ≤ n := by
                simp only [Tp, S, C, mem_filter, mem_Ico] at hn; exact ⟨hn.1.2.1, hn.2, Nat.ceil_le.1 hn.1.1.1⟩
              have hpow (n) (hn : n ∈ Tp) : p ^ n.factorization p = n :=
                (hTp n hn).2.1 ▸ (hTp n hn).1.minFac_pow_factorization_eq
              have hcast (n) (hn : n ∈ Tp) : (n : ℝ) = (p : ℝ) ^ n.factorization p := by exact_mod_cast (hpow n hn).symm
              set F := Tp.image (fun n : ℕ => n.factorization p)
              have hFne : F.Nonempty := ⟨_, mem_image_of_mem _ hn₀⟩
              rw [sum_congr rfl fun n hn => by
                rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left (hTp n hn).1, (hTp n hn).2.1, hcast n hn,
                  div_eq_mul_one_div], ← mul_sum, ← sum_image (f := fun m => 1 / (p : ℝ) ^ m) fun n hn m hm h => by
                    rw [← hpow n hn, ← hpow m hm, h]]
              refine (mul_le_mul_of_nonneg_left (c := 2 / A) ?_ (Real.log_natCast_nonneg p)).trans
                (by rw [mul_div_assoc', mul_comm (Real.log p)]
                    have := Real.log_le_log (Nat.cast_pos.2 (mem_Icc.1 hp).1) ((Nat.cast_le.2 (mem_Icc.1 hp).2).trans (Nat.floor_le (by linarith)))
                    gcongr)
              have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
              have hr1 : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
                (by exact_mod_cast ((hTp n₀ hn₀).2.1 ▸ Nat.minFac_prime (hTp n₀ hn₀).1.ne_one).two_le)
              obtain ⟨n, hn, heq⟩ := mem_image.1 (F.min'_mem hFne)
              rw [sum_congr rfl fun _ _ => (one_div_pow ..).symm]
              refine (sum_le_sum_of_subset_of_nonneg (t := Ico (F.min' hFne) (F.max' hFne + 1))
                (fun m hm => mem_Ico.2 ⟨F.min'_le m hm, Nat.lt_succ_of_le (F.le_max' m hm)⟩)
                fun _ _ _ => pow_nonneg hr0 _).trans ((geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_)
              rw [one_div_pow, div_le_div_iff₀ (by linarith) (by linarith), one_div_mul_eq_div]
              exact ((div_le_one (pow_pos (Nat.cast_pos.2 (mem_Icc.1 hp).1) _)).2 (by rw [← heq, ← hcast n hn]; exact (hTp n hn).2.2)).trans (by linarith)
            · simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith))
                (by have := Real.log_nonneg hVpos.le; positivity)).trans_eq (by ring)
          · have herr_eq : ℓ * e1 + Ok + 2 * V * Real.log V / A = err q k * ℓ := by
              dsimp [V, A, e1, Ok, err, ℓ]; rw [Real.log_rpow hq0, neg_sub, Real.rpow_sub hq0]; dsimp [Q]
              field_simp [show Real.log q ≠ 0 from hℓ.ne']
            linear_combination (∑ j, a j) ^ 2 * herr_eq
      · simp_rw [mul_add, sum_add_distrib, mul_sum, ← mul_assoc]; rw [sum_comm, ← sum_mul]
        refine add_le_add (le_of_eq (sum_congr rfl fun j _ => by dsimp only [sD]; rw [sum_mul]))
          (mul_le_mul_of_nonneg_right (hqE q (by omega)).le (sq_nonneg _))

variable (hf2 : Condition2 D.f) (K₀ : ℕ) {η : ℝ} (hη : 0 < η)
include hf2 hη

public theorem graded_near_threshold :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ q₀ : ℕ, ∀ q : ℕ, [NeZero q] → q₀ ≤ q →
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.log q / 3 → SafeAnchor q D.s₁ (2 * T + 1) →
      ∀ (ι : Type) [Fintype ι] (E : Entries q ι),
        (∀ j, E.χ j ≠ 1) → (∀ j, |E.γ j| ≤ T) → (∀ j, E.δ j ∈ D.Δ) →
        ((∃ k < D.m, D.h k ≠ 0) → Function.Injective E.χ) →
        ∀ Sz : ι → Finset ℂ,
          (∀ j, ∀ ρ ∈ Sz j, DirichletCharacter.LFunction (E.χ j) ρ = 0 ∧
            ‖(1 + (E.γ j : ℂ) * I) - ρ‖ ≤ δ) →
          (∀ j, ∀ ρ : ℂ, DirichletCharacter.LFunction (E.χ j) ρ = 0 →
            ‖(1 + (E.γ j : ℂ) * I) - ρ‖ ≤ δ → ρ ∉ Sz j →
            (1 - ρ.re) * Real.log q < D.s - E.δ j → M ≤ |E.γ j - ρ.im| * Real.log q) →
          (∀ j, (∑ᶠ ρ ∈ {ρ : ℂ | DirichletCharacter.LFunction (E.χ j) ρ = 0 ∧
              ‖(1 + (E.γ j : ℂ) * I) - ρ‖ ≤ δ ∧ ρ ∉ Sz j ∧
              (1 - ρ.re) * Real.log q < D.s - E.δ j}, zmult (E.χ j) ρ) ≤ K₀) →
          ∀ Dn : ℝ, 0 < Dn → (∀ j, 0 < D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) →
            ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ Real.sqrt ((D.d₁ + η) / Dn) ∧
              ∑ j, (max 0 (keptBound D E Sz η j / Real.sqrt ((1 + η) * D.IB * Dn) - τ)) ^ 2 /
                  ((D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) / Dn) ≤
                1 - τ ^ 2 / ((D.d₁ + η) / Dn) := by
  obtain ⟨q₁, hq₁⟩ := graded_near_lemma hX31 hX32 hBur hGr D hD hη
  obtain ⟨M, hM, δ, hδ0, hδ1, q₂, hq₂⟩ := response_lemma hX32 hD.f_cond hf2 (|D.s| + ∑ δ ∈ D.Δ, |δ|) K₀ hη
  refine ⟨M, hM, δ, hδ0, hδ1, max q₁ q₂, fun q _ hq T hT0 hTl hsafe ι _ E hχ hγ hΔ hinj Sz hSz hsep hK Dn hDn hDj => ?_⟩
  have hIB := hD.IB_pos
  set N := Real.sqrt ((1 + η) * D.IB * Dn)
  let v (j : ι) := keptBound D E Sz η j / N
  let Dg (j : ι) := (D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) / Dn
  set d := (D.d₁ + η) / Dn
  have hd : 0 < d := div_pos (by unfold NearData.d₁; linarith [hD.g_cond2.nonneg 0 le_rfl]) hDn
  have hDg (j) : 0 < Dg j := div_pos (hDj j) hDn
  let b := d * ∑ i, max 0 (v i) / Dg i
  let f (t : ℝ) := d * (∑ i, max 0 (v i - t) / Dg i) - t
  have hb : 0 ≤ b := mul_nonneg hd.le (sum_nonneg fun i _ => div_nonneg (le_max_left _ _) (hDg i).le)
  obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc' hb (by dsimp [f]; fun_prop : Continuous f).continuousOn
    ⟨sub_nonpos.2 (by dsimp [b]; gcongr with i; exact (hDg i).le; linarith), by simpa [f, b] using hb⟩
  let a (i : ι) := max 0 (v i - τ) / Dg i
  have ha (i) : 0 ≤ a i := div_nonneg (le_max_left _ _) (hDg i).le
  have hτfix : τ = d * ∑ i, a i := by dsimp [f, a] at hfτ; linarith
  set R := ∑ i, Dg i * a i ^ 2 + d * (∑ i, a i) ^ 2
  have hres1 : R ≤ 1 := by
    suffices (max 0 (∑ j, a j * v j)) ^ 2 ≤ R by
      rw [show ∑ i, a i * v i = R by
        rw [sum_congr rfl fun i _ => show a i * v i = Dg i * a i ^ 2 + τ * a i by
          have := (hDg i).ne'; dsimp [a]; field_simp; rw [max_def]; split_ifs <;> ring,
          sum_add_distrib, ← mul_sum, hτfix]; dsimp [R]; ring,
        max_eq_right (add_nonneg (sum_nonneg fun i _ => mul_nonneg (hDg i).le (sq_nonneg _)) (mul_nonneg hd.le (sq_nonneg _)))] at this
      nlinarith
    dsimp only [v, Dg, d, R]; simp_rw [← mul_div_assoc, div_mul_eq_mul_div]
    rw [← sum_div, ← sum_div, ← add_div, ← zero_div N, max_div_div_right (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) hDn]
    exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (hq₂ q ((le_max_right _ _).trans hq) (E.χ j) (hχ j) (D.s - E.δ j) (E.γ j)
          ((abs_sub _ _).trans (by gcongr; exact single_le_sum (f := fun δ => |δ|) (fun _ _ => abs_nonneg _) (hΔ j)))
          (by linarith [hγ j, Real.log_natCast_nonneg q]) (Sz j) (hSz j) (hsep j) (hK j)) (ha j))) 2).trans
      (hq₁ q ((le_max_left _ _).trans hq) T hT0 hTl hsafe ι E hχ hγ hΔ hinj a ha)) hDn.le).trans_eq (by ring)
  have hcost : τ ^ 2 / d + ∑ i, max 0 (v i - τ) ^ 2 / Dg i = R := by
    rw [sum_congr rfl fun i _ => show max 0 (v i - τ) ^ 2 / Dg i = Dg i * a i ^ 2 by
      have := (hDg i).ne'; dsimp [a]; field_simp, hτfix]; dsimp [R]; field_simp; ring
  exact ⟨τ, hτ.1, Real.le_sqrt_of_sq_le ((div_le_one hd).1 (by
    linarith [sum_nonneg (s := univ) fun i _ => div_nonneg (sq_nonneg (max 0 (v i - τ))) (hDg i).le])),
    by dsimp only [v, Dg] at hcost; linarith⟩

public theorem single_zero_threshold :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ q₀ : ℕ, ∀ q : ℕ, [NeZero q] → q₀ ≤ q →
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.log q / 3 → SafeAnchor q D.s₁ (2 * T + 1) →
      ∀ (ι : Type) [Fintype ι] (E : Entries q ι),
        (∀ j, E.χ j ≠ 1) → (∀ j, |E.γ j| ≤ T) → (∀ j, E.δ j ∈ D.Δ) →
        ((∃ k < D.m, D.h k ≠ 0) → Function.Injective E.χ) →
        ∀ (ρ : ι → ℂ) (hi : ι → ℝ),
          (∀ j, DirichletCharacter.LFunction (E.χ j) (ρ j) = 0 ∧ (ρ j).im = E.γ j ∧
            ‖(1 + (E.γ j : ℂ) * I) - ρ j‖ ≤ δ ∧ (1 - (ρ j).re) * Real.log q ≤ hi j) →
          (∀ j, ∀ ρ' : ℂ, DirichletCharacter.LFunction (E.χ j) ρ' = 0 →
            ‖(1 + (E.γ j : ℂ) * I) - ρ'‖ ≤ δ → ρ' ≠ ρ j →
            (1 - ρ'.re) * Real.log q < D.s - E.δ j → M ≤ |E.γ j - ρ'.im| * Real.log q) →
          (∀ j, (∑ᶠ ρ' ∈ {ρ' : ℂ | DirichletCharacter.LFunction (E.χ j) ρ' = 0 ∧
              ‖(1 + (E.γ j : ℂ) * I) - ρ'‖ ≤ δ ∧ ρ' ≠ ρ j ∧
              (1 - ρ'.re) * Real.log q < D.s - E.δ j}, zmult (E.χ j) ρ') ≤ K₀) →
          ∀ Dn : ℝ, 0 < Dn → (∀ j, 0 < D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) →
            ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ Real.sqrt ((D.d₁ + η) / Dn) ∧
              ∑ j, (max 0 (((laplace D.f ((hi j - (D.s - E.δ j) : ℝ) : ℂ)).re - D.f 0 / 6 - η) /
                  Real.sqrt ((1 + η) * D.IB * Dn) - τ)) ^ 2 /
                  ((D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) / Dn) ≤
                1 - τ ^ 2 / ((D.d₁ + η) / Dn) := by
  obtain ⟨M, hM, δ, hδ0, hδ1, q₀, h⟩ := graded_near_threshold hX31 hX32 hBur hGr D hD hf2 K₀ hη
  refine ⟨M, hM, δ, hδ0, hδ1, q₀, fun q _ hq T hT0 hTl hsafe ι _ E hχ hγ hΔ hinj ρ hi hρ hsep hK Dn hDn hDj => ?_⟩
  obtain ⟨τ, hτ0, hτd, hT⟩ := h q hq T hT0 hTl hsafe ι E hχ hγ hΔ hinj (fun j => {ρ j})
    (fun j ρ' hρ' => by rw [mem_singleton] at hρ'; subst hρ'; exact ⟨(hρ j).1, (hρ j).2.2.1⟩)
    (fun j ρ' h1 h2 h3 h4 => hsep j ρ' h1 h2 (by simpa using h3) h4)
    (fun j => by simpa only [mem_singleton] using hK j) Dn hDn hDj
  refine ⟨τ, hτ0, hτd, le_trans (sum_le_sum fun j _ => ?_) hT⟩
  have := keptBound_single D hD hf2 E (fun j => {ρ j}) η j (hχ j) rfl (hρ j).1 (hρ j).2.1 (hρ j).2.2.2
  have := Real.sqrt_nonneg ((1 + η) * D.IB * Dn); have := hDj j; gcongr

public theorem builder_threshold {Iu Du : ℝ} (hIu : D.IB ≤ Iu) (hDu : 0 < Du) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ q₀ : ℕ, ∀ q : ℕ, [NeZero q] → q₀ ≤ q →
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.log q / 3 → SafeAnchor q D.s₁ (2 * T + 1) →
      ∀ (ι : Type) [Fintype ι] (E : Entries q ι),
        (∀ j, E.χ j ≠ 1) → (∀ j, |E.γ j| ≤ T) → (∀ j, E.δ j ∈ D.Δ) →
        ((∃ k < D.m, D.h k ≠ 0) → Function.Injective E.χ) →
        ∀ Sz : ι → Finset ℂ,
          (∀ j, ∀ ρ ∈ Sz j, DirichletCharacter.LFunction (E.χ j) ρ = 0 ∧
            ‖(1 + (E.γ j : ℂ) * I) - ρ‖ ≤ δ) →
          (∀ j, ∀ ρ : ℂ, DirichletCharacter.LFunction (E.χ j) ρ = 0 →
            ‖(1 + (E.γ j : ℂ) * I) - ρ‖ ≤ δ → ρ ∉ Sz j →
            (1 - ρ.re) * Real.log q < D.s - E.δ j → M ≤ |E.γ j - ρ.im| * Real.log q) →
          (∀ j, (∑ᶠ ρ ∈ {ρ : ℂ | DirichletCharacter.LFunction (E.χ j) ρ = 0 ∧
              ‖(1 + (E.γ j : ℂ) * I) - ρ‖ ≤ δ ∧ ρ ∉ Sz j ∧
              (1 - ρ.re) * Real.log q < D.s - E.δ j}, zmult (E.χ j) ρ) ≤ K₀) →
          ∀ r De : ι → ℝ, (∀ j, r j ≤ keptBound D E Sz 0 j ∨ r j ≤ 0) →
            (∀ j, 0 < D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) →
            (∀ j, D.Dδ (E.δ j) - D.d₁ + pairExcess D E j ≤ De j) →
            ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ Real.sqrt ((1 + η) * (D.d₁ / Du + η)) ∧
              ∑ j, (max 0 (r j / Real.sqrt (Iu * Du) - η - τ)) ^ 2 / ((1 + η) * De j / Du) ≤
                1 - τ ^ 2 / ((1 + η) * (D.d₁ / Du + η)) := by
  have hIB := hD.IB_pos
  set N := Real.sqrt (D.IB * Du); have hNpos : 0 < N := Real.sqrt_pos.2 (by positivity)
  set η' := η * min 1 (min N Du)
  have hη'pos : 0 < η' := mul_pos hη (lt_min one_pos (lt_min hNpos hDu))
  have hη'η : η' ≤ η := by nlinarith [min_le_left 1 (min N Du)]
  obtain ⟨M, hM, δ, hδ0, hδ1, q₀, h⟩ := graded_near_threshold hX31 hX32 hBur hGr D hD hf2 K₀ hη'pos
  refine ⟨M, hM, δ, hδ0, hδ1, q₀, fun q _ hq T hT0 hTl hsafe ι _ E hχ hγ hΔ hinj Sz hSz hsep hK r De hr hDj hDe => ?_⟩
  have hDnpos : 0 < Du / (1 + η') := div_pos hDu (by linarith)
  obtain ⟨τ, hτ0, hτd, hT⟩ := h q hq T hT0 hTl hsafe ι E hχ hγ hΔ hinj Sz hSz hsep hK (Du / (1 + η')) hDnpos hDj
  have hd₁ : 0 ≤ D.d₁ := by unfold NearData.d₁; linarith [hD.g_cond2.nonneg 0 le_rfl]
  rw [show Real.sqrt ((1 + η') * D.IB * (Du / (1 + η'))) = N by dsimp [N]; congr 1; field_simp] at hT
  have hdd : (D.d₁ + η') / (Du / (1 + η')) ≤ (1 + η) * (D.d₁ / Du + η) := by
    rw [div_div_eq_mul_div, div_le_iff₀ hDu, mul_assoc, add_mul (D.d₁ / Du), div_mul_cancel₀ _ hDu.ne']
    nlinarith [mul_le_mul_of_nonneg_left ((min_le_right 1 (min N Du)).trans (min_le_right _ _)) hη.le]
  refine ⟨τ, hτ0, hτd.trans (Real.sqrt_le_sqrt hdd), le_trans (sum_le_sum fun j _ => ?_)
    (hT.trans (by linarith [div_le_div_of_nonneg_left (sq_nonneg τ) (div_pos (by linarith) hDnpos) hdd]))⟩
  by_cases hr0 : r j ≤ 0
  · rw [max_eq_left (by linarith [div_nonpos_of_nonpos_of_nonneg hr0 (Real.sqrt_nonneg (Iu * Du))])]; simp
    have := hDj j; positivity
  · have hDj' : 0 < (D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) / (Du / (1 + η')) := div_pos (hDj j) hDnpos
    have hDD : (D.Dδ (E.δ j) - D.d₁ + pairExcess D E j) / (Du / (1 + η')) ≤ (1 + η) * De j / Du := by
      rw [div_div_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith [hDe j, hDj j]) hDu.le
    gcongr
    rw [show keptBound D E Sz η' j = keptBound D E Sz 0 j - η' by unfold keptBound; ring, sub_div]
    linarith [div_le_div_of_nonneg_left (lt_of_not_ge hr0).le hNpos (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hIu hDu.le)),
      (div_le_iff₀ hNpos).2 (mul_le_mul_of_nonneg_left ((min_le_right 1 (min N Du)).trans (min_le_left _ _)) hη.le),
      div_le_div_of_nonneg_right ((hr j).resolve_right hr0) hNpos.le]

end Threshold

end GradedNear
