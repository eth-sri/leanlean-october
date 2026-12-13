module

public import GradedNear.Basic
public import GradedNear.BurgessReduction

/-!
# One cell of the sieve part

Use the global summability of `Λ(n)/n` off the primes. On primes in a cell
the Selberg weight is exactly one. Apply `abel` with Graham's estimate at
small real tilt for the diagonal, and Burgess on progressions off the diagonal.
-/

noncomputable section
open Finset Filter MeasureTheory Real Classical
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime)
open scoped ArithmeticFunction.vonMangoldt
namespace GradedNear

/-!
## Abel summation on a sieve cell

One estimate handles both the Graham and the Burgess terms. As `z → 0` we need
the leading constant **one**, so we bound `|1 - (1+z) log x|` by `(1 + |z|) log x`
for `log x ≥ 1`. Truncating the coefficients below `A` makes the contribution
at `A` cancel even if this endpoint is integral.
-/

def W (z : ℂ) (x : ℝ) := ((log x / x : ℝ) : ℂ) * Complex.exp (-z * log x)

lemma abel {A B K : ℝ} (hA : 0 < A) (ha : 1 ≤ log A) (hab : A ≤ B)
    {z : ℂ} (hz : 0 ≤ z.re) (c : ℕ → ℂ)
    (hs : ∀ x ∈ Set.Icc A B, ‖∑ n ∈ Icc ⌈A⌉₊ ⌊x⌋₊, c n‖ * (1 + ‖z‖) ≤ K * x) :
    ‖∑ n ∈ Icc ⌈A⌉₊ ⌊B⌋₊, W z n * c n‖ ≤
      exp (-z.re * log A) * K * (log B + (log B ^ 2 - log A ^ 2) / 2) := by
  let I := Set.Icc A B
  have hp x (hx : x ∈ I) := hA.trans_le hx.1
  have hl x (hx : x ∈ I) := ha.trans (log_le_log hA hx.1)
  have hn x (hx : x ∈ I) : ‖Complex.exp (-z * log x)‖ ≤ exp (-z.re * log A) := by
    simp [Complex.norm_exp]
    gcongr; exact hx.1
  have hd x (hx : x ∈ I) : HasDerivAt (W z)
      (((1 - log x : ℝ) - z * log x) * Complex.exp (-z * log x) / x ^ 2) x := by
    have h := (hp x hx).ne'
    have d := hasDerivAt_log h
    convert ((d.div (hasDerivAt_id' _) h).ofReal_comp.mul
      (d.ofReal_comp.const_mul (-z)).cexp) using 1
    · rfl
    simp [Pi.div_apply]
    field [Complex.ofReal_ne_zero.mpr h]
  have hi : IntegrableOn (deriv (W z)) I := by
    apply ContinuousOn.integrableOn_Icc
    rw [continuousOn_congr (fun x hx => (hd x hx).deriv)]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := simp [(hp x hx).ne'])
  have e := sum_mul_eq_sub_sub_integral_mul (fun n => if ⌈A⌉₊ ≤ n then c n else 0)
    hA.le hab (fun x h => (hd x h).differentiableAt) hi
  erw [← Ico_succ_succ_eq_Ioc, sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.floor_mono hab)),
    sub_right_comm] at e
  have cut n : (Icc 0 n).filter (⌈A⌉₊ ≤ ·) = Icc ⌈A⌉₊ n := by ext; simp [and_comm]
  simp only [Nat.range_succ_eq_Icc_zero, mul_ite_zero, ← sum_filter, cut] at e
  have start n (hn : n ∈ Icc ⌈A⌉₊ ⌊A⌋₊) : W z n = W z A := by
    simp [Nat.le_floor_iff hA.le] at hn; grind
  simp (disch := assumption) only [start, ← mul_sum, sub_left_inj] at e
  rw [e, mul_add]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · have hB := Set.right_mem_Icc.mpr hab
    have hb := hp B hB
    have := hl B hB
    rw [W, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity)]
    grw [hn B hB, le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg z)), hs B hB]
    field_simp; rfl
  · have hc : ContinuousOn (fun x => log x / x) I := by
      fun_prop (disch := intro x hx; positivity [hp x hx])
    rw [sub_div, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => log x ^ 2 / 2)
      ?_ (hc.intervalIntegrable_of_Icc (μ := volume) hab), intervalIntegral.integral_of_le hab,
      ← integral_const_mul]
    swap
    · rw [Set.uIcc_of_le hab]
      intro x hx
      convert ((hasDerivAt_log (hp x hx).ne').pow 2).div_const 2 using 1; ring
    simp only [← integral_Icc_eq_integral_Ioc]
    apply norm_integral_le_of_norm_le (hc.integrableOn_Icc.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h := hp x hx
    have h1 := hl x hx
    rw [(hd x hx).deriv, norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg h.le, norm_mul]
    grw [norm_sub_le, hn x hx]
    simp [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (by positivity : 0 ≤ log x), -Complex.ofReal_sub]
    grw [sub_le_self _ zero_le_one, ← one_add_mul]
    field_simp
    simpa [mul_comm] using hs x hx

/-! ## Cancellation and the Selberg square

Open `ν_V` and apply Burgess on multiples of `l = lcm(d,e)`. Since
`x/l ≥ q^(t-2δ)` is above the Burgess threshold by a fixed power of `q`,
we can take out a uniform power saving and sum just the reciprocals of the
lcm's. They are bounded by a **cube of a harmonic sum**, by injecting
`(d,e)` into triples with product `l`.
-/

/-- The Selberg majorant `ν_V(n) = (Σ_{d ∣ n} ψ_d)²` with the weights of `grahamWeight`. -/
abbrev sieveNu (V : ℝ) (n : ℕ) := (∑ d ∈ n.divisors, grahamWeight V d) ^ 2

local grind_pattern Nat.div_le_self => n / k

/-- Reduce an estimate for `ν_V χ` to estimates on individual progressions. -/
lemma open_sieve {V R : ℝ} (hV : 1 ≤ V) (hR : 0 ≤ R)
    {q a b : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ∀ l : ℕ, 0 < l → l ≤ V ^ 2 →
      ‖∑ n ∈ (Ioc a b).filter (l ∣ ·), χ n‖ ≤ R * (l : ℝ)⁻¹) :
    ‖∑ n ∈ Ioc a b, sieveNu V n * χ n‖ ≤ R * (1 + log V) ^ 3 := by
  have hv := zero_lt_one.trans_le hV
  let U := Icc 1 ⌊V⌋₊
  have bounds {d : ℕ} (hd : d ∈ U) : 1 ≤ (d : ℝ) ∧ (d : ℝ) ≤ V := by
    simpa [U, Nat.le_floor_iff hv.le] using hd
  have hw d (hd : d ∈ U) : ‖(grahamWeight V d : ℂ)‖ ≤ 1 := by
    obtain ⟨hd1, hdV⟩ := bounds hd
    simp [grahamWeight, hdV, ← Int.cast_abs]
    grw [ArithmeticFunction.abs_moebius_le_one, Int.cast_one, one_mul]
    refine div_le_one_of_le₀ ?_ (abs_nonneg _)
    rw [abs_of_nonneg (log_nonneg ((one_le_div (by positivity)).mpr hdV))]
    exact (log_le_log (by positivity) (div_le_self hv.le hd1)).trans (le_abs_self _)
  have eq n (hn : n ∈ Ioc a b) :
      ∑ d ∈ n.divisors, grahamWeight V d = ∑ d ∈ U with d ∣ n, grahamWeight V d := by
    symm
    refine sum_subset (by grind) fun d hd => ?_
    simp [U, Nat.le_floor_iff hv.le, grahamWeight]
    grind [Nat.pos_of_mem_divisors]
  simp (disch := assumption) only [sieveNu,eq,sq,sum_mul_sum,← sum_product',← filter_product]
  simp [sum_filter, sum_mul, ← Nat.lcm_dvd_iff, apply_ite Complex.ofReal, ite_mul]
  rw [sum_comm]
  have := harmonic_pos (Nat.floor_pos.mpr hV).ne'
  grw [norm_sum_le, ← harmonic_floor_le_one_add_log V hV]
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [pow_succ', sq, sum_mul_sum, ← sum_product', sum_mul_sum, ← sum_product', mul_sum]
  let F (p : ℕ × ℕ) := (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  refine sum_le_sum_of_injOn F ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · grind [Set.InjOn, Nat.mul_div_cancel', Nat.gcd_dvd_left, Nat.gcd_dvd_right]
  · rw [image_subset_iff]
    simp [F,Nat.one_le_iff_ne_zero]
    grind [Nat.gcd_le_left, Nat.gcd_le_right, Nat.gcd_eq_zero_iff]
  · rintro ⟨d,e⟩ hp
    rw [mem_product] at hp
    have d0 := (mem_Icc.mp hp.1).1
    have e0 := (mem_Icc.mp hp.2).1
    rw [← sum_filter, ← mul_sum]
    refine (norm_mul_le_of_le (norm_mul_le_of_le (hw d hp.1) (hw e hp.2))
      (h _ (Nat.lcm_pos d0 e0) ?_)).trans_eq ?_
    · rw [sq]
      grw [Nat.lcm_le_mul d0 e0, Nat.cast_mul, (bounds hp.1).2, (bounds hp.2).2]
    simp only [F, one_mul, ← mul_inv, ← Nat.cast_mul]
    rw [← mul_assoc (d.gcd e), Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), Nat.lcm_eq_mul_div,
      Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..)]

/-! ## Applying Abel summation to diagonal and off-diagonal entries -/

def pp (n : ℕ) := (if n.Prime then 0 else Λ n) / n

lemma pp_nonneg (n : ℕ) : 0 ≤ pp n := by
  unfold pp; positivity

lemma pp_sum : Summable pp := by
  unfold pp; simpa [vonMangoldt.residueClass, Set.indicator, Subsingleton.elim (_ : ZMod 1) 0]
    using vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)

def major (V : ℝ) (n : ℕ) := log n / n * sieveNu V n + pp n

lemma major_ge {V : ℝ} (hv : 1 < V) {n : ℕ} (hn : V < n) :
    Λ n / n ≤ major V n := by
  by_cases p : n.Prime
  · simp [major, sieveNu, pp, p, vonMangoldt_apply_prime, p.divisors, p.ne_one.symm,
      grahamWeight, hv.le, not_le.mpr hn, (log_pos hv).ne']
  · simp [major, pp, p, sieveNu]; positivity

variable {t u δ ε : ℝ}

lemma cell_entries (hG : GrahamEstimate) (hB : BurgessBound)
    (hδ : 0 < δ) (ht : 1/3 < t - 2*δ) (hu : t ≤ u) (hε : 0 < ε) {d : ℝ} (hd0 : 0 ≤ d) :
    ∀ᶠ q in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, ∀ γ, |γ| ≤ log q →
    (χ = 1 → γ = 0) →
    (∑ n ∈ Icc ⌈q ^ᵣ t⌉₊ ⌊q ^ᵣ u⌋₊,
        major (q ^ᵣ δ) n * wave χ d γ n).re / log q ≤
      (if χ = 1 then exp (-d*t) * ((u^2-t^2)/2/δ) else 0) + ε := by
  obtain ⟨C,V₀,hG⟩ := hG
  -- Polynomial Burgess saving to pay for the six logs.
  let σ := (t - 2*δ - 1/3)/6
  have he : 0 < σ := by unfold σ; linarith
  obtain ⟨B,hB⟩ := hB σ he
  have hlim := ((isLittleO_log_rpow_rpow_atTop (↑(6:ℕ)) he).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (|B| * (1+δ)^3)
  simp at hlim
  let F (k : ℝ → ℝ) (r : ℝ) := exp (-d*t) * k r * (u*r + (u^2-t^2)/2) + (∑' n, pp n) * r
  -- Estimate both continuous errors in 1/log q at once.
  have he (k : ℝ → ℝ) (h : Continuous k) :=
    (((show Continuous (F k) by fun_prop).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp log_limit)).eventually_le_const (lt_add_of_pos_right _ hε)
  filter_upwards [eventually_ge_atTop 2, log_limit.eventually_ge_atTop 1,
    log_limit.eventually_ge_atTop d,
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop V₀,
    (log_limit.const_mul_atTop (show 0 < t by linarith)).eventually_ge_atTop 1,
    hlim.eventually_le_const zero_lt_one,
    he (fun r => (1/δ + C/δ^2*r) * (1+d*r)) (by fun_prop),
    he (fun r => 3*r) (by fun_prop)]
    with q hq hL hdL hv ha hlim hd ho _ χ γ hγ hγ0
  have hq1 : (1:ℝ) < q := Nat.one_lt_cast.mpr hq
  have hq0 := zero_lt_one.trans hq1
  have hℓ := log_q_pos hq
  let V := q ^ᵣ δ
  have hA := rpow_pos_of_pos hq0 t
  let z := tilt q d γ
  have hz : z.re = d/log q := by simp [z,tilt,-Complex.ofReal_div]
  have hn : ‖z‖ ≤ d/log q + |γ| := (norm_add_le ..).trans_eq (by
    simp [-Complex.ofReal_div, abs_of_nonneg hd0, abs_of_pos hℓ])
  let K := if χ = 1 then (1/log V + C/log V^2) * (1+d/log q) else 3/log q^2
  have h := abel (K := K) (z := z) hA (by rwa [log_rpow hq0])
    (rpow_le_rpow_of_exponent_le hq1.le hu) (by rw [hz]; positivity)
    (fun n => sieveNu V n * χ n) (by
      intro x hx
      unfold K; split_ifs with hχ
      · simp [hγ0 hχ] at hn
        have hV := rpow_le_rpow_of_exponent_le hq1.le (show δ ≤ t by linarith)
        have h := (le_abs_self _).trans (hG V x hv (hV.trans hx.1))
        grw [hn, norm_sum_le_of_le _ (n := sieveNu V) ?_,
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (α := ℕ) (Nat.ceil_pos.mpr hA) le_rfl)
            (fun _ _ _ => sq_nonneg _), sub_le_iff_le_add.mp h]
        · ring_nf; rfl
        · intro n _
          rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _)]
          grw [χ.norm_le_one, mul_one]
      · have hx0 := hA.trans_le hx.1
        rw [← Ioc_pred_left_eq_Icc_of_not_isMin (not_isMin_of_lt (Nat.ceil_pos.mpr hA))]
        grw [show 1 + ‖z‖ ≤ 3*log q by linarith [(div_le_one hℓ).mpr hdL],
          open_sieve (one_le_rpow hq1.le hδ.le) (R := |B| * q ^ᵣ (-σ) * x) (by positivity) χ ?_]
        · rw [log_rpow hq0, rpow_neg hq0.le]
          grw [show 1+δ*log q ≤ (1+δ)*log q by linarith]
          field_simp at hlim ⊢
          exact hlim
        · intro l hl hlV
          have hy : q ^ᵣ (t - 2*δ) ≤ x/l := by
            rw [rpow_sub hq0, mul_comm (2 : ℝ), rpow_mul hq0.le, rpow_two]
            gcongr; exact hx.1
          refine (burgess_multiples hχ (fun N H _ => hB q χ hχ N H) (by positivity) hl
            (x := x/l) ?_).trans ?_
          · grw [Nat.sub_le, Nat.cast_div_le, Nat.floor_le hx0.le]
          · rw [show 1/9 + σ = -σ + (t - 2*δ)*(1/3) by unfold σ; ring,
              rpow_add hq0, rpow_mul hq0.le, ← mul_assoc, mul_assoc]
            grw [hy]
            rw [← rpow_add (by positivity : 0 < x/l), show (1:ℝ)/3 + 2/3 = 1 by norm_num, rpow_one]
            ring_nf; rfl)
  rw [hz,log_rpow hq0,log_rpow hq0,show -(d/log q) * (t*log q) = -d*t by field_simp] at h
  simp only [W,z, mul_assoc, mul_comm (Complex.exp _) _] at h
  simp only [major, Complex.ofReal_add, Complex.ofReal_mul, add_mul, sum_add_distrib,
    Complex.add_re, add_div, wave, mul_assoc]
  grw [Complex.re_le_norm, h, Complex.re_le_norm, norm_sum_le_of_le _ (n := pp) ?_,
    pp_sum.sum_le_tsum _ (fun _ _ => pp_nonneg _)]
  · simp [Function.comp,F,K,V,log_rpow hq0, inv_mul_eq_div] at hd ho ⊢
    split_ifs
    · convert hd using 1 <;> field_simp
    · rw [zero_add]; convert ho using 1; field_simp
  · intro n _
    rw [norm_mul, Complex.norm_of_nonneg (pp_nonneg _)]
    apply mul_le_of_le_one_right (pp_nonneg _)
    grw [norm_mul, χ.norm_le_one, one_mul]
    simp [Complex.norm_exp, -Complex.natCast_log, tilt, -Complex.ofReal_div]
    positivity

open scoped NearData

/-- Sum the cell estimates. The character family has to be injective only
when a cell has nonzero weight. -/
public lemma sieve_part_bound (hG : GrahamEstimate) (hB : BurgessBound)
    (D : NearData) (hD : D.Valid) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], OnEntries D q ι E,
      ∀ a : ι → ℝ, (∀ j, 0 ≤ a j) → ∀ N,
        (∑ n ∈ Icc 1 N, Λ n / n * D.sieveH (tn q n) * ‖Yn E a n‖^2) / log q ≤
          ∑ j, sieveDiag D (E.δ j) * a j^2 + ε * (∑ j, a j)^2 := by
  have hl (k) (hk : k < D.m) : 0 < D.level k := by
    have h := (strictMonoOn_Iic_of_lt_succ hD.t_lt).monotoneOn (Nat.zero_le _) hk.le (Nat.zero_le k)
    unfold NearData.level; linarith [hD.t_zero]
  have ht k : 1/3 < D.t k - 2 * D.level k := by unfold NearData.level; linarith [hD.ε'_pos]
  obtain ⟨r,hr,herr⟩ := exists_pos_mul_lt hε (∑ k ∈ range D.m, D.h k)
  have entries := (Finset.eventually_all (range D.m)).mpr fun k hk =>
    (Finset.eventually_all D.Δ).mpr fun d hd => (Finset.eventually_all D.Δ).mpr fun e he =>
      cell_entries hG hB (hl k (mem_range.mp hk)) (ht k) (hD.t_lt k (mem_range.mp hk)).le hr
        (add_nonneg (hD.Δ_nonneg _ hd) (hD.Δ_nonneg _ he))
  filter_upwards [eventually_ge_atTop 2, entries] with q hq hqE _ T _ hT _ ι _ E _ hγ hΔ hinj a ha N
  have hL := log_q_pos hq
  have hq1 : (1:ℝ) < q := Nat.one_lt_cast.mpr hq
  grw [← herr.le]
  simp_rw [NearData.sieveH, mul_sum, sum_mul]
  rw [sum_comm, sum_div, sum_comm (s := univ), ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  by_cases h : D.h k = 0
  · simp [h]
  have hk' := mem_range.mp hk
  have hh := hD.h_nonneg k hk'
  let V := q ^ᵣ D.level k
  let S := Icc ⌈q ^ᵣ D.t k⌉₊ ⌊q ^ᵣ D.t (k+1)⌋₊
  have inj := hinj ⟨k,hk',h⟩
  have HE := energy_bound E a ha S (major V) _ r
    (by simp [mul_inv_eq_one, inj.eq_iff]; grind) fun j l =>
      hqE k hk _ (hΔ j) _ (hΔ l) (E.χ j * (E.χ l)⁻¹) (E.γ j - E.γ l)
        (by grind)
        (by simp [mul_inv_eq_one, inj.eq_iff]; grind)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left HE hh).trans_eq ?_)
  · simp_rw [mul_ite_zero, ite_mul, zero_mul, ← sum_filter]
    rw [← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right ?_ hL.le
    have incl : (Icc 1 N).filter (fun n => D.t k ≤ tn q n ∧ tn q n < D.t (k+1)) ⊆ S := by
      intro n hn
      rw [mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity)]
      have he := tn_iff hq (mem_Icc.mp (mem_filter.mp hn).1).1
      grind
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl ?_)
    · refine sum_le_sum fun n hn => ?_
      have hVn : V < n := (rpow_lt_rpow_of_exponent_lt hq1 (by linarith [hl k hk', ht k])).trans_le
        (Nat.ceil_le.mp (mem_Icc.mp (incl hn)).1)
      rw [← mul_assoc, mul_comm _ (D.h k)]
      gcongr; exact major_ge (one_lt_rpow hq1 (hl k hk')) hVn
    · intro n hn _
      unfold major sieveNu; positivity [pp_nonneg n]
  · simp only [mul_inv_eq_one, inj.eq_iff]
    simp +contextual [mul_add, mul_sum, mul_assoc, eq_comm]
    exact sum_congr rfl fun _ _ => by ring_nf

end GradedNear
