module

public import Erdos408.TwoSided.Endpoint.Tuple.Split
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The tuple part at high times, for a general coefficient

S13–S18 of `blueprint/two_sided_correlation.md` §§6.3–6.6 (PD §§6.5–6.6) for the tuple sum
`𝒰_tup(w) = ψ₁(w/Y) w^{iσ} V⁻¹ ∑_{p_s p_l u = w} c(u)` with any small primes `p_s`, any
spare primes `p_l ∈ (A, B]`, `x^ε ≤ A`, `B ≤ x^{1-ε}`, and any coefficient `|c| ≤ L^{C_U}`.

* `twistedPoly_eq_sum_boxTerm`: the twisted polynomial is `∑_m c_χ(h, αβ) J_m(t)` over the
  boxes, classes and characters `m` (E6).
* `integral_boxTerm_le`: the mean square of one `J_m` is
  `≤ L^{K₁} (E₁ L^{K₁} + E₂ K_A L^{-A_t})`: separation, then the energy of the average with
  the box bounds `E₁` (S15–S18) for `|ξ| ≤ L^{C_sep}` and `E₂` (trivial) beyond.
* `tupleBound_le`: after Cauchy–Schwarz over the `≤ 64 L^{3C_m + 3}` indices, the choice of
  `A_s`, `A'` and `A_t`.

The assembly `exists_integral_tupleSum_high_le` is in `Tuple/General.lean`.
-/

@[expose] public section

namespace Erdos408.TwoSided.TupleHigh

open Filter Finset MeasureTheory

/-- Triple sums of a product condition are sums over the filtered sets. -/
theorem sum_ite_and_three (s sp U) (A B C) [DecidablePred A]
    [DecidablePred B] [DecidablePred C] (f : ℕ → ℕ → ℕ → ℂ) :
    ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U, (if A ps ∧ B pl ∧ C u then f ps pl u else 0) =
      ∑ ps ∈ s.filter A, ∑ pl ∈ sp.filter B, ∑ u ∈ U.filter C, f ps pl u := by
  rw [sum_filter]
  refine sum_congr rfl fun ps _ => ?_
  by_cases hA : A ps
  · rw [ite_eq_left hA, sum_filter]
    refine sum_congr rfl fun pl _ => ?_
    by_cases hB : B pl
    · rw [ite_eq_left hB, sum_filter]
      grind
    · rw [ite_eq_right hB]
      exact sum_eq_zero fun u _ => ite_eq_right fun h => hB h.2.1
  · rw [ite_eq_right hA]
    exact sum_eq_zero fun pl _ => sum_eq_zero fun u _ => ite_eq_right fun h => hA h.1

/-- The term `J_m(t) = (YV)⁻¹ ∑_{(p_s, p_l, u) ∈ m} χ(p_l) ψ₁(p_s p_l u/Y) c_u
(p_s p_l u)^{i(t + σ)}` of one box, pair of classes and character `m`. -/
noncomputable def boxTerm (Y V) (s sp : Finset ℕ) {k } (cf : ℕ → ℂ) (ψ₁ : ℝ → ℂ)
    (σ) (m : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × DirichletCharacter ℂ k) (t)  :=
  ((Y * V)⁻¹ : ℝ) *
    ∑ ps ∈ s.filter (fun p => boxIndex p = m.1.1.1 ∧ p % k = m.2.1.1),
      ∑ pl ∈ sp.filter (fun p => boxIndex p = m.1.1.2),
        ∑ u ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = m.1.2 ∧ u % k = m.2.1.2),
          m.2.2 pl * (ψ₁ ((ps * pl * u : ℕ) / Y) *
            (cf u * (ps * pl * u : ℕ) ^ ((t + σ : ℝ) * Complex.I)))

section
variable {Y V : ℝ}

/-- `J_m` is continuous when the sets avoid `0`. -/
theorem continuous_boxTerm {s sp : Finset ℕ} (hs : ∀ p ∈ s, 0 < p)
    (hsp : ∀ p ∈ sp, 0 < p) {k : ℕ} (cf : ℕ → ℂ) (ψ₁) (σ)
    (m : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × DirichletCharacter ℂ k) :
    Continuous (boxTerm Y V s sp cf ψ₁ σ m) := by
  unfold boxTerm
  refine continuous_const.mul (continuous_finsetSum _ fun ps hps => continuous_finsetSum _
    fun pl hpl => continuous_finsetSum _ fun u hu => continuous_const.mul
      (continuous_const.mul (continuous_const.mul ?_)))
  simp_rw [OneSided.natCast_cpow_mul_I (show ps * pl * u ≠ 0 by
      have h₁ := hs ps (mem_filter.1 hps).1
      have h₂ := hsp pl (mem_filter.1 hpl).1
      have h₃ : 1 < u := (mem_Ioc.1 (mem_filter.1 hu).1).1
      positivity)]
  fun_prop

/-- **E6 (boxes, classes and characters).** For `p_s p_l < Y`, spare primes coprime to `k`
and all variables in the boxes below `N₀`: the twisted polynomial of the tuple sum is
`∑_m c_χ(h, αβ) J_m(t)`. -/
theorem twistedPoly_eq_sum_boxTerm (hY : 0 < Y) (s sp)
    (hs : ∀ p ∈ s, 0 < p) (hsp : ∀ p ∈ sp, 0 < p)
    (hsmall : ∀ ps ∈ s, ∀ pl ∈ sp, (ps * pl : ℕ) < Y) (ψ₁)
    (hψ : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (cf) (σ : ℝ) {k } (hk : 1 ≤ k) (h : ℤ)
    {N₀ } (hN₀s : ∀ p ∈ s, boxIndex p < N₀) (hN₀sp : ∀ p ∈ sp, boxIndex p < N₀)
    (hN₀U : ∀ u ∈ Ioc 1 ⌊2 * Y⌋₊, boxIndex u < N₀) (hcop : ∀ p ∈ sp, Nat.Coprime p k)
    (t) :
    twistedPoly Y (fun w => ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * ((V⁻¹ : ℝ) : ℂ) *
        ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl)) h k t =
      ∑ m ∈ boxSet N₀ k, Erdos821.P5Marked.cchi k h m.2.2 (m.2.1.1 * m.2.1.2) *
        boxTerm Y V s sp cf ψ₁ σ m t := by
  set F : ℕ → ℂ := fun w => w ^ (σ * Complex.I) *
    Complex.exp (2 * Real.pi * Complex.I * (h * w / k)) * w ^ (t * Complex.I)
  rw [show twistedPoly Y (fun w => ψ₁ _ * w ^ (σ * Complex.I) * V⁻¹ * ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf _) h k t = (Y * V)⁻¹ * ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ₁ _ * F w * ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf _ by
      rw [twistedPoly, mul_sum, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      push_cast
      ring, show ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ₁ (w / Y) * F w * ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl) = ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ Ioc 1 ⌊2 * Y⌋₊, ψ₁ ((ps * pl * u : ℕ) / Y) * F (ps * pl * u) * cf u by
          have h₁ : ∀ w : ℕ, ψ₁ (w / Y) * F w *
              ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl) =
              ∑ ps ∈ s, ∑ pl ∈ sp, if ps ∣ w ∧ pl ∣ w / ps then
                ψ₁ ((ps * pl * (w / ps / pl) : ℕ) / Y) * F (ps * pl * (w / ps / pl)) *
                  cf (w / ps / pl) else 0 := by
            intro w
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun ps _ => ?_
            split_ifs with hps
            · rw [mul_sum, sum_filter]
              refine sum_congr rfl fun pl _ => ?_
              by_cases hpl : pl ∣ w / ps
              · rw [ite_eq_left hpl, ite_eq_left ⟨hps, hpl⟩]
                have hw : ps * pl * (w / ps / pl) = w := by
                  rw [mul_assoc, Nat.mul_div_cancel' hpl, Nat.mul_div_cancel' hps]
                rw [hw]
              grind
            · exact (sum_eq_zero fun pl _ => ite_eq_right fun h => hps h.1).symm
          simp_rw [h₁]
          rw [sum_comm]
          refine sum_congr rfl fun ps hps => ?_
          rw [sum_comm]
          refine sum_congr rfl fun pl hpl => ?_
          rw [sum_filter_dvd_eq (hs ps hps) (hsp pl hpl) (hsmall ps hps pl hpl)
            (fun _ u => ψ₁ ((ps * pl * u : ℕ) / Y) * F _ * cf u), sum_filter]
          refine sum_congr rfl fun u _ => ?_
          split_ifs with hu
          · rfl
          · -- outside `[⌈Y⌉, ⌊2Y⌋]` the cutoff vanishes
            have hψ0 : ψ₁ ((ps * pl * u : ℕ) / Y) = 0 := by
              by_contra h
              obtain ⟨h₁, h₂⟩ := hψ _ h
              apply hu
              rw [mem_Icc]
              constructor
              · exact Nat.ceil_le.2 (by rwa [le_div_iff₀ hY, one_mul] at h₁)
              · exact Nat.le_floor (by rwa [div_le_iff₀ hY] at h₂)
            grind]
  -- the phase by boxes, classes and characters
  rw [sum_congr rfl fun ps hps => sum_congr rfl fun pl hpl => sum_congr rfl fun u hu =>
    (show ∀ ps ∈ s, ∀ pl ∈ sp, ∀ u ∈ Ioc 1 ⌊2 * Y⌋₊, ψ₁ ((ps * pl * u : ℕ) / Y) * F (ps * pl * u) * cf u = ψ₁ ((ps * pl * u : ℕ) / Y) * (cf u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I)) * ∑ m ∈ boxSet N₀ k, if InBox m ps pl u then Erdos821.P5Marked.cchi k h m.2.2 (m.2.1.1 * m.2.1.2) * m.2.2 pl else 0 by
        intro ps hps pl hpl u hu
        rw [← phase_eq_sum_boxSet hk h (hN₀s ps hps) (hN₀sp pl hpl) (hN₀U u hu) (hcop pl hpl)]
        have hn : ((ps * pl * u : ℕ) : ℂ) ≠ 0 := by
          have h₃ : 1 < u := by grind
          have : ps * pl * u ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (hs ps hps).ne'
            (hsp pl hpl).ne') (by omega)
          exact_mod_cast this
        simp only [F, Erdos821.Blueprint.Analytic.e]
        rw [show (t + σ : ℝ) * Complex.I = σ * Complex.I + t * Complex.I by
          push_cast; ring, Complex.cpow_add _ _ hn]
        push_cast
        ring_nf) ps hps pl hpl u hu, tripleSum_eq_sum_boxSet, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [boxTerm, ← sum_ite_and_three]
  unfold InBox
  ring

end

/-- The growth facts of the tuple part at `x`, with `x^ε = exp(c L / T²⁰)`. -/
structure TupleFacts (c Cm x : ℝ) : Prop where
  box : BoxScales Cm x
  m47 : 8 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤
    Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20)
  m22 : 8 * Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤
    Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20)
  m36 : 2 * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
    Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20)
  mCm : 2 * Real.log x ^ Cm ≤ Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20)
  big : 28 ≤ Real.log x

/-- The growth facts hold eventually. -/
theorem eventually_tupleFacts {c } (hc : 0 < c) (Cm) :
    ∀ᶠ x : ℝ in atTop, TupleFacts c Cm x := by
  filter_upwards [eventually_boxScales Cm,
    eventually_mul_exp_rpow_le_margin (by norm_num : (0 : ℝ) ≤ 0.47) (by norm_num) hc 8,
    eventually_mul_exp_div_le_margin hc 8,
    eventually_mul_exp_rpow_le_margin (by norm_num : (0 : ℝ) ≤ 0.36) (by norm_num) hc 2,
    eventually_mul_rpow_mul_exp_le_exp (le_refl 0) (by norm_num : (0 : ℝ) < 0.5) Cm 2,
    eventually_mul_exp_rpow_le_margin (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num) hc 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 28]
    with x hbox h47 h22 h36 hk₁ hk₂ hL
  refine ⟨hbox, h47, h22, h36, ?_, hL⟩
  rw [Real.rpow_zero] at hk₁
  have : 2 * Real.log x ^ Cm ≤ 2 * Real.log x ^ Cm * Real.exp 1 :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))
  linarith

/-- `|G| ≤ (#s_P (PV)⁻¹) (P/Y) (#s_N ∑_u |c_u|)`. -/
theorem norm_boxPoly_le {Y P V : ℝ} (hY : 0 < Y) (hP : 0 < P) (hV : 0 < V)
    {sP spN uR : Finset ℕ} (hsP : ∀ n ∈ sP, 0 < n) (hspN : ∀ n ∈ spN, 0 < n)
    (huR : ∀ n ∈ uR, 0 < n) {k : ℕ} (χ : DirichletCharacter ℂ k) (c) (τ) :
    ‖boxPoly Y P V sP spN uR χ c τ‖ ≤
      #sP * (P * V)⁻¹ * (P / Y * (#spN * ∑ u ∈ uR, ‖c u‖)) := by
  rw [boxPoly, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have h₁ : ‖∑ p ∈ sP, (P * V)⁻¹ * (p : ℂ) ^ (τ * Complex.I)‖ ≤
      #sP * (P * V)⁻¹ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [norm_mul, Erdos408.OneSided.norm_natCast_cpow_ofReal_mul_I (hsP p hp), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    simp
  have h₂ : ‖∑ p ∈ spN, χ p * p ^ (τ * Complex.I)‖ ≤ #spN := by
    refine (norm_sum_le _ _).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun p hp => ?_
    rw [norm_mul, Erdos408.OneSided.norm_natCast_cpow_ofReal_mul_I (hspN p hp), mul_one, Nat.cast_one]
    exact DirichletCharacter.norm_le_one χ _
  have h₃ : ‖∑ u ∈ uR, c u * u ^ (τ * Complex.I)‖ ≤ ∑ u ∈ uR, ‖c u‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u hu => ?_))
    rw [norm_mul, Erdos408.OneSided.norm_natCast_cpow_ofReal_mul_I (huR u hu), mul_one]
  gcongr

/-- `⌊2^l⌋ = 2^l` and `⌊2 · 2^l⌋ = 2^{l+1}`. -/
theorem floor_two_pow (l) :
    ⌊(2 : ℝ) ^ l⌋₊ = 2 ^ l ∧ ⌊2 * (2 : ℝ) ^ l⌋₊ = 2 ^ (l + 1) := by
  constructor
  · exact_mod_cast Nat.floor_natCast (2 ^ l)
  · rw [pow_succ, mul_comm]
    exact_mod_cast Nat.floor_natCast (2 ^ l * 2)

/-- **The data of a relevant box.** If some `(p_s, p_l, u)` of the box
`(2^i, 2^{i+1}] × (2^j, 2^{j+1}] × (2^l, 2^{l+1}]` has `p_s p_l u ∈ [Y, 2Y]`, the scales
`P = 2^i`, `N = 2^j`, `R = 2^l` satisfy `BoxData`, with `(lo, hi] = (max(N, A), min(2N, B)]`. -/
theorem boxData_of_mem {x c Cm CU vlo } (hc : 0 < c) (hf : TupleFacts c Cm x)
    {s : Finset ℕ} {V A B Y } {cf : ℕ → ℂ} {k : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      p ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hV : vlo ≤ V) (hA : Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) ≤ A)
    (hB : B ≤ x * Real.exp (-(c * Real.log x / Real.log (Real.log x) ^ 20)))
    (hcf : ∀ u : ℕ, 1 ≤ u → u ≤ x ^ 2 → ‖cf u‖ ≤ Real.log x ^ CU)
    (hY₁ : x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y)
    (hY₂ : Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)))
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Real.log x ^ Cm) {i j l α β ps pl u }
    (hps : ps ∈ s.filter (fun p => boxIndex p = i ∧ p % k = α))
    (hpl : pl ∈ ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p).filter
      (fun p => boxIndex p = j))
    (hu : u ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β))
    (hn₁ : Y ≤ (ps * pl * u : ℕ)) (hn₂ : (ps * pl * u : ℕ) ≤ 2 * Y) :
    BoxData x Cm CU vlo Y (2 ^ i) (2 ^ j) (2 ^ l) V (max (2 ^ j) A) (min (2 * 2 ^ j) B)
      (s.filter (fun p => boxIndex p = i ∧ p % k = α))
      ((Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β)) k cf := by
  have hL : 28 ≤ Real.log x := hf.big
  have hx0 : 0 < x := by linarith [hf.box.2.1]
  set e := Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) with he
  have he0 : 0 < e := Real.exp_pos _
  have hBx : B ≤ x / e := by
    rw [div_eq_mul_inv, he, ← Real.exp_neg]
    exact hB
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  -- the variables in their boxes
  obtain ⟨hps₁, hps₂⟩ := mem_filter.1 hps
  obtain ⟨hpsP, hpsl, hpsu⟩ := hs ps hps₁
  obtain ⟨hpsi₁, hpsi₂⟩ := (boxIndex_eq_iff hpsP.two_le).1 hps₂.1
  obtain ⟨hpl₁, hpl₂⟩ := mem_filter.1 hpl
  obtain ⟨hplB, hplP, hplA⟩ := mem_filter.1 hpl₁
  obtain ⟨hplj₁, hplj₂⟩ := (boxIndex_eq_iff hplP.two_le).1 hpl₂
  obtain ⟨hu₁, hu₂⟩ := mem_filter.1 hu
  have hu2 : 2 ≤ u := by grind
  obtain ⟨hul₁, hul₂⟩ := (boxIndex_eq_iff hu2).1 hu₂.1
  have hBpl : (pl : ℝ) ≤ B := (Nat.le_floor_iff (by
    by_contra h
    push Not at h
    rw [Nat.floor_of_nonpos h.le] at hplB
    grind)).1 (mem_Iic.1 hplB)
  -- real versions
  have rps₁ : (2 : ℝ) ^ i < ps := by exact_mod_cast hpsi₁
  have rps₂ : (ps : ℝ) ≤ 2 * 2 ^ i := by rw [pow_succ] at hpsi₂; exact_mod_cast by omega
  have rpl₁ : (2 : ℝ) ^ j < pl := by exact_mod_cast hplj₁
  have rpl₂ : (pl : ℝ) ≤ 2 * 2 ^ j := by rw [pow_succ] at hplj₂; exact_mod_cast by omega
  have ru₁ : (2 : ℝ) ^ l < u := by exact_mod_cast hul₁
  have ru₂ : (u : ℝ) ≤ 2 * 2 ^ l := by rw [pow_succ] at hul₂; exact_mod_cast by omega
  have hn : ((ps * pl * u : ℕ) : ℝ) = ps * pl * u := by push_cast; ring
  rw [hn] at hn₁ hn₂
  have hP0 : (0 : ℝ) < 2 ^ i := by positivity
  have hN0 : (0 : ℝ) < 2 ^ j := by positivity
  have hR0 : (0 : ℝ) < 2 ^ l := by positivity
  have h27 : 1 ≤ Real.exp (Real.log x ^ (0.27 : ℝ)) := Real.one_le_exp (by positivity)
  have hP1 : (1 : ℝ) ≤ 2 * 2 ^ i := by
    grind
  -- `PNR < p_s p_l u ≤ 2Y` and `Y ≤ 8PNR`
  have hPNR : (2 : ℝ) ^ i * 2 ^ j * 2 ^ l ≤ 2 * Y := by
    have : (2 : ℝ) ^ i * 2 ^ j * 2 ^ l ≤ ps * pl * u := by gcongr
    linarith
  have hY8 : Y ≤ 8 * (2 ^ i * 2 ^ j * 2 ^ l) := by
    have : (ps : ℝ) * pl * u ≤ 2 * 2 ^ i * (2 * 2 ^ j) * (2 * 2 ^ l) := by gcongr
    linarith
  -- `N ≥ e/2`
  have hNe : e / 2 ≤ 2 ^ j := by linarith
  have hYx : Y ≤ x ^ 2 / 16 := by
    have h := hf.box.2.2.2.1
    have : x * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x * (x / 16) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    nlinarith
  refine ⟨hY₁, hY₂, by linarith, by linarith, ?_, ?_, le_max_left _ _, min_le_left _ _, ?_, ?_,
    hPNR, hV, hk₁, hk₂, ?_, ?_, ?_⟩
  · -- `N ≥ exp(L/T²²)`
    linarith [hf.m22]
  · -- `N ≤ x`
    have : x / e ≤ x := div_le_self hx0.le (by rw [he]; exact Real.one_le_exp (by positivity))
    linarith
  · -- `R ≥ e/8 ≥ exp(L/T²²)`: `x e^{L^{0.38}} ≤ Y ≤ 8 P N R ≤ 8 e^{L^{0.36}} (x/e) R`
    have hPe : (2 : ℝ) ^ i ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) := by linarith
    have hNx : (2 : ℝ) ^ j ≤ x / e := by linarith
    have h3638 : Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Real.exp (Real.log x ^ (0.38 : ℝ)) :=
      Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h₁ : x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
        8 * (Real.exp (Real.log x ^ (0.36 : ℝ)) * (x / e) * 2 ^ l) := by
      calc x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ x * Real.exp (Real.log x ^ (0.38 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3638 hx0.le
        _ ≤ 8 * (2 ^ i * 2 ^ j * 2 ^ l) := hY₁.trans hY8
        _ ≤ 8 * (Real.exp (Real.log x ^ (0.36 : ℝ)) * (x / e) * 2 ^ l) := by gcongr
    have h₂ : e ≤ 8 * 2 ^ l := by
      have hpos : 0 < x * Real.exp (Real.log x ^ (0.36 : ℝ)) := by positivity
      have : x * Real.exp (Real.log x ^ (0.36 : ℝ)) * e ≤
          x * Real.exp (Real.log x ^ (0.36 : ℝ)) * (8 * 2 ^ l) := by
        have := mul_le_mul_of_nonneg_right h₁ he0.le
        field_simp at this ⊢
        linarith
      exact le_of_mul_le_mul_left this hpos
    linarith [hf.m22]
  · -- `R ≤ x`: `P N R ≤ 2Y`, `P ≥ 1/2`, `N ≥ e/2`, `Y ≤ x e^{L^{0.47}}`, `8 e^{L^{0.47}} ≤ e`
    have h₁ : (2 : ℝ) ^ l * (e / 4) ≤ 2 * Y := by
      calc (2 : ℝ) ^ l * (e / 4) = 1 / 2 * (e / 2) * 2 ^ l := by ring
        _ ≤ 2 ^ i * 2 ^ j * 2 ^ l := by
            gcongr
            linarith
        _ ≤ 2 * Y := hPNR
    have h₂ : 2 * Y ≤ 2 * x * Real.exp (Real.log x ^ (0.47 : ℝ)) := by linarith
    have h₃ : 8 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ e := hf.m47
    have h₄ : (2 : ℝ) ^ l * e ≤ 8 * x * Real.exp (Real.log x ^ (0.47 : ℝ)) := by linarith
    have h₅ : 8 * x * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x * e := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) he0
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_filter.1 hp
    have hpP := (hs p hp₁).1
    obtain ⟨h₁, h₂⟩ := (boxIndex_eq_iff hpP.two_le).1 hp₂.1
    refine ⟨hpP, by exact_mod_cast h₁, ?_⟩
    rw [pow_succ] at h₂
    exact_mod_cast (by omega : p ≤ 2 * 2 ^ i)
  · intro v hv
    obtain ⟨hv₁, hv₂⟩ := mem_filter.1 hv
    have hv2 : 2 ≤ v := by grind
    obtain ⟨h₁, h₂⟩ := (boxIndex_eq_iff hv2).1 hv₂.1
    grind [floor_two_pow]
  · intro v hv
    obtain ⟨hv₁, -⟩ := mem_filter.1 hv
    obtain ⟨hv₁, hv₂⟩ := mem_Ioc.1 hv₁
    refine hcf v hv₁.le ?_
    have : (v : ℝ) ≤ 2 * Y := (Nat.cast_le.2 hv₂).trans (Nat.floor_le (by linarith))
    grind

/-- The conclusion of `eventually_integral_boxPoly_le_of_twist` at `x`. -/
def BoxTwistBound (x Cm CU vlo As : ℝ)  :=
  ∀ (Y P N R V lo hi : ℝ) (sP uR : Finset ℕ) (k : ℕ) (χ : DirichletCharacter ℂ k)
    (c : ℕ → ℂ), BoxData x Cm CU vlo Y P N R V lo hi sP uR k c →
    ∀ A' E κ' : ℝ, PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
    ∀ τ₁ τ₂ : ℝ, τ₁ ≤ τ₂ →
      (∀ τ ∈ Set.Icc τ₁ τ₂, Real.log x ^ E ≤ |τ| ∧
        |τ| + 2 ≤ 2 * (x * Real.log x ^ (Cm + 2))) →
      ∫ τ in τ₁..τ₂, ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ‖ ^ 2 ≤
        Real.log x ^ (-(2 * As)) * Real.log x ^ (2 * CU + 5) +
          (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
            (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4))

/-- `BoxTwistBound` holds eventually (`eventually_integral_boxPoly_le_of_twist`). -/
theorem eventually_boxTwistBound (Cm CU vlo As) (hvlo : 0 < vlo) (hCm : 0 ≤ Cm)
    (hAs : 0 < As) : ∀ᶠ x : ℝ in atTop, BoxTwistBound x Cm CU vlo As :=
  by
      obtain ⟨KJ, -, hS⟩ := exists_card_exceptional_le (As + 1) (by linarith)
      filter_upwards [hS, eventually_sum_sup_normSq_le Cm CU hCm,
        show ∀ᶠ x : ℝ in atTop, Real.exp (KJ * (Real.log x ^ (0.36 : ℝ) + Real.log x ^ (0.73 : ℝ) * Real.log (Real.log x))) * Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤ 1 by
            filter_upwards [Real.tendsto_log_atTop.eventually
                (TypeII.eventually_mul_log_rpow_le (2 * |KJ|) 1 _ (by norm_num : (0 : ℝ) < 0.22)),
              Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with x h₁ hL
            set L := Real.log x
            have hL1 : 1 ≤ L := le_trans (Real.one_le_exp (by norm_num)) hL
            have hT1 : 1 ≤ Real.log L := by
              rw [← Real.log_exp 1]
              gcongr
            rw [Real.rpow_one] at h₁
            have h36 : L ^ (0.36 : ℝ) ≤ L ^ (0.73 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
            have h73 : 0 ≤ L ^ (0.73 : ℝ) := by positivity
            have hsum : L ^ (0.36 : ℝ) + L ^ (0.73 : ℝ) * Real.log L ≤ 2 * L ^ (0.73 : ℝ) * Real.log L := by
              nlinarith
            have hK : KJ * (L ^ (0.36 : ℝ) + L ^ (0.73 : ℝ) * Real.log L) ≤ L ^ (0.95 : ℝ) := by
              calc _
                  ≤ _ :=
                    mul_le_mul_of_nonneg_right (le_abs_self KJ) (by positivity)
                _ ≤ _ :=
                    mul_le_mul_of_nonneg_left hsum (abs_nonneg KJ)
                _ = L ^ (0.73 : ℝ) * (2 * |KJ| * Real.log L) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left h₁ h73
                _ = _ := by
                    rw [← Real.rpow_add (by linarith)]
                    norm_num
            rw [← Real.exp_add, ← Real.exp_zero]
            exact Real.exp_le_exp.2 (by linarith), eventually_boxScales Cm,
        Real.tendsto_log_atTop.eventually_ge_atTop (1 / min 1 vlo)] with x hS hE8 hJ hs hLm
      intro Y P N R V lo hi sP uR k χ c hd A' E κ' hAP1 hAP2 τ₁ τ₂ h₁₂ hrange
      classical
      obtain ⟨hT₀1, -, hT₀x, hYx, -⟩ := boxScales_of hCm hd hs
      have hL : 160 ≤ Real.log x := hs.1
      have hL0 : 0 < Real.log x := by linarith
      have hx0 : 0 < x := by nlinarith
      have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hd.hP₁
      have hV0 : 0 < V := lt_of_lt_of_le hvlo hd.hV
      have hrange' : ∀ τ ∈ Set.Icc τ₁ τ₂, Real.log x ^ E ≤ |τ| ∧ |τ| ≤ x ^ 3 := by grind
      have hlen : τ₂ - τ₁ ≤ 4 * (x * Real.log x ^ (Cm + 2)) := by
        have h₁ := (hrange τ₁ ⟨le_rfl, h₁₂⟩).2
        have h₂ := (hrange τ₂ ⟨h₁₂, le_rfl⟩).2
        have := le_abs_self τ₂
        have := neg_abs_le τ₁
        linarith
      set Ps : ℝ → ℂ := fun τ => ∑ p ∈ sP, ((P * V)⁻¹ : ℝ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)
        with hPs
      have hint : IntegrableOn (fun τ =>
          ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ‖ ^ 2) (Set.Ioc τ₁ τ₂) :=
        ((continuous_boxPoly (fun p hp => (hd.hsP p hp).1.pos) (fun p hp => (mem_filter.1 hp).2.pos)
          (fun u hu => by have := hd.huR hu; grind) χ c).norm.pow
            2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hPsm : Measurable fun τ => ‖Ps τ‖ := by fun_prop
      rw [intervalIntegral.integral_of_le h₁₂, ← integral_inter_add_sdiff
        (measurableSet_le hPsm measurable_const) hint (t := {t | ‖Ps t‖ ≤ Real.log x ^ (-As)})]
      refine add_le_add ?_ ?_
      · -- the ordinary times: E7
        have h := setIntegral_ordinary_le sP (fun _ => (((P * V)⁻¹ : ℝ) : ℂ)) (⌊hi⌋₊ * ⌊2 * R⌋₊)
          (boxCoeff Y P ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c) h₁₂
          (θ := Real.log x ^ (-As))
        simp only [← boxPoly_eq hd χ] at h
        refine h.trans ?_
        rw [rpow_neg_sq hL0.le]
        exact mul_le_mul_of_nonneg_left (boxMeanValue_le' hCm hd hs χ h₁₂ hlen) (by positivity)
      · -- the exceptional set `𝒥` of S16, with `coeff = min(1, v₋)/V`
        set m := min 1 vlo with hm
        have hm0 : 0 < m := lt_min one_pos hvlo
        have hmV : m ≤ V := (min_le_right _ _).trans hd.hV
        have hmL : 1 ≤ m * Real.log x := by
          rw [div_le_iff₀ hm0] at hLm
          linarith
        set Tmax := 2 * (x * Real.log x ^ (Cm + 2)) - 2 with hTmax
        have hY₁ : x ^ (1 / 2 : ℝ) ≤ Y := by
          have : x ^ (1 / 2 : ℝ) ≤ x := Real.rpow_le_self_of_one_le (by linarith [hs.2.1])
            (by norm_num)
          have : x ≤ x * Real.exp (Real.log x ^ (0.38 : ℝ)) :=
            le_mul_of_one_le_right hx0.le (Real.one_le_exp (by positivity))
          linarith [hd.hY₁]
        have hTY : Tmax ≤ Y := by
          have h4 := (boxScales_of hCm hd hs).2.1
          have hP1 : 1 ≤ P := one_le_of_exp_div_two_le (by linarith) hd.hP₁
          have : x * Real.log x ^ (Cm + 2) ≤ x * Real.log x ^ (Cm + 2) * P :=
            le_mul_of_one_le_right (by linarith) hP1
          linarith
        have hcardJ := hS Y P Tmax sP (fun _ => ((m / V : ℝ) : ℂ)) hY₁ hYx (by linarith) hTY
          hd.hP₁ hd.hP₂ (fun p hp => ⟨(hd.hsP p hp).1, (hd.hsP p hp).2.1.le, (hd.hsP p hp).2.2⟩)
          (fun p _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact (div_le_one hV0).2 hmV)
        set 𝒥 := (Icc (-⌈Tmax⌉ - 1) ⌈Tmax⌉).filter fun j : ℤ =>
          ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ Tmax ∧
            Real.log x ^ (-(As + 1)) <
              ‖(P : ℂ)⁻¹ * ∑ p ∈ sP, ((m / V : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖
          with h𝒥
        have h𝒥card : (#𝒥 : ℝ) * Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_right hcardJ (Real.exp_pos _).le) hJ
        obtain ⟨s, hs₁, hs₂⟩ := hE8 κ' hAP2 R (fun u => if u ∈ uR then c u else 0) 𝒥 hd.hR₁
          hd.hR₂ (fun u => by
            by_cases hu : u ∈ uR
            · simp only [hu, ite_true]
              exact hd.hc u hu
            · simp only [hu, ite_false, norm_zero]
              positivity) h𝒥card (by
                  intro j hj
                  have h := (mem_Icc.1 (mem_filter.1 hj).1)
                  have hc₁ : ⌈Tmax⌉ < Tmax + 1 := Int.ceil_lt_add_one Tmax
                  have h₁ : (-⌈Tmax⌉ - 1 : ℤ) ≤ j := by exact_mod_cast h.1
                  have h₂ : (j : ℝ) ≤ ⌈Tmax⌉ := by exact_mod_cast h.2
                  push_cast at h₁
                  rw [abs_le]
                  grind)
        refine integral_exceptional_le hvlo hd hx0 (by linarith) χ hAP1 hrange' 𝒥 ?_ s
          (fun j hj t ht => by rw [← (show ∀ t : ℝ, ∑ u ∈ Ioc ⌊R⌋₊ ⌊2 * R⌋₊, (if u ∈ uR then c u else 0) * u ^ ((t : ℂ) * Complex.I) = ∑ u ∈ uR, c u * u ^ ((t : ℂ) * Complex.I) by
              intro t
              simp only [ite_mul, zero_mul]
              rw [sum_ite_mem, inter_eq_right.2 hd.huR]) t]; exact hs₁ j hj t ht) hs₂
        intro t ht htθ
        obtain ⟨-, htT⟩ := hrange t (Set.Ioc_subset_Icc_self ht)
        have htT' : |t| ≤ Tmax := by linarith
        rw [h𝒥, mem_filter]
        refine ⟨by
            rw [mem_Icc]
            have h₁ := (abs_le.1 htT').1
            constructor
            · have h₃ : - ⌈Tmax⌉ ≤ t := by linarith [Int.le_ceil Tmax]
              have h₄ : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
              have : (-⌈Tmax⌉ - 1 : ℝ) < ⌊t⌋ + 1 := by push_cast; linarith
              have : -⌈Tmax⌉ - 1 < ⌊t⌋ + 1 := by exact_mod_cast this
              omega
            · exact (Int.floor_le_floor ((abs_le.1 htT').2)).trans (Int.floor_le_ceil Tmax), t, Int.floor_le t, (Int.lt_floor_add_one t).le, htT',
          ?_⟩
        rw [show (P : ℂ)⁻¹ * ∑ p ∈ sP, ((m / V : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I) = (m : ℂ) * ∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I) by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun p _ => ?_
            push_cast
            field_simp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hm0.le]
        rw [show Real.log x ^ (-(As + 1)) = Real.log x ^ (-As) / Real.log x by rw [neg_add, Real.rpow_add hL0, Real.rpow_neg_one, div_eq_mul_inv], div_lt_iff₀ hL0]
        have hθ0 : 0 < Real.log x ^ (-As) := by positivity
        nlinarith

/-- `|Y^{is}| = 1` for `Y > 0`. -/
theorem norm_ofReal_cpow_mul_I {Y : ℝ} (hY : 0 < Y) (s : ℝ) :
    ‖(Y : ℂ) ^ ((s : ℂ) * Complex.I)‖ = 1 := by
  rw [ofReal_cpow_mul_I hY, Complex.norm_exp_ofReal_mul_I]

/-- **The energy of a separated term.** If `J(t) = ∫ a(ξ) Y^{-2πiξ} G(t + σ + 2πξ) dξ` with
`G` continuous and bounded, the mean squares of `G` over the shifted intervals are `≤ E₁` for
`|ξ| ≤ L^{C_sep}` and `≤ E₂` always, `∫ |a| ≤ L^K` and the tail of `a` is `≤ K_A L^{-A_t}`,
then `∫ |J|² ≤ L^K (E₁ L^K + E₂ K_A L^{-A_t})`. -/
theorem integral_sq_le_of_separated {L K KA At Cf E₁ E₂ Mb Y σ t₁ t₂ : ℝ} {a }
    (hai : Integrable a) (ha₁ : ∫ ξ, ‖a ξ‖ ≤ L ^ K)
    (hat : ∫ ξ in {ξ : ℝ | L ^ Cf < |ξ|}, ‖a ξ‖ ≤ KA * L ^ (-At)) {G }
    (hGc : Continuous G) (hMb : ∀ τ, ‖G τ‖ ≤ Mb) (hY : 0 < Y) {J : ℝ → ℂ}
    (hJ : ∀ t, J t = ∫ ξ, a ξ * (Y : ℂ) ^ ((-(2 * Real.pi * ξ) : ℝ) * Complex.I) *
      G (t + σ + 2 * Real.pi * ξ)) (h₁₂ : t₁ ≤ t₂) (hE₁0 : 0 ≤ E₁) (hE₂0 : 0 ≤ E₂)
    (hE₁ : ∀ ξ, |ξ| ≤ L ^ Cf →
      ∫ τ in t₁ + (σ + 2 * Real.pi * ξ)..t₂ + (σ + 2 * Real.pi * ξ), ‖G τ‖ ^ 2 ≤ E₁)
    (hE₂ : ∀ ξ,
      ∫ τ in t₁ + (σ + 2 * Real.pi * ξ)..t₂ + (σ + 2 * Real.pi * ξ), ‖G τ‖ ^ 2 ≤ E₂) :
    ∫ t in t₁..t₂, ‖J t‖ ^ 2 ≤ L ^ K * (E₁ * L ^ K + E₂ * (KA * L ^ (-At))) := by
  have hen := integral_sq_le_of_le_integral_split (c := 1) (M := Mb) (R := L ^ Cf)
    (h := fun ξ τ => ‖G _‖) h₁₂ hai.norm (fun ξ => norm_nonneg _)
    (show Continuous (Function.uncurry fun ξ τ => ‖G (τ + (σ + 2 * Real.pi * ξ))‖) by fun_prop) (fun _ _ => norm_nonneg _) (fun ξ τ => hMb _) hE₁0 (E₂ := E₂)
    (fun ξ hξ => by
      rw [intervalIntegral.integral_comp_add_right (fun τ => ‖G τ‖ ^ 2)]
      grind)
    (fun ξ => by
      rw [intervalIntegral.integral_comp_add_right (fun τ => ‖G τ‖ ^ 2)]
      exact hE₂ ξ)
    (F := fun t => ‖J t‖) (fun _ => norm_nonneg _) (fun t => by
      rw [hJ, one_mul]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (Filter.Eventually.of_forall fun ξ => ?_)))
      dsimp only
      rw [norm_mul, norm_mul, norm_ofReal_cpow_mul_I hY, mul_one, add_assoc])
  refine hen.trans ?_
  rw [one_pow, one_mul]
  gcongr
  exact (show 0 ≤ ∫ ξ, ‖a ξ‖ by positivity).trans ha₁

/-- **The mean square of one term.** For a relevant box, separation and the energy of the
average, with the bound `E₁` (S15–S18) on `|ξ| ≤ L^{C_sep}` and the trivial bound `E₂`
beyond; for an irrelevant one `J_m = 0`. -/
theorem integral_boxTerm_le {x c Cm Cf CU vlo As K KA At : ℝ} (hc : 0 < c) (hvlo : 0 < vlo)
    (hCm : 0 ≤ Cm) (hf : TupleFacts c Cm x) (hB2 : BoxTwistBound x Cm CU vlo As)
    {A' E κ' } (hAP1 : PrimeTwistBound x A' E Cm κ') (hAP2 : IntegerKernelBound x Cm κ')
    {ψ₁ : ℝ → ℂ} {a : ℝ → ℂ} (hai : Integrable a) (ha₁ : ∫ ξ, ‖a ξ‖ ≤ Real.log x ^ K)
    (harep : ∀ y, 0 < y →
      ψ₁ y = ∫ ξ, a ξ * (y : ℂ) ^ ((2 * Real.pi * ξ : ℝ) * Complex.I))
    (hat : ∫ ξ in {ξ : ℝ | Real.log x ^ Cf < |ξ|}, ‖a ξ‖ ≤ KA * Real.log x ^ (-At))
    {s : Finset ℕ} {V A B : ℝ} {cf : ℕ → ℂ} {Y σ : ℝ} {k : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hV : vlo ≤ V) (hA : Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) ≤ A)
    (hB : B ≤ x * Real.exp (-(c * Real.log x / Real.log (Real.log x) ^ 20)))
    (hcf : ∀ u : ℕ, 1 ≤ u → u ≤ x ^ 2 → ‖cf u‖ ≤ Real.log x ^ CU)
    (hψs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2)
    (hY₁ : x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y)
    (hY₂ : Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)))
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Real.log x ^ Cm) {t₁ t₂ : ℝ} (h₁₂ : t₁ ≤ t₂)
    (hlen : t₂ - t₁ ≤ 4 * (x * Real.log x ^ (Cm + 2)))
    (hrange : ∀ t ∈ Set.Icc t₁ t₂, ∀ ξ, |ξ| ≤ Real.log x ^ Cf →
      Real.log x ^ E ≤ |t + (σ + 2 * Real.pi * ξ)| ∧
        |t + (σ + 2 * Real.pi * ξ)| + 2 ≤ 2 * (x * Real.log x ^ (Cm + 2)))
    (m : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × DirichletCharacter ℂ k) :
    ∫ t in t₁..t₂, ‖boxTerm Y V s ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p) cf ψ₁ σ m t‖
        ^ 2 ≤
      Real.log x ^ K * ((Real.log x ^ (-(2 * As)) * Real.log x ^ (2 * CU + 5) +
          (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
            (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4))) * Real.log x ^ K +
        (2 / vlo) ^ 2 * Real.log x ^ (2 * CU + 5) * (KA * Real.log x ^ (-At))) := by
  obtain ⟨⟨⟨i, j⟩, l⟩, ⟨⟨α, β⟩, χ⟩⟩ := m
  have hx0 : 0 < x := by linarith [hf.box.2.1]
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  have hL0 : 0 < Real.log x := by linarith [hf.big]
  by_cases hrel : ∃ ps ∈ s.filter (fun p => boxIndex p = i ∧ p % k = α),
      ∃ pl ∈ ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p).filter (fun p => boxIndex p = j),
      ∃ u ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β),
        ψ₁ ((ps * pl * u : ℕ) / Y) ≠ 0
  · obtain ⟨ps, hps, pl, hpl, u, hu, hψ0⟩ := hrel
    obtain ⟨hn₁, hn₂⟩ := hψs _ hψ0
    rw [le_div_iff₀ hY0, one_mul] at hn₁
    rw [div_le_iff₀ hY0] at hn₂
    have hd := boxData_of_mem  hc hf hs hV hA hB hcf hY₁ hY₂ hk₁ hk₂ hps hpl hu hn₁
      hn₂
    have hB0 : 0 ≤ B := by
      have hpl' := mem_filter.1 (mem_filter.1 hpl).1
      have h := mem_Iic.1 hpl'.1
      by_contra hneg
      push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at h
      have := hpl'.2.1.two_le
      omega
    have hsmpos := fun n hn => (hd.hsP n hn).1.pos
    have hspNpos : ∀ n ∈ (Ioc ⌊max (2 ^ j) A⌋₊ ⌊min (2 * 2 ^ j) B⌋₊).filter
        Nat.Prime, 0 < n := fun n hn => (mem_filter.1 hn).2.pos
    have hUmpos : ∀ n ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β),
        0 < n := by grind
    refine integral_sq_le_of_separated    
        (σ := σ) (t₁ := t₁) (t₂ := t₂)
      
      (E₁ := Real.log x ^ (-(2 * As)) * Real.log x ^ (2 * CU + 5) +
          (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
            (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4)))
      (E₂ := (2 / vlo) ^ 2 * Real.log x ^ (2 * CU + 5))
      hai ha₁ hat (continuous_boxPoly hsmpos hspNpos hUmpos χ cf)
      (norm_boxPoly_le hY0 (by positivity) (lt_of_lt_of_le hvlo hV) hsmpos
        hspNpos hUmpos χ cf) hY0 (fun t => ?_) h₁₂ ?_ ?_
      (fun ξ hξ => hB2 _ _ _ _ _ _ _ _ _ k χ cf hd A' E κ' hAP1 hAP2 _ _ (by linarith)
        fun τ hτ => ?_)
      (fun ξ => integral_boxPoly_le hvlo hCm hd hf.box χ (by linarith) (by linarith))
    · unfold boxTerm
      rw [show ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p).filter (fun p => boxIndex p = j) = (Ioc ⌊max ((2 : ℝ) ^ j) A⌋₊ ⌊min (2 * (2 : ℝ) ^ j) B⌋₊).filter Nat.Prime by
          ext p
          simp only [mem_filter, mem_Iic, mem_Ioc]
          constructor
          · rintro ⟨⟨hpB, hp, hAp⟩, hj⟩
            obtain ⟨h₁, h₂⟩ := (boxIndex_eq_iff hp.two_le).1 hj
            refine ⟨⟨(Nat.floor_lt (by positivity)).2 (max_lt (by exact_mod_cast h₁) hAp),
              Nat.le_floor (le_min (by rw [pow_succ] at h₂; exact_mod_cast by linarith)
                ?_)⟩, hp⟩
            · exact (Nat.le_floor_iff hB0).1 hpB
          · rintro ⟨⟨h₁, h₂⟩, hp⟩
            have h₁' := (Nat.floor_lt (by positivity)).1 h₁
            have h₂' := (Nat.le_floor_iff (le_min (by positivity) hB0)).1 h₂
            refine ⟨⟨Nat.le_floor (h₂'.trans (min_le_right _ _)), hp, lt_of_le_of_lt (le_max_right _ _)
              h₁'⟩, (boxIndex_eq_iff hp.two_le).2 ⟨?_, ?_⟩⟩
            · exact_mod_cast lt_of_le_of_lt (le_max_left _ _) h₁'
            · have : (p : ℝ) ≤ 2 * 2 ^ j := by grind
              rw [pow_succ]
              exact_mod_cast (by linarith : (p : ℝ) ≤ 2 ^ j * 2)]
      have hn : ∀ ps ∈ {p ∈ s | Erdos408.TwoSided.TupleHigh.boxIndex p = i ∧ p % k = α}, ∀ pl ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Max.max (2 ^ j) A⌋₊ ⌊Min.min (2 * 2 ^ j) B⌋₊), ∀ u ∈ {u ∈ Finset.Ioc 1 ⌊2 * Y⌋₊ | Erdos408.TwoSided.TupleHigh.boxIndex u = l ∧ u % k = β}, 0 < ps * pl * u := fun ps hps pl hpl u hu =>
        Nat.mul_pos (Nat.mul_pos (hsmpos ps hps) (hspNpos pl hpl)) (hUmpos u hu)
      rw [show (((Y * V)⁻¹ : ℝ) : ℂ) * ∑ ps ∈ {p ∈ s | Erdos408.TwoSided.TupleHigh.boxIndex p = i ∧ p % k = α}, ∑ pl ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Max.max (2 ^ j) A⌋₊ ⌊Min.min (2 * 2 ^ j) B⌋₊), ∑ u ∈ {u ∈ Finset.Ioc 1 ⌊2 * Y⌋₊ | Erdos408.TwoSided.TupleHigh.boxIndex u = l ∧ u % k = β}, χ pl * (ψ₁ ((ps * pl * u : ℕ) / Y) * (cf u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I))) = ∑ ps ∈ {p ∈ s | Erdos408.TwoSided.TupleHigh.boxIndex p = i ∧ p % k = α}, ∑ pl ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Max.max (2 ^ j) A⌋₊ ⌊Min.min (2 * 2 ^ j) B⌋₊), ∑ u ∈ {u ∈ Finset.Ioc 1 ⌊2 * Y⌋₊ | Erdos408.TwoSided.TupleHigh.boxIndex u = l ∧ u % k = β}, ∫ ξ, (((Y * V)⁻¹ : ℝ) : ℂ) * χ pl * cf u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I) * (a ξ * ((ps * pl * u : ℕ) / Y : ℝ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) by
          rw [mul_sum]
          refine sum_congr rfl fun ps hps => ?_
          rw [mul_sum]
          refine sum_congr rfl fun pl hpl => ?_
          rw [mul_sum]
          refine sum_congr rfl fun u hu => ?_
          rw [integral_const_mul, ← harep _ (div_pos (by exact_mod_cast hn ps hps pl hpl u hu) hY0)]
          ring]
      rw [← integral_tripleSum (fun ps hps pl hpl u hu => (show ∀ (z : ℂ) (n : ℕ), 0 < n → Integrable fun ξ : ℝ => z * (a ξ * ((n / Y : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) by
          intro z n hn
          refine Integrable.const_mul ?_ z
          have hcont : Continuous fun ξ : ℝ =>
              ((n / Y : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
            simp_rw [ofReal_cpow_mul_I (div_pos (Nat.cast_pos.2 hn) hY0)]
            fun_prop
          have h := hai.bdd_mul (c := 1) hcont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => by
              rw [ofReal_cpow_mul_I (div_pos (Nat.cast_pos.2 hn) hY0), Complex.norm_exp_ofReal_mul_I])
          grind) _ _ (hn ps hps pl hpl u hu))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only
      rw [boxPoly_eq_tripleSum (by positivity)]
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun ps hps => sum_congr rfl fun pl hpl => sum_congr rfl fun u hu => ?_
      have h₃ := div_cpow_mul_cpow (hn ps hps pl hpl u hu) hY0 (2 * Real.pi * ξ) (t + σ)
      grind
    · positivity
    · positivity
    · have ht : τ - (σ + 2 * Real.pi * ξ) ∈ Set.Icc t₁ t₂ :=
        by grind
      grind
  · -- an irrelevant box: `J_m = 0`
    push Not at hrel
    simp only [show ∀ t, boxTerm Y V s ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p) cf ψ₁ σ (((i, j), l), ((α, β), χ)) t = 0 by
        intro t
        rw [boxTerm]
        simp only
        refine mul_eq_zero_of_right _ (sum_eq_zero fun ps hps => sum_eq_zero fun pl hpl =>
          sum_eq_zero fun u hu => ?_)
        grind, norm_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t _ => by simp,
      intervalIntegral.integral_zero]
    have : 0 ≤ KA * Real.log x ^ (-At) := le_trans (setIntegral_nonneg
      (measurableSet_lt measurable_const continuous_abs.measurable) fun ξ _ => norm_nonneg _) hat
    positivity

/-! ### The bookkeeping -/

/-- The shifted times `τ = t + σ + 2πξ`, for `L^{B'} ≤ |t| ≤ T₀`, `|σ| ≤ L^{C_m}` and
`|ξ| ≤ L^{C_sep}`, satisfy `L^E ≤ |τ|` and `|τ| + 2 ≤ 2T₀`, once `B' ≥ max(C_m, C_sep) + 2`,
`B' ≥ E + max(C_m, C_sep) + 2` and `L ≥ 28`. -/
theorem shifted_range {L Cm Cf E B' T₀ t σ ξ : ℝ} (hL : 28 ≤ L) (hCf : 0 < Cf)
    (hB₁ : max Cm Cf + 2 ≤ B') (hB₂ : E + (max Cm Cf + 2) ≤ B')
    (ht₁ : L ^ B' ≤ |t|) (ht₂ : |t| ≤ T₀)
    (hσ : |σ| ≤ L ^ Cm) (hξ : |ξ| ≤ L ^ Cf) :
    L ^ E ≤ |t + (σ + 2 * Real.pi * ξ)| ∧ |t + (σ + 2 * Real.pi * ξ)| + 2 ≤ 2 * T₀ := by
  set Mx := max Cm Cf
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hCmM : L ^ Cm ≤ L ^ Mx := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hCfM : L ^ Cf ≤ L ^ Mx := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hM1 : 1 ≤ L ^ Mx := Real.one_le_rpow hL1 (le_trans hCf.le (le_max_right _ _))
  have hpi : |2 * Real.pi * ξ| ≤ 7 * L ^ Mx := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_nonneg ξ, Real.pi_lt_d2]
  have hs : |σ + 2 * Real.pi * ξ| ≤ 8 * L ^ Mx :=
    by grind
  have hL2 : 784 ≤ L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hB'M : 784 * L ^ Mx ≤ L ^ B' := by
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ = L ^ (Mx + 2) := by rw [Real.rpow_add hL0]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 hB₁
  have hB'E : 784 * L ^ E ≤ L ^ B' := by
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hM1
      _ = L ^ (E + (Mx + 2)) := by rw [Real.rpow_add hL0, Real.rpow_add hL0]; ring
      _ ≤ L ^ B' := Real.rpow_le_rpow_of_exponent_le hL1 hB₂
  constructor
  · have h : |t| ≤ |t + (σ + 2 * Real.pi * ξ)| + |σ + 2 * Real.pi * ξ| := by
      have := abs_add_le (t + (σ + 2 * Real.pi * ξ)) (-(σ + 2 * Real.pi * ξ))
      grind
    linarith
  · have h := abs_add_le t (σ + 2 * Real.pi * ξ)
    linarith

/-- `L^a L^b L^c L^d L^e = L^{a+b+c+d+e}` for `L > 0`. -/
theorem rpow_mul_five {L : ℝ} (hL : 0 < L) (a b c d e : ℝ) :
    L ^ a * L ^ b * L ^ c * L ^ d * L ^ e = L ^ (a + b + c + d + e) := by
  rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL]

/-- **The bookkeeping.** With `n ≤ 64 L^{3C_m + 3}` indices, `2A_s ≥ A₀ + D`,
`2A' = A₀ + D - 1` and `A_t ≥ A₀ + D - K`, `D = 6C_m + 6 + 2K + 2C_U + 5`:
`n² L^K (E₁ L^K + E₂ K_A L^{-A_t}) ≤ C_T L^{-A₀}`. -/
theorem tupleBound_le {L Cm K CU As A' At A₀ KA κ' vlo n : ℝ} (hL : 1 ≤ L) (hvlo : 0 < vlo)
    (hKA : 0 ≤ KA) (hn0 : 0 ≤ n) (hn : n ≤ 64 * L ^ (3 * Cm + 3))
    (hAs : A₀ + (6 * Cm + 6 + 2 * K + 2 * CU + 5) ≤ 2 * As)
    (hA' : 2 * A' = A₀ + (6 * Cm + 6 + 2 * K + 2 * CU + 4))
    (hAt : A₀ + (6 * Cm + 6 + K + 2 * CU + 5) ≤ At) :
    n * (n * (L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
        (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
          L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At))))) ≤
      4096 * (1 + (2 / vlo) ^ 2 * 4 * 16 * κ' ^ 2 * (9 * (1 + |κ'|)) + (2 / vlo) ^ 2 * KA) *
        L ^ (-A₀) := by
  have hL0 : 0 < L := by linarith
  set Q := L ^ (6 * Cm + 6) with hQ
  have hQ0 : 0 < Q := by positivity
  -- `n² ≤ 4096 Q`
  set Cκ := (2 / vlo) ^ 2 * 4 * 16 * κ' ^ 2 * (9 * (1 + |κ'|)) with hCκ
  set C₃ := (2 / vlo) ^ 2 * KA with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  -- the three terms, times `Q`
  have h₁ : Q * (L ^ K * L ^ (-(2 * As)) * L ^ (2 * CU + 5) * L ^ K) ≤ L ^ (-A₀) := by
    rw [hQ, ← mul_assoc, ← mul_assoc, ← mul_assoc, rpow_mul_five hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h₂ : Q * (L ^ K * L ^ (-(2 * A')) * L ^ (2 * CU + 4) * L ^ K) ≤ L ^ (-A₀) := by
    rw [hQ, ← mul_assoc, ← mul_assoc, ← mul_assoc, rpow_mul_five hL0]
    grind
  have h₃ : Q * (L ^ K * L ^ (2 * CU + 5) * L ^ (-At) * 1) ≤ L ^ (-A₀) := by
    rw [mul_one, hQ, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
      ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hsq : (4 * κ' * L ^ (-A')) ^ 2 = 16 * κ' ^ 2 * L ^ (-(2 * A')) := by
    rw [mul_pow, mul_pow, rpow_neg_sq hL0.le]
    norm_num
  have hB : L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
      (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
        L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At))) =
      L ^ K * L ^ (-(2 * As)) * L ^ (2 * CU + 5) * L ^ K +
        Cκ * (L ^ K * L ^ (-(2 * A')) * L ^ (2 * CU + 4) * L ^ K) +
        C₃ * (L ^ K * L ^ (2 * CU + 5) * L ^ (-At) * 1) := by
    grind
  have hBQ : Q * (L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
      (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
        L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At)))) ≤
      (1 + Cκ + C₃) * L ^ (-A₀) := by
    rw [hB, mul_add, mul_add, mul_left_comm Q Cκ, mul_left_comm Q C₃]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Cκ by positivity), mul_le_mul_of_nonneg_left h₃ hC₃0]
  have hB0 : 0 ≤ L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
      (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
        L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At))) := by positivity
  generalize L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
      (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
        L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At))) = Bnd at hBQ hB0 ⊢
  calc _ = n * n * Bnd := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (show n * n ≤ 4096 * Q by
        have : L ^ (3 * Cm + 3) * L ^ (3 * Cm + 3) = Q := by
          rw [← Real.rpow_add hL0, hQ]
          ring_nf
        nlinarith [mul_le_mul hn hn hn0 (by positivity)]) hB0
    _ = 4096 * (Q * Bnd) := by ring
    _ ≤ 4096 * ((1 + Cκ + C₃) * L ^ (-A₀)) := by linarith
    _ = 4096 * (1 + Cκ + C₃) * L ^ (-A₀) := by ring

/-- The boxes below `N₀ = ⌈3L⌉` cover `[1, x²]`, and `1 ≤ N₀ ≤ 4L`. -/
theorem boxCount_facts {x } (hx0 : 0 < x) (hL : 1 ≤ Real.log x) :
    1 ≤ ⌈3 * Real.log x⌉₊ ∧ ⌈3 * Real.log x⌉₊ ≤ 4 * Real.log x ∧
      x ^ 2 ≤ 2 ^ ⌈3 * Real.log x⌉₊ := by
  set L := Real.log x
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', ?_, ?_⟩
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * L by linarith)]
  · rw [← Real.rpow_natCast 2 ⌈3 * L⌉₊]
    calc _ = Real.exp (2 * L) := by
          rw [show 2 * L = L + L by ring, Real.exp_add, Real.exp_log hx0]
          ring
      _ ≤ _ := by
          have := Real.log_two_gt_d9
          exact Real.exp_le_exp.2 (by nlinarith)
      _ = _ := (Real.rpow_def_of_pos two_pos _).symm
      _ ≤ _ :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
