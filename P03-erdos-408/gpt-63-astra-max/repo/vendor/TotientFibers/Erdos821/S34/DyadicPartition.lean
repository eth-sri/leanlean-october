module

public import Erdos821.S34.MajorDyadic

@[expose] public noncomputable section

namespace Erdos821.S34Core

section
open Filter Blueprint Blueprint.Analytic

/-- §3 ideal-character-cell, with harmonic SW supplied as a hypothesis.
Use the common lcm modulus of two distinct primitive characters, whose
quotient is nonprincipal. Condition on all but one selected big label;
the log cell and the prime group restrict that label to an interval.
Apply HarmonicCharacters, divide by the group mass, and average the other
labels. Precision is absolute and uniform in the cell width/location.
Use no owned blueprint placeholder. -/
def CharacterCellTask : Prop :=
  HarmonicCharacters → ∀ (P : Geometry) (m : ℕ) (qexp D : ℝ),
    0 < qexp → 0 < D → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop,
      ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ (Q : ℕ) (h : ℝ) (j : ℤ) (χ ψ : CharacterIndex Q),
        (Q : ℝ) ≤ L x ^ qexp → 0 < h → χ ∈ primitiveCharacters Q →
        ψ ∈ primitiveCharacters Q → χ ≠ ψ →
        ‖expect G k fun z => if cell h (product G k z) = j then
          star (charValue χ <| product G k z) * charValue ψ (product G k z) else 0‖ ≤
          K * L x ^ (-D)

open scoped Classical

theorem gram_factor_le_two (L q ξexp K : ℝ) (Q : ℕ)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hKL : K ≤ L ^ (2 : ℕ))
    (hQ : (Q : ℝ) ≤ L ^ q) :
    1 + (Q : ℝ) ^ 2 * (K * L ^ (-(2 * q + ξexp + 2))) / L ^ (-ξexp) ≤ 2 := by
  have hLpos : 0 < L := by linarith
  have hξpos : 0 < L ^ (-ξexp) := Real.rpow_pos_of_pos hLpos _
  have hb : (Q : ℝ) ^ 2 * (K * L ^ (-(2 * q + ξexp + 2))) ≤ L ^ (-ξexp) := by
    calc
      _ ≤ L ^ (2 * q) * (K * L ^ (-(2 * q + ξexp + 2))) :=
        mul_le_mul_of_nonneg_right (by
          have hs := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
          have he : (L ^ q) ^ (2 : ℕ) = L ^ (2 * q) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
            congr 1
            norm_num
            ring
          rwa [he] at hs) <| mul_nonneg hK <| Real.rpow_nonneg hLpos.le _
      _ = K * L ^ (-ξexp - 2) := by
        rw [mul_left_comm, ← Real.rpow_add hLpos]
        congr 1
        ring_nf
      _ ≤ L ^ (-ξexp) * 1 :=
        le_of_eq_of_le (by
        rw [show -ξexp - 2 = -ξexp + (-2) by ring, Real.rpow_add hLpos,
          Real.rpow_neg hLpos.le (2 : ℝ), Real.rpow_two]
        ring) <| mul_le_mul_of_nonneg_left
        (div_le_one₀ (by positivity : (0 : ℝ) < L ^ (2 : ℕ)) |>.mpr hKL) hξpos.le
      _ = _ := mul_one _
  have hd := div_le_one₀ hξpos |>.mpr hb
  linarith

theorem eventually_cell_operator_norm (hchar : CharacterCellTask) (hc : HarmonicCharacters)
    (P : Geometry) (m : ℕ) (qexp ξexp : ℝ) (hq : 0 < qexp) (hξexp : 0 < ξexp) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ k, bigSlots G k m → ∀ (Q : ℕ) (h : ℝ), (Q : ℝ) ≤ L x ^ qexp → 0 < h →
      ∀ f : Tuple G k → ℂ,
        tupleNorm G k (cellApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f ∧
        tupleNorm G k (cellTransposeApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f := by
  let D := 2 * qexp + ξexp + 2
  have hD : 0 < D := by dsimp [D]; linarith
  obtain ⟨K, hK, hcell⟩ := hchar hc P m qexp D hq hD
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hcell, hL.eventually_ge_atTop (max 1 K)] with x hx hLx
  have hL1 : 1 ≤ L x := le_max_left 1 K |>.trans hLx
  have hLpos : 0 < L x := by linarith
  have hKL : K ≤ L x ^ (2 : ℕ) := by
    have hkL := le_max_right 1 K |>.trans hLx
    nlinarith
  intro G hG k hk Q h hQ hh f
  let δ := K * L x ^ (-D)
  have hδ : 0 ≤ δ := mul_nonneg hK.le <| Real.rpow_nonneg hLpos.le _
  have hξ : 0 < L x ^ (-ξexp) := Real.rpow_pos_of_pos hLpos _
  have hgram (j : ℤ) (_hj : L x ^ (-ξexp) ≤ cellMass G k h j)
      (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q)
      (ψ : CharacterIndex Q) (hψ : ψ ∈ primitiveCharacters Q) (hne : χ ≠ ψ) :
      ‖expect G k fun z => if cell h (product G k z) = j then
        star (charValue χ <| product G k z) * charValue ψ (product G k z) else 0‖ ≤ δ :=
    hx G hG k hk Q h j χ ψ hQ hh hχ hψ hne
  have hfac := gram_factor_le_two (L x) qexp ξexp K Q hL1 hK.le hKL hQ
  have hnorm := mul_le_mul_of_nonneg_right hfac
    <| Real.sqrt_nonneg <| ∑ z, tupleWeight G k z * ‖f z‖ ^ 2
  constructor
  · exact cell_operator_norm G k Q h (L x ^ (-ξexp)) δ hξ hδ hgram f |>.trans hnorm
  · exact cell_transpose_operator_norm G k Q h (L x ^ (-ξexp)) δ hξ hδ hgram f |>.trans hnorm

def dyadIndex (n : ℕ) : ℤ := cell (Real.log 2) n
def dyadScale (j : ℤ) : ℝ := Real.exp <| Real.log 2 * j
theorem dyadScale_pos (j : ℤ) : 0 < dyadScale j := Real.exp_pos _

theorem product_in_dyad (n : ℕ) (hn : 0 < n) :
    dyadScale (dyadIndex n) ≤ n ∧ (n : ℝ) < 2 * dyadScale (dyadIndex n) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  have hlow := Int.floor_le <| Real.log n / Real.log 2
  have hhigh := Int.lt_floor_add_one <| Real.log n / Real.log 2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo : Real.log 2 * (dyadIndex n : ℝ) ≤ Real.log n := by
    change Real.log 2 * (⌊Real.log n / Real.log 2⌋ : ℝ) ≤ _
    have h := le_div_iff₀ hlog2 |>.mp hlow
    nlinarith
  have hhi : Real.log n < Real.log 2 * (dyadIndex n : ℝ) + Real.log 2 := by
    change Real.log n < Real.log 2 * (⌊Real.log n / Real.log 2⌋ : ℝ) + Real.log 2
    have h := div_lt_iff₀ hlog2 |>.mp hhigh
    nlinarith
  constructor
  · simpa only [dyadScale, Real.exp_log hnR] using Real.exp_le_exp.mpr hlo
  · simpa only [Real.exp_add, Real.exp_log hnR, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      dyadScale, mul_comm] using (Real.exp_lt_exp.mpr hhi)

section
variable (P : Geometry) (m : ℕ)

theorem eventually_product_cell_count (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      (Finset.univ.image (fun z : Tuple G k => cell (L x ^ (-hexp)) <| product G k z) |>.card : ℝ) ≤
        L x ^ (P.d + 1 + hexp) := by
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound ((m : ℝ) * P.C₀) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLpos : 0 < L x := by linarith
  have hT : 0 ≤ T x := Real.log_nonneg hL1
  have hp : 1 ≤ L x ^ (P.d + hexp) := Real.one_le_rpow hL1 <| by linarith
  intro G hG k hk
  have hcount := product_cell_count P x G hLpos.le hT hG k m hk
    (L x ^ (-hexp)) <| Real.rpow_pos_of_pos hLpos _
  apply hcount.trans
  calc
    _ = (m : ℝ) * P.C₀ * T x * L x ^ (P.d + hexp) + 1 := by
      rw [Real.rpow_neg hLpos.le, div_inv_eq_mul, Real.rpow_add hLpos]
      ring
    _ ≤ ((m : ℝ) * P.C₀ * T x + 1) * L x ^ (P.d + hexp) := by nlinarith
    _ ≤ L x * L x ^ (P.d + hexp) := mul_le_mul_of_nonneg_right hc <| Real.rpow_nonneg hLpos.le _
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ (P.d + hexp) := by rw [Real.rpow_one]
        _ = L x ^ (1 + (P.d + hexp)) := Real.rpow_add hLpos _ _ |>.symm
        _ = _ := by congr 1; ring

theorem eventually_product_dyad_count :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      (Finset.univ.image (fun z : Tuple G k => dyadIndex <| product G k z) |>.card : ℝ) ≤
        L x ^ (P.d + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound ((m : ℝ) * P.C₀ / Real.log 2) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLpos : 0 < L x := by linarith
  have hT : 0 ≤ T x := Real.log_nonneg hL1
  intro G hG k hk
  have hcount := product_cell_count P x G hLpos.le hT hG k m hk (Real.log 2) hlog2
  change (Finset.univ.image (fun z : Tuple G k => dyadIndex <| product G k z) |>.card : ℝ) ≤ _ at hcount
  apply hcount.trans
  have hp : 1 ≤ L x ^ P.d := Real.one_le_rpow hL1 hd.le
  calc
    _ = (m : ℝ) * P.C₀ / Real.log 2 * T x * L x ^ P.d + 1 := by ring
    _ ≤ ((m : ℝ) * P.C₀ / Real.log 2 * T x + 1) * L x ^ P.d := by nlinarith
    _ ≤ L x * L x ^ P.d := mul_le_mul_of_nonneg_right hc <| Real.rpow_nonneg hLpos.le _
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ P.d := by rw [Real.rpow_one]
        _ = L x ^ (1 + P.d) := Real.rpow_add hLpos _ _ |>.symm
        _ = _ := by congr 1; ring

theorem eventually_product_dyad_scale (A : ℝ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ z : Tuple G k, L x ^ A ≤ dyadScale (dyadIndex <| product G k z) := by
  have hc : 0 < P.c := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1]
  filter_upwards [eventually_power_le_label_scale A P.c (1 / 2) hc (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop 0] with x hx hLx
  intro G hG k hk z
  have hn := tuple_product_pos G k z
  have hp := log_product_bounds P x G hLx hG k m hk z |>.1
  have hpR : (0 : ℝ) < product G k z := by exact_mod_cast hn
  have he : Real.exp (L x ^ P.c) ≤ (product G k z : ℝ) := by
    simpa only [Real.exp_log hpR] using Real.exp_le_exp.mpr hp
  have hd := product_in_dyad _ hn |>.2
  linarith

def atomExponent : ℝ :=
  P.C₀ * (Real.log (Nat.factorial m) + m * Real.log (max 1 P.vmin⁻¹))

theorem atomExponent_nonneg : 0 ≤ atomExponent P m := by
  have hfac : (1 : ℝ) ≤ Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  have hf := Real.log_nonneg hfac
  exact mul_nonneg P.positive.2.1.le <| add_nonneg hf <| mul_nonneg (Nat.cast_nonneg m) <| Real.log_nonneg <| le_max_left (1 : ℝ) P.vmin⁻¹

end

theorem eventually_cell_width (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x in atTop, 0 < L x ^ (-hexp) ∧ L x ^ (-hexp) ≤ Real.log 2 := by
  have hL := Real.tendsto_log_atTop
  have ht := tendsto_rpow_neg_atTop hh |>.comp hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  filter_upwards [ht.eventually (eventually_lt_nhds hlog2), hL.eventually_gt_atTop 0] with x hx hLx
  exact ⟨Real.rpow_pos_of_pos hLx _, hx.le⟩

theorem eventually_big_prime_power (P : Geometry) (q : ℝ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ g ∈ G.big, ∀ p ∈ G.primes g, L x ^ q < (p : ℝ) := by
  filter_upwards [eventually_power_le_label_scale q P.c (1 / 2) (by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith) (by norm_num)] with x hx
  intro G hG g hg p hp
  have hs := Finset.mem_sdiff.mp hg |>.2
  have hbound := hG.2.2.2.1 g p hp
  rw [ite_eq_right hs] at hbound
  have he := Real.exp_pos <| L x ^ P.c
  linarith [hbound.1]

theorem eventually_dyad_denominator_log (P : Geometry) (m : ℕ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ a b, bigSlots G a m → bigSlots G b m →
      ∀ (X : Tuple G a) (Y : Tuple G b) (r : ℝ), 1 ≤ r →
        r ≤ dyadScale (dyadIndex <| product G a X) * dyadScale (dyadIndex <| product G b Y) →
        Real.log (2 * r) ≤ L x ^ (P.d + 1) := by
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound (2 * (m : ℝ) * P.C₀) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLp : 0 < L x := by linarith
  have hpow : 1 ≤ L x ^ P.d := Real.one_le_rpow hL1 hd.le
  intro G hG a b ha hb X Y r hr hrUV
  let U := dyadScale <| dyadIndex <| product G a X
  let V := dyadScale <| dyadIndex <| product G b Y
  have hU : 0 < U := dyadScale_pos _
  have hV : 0 < V := dyadScale_pos _
  have hlogU : Real.log U ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
    exact Real.log_le_log hU (product_in_dyad _ <| tuple_product_pos G a X).1 |>.trans
      (log_product_bounds P x G hLp.le hG a m ha X).2
  have hlogV : Real.log V ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
    exact Real.log_le_log hV (product_in_dyad _ <| tuple_product_pos G b Y).1 |>.trans
      (log_product_bounds P x G hLp.le hG b m hb Y).2
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hrp : 0 < r := by linarith
  have hlogr := Real.log_le_log hrp hrUV
  rw [Real.log_mul hU.ne' hV.ne'] at hlogr
  calc
    _ = Real.log 2 + Real.log r := Real.log_mul (by norm_num) hrp.ne'
    _ ≤ 1 + 2 * (m : ℝ) * P.C₀ * T x * L x ^ P.d := by linarith
    _ ≤ (2 * (m : ℝ) * P.C₀ * T x + 1) * L x ^ P.d := by nlinarith
    _ ≤ L x * L x ^ P.d := mul_le_mul_of_nonneg_right hc <| Real.rpow_nonneg hLp.le _
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ P.d := by rw [Real.rpow_one]
        _ = L x ^ (1 + P.d) := Real.rpow_add hLp _ _ |>.symm
        _ = _ := by congr 1; ring

theorem dyadic_comparison_bilinear (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ)) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (hg : ∀ X, g X ≠ 0 → U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hf : ∀ Y, f Y ≠ 0 → V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n)
    (hFrameA : ∀ F : Tuple G a → ℂ, tupleNorm G a (cellTransposeApply G a Q h ξ F) ≤ 2 * tupleNorm G a F)
    (hFrameB : ∀ F : Tuple G b → ℂ, tupleNorm G b (cellTransposeApply G b Q h ξ F) ≤ 2 * tupleNorm G b F) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      20 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) * tupleNorm G b f * tupleNorm G a g := by
  let phase := tuplePhase G a b θ ζ
  let R := expect G b fun Y => expect G a fun X => star (f Y) * g X * phase X Y
  let C := expect G b fun Y => expect G a fun X => star (f Y) * g X *
    expect G a (fun D => expect G b fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) * phase D E)
  let A := cellTransposeApply G a Q h ξ g
  let B := cellTransposeApply G b Q h ξ fun Y => star <| f Y
  have hdecomp : comparisonError G a b Q h ξ θ ζ f g = R - C := by
    simp only [comparisonError, R, C, phase, tuplePhase, expect, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hR_eq : R = expect G a (fun X => expect G b fun Y => g X * star (f Y) * phase X Y) := by
    simp only [R, expect, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    ring
  have hC_eq : C = expect G a (fun D => expect G b fun E => A D * B E * phase D E) := by
    have ht := transpose_kernel_pairing (tupleWeight G a) (tupleWeight G b)
      (fun D X => cellKernel G a Q h ξ (product G a D) <| product G a X)
      (fun E Y => cellKernel G b Q h ξ (product G b E) <| product G b Y) f g phase
    have hleft : C = (∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X *
        (∑ D, ∑ E, (tupleWeight G a D : ℂ) * (tupleWeight G b E : ℂ) *
          cellKernel G a Q h ξ (product G a D) (product G a X) *
          cellKernel G b Q h ξ (product G b E) (product G b Y) * phase D E)) := by
      simp only [C, expect, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      apply Finset.sum_congr rfl
      intro Y _
      apply Finset.sum_congr rfl
      intro D _
      apply Finset.sum_congr rfl
      intro E _
      ring
    rw [hleft, ht]
    simp only [A, B, cellTransposeApply, expect, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro E _
    apply Finset.sum_congr rfl
    intro Y _
    apply Finset.sum_congr rfl
    intro X _
    ring
  have hg' (X : Tuple G a) (hX : g X ≠ 0) :
      U / 2 ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 4 * U := by
    have hx := hg X hX
    constructor <;> linarith
  have hf' (Y : Tuple G b) (hY : star (f Y) ≠ 0) :
      V / 2 ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 4 * V := by
    have hy := hf Y <| by grind
    constructor <;> linarith
  have hA (D : Tuple G a) (hD : A D ≠ 0) := transpose_apply_dyadic_support G a Q h ξ U hh hh2 g hg D hD
  have hB (E : Tuple G b) (hE : B E ≠ 0) :
      V / 2 ≤ (product G b E : ℝ) ∧ (product G b E : ℝ) ≤ 4 * V := by
    apply transpose_apply_dyadic_support G b Q h ξ V hh hh2 (fun Y => star <| f Y) _ E hE
    intro Y hY
    exact hf Y <| by intro hz; simp [hz] at hY
  have hrb := supported_tuple_bilinear G a b g (fun Y => star <| f Y) U V H θ η ζ u r
    hU hV hH hr hu hθ hη hg' hf' hρa hρb
  rw [← hR_eq, tupleNorm_star] at hrb
  have hcb := supported_tuple_bilinear G a b A B U V H θ η ζ u r
    hU hV hH hr hu hθ hη hA hB hρa hρb
  rw [← hC_eq] at hcb
  have hAn := hFrameA g
  have hBn : tupleNorm G b B ≤ 2 * tupleNorm G b f := by
    simpa only [B, tupleNorm_star] using hFrameB fun Y => star <| f Y
  have hk : 0 ≤ 4 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) integerBilinearConstant_pos.le) hH) <| Real.sqrt_nonneg _
  have hc_bound := hcb.trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left hAn hk) hBn (tuple_norm_nonneg G b B)
      <| mul_nonneg hk <| mul_nonneg (by norm_num) <| tuple_norm_nonneg G a g
  rw [hdecomp]
  convert (norm_sub_le R C |>.trans <| add_le_add hrb hc_bound) using 1; ring

end
open scoped Classical
open Blueprint.Analytic
attribute [local instance] Classical.propDecidable

section
variable (G : PrimeGroups) (k : Fin G.size → ℕ)

def occupiedDyads : Finset ℤ :=
  Finset.univ.image fun z : Tuple G k => dyadIndex <| product G k z

variable (j : ℤ) (f : Tuple G k → ℂ)

def dyadRestriction (z : Tuple G k) : ℂ :=
  if dyadIndex (product G k z) = j then f z else 0

theorem dyadRestriction_norm_le :
    tupleNorm G k (dyadRestriction G k j f) ≤ tupleNorm G k f := by
  unfold tupleNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro z _
  unfold dyadRestriction
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact mul_nonneg (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k z) <| sq_nonneg _

theorem dyadRestriction_support (z : Tuple G k) (hne : dyadRestriction G k j f z ≠ 0) :
    dyadScale j ≤ (product G k z : ℝ) ∧ (product G k z : ℝ) ≤ 2 * dyadScale j := by
  have heq : dyadIndex (product G k z) = j := by
    by_contra hn
    simp [dyadRestriction, hn] at hne
  have hs := product_in_dyad _ <| tuple_product_pos G k z
  grind

end

theorem sum_quad_finset_reorder {α β γ δ M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ) (F : α → β → γ → δ → M) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, F a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b c d := Eq.trans
    (Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm) Finset.sum_comm)
    <| Eq.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm) <| Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem scalar_pairing_partition {α β κ η : Type} [Fintype α] [Fintype β]
    [DecidableEq κ] [DecidableEq η] (w : α → ℝ) (v : β → ℝ)
    (c : α → κ) (d : β → η) (f : β → ℂ) (g : α → ℂ) (R : α → β → ℂ) :
    (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y) =
      ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d,
        ∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (if d y = k then f y else 0) *
          (if c x = j then g x else 0) * R x y := by
  symm
  calc
    _ = ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d, ∑ x, ∑ y,
        if c x = j ∧ d y = k then (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hc : c x = j <;> by_cases hd : d y = k <;> simp [hc, hd]
    _ = _ :=
      sum_quad_finset_reorder _ _ _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hc := Finset.mem_image_of_mem c <| Finset.mem_univ x
      simp [ite_and, hc, Finset.mem_image_of_mem d <| Finset.mem_univ y]

variable (G : PrimeGroups) (a b : Fin G.size → ℕ) (Q : ℕ)

theorem comparison_dyadic_partition (h ξ θ ζ : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ) :
    comparisonError G a b Q h ξ θ ζ f g =
      ∑ j ∈ occupiedDyads G a, ∑ k ∈ occupiedDyads G b,
        comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g) := by
  simp only [comparison_error_scalar_pairing, occupiedDyads, dyadRestriction]
  apply scalar_pairing_partition

theorem comparison_bound_from_dyads (h ξ θ ζ E : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hE : 0 ≤ E)
    (hdyad : ∀ j ∈ occupiedDyads G a, ∀ k ∈ occupiedDyads G b,
      ‖comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) <| dyadRestriction G a j g‖ ≤
        E * tupleNorm G b (dyadRestriction G b k f) * tupleNorm G a (dyadRestriction G a j g)) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      (occupiedDyads G a |>.card : ℝ) * (occupiedDyads G b).card * E * tupleNorm G b f * tupleNorm G a g := by
  rw [comparison_dyadic_partition]
  calc
    _ ≤ ∑ _j ∈ occupiedDyads G a, ∑ _k ∈ occupiedDyads G b, E * tupleNorm G b f * tupleNorm G a g :=
      le_trans (norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun j _ => norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      apply hdyad j hj k hk |>.trans
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (dyadRestriction_norm_le G b k f) hE)
        (dyadRestriction_norm_le G a j g) (tuple_norm_nonneg G a <| dyadRestriction G a j g)
        <| mul_nonneg hE <| tuple_norm_nonneg G b f
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Erdos821.S34Core
