module
public import ImprovedExponents.Power.Figures
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace ImprovedExponents.Power
open ThreeSumApsp Filter Topology

private theorem exp_le {a b : ℝ} (l : ℕ) (ha : 0 < a) (h : a < b) :
    ∀ᶠ k : ℕ in atTop, a^k * (4*((l:ℝ)*k+1)) ≤ b^k := by
  have hr := (one_lt_div ha).mpr h
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul (4*((l:ℝ)+1))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with k hk hk'
  rw [pow_one,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,div_pow,lt_div_iff₀ (by positivity)] at hk
  have : (1:ℝ) ≤ k := by exact_mod_cast hk'
  linarith [mul_nonneg (pow_nonneg ha.le k) (sub_nonneg.mpr this)]

theorem ratio_pos (l m : ℕ) : 0 < ratio l m := by
  have : 0 < num l m := Nat.mul_pos Nat.pow_self_pos (by positivity)
  exact div_pos (by positivity) (den_pos ..)

private theorem grow {l m k : ℕ} (hm : 0 < m) (hl : m < l) (hk : 0 < k) :
    ratio (l*k) (m*k) = ratio l m ^ k := by
  rw [← at_point hm hl, ← at_point (mul_pos hm hk) (Nat.mul_lt_mul_of_pos_right hl hk),
    show point (l*k) (m*k) = point l m by
      unfold point; rw [← Nat.sub_mul];push_cast;field_simp]
  rw [F,F,← Nat.sub_mul,pow_mul,pow_mul,div_pow]

structure Budget (l m t n s q : ℕ) (x : ℝ) : Prop where
  tall : 10*m ≤ l
  cut : t < m
  xp : 0 < x
  xs : x ≤ 1
  size : ratio l m ≤ (n:ℝ)^2
  scan : (n:ℝ)^2 * (4*((l:ℝ)+1)) ≤ ratio l m * q^2
  enc : ratio l m * s^2 * (4*((l:ℝ)+1)) ≤ ((n:ℝ)*q)^2
  tile : ratio l (m-t) * s * (4*((l:ℝ)+1)) ≤ ratio l m * q
  ask : (1+9*x)^m ≤ q * x^t

set_option exponentiation.threshold 5000 in
theorem Figure.Good.large {z} (h : Good z) : ∀ᶠ k : ℕ in atTop,
    Budget (z.l*k) (z.m*k) (z.t*k) (N^k) (S^k) (z.q^k) z.x := by
  have hs : 0 < S := by unfold S; positivity
  have hn : 0 < N := by unfold N; positivity
  have hu := h.up
  have hv : 0 < z.v := hu.trans_le h.uv
  have xp : 0 < z.x := by unfold x;positivity
  have ht := h.tall
  have hc := h.cut
  have hD := den_pos z.l z.m
  have ha : ratio z.l z.m ≤ (N:ℝ)^2 := by
    rw [ratio,div_le_iff₀ hD,mul_comm]
    exact_mod_cast h.a
  have hb : (N:ℝ)^2 < ratio z.l z.m * z.q^2 := by
    rw [ratio,div_mul_eq_mul_div,lt_div_iff₀ hD,mul_comm _ (den z.l z.m:ℝ)]
    exact_mod_cast h.band
  have he : ratio z.l z.m * S^2 < ((N:ℝ)*z.q)^2 := by
    rw [ratio,div_mul_eq_mul_div,div_lt_iff₀ hD,mul_comm _ (den z.l z.m:ℝ)]
    exact_mod_cast h.enc
  have hp : ratio z.l (z.m-z.t) * S < ratio z.l z.m * z.q := by
    rw [ratio,ratio,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_lt_div_iff₀ (den_pos ..) hD]
    exact_mod_cast h.tile
  have hq : (1+9*z.x)^z.m ≤ z.q*z.x^z.t := by
    rw [Figure.x,← mul_div_assoc,add_div' _ _ (z.v:ℝ) (by positivity),div_pow,div_pow,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [one_mul]; exact_mod_cast h.ask
  have hf := ratio_pos z.l z.m
  have hf' := ratio_pos z.l (z.m-z.t)
  filter_upwards [eventually_gt_atTop 0,exp_le z.l (by positivity) hb,exp_le z.l (by positivity) he,
    exp_le z.l (by positivity) hp] with k hk B E T
  have g := grow (m := z.m) (l := z.l) (by omega) (by omega) hk
  refine ⟨by rw [← mul_assoc];gcongr, Nat.mul_lt_mul_of_pos_right hc hk,xp,
    (div_le_one (by positivity)).mpr (by exact_mod_cast h.uv),?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [g,Nat.cast_pow,←pow_mul,mul_comm,pow_mul];gcongr
  · rw [g];simp only [Nat.cast_pow,Nat.cast_mul,sq,mul_pow] at B ⊢; exact B
  · rw [g];simp only [Nat.cast_pow,Nat.cast_mul,sq,mul_pow] at E ⊢; exact E
  · rw [g,← Nat.sub_mul,grow (by omega) (by omega) hk]
    simpa only [Nat.cast_pow,Nat.cast_mul,mul_pow] using T
  · rw [Nat.cast_pow,pow_mul,pow_mul,← mul_pow];gcongr
end ImprovedExponents.Power
