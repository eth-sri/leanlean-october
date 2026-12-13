module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Erdos821.S2.RankCount
public import Erdos821.Blueprint.Graph
public import Mathlib.Algebra.Order.Field.GeomSum

/-! Scalar asymptotic absorption for the restored memory norm: the low-rank margin,
the high-rank geometric tail, the rank cutoff `r0`, and eventual facts in `L x`. -/

@[expose] public noncomputable section

namespace Erdos821.P3Restore

section
open Filter

section
variable {ℓ : ℝ} (hℓ : 0 < ℓ)
include hℓ

theorem npow_eq_exp (k : ℕ) :
    ℓ ^ k = Real.exp (k * Real.log ℓ) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hℓ, mul_comm]

theorem rpow_eq_exp (y : ℝ) :
    ℓ ^ y = Real.exp (Real.log ℓ * y) :=
  Real.rpow_def_of_pos hℓ y

end

theorem exp_pow' (y : ℝ) (k : ℕ) : Real.exp y ^ k = Real.exp (k * y) :=
  Real.exp_nat_mul y k |>.symm

theorem sq_le_exp_eight {ℓ : ℝ} {a : ℕ} (hℓ : 0 < ℓ) (ha : (a : ℝ) ≤ ℓ ^ (4 : ℕ)) :
    (a : ℝ) ^ 2 ≤ Real.exp (8 * Real.log ℓ) := by
  calc _ ≤ ℓ ^ (8 : ℕ) := le_of_le_of_eq (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2) <| by rw [← pow_mul]
    _ = _ := by rw [npow_eq_exp hℓ]; norm_num

theorem smallV_le {ℓ C c : ℝ} {a : ℕ} (hℓ : 0 < ℓ) (hC : 0 < C)
    (ha : (a : ℝ) ≤ ℓ ^ (4 : ℕ)) (h5 : 8 * Real.log ℓ + Real.log C ≤ ℓ ^ c / 2) :
    (a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c)) ≤ Real.exp (-(ℓ ^ c / 2)) := by
  calc _ ≤ Real.exp (8 * Real.log ℓ + Real.log C - ℓ ^ c) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right (sq_le_exp_eight hℓ ha)
          <| div_nonneg hC.le (Real.exp_pos _).le) <| by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hC]; ring
    _ ≤ _ := Real.exp_le_exp.mpr <| by linarith

theorem exp_neg_half_le {y : ℝ} (h6 : 2 * Real.log 2 ≤ y) :
    Real.exp (-(y / 2)) ≤ 1 / 2 := by
  rw [show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log <| by norm_num]; norm_num]
  exact Real.exp_le_exp.mpr <| by linarith

/-- Low ranks against the margin `G - E - Cv = 5`, high ranks against the geometric tail. -/
theorem scalar_bound (ℓ E Cv Ca Ch C c CG G K : ℝ) (n a r0 : ℕ)
    (hG : G = E + Cv + 5) (hK : K = 8 + 2 * (Ca + G))
    (hℓ : 4 ≤ ℓ) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (hE : 0 ≤ E) (hC : 0 < C)
    (hCG0 : 0 ≤ CG) (hCG : CG ≤ ℓ ^ Cv) (ha : (a : ℝ) ≤ ℓ ^ (4 : ℕ))
    (hr0 : (r0 : ℝ) * (K + 1) + 1 + Cv ≤ 5 * n)
    (hr0' : 2 * (Ch + E + 2) * n * Real.log ℓ ≤ ℓ ^ c * r0)
    (h5 : 8 * Real.log ℓ + Real.log C ≤ ℓ ^ c / 2)
    (h6 : 2 * Real.log 2 ≤ ℓ ^ c)
    (h7 : Real.log 4 + Ch * Real.log ℓ ≤ 2 * n * Real.log ℓ) :
    r0 * (2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n) *
        (max 1 <| (a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) ^ r0 +
      ℓ ^ (Ch * ((n + 1 : ℕ) : ℝ)) * ((a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c))) ^ r0 /
        (1 - (a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c))) ≤
      ℓ ^ (-E * (n : ℝ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hT0 := Real.log_nonneg hℓ1
  have hG5 : 5 ≤ G := by rw [hG]; linarith
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hfin : ℓ ^ (-E * (n : ℝ)) = Real.exp (Real.log ℓ * (-E * n)) := rpow_eq_exp hℓ0 _
  -- low ranks
  have hCGp : CG ^ (n + 1) ≤ Real.exp (((n : ℝ) + 1) * (Real.log ℓ * Cv)) := by
    calc _ ≤ (ℓ ^ Cv) ^ (n + 1) := pow_le_pow_left₀ hCG0 hCG _
      _ = _ := by rw [rpow_eq_exp hℓ0, exp_pow']; push_cast; ring_nf
  have hCEp : (ℓ ^ (-G)) ^ n = Real.exp (n * (Real.log ℓ * (-G))) := by
    rw [rpow_eq_exp hℓ0, exp_pow']
  have hY : (a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2 ≤ Real.exp (Real.log ℓ * K) := by
    rw [show (ℓ ^ Ca / ℓ ^ (-G)) ^ 2 =
        Real.exp (2 * (Real.log ℓ * Ca - Real.log ℓ * (-G))) by
      rw [rpow_eq_exp hℓ0, rpow_eq_exp hℓ0, ← Real.exp_sub, exp_pow']; norm_num]
    calc _ ≤ Real.exp (8 * Real.log ℓ) * Real.exp (2 * (Real.log ℓ * Ca - Real.log ℓ * (-G))) :=
          mul_le_mul_of_nonneg_right (sq_le_exp_eight hℓ0 ha) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, hK]; ring_nf
  have hMax :=
    max_le (Real.one_le_exp <| mul_nonneg hT0 hK0) hY
  have hM0 : 0 ≤ max 1 ((a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) :=
    le_trans zero_le_one <| le_max_left _ _
  have hMaxp : (max 1 <| (a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) ^ r0 ≤
      Real.exp (r0 * (Real.log ℓ * K)) := by
    rw [← exp_pow']
    exact pow_le_pow_left₀ hM0 hMax r0
  have hr0e : (r0 : ℝ) ≤ Real.exp (((r0 : ℝ) + 1) * Real.log ℓ) / 4 := by
    have h1 : (r0 : ℝ) ≤ 4 ^ r0 := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) r0
      norm_num at this
      linarith
    have h2 : (4 : ℝ) ^ (r0 + 1) ≤ ℓ ^ (r0 + 1) := pow_le_pow_left₀ (by norm_num) hℓ _
    have h3 : ℓ ^ (r0 + 1) = Real.exp (((r0 : ℝ) + 1) * Real.log ℓ) := by
      rw [npow_eq_exp hℓ0]; push_cast; ring_nf
    rw [pow_succ] at h2
    rw [← h3]
    linarith
  have hlow : r0 * (2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n) *
      (max 1 <| (a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) ^ r0 ≤
      1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by
    have hinner : 2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n ≤
        2 * Real.exp (((n : ℝ) + 1) * (Real.log ℓ * Cv)) *
          Real.exp (n * (Real.log ℓ * (-G))) := by
      rw [hCEp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCGp <| by norm_num)
        (Real.exp_pos _).le
    calc _ ≤ (Real.exp (((r0 : ℝ) + 1) * Real.log ℓ) / 4) *
          (2 * Real.exp (((n : ℝ) + 1) * (Real.log ℓ * Cv)) *
            Real.exp (n * (Real.log ℓ * (-G)))) * Real.exp (r0 * (Real.log ℓ * K)) := by
          apply mul_le_mul (mul_le_mul hr0e hinner (mul_nonneg (mul_nonneg (by norm_num) <| pow_nonneg hCG0 _)
              <| pow_nonneg (Real.rpow_nonneg hℓ0.le _) _) <| by positivity) hMaxp
            (pow_nonneg hM0 _) <| by positivity
      _ = 1 / 2 * Real.exp (((r0 : ℝ) + 1) * Real.log ℓ +
            ((n : ℝ) + 1) * (Real.log ℓ * Cv) + n * (Real.log ℓ * (-G)) +
              r0 * (Real.log ℓ * K)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ <| by norm_num
          apply Real.exp_le_exp.mpr
          have he : ((r0 : ℝ) + 1) * Real.log ℓ +
              ((n : ℝ) + 1) * (Real.log ℓ * Cv) + n * (Real.log ℓ * (-G)) +
                r0 * (Real.log ℓ * K) =
              Real.log ℓ * (-E * n) -
                Real.log ℓ * (5 * n - ((r0 : ℝ) * (K + 1) + 1 + Cv)) := by
            rw [hG]; ring
          rw [he]
          have := mul_nonneg hT0 <| sub_nonneg.mpr hr0
          linarith
  -- high ranks
  set V := (a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c)) with hV
  have hV0 : 0 ≤ V := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    <| div_nonneg hC.le (Real.exp_pos _).le
  have hVle := smallV_le hℓ0 hC ha h5
  have hhalf := exp_neg_half_le h6
  have h1V : 0 < 1 - V := by linarith
  have hVp : V ^ r0 ≤ Real.exp (r0 * (-(ℓ ^ c / 2))) := by
    rw [← exp_pow']
    exact pow_le_pow_left₀ hV0 hVle r0
  have hZ : ℓ ^ (Ch * ((n + 1 : ℕ) : ℝ)) =
      Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1))) := by
    rw [rpow_eq_exp hℓ0]; push_cast; ring_nf
  have hhigh : ℓ ^ (Ch * ((n + 1 : ℕ) : ℝ)) * V ^ r0 / (1 - V) ≤
      1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by
    rw [div_le_iff₀ h1V, hZ]
    have hZ0 : 0 ≤ Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1))) * V ^ r0 :=
      mul_nonneg (Real.exp_pos _).le <| pow_nonneg hV0 _
    calc _
        ≤ Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1))) * Real.exp (r0 * (-(ℓ ^ c / 2))) :=
          mul_le_mul_of_nonneg_left hVp (Real.exp_pos _).le
      _ = Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1)) + r0 * (-(ℓ ^ c / 2))) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (Real.log (1 / 4) + Real.log ℓ * (-E * n)) := by
          apply Real.exp_le_exp.mpr
          rw [show Real.log (1 / 4) = - Real.log 4 by
            rw [one_div, Real.log_inv]]
          have he : (2 * (Ch + E + 2) * n * Real.log ℓ) / 2 =
              (Ch + E + 2) * n * Real.log ℓ := by ring
          rw [show (r0 : ℝ) * (-(ℓ ^ c / 2)) = -((ℓ ^ c * r0) / 2) by ring]
          have hlin : Real.log ℓ * (Ch * ((n : ℝ) + 1)) =
              Ch * Real.log ℓ + Ch * n * Real.log ℓ := by ring
          have hlin2 : Real.log ℓ * (-E * n) = -(E * n * Real.log ℓ) := by ring
          grind
      _ = 1 / 4 * Real.exp (Real.log ℓ * (-E * n)) := by
          rw [Real.exp_add, Real.exp_log <| by norm_num]
      _ ≤ _ := by
          have hE0 : 0 ≤ 1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by positivity
          have hh : (1 : ℝ) / 2 ≤ 1 - V := by linarith
          have := mul_le_mul_of_nonneg_left hh hE0
          linarith
  rw [hfin]
  linarith

theorem r0_bounds (ℓ c K C'' Cv : ℝ) (n : ℕ) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hC'' : 0 ≤ C'')
    (hA3 : (K + 1) * C'' * Real.log ℓ ≤ ℓ ^ c) (hA4 : K + 2 + Cv ≤ 4 * n) :
    (⌈C'' * n * Real.log ℓ / ℓ ^ c⌉₊ : ℝ) * (K + 1) + 1 + Cv ≤ 5 * n ∧
      C'' * n * Real.log ℓ ≤ ℓ ^ c * ⌈C'' * n * Real.log ℓ / ℓ ^ c⌉₊ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hc := Real.rpow_pos_of_pos hℓ0 c
  set y := C'' * n * Real.log ℓ / ℓ ^ c with hy
  have hy0 : 0 ≤ y :=
    div_nonneg (mul_nonneg (mul_nonneg hC'' <| Nat.cast_nonneg _) <| Real.log_nonneg hℓ) hc.le
  have hup := Nat.ceil_lt_add_one hy0
  have hdn := Nat.le_ceil y
  constructor
  · have h1 : y * (K + 1) ≤ n := by
      rw [hy, div_mul_eq_mul_div, div_le_iff₀ hc]
      rw [show C'' * n * Real.log ℓ * (K + 1) = n * ((K + 1) * C'' * Real.log ℓ) by ring]
      exact mul_le_mul_of_nonneg_left hA3 <| Nat.cast_nonneg _
    nlinarith
  · have := div_le_iff₀ hc |>.mp hdn
    linarith [mul_comm (⌈y⌉₊ : ℝ) (ℓ ^ c)]

section
variable {c : ℝ} (hc : 0 < c)
include hc

theorem ev_log_le (D : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, D * Real.log ℓ ≤ ℓ ^ c := by
  have hD : 0 < |D| + 1 := by positivity
  have hε : (0 : ℝ) < 1 / (|D| + 1) := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hc).bound hε, eventually_ge_atTop (1 : ℝ)]
    with ℓ h hℓ
  have hT := Real.log_nonneg hℓ
  rw [Real.norm_of_nonneg hT, Real.norm_of_nonneg <| Real.rpow_nonneg (by linarith) c] at h
  have h' := calc _ ≤ (|D| + 1) * (1 / (|D| + 1) * ℓ ^ c) :=
          mul_le_mul_of_nonneg_left h hD.le
      _ = ℓ ^ c := by rw [← mul_assoc, mul_one_div_cancel hD.ne', one_mul]
  calc _ ≤ (|D| + 1) * Real.log ℓ :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) hT
    _ ≤ _ := h'

theorem ev_rpow_ge (M : ℝ) : ∀ᶠ ℓ : ℝ in atTop, M ≤ ℓ ^ c :=
  tendsto_rpow_atTop hc |>.eventually <| eventually_ge_atTop M

end

theorem ev_N_ge (M : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, M ≤ ((2 * ⌈ℓ ^ ((52 : ℝ) / 100)⌉₊ : ℕ) : ℝ) := by
  filter_upwards [ev_rpow_ge (by norm_num : (0 : ℝ) < 52 / 100) M,
    eventually_ge_atTop (0 : ℝ)] with ℓ h h0
  have h1 := Nat.le_ceil <| ℓ ^ ((52 : ℝ) / 100)
  grind

theorem eventually_log {Q : ℝ → Prop} (h : ∀ᶠ ℓ : ℝ in atTop, Q ℓ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, Q (Real.log x) :=
  Filter.eventually_atTop.mp <| Real.tendsto_log_atTop.eventually h

end

/-! Finite equality-rank summation: low ranks by a polynomial bound, high ranks by a
geometric tail. Purely finite; no analytic input. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

/-- The rank-r absolute Möbius count, in the blueprint names and as a real bound. -/
theorem rank_coefficient_real (a r : ℕ) :
    (∑ π ∈ Finset.univ.powerset.powerset.filter
        (fun π : Finset <| Finset <| Fin a => BirthCollection π) |>.filter
          (birthRank · = r),
      (birthMobius π |>.natAbs : ℝ)) ≤ (a : ℝ) ^ (2 * r) := by
  rw [Finset.filter_filter]
  have h := Erdos821.S2.rank_coefficient_count a r
  exact_mod_cast h

theorem norm_birthMobius {a : ℕ} (π : Finset <| Finset <| Fin a) :
    ‖(birthMobius π : ℂ)‖ = (birthMobius π |>.natAbs : ℝ) := by
  simp

/-- Split the Möbius-weighted rank expansion at rank `r0`. -/
theorem rank_sum_bound {a : ℕ} (low : Finset (Finset <| Fin a) → ℂ) (X Y Z q : ℝ) (r0 : ℕ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hq : 0 ≤ q) (hV : (a : ℝ) ^ 2 * q < 1)
    (hlow : ∀ π : Finset <| Finset <| Fin a, BirthCollection π → birthRank π < r0 →
      ‖low π‖ ≤ X * Y ^ birthRank π)
    (hhigh : ∀ π : Finset <| Finset <| Fin a, BirthCollection π →
      ‖low π‖ ≤ Z * q ^ birthRank π) :
    ‖∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        (birthMobius π : ℂ) * low π‖ ≤
      r0 * X * (max 1 <| (a : ℝ) ^ 2 * Y) ^ r0 +
        Z * ((a : ℝ) ^ 2 * q) ^ r0 / (1 - (a : ℝ) ^ 2 * q) := by
  set 𝒞 := Finset.univ.powerset.powerset.filter
    fun π : Finset <| Finset <| Fin a => BirthCollection π with h𝒞
  set M := max 1 <| (a : ℝ) ^ 2 * Y with hM
  set V := (a : ℝ) ^ 2 * q with hVdef
  let f : ℕ → ℝ := fun r => if r < r0 then X * Y ^ r else Z * q ^ r
  have hf0 : ∀ r, 0 ≤ f r := by
    intro r
    simp only [f]
    split_ifs
    · exact mul_nonneg hX <| pow_nonneg hY _
    · exact mul_nonneg hZ <| pow_nonneg hq _
  have hterm : ∀ π ∈ 𝒞, ‖(birthMobius π : ℂ) * low π‖ ≤
      ((birthMobius π).natAbs : ℝ) * f (birthRank π) := by
    intro π hπ
    have hbc : BirthCollection π := (Finset.mem_filter.mp hπ).2
    rw [norm_mul, norm_birthMobius]
    apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
    simp only [f]
    split_ifs with h
    · exact hlow π hbc h
    · exact hhigh π hbc
  set t := 𝒞.image birthRank with ht
  have hfib : ∑ π ∈ 𝒞, ((birthMobius π).natAbs : ℝ) * f (birthRank π) =
      ∑ r ∈ t, (∑ π ∈ 𝒞.filter fun π => birthRank π = r,
        ((birthMobius π).natAbs : ℝ)) * f r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒞) (t := t) (g := birthRank)
      fun π hπ => Finset.mem_image_of_mem _ hπ]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π hπ
    rw [(Finset.mem_filter.mp hπ).2]
  have hcount : ∀ r, ∑ π ∈ 𝒞.filter fun π => birthRank π = r,
      ((birthMobius π).natAbs : ℝ) ≤ (a : ℝ) ^ (2 * r) := fun r => rank_coefficient_real a r
  have hM1 : 1 ≤ M := le_max_left _ _
  have hlowsum : ∑ r ∈ t.filter (· < r0), (a : ℝ) ^ (2 * r) * f r ≤ r0 * X * M ^ r0 := by
    have hle : ∀ r ∈ t.filter (· < r0), (a : ℝ) ^ (2 * r) * f r ≤ X * M ^ r0 := by
      intro r hr
      have hr0 : r < r0 := (Finset.mem_filter.mp hr).2
      have hfr : f r = X * Y ^ r := ite_eq_left hr0
      rw [hfr]
      calc (a : ℝ) ^ (2 * r) * (X * Y ^ r) = X * ((a : ℝ) ^ 2 * Y) ^ r := by
            rw [pow_mul, mul_pow]; ring
        _ ≤ X * M ^ r := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)
              (le_max_right _ _) r) hX
        _ ≤ X * M ^ r0 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hr0.le) hX
    have hcard : (t.filter (· < r0)).card ≤ r0 := by
      calc (t.filter (· < r0)).card ≤ (Finset.range r0).card := by
            apply Finset.card_le_card
            intro r hr
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        _ = r0 := Finset.card_range r0
    calc ∑ r ∈ t.filter (· < r0), (a : ℝ) ^ (2 * r) * f r
        ≤ (t.filter (· < r0)).card • (X * M ^ r0) := Finset.sum_le_card_nsmul _ _ _ hle
      _ = ((t.filter (· < r0)).card : ℝ) * (X * M ^ r0) := nsmul_eq_mul _ _
      _ ≤ (r0 : ℝ) * (X * M ^ r0) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          <| mul_nonneg hX <| pow_nonneg (by linarith) _
      _ = r0 * X * M ^ r0 := by ring
  have hV0 : 0 ≤ V := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hq
  have hhighsum : ∑ r ∈ t.filter fun r => ¬ r < r0, (a : ℝ) ^ (2 * r) * f r ≤
      Z * V ^ r0 / (1 - V) := by
    have heq : ∀ r ∈ t.filter fun r => ¬ r < r0, (a : ℝ) ^ (2 * r) * f r = Z * V ^ r := by
      intro r hr
      have hr0 : ¬ r < r0 := (Finset.mem_filter.mp hr).2
      have hfr : f r = Z * q ^ r := ite_eq_right hr0
      rw [hfr, hVdef, pow_mul, mul_pow]
      ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hZ
    calc ∑ r ∈ t.filter fun r => ¬ r < r0, V ^ r
        ≤ ∑ r ∈ Finset.Ico r0 <| t.sup id + 1, V ^ r := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr
            have hr' := Finset.mem_filter.mp hr
            apply Finset.mem_Ico.mpr
            refine ⟨Nat.le_of_not_lt hr'.2, Nat.lt_succ_of_le ?_⟩
            exact Finset.le_sup (f := id) hr'.1
          · intro r _ _
            exact pow_nonneg hV0 r
      _ ≤ V ^ r0 / (1 - V) := geom_sum_Ico_le_of_lt_one hV0 hV
  calc ‖∑ π ∈ 𝒞, (birthMobius π : ℂ) * low π‖
      ≤ ∑ π ∈ 𝒞, ‖(birthMobius π : ℂ) * low π‖ := norm_sum_le _ _
    _ ≤ ∑ π ∈ 𝒞, ((birthMobius π).natAbs : ℝ) * f (birthRank π) := Finset.sum_le_sum hterm
    _ = _ := hfib
    _ ≤ ∑ r ∈ t, (a : ℝ) ^ (2 * r) * f r :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hcount r) <| hf0 r
    _ = ∑ r ∈ t.filter (· < r0), (a : ℝ) ^ (2 * r) * f r +
          ∑ r ∈ t.filter fun r => ¬ r < r0, (a : ℝ) ^ (2 * r) * f r :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := add_le_add hlowsum hhighsum

end Erdos821.P3Restore
