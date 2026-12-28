module

public import Erdos821.P5.MinorArcTask
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal

public section

open Filter

namespace Erdos821.P5Minor

open Erdos821.Blueprint.Analytic

lemma exp_log_dominates (δ M : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, L x ^ M ≤ Real.exp (L x ^ δ) := by
  have hL : Tendsto (fun x => L x) atTop atTop := by
    simpa [L] using Real.tendsto_log_atTop
  filter_upwards [((tendsto_exp_div_rpow_atTop (M / δ)).comp ((tendsto_rpow_atTop hδ).comp hL)).eventually_ge_atTop 1, hL.eventually_gt_atTop 0] with x hx hpos
  change 1 ≤ Real.exp (L x ^ δ) / (L x ^ δ) ^ (M / δ) at hx
  rw [show (L x ^ δ) ^ (M / δ) = L x ^ M by
      calc
        _ = _ := by
          symm
          exact Real.rpow_mul hpos.le δ (M / δ)
        _ = _ := by grind] at hx
  simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).1 hx

lemma dirichlet_approximation (α Qarg : ℝ) (hQ : 1 ≤ Qarg) :
    ∃ u : ℤ, ∃ r : ℕ, ∃ β : ℝ,
      1 ≤ r ∧ r ≤ Qarg ∧ Nat.Coprime u.natAbs r ∧
        α = u / r + β ∧ |β| ≤ r ^ (-2 : ℤ) ∧
        |β| ≤ 1 / Qarg := by
  let Q : ℕ := ⌊Qarg⌋₊
  obtain ⟨q, happrox, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α (show 0 < Q by
      have hQone : 1 ≤ Q := by
        exact (Nat.one_le_floor_iff Qarg).2 hQ
      omega)
  let u : ℤ := q.num
  let r : ℕ := q.den
  let β : ℝ := α - q
  have hrpos : 0 < r := Rat.pos q
  have hrone : 1 ≤ r := by omega
  have hrep : q = (u : ℝ) / r := by
    exact Rat.cast_def q
  have heq : α = (u : ℝ) / r + β := by
    grind
  have hdenom : r * r ≤ (Q + 1) * (r : ℝ) := mul_le_mul_of_nonneg_right (by
      have : (r : ℝ) ≤ Q := by exact_mod_cast hden
      linarith) (by positivity)
  have hrecip : 1 / ((Q + 1) * (r : ℝ)) ≤
      1 / ((r : ℝ) * (r : ℝ)) :=
    by gcongr
  have happroxQ : |β| ≤ 1 / (Q + 1) := (show |β| ≤ 1 / ((Q + 1) * (r : ℝ)) by omega).trans (one_div_le_one_div_of_le (by positivity) (by
      have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hrone
      nlinarith))
  refine ⟨u, r, β, hrone, by
      calc
        (r : ℝ) ≤ Q := by exact_mod_cast hden
        _ ≤ Qarg := by
          exact Nat.floor_le (by linarith), ?_, heq, by
              have hz : (r : ℝ) ^ (-2 : ℤ) = 1 / ((r : ℝ) * (r : ℝ)) := by
                rw [zpow_neg, zpow_ofNat, pow_two]
                simp
              grind, happroxQ.trans (one_div_lt_one_div_of_lt (by linarith) (by
                    exact Nat.lt_floor_add_one Qarg)).le⟩
  simpa [u, r] using q.reduced

lemma scaled_fraction (k u : ℤ) (r : ℕ) (hk : k ≠ 0) (hr : 0 < r) :
    ((-(u * k.sign) : ℤ) : ℝ) / ((r * k.natAbs : ℕ) : ℝ) =
      -((u : ℝ) / (r : ℝ)) / (k : ℝ) := by
  have hsign : k.sign * k = (k.natAbs : ℝ) := by
    calc
      _ = _ := by norm_cast
      _ = _ := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_self_eq_natAbs k)
      _ = (k.natAbs : ℝ) := by simp
  push_cast
  field_simp [by exact_mod_cast hk, show r ≠ 0 by positivity]
  grind

lemma large_denominator_of_minor_arc
    (C Cp Carc L H θ : ℝ) (k u : ℤ) (r : ℕ) (β)
    (hL : 1 ≤ L) (hLpos : 0 < L) (hC : 0 ≤ C)
    (hCarc : C + Cp ≤ Carc) (hH : 0 < H)
    (hk : k ≠ 0) (hkbound : |(k : ℝ)| ≤ L ^ C)
    (hr : 1 ≤ r)
    (hphase : - k * θ = u / r + β)
    (hbeta : |β| ≤ L ^ Cp / H)
    (harc : ∀ (q : ℕ) (v : ℤ), 1 ≤ q → q ≤ L ^ Carc →
      L ^ Carc / H < |θ - v / (q : ℝ)|) :
    L ^ Cp < r := by
  by_contra hnot
  have hrsmall : (r : ℝ) ≤ L ^ Cp := le_of_not_gt hnot
  let d : ℕ := r * k.natAbs
  let v : ℤ := -(u * k.sign)
  have hkabsNat : 1 ≤ k.natAbs := by
    omega
  have hkabs : (k.natAbs : ℝ) = |(k : ℝ)| := by
    simp
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hcenter : v / d =
      -(u / r) / (k : ℝ) := by
    grind [scaled_fraction]
  have htheta : θ + u / (r : ℝ) / (k : ℝ) = -β / (k : ℝ) := by
    grind
  have hdist : |θ - v / d| = |β| / |(k : ℝ)| := by
    grind
  have hbetaDiv : |β| / |(k : ℝ)| ≤ |β| := by
    apply (div_le_iff₀ (abs_pos.mpr hkR)).2
    calc
      _ = _ := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (show 1 ≤ |(k : ℝ)| by
            rw [← hkabs]
            exact_mod_cast hkabsNat) (abs_nonneg β)
  have hpowArc : L ^ Cp ≤ L ^ Carc :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hthreshold : L ^ Cp / H ≤ L ^ Carc / H :=
    by gcongr
  have hArc := harc d v (by
      dsimp [d]
      nlinarith) (by
      have hkabsbound : (k.natAbs : ℝ) ≤ L ^ C := by linarith
      have hprod : r * (k.natAbs : ℝ) ≤ L ^ Cp * L ^ C :=
        by gcongr
      have hpow : L ^ Cp * L ^ C = L ^ (Cp + C) := by
        rw [Real.rpow_add hLpos Cp C]
      have hmono : L ^ (Cp + C) ≤ L ^ Carc :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      grind)
  linarith

lemma bilinear_factor_bound
    (C A L U V r ell : ℝ)
    (hL : 9 ≤ L) (hLpos : 0 < L) (hC : 0 < C) (hA : 0 < A)
    (hU : L ^ (2 * C + 2 * A + 10) ≤ U)
    (hV : L ^ (2 * C + 2 * A + 10) ≤ V)
    (hrlo : L ^ (4 * C + 4 * A + 20) < r)
    (hrhi : r ≤ U * V / L ^ (4 * C + 4 * A + 20))
    (hell : 0 ≤ ell) (hellhi : ell ≤ 3 * L) :
    L ^ C / U * (L ^ C / V) *
      (U + (1 + V / r) * (U + r * ell)) ≤ L ^ (-2 * A) := by
  let m : ℝ := 2 * C + 2 * A
  let Cp : ℝ := 4 * C + 4 * A + 20
  have hm : 0 ≤ m := by positivity
  have hCpEq : Cp = 2 * m + 20 := by ring
  have hUEq : 2 * C + 2 * A + 10 = m + 10 := by ring
  have hVpowpos : 0 < L ^ (m + 10) := Real.rpow_pos_of_pos hLpos _
  have hUpowle : L ^ (m + 10) ≤ U := by omega
  have hVpowle : L ^ (m + 10) ≤ V := by omega
  have hUpos : 0 < U := lt_of_lt_of_le hVpowpos hUpowle
  have hVpos : 0 < V := lt_of_lt_of_le hVpowpos hVpowle
  have hRpowpos := Real.rpow_pos_of_pos hLpos Cp
  have hRpowone : 1 ≤ L ^ Cp := by
    apply Real.one_le_rpow (by linarith) (by linarith)
  have hHpos := mul_pos hUpos hVpos
  have hHbound : 0 < U * V / L ^ Cp := div_pos hHpos hRpowpos
  have hm9leCp : m + 9 ≤ Cp := by linarith
  have hm10leCp : m + 10 ≤ Cp := by linarith
  have hpowm9 : L ^ (m + 9) ≤ L ^ Cp :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hm9leCp
  have hpowm10 : L ^ (m + 10) ≤ L ^ Cp :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hm10leCp
  have hpow9le10 : L ^ (m + 9) ≤ L ^ (m + 10) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hInvUstrong : 1 / U ≤ 1 / L ^ (m + 10) :=
    one_div_le_one_div_of_le hVpowpos hUpowle
  have hInvVstrong : 1 / V ≤ 1 / L ^ (m + 10) :=
    one_div_le_one_div_of_le hVpowpos hVpowle
  have hInvU : 1 / U ≤ 1 / L ^ (m + 9) :=
    hInvUstrong.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _)
      hpow9le10)
  have hInvV : 1 / V ≤ 1 / L ^ (m + 9) :=
    hInvVstrong.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _)
      hpow9le10)
  have hInvR : 1 / r ≤ 1 / L ^ (m + 9) := by
    have hpowr : L ^ Cp ≤ r := hrlo.le
    exact (one_div_le_one_div_of_le hRpowpos hpowr).trans
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) hpowm9)
  have hRdiv : r / (U * V) ≤ 1 / L ^ Cp := by
    apply (div_le_iff₀ hHpos).2
    grind
  have hcross : r * ell / (U * V) ≤ ell / L ^ Cp := by
    calc
      r * ell / (U * V) = r / (U * V) * ell := by ring
      _ ≤ 1 / L ^ Cp * ell :=
        mul_le_mul_of_nonneg_right hRdiv hell
      _ = ell / L ^ Cp := by ring
  have hcross' : r * ell / (U * V) ≤ 3 / L ^ (m + 9) := by
    have hInvCp : 1 / L ^ Cp ≤ 1 / L ^ (m + 10) :=
      one_div_le_one_div_of_le hVpowpos hpowm10
    calc
      r * ell / (U * V) ≤ ell / L ^ Cp := hcross
      _ ≤ 3 * L / L ^ Cp :=
        div_le_div_of_nonneg_right hellhi (le_of_lt hRpowpos)
      _ = 3 * L * (1 / L ^ Cp) := by ring
      _ ≤ 3 * L * (1 / L ^ (m + 10)) :=
        mul_le_mul_of_nonneg_left hInvCp (by positivity)
      _ = 3 * L / L ^ (m + 10) := by ring
      _ = 3 / L ^ (m + 9) := by
        have hpow : L ^ (m + 10) = L ^ (m + 9) * L := by
          calc
            L ^ (m + 10) = L ^ (m + 9 + 1) := by ring
            _ = L ^ (m + 9) * L ^ (1 : ℝ) := Real.rpow_add hLpos _ _
            _ = L ^ (m + 9) * L := by simp
        grind
  have hlogterm : ell / U ≤ 3 / L ^ (m + 9) := by
    calc
      ell / U = ell * (1 / U) := by ring
      _ ≤ 3 * L * (1 / U) :=
        mul_le_mul_of_nonneg_right hellhi (by positivity)
      _ ≤ 3 * L * (1 / L ^ (m + 10)) :=
        mul_le_mul_of_nonneg_left hInvUstrong (by positivity)
      _ = 3 / L ^ (m + 9) := by
        have hpow : L ^ (m + 10) = L ^ (m + 9) * L := by
          calc
            L ^ (m + 10) = L ^ (m + 9 + 1) := by ring
            _ = L ^ (m + 9) * L ^ (1 : ℝ) := Real.rpow_add hLpos _ _
            _ = L ^ (m + 9) * L := by simp
        grind
  let B : ℝ := 2 / V + 1 / r + ell / U + r * ell / (U * V)
  have hL9 : 9 ≤ L ^ (9 : ℝ) := by
    have hpow : L = L ^ (1 : ℝ) := by simp
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (by norm_num : (1 : ℝ) ≤ 9)
    grind
  have hpowC : L ^ C * L ^ C = L ^ (2 * C) := by
    calc
      _ = _ := (Real.rpow_add hLpos C C).symm
      _ = _ := by ring
  calc
    _ = _ := by grind
    _ ≤ L ^ (2 * C) * (1 / L ^ m) :=
      mul_le_mul_of_nonneg_left (show B ≤ 1 / L ^ m by
          calc
            B ≤ _ := show B ≤ 9 / L ^ (m + 9) by grind
            _ = 1 / L ^ m * (9 / L ^ (9 : ℝ)) := by
              rw [Real.rpow_add hLpos m 9]
              field_simp
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (show 9 / L ^ (9 : ℝ) ≤ 1 by
                  apply (div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)).2
                  grind) (by positivity)
            _ = 1 / L ^ m := by ring) (by positivity)
    _ = _ := by
        rw [show L ^ m = L ^ (2 * C) * L ^ (2 * A) by rw [show m = 2 * C + 2 * A by rfl, Real.rpow_add hLpos], show -2 * A = -(2 * A) by ring, Real.rpow_neg (le_of_lt hLpos) (2 * A)]
        field_simp

end Erdos821.P5Minor

namespace Erdos821.P5Core

open Erdos821.Blueprint.Analytic

theorem minorArcTask_proof : MinorArcTask := by
  intro hbil C δ A hC hδ hA
  obtain ⟨K₀, hK₀, hbil⟩ := hbil 2 (by norm_num)
  let Cp : ℝ := 4 * C + 4 * A + 20
  let Carc : ℝ := C + Cp + 1
  have hCpHalf : Cp / 2 = 2 * C + 2 * A + 10 := by ring
  refine ⟨Carc, K₀, by positivity, hK₀, ?_⟩
  filter_upwards [Erdos821.P5Minor.exp_log_dominates δ (Cp / 2) hδ, Filter.eventually_ge_atTop (Real.exp 9)] with x hExp hx
  intro U V θ k s t a b hUexp hVexp hUV hk hkbound hs ht hsa hsb harc
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 9) hx
  have hL : 9 ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos 9) hx
    simpa [L, Real.log_exp] using hlog
  have hLpos : 0 < L x := by linarith
  have hLone : 1 ≤ L x := by linarith
  have hCpNonneg : 0 ≤ Cp := le_of_lt (by positivity)
  have hLpPos := Real.rpow_pos_of_pos hLpos Cp
  have hLpOne : 1 ≤ L x ^ Cp := Real.one_le_rpow hLone hCpNonneg
  have hPowHalf : L x ^ (2 * C + 2 * A + 10) ≤
      Real.exp (L x ^ δ) := by
    grind
  have hUlow := hPowHalf.trans hUexp
  have hVlow := hPowHalf.trans hVexp
  have hLδone : 1 ≤ L x ^ δ := Real.one_le_rpow hLone hδ.le
  have hexpOne : 1 ≤ Real.exp (L x ^ δ) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hUone : 1 ≤ U := hexpOne.trans hUexp
  have hVone : 1 ≤ V := hexpOne.trans hVexp
  have hUpos : 0 < U := by positivity
  have hVpos : 0 < V := by positivity
  let H : ℝ := U * V
  have hHpos : 0 < H := by positivity
  have hProductLow : L x ^ Cp ≤ H := by
    calc
      _ = _ := show L x ^ Cp = L x ^ (Cp / 2) * L x ^ (Cp / 2) by
          calc
            L x ^ Cp = L x ^ (Cp / 2 + Cp / 2) := by simp
            _ = L x ^ (Cp / 2) * L x ^ (Cp / 2) :=
              Real.rpow_add hLpos _ _
      _ ≤ U * V := by
        apply mul_le_mul
        · simpa [hCpHalf] using hUlow
        · simpa [hCpHalf] using hVlow
        · positivity
        · positivity
      _ = H := by rfl
  let α : ℝ := -k * θ
  obtain ⟨u, r, β, hrone, hrarg, hcoprime, hphase, hbeta, hbetaSmall⟩ :=
    Erdos821.P5Minor.dirichlet_approximation α _ (by
        apply (le_div_iff₀ hLpPos).2
        simpa using hProductLow)
  have hlarge : L x ^ Cp < (r : ℝ) :=
    Erdos821.P5Minor.large_denominator_of_minor_arc
      C Cp Carc _ H θ k u r β hLone hLpos hC.le
      (by
          dsimp [Carc]
          linarith) hHpos hk hkbound hrone hphase (by
          calc
            |β| ≤ 1 / (H / L x ^ Cp) := hbetaSmall
            _ = L x ^ Cp / H := by simp) harc
  let ell : ℝ := Real.log (2 * (r : ℝ))
  have hellNonneg : 0 ≤ ell := by
    dsimp [ell]
    apply Real.log_nonneg
    nlinarith
  have hrleH : (r : ℝ) ≤ H := by
    exact hrarg.trans (by
        apply (div_le_iff₀ hLpPos).2
        calc
          H = 1 * H := by ring
          _ ≤ L x ^ Cp * H :=
            mul_le_mul_of_nonneg_right hLpOne hHpos.le
          _ = H * L x ^ Cp := by ring)
  have hLogArgLe : 2 * (r : ℝ) ≤ 2 * x ^ 2 := by nlinarith
  have hLogMono : Real.log (2 * (r : ℝ)) ≤ Real.log (2 * x ^ 2) :=
    by gcongr
  have hLogTwo : Real.log 2 ≤ 1 := by
    calc
      _ ≤ _ :=
        Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      _ = 1 := by norm_num
  have hellBound : ell ≤ 3 * L x := by
    dsimp [ell]
    rw [show Real.log (2 * x ^ 2) = Real.log 2 + 2 * L x by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hxpos.ne'), Real.log_pow]
        simp [L]] at hLogMono
    linarith
  have hFactor :=
    Erdos821.P5Minor.bilinear_factor_bound C A _ U V _ ell
      hL hLpos hC hA hUlow hVlow (by omega)
      (by omega) hellNonneg hellBound
  have hIntervals : ∀ n ∈ s,
      U ≤ (n : ℝ) ∧ (n : ℝ) ≤ U + (2 : ℝ) * U := by
    intro n hn
    rcases hs n hn with ⟨hnlo, hnhi⟩
    exact ⟨hnlo, by linarith⟩
  have hIntervals' : ∀ n ∈ t,
      V ≤ (n : ℝ) ∧ (n : ℝ) ≤ V + (2 : ℝ) * V := by
    intro n hn
    rcases ht n hn with ⟨hnlo, hnhi⟩
    exact ⟨hnlo, by linarith⟩
  have hBilinear :=
    hbil U V U V α β u r s t a b hUone hVone hrone hcoprime hphase hbeta
      hIntervals hIntervals'
  have hsa0 : 0 ≤ ∑ n ∈ s, ‖a n‖ ^ 2 := by
    positivity
  have hsb0 : 0 ≤ ∑ n ∈ t, ‖b n‖ ^ 2 := by
    positivity
  let S : ℝ := U + (1 + V / (r : ℝ)) * (U + (r : ℝ) * ell)
  have hSnonneg : 0 ≤ S := by
    positivity
  let T : ℝ :=
    Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) *
      Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2) * Real.sqrt S
  have hTle : T ≤ L x ^ (-A) := by
    apply (sq_le_sq₀ (by positivity [T]) (by positivity)).1
    have hTidentity : T ^ 2 =
        (∑ n ∈ s, ‖a n‖ ^ 2) * (∑ n ∈ t, ‖b n‖ ^ 2) * S := by
      dsimp [T]
      rw [show (Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) *
          Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2) * Real.sqrt S) ^ 2 =
          Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) ^ 2 *
            Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2) ^ 2 * Real.sqrt S ^ 2 by ring,
        Real.sq_sqrt hsa0, Real.sq_sqrt hsb0, Real.sq_sqrt hSnonneg]
    calc
      _ = _ := hTidentity
      _ ≤ L x ^ C / U * (L x ^ C / V) * S := by
        apply mul_le_mul_of_nonneg_right
        exact mul_le_mul hsa hsb hsb0 (by positivity)
        exact hSnonneg
      _ ≤ _ := hFactor
      _ = _ := (show (L x ^ (-A)) ^ 2 = L x ^ (-2 * A) by
          rw [pow_two]
          calc
            L x ^ (-A) * L x ^ (-A) = L x ^ (-A + -A) :=
              (Real.rpow_add hLpos (-A) (-A)).symm
            _ = L x ^ (-2 * A) := by ring).symm
  calc
    ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * e (α * n * v)‖ ≤ K₀ * T := by
      simpa [T, mul_assoc] using hBilinear
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hTle hK₀.le
