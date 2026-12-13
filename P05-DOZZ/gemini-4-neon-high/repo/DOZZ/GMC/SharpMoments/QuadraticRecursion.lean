/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Quadratic small-deviation recursions -/

@[expose] public section

open Filter Topology

namespace DOZZ.Proofs

/-- If an antitone nonnegative function satisfies a quadratic recursion with vanishing error and
is eventually below `L` with `L * B < 1`, then it tends to zero. -/
theorem quadRec_tendsto_zero
    (G a : ℝ → ℝ) (hG : Antitone G) (hG0 : ∀ x, 0 ≤ G x)
    (κ c₀ B x₀ L : ℝ) (hκ : 0 < κ) (hB : 0 < B) (hL : L * B < 1)
    (ha : Tendsto a atTop (𝓝 0))
    (hrec : ∀ x, x₀ ≤ x → G x ≤ a x + B * G (κ * x - c₀) ^ 2)
    (hsmall : ∀ᶠ x in atTop, G x ≤ L) :
    Tendsto G atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range G) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hG0 x⟩
  have htend := tendsto_atTop_ciInf hG hbdd
  set g : ℝ := ⨅ x, G x
  have hgL : g ≤ L := by obtain ⟨x, hx⟩ := hsmall.exists; exact (ciInf_le hbdd x).trans hx
  have hlin : Tendsto (fun x : ℝ => κ * x - c₀) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c₀) (tendsto_id.const_mul_atTop hκ)
  have hineq : g ≤ 0 + B * g ^ 2 :=
    le_of_tendsto_of_tendsto htend (ha.add (((htend.comp hlin).pow 2).const_mul B))
      (eventually_atTop.2 ⟨x₀, hrec⟩)
  have hg_zero : g = 0 := le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left hgL hB.le]) (le_ciInf hG0)
  rwa [hg_zero] at htend

/-- A quadratic recursion with a Gaussian error term and contraction ratio above one half
upgrades decay to zero into stretched-exponential decay. -/
theorem quadRec_stretched_exp
    (G : ℝ → ℝ) (hG : Antitone G) (hG0 : ∀ x, 0 ≤ G x)
    (hlim : Tendsto G atTop (𝓝 0))
    (κ c₀ A B c x₀ : ℝ) (hκ : 1 / 2 < κ) (hκ1 : κ < 1) (hA : 0 ≤ A) (hB : 0 < B)
    (hc : 0 < c)
    (hrec : ∀ x, x₀ ≤ x → G x ≤ A * Real.exp (-c * x ^ 2) + B * G (κ * x - c₀) ^ 2) :
    ∃ C d β : ℝ, 0 < d ∧ 1 < β ∧ ∀ x, 0 ≤ x → G x ≤ C * Real.exp (-d * x ^ β) := by
  set k := (κ + 1 / 2) / 2
  have hk0 : 0 < k := by dsimp [k]; linarith
  have hk1 : k < 1 := by dsimp [k]; linarith
  have hkκ : k < κ := by dsimp [k]; linarith
  obtain ⟨β, ⟨hβk, hβ2⟩, hβ1⟩ :=
    ((((continuousAt_const.mul (Real.continuousAt_const_rpow hk0.ne')).eventually
      (lt_mem_nhds (by simp only [Real.rpow_one]; dsimp [k]; linarith : (1 : ℝ) < 2 * k ^ (1 : ℝ)))).and
      (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
  set h := 2 * k ^ β - 1; set ℓ := max 1 (2 * B)
  have hh : 0 < h := sub_pos.mpr hβk
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB' : B * Real.exp (-ℓ) ≤ 1 / 2 := by
    have hℓ2 : 2 * B ≤ ℓ := le_max_right _ _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos ℓ)]
    linarith [Real.add_one_le_exp ℓ]
  obtain ⟨Y, ⟨hY1, hY2, hY3, hY4⟩, hGY⟩ :=
    (((eventually_ge_atTop (max x₀ (|c₀| / (κ - k)))).and ((eventually_ge_atTop (1 : ℝ)).and
      ((eventually_ge_atTop (2 * ℓ / (c * h))).and (eventually_ge_atTop (4 * A / c))))).and
      (hlim.eventually (eventually_lt_nhds (Real.exp_pos (-(ℓ / h)))))).exists
  set Z := Y / k
  have hY0 : 0 < Y := one_pos.trans_le hY2
  have hZ0 : 0 < Z := div_pos hY0 hk0
  have hYZ : k * Z = Y := mul_div_cancel₀ Y hk0.ne'
  have hYZ' : Y ≤ Z := hYZ ▸ mul_le_of_le_one_left hZ0.le hk1.le
  have hZ1 : 1 ≤ Z := hY2.trans hYZ'
  have hZβ0 : 0 < Z ^ β := Real.rpow_pos_of_pos hZ0 β
  set d := ℓ / (h * Z ^ β)
  have hd : 0 < d := div_pos hℓ0 (mul_pos hh hZβ0)
  have hdZ : d * Z ^ β = ℓ / h := by dsimp [d]; field_simp
  have hdc : d ≤ c / 2 := by
    have h1 := (div_le_iff₀ (mul_pos hc hh)).1 hY3
    have h2 : Y ≤ Z ^ β := hYZ'.trans (Real.self_le_rpow_of_one_le hZ1 hβ1.le)
    rw [show d = ℓ / (h * Z ^ β) from rfl, div_le_iff₀ (mul_pos hh hZβ0)]
    nlinarith [mul_pos hc hh]
  have hAZ : A * Real.exp (-(c / 2) * Z ^ 2) ≤ 1 / 2 := by
    have h1 := (div_le_iff₀ hc).1 (hY4.trans hYZ')
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (c / 2 * Z ^ 2), show Z ≤ Z ^ 2 by nlinarith]
  have hshift (x : ℝ) (hx : Y ≤ x) : G x ≤ A * Real.exp (-c * x ^ 2) + B * G (k * x) ^ 2 := by
    have h1 : |c₀| ≤ x * (κ - k) := (div_le_iff₀ (sub_pos.2 hkκ)).1 ((le_max_right _ _).trans (hY1.trans hx))
    have h2 : G (κ * x - c₀) ≤ G (k * x) := hG (by linarith [le_abs_self c₀])
    linarith [hrec x ((le_max_left _ _).trans (hY1.trans hx)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 _) h2 2) hB.le]
  have hbase (x : ℝ) (hYx : Y ≤ x) (hxZ : x ≤ Z) : G x ≤ Real.exp (-d * x ^ β) :=
    (hG hYx).trans <| hGY.le.trans <| Real.exp_le_exp.2 <| by
      rw [show -(ℓ / h) = -d * Z ^ β by rw [neg_mul, hdZ]]
      nlinarith [Real.rpow_le_rpow (hY0.le.trans hYx) hxZ (by linarith : 0 ≤ β)]
  have hcore (x : ℝ) (hx : Y ≤ x) : G x ≤ Real.exp (-d * x ^ β) := by
    have key : ∀ n : ℕ, ∀ y, Y ≤ y → y ≤ Z * k⁻¹ ^ n → G y ≤ Real.exp (-d * y ^ β) := fun n => by
      induction n with
      | zero => intro y hYy hyZ; exact hbase y hYy (by simpa using hyZ)
      | succ n ih =>
        intro y hYy hyZ
        by_cases hyZ' : y ≤ Z
        · exact hbase y hYy hyZ'
        · have hZy : Z ≤ y := (not_le.1 hyZ').le
          have hGky : G (k * y) ≤ Real.exp (-d * (k * y) ^ β) := ih (k * y)
            (hYZ ▸ mul_le_mul_of_nonneg_left hZy hk0.le)
            ((mul_le_mul_of_nonneg_left hyZ hk0.le).trans_eq (by rw [pow_succ]; field_simp))
          have hsq : B * Real.exp (-d * (k * y) ^ β) ^ 2 ≤ 1 / 2 * Real.exp (-d * y ^ β) := by
            have he1 : Real.exp (-d * (k * y) ^ β) ^ 2 = Real.exp (-d * y ^ β) * Real.exp (-(h * d * y ^ β)) := by
              rw [Real.mul_rpow hk0.le (hZ0.le.trans hZy), pow_two, ← Real.exp_add, ← Real.exp_add]
              congr 1; dsimp [h]; ring
            have he2 : Real.exp (-(h * d * y ^ β)) ≤ Real.exp (-ℓ) := Real.exp_le_exp.2 <| by
              have hhd : h * d * Z ^ β = ℓ := by rw [mul_assoc, hdZ]; field_simp
              nlinarith [Real.rpow_le_rpow hZ0.le hZy (by linarith : 0 ≤ β), mul_pos hh hd]
            rw [he1]
            calc _ ≤ B * (Real.exp (-d * y ^ β) * Real.exp (-ℓ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2 (Real.exp_nonneg _)) hB.le
              _ = (B * Real.exp (-ℓ)) * Real.exp (-d * y ^ β) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hB' (Real.exp_nonneg _)
          have hgauss : A * Real.exp (-c * y ^ 2) ≤ 1 / 2 * Real.exp (-d * y ^ β) := by
            have hyβ : y ^ β ≤ y ^ 2 := by simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (hZ1.trans hZy) hβ2.le
            have h2 : d * y ^ β ≤ c / 2 * y ^ 2 :=
              (mul_le_mul_of_nonneg_left hyβ hd.le).trans (mul_le_mul_of_nonneg_right hdc (sq_nonneg y))
            have h3 : c / 2 * Z ^ 2 ≤ c / 2 * y ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ0.le hZy 2) (by positivity)
            have h4 : Real.exp (-c * y ^ 2) ≤ Real.exp (-(c / 2) * Z ^ 2) * Real.exp (-d * y ^ β) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
            calc _ ≤ A * (Real.exp (-(c / 2) * Z ^ 2) * Real.exp (-d * y ^ β)) := mul_le_mul_of_nonneg_left h4 hA
              _ = (A * Real.exp (-(c / 2) * Z ^ 2)) * Real.exp (-d * y ^ β) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hAZ (Real.exp_nonneg _)
          linarith [hshift y hYy, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 _) hGky 2) hB.le]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / Z) ((one_lt_inv₀ hk0).2 hk1)
    exact key n x hx (by linarith [(div_lt_iff₀ hZ0).1 hn])
  refine ⟨max 1 (G 0 * Real.exp (d * Y ^ β)), d, β, hd, hβ1, fun x hx => ?_⟩
  by_cases hxY : Y ≤ x
  · exact (hcore x hxY).trans <| by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (G 0 * Real.exp (d * Y ^ β))) (Real.exp_nonneg (-d * x ^ β))
  · have h3 : Real.exp (-d * Y ^ β) ≤ Real.exp (-d * x ^ β) :=
      Real.exp_le_exp.2 (by nlinarith [Real.rpow_le_rpow hx (le_of_not_ge hxY) (by linarith : 0 ≤ β)])
    calc G x ≤ G 0 := hG hx
      _ = (G 0 * Real.exp (d * Y ^ β)) * Real.exp (-d * Y ^ β) := by
          rw [mul_assoc, ← Real.exp_add, show d * Y ^ β + -d * Y ^ β = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ max 1 (G 0 * Real.exp (d * Y ^ β)) * Real.exp (-d * x ^ β) :=
          mul_le_mul (le_max_right _ _) h3 (Real.exp_nonneg _) (le_trans zero_le_one (le_max_left _ _))

end DOZZ.Proofs
