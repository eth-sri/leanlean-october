module

public import Erdos408.Extraction.Unsmooth
public import Erdos408.OneSided.Bands
public import Erdos408.OneSided.Analysis.Divisor
public import Erdos408.TwoSided.Setup

/-!
# Pointwise bounds for the constant part

The size facts of `blueprint/two_sided_correlation.md` §2 used in S19, in the form needed
there.

* U6: `|C_B / V| ≤ (2L)^{d+1}/v₋ ≤ L^{d+3}`.
* The primes of a divisor model exceed `k ≤ L^{C_m}`, so its support is coprime to `k`.
-/

public section

namespace Erdos408.TwoSided.ConstHigh

open Filter Finset

/-- **U6.** Eventually `|C_B / V| ≤ L^{d+3}` for admissible slots, `|B| ≤ 1` and `V ≥ v₋`:
`|C_B| ≤ (∑_{p ≤ x} 1/p)^{d+1} ≤ (2L)^{d+1}`. -/
theorem eventually_abs_slotMean_div_le (c vlo) (d) (hc : 0 < c) (hvlo : 0 < vlo) :
    ∀ᶠ x : ℝ in atTop, ∀ (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
      AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) → ∀ V : ℝ, vlo ≤ V →
        |slotMean x u v Bc / V| ≤ Real.log x ^ ((d + 3 : ℕ) : ℝ) := by
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop
      |>.eventually_ge_atTop (2 ^ (d + 1) / vlo)] with x hx hL1 hL2
  intro u v Bc hsl hB V hV
  simp only [Function.comp_apply] at hL2
  set L := Real.log x with hL
  have hC := Unsmooth.abs_slotMean_le hx (fun i => le_trans (by positivity) (hsl.1 i)) (by
      have : 0 ≤ c / logLog x ^ 20 := by positivity
      linarith [hsl.2]) hB
  -- `∑_{p ≤ x} 1/p ≤ 1 + log x ≤ 2L`
  have hV0 : 0 < V := by linarith
  rw [abs_div, abs_of_pos hV0, div_le_iff₀ hV0, Real.rpow_natCast]
  calc _ ≤ _ :=
        hC.trans (pow_le_pow_left₀ (by positivity) (by
            have hsub : primesIoc 1 x ⊆ Icc 1 ⌊x⌋₊ := by
              intro p hp
              obtain ⟨hpr, hpx⟩ := mem_primesIoc_one.1 hp
              exact mem_Icc.2 ⟨hpr.one_lt.le, Nat.le_floor hpx⟩
            calc _ ≤ _ := by
                  simp_rw [one_div]
                  gcongr
              _ ≤ _ := OneSided.sum_Icc_inv_le _
              _ ≤ 1 + L := by
                  have h0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.2 hx.le
                  linarith [Real.log_le_log h0 (Nat.floor_le (by linarith))]
              _ ≤ 2 * L := by linarith) _)
    _ = 2 ^ (d + 1) / vlo * L ^ (d + 1) * vlo := by field_simp; ring
    _ ≤ L ^ 2 * L ^ (d + 1) * V := by gcongr
    _ = L ^ (d + 3) * V := by ring

variable {c₀ C₀ vlo vhi x : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ} {big : Finset ι} (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big)
include c₀ C₀ vlo vhi big hadm

/-- The primes of a small group lie in `[exp(L^{0.27}), exp(L^{0.36})]`. -/
theorem mem_smallGroup_bounds
    {gs } (hgs : gs ∉ big) :
    ∀ p ∈ P gs, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      p ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) := fun _ hp =>
  mem_primesIcc.1 (hadm.2.2.2.2.2.2.1 gs hgs hp)

/-- Every active or band prime is at least `exp(L^{1/10})`. -/
theorem exp_le_of_mem_active_or_band {K₀ : ℕ} {CN alo ahi : ℝ} {r : ℕ}
    {a : Fin r → ℝ} (hin : InertAdmissible K₀ CN alo ahi x a) (halo : 1 / 10 ≤ alo)
    (hL : 1 ≤ Real.log x) {p : ℕ} (hp : p ∈ Finset.univ.biUnion P ∨ ∃ i, p ∈ band x (a i)) :
    Real.exp (Real.log x ^ (1 / 10 : ℝ)) ≤ p := by
  have hpow : ∀ e : ℝ, 1 / 10 ≤ e →
      Real.exp (Real.log x ^ (1 / 10 : ℝ)) ≤ Real.exp (Real.log x ^ e) := fun e he =>
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL he)
  rcases hp with hp | ⟨i, hp⟩
  · obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
    by_cases hg : g ∈ big
    · have := (mem_primesIcc.1 (hadm.2.2.2.2.2.2.2.1 g hg hpg)).2.1
      exact (hpow 0.39 (by norm_num)).trans this
    · exact (hpow 0.27 (by norm_num)).trans (mem_smallGroup_bounds hadm hg p hpg).2.1
  · exact (hpow _ (halo.trans (hin.2.1 i).1)).trans (OneSided.exp_le_of_mem_band hp)
