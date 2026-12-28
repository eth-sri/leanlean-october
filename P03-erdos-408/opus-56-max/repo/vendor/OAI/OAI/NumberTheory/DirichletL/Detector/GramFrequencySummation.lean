module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Detector.LowGramExceptional

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramFrequencySummation

local notation "O" => ActualEisensteinCubic.O

section
variable (k : O)

def frequencyNorm : ℝ := Ideal.absNorm (Ideal.span {k})

lemma frequencyNorm_nonneg : 0 ≤ frequencyNorm k := Nat.cast_nonneg _

lemma frequencyNorm_one_le (hk : k ≠ 0) : 1 ≤ frequencyNorm k := by
  unfold frequencyNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hk))

end

theorem finite_weighted_of_count {α } (E) (q : α → ℝ)
    (hq : ∀ x, 0 ≤ q x) (C d H : ℝ) (hC : 0 ≤ C) (hd : d ≤ 1) (hH : 0 < H)
    (hcount : ∀ F : Finset α, F ⊆ E → ∀ R : ℝ, 0 < R →
      (∀ x ∈ F, q x ≤ R) → (F.card : ℝ) ≤ C * R ^ d) :
    ∑ x ∈ E, (1 + q x / H) ^ (-2 : ℝ) ≤ 4 * C * H ^ d := by
  have hex (x : α) : ∃ n : ℕ, (2:ℝ)^n ≤ 1 + q x / H ∧
      1 + q x / H < 2^(n+1) :=
    exists_nat_pow_near (by linarith [div_nonneg (hq x) hH.le]) (by norm_num)
  let bin (x : α) : ℕ := Classical.choose (hex x)
  have hlo (x : α) : 2^ bin x ≤ 1 + q x / H := by grind
  have hhi (x : α) : 1 + q x / H < 2^(bin x+1) := by grind
  have hbin (n : ℕ) :
      ∑ x ∈ E.filter (fun x => bin x = n), (1 + q x / H) ^ (-2 : ℝ) ≤
        2*C*H^d * (1/2)^n := by
    let F := E.filter (fun x => bin x = n)
    have hweight (x : α) (hx : x∈F) : (1+q x/H)^(-2:ℝ) ≤ (1/4:ℝ)^n := by
      have hl := hlo x
      rw [(Finset.mem_filter.mp hx).2] at hl
      apply (Real.rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num)).trans_eq
      rw [Real.rpow_neg (by positivity), Real.rpow_two, ← pow_mul, Nat.mul_comm, pow_mul, ← inv_pow]
      norm_num
    have hp : (2^(n+1))^d ≤ (2:ℝ)^(n+1) :=
      Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) hd
    calc
      _ ≤ (F.card:ℝ)*(1/4:ℝ)^n := by
        apply (Finset.sum_le_sum hweight).trans_eq
        simp
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (show (F.card:ℝ) ≤ C * ((2:ℝ)^(n+1)*H)^d by
            apply hcount F (Finset.filter_subset _ _) _ (by positivity)
            intro x hx
            have hh := hhi x
            rw [(Finset.mem_filter.mp hx).2] at hh
            exact (div_le_iff₀ hH).mp (by linarith)) (by positivity)
      _ ≤ C*((2:ℝ)^(n+1)*H^d) *(1/4:ℝ)^n := by
        rw [Real.mul_rpow (by positivity) hH.le]
        gcongr
      _ = 2*C*H^d *((2:ℝ)^n*(1/4:ℝ)^n) := by ring
      _ = _ := by rw [←mul_pow]; norm_num
  rw [show ∑ x∈E,(1+q x/H)^(-2:ℝ) = ∑ n∈E.image bin, ∑ x∈E.filter (fun x=>bin x=n), (1+q x/H)^(-2:ℝ) by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩) _]
  apply (Finset.sum_le_sum (fun n _=>hbin n)).trans
  apply (Summable.sum_le_tsum _ (by intro n _; positivity) ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1/2:ℝ)<1)).mul_left (2*C*H^d))).trans_eq
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num)
    (by norm_num)]
  ring
