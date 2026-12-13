module
public import ImprovedExponents.Power.Charge

/-! The two complementary potentials. For a residual threshold `r`, the
lookup pays for paths *below* it (`x ≤ 1`); the cache pays for paths at or
above it (`y ≥ 1`). Encoding needs only the unweighted rank. -/
@[expose] public section
namespace ImprovedExponents.Power.Fit
open Finset

variable {s : Code} {n w q : ℕ} (h : Fit s n w q)
include h

theorem get_bound (k r : ℕ) :
    (getT s k r:ℝ) ≤ 40 + poly s k * ((q*h.x^s.t)^k / h.x^r) := by
  have hx := h.xp
  have hq := h.qpos
  induction k generalizing r with
  | zero => rw [getT];push_cast;exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have hp : 1 ≤ (q*h.x^s.t)^(k+1) / h.x^r := by
      rw [one_le_div (by positivity)];exact (pow_le_one₀ hx.le h.xs).trans (one_le_pow₀ h.atLeast)
    rw [getT]
    split
    · push_cast;exact le_add_of_nonneg_right (by positivity)
    refine amort hp (D := 1) (by simpa) (R := peak s fun l => getT s k (r-s.deg l))
      (by unfold calcCharge;have := query_tax s k;omega) ?_
    have ha : (range s.a).Nonempty := nonempty_range_iff.mpr h.apos.ne'
    obtain ⟨i,_,ei⟩ := exists_mem_eq_sup _ ha fun i =>
      (range s.a).sup fun j => ∑ l ∈ s.terms i j, getT s k (r-s.deg l)
    obtain ⟨j,_,ej⟩ := exists_mem_eq_sup _ ha fun j => ∑ l ∈ s.terms i j, getT s k (r-s.deg l)
    rw [peak,ei,ej,pow_succ,mul_div_right_comm,← mul_assoc (poly s k:ℝ)]
    refine children (by positivity) (filter_subset ..) (h.find i j) fun l _ => ?_
    by_cases he : s.deg l ≤ r
    · refine (ih _).trans_eq ?_
      rw [← Nat.sub_add_cancel he, pow_add h.x (r-s.deg l),Nat.add_sub_cancel]
      field_simp
    · have ht : getT s k (r-s.deg l) = 40 := by rw [Nat.sub_eq_zero_of_le (by omega)];cases k <;> simp [getT]
      rw [ht];push_cast;exact le_add_of_nonneg_right (by positivity)

theorem cache_bound (k r : ℕ) : (dpT s k r:ℝ) ≤ 40 + poly s k * (h.B^k / h.y^r) := by
  have hy := h.yb
  have hp : 0 < h.y := by linarith
  have hb : 0 < h.B := lt_of_lt_of_le (by positivity) h.cutoff
  induction k generalizing r with
  | zero => rw [dpT];push_cast;exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    rw [dpT]
    split
    · push_cast;exact le_add_of_nonneg_right (by positivity)
    rename_i he
    have hg : 1 ≤ h.B^(k+1) / h.y^r := by
      rw [one_le_div (by positivity)]
      refine le_trans (pow_le_pow_right₀ hy (le_of_not_gt he)) ?_
      rw [pow_mul];gcongr;exact h.cutoff
    refine amort hg (D := Power.square s k r) ?_ (R := ∑ l ∈ range s.r, dpT s k (r-s.deg l)) ?_ ?_
    · unfold Power.square;split
      · subst r;rw [pow_zero,div_one,Nat.cast_pow,Nat.cast_pow];gcongr;exact h.square
      simpa
    · rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
      have := dp_tax s k r h.apos;omega
    rw [pow_succ,mul_div_right_comm,← mul_assoc (poly s k:ℝ)]
    refine children (by positivity) (Subset.refl _) h.prep fun l _ => (ih _).trans ?_
    rw [mul_assoc (poly s k:ℝ) _ (h.y^_)]
    gcongr
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    gcongr
    rw [← pow_add];exact pow_le_pow_right₀ hy (by omega)

theorem E_ge : 1 ≤ h.E := le_trans (by exact_mod_cast Nat.mul_pos h.apos h.dpos) h.input

theorem enc_bound (k : ℕ) : (encT s k:ℝ) ≤ 40 + poly s k * h.E^k := by
  have he := h.E_ge
  induction k with
  | zero => simp [encT];linarith [Nat.cast_nonneg (α := ℝ) (poly s 0)]
  | succ k ih =>
    refine amort (one_le_pow₀ he) (D := (s.a*s.d)^k) ?_ (R := s.r*encT s k) ?_ ?_
    · rw [Nat.cast_pow,Nat.cast_mul];exact (pow_le_pow_left₀ (by positivity) h.input _).trans
        (pow_le_pow_right₀ he (by omega))
    · rw [encT];have := enc_tax s k h.apos h.dpos;ring_nf at this ⊢;omega
    rw [Nat.cast_mul,pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)) ?_
    rw [mul_add,mul_comm _ 40,mul_comm _ (poly s k*_ : ℝ),mul_assoc (poly s k:ℝ)]
    gcongr;exact h.rank
end ImprovedExponents.Power.Fit
