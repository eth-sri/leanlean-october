/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.HypersurfaceRankRoots
public import CCDN.Determinant.HypersurfaceDeterminantRank
import CCDN.AuxiliaryPolynomial.HypersurfaceRankProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A single cutoff for affine, projective and congruence auxiliaries.
The weight saving uses the leading term in the kernel dimension. For
coefficient height we can afford to use just a quarter of that term. -/

@[expose] public section
namespace CCDN
noncomputable section
open Real

private lemma rank_estimate {r d M D U K a w l q T : ℝ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hM : 2 * (r+1) * d ≤ M) (hD : 0 < D)
    (hU : D * (M-d) ≤ U) (hU' : U ≤ 2 * D * M)
    (hK : M ≤ d * (r+1) * (K+1)) (hw : 0 ≤ w) (hwa : w ≤ a) (hl : 0 ≤ l)
    (ha : d*a ≤ D*M) (hq : q ≤ D*M)
    (hc : U*T + K*(r+1)*l + (M+d*K)/(r+2)*(r+1)*w ≤
      (r+1) * (r*U + M*a + (r+1)*q)) :
    D*T ≤ (r+1)*a - w - l/(4*d) + D * (5 * (r+2)^2) := by
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < d := by linarith
  have hM2 : 2*d ≤ M := by nlinarith
  have hU0 : 0 < U := lt_of_lt_of_le (mul_pos hD (by linarith)) hU
  have hDM : D*M ≤ 2*U := by nlinarith
  have hk : U * (l/(4*d)) ≤ D * (K*(r+1)*l) := by
    have h : U ≤ D * K * (r+1) * (4*d) := by
      linarith only [hU', mul_le_mul_of_nonneg_left hM hD.le, mul_le_mul_of_nonneg_left hK hD.le]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h hl]
  have hw' : M*w - 2*U ≤ (M+d*K)/(r+2)*(r+1)*w := by
    have h : M - d ≤ (M+d*K)/(r+2)*(r+1) := by
      field_simp
      linarith
    linarith only [mul_le_mul_of_nonneg_right h hw, mul_le_mul_of_nonneg_left hwa hd0.le, ha, hDM]
  let A := (r+1)*a - w
  have hA : 0 ≤ A := by dsimp [A]; nlinarith
  have hb : D * (M*A) ≤ U*A + D * ((r+1)*(2*U)) := by
    have : d*A ≤ (r+1)*(2*U) := by
      dsimp only [A]
      linarith only [mul_nonneg hd0.le hw, mul_le_mul_of_nonneg_left (ha.trans hDM)
        (show 0 ≤ r+1 by linarith)]
    linarith only [mul_le_mul_of_nonneg_right hU hA, mul_le_mul_of_nonneg_left this hD.le]
  have ht : U*T + K*(r+1)*l ≤ M*A + U*(4*(r+2)^2) := by
    dsimp only [A]
    linarith only [hc, hw', mul_le_mul_of_nonneg_left (hq.trans hDM) (sq_nonneg (r+1)),
      mul_nonneg (sq_nonneg r) hU0.le, mul_nonneg hr0.le hU0.le, hU0]
  apply le_of_mul_le_mul_left _ hU0
  change U * (D*T) ≤ U * (A - l/(4*d) + _)
  linarith only [hk, hb, mul_le_mul_of_nonneg_left ht hD.le,
    mul_nonneg (sq_nonneg r) (mul_pos hU0 hD).le,
    mul_nonneg hr0.le (mul_pos hU0 hD).le, mul_pos hU0 hD]

def rankGap (r : ℕ) (E T : ℝ) :=
  (E + T + 5 * (r+2 : ℝ)^2 + log r.factorial) / r

def cutoffConstant (r : ℕ) (E T : ℝ) :=
  2 * (r+1 : ℝ) + 2 * exp (rankGap r E T) + 1

theorem cutoffConstant_one_le (r : ℕ) (E T : ℝ) : 1 ≤ cutoffConstant r E T :=
  le_add_of_nonneg_left (by positivity)

private theorem rank_choice {r d : ℕ} (hr : 0 < r) (hd : 0 < d) {X : ℝ}
    (hX : 1 ≤ X) (E T : ℝ) :
    ∃ M : ℕ, 2 * (r+1 : ℝ) * d * X ≤ M ∧
      (M : ℝ) ≤ cutoffConstant r E T * (d : ℝ) ^ (4 - 1/(r : ℝ)) * X ∧
      ∀ s : ℕ, s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M →
        E + T + 5 * (r+2 : ℝ)^2 + r * (4 * log d + log X) < log s := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by positivity
  have hX0 : 0 < X := by linarith
  let L := (d : ℝ) ^ (4 - 1/(r : ℝ)) * X
  have hL : d * X ≤ L := by
    apply mul_le_mul_of_nonneg_right _ hX0.le
    simpa using rpow_le_rpow_of_exponent_le hd1
      (by linarith [(div_le_one hr0).mpr hr1] : 1 ≤ 4 - 1/(r : ℝ))
  have hL1 := (one_le_mul_of_one_le_of_one_le hd1 hX).trans hL
  let a := rankGap r E T
  let y := (2*(r+1 : ℝ) + 2*exp a)*L
  have hy : 0 ≤ y := by unfold y; positivity
  let M := ⌊y⌋₊+1
  have hyM : y < M := by simpa [M] using Nat.lt_floor_add_one y
  have hM : 2 * (r+1 : ℝ) * d * X ≤ M := by
    rw [mul_assoc _ (d : ℝ)]
    apply le_trans _ hyM.le
    exact mul_le_mul (by linarith [exp_pos a]) hL (by positivity) (by positivity)
  refine ⟨M, hM, ?_, fun s hs => ?_⟩
  · rw [mul_assoc, cutoffConstant, add_mul, one_mul]
    change (M : ℝ) ≤ y + L
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hy]
  have hM2 : 2*(d : ℝ) ≤ M := by
    nlinarith [le_mul_of_one_le_right (show 0 ≤ 2*(r+1 : ℝ)*d by positivity) hX]
  have hdM : d ≤ M := by exact_mod_cast (show (d : ℝ) ≤ M by linarith)
  have hS : d * (exp a * L)^r < (s : ℝ) * r.factorial := by
    apply lt_of_lt_of_le _ ((div_le_iff₀ (by positivity)).mp
      (hypersurface_rank_power_bounds hdM hs).1)
    gcongr
    unfold y at hyM
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (show 0 ≤ L by linarith)]
  have hs0 : 0 < s := lt_of_lt_of_le (Nat.mul_pos hd (Nat.choose_pos (by omega)))
    (hypersurface_rank_binomial_bounds hdM hs).1
  have h := log_lt_log (by positivity) hS
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_exp, log_mul (by positivity : (s : ℝ) ≠ 0) (by positivity)] at h
  unfold L at h
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at h
  unfold a rankGap at h
  field_simp at h
  linarith

private theorem rank_gap {r d M s : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hM : 2 * (r+1 : ℝ) * d ≤ M)
    (hs : s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M)
    {a w l q c E : ℝ} (hw : 0 ≤ w) (hwa : w ≤ a) (hl : 0 ≤ l)
    (ha : d*a ≤ (d : ℝ)^(1/(r : ℝ))*M) (hq : q ≤ (d : ℝ)^(1/(r : ℝ))*M)
    (hc : (r.factorial : ℝ)^(1/(r : ℝ))/(r+1 : ℝ) * (s : ℝ)^(1+1/(r : ℝ)) *
        (log s - r * (4*log d + c) - E) +
      ((r.factorial : ℝ)^(1/(r : ℝ))*r/(r+1 : ℝ) * (s : ℝ)^(1+1/(r : ℝ)) - (r+1 : ℝ)*s)*q ≤
      s*log s + s*M*a - (s*M+d*((r+1+(M-d)).choose (M-d) : ℝ))/(r+2 : ℝ)*w -
        (r+1+(M-d)).choose (M-d) * l) :
    (d : ℝ)^(1/(r : ℝ)) * (log s - r*(4*log d + c) - E + r*q) ≤
      (r+1 : ℝ)*a - w - l/(4*d) + (d : ℝ)^(1/(r : ℝ)) * (5*(r+2 : ℝ)^2) := by
  let D := (d : ℝ)^(1/(r : ℝ))
  let U := (r.factorial : ℝ)^(1/(r : ℝ))*(s : ℝ)^(1/(r : ℝ))
  let k := (r+1+(M-d)).choose (M-d)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < D := by unfold D; positivity
  have hdM : d ≤ M := by exact_mod_cast (show (d : ℝ) ≤ M by nlinarith)
  obtain ⟨hlo,hhi⟩ := hypersurface_rank_binomial_bounds hdM hs
  have hs0 : 0 < s := lt_of_lt_of_le (Nat.mul_pos hd (Nat.choose_pos (by omega))) hlo
  have hK : (M : ℝ) ≤ d*(r+1 : ℝ)*(k/(s : ℝ)+1) := by
    have h : (M : ℕ) * s ≤ d*(r+1)*(k+s) := by
      have he := Nat.add_one_mul_choose_eq (r+M) r
      rw [show r + M + 1 = r + 1 + M by omega, Nat.choose_symm_add (a := r+1), ← hs] at he
      calc
        M * s ≤ (r+1+M) * (d*(r+M).choose r) := by gcongr; omega
        _ = _ := by unfold k; rw [← mul_assoc, mul_comm _ d, mul_assoc, he]; ring
    field_simp
    linarith only [show (M : ℝ) * s ≤ d*(r+1 : ℝ)*(k+s) by exact_mod_cast h]
  obtain ⟨hU,hU'⟩ := hypersurface_rank_root_bounds hr hdM hs
  change D * _ ≤ U at hU
  change U ≤ D * _ at hU'
  refine rank_estimate hr1 hd1 hM hD (U := U) (by linarith) ?_ hK hw hwa hl ha hq ?_
  · nlinarith [mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ M by nlinarith) hD.le]
  have hlog : log s ≤ r*U := by
    have h := log_le_rpow_div (Nat.cast_nonneg (α := ℝ) s) (by positivity : 0 < 1/(r : ℝ))
    rw [one_div, div_inv_eq_mul, mul_comm, ← one_div] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (one_le_rpow (by exact_mod_cast Nat.factorial_pos r) (by positivity))) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left hlog _) _) (by positivity))
  rw [rpow_add (by positivity : 0 < (s : ℝ)), rpow_one] at hc
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < s)
  unfold U k
  field_simp at hc ⊢
  linarith only [hc]

/-- A determinant with the predicted Hilbert rank cannot satisfy both bounds in
this degree. `a` is the log radius, `w` the saving at one coordinate, `l` the
log leading coefficient, `q` the log modulus and `c` the prime charge. -/
theorem weighted_degree_choice {n d : ℕ} (hd : 0 < d) {a w l q c T X : ℝ}
    (hw : 0 ≤ w) (hwa : w ≤ a) (hl : 0 ≤ l) (hq : 0 ≤ q) (hX : 1 ≤ X)
    (hscale : a + q ≤ (n+3 : ℝ) * degreeRoot n d * X)
    (hcost : (n+2 : ℝ)*a - w - l/(4*d) + degreeRoot n d * (n+1 : ℝ) * (c-q) ≤
      degreeRoot n d * ((n+1 : ℝ) * log X + T)) :
    ∃ M : ℕ, d ≤ M ∧
      (M : ℝ) ≤ cutoffConstant (n+1) (hypersurfaceDeterminantError n) T *
        (d : ℝ) ^ (4-1/(n+1 : ℝ)) * X ∧
      ∀ s : ℕ, s + (n+2+(M-d)).choose (M-d) = (n+2+M).choose M →
        s*log s + s*M*a - (s*M+d*((n+2+(M-d)).choose (M-d) : ℝ))/(n+3 : ℝ)*w -
          (n+2+(M-d)).choose (M-d) * l <
        hypersurfaceRankLowerBound n s d c + (hypersurfaceDeterminantMain n s - (n+2 : ℝ)*s)*q := by
  obtain ⟨M,hM,hdeg,hlog⟩ := rank_choice (Nat.succ_pos n) hd hX (hypersurfaceDeterminantError n) T
  have hD : 0 < degreeRoot n d := by unfold degreeRoot; positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM' := (le_mul_of_one_le_right (by positivity) hX).trans hM
  have hdM : d ≤ M := by exact_mod_cast (show (d : ℝ) ≤ M by nlinarith)
  refine ⟨M,hdM,by simpa using hdeg,fun s hs => lt_of_not_ge fun hc => ?_⟩
  have hsc : d*(a+q) ≤ degreeRoot n d * M := by
    apply le_trans (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg d))
    push_cast at hM
    nlinarith only [mul_le_mul_of_nonneg_left hM hD.le,
      mul_nonneg (show (0 : ℝ) ≤ n+1 by positivity)
        (show 0 ≤ degreeRoot n d * d * X by positivity)]
  have ha : d*a ≤ degreeRoot n d * M := by nlinarith
  have hq' : q ≤ degreeRoot n d * M := by nlinarith
  have hb := rank_gap (r := n+1) (Nat.succ_pos n) hd hM' hs hw hwa hl (E := hypersurfaceDeterminantError n)
    (c := c) (q := q) (by simpa [degreeRoot] using ha) (by simpa [degreeRoot] using hq')
    (by simpa only [hypersurfaceRankLowerBound, hypersurfaceDeterminantMain, factorialRoot,
      Nat.cast_add, Nat.cast_one, show (n : ℝ)+1+1 = n+2 by ring,
      show (n : ℝ)+1+2 = n+3 by ring] using hc)
  have hh := mul_lt_mul_of_pos_left (hlog s hs) hD
  push_cast at hb hh
  unfold degreeRoot at hcost hh
  linarith only [hb, hcost, hh]

end
end CCDN
