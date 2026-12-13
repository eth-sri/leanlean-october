/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.AuxiliaryPolynomial.PlacedAuxiliary
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeCoordinates
public import CCDN.Height.IntegerCoefficientHeight
import CCDN.AuxiliaryPolynomial.BadPrimeCharge
import Mathlib.Tactic.Ring
import CCDN.Height.MultivariateGridHeight
import CCDN.Plane.HomogeneousLeadingCoefficient
import CCDN.Algebra.HomogeneousChart

/-! A prime charge can be paid partly by the leading coefficient and
partly in the degree. The same small integer shear works in the chosen
chart in either case. -/

@[expose] public section
namespace CCDN
noncomputable section
open Real MvPolynomial Finset

variable {n d m t : ℕ}

def chargeLoss (n : ℕ) : ℝ :=
  (n+1 : ℝ) * (log (hypersurfaceHeightConstant (n+3)) + log (8*(n+1 : ℝ)) + 2*mertensError + 1)

lemma chargeLoss_nonneg (n : ℕ) : 0 ≤ chargeLoss n := by
  have := log_nonneg (hypersurfaceHeightConstant_one_le (n+3))
  have := log_nonneg (show 1 ≤ 8*(n+1 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
  have := mertensError_pos
  unfold chargeLoss
  positivity

lemma degreeRoot_bounds (n : ℕ) (hd : 0 < d) : 1 ≤ degreeRoot n d ∧ degreeRoot n d ≤ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨one_le_rpow hd1 (by positivity), ?_⟩
  simpa using rpow_le_rpow_of_exponent_le hd1
    ((div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr (by simp))

/-- The allowance `K` covers log heights up to `8d²(K-1)`. Any excess `h` can
be offset with just an eighth of its value in the determinant comparison. -/
theorem charge_at_height (f : MvPolynomial (Fin (m+1)) ℤ) (hf : AbsolutelyIrreducible f)
    (hm : m ≤ n+2) (hd : 0 < d) (he : f.totalDegree = d)
    {K h : ℝ} (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hheight : log (integerCoefficientHeight f) ≤ h + 8*(d : ℝ)^2*(K-1)) :
    ∃ bad : Finset ℕ, (∀ p, stepanovThreshold d < p → HypersurfaceBadReduction f p → p ∈ bad) ∧
      degreeRoot n d * (n+1 : ℝ) * (primeCharge bad - log K) ≤
        degreeRoot n d * chargeLoss n + h/(8*d) := by
  let H : ℝ := integerCoefficientHeight f
  have hH : 1 ≤ H := by unfold H; exact_mod_cast integerCoefficientHeight_pos f (ne_zero_of_irreducible_map hf)
  obtain ⟨bad,hbad,hb⟩ := exists_fin_hypersurface_bad_prime_charge f hf (he.symm ▸ hd)
    H hH (coefficient_abs_le_integerCoefficientHeight f)
  rw [he] at hb hbad
  refine ⟨bad,fun p hp h => (hbad p).mpr ⟨hp,h⟩,?_⟩
  have hD := (degreeRoot_bounds n hd).1
  have hD0 : 0 < degreeRoot n d := by linarith
  let A := 8*(n+1 : ℝ)
  let x := h/((d : ℝ)^2*A)
  have hA : 8 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx : 0 ≤ x := by dsimp [x,A]; positivity
  have hb' : primeCharge bad ≤ log (hypersurfaceHeightConstant (n+3)) +
      log (8*(n+1 : ℝ)) + log K + x + 2*mertensError + 1 := by
    refine hb.trans ?_
    gcongr ?_ + 2*mertensError + 1
    have hc := hypersurfaceHeightConstant_one_le (m+1)
    have hh' : 1 + log H / (d : ℝ)^2 ≤ A*K + A*x := by
      rw [show A*x = h/(d : ℝ)^2 by dsimp [x,A]; field_simp]
      field_simp
      change log H ≤ _ at hheight
      nlinarith [mul_le_mul_of_nonneg_left (show 8*K ≤ A*K by nlinarith) (sq_nonneg (d : ℝ))]
    calc
      _ ≤ log (hypersurfaceHeightConstant (n+3) * (A*K * exp x)) := by
        have := log_nonneg hH
        have hc' := hypersurfaceHeightConstant_one_le (n+3)
        gcongr
        · unfold hypersurfaceHeightConstant; push_cast; linarith [show (m : ℝ) ≤ n+2 by exact_mod_cast hm]
        apply hh'.trans
        nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp x)
          (show 0 ≤ A*K by positivity), mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by linarith : 0 ≤ A) hK) hx]
      _ = _ := by
        have := hypersurfaceHeightConstant_one_le (n+3)
        unfold A
        rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (exp_pos _).ne',
          log_mul (by positivity : (8*(n+1 : ℝ)) ≠ 0) (by positivity), log_exp]; ring
  have hsmall : degreeRoot n d * (n+1 : ℝ) * x ≤ h/(8*d) := by
    unfold x A
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (degreeRoot_bounds n hd).2 hh]
  unfold chargeLoss
  linarith only [hsmall,mul_le_mul_of_nonneg_left hb' (show 0 ≤ degreeRoot n d * (n+1 : ℝ) by positivity)]
/-- For positive integers `r` and `d`, `log (d + 1) ≤ (r + 1) * d ^ (1/r)`. -/
lemma log_nat_add_one_le_root {r d : ℕ} (hr : 0 < r) (hd : 0 < d) :
    Real.log ((d : ℝ) + 1) ≤ ((r : ℝ) + 1) * (d : ℝ) ^ (1 / (r : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hroot : (1 : ℝ) ≤ (d : ℝ) ^ (1 / (r : ℝ)) :=
    Real.one_le_rpow hd1 (by positivity)
  have hlog := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ d)
    (show (0 : ℝ) < 1 / (r : ℝ) by positivity)
  have h2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    grind
  have hh := Real.log_le_log (by positivity : (0 : ℝ) < d + 1)
    (show (d : ℝ) + 1 ≤ 2 * d by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  rw [div_div_eq_mul_div, div_one] at hlog
  nlinarith

/-- Evaluate on a chart grid. Only the old height is needed, not the
height after the shear. -/
theorem choose_direction (f : MvPolynomial (Fin (m+1)) ℤ)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hd : 0 < d) (hm : m ≤ n+2) :
    ∃ a : Fin m → ℤ, (∀ j, 0 ≤ a j ∧ a j ≤ d) ∧ eval (Fin.cons 1 a) f ≠ 0 ∧
      log (integerCoefficientHeight f) / (4*d) ≤
        log |((eval (Fin.cons 1 a) f : ℤ) : ℝ)| / (4*d) + (n+2 : ℝ)^2 * degreeRoot n d := by
  have hc0 : affineChart m f ≠ 0 := fun h => hf0 (affineChart_injective_on_homogeneous hf
    (isHomogeneous_zero _ _ d) (by simpa using h))
  obtain ⟨a,ha,hv,hc⟩ := exists_integer_multivariate_grid_height_witness (affineChart m f)
    hc0 ((affineChart_totalDegree_le f).trans hf.totalDegree_le)
  rw [affineChart_eval] at hv
  refine ⟨a,ha,hv,?_⟩
  let L := |((eval (Fin.cons 1 a) f : ℤ) : ℝ)|
  have hL : 0 < L := abs_pos.mpr (by exact_mod_cast hv)
  have h : (integerCoefficientHeight f : ℝ) ≤ ((d : ℝ)+1) ^ (m * (d+1)) * L := by
    apply integerCoefficientHeight_le f (by positivity)
    intro v
    by_cases h : v.degree = d
    · obtain ⟨i,rfl⟩ := homogeneousMonomials_surjective _ _ _ h
      rw [← affineChart_homogeneous_coefficient f hf i]
      unfold L
      rw [← affineChart_eval]
      exact hc _
    rw [hf.coeff_eq_zero h, Int.cast_zero, abs_zero]; positivity
  have hh := log_le_log (by exact_mod_cast integerCoefficientHeight_pos f hf0) h
  rw [log_mul (by positivity) hL.ne', log_pow] at hh
  push_cast at hh
  have hl : log ((d : ℝ)+1) ≤ (n+2 : ℝ) * degreeRoot n d := by
    simpa [degreeRoot, show (n : ℝ)+1+1 = n+2 by ring] using
      log_nat_add_one_le_root (Nat.succ_pos n) hd
  have hr := (degreeRoot_bounds n hd).1
  have hu : (m : ℝ)*(d+1)*log ((d : ℝ)+1) ≤ (n+2 : ℝ)*(4*d)*((n+2 : ℝ)*degreeRoot n d) := by
    have := log_nonneg (by simp : 1 ≤ (d : ℝ)+1)
    gcongr
    · exact_mod_cast hm
    · linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  change _ ≤ log L / _ + _
  field_simp
  linarith

private lemma union_charge (bad P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeCharge (bad ∪ P) ≤ primeCharge bad + log (1+logMod P) + 2*mertensError + 1 := by
  have h : primeCharge (bad ∪ P) ≤ primeCharge bad + primeCharge P := by
    unfold primeCharge
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ =>
      div_nonneg (log_natCast_nonneg _) (by positivity))
  have hq := logMod_nonneg P
  have hc := bad_prime_charge_of_height P
    (show 0 < ∏ p ∈ P, (p : ℤ) from prod_pos fun p hp => by exact_mod_cast (hP p hp).pos)
    hP (fun p hp => dvd_prod_of_mem _ hp) (L := 1) (H := 1+logMod P) le_rfl (by linarith)
    (fun p hp => by exact_mod_cast (hP p hp).one_lt) (by
      rw [Int.cast_prod, log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero)]
      simp [logMod])
  unfold primeCharge at *
  linarith

def auxiliaryLoss (n : ℕ) :=
  chargeLoss n + 2*(n+2 : ℝ)^2 + (n+1 : ℝ)*(2*mertensError+1)

def auxiliaryConstant (n : ℕ) :=
  cutoffConstant (n+1) (hypersurfaceDeterminantError n) (auxiliaryLoss n)

lemma auxiliaryConstant_one_le (n : ℕ) : 1 ≤ auxiliaryConstant n := cutoffConstant_one_le _ _ _

lemma auxiliaryConstant_pos (n : ℕ) : 0 < auxiliaryConstant n :=
  zero_lt_one.trans_le (auxiliaryConstant_one_le _)

/-- The scale `X` accounts for the size of the box, a prime charge allowance
`K` and a congruence modulus. `b` is the log saving requested from the
archimedean estimate. Normally the thin coordinate supplies it; an exceptionally
large leading coefficient can supply the same saving instead. -/
theorem weighted_auxiliary
    (f : MvPolynomial (Fin (n+3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    {z : Fin t → IntPoint (n+3)} {B : ℝ} (hz : IsPrimitiveBoxZeroFamily f B z)
    {P : Finset ℕ} (hP : Congruences f z P)
    {X b K : ℝ} (hX : 1 ≤ X) (hsize : log B + logMod P ≤ degreeRoot n d * X)
    (hbase : (n+2 : ℝ)*log B - b + degreeRoot n d*(n+1 : ℝ)*
      (log K + log (1+logMod P) - logMod P - log X) ≤ 0)
    (bad : Finset ℕ) (hbad : ∀ p, stepanovThreshold d < p → HypersurfaceBadReduction f p → p ∈ bad)
    {H ρ : ℝ} (hρ : 1 ≤ ρ) (hρB : ρ ≤ B)
    (hcharge : degreeRoot n d * (n+1 : ℝ) * (primeCharge bad - log K) + b - log ρ ≤
      degreeRoot n d * chargeLoss n + log H / (4*d))
    (e : Equiv.Perm (Fin (n+3))) (a : Fin (n+2) → ℤ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ d)
    (hu : ρ = 1 ∨ a 0 = 0 ∧ ∀ i, z i (e.symm (0 : Fin (n+2)).succ) = 1)
    {L : ℤ} (hL : eval ((Fin.cons 1 a) ∘ e) f = L) (hne : L ≠ 0)
    (hgrid : log H / (4*d) ≤ log |(L : ℝ)| / (4*d) + (n+2 : ℝ)^2 * degreeRoot n d) :
    ∃ M : ℕ, (M : ℝ) ≤ auxiliaryConstant n * (d : ℝ) ^ (4-1/(n+1 : ℝ)) * X ∧
      ∃ g, IsPointAuxiliary f g M z := by
  have hB := hz.one_le_radius
  let R := (d+1 : ℝ)*B
  have hBR : B ≤ R := le_mul_of_one_le_left (by positivity) (by simp)
  have hbox (i) := homogeneousPointTranslation_box hB a ha (z i ∘ e.symm)
    (fun j => hz.abs_le i (e.symm j))
  have hD := (degreeRoot_bounds n hd).1
  have hlog : log R ≤ log B + (n+2 : ℝ)*degreeRoot n d := by
    unfold R
    rw [log_mul (by positivity) (by positivity), add_comm]
    gcongr log B + ?_
    simpa [degreeRoot,show (n : ℝ)+1+1 = n+2 by ring] using log_nat_add_one_le_root (Nat.succ_pos n) hd
  refine placed_auxiliary f hf hd bad hbad hz hP e a hL hne hρ (hρB.trans hBR) hX
    hbox (fun i => ?_) ?_ ?_
  · rcases hu with rfl | ⟨h0,hz0⟩
    · rw [mul_one]; exact hbox i _
    simpa only [homogeneousPointTranslation, Fin.cons_succ, Function.comp_apply, hz0 i,
      Pi.neg_apply, h0, neg_zero, zero_mul, add_zero, Int.cast_one, abs_one, one_mul] using hρB.trans hBR
  · have hDX := le_mul_of_one_le_right (by linarith : 0 ≤ degreeRoot n d) hX
    nlinarith [mul_le_mul_of_nonneg_left hDX (show 0 ≤ (n+2 : ℝ) by positivity)]
  · obtain ⟨_,ha'⟩ := hP.residues
    have hq := mul_le_mul_of_nonneg_left (union_charge bad P ha'.prime)
      (show 0 ≤ degreeRoot n d*(n+1 : ℝ) by positivity)
    unfold auxiliaryLoss
    linarith only [hbase,hcharge,hgrid,hq,
      mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n+2 : ℝ) by positivity)]

end
end CCDN
