module

public import Erdos821.P5MarkedEnergy.MarkRemoval
public import Erdos821.S56.GroupParts
public import Erdos821.P5.EndpointInvariance
public import Erdos821.P5.EndpointBounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The full integer factorization `w = m p_s p r` of a marked endpoint (paper
§4, four-factor endpoint): the endpoint times the residual mark sum is a
four-fold Dirichlet convolution. -/

@[expose] public noncomputable section

namespace Erdos821.P5Marked

open Blueprint.Analytic

/-! ### Rational phases by characters -/

/-! ### The four-fold identity -/

/-! ### Endpoint coefficient functions -/

/-! ### Group-part facts -/

theorem e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have : 2 * Real.pi * (k : ℝ) * Complex.I = k * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem e_add' (a b) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_periodic (a) (k : ℤ) : e (a + k) = e a := by
  rw [e_add', e_int, mul_one]

variable (r : ℕ)

section
variable (u : ℤ) (χ : DirichletCharacter ℂ r) (k : ℕ)

/-- The character coefficient of the rational phase. -/
def cchi  :=
  (Nat.totient r : ℂ) ⁻¹ * ∑ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r),
    χ (a ⁻¹) * e (u * a * k / r)

theorem norm_cchi_le : ‖cchi r u χ k‖ ≤ 1 := by
  unfold cchi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : ((Finset.range r).filter (fun a => Nat.Coprime a r)).card = Nat.totient r := by
    rw [Nat.totient]
    congr 1
    grind
  rcases Nat.eq_zero_or_pos (Nat.totient r) with h0 | hpos
  · rw [h0]; simp
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hpos), mul_one]
    calc _
        ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r), 1 := by
          apply Finset.sum_le_sum
          intro a _
          rw [norm_mul]
          have h2 : ‖e (u * a * k / r)‖ = 1 := by
            unfold e; rw [Complex.norm_exp]; simp
          nlinarith [χ.norm_le_one a⁻¹]
      _ = Nat.totient r := by rw [Finset.sum_const, hcard]; simp

end

/-- Character expansion of the rational phase on units. -/
theorem e_eq_sum_cchi (hr : 1 ≤ r) (u : ℤ) (v k) (hv : Nat.Coprime v r) :
    e (u * (v * k : ℕ) / r) = ∑ χ : DirichletCharacter ℂ r, cchi r u χ k * χ (v : ZMod r) := by
  have : NeZero r := ⟨by omega⟩
  unfold cchi
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (show ∀ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r), ∑ χ : DirichletCharacter ℂ r, (Nat.totient r : ℂ) ⁻¹ * (χ _ * e (u * a * k / r)) * χ (v : ZMod r) = if a = v % r then e (u * a * k / r) else 0 by
      intro a ha
      rw [Finset.sum_congr rfl (fun χ _ => (show ∀ χ : DirichletCharacter ℂ r, (Nat.totient r : ℂ) ⁻¹ * (χ a⁻¹ * e (u * a * k / r)) * χ (v : ZMod r) = (Nat.totient r : ℂ) ⁻¹ * e (u * a * k / r) * (χ a⁻¹ * χ (v : ZMod r)) by grind) χ), ← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime a r).mpr (Finset.mem_filter.mp ha).2) v]
      have hiff : a = (v : ZMod r) ↔ a = v % r := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp
          (Finset.mem_filter.mp ha).1)]
      have htot : (Nat.totient r : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
      grind), Finset.sum_ite_eq', ite_eq_left (by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      show Nat.gcd (v % r) r = 1
      rw [← Nat.gcd_rec r v]
      exact hv.symm), show (u : ℝ) * (v * k : ℕ) / r = u * (v % r : ℕ) * k / r + (u * (v / r : ℕ) * k : ℤ) by
      have hv' : v = (v % r : ℕ) + r * ((v / r : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div v r).symm
      have hrpos : (r : ℝ) ≠ 0 := by positivity
      simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      grind, e_periodic]
