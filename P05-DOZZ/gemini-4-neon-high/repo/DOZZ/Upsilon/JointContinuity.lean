/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
public import DOZZ.Upsilon.JointContinuityIntegral
import DOZZ.Upsilon.Continuation
import DOZZ.Upsilon.FullShifts
import DOZZ.Upsilon.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Joint parameter and argument continuity of the entire Upsilon family -/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace DOZZ.Proofs

private noncomputable def jointShiftFactor (γ : ℝ) (w : ℂ) : ℂ :=
  ((γ / 2 : ℝ) : ℂ) ^ ((γ : ℂ) * w - 1) *
    Complex.Gamma (1 - (γ / 2 : ℝ) * w) * (Complex.Gamma ((γ / 2 : ℝ) * w))⁻¹

private noncomputable def jointShiftChain (γ : ℝ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n + 1, w => jointShiftFactor γ w * jointShiftChain γ n (w + (γ / 2 : ℝ))

private theorem IsUpsilon.eq_shiftChain {γ : ℝ} {U : ℂ → ℂ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U) (w : ℂ) (n : ℕ)
    (hfinal : 0 < (w + (((n : ℝ) * (γ / 2) : ℝ) : ℂ)).re ∧ (w + (((n : ℝ) * (γ / 2) : ℝ) : ℂ)).re < Q γ) :
    U w = jointShiftChain γ n w * U (w + (((n : ℝ) * (γ / 2) : ℝ) : ℂ)) := by
  induction n generalizing w with
  | zero => simp [jointShiftChain]
  | succ n ih =>
    have hEq : w + ((((n + 1 : ℕ) : ℝ) * (γ / 2) : ℝ) : ℂ) = (w + (γ / 2 : ℝ)) + (((n : ℝ) * (γ / 2) : ℝ) : ℂ) := by
      push_cast; ring
    have hw : w.re < 2 / γ := by
      have h2 := hfinal.2
      simp only [Complex.add_re, Complex.ofReal_re, Nat.cast_add, Nat.cast_one] at h2
      have : γ / 2 ≤ ((n : ℝ) + 1) * (γ / 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      unfold Q at h2; linarith
    have hrec := IsUpsilon.shift_b_reciprocal hγ hγ2 hU w hw
    have hrest := ih (w + (γ / 2 : ℝ)) (hEq ▸ hfinal)
    rw [show w + (γ / 2 : ℂ) = w + (γ / 2 : ℝ) by push_cast; rfl] at hrec
    rw [hrest, ← hEq] at hrec
    simpa [jointShiftChain, jointShiftFactor, mul_assoc] using hrec.symm

private theorem jointShiftFactor_continuousAt {γ₀ : ℝ} {w₀ : ℂ}
    (hγ₀ : 0 < γ₀) (hw₀ : w₀.re < 2 / γ₀) :
    ContinuousAt (fun p : ℝ × ℂ => jointShiftFactor p.1 p.2) (γ₀, w₀) := by
  have hpow : ContinuousAt (fun p : ℝ × ℂ => ((p.1 / 2 : ℝ) : ℂ) ^ ((p.1 : ℂ) * p.2 - 1)) (γ₀, w₀) :=
    ContinuousAt.cpow (by fun_prop) (by fun_prop)
      (Complex.mem_slitPlane_iff.2 (Or.inl (by simp; positivity)))
  have h1re : 0 < (1 - ((γ₀ / 2 : ℝ) : ℂ) * w₀).re := by
    have : γ₀ / 2 * w₀.re < 1 := by
      have := mul_lt_mul_of_pos_left hw₀ (by positivity : 0 < γ₀ / 2)
      rwa [show γ₀ / 2 * (2 / γ₀) = 1 by field_simp [hγ₀.ne']] at this
    simp [Complex.mul_re]; linarith
  have hG1 : ContinuousAt (fun p : ℝ × ℂ => Complex.Gamma (1 - ((p.1 / 2 : ℝ) : ℂ) * p.2)) (γ₀, w₀) :=
    (Complex.continuousAt_Gamma _ fun m hm => Complex.Gamma_ne_zero_of_re_pos h1re
      (by rw [hm]; exact Complex.Gamma_neg_nat_eq_zero m)).comp (f := fun p : ℝ × ℂ => 1 - ((p.1 / 2 : ℝ) : ℂ) * p.2) (by fun_prop)
  have hG2 : ContinuousAt (fun p : ℝ × ℂ => (Complex.Gamma (((p.1 / 2 : ℝ) : ℂ) * p.2))⁻¹) (γ₀, w₀) :=
    (Complex.differentiable_one_div_Gamma _).continuousAt.comp
      (f := fun p : ℝ × ℂ => ((p.1 / 2 : ℝ) : ℂ) * p.2) (by fun_prop)
  exact (hpow.mul hG1).mul hG2

private theorem jointShiftChain_continuousAt {γ₀ : ℝ} {w₀ : ℂ} (hγ₀ : 0 < γ₀) (n : ℕ)
    (hstep : ∀ j < n, w₀.re + (j : ℝ) * (γ₀ / 2) < 2 / γ₀) :
    ContinuousAt (fun p : ℝ × ℂ => jointShiftChain p.1 n p.2) (γ₀, w₀) := by
  induction n generalizing w₀ with
  | zero => simpa [jointShiftChain] using (continuousAt_const : ContinuousAt (fun _ : ℝ × ℂ => (1 : ℂ)) (γ₀, w₀))
  | succ n ih =>
    have hf := jointShiftFactor_continuousAt hγ₀ (by simpa using hstep 0 (Nat.succ_pos n))
    have hIH := ih (w₀ := w₀ + (γ₀ / 2 : ℝ)) fun j hj => by
      have h := hstep (j + 1) (Nat.succ_lt_succ hj)
      simp only [Complex.add_re, Complex.ofReal_re, Nat.cast_add, Nat.cast_one] at h ⊢; linarith
    have hrest : ContinuousAt (fun p : ℝ × ℂ => jointShiftChain p.1 n (p.2 + (p.1 / 2 : ℝ))) (γ₀, w₀) :=
      ContinuousAt.comp (g := fun q : ℝ × ℂ => jointShiftChain q.1 n q.2)
        (f := fun p : ℝ × ℂ => (p.1, p.2 + (p.1 / 2 : ℝ))) (x := (γ₀, w₀)) hIH (by fun_prop)
    exact hf.mul hrest

/-- Joint continuity of `Υ_{γ/2}(z)` in `(γ, z)` (see the continuity arguments in [KRV, §10.6] and
[KRV, §11]). -/
theorem IsUpsilon.continuousOn_uncurry {U : ℝ → ℂ → ℂ}
    (hU : ∀ γ ∈ Ioo (0 : ℝ) 2, IsUpsilon γ (U γ)) :
    ContinuousOn (Function.uncurry U) (Ioo 0 2 ×ˢ univ) := by
  rintro ⟨γ₀, z₀⟩ ⟨⟨hγ₀, hγ₀2⟩, _⟩
  have hγ₀ne : γ₀ ≠ 0 := hγ₀.ne'
  set reflect : Bool := decide (Q γ₀ ≤ z₀.re)
  let arg : ℝ × ℂ → ℂ := fun p => if reflect then (Q p.1 : ℂ) - p.2 else p.2
  have harg_re : (arg (γ₀, z₀)).re < Q γ₀ := by
    dsimp [arg, reflect]; split_ifs with h
    · have : 0 < Q γ₀ := by unfold Q; positivity
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith [of_decide_eq_true h]
    · exact lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.2 h))
  obtain ⟨n, hfinal0, hfinalQ⟩ : ∃ n : ℕ, 0 < (arg (γ₀, z₀)).re + (n : ℝ) * (γ₀ / 2) ∧
      (arg (γ₀, z₀)).re + (n : ℝ) * (γ₀ / 2) < Q γ₀ := by
    by_cases hx : 0 < (arg (γ₀, z₀)).re
    · exact ⟨0, by simpa, by simpa using harg_re⟩
    · set y := -(arg (γ₀, z₀)).re / (γ₀ / 2)
      refine ⟨Nat.floor y + 1, ?_, ?_⟩
      · have hlt : y < (Nat.floor y + 1 : ℝ) := Nat.lt_floor_add_one y
        have : y * (γ₀ / 2) = -(arg (γ₀, z₀)).re := by dsimp [y]; field_simp [hγ₀ne]
        push_cast; nlinarith
      · have hle : (Nat.floor y : ℝ) ≤ y := Nat.floor_le (div_nonneg (by linarith) (by positivity))
        have : y * (γ₀ / 2) = -(arg (γ₀, z₀)).re := by dsimp [y]; field_simp [hγ₀ne]
        have : 0 < 2 / γ₀ := by positivity
        unfold Q; push_cast; nlinarith
  let W : ℝ × ℂ → ℂ := fun p => arg p + (((n : ℝ) * (p.1 / 2) : ℝ) : ℂ)
  have hQcont : ContinuousAt (fun p : ℝ × ℂ => Q p.1) (γ₀, z₀) := by unfold Q; fun_prop (disch := assumption)
  have hArgCont : ContinuousAt arg (γ₀, z₀) := by
    dsimp [arg]; split_ifs <;> [exact (Complex.continuous_ofReal.continuousAt.comp hQcont).sub continuousAt_snd; exact continuousAt_snd]
  have hWCont : ContinuousAt W (γ₀, z₀) := hArgCont.add (by fun_prop)
  have hW0 : 0 < (W (γ₀, z₀)).re := by simpa [W, Complex.add_re] using hfinal0
  have hWQ : (W (γ₀, z₀)).re < Q γ₀ := by simpa [W, Complex.add_re] using hfinalQ
  have hstep : ∀ j < n, (arg (γ₀, z₀)).re + (j : ℝ) * (γ₀ / 2) < 2 / γ₀ := fun j hj => by
    have hjn : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    unfold Q at hfinalQ; nlinarith
  let chart : ℝ × ℂ → ℂ := fun p => jointShiftChain p.1 n (arg p) * Complex.exp (upsilonLog p.1 (W p))
  have hchartCont : ContinuousAt chart (γ₀, z₀) :=
    ((jointShiftChain_continuousAt hγ₀ n hstep).comp (f := fun p : ℝ × ℂ => (p.1, arg p))
      (continuousAt_fst.prodMk hArgCont)).mul
      (continuous_exp.continuousAt.comp ((upsilonLog_continuousAt_joint hγ₀ hW0 hWQ).comp
        (f := fun p : ℝ × ℂ => (p.1, W p)) (continuousAt_fst.prodMk hWCont)))
  have heq : Function.uncurry U =ᶠ[𝓝 (γ₀, z₀)] chart := by
    filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ⟨hγ₀, hγ₀2⟩),
      (Complex.continuous_re.continuousAt.comp hWCont).eventually (isOpen_Ioi.mem_nhds hW0),
      (hQcont.sub (Complex.continuous_re.continuousAt.comp hWCont)).eventually (isOpen_Ioi.mem_nhds (sub_pos.2 hWQ))]
      with p hp hlo hhi
    have hUp := hU p.1 hp
    have hstrip : 0 < (W p).re ∧ (W p).re < Q p.1 := ⟨hlo, by linarith [show 0 < Q p.1 - (W p).re from hhi]⟩
    have hchain := IsUpsilon.eq_shiftChain hp.1 hp.2 hUp (arg p) n hstrip
    have hrefl : U p.1 p.2 = U p.1 (arg p) := by
      dsimp [arg]; split_ifs
      · exact (IsUpsilon.reflect hp.1 hp.2 hUp p.2).symm
      · rfl
    rw [Function.uncurry_apply_pair, hrefl, hchain, hUp.2 (W p) hstrip.1 hstrip.2]
  exact (hchartCont.congr_of_eventuallyEq heq).continuousWithinAt

end DOZZ.Proofs
