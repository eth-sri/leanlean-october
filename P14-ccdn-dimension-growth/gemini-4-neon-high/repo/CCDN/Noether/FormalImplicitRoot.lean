/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Basic
import CCDN.ForMathlib.Polynomial
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
namespace CCDN
noncomputable section

theorem exists_formal_simple_root {K : Type*} [Field K]
    (f : Polynomial (PowerSeries K)) (b : K)
    (hroot : (f.map PowerSeries.constantCoeff).eval b = 0)
    (hder : (f.derivative.map PowerSeries.constantCoeff).eval b ≠ 0) :
    ∃ g : PowerSeries K, PowerSeries.constantCoeff g = b ∧ f.eval g = 0 := by
  let u := ((f.derivative.map PowerSeries.constantCoeff).eval b)⁻¹
  have hu : u * (f.derivative.map PowerSeries.constantCoeff).eval b = 1 := inv_mul_cancel₀ hder
  let seq : ℕ → PowerSeries K := Nat.rec (PowerSeries.C b) fun _ s => s - PowerSeries.C u * f.eval s
  have hprec (n : ℕ) : PowerSeries.constantCoeff (seq n) = b ∧ PowerSeries.X ^ (n + 1) ∣ f.eval (seq n) := by
    induction n with
    | zero =>
      refine ⟨by simp [seq], ?_⟩
      rw [zero_add, pow_one]
      exact PowerSeries.X_dvd_iff.mpr (by rw [← Polynomial.eval_map_apply]; simp [seq, hroot])
    | succ n ih =>
      refine ⟨by simp only [seq, map_sub, map_mul, PowerSeries.constantCoeff_C, ← Polynomial.eval_map_apply, ih.1, hroot, mul_zero, sub_zero], ?_⟩
      let s := seq n; let s' := s - PowerSeries.C u * f.eval s
      have hXf : (PowerSeries.X : PowerSeries K) ∣ f.eval s := by
        simpa only [pow_one] using (pow_dvd_pow PowerSeries.X (Nat.succ_pos n)).trans ih.2
      obtain ⟨q, he, hq⟩ := Polynomial.exists_divided_difference f s' s
      have hqder : (PowerSeries.X : PowerSeries K) ∣ q - f.derivative.eval s :=
        (by convert dvd_neg.mpr (dvd_mul_of_dvd_right hXf (PowerSeries.C u)) using 1; dsimp [s']; ring : PowerSeries.X ∣ s' - s).trans hq
      have hbase : (PowerSeries.X : PowerSeries K) ∣ 1 - PowerSeries.C u * f.derivative.eval s :=
        PowerSeries.X_dvd_iff.mpr (by
          simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, ← Polynomial.eval_map_apply]
          rw [show s = seq n from rfl, ih.1, hu, sub_self])
      have hbr : (PowerSeries.X : PowerSeries K) ∣ 1 - PowerSeries.C u * q := by
        convert dvd_sub hbase (dvd_mul_of_dvd_left hqder (PowerSeries.C u)) using 1; ring
      rw [show f.eval (seq (n + 1)) = f.eval s * (1 - PowerSeries.C u * q) by dsimp only [seq, s, s'] at he ⊢; linear_combination he, pow_succ]
      exact mul_dvd_mul ih.2 hbr
  have hstab {n m : ℕ} (hnm : n ≤ m) : PowerSeries.X ^ (n + 1) ∣ seq m - seq n := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      convert dvd_sub ih (dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X (Nat.add_le_add_right hnm 1)).trans (hprec m).2) (PowerSeries.C u)) using 1
      dsimp only [seq]; ring
  let g := PowerSeries.mk (fun n => PowerSeries.coeff n (seq n))
  have happrox (n : ℕ) : PowerSeries.X ^ (n + 1) ∣ g - seq n := PowerSeries.X_pow_dvd_iff.mpr fun j hj => by
    have hc := PowerSeries.X_pow_dvd_iff.mp (hstab (show j ≤ n by omega)) j (by omega)
    simp only [map_sub] at hc ⊢; dsimp only [g]; rw [PowerSeries.coeff_mk]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hc).symm
  refine ⟨g, ?_, PowerSeries.ext fun n => ?_⟩
  · have h0 := PowerSeries.X_dvd_iff.mp (by simpa only [zero_add, pow_one] using happrox 0)
    rw [map_sub] at h0; exact (sub_eq_zero.mp h0).trans (hprec 0).1
  · have hh : PowerSeries.X ^ (n + 1) ∣ f.eval g := by
      convert dvd_add ((happrox n).trans (Polynomial.sub_dvd_eval_sub g (seq n) f)) (hprec n).2 using 1; ring
    simpa only [map_zero] using PowerSeries.X_pow_dvd_iff.mp hh n (by omega)

theorem formal_simple_root_unique {K : Type*} [Field K]
    (f : Polynomial (PowerSeries K)) (b : K)
    (hder : (f.derivative.map PowerSeries.constantCoeff).eval b ≠ 0)
    {g h : PowerSeries K} (hg : PowerSeries.constantCoeff g = b)
    (hh : PowerSeries.constantCoeff h = b) (hfg : f.eval g = 0) (hfh : f.eval h = 0) : g = h := by
  obtain ⟨q, he, hq⟩ := Polynomial.exists_divided_difference f g h
  have hc := PowerSeries.X_dvd_iff.mp ((PowerSeries.X_dvd_iff.mpr (by simp [hg, hh])).trans hq)
  simp only [map_sub, ← Polynomial.eval_map_apply, hh, sub_eq_zero] at hc
  rw [hfg, hfh, sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right fun hz => hder (by simpa only [hz, map_zero] using hc.symm))

end
end CCDN
