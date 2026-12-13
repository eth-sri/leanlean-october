/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousChart
public import CCDN.Determinant.SingularPlaneChart
import CCDN.Determinant.BlockDeterminant
import CCDN.ForMathlib.Matrix
import CCDN.Height.ProjectiveZeroLocus

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma dvd_eval_sub_of_dvd_coordinates {σ : Type*} (q : ℤ)
    (x y : σ → ℤ) (hxy : ∀ j, q ∣ x j - y j) (f : MvPolynomial σ ℤ) :
    q ∣ eval x f - eval y f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simpa only [eval_add, add_sub_add_comm] using dvd_add hf hg
  | mul_X f j hf =>
    rw [eval_mul, eval_mul, eval_X, eval_X,
      show eval x f * x j - eval y f * y j = (eval x f - eval y f) * x j + eval y f * (x j - y j) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (hxy j) _)

lemma exists_integer_inverse_of_isCoprime {q a : ℤ} (h : IsCoprime q a) :
    ∃ u : ℤ, q ∣ u * a - 1 ∧ IsCoprime q u := by
  obtain ⟨v, u, he⟩ := h
  exact ⟨u, ⟨-v, by linear_combination he⟩, v, a, by simpa only [mul_comm a u] using he⟩

def projectivePlaneChart (k : Fin 3) (f : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 2) ℤ :=
  affineChart 2 (rename (Equiv.swap 0 k) f)

theorem projective_plane_residue_minorGcd {p c s N d M : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 3) ℤ) (hfhom : f.IsHomogeneous d)
    (F : Fin N → MvPolynomial (Fin 3) ℤ) (hF : ∀ j, (F j).IsHomogeneous M)
    (z : Fin s → Fin 3 → ℤ) (label : Fin s → Fin c)
    (k : Fin c → Fin 3) (a : Fin c → Fin 2 → ℤ) (μ : Fin c → ℕ)
    (hf : ∀ i, map (Int.castRingHom (ZMod p))
      (originShift (a i) (projectivePlaneChart (k i) f)) ∈
        idealOfVars (Fin 2) (ZMod p) ^ μ i)
    (hμ : ∀ i, homogeneousComponent (μ i) (map (Int.castRingHom (ZMod p))
      (originShift (a i) (projectivePlaneChart (k i) f))) ≠ 0)
    (hunit : ∀ i, IsCoprime (p : ℤ) (z i (k (label i))))
    (hres : ∀ i j, (p : ℤ) ∣ z i (Equiv.swap 0 (k (label i)) j.succ) -
      a (label i) j * z i (k (label i)))
    (hz : ∀ i, eval (z i) f = 0) :
    (p : ℤ) ^ (∑ i : Fin c, multiplicityExponent
      (Fintype.card {j : Fin s // label j = i}) (μ i)) ∣
      Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j)) := by
  classical
  refine residue_prime_powers_dvd_minorGcd _ label _ _ fun i cols => ?_
  let s' := Fintype.card {j : Fin s // label j = i}
  let e := multiplicityExponent s' (μ i)
  by_cases he : e = 0
  · change (p : ℤ) ^ e ∣ _; simp [he]
  let q : ℤ := (p : ℤ) ^ e
  have hpq : (p : ℤ) ∣ q := by simpa only [pow_one] using pow_dvd_pow (p : ℤ) (Nat.one_le_iff_ne_zero.mpr he)
  let σ := Equiv.swap 0 (k i)
  let w : Fin s' → Fin 3 → ℤ := fun j => z (residueRows label i j) ∘ σ
  have hev (v : Fin 3 → ℤ) (g : MvPolynomial (Fin 3) ℤ) : eval (v ∘ σ) (rename σ g) = eval v g := by
    rw [eval_rename, show (v ∘ σ) ∘ σ = v from funext fun _ => by simp [σ]]
  have hcongr {m : ℕ} {u : ℤ} (v : Fin 3 → ℤ) (hu : q ∣ u * v 0 - 1)
      (g : MvPolynomial (Fin 3) ℤ) (hg : g.IsHomogeneous m) :
      q ∣ eval (fun j : Fin 2 => u * v j.succ) (affineChart 2 g) - u ^ m * eval v g := by
    rw [affineChart_eval, ← homogeneous_eval_smul hg]
    refine dvd_eval_sub_of_dvd_coordinates q _ _ (fun j => Fin.cases ?_ (fun _ => by simp [Pi.smul_apply]) j) g
    simpa only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, neg_sub] using dvd_neg.mpr hu
  choose u hu huc using fun j : Fin s' => exists_integer_inverse_of_isCoprime
    (show IsCoprime q (w j 0) by simpa [w, σ, residueRows_label] using (hunit (residueRows label i j)).pow_left)
  let x : Fin s' → Fin 2 → ℤ := fun j l => u j * w j l.succ
  have hA : q ∣ (Matrix.of fun j l : Fin s' => eval (x j) (affineChart 2 (rename σ (F (cols l))))).det :=
    singular_plane_chart_det_divisibility_mod (projectivePlaneChart (k i) f)
      (fun l => affineChart 2 (rename σ (F (cols l)))) x (a i) (hf i) (hμ i)
      (fun j l => by
        rw [show x j l - a i l = u j * (w j l.succ - a i l * w j 0) + a i l * (u j * w j 0 - 1) by dsimp [x]; ring]
        exact dvd_add (dvd_mul_of_dvd_right (by simpa [w, σ, residueRows_label] using hres (residueRows label i j) l) _)
          (dvd_mul_of_dvd_right (hpq.trans (hu j)) _))
      (fun j => by
        change q ∣ eval (fun l => u j * w j l.succ) (affineChart 2 (rename σ f))
        simpa only [w, hev, hz, mul_zero, sub_zero] using
          hcongr (w j) (hu j) (rename σ f) hfhom.rename_isHomogeneous)
  have hD : q ∣ (Matrix.of fun j l : Fin s' => u j ^ M * eval (w j) (rename σ (F (cols l)))).det := by
    have hsub := Matrix.dvd_det_sub_det_of_dvd_sub
      (Matrix.of fun j l : Fin s' => eval (x j) (affineChart 2 (rename σ (F (cols l)))))
      (Matrix.of fun j l : Fin s' => u j ^ M * eval (w j) (rename σ (F (cols l)))) q fun j l =>
        hcongr (w j) (hu j) (rename σ (F (cols l))) (hF (cols l)).rename_isHomogeneous
    simpa only [sub_sub_cancel] using dvd_sub hA hsub
  rw [show (Matrix.of fun j l : Fin s' => u j ^ M * eval (w j) (rename σ (F (cols l)))) =
    Matrix.of fun j l => (u j ^ M) * (Matrix.of fun j l => eval (w j) (rename σ (F (cols l)))) j l from rfl,
    Matrix.det_mul_column] at hD
  change q ∣ (Matrix.of fun j l => eval (z (residueRows label i j)) (F (cols l))).det
  simpa only [w, hev] using (IsCoprime.prod_right fun j _ => (huc j).pow_right).dvd_of_dvd_mul_left hD

end
end CCDN
