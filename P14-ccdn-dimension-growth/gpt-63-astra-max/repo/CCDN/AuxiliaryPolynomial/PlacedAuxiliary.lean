/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.WeightedCutoff
public import CCDN.AuxiliaryPolynomial.Nonmultiple
public import CCDN.Determinant.SmoothCongruenceDeterminant
public import CCDN.Algebra.HomogeneousTranslation
public import CCDN.Algebra.ProjectiveTranslation
import CCDN.Algebra.HomogeneousEvaluation
import CCDN.Plane.HomogeneousLeadingCoefficient
import CCDN.Determinant.HomogeneousDeterminantComparison
import CCDN.AuxiliaryPolynomial.HypersurfaceRankProfile

/-!
Use the new coordinates only in the upper bound. Pulling the monomials
back before taking the lower bound means we neither change the equation's
bad primes nor have to transport the smooth residue conditions.
-/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real

variable {n d t : ℕ}

/-- Use the chart `x₀=1` when imposing congruences. For projective
points the list of congruences is empty. -/
structure Congruences (f : MvPolynomial (Fin (n+3)) ℤ)
    (z : Fin t → IntPoint (n+3)) (P : Finset ℕ) : Prop where
  residues : ∃ a, IsSmoothResidueFamily (affineChart _ f) P a (fun i j => z i j.succ)
  unit : ∀ p ∈ P, ∀ i, z i 0 = 1

theorem placed_auxiliary
    (f : MvPolynomial (Fin (n+3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (bad : Finset ℕ) (hbad : ∀ p, stepanovThreshold d < p → HypersurfaceBadReduction f p → p ∈ bad)
    {z : Fin t → IntPoint (n+3)} {B : ℝ} (hz : IsPrimitiveBoxZeroFamily f B z)
    {P : Finset ℕ} (hP : Congruences f z P)
    (e : Equiv.Perm (Fin (n+3))) (a : Fin (n+2) → ℤ) {L : ℤ}
    (hL : eval ((Fin.cons 1 a) ∘ e) f = L) (hne : L ≠ 0)
    {ρ R X T : ℝ} (hρ : 1 ≤ ρ) (hρR : ρ ≤ R) (hX : 1 ≤ X)
    (hbox : ∀ i, InBox (homogeneousPointTranslation (-a) (z i ∘ e.symm)) R)
    (hu : ∀ i, |((homogeneousPointTranslation (-a) (z i ∘ e.symm)
      (0 : Fin (n+2)).succ : ℤ) : ℝ)| * ρ ≤ R)
    (hscale : log R + logMod P ≤ (n+3 : ℝ) * degreeRoot n d * X)
    (hcost : (n+2 : ℝ)*log R - log ρ - log |(L : ℝ)|/(4*d) + degreeRoot n d * (n+1 : ℝ) *
      (primeCharge (bad ∪ P) - logMod P) ≤ degreeRoot n d * ((n+1 : ℝ) * log X + T)) :
    ∃ M : ℕ, (M : ℝ) ≤ cutoffConstant (n+1) (hypersurfaceDeterminantError n) T *
      (d : ℝ) ^ (4-1/(n+1 : ℝ)) * X ∧ ∃ g, IsPointAuxiliary f g M z := by
  classical
  have hL1 : 1 ≤ |(L : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  obtain ⟨M,hdM,hM,hgap⟩ := weighted_degree_choice hd (log_nonneg hρ)
    (log_le_log (by positivity) hρR) (log_nonneg hL1) (logMod_nonneg P) hX hscale hcost
  let φ := (renameEquiv ℤ e).trans (homogeneousTranslation ℤ a)
  let F := φ f
  let w := fun i => homogeneousPointTranslation (-a) (z i ∘ e.symm)
  have hφ {m : ℕ} {g} (hg : IsHomogeneous (R := ℤ) (σ := Fin (n+3)) g m) :
      (φ.symm g).IsHomogeneous m :=
    (homogeneousTranslation_homogeneous (-a) hg).rename_isHomogeneous
  have heval (i) (g) : eval (z i) (φ.symm g) = eval (w i) g := by
    change eval _ (rename e.symm (homogeneousTranslation ℤ (-a) g)) = _
    rw [eval_rename, homogeneousTranslation_eval]; rfl
  have hF : F.IsHomogeneous d := homogeneousTranslation_homogeneous a hf.rename_isHomogeneous
  let m := Finsupp.single (0 : Fin (n+3)) d
  have hlc : F.coeff m = L := by
    change (homogeneousTranslation ℤ a (rename e f)).coeff (Finsupp.single 0 d) = L
    rw [homogeneousTranslation_pure_first a _ hf.rename_isHomogeneous, eval_rename, hL]
  have hm : m ∈ F.support := mem_support_iff.mpr (hlc ▸ hne)
  have hlead : m = MonomialOrder.lex.degree F := by
    apply MonomialOrder.lex.toSyn.injective
    exact le_antisymm (MonomialOrder.lex.le_degree hm) (MonomialOrder.degree_le_iff.mpr
      fun v hv => exponent_le_pure_first v ((le_totalDegree hv).trans hF.totalDegree_le))
  suffices ∃ g, IsPointAuxiliary F g M w by
    obtain ⟨g,hg,hgh,hgz,hnd⟩ := this
    refine ⟨M,hM,φ.symm g,φ.symm.injective.ne (by simpa), hφ hgh,
      fun i => (heval i g).trans (hgz i), fun hh => hnd ?_⟩
    simpa [F] using map_dvd φ hh
  by_contra h
  obtain ⟨s,b,hr,hi,hup⟩ := homogeneous_no_auxiliary_box_comparison MonomialOrder.lex F hF
    (by intro h0; simp [h0] at hm) hdM w (fun i => by
      rw [← heval, show φ.symm F = f from φ.symm_apply_apply _]; exact hz.eval_eq_zero i)
    (hρ.trans hρR) hbox (dvd_of_not_exists_isPointAuxiliary h) hm (.inl hlead)
    (0 : Fin (n+2)).succ (by positivity) hu (.inl (Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)))
  let G := fun j => φ.symm (monomial (homogeneousMonomials (n+2) M j) 1)
  have hG (j) : (G j).IsHomogeneous M := hφ (isHomogeneous_monomial _
    (homogeneousMonomials_degree (n+2) M j))
  have he : (Matrix.of fun i j => eval ((z ∘ b) i) (G j)) =
      evaluationMatrix (homogeneousMonomials (n+2) M) (w ∘ b) := by
    ext; simp [G, heval, eval_monomial, evaluationMatrix]
  have hs := lt_of_lt_of_le (Nat.mul_pos hd (Nat.choose_pos (by omega)))
    (hypersurface_rank_binomial_bounds (r := n+1) hdM hr).1
  obtain ⟨a',ha⟩ := hP.residues
  have hlow := smooth_determinant_lower hs f hf hd bad hbad (z := z ∘ b) (F := G)
    ⟨hG,fun i => hz.primitive (b i),fun i => hz.eval_eq_zero (b i),by rw [he]; exact hi⟩
    P a' ⟨ha.prime,ha.eval_eq_zero,ha.smooth,fun p hp i => ha.dvd_sub p hp (b i)⟩
      (fun p hp i => hP.unit p hp (b i))
  rw [he] at hlow
  rw [hlc, Nat.cast_add, Nat.cast_ofNat, show (n : ℝ)+2+1 = n+3 by ring] at hup
  exact (hgap s hr).not_ge (hlow.trans hup)

end
end CCDN
