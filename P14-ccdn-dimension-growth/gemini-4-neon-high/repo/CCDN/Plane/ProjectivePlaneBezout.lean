/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveSection
public import CCDN.Height.ProjectiveZeroLocus
import CCDN.Hilbert.PlaneHilbert

/-! Sharp projective plane Bézout via the principal Hilbert function. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

variable {K : Type*} [Field K]

theorem principal_plane_hasProjectiveCurveDegree
    (f : MvPolynomial (Fin 3) K) {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    HasProjectiveCurveDegree (Ideal.span {f}) d := by
  refine ⟨d, (d : ℤ) - d.choose 2, fun M hM => ?_⟩
  have h := principal_homogeneous_hilbert_count f hf hf0 hM
  rw [Nat.add_comm 2 (M - d), Nat.add_comm 2 M, Nat.choose_symm_add, Nat.choose_symm_add] at h
  have hsum : (projectiveHilbertFunction (Ideal.span {f}) M : ℤ) + ((M - d + 2).choose 2 : ℤ) =
      ((M + 2).choose 2 : ℤ) := by exact_mod_cast h
  have hc0 : (2 : ℤ) * ((M + 2).choose 2 : ℤ) = ((M : ℤ) + 2) * (M + 1) := by
    exact_mod_cast two_mul_choose_add_two M
  have hc1 : (2 : ℤ) * ((M - d + 2).choose 2 : ℤ) = ((M : ℤ) - d + 2) * ((M : ℤ) - d + 1) := by
    exact_mod_cast two_mul_choose_add_two (M - d)
  have hc2 : (2 : ℤ) * (d.choose 2 : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
    have h2 := Nat.descFactorial_eq_factorial_mul_choose d 2
    norm_num [Nat.descFactorial_succ] at h2
    cases d with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at h2
      push_cast; have : (k : ℤ) * (k + 1) = 2 * ((k + 1).choose 2 : ℤ) := by exact_mod_cast h2
      nlinarith
  nlinarith

theorem projectiveIdealZeroLocus_span_singleton {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous d) :
    projectiveIdealZeroLocus (Ideal.span {f}) = projectiveZeroLocus f := by
  ext x; refine ⟨fun hx => projectiveIdealZeroLocus_rep hx f (Ideal.subset_span (by simp)), fun hx v hv hvx g hg => ?_⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
  rw [eval_mul, (mem_projectiveZeroLocus_mk hf v hv).mp (hvx ▸ hx), zero_mul]

theorem projective_plane_common_zeros_card_le {d m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : MvPolynomial (Fin 3) K) (hf : f.IsHomogeneous d) (hir : Irreducible f)
    (hg : g.IsHomogeneous m) (hfg : ¬ f ∣ g)
    (z : ι → Projectivization K (Fin 3 → K)) (hz : Function.Injective z)
    (hzf : ∀ i, z i ∈ projectiveZeroLocus f) (hzg : ∀ i, z i ∈ projectiveZeroLocus g) :
    Fintype.card ι ≤ d * m := by
  let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {f}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hir.prime
  exact projective_section_card_le_degree I (principal_plane_hasProjectiveCurveDegree f hf hir.ne_zero) g hg
    (by simpa only [I, Ideal.mem_span_singleton] using hfg) z hz
    (fun i => by change z i ∈ projectiveIdealZeroLocus (Ideal.span {f}); rw [projectiveIdealZeroLocus_span_singleton f hf]; exact hzf i) hzg

end
end CCDN
