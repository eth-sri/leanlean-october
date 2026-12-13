module

public import OAI.NumberTheory.DirichletL.Detector.PrincipalEulerIdentity

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler
open scoped Classical
open ActualEisensteinCubic ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]

variable (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (W V : ℂ)

def zeroIndexTerm (k m : ℕ) : ℂ :=
  (if k=0 then 1 else (χ^k) <| Ideal.Quotient.mk _ <| p^(6*m)) * W^k * V^m

omit [⟮p⟯.IsMaximal] in
lemma zeroIndex_inner_zero (hV : ‖V‖<1) :
    HasSum (zeroIndexTerm p χ W V 0 ·) <| 1/(1-V) := by
  simpa [zeroIndexTerm, one_div] using hasSum_geometric_of_norm_lt_one hV

include hp in
lemma zeroIndex_inner_pos (k : ℕ) (hk : k≠0) :
    HasSum (zeroIndexTerm p χ W V k) <| W^k := by
  apply hasSum_ite_eq 0 (W^k) |>.congr
  intro s
  apply Finset.sum_congr rfl
  intro m hm
  dsimp only
  unfold zeroIndexTerm
  rw [ite_eq_right hk, zero_index_scalar p hp χ k (6*m) hk]
  by_cases h : m=0
  · subst m; simp
  grind

def zeroIndexSeries : ℂ :=
  ∑' k, ∑' m, zeroIndexTerm p χ W V k m

include hp in
lemma zeroIndexSeries_eq (hW : ‖W‖<1) (hV : ‖V‖<1) :
    zeroIndexSeries p χ W V = 1/(1-V)+W/(1-W) := by
  have htail : HasSum (fun k => ∑' m, zeroIndexTerm p χ W V (k+1) m) <| W/(1-W) := by
    rw [show (fun k => ∑' m, zeroIndexTerm p χ W V (k+1) m) =
        (fun k => W * W^k) by
      funext k
      rw [zeroIndex_inner_pos p hp χ W V (k+1) (by omega) |>.tsum_eq, pow_succ]
      ring]
    simpa [div_eq_mul_inv] using hasSum_geometric_of_norm_lt_one hW |>.mul_left W
  simpa only [zeroIndexSeries, Finset.sum_range_one,
    zeroIndex_inner_zero p χ W V hV |>.tsum_eq] using HasSum.sum_range_add (f := fun k => ∑' m, zeroIndexTerm p χ W V k m) (k := 1) htail |>.tsum_eq

end OAI.SevenEighths.ProbeEuler
