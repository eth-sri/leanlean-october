module

public import OAI.NumberTheory.DirichletL.Detector.PrincipalEulerIdentity

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open ProbePrimePower

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p} : Ideal O).IsMaximal]

variable (χ : MulChar (O ⧸ Ideal.span {p}) ℂ) (W V : ℂ)

def zeroIndexTerm (k m)  :=
  (if k=0 then 1 else (χ^k) (Ideal.Quotient.mk _ (p^(6*m)))) * W^k * V^m

def zeroIndexSeries  :=
  ∑' k, ∑' m, zeroIndexTerm p χ W V k m

include hp in
lemma zeroIndexSeries_eq
    (hW : ‖W‖<1) (hV : ‖V‖<1) :
    zeroIndexSeries p χ W V = 1/(1-V)+W/(1-W) := by
  have hall := HasSum.sum_range_add (f := fun k => ∑' m, zeroIndexTerm p χ W V k m) (k := 1) (show HasSum (fun k => ∑' m, zeroIndexTerm p χ W V (k+1) m) (W/(1-W)) by
      rw [show (fun k => ∑' m, zeroIndexTerm p χ W V (k+1) m) = fun k => W * W^k by
          funext k
          rw [(show HasSum (fun m => zeroIndexTerm p χ W V (k+1) m) (W^(k+1)) by
              have hk : k+1 ≠0 := (by omega)
              apply (hasSum_ite_eq 0 (W^(k+1))).congr
              intro s
              apply Finset.sum_congr rfl
              intro m hm
              dsimp only
              unfold zeroIndexTerm
              rw [ite_eq_right hk, zero_index_scalar p hp χ (k+1) (6*m) hk]
              by_cases h : m=0
              · subst m; simp
              grind).tsum_eq, pow_succ]
          ring]
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hW).mul_left W)
  simpa only [zeroIndexSeries, Finset.sum_range_one,
    (show HasSum (fun m => zeroIndexTerm p χ W V 0 m) (1/(1-V)) by simpa [zeroIndexTerm, one_div] using hasSum_geometric_of_norm_lt_one hV).tsum_eq] using hall.tsum_eq
