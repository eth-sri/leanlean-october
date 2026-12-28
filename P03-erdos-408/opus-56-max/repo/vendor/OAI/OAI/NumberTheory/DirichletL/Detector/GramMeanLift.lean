module

public import OAI.NumberTheory.DirichletL.Detector.GramMean

public section

namespace OAI.SevenEighths.ProbeGramCommon

open CompletedGauss ConcretePrimeRowBridge CenteredMomentCorrelation

local notation "O" => ActualEisensteinCubic.O

theorem joint_mean_of_local_factor (Q P : Ideal O) [P.IsMaximal]
    (hg : goodLambda∉P) (hchar : ringChar (O⧸P)≠2)
    (c e : ℕ) (hc : 1≤c) (he : ¬6∣e) (hcop : IsCoprime Q (P^c))
    [Fintype (O⧸Q)] [Fintype (O⧸P^c)] [Fintype (O⧸Q*P^c)]
    (F : O→O→ℂ) (hF : ∀x z y,x-z∈Q → F x y=F z y) (d : O) :
    ∑x : O⧸Q*P^c,∑y : O⧸Q*P^c,
      (actualSextic P hg^e) (Ideal.Quotient.mk P (d*x.out))*F x.out y.out =0 := by
  let E := Ideal.quotientMulEquivQuotientProd Q (P^c) hcop
  have hE (x : O⧸Q*P^c) : E x=(Ideal.Quotient.mk Q x.out,Ideal.Quotient.mk (P^c) x.out) := by
    conv_lhs => rw [←Ideal.Quotient.mk_out x]
    rfl
  have hf (x : O⧸Q*P^c) (y : O) : F x.out y=F (E x).1.out y := by
    apply hF
    apply Ideal.Quotient.eq.mp
    rw [Ideal.Quotient.mk_out,hE]
  have hp (x : O⧸Q*P^c) : Ideal.Quotient.mk P (d*x.out)=
      Ideal.Quotient.mk P d*primePowerReduction P hc (E x).2 := by
    rw [map_mul,hE]
    rfl
  convert show ∑x : O⧸Q*P^c,∑y : O⧸Q*P^c, (actualSextic P hg^e) (Ideal.Quotient.mk P d* primePowerReduction P hc ((Ideal.quotientMulEquivQuotientProd Q (P^c) hcop x).2))* (fun x y=>F x.out y.out) ((Ideal.quotientMulEquivQuotientProd Q (P^c) hcop x).1) y =0 by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro y hy
      let E := Ideal.quotientMulEquivQuotientProd Q (P^c) hcop
      calc
        _ = _ := E.toEquiv.sum_comp (fun p=>
              (actualSextic P hg^e) (Ideal.Quotient.mk P d*primePowerReduction P hc p.2)*(fun x y=>F x.out y.out) p.1 y)
        _ = 0 := by
          rw [Fintype.sum_prod_type]
          simp_rw [←Finset.sum_mul, show ∑x : O⧸P^c,(actualSextic P hg^e) (Ideal.Quotient.mk P d*primePowerReduction P hc x) =0 by
              let : Fintype (O⧸P) := Fintype.ofFinite _
              simp_rw [map_mul]
              rw [←Finset.mul_sum,sum_reduction _ (primePowerReduction_surjective P hc),
                MulChar.sum_eq_zero_of_ne_one (by
                    intro h
                    have hd := (orderOf_dvd_iff_pow_eq_one).mpr h
                    rw [OAI.SevenEighths.CenteredMomentCanonical.actualSextic_order_six P hg hchar] at hd
                    exact he hd),mul_zero,mul_zero],zero_mul]
          simp using 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [hp,hf]
