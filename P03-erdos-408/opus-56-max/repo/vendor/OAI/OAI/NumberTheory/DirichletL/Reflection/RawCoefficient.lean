module

public import OAI.NumberTheory.DirichletL.Reflection.CrudeCoefficient
public import OAI.NumberTheory.DirichletL.Reflection.RawTail

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss CompletedDyadic InverseMoment

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] {N a c : Eis} {mode : Bool}

variable (G : PrimeFamily ι) (D : ControlledStratumArithmetic G.generator N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0)

def literalRawCoefficient
    (j) (S) (u) (m) (n b : Ideal Eis)  :=
  if Squarefree n ∧ primaryGenerator n≠0 ∧ primaryGenerator b≠0 then
    (s.amplitude u m n b *
      (star D.fixedFactor*ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U (s.modelDualNumerator u m n b))*
      ∏ i, mixedActiveBracket G.generator_ne_zero G.generator_good j S D i (s.modelDualNumerator u m n b)) /
        (ramifiedScale 1 completedRamifiedStep m*Real.sqrt (Ideal.absNorm n)* Ideal.absNorm b :ℝ)
  else 0

lemma literalRawCoefficient_norm
    (hN : 9 *c∣N) (hbase : if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1)
    (hchar : ∀ i, ringChar (Eis⧸G.ideal i)≠2) (j) (hj : ∀ i, j i<6)
    (S) (u) (m) (n b : NonzeroDualIdeal) :
    ‖literalRawCoefficient G D s hc j S u m n.val b.val‖≤(Ideal.absNorm (∏ i,G.ideal i):ℝ) := by
  unfold literalRawCoefficient
  split_ifs
  · have hn : 1≤Real.sqrt (Ideal.absNorm n.val) :=
      (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by simpa using norm_at_least_one n.val n.property)
    have hb := norm_at_least_one b.val b.property
    have hden := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (show 1≤ramifiedScale 1 completedRamifiedStep m by simpa only [ramifiedScale,one_mul] using one_le_pow₀ completedRamifiedStep_gt_one.le (n:=m)) hn) hb
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (le_trans zero_le_one hden)]
    apply (div_le_div_of_nonneg_right (show ‖s.amplitude u m n.val b.val * (star D.fixedFactor*ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U (s.modelDualNumerator u m n.val b.val))* ∏ i, mixedActiveBracket G.generator_ne_zero G.generator_good j S D i (s.modelDualNumerator u m n.val b.val)‖≤ (Ideal.absNorm (∏ i,G.ideal i):ℝ) by
        rw [norm_mul,norm_mul,norm_mul,norm_star,D.fixedFactor_norm hN G.generator_product_primary hbase,
          ShortDraftCusp.A4BadPhase_norm,one_mul,mul_one]
        apply (mul_le_of_le_one_left (norm_nonneg _) (s.amplitude_norm u m n.val b.val)).trans
        rw [norm_prod,map_prod,Nat.cast_prod]
        exact Finset.prod_le_prod₀ (fun i hi => norm_nonneg _) (fun i hi => by
            rw [mixedActiveBracket_eq_signed, norm_mul,show ‖(if i∈S then (-1:ℂ) else 1)‖=1 by split_ifs <;> simp,one_mul,norm_mul,local_phase_norm D G.generator_ne_zero G.generator_good (by
                intro i
                rw [G.generator_span]
                exact hchar i) i _ (by
                unfold markedActiveExponent
                grind),one_mul]
            apply (norm_bracket_le_card _ _ _).trans_eq
            rw [show Fintype.card (Eis⧸Ideal.span {G.generator i})=Ideal.absNorm (Ideal.span {G.generator i}) by rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card],G.generator_span]))
      (le_trans zero_le_one hden)).trans
    exact div_le_self (Nat.cast_nonneg _) hden
  · simp only [norm_zero]
    exact Nat.cast_nonneg _
