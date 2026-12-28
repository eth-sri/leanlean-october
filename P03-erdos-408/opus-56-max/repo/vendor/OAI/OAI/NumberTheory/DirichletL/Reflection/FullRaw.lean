module

public import OAI.NumberTheory.DirichletL.Reflection.RawCoefficient

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss CompletedDyadic InverseMoment

open scoped Classical ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] {N a c : Eis} {mode : Bool}

def thetaRawIndex (t : ThetaFullIndex) : Eisˣ×RawTailIndex :=
  (t.1,t.2.1,⟨t.2.2.1.val,t.2.2.1.property.1.ne_zero⟩,
    ⟨t.2.2.2.val,primaryGenerator_ne_zero_ideal _ t.2.2.2.property⟩)

lemma thetaRawIndex_injective : Function.Injective thetaRawIndex := by
  rintro ⟨u,m,⟨n,hn⟩,⟨b,hb⟩⟩ ⟨v,k,⟨n',hn'⟩,⟨b',hb'⟩⟩ h
  simpa only [thetaRawIndex,Prod.mk.injEq,Subtype.mk.injEq] using h

variable (G : PrimeFamily ι)

section
variable (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))

def literalRawScale (X)  :=
  X/(27* sourceCuspScale s.index ^2* Ideal.absNorm (Ideal.span {c*∏ i,G.generator i}) ^2)

lemma literalRawScale_pos (hc : c≠0)
    (X) (hX : 0<X) : 0<literalRawScale G s X := by
  have hn : 0<Ideal.absNorm (Ideal.span {c*∏ i,G.generator i}) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr (fun i _ => G.generator_ne_zero i)))))
  have hs := sourceCuspScale_pos s.index
  unfold literalRawScale
  positivity

end

variable (D : ControlledStratumArithmetic G.generator N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0)

section
variable (j : ι→ℕ) (S : Finset ι) (W : ℝ→ℂ) (X : ℝ)

def literalRawSeries (t : Eisˣ×RawTailIndex)  :=
  rawDualKernelTerm (Vstar W) (literalRawScale G s X) 1 completedRamifiedStep
    (literalRawCoefficient G D s hc j S t.1) t.2

theorem mixedReflectedValue_eq_fullRaw :
    mixedReflectedValue D s G.generator_ne_zero hc G.generator_good j S W X=
      fixedRadialCoefficientScalar*s.stratumShapeFactor (c*∏ i,G.generator i)*
        ∑' t : Eisˣ×RawTailIndex, literalRawSeries G D s hc j S W X t := by
  unfold mixedReflectedValue
  congr 1
  refine (tsum_congr ?_).trans (thetaRawIndex_injective.tsum_eq (by
      intro t ht
      have hp : Squarefree t.2.2.1.val ∧ primaryGenerator t.2.2.1.val≠0 ∧ primaryGenerator t.2.2.2.val≠0 := by
        by_contra hn
        exact ht (by simp only [literalRawSeries,rawDualKernelTerm,literalRawCoefficient,ite_eq_right hn,zero_mul])
      exact ⟨(t.1,t.2.1,⟨t.2.2.1.val,hp.1,hp.2.1⟩,⟨t.2.2.2.val,hp.2.2⟩),rfl⟩))
  intro t
  unfold literalRawSeries rawDualKernelTerm literalRawCoefficient thetaRawIndex literalRawScale
  rw [ite_eq_left ⟨t.2.2.1.property.1,t.2.2.1.property.2,t.2.2.2.property⟩,show sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency t)= s.modelDualNumerator t.1 t.2.1 t.2.2.1.val t.2.2.2.val by
      rw [thetaFullFrequency_eq_fixedCuspArrayIndex]
      rfl]
  dsimp only
  simp only [ramifiedScale, one_mul]
  ring

end

theorem literalRawSeries_summable_norm
    (hN : 9 *c∣N) (hbase : if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1)
    (hchar : ∀ i, ringChar (Eis⧸G.ideal i)≠2) (j) (hj : ∀ i, j i<6)
    (S) (W) (lo hi) (hlo : 0<lo)
    (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W) (X) (hX : 0<X) :
    Summable (fun t => ‖literalRawSeries G D s hc j S W X t‖) := by
  let : Finite Eisˣ := PrimaryIdealUnitReindex.finite_units
  let : Fintype Eisˣ := Fintype.ofFinite _
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨?_,(hasSum_fintype _).summable⟩
  intro u
  exact rawDualKernelTerm_summable_norm (Vstar W) lo hi hlo (Vstar_support W lo hi hWs)
    (Vstar_contDiff W lo hi hlo hWs hW) (literalRawScale G s X) 1 completedRamifiedStep
    (Ideal.absNorm (∏ i,G.ideal i)) (literalRawScale_pos G s hc X hX) (by norm_num)
    completedRamifiedStep_gt_one (Nat.cast_nonneg _) (literalRawCoefficient G D s hc j S u)
    (literalRawCoefficient_norm G D s hc hN hbase hchar j hj S u)
