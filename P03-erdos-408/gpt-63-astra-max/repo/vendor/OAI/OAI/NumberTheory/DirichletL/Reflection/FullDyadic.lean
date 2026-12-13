module

public import OAI.NumberTheory.DirichletL.Reflection.CrudeCoefficient
public import OAI.NumberTheory.DirichletL.Reflection.RawTail

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CompletedDyadic InverseMoment
variable {ι : Type*} [Fintype ι] {N a c : Eis} {mode : Bool}

section
variable (G : PrimeFamily ι) (D : ControlledStratumArithmetic G.generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
  (hN : (9:Eis)*c∣N)
  (hbase : if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1)
  (hchar : ∀ i, ringChar (Eis⧸G.ideal i)≠2) (j : ι→ℕ) (hj : ∀ i, j i<6) (S : Finset ι) (u : Eisˣ)
  (m : ℕ)

def literalRawCoefficient (n b : EisIdeal) : ℂ :=
  if Squarefree n ∧ primaryGenerator n≠0 ∧ primaryGenerator b≠0 then
    (s.amplitude u m n b *
      (star D.fixedFactor*ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U (s.modelDualNumerator u m n b))*
      ∏ i, mixedActiveBracket G.generator_ne_zero G.generator_good j S D i (s.modelDualNumerator u m n b)) /
        ((ramifiedScale 1 completedRamifiedStep m*Real.sqrt 𝒩 n*𝒩 b:ℝ):ℂ)
  else 0

include hN hbase hchar hj in
lemma literalRawCoefficient_norm (n b : NonzeroDualIdeal) :
    ‖literalRawCoefficient G D s hc j S u m n.val b.val‖≤𝒩 (∏ i,G.ideal i) := by
  unfold literalRawCoefficient
  split_ifs
  · have hr : 1≤ramifiedScale 1 completedRamifiedStep m := by
      simpa only [ramifiedScale,one_mul] using one_le_pow₀ completedRamifiedStep_gt_one.le (n:=m)
    have hn : 1≤Real.sqrt 𝒩 n.val :=
      Real.le_sqrt (by norm_num) (Nat.cast_nonneg _) |>.mpr <| by simpa using norm_at_least_one n.val n.property
    have hden :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr hn) <| norm_at_least_one b.val b.property
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg <| le_trans zero_le_one hden]
    apply div_le_div_of_nonneg_right (literal_mixed_coefficient_crude G D s hc hN hbase hchar j hj S u m n.val b.val)
      (le_trans zero_le_one hden) |>.trans
    exact div_le_self (Nat.cast_nonneg _) hden
  · simp only [norm_zero]
    exact Nat.cast_nonneg _

end

def thetaRawIndex (t : ThetaFullIndex) : Eisˣ×RawTailIndex :=
  (t.1,t.2.1,⟨t.2.2.1.val,t.2.2.1.property.1.ne_zero⟩,
    ⟨t.2.2.2.val,primaryGenerator_ne_zero_ideal _ t.2.2.2.property⟩)

lemma thetaRawIndex_injective : Function.Injective thetaRawIndex := by
  rintro ⟨u,m,⟨n,hn⟩,⟨b,hb⟩⟩ ⟨v,k,⟨n',hn'⟩,⟨b',hb'⟩⟩ h
  simpa only [thetaRawIndex,Prod.mk.injEq,Subtype.mk.injEq] using h

section
variable (G : PrimeFamily ι)

section
variable (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)

def literalRawScale (X : ℝ) : ℝ :=
  X/(27*sourceCuspScale s.index^2*𝒩 ⟮c*∏ i,G.generator i⟯^2)

lemma literalRawScale_pos (hc : c≠0)
    (X : ℝ) (hX : 0<X) : 0<literalRawScale G s X := by
  have hn : (0:ℝ)<Ideal.absNorm ⟮c*∏ i,G.generator i⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr <| mul_ne_zero hc <| Finset.prod_ne_zero_iff.mpr fun i _ => G.generator_ne_zero i
  have hs := sourceCuspScale_pos s.index
  unfold literalRawScale
  positivity

end

variable (D : ControlledStratumArithmetic G.generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)

section
variable (j : ι→ℕ) (S : Finset ι) (W : ℝ→ℂ) (X : ℝ)

def literalRawSeries (t : Eisˣ×RawTailIndex) : ℂ :=
  rawDualKernelTerm (Vstar W) (literalRawScale G s X) 1 completedRamifiedStep
    (literalRawCoefficient G D s hc j S t.1) t.2

lemma literalRawSeries_support :
    Function.support (literalRawSeries G D s hc j S W X)⊆Set.range thetaRawIndex := by
  intro t ht
  have hp : Squarefree t.2.2.1.val ∧ primaryGenerator t.2.2.1.val≠0 ∧ primaryGenerator t.2.2.2.val≠0 := by
    by_contra hn
    exact ht <| by simp only [literalRawSeries,rawDualKernelTerm,literalRawCoefficient,ite_eq_right hn,zero_mul]
  exact ⟨(t.1,t.2.1,⟨t.2.2.1.val,hp.1,hp.2.1⟩,⟨t.2.2.2.val,hp.2.2⟩),rfl⟩

theorem mixedReflectedValue_eq_fullRaw :
    mixedReflectedValue D s G.generator_ne_zero hc G.generator_good j S W X=
      fixedRadialCoefficientScalar*s.stratumShapeFactor (c*∏ i,G.generator i)*
        ∑' t : Eisˣ×RawTailIndex, literalRawSeries G D s hc j S W X t := by
  unfold mixedReflectedValue
  congr 1
  refine tsum_congr ?_ |>.trans <| thetaRawIndex_injective.tsum_eq <| literalRawSeries_support G D s hc j S W X
  intro t
  have hx : sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency t)=
      s.modelDualNumerator t.1 t.2.1 t.2.2.1.val t.2.2.2.val := by
    rw [thetaFullFrequency_eq_fixedCuspArrayIndex]
    rfl
  unfold literalRawSeries rawDualKernelTerm literalRawCoefficient thetaRawIndex literalRawScale
  rw [ite_eq_left ⟨t.2.2.1.property.1,t.2.2.1.property.2,t.2.2.2.property⟩,hx]
  dsimp only
  simp only [ramifiedScale, one_mul]
  ring

end

theorem literalRawSeries_summable_norm
    (hN : (9:Eis)*c∣N) (hbase : if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1)
    (hchar : ∀ i, ringChar (Eis⧸G.ideal i)≠2) (j : ι→ℕ) (hj : ∀ i, j i<6)
    (S : Finset ι) (W : ℝ→ℂ) (lo hi : ℝ) (hlo : 0<lo)
    (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0<X) :
    Summable (‖literalRawSeries G D s hc j S W X ·‖) := by
  let := PrimaryIdealUnitReindex.finite_units
  let : Fintype Eisˣ := Fintype.ofFinite _
  apply summable_prod_of_nonneg (fun _ => norm_nonneg _) |>.mpr
  refine ⟨?_,hasSum_fintype _ |>.summable⟩
  intro u
  exact rawDualKernelTerm_summable_norm (Vstar W) lo hi hlo (Vstar_support W lo hi hWs)
    (Vstar_contDiff W lo hi hlo hWs hW) (literalRawScale G s X) 1 completedRamifiedStep
    𝒩 (∏ i,G.ideal i) (literalRawScale_pos G s hc X hX) (by norm_num)
    completedRamifiedStep_gt_one (Nat.cast_nonneg _) (literalRawCoefficient G D s hc j S u)
    <| literalRawCoefficient_norm G D s hc hN hbase hchar j hj S u

def literalDyadicBlock
    (j : ι→ℕ) (S : Finset ι) (W : ℝ→ℂ) (X : ℝ) (u : Eisˣ) (i : ℕ×ℕ×ℕ) : ℂ :=
  ∑ n : dualIdealDyad i.2.2, ∑ b : dualIdealDyad i.2.1,
    literalRawSeries G D s hc j S W X
      (u,i.1,⟨n.val,mem_dualIdealDyad _ _ |>.mp n.property |>.1⟩,
        ⟨b.val,mem_dualIdealDyad _ _ |>.mp b.property |>.1⟩)

theorem mixedReflectedValue_eq_dyadic
    (hN : (9:Eis)*c∣N) (hbase : if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1)
    (hchar : ∀ i, ringChar (Eis⧸G.ideal i)≠2) (j : ι→ℕ) (hj : ∀ i, j i<6)
    (S : Finset ι) (W : ℝ→ℂ) (lo hi : ℝ) (hlo : 0<lo)
    (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0<X) :
    mixedReflectedValue D s G.generator_ne_zero hc G.generator_good j S W X=
      fixedRadialCoefficientScalar*s.stratumShapeFactor (c*∏ i,G.generator i)*
        ∑' u : Eisˣ, ∑' i : ℕ×ℕ×ℕ, literalDyadicBlock G D s hc j S W X u i := by
  have hs := literalRawSeries_summable_norm G D s hc hN hbase hchar j hj S W lo hi hlo hWs hW X hX |>.of_norm
  rw [mixedReflectedValue_eq_fullRaw,hs.tsum_prod]
  congr 1
  apply tsum_congr
  intro u
  exact tsum_dualIdealDyads _ <| hs.prod_factor u

end

lemma dyadic_kernel_argument_lower (scale rho q : ℝ) (hs : 0≤scale)
    (hr : 0≤rho) (hq : 0≤q) (i : ℕ×ℕ×ℕ)
    (n : dualIdealDyad i.2.2) (b : dualIdealDyad i.2.1) :
    scale*ramifiedScale rho q i.1^3*(2:ℝ)^i.2.2*((2:ℝ)^i.2.1)^3/16 ≤
      scale*ramifiedScale rho q i.1^3*𝒩 n.val*𝒩 b.val^3 := by
  have hn := dualIdealDyad_bounds _ _ n.property |>.2.1
  have hb := dualIdealDyad_bounds _ _ b.property |>.2.1
  have hp : 0≤scale*ramifiedScale rho q i.1^3 := by
    unfold ramifiedScale
    positivity
  have hh' := mul_le_mul_of_nonneg_left (mul_le_mul hn (pow_le_pow_left₀ (by positivity) hb 3) (by positivity)
    <| Nat.cast_nonneg <| Ideal.absNorm n.val) hp
  nlinarith only [hh']

end OAI.SevenEighths.InverseReflectedPhase
