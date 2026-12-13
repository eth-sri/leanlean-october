module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge

theorem child_ball_unit_mem (u:Eisˣ)(R:ℝ)(k:Eis) :
    (u:Eis)*k∈nonzeroChildFrequencyBall 1 R ↔ k∈nonzeroChildFrequencyBall 1 R := by
  simp only [mem_nonzeroChildFrequencyBall 1 one_ne_zero,one_mul,
    GaussGeneratorTransport.norm_eisEmbedding_unit_mul]

theorem child_ball_unit_sum {A:Type*}[AddCommMonoid A](u:Eisˣ)(R:ℝ)(f:Eis→A) :
    ∑k∈nonzeroChildFrequencyBall 1 R,f ((u:Eis)*k)=
      ∑k∈nonzeroChildFrequencyBall 1 R,f k := by
  apply Finset.sum_bij fun k _=>(u:Eis)*k
  · intro k hk
    exact child_ball_unit_mem u R k |>.mpr hk
  · simp
  · intro y hy
    refine ⟨((u⁻¹:Eisˣ):Eis)*y,child_ball_unit_mem u⁻¹ R y |>.mpr hy,?_⟩
    simp
  · intros
    rfl

variable {ι σ:Type*}[DecidableEq ι]
  (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,goodLambda∉⟮p i⟯)

theorem canonical_ball_generator_energy
    (pool:Finset ι)(Ψ:Eis→*ℂ)(m:Eis)(I:EisIdeal)(hI:primaryGenerator I≠0)
    (slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)(W:ℝ→ℂ)(X K:ℝ) :
    (∑k∈nonzeroChildFrequencyBall 1 K,
      ‖finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator I) k slots lists a W X‖^2)=
    ∑k∈nonzeroChildFrequencyBall 1 K,
      ‖finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (idealGenerator I) k slots lists a W X‖^2 := by
  obtain ⟨u,hu⟩:=generator_eq_unit_primary I (idealGenerator I) (span_idealGenerator I) hI
  let P :=fun k=>
    ‖finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator I) k slots lists a W X‖^2
  have hrot:=child_ball_unit_sum (u^4) K P
  have he (k:Eis):
      ‖finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (idealGenerator I) k slots lists a W X‖^2=
      P (((u^4:Eisˣ):Eis)*k) := by
    rw [hu,finiteCanonicalMarkedRow_label_transfer]
    rfl
  simp only [he]
  exact hrot.symm

end

section
open scoped Classical FourierTransform ContDiff
open MeasureTheory CanonicalCubeSeparation JointLogSeparation CompletedHeight

section
variable (W:ℝ→ℂ) (a b:ℝ) (ha:0<a) (hs:Function.support W⊆Set.Icc a b) (hW:ContDiff ℝ ∞ W)
include hW

theorem reopening_coefficient_twist (theta:ℝ)
    (hT:ContDiff ℝ ∞ <| normTwistedSource W theta):
    reopeningCoefficient (normTwistedSource W theta) a b ha
      (normTwistedSource_support W theta |>.trans hs) hT=
      𝓕 (frequencyTwist (sourceLogProfile W a b ha hs hW) theta) :=by
  unfold reopeningCoefficient
  congr 1
  ext x
  simp only [sourceLogProfile_apply,frequencyTwist_apply,normTwistedSource,Real.log_exp]

theorem reopening_twisted_moment (J:ℕ):
    ∃C:ℝ,0≤C ∧ ∀theta:ℝ,∀hT:ContDiff ℝ ∞ <| normTwistedSource W theta,
      (∫ξ:ℝ,‖reopeningCoefficient (normTwistedSource W theta) a b ha
        (normTwistedSource_support W theta |>.trans hs) hT ξ‖*(1+|ξ|)^J)≤
      C*(1+‖theta‖)^(J+(volume:Measure ℝ).integrablePower) :=by
  obtain ⟨C,hC,he⟩:=frequencyTwist_fourier_moment J <| sourceLogProfile W a b ha hs hW
  refine ⟨C,hC,?_⟩
  intro theta hT
  rw [reopening_coefficient_twist W a b ha hs hW theta hT]
  simpa only [Real.norm_eq_abs,mul_comm] using he theta

theorem reopening_twisted_moment_squared (J:ℕ):
    ∃C:ℝ,0≤C ∧ ∀theta:ℝ,∀hT:ContDiff ℝ ∞ <| normTwistedSource W theta,
      (∫ξ:ℝ,‖reopeningCoefficient (normTwistedSource W theta) a b ha
        (normTwistedSource_support W theta |>.trans hs) hT ξ‖*(1+|ξ|)^J)^2≤
      C*(1+‖theta‖)^(2*(J+(volume:Measure ℝ).integrablePower)) :=by
  obtain ⟨C,hC,he⟩:=reopening_twisted_moment W a b ha hs hW J
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro theta hT
  simpa only [mul_pow,←pow_mul,Nat.mul_comm] using (pow_le_pow_left₀ (integral_nonneg fun ξ=>by positivity) (he theta hT) 2)

end
open CanonicalRowCompletion

theorem actual_cube_bin_count (b L eps:ℝ)(hb:0≤b)(hL:0≤L)(heps:0<eps) :
    ∃C:ℝ,0<C ∧ ∀X Z:ℝ,0≤X→1≤Z→X≤Z^L→
      (cubeLogRange b X |>.card:ℝ)^2≤C*Z^eps := by
  obtain ⟨C,hC,hh⟩:=cubeLogRange_sq_small_power b (3*eps/(L+1)) hb <| by positivity
  refine ⟨C,hC,?_⟩
  intro X Z hX hZ hXL
  have hz :=zero_lt_one.trans_le hZ
  have hscale:(Z^((L+1)/3))^3=Z^(L+1) := by
    rw [←Real.rpow_mul_natCast hz.le]
    congr 1
    ring
  have hpow:(Z^((L+1)/3))^(3*eps/(L+1))=Z^eps := by
    rw [←Real.rpow_mul hz.le]
    congr 1
    field_simp
  simpa only [hpow] using (hh X (Z^((L+1)/3)) hX (Real.one_le_rpow hZ <| by positivity)
    <| by rw [hscale];exact hXL.trans <| Real.rpow_le_rpow_of_exponent_le hZ <| by linarith)

end
open scoped Classical
open ActualEisensteinCubic

theorem second_label_weight_uniform (K:ℕ)(L eps:ℝ)(hL:0≤L)(heps:0<eps) :
    ∃C:ℝ,0<C ∧ ∀(Z V:ℝ),1≤Z→V≤L→∀I:EisIdeal,I≠0→
      𝒩 I≤Z^V→secondLabelWeight K I≤C*Z^eps := by
  let delta:=eps/(L+1)
  obtain ⟨C,hC,hh⟩:=ideal_divisor_power_small (9+4*K) delta <| div_pos heps <| by linarith
  refine ⟨C,hC,?_⟩
  intro Z V hZ hV I hI hnorm
  have hz :=zero_lt_one.trans_le hZ
  have hbudget:L*delta≤eps := by
    have he:(L+1)*delta=eps:=by dsimp [delta];field_simp
    nlinarith
  calc
    _ ≤ C*(Z^L)^delta := le_trans (hh I hI) <| by
      gcongr
      exact hnorm.trans <| Real.rpow_le_rpow_of_exponent_le hZ hV
    _=C*Z^(L*delta):=by rw [←Real.rpow_mul hz.le]
  gcongr

end OAI.SevenEighths.InverseMoment
