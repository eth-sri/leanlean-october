module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceNormalization
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic
public import OAI.NumberTheory.DirichletL.Moments.SourceLowerSupport
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalAmplitudePair

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstPhysicalSourceSupport

open ActualEisensteinCubic ConcreteTraceCRT ConcretePrimeRowBridge HeckeFamily CanonicalQuadraticSieve CenteredMomentCanonicalFirst CenteredMomentFirstPhysicalSource CenteredMomentCommonRadialData CenteredMomentSourceLowerSupport CenteredMomentExceptionalAmplitudePair

local notation "O"=>ActualEisensteinCubic.O

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

theorem original_column_lower {ι }[Fintype ι][DecidableEq ι]
    (s:Input ι)(R seed I)(a₁ a₂)(ha₁:0≤a₁)(ha₂:0≤a₂)
    (hs₁:∀x,s.W₁ x≠0→a₁≤x)(hs₂:∀x,s.W₂ x≠0→a₂≤x)
    (hn:CenteredMomentOriginalCommonHarmonic.coefficient s R seed I≠0):
    (∏i,s.lo i)*a₁*a₂*volume s.toData≤(I.absNorm:ℝ) := by
  have hh:=profile_column_lower R s.ν s.W s.P s.lo s.W₁ s.W₂ a₁ a₂
    s.X₁ s.X₂ s.Y₁ s.Y₂ (s.X₁*s.X₂) 1 1 seed s.P_pos
    (fun i=>(s.lo_pos i).le) ha₁ ha₂ s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos
    one_ne_zero one_ne_zero rfl s.same_product (fun i x hx=>(s.support i hx).1)
    hs₁ hs₂ (Fintype.piFinset s.pools) I (by
      positivity)
  simpa only [map_one,Nat.cast_one,mul_one,div_one,volume,mul_assoc] using hh

lemma log_window_upper (N H M)(hN:0<N)(hH:0<H)
    (hlog:|Real.log (N/H)|≤M):N≤Real.exp M*H := by
  have he:=Real.exp_le_exp.mpr (show Real.log (N/H)≤M by grind)
  rw [Real.exp_log (div_pos hN hH)] at he
  exact (div_le_iff₀ hH).mp he

theorem block_reference_lower (η)(m A)(t)(S)(c)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(E)
    (rows)(W)(V)(K K₀ H₀ A₀ B₀ a T M)
    (hA:0<A₀)(hB:0<B₀)(hsource:∀I,c I≠0→a*T≤(I.absNorm:ℝ))
    (hwin:∀i y,V i y≠0→|y|≤M)
    (hn:block η m A t S c C D hC hD E rows W V K K₀ H₀ A₀ B₀≠0):
    a*T≤ C.absNorm *Real.exp M*A₀ ∧
      a*T≤ D.absNorm *Real.exp M*B₀ := by
  obtain ⟨i,j,hi,hj,hwi,hwj⟩:=show ∃a:columns C C hC.1 S,∃b:columns C D hD.1 S, c (C*(a:Ideal O))≠0 ∧ c (D*(b:Ideal O))≠0 ∧ V 2 (Real.log (‖eisEmbedding (element C C hC.1 S a)‖^2/A₀))≠0 ∧ V 3 (Real.log (‖eisEmbedding (element C D hD.1 S b)‖^2/B₀))≠0 by
      have hs:=right_ne_zero_of_mul hn
      obtain ⟨z,hz,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hs
      obtain ⟨a,ha,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hs
      obtain ⟨b,hb,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hs
      dsimp only at hs
      split_ifs at hs with hab
      · have hc:=right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
        have hw:=right_ne_zero_of_mul (left_ne_zero_of_mul hs)
        refine ⟨a,b, left_ne_zero_of_mul (left_ne_zero_of_mul hc),?_, right_ne_zero_of_mul (left_ne_zero_of_mul hw), right_ne_zero_of_mul hw⟩
        · have hh:=right_ne_zero_of_mul hc
          rw [star_ne_zero] at hh
          exact left_ne_zero_of_mul hh
      grind
  have hli:=hwin 2 _ hwi
  have hlj:=hwin 3 _ hwj
  rw [show ‖eisEmbedding (element C C hC.1 S i)‖^2= (i:Ideal O).absNorm by rw [eisEmbedding_norm_sq_eq_absNorm_span,element_span]] at hli
  rw [show ‖eisEmbedding (element C D hD.1 S j)‖^2= (j:Ideal O).absNorm by rw [eisEmbedding_norm_sq_eq_absNorm_span,element_span]] at hlj
  have hsi:=hsource _ hi
  have hsj:=hsource _ hj
  simp only [map_mul,Nat.cast_mul] at hsi hsj
  constructor
  · exact hsi.trans (by nlinarith [log_window_upper _ _ M (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (column_supported C C hC.1 S i).1)) hA hli])
  · exact hsj.trans (by nlinarith [log_window_upper _ _ M (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (column_supported C D hD.1 S j).1)) hB hlj])

lemma reference_sqrt_lower (NC ND A₀ B₀ a T M)
    (hNC:0≤NC)(hND:0≤ND)(hA:0≤A₀)(_hB:0≤B₀)(ha:0≤a)(hT:0≤T)
    (hl:a*T≤NC*Real.exp M*A₀)(hr:a*T≤ND*Real.exp M*B₀):
    a*T≤Real.exp M*Real.sqrt (NC*ND)*(Real.sqrt A₀*Real.sqrt B₀) := by
  have hh:=mul_le_mul hl hr (mul_nonneg ha hT) (by positivity)
  have hsqrt:=Real.sqrt_le_sqrt (show (a*T)^2≤ NC*ND * Real.exp M ^2*(A₀*B₀) by linarith)
  rw [Real.sqrt_sq (mul_nonneg ha hT),
    Real.sqrt_mul (mul_nonneg (mul_nonneg hNC hND) (sq_nonneg _)),
    Real.sqrt_mul (mul_nonneg hNC hND),Real.sqrt_sq (Real.exp_pos M).le,
    Real.sqrt_mul hA] at hsqrt
  nlinarith
