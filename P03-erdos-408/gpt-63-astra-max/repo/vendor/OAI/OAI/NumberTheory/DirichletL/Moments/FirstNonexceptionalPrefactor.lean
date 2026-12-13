module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceBound
public import OAI.NumberTheory.DirichletL.Moments.SourceBlockWindows
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalAmplitudePair
public import OAI.NumberTheory.DirichletL.Moments.FirstInactiveRadicalMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSourceSupport
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT HeckeFamily CanonicalQuadraticSieve
open CenteredMomentCanonicalFirst CenteredMomentFirstPhysicalSource CenteredMomentCommonRadialData
open CenteredMomentSourceLowerSupport CenteredMomentExceptionalAmplitudePair

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

theorem nonzero_columns (η:Character)(m A:Eis)(t:ℝ)(S:EisIdeals)(c:EisIdeal→ℂ)
    (C D:EisIdeal)(hC:Supported C)(hD:Supported D)(E:Finset <| CommonIndex C D)
    (rows:Finset Eis)(W:𝒮ℂ)(V:Fin 4→ℝ→ℂ)(K K₀ H₀ A₀ B₀:ℝ)
    (hn:block η m A t S c C D hC hD E rows W V K K₀ H₀ A₀ B₀≠0):
    ∃a:columns C C hC.1 S,∃b:columns C D hD.1 S,
      c (C*(a:EisIdeal))≠0 ∧ c (D*(b:EisIdeal))≠0 ∧
      V 2 (Real.log <| ‖eisEmbedding <| element C C hC.1 S a‖^2/A₀)≠0 ∧
      V 3 (Real.log <| ‖eisEmbedding <| element C D hD.1 S b‖^2/B₀)≠0 := by
  unfold block at hn
  have hs:=right_ne_zero_of_mul hn
  obtain ⟨z,hz,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨a,ha,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨b,hb,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hs
  dsimp only at hs
  split_ifs at hs with hab
  · have hc:=right_ne_zero_of_mul <| left_ne_zero_of_mul <| left_ne_zero_of_mul hs
    have hw:=right_ne_zero_of_mul <| left_ne_zero_of_mul hs
    refine ⟨a,b,?_,?_,?_,?_⟩
    · exact left_ne_zero_of_mul <| left_ne_zero_of_mul hc
    · have hh:=right_ne_zero_of_mul hc
      rw [star_ne_zero] at hh
      exact left_ne_zero_of_mul hh
    · exact right_ne_zero_of_mul <| left_ne_zero_of_mul hw
    · exact right_ne_zero_of_mul hw
  · exact False.elim <| hs rfl

theorem original_column_lower {ι:Type*}[Fintype ι][DecidableEq ι]
    (s:Input ι)(R seed I:EisIdeal)(a₁ a₂:ℝ)(ha₁:0≤a₁)(ha₂:0≤a₂)
    (hs₁:∀x,s.W₁ x≠0→a₁≤x)(hs₂:∀x,s.W₂ x≠0→a₂≤x)
    (hn:CenteredMomentOriginalCommonHarmonic.coefficient s R seed I≠0):
    (∏i,s.lo i)*a₁*a₂*volume s.toData≤𝒩 I := by
  have hh:=profile_column_lower R s.ν s.W s.P s.lo s.W₁ s.W₂ a₁ a₂
    s.X₁ s.X₂ s.Y₁ s.Y₂ (s.X₁*s.X₂) 1 1 seed s.P_pos
    (fun i=>s.lo_pos i |>.le) ha₁ ha₂ s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos
    one_ne_zero one_ne_zero rfl s.same_product (fun i x hx=>s.support i hx |>.1)
    hs₁ hs₂ (Fintype.piFinset s.pools) I hn
  simpa only [map_one,Nat.cast_one,mul_one,div_one,volume,mul_assoc] using hh

lemma log_window_upper (N H M:ℝ)(hN:0<N)(hH:0<H)
    (hlog:|Real.log <| N/H|≤M):N≤Real.exp M*H := by
  have he:=Real.exp_le_exp.mpr <| le_abs_self _ |>.trans hlog
  rw [Real.exp_log <| div_pos hN hH] at he
  exact div_le_iff₀ hH |>.mp he

theorem block_reference_lower (η:Character)(m A:Eis)(t:ℝ)(S:EisIdeals)(c:EisIdeal→ℂ)
    (C D:EisIdeal)(hC:Supported C)(hD:Supported D)(E:Finset <| CommonIndex C D)
    (rows:Finset Eis)(W:𝒮ℂ)(V:Fin 4→ℝ→ℂ)(K K₀ H₀ A₀ B₀ a T M:ℝ)
    (hA:0<A₀)(hB:0<B₀)(hsource:∀I,c I≠0→a*T≤𝒩 I)
    (hwin:∀i y,V i y≠0→|y|≤M)
    (hn:block η m A t S c C D hC hD E rows W V K K₀ H₀ A₀ B₀≠0):
    a*T≤𝒩 C*Real.exp M*A₀ ∧
      a*T≤𝒩 D*Real.exp M*B₀ := by
  obtain ⟨i,j,hi,hj,hwi,hwj⟩:=nonzero_columns η m A t S c C D hC hD E rows W V K K₀ H₀ A₀ B₀ hn
  have hiN:(0:ℝ)<(i:EisIdeal).absNorm:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr (column_supported C C hC.1 S i).1
  have hjN:(0:ℝ)<(j:EisIdeal).absNorm:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr (column_supported C D hD.1 S j).1
  have hni:‖eisEmbedding <| element C C hC.1 S i‖^2=𝒩 (i:EisIdeal):=by
    rw [eisEmbedding_norm_sq_eq_absNorm_span,element_span]
  have hnj:‖eisEmbedding <| element C D hD.1 S j‖^2=𝒩 (j:EisIdeal):=by
    rw [eisEmbedding_norm_sq_eq_absNorm_span,element_span]
  have hli:=hwin 2 _ hwi
  have hlj:=hwin 3 _ hwj
  rw [hni] at hli
  rw [hnj] at hlj
  have hsi:=hsource _ hi
  have hsj:=hsource _ hj
  simp only [map_mul,Nat.cast_mul] at hsi hsj
  constructor
  · exact hsi.trans <| by nlinarith [log_window_upper _ _ M hiN hA hli]
  · exact hsj.trans <| by nlinarith [log_window_upper _ _ M hjN hB hlj]

lemma reference_sqrt_lower (NC ND A₀ B₀ a T M:ℝ)
    (hNC:0≤NC)(hND:0≤ND)(hA:0≤A₀)(_hB:0≤B₀)(ha:0≤a)(hT:0≤T)
    (hl:a*T≤NC*Real.exp M*A₀)(hr:a*T≤ND*Real.exp M*B₀):
    a*T≤Real.exp M*Real.sqrt (NC*ND)*(Real.sqrt A₀*Real.sqrt B₀) := by
  have hs:(a*T)^2≤NC*ND*Real.exp M^2*(A₀*B₀):=by nlinarith [(mul_le_mul hl hr (mul_nonneg ha hT) (by positivity : 0≤NC*Real.exp M*A₀))]
  have hsqrt:=Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq <| mul_nonneg ha hT,
    Real.sqrt_mul <| mul_nonneg (mul_nonneg hNC hND) <| sq_nonneg _,
    Real.sqrt_mul <| mul_nonneg hNC hND,Real.sqrt_sq (Real.exp_pos M).le,
    Real.sqrt_mul hA] at hsqrt
  nlinarith [hsqrt]

end OAI.SevenEighths.CenteredMomentFirstPhysicalSourceSupport

namespace OAI.SevenEighths.CenteredMomentFirstNonexceptionalPrefactor
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve CenteredMomentCanonicalFirst
open CenteredMomentFirstPhysicalSource CenteredMomentFirstPhysicalSourceSupport

lemma pair_conductor_root (q₁ q₂ B:ℝ)(_h₁:0≤q₁)(h₂:0≤q₂)
    (hB:0≤B)(hb₁:q₁≤B)(hb₂:q₂≤B):Real.sqrt (q₁*q₂)≤B := by
  have hs:=Real.sqrt_le_sqrt <| mul_le_mul hb₁ hb₂ h₂ hB
  simpa only [←pow_two,Real.sqrt_sq hB] using hs

lemma scalar_conductor_algebra (s μ K T N E r C F q q₁ q₂:ℝ)
    (_hs:0≤s)(hμ:0≤μ)(hK:0≤K)(_hT:0<T)(hN:0<N)(hE:0<E)(hr:0<r)
    (hC:0≤C)(hF:0≤F)(hq:0≤q)(h₁:0≤q₁)(h₂:0≤q₂)
    (hscalar:s*T≤μ*C*K*Real.sqrt N/(E*r))
    (hc₁:q₁≤F*q*E*r^2)(hc₂:q₂≤F*q*E*r^2):
    s*T/N*Real.sqrt (q₁*q₂)≤μ*C*F*K*q*(r/Real.sqrt N) := by
  exact le_of_le_of_eq (mul_le_mul (div_le_div_of_nonneg_right hscalar hN.le) (pair_conductor_root q₁ q₂ (F*q*E*r^2) h₁ h₂ (by positivity) hc₁ hc₂)
        (Real.sqrt_nonneg _) <| by positivity) <| by
      grind

theorem weighted_scalar_volume (C D:EisIdeal)(hC:Supported C)(E:Finset <| CommonIndex C D)
    (K A₀ B₀ a T M:ℝ)(hK:0<K)(hA:0<A₀)(hB:0<B₀)(ha:0<a)(hT:0<T)
    (hl:a*T≤𝒩 C*Real.exp M*A₀)
    (hr:a*T≤𝒩 D*Real.exp M*B₀):
    ‖scalar C D hC E K A₀ B₀‖*T≤
      ‖inactiveWeight C D E‖*(Real.exp M/a)*K*Real.sqrt (𝒩 C*D.absNorm)/
        (‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
          ‖eisEmbedding <| activeConductor C D‖) := by
  have hs:=reference_sqrt_lower 𝒩 C 𝒩 D A₀ B₀ a T M
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA.le hB.le ha.le hT.le hl hr
  have hden:0<Real.sqrt A₀*Real.sqrt B₀:=mul_pos (Real.sqrt_pos.2 hA) <| Real.sqrt_pos.2 hB
  have hratio:T/(Real.sqrt A₀*Real.sqrt B₀)≤Real.exp M*Real.sqrt (𝒩 C*D.absNorm)/a:=by
    apply div_le_div_iff₀ hden ha |>.mpr
    nlinarith [hs]
  rw [scalar_norm C D hC E K A₀ B₀ hK hA hB]
  calc
    _=‖inactiveWeight C D E‖*K/
        (‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
          ‖eisEmbedding <| activeConductor C D‖)*(T/(Real.sqrt A₀*Real.sqrt B₀)):=by ring
    _≤‖inactiveWeight C D E‖*K/
        (‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
          ‖eisEmbedding <| activeConductor C D‖)*(Real.exp M*Real.sqrt (𝒩 C*D.absNorm)/a):=
      mul_le_mul_of_nonneg_left hratio <| by positivity
    _=_:=by ring

end OAI.SevenEighths.CenteredMomentFirstNonexceptionalPrefactor
