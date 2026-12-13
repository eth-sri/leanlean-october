module

public import OAI.NumberTheory.DirichletL.Moments.SourceBlockWindows

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondPhysicalLedger
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondCanonicalScalar CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondWholeKernel CenteredMomentSectorLocalization
open CenteredMomentSourceBlockWindows CenteredMomentSecondPhysicalCost CenteredMomentSupport
open CenteredMomentSecondCanonicalLedger CenteredMomentForcing CenteredMomentSecondSectorFrequency
open CenteredMomentSmooth

theorem physicalBlock_effective_window (η:Character) (t:ℝ)
    (S:EisIdeals) (β:EisIdeal→ℂ) (C D:EisIdeal) (hC:Supported C) (hD:Supported D)
    (U:Finset <| CommonIndex C D) (R:ℝ) (rows:Finset Eis) (W:𝒮ℂ) (K:ℝ) (n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K
      <dyadicScale (n 0) := by
  obtain ⟨z,hzr,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hz with hpart
  · obtain ⟨I,hI,hIs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨J,hJ,hterm⟩:=Finset.exists_ne_zero_of_sum_ne_zero hIs
    have hw: (_:ℝ)≠0:=Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hterm).2).2
    exact dyadicWeight_support (n 0)
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).1).1 |>.2
  · exact False.elim <| hz rfl

lemma logb_one_add_sixth (Z x:ℝ) (hZ:1<Z) (hx:0<x) :
    Real.logb Z x/6≤Real.logb Z (1+x) := by
  have hp:0≤Real.logb Z (1+x):=Real.logb_nonneg hZ <| by linarith
  have hm:=Real.logb_le_logb_of_le hZ hx <| show x≤1+x by linarith
  linarith

theorem scalar_log_ledger (Z c d g u v f p K H a k₀ h₀ A B:ℝ)
    (hZ:1<Z) (hc:0<c) (hd:0<d) (hg:0<g) (hu:0<u) (hv:0<v)
    (hf:0<f) (hp:0<p) (hK:0<K) (hH:0<H) (ha:0<a)
    (hk₀:0<k₀) (hh₀:0<h₀) (hA:0<A) (hB:0<B)
    (hk:K*g*v/(c*d)≤k₀) (hleft:a*H/c≤A) (hright:a*H/d≤B) :
    Real.logb Z (K*g/(Real.sqrt c*Real.sqrt d*u*Real.sqrt A*Real.sqrt B)*
      h₀ ^ᵣ (1/6)/(1+k₀*h₀/(A*B))*H/(c*d)*p/f ^ᵣ (1/3))≤
      Real.logb Z H/3+5*Real.logb Z K/6-2*Real.logb Z a/3-
      (Real.logb Z c+Real.logb Z d-5*Real.logb Z g/6-Real.logb Z p+
        Real.logb Z u+Real.logb Z v/6+Real.logb Z f/3) := by
  have hklog:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos (mul_pos hK hg) hv) <| mul_pos hc hd) hk
  have hl:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos ha hH) hc) hleft
  have hr:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos ha hH) hd) hright
  have hdec:=logb_one_add_sixth Z (k₀*h₀/(A*B)) hZ <| by positivity
  rw [Real.logb_div (by positivity) <| by positivity,
    Real.logb_mul (by positivity) hv.ne',Real.logb_mul hK.ne' hg.ne',
    Real.logb_mul hc.ne' hd.ne'] at hklog
  rw [Real.logb_div (by positivity) hc.ne',Real.logb_mul ha.ne' hH.ne'] at hl
  rw [Real.logb_div (by positivity) hd.ne',Real.logb_mul ha.ne' hH.ne'] at hr
  rw [Real.logb_div (by positivity) <| by positivity,
    Real.logb_mul hk₀.ne' hh₀.ne',Real.logb_mul hA.ne' hB.ne'] at hdec
  simp (disch := positivity) only [Real.logb_div,
    Real.logb_mul,
    Real.logb_rpow_eq_mul_logb_of_pos hh₀,
    Real.logb_rpow_eq_mul_logb_of_pos hf,
    logb_sqrt Z c hc,logb_sqrt Z d hd,logb_sqrt Z A hA,logb_sqrt Z B hB]
  linarith

section
variable (C D:EisIdeal)

section
variable (U:Finset <| CommonIndex C D)

def forcingNorm : ℝ :=
  Ideal.absNorm <| forcingIdeal (fun P:CommonIndex C D=>P.val)
    (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U

def saving (Z:ℝ) : ℝ :=
  Real.logb Z 𝒩 C+Real.logb Z 𝒩 D-
    5*Real.logb Z 𝒩 ⟮commonFrequencyGenerator C D⟯/6-
    Real.logb Z 𝒩 (∏ P:CommonIndex C D,P.val)+
    Real.logb Z 𝒩 (∏ P∈U,P.val)+
    Real.logb Z 𝒩 ⟮nonunitFrequencyGenerator C D U⟯/6+
    Real.logb Z (forcingNorm C D U)/3

def centralPhysicalCost (K H:ℝ) (n:Fin 4→ℤ) : ℝ :=
  1/H*outerScalar C D K n*normalizer C D U*
    (dyadicScale <| n 1) ^ᵣ (1/6)/
      (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))*
    (H^2/(𝒩 C*D.absNorm))*𝒩 (∏ P:CommonIndex C D,P.val)/
    (forcingNorm C D U) ^ᵣ (1/3)

end

lemma common_product_pos (hC:Supported C) (V:Finset <| CommonIndex C D) :
    (0:ℝ)<Ideal.absNorm (∏P∈V,P.val) := by
  rw [map_prod,Nat.cast_prod]
  apply Finset.prod_pos
  intro P hP
  rw [←commonPrime_span C D hC P]
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    (commonPrime_supported C D hC P).1

end

section
variable (η:Character) (t:ℝ) (S:EisIdeals) (β:EisIdeal→ℂ) (C D:EisIdeal) (hC:Supported C)
  (hD:Supported D) (U:Finset <| CommonIndex C D)
include hC hD

theorem actual_physical_log_ledger (R:ℝ) (rows:Finset Eis) (W:𝒮ℂ) (K:ℝ) (n:Fin 4→ℤ)
    (hK:0<K) (H a Z:ℝ) (hH:0<H) (ha:0<a) (hZ:1<Z)
    (hlower:∀I:EisIdeal,β I≠0→a*H≤𝒩 I)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    Real.logb Z (centralPhysicalCost C D U K H n)≤
      Real.logb Z H/3+5*Real.logb Z K/6-2*Real.logb Z a/3-saving C D U Z := by
  have hc:(0:ℝ)<C.absNorm:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1
  have hd:(0:ℝ)<D.absNorm:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1
  have hg:(0:ℝ)<Ideal.absNorm ⟮commonFrequencyGenerator C D⟯:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| by simpa using commonFrequencyGenerator_ne_zero C D hC
  have hv:(0:ℝ)<Ideal.absNorm ⟮nonunitFrequencyGenerator C D U⟯:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| by simpa using nonunitFrequencyGenerator_ne_zero C D hC U
  have hu:=common_product_pos C D hC U
  have hp:=common_product_pos C D hC Finset.univ
  have hf:0<forcingNorm C D U:=common_product_pos C D hC _
  have hw:=physicalBlock_scale_lower η t S β C D hC hD U R rows W K n a H ha hlower hne
  have hl:a*H/𝒩 C≤dyadicScale (n 2):=by
    convert (le_div_iff₀ ha |>.mp hw.1) using 1; ring
  have hr:a*H/𝒩 D≤dyadicScale (n 3):=by
    convert (le_div_iff₀ ha |>.mp hw.2) using 1; ring
  have hk:=physicalBlock_effective_window η t S β C D hC hD U R rows W K n hne
  have he:secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K=
      K*𝒩 ⟮commonFrequencyGenerator C D⟯*
        Ideal.absNorm ⟮nonunitFrequencyGenerator C D U⟯/(𝒩 C*D.absNorm):=by
    simp only [secondEffectiveScale,map_mul,norm_mul,mul_pow,
      ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
    ring
  rw [he] at hk
  have hb:=scalar_log_ledger Z 𝒩 C 𝒩 D
    𝒩 ⟮commonFrequencyGenerator C D⟯
    𝒩 (∏P∈U,P.val)
    𝒩 ⟮nonunitFrequencyGenerator C D U⟯
    (forcingNorm C D U) 𝒩 (∏P:CommonIndex C D,P.val)
    K H a (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) (dyadicScale <| n 3)
    hZ hc hd hg hu hv hf hp hK hH ha (dyadicScale_pos _) (dyadicScale_pos _)
    (dyadicScale_pos _) (dyadicScale_pos _) hk.le hl hr
  change _≤Real.logb Z H/3+5*Real.logb Z K/6-2*Real.logb Z a/3-saving C D U Z at hb
  convert hb using 1
  congr 1
  rw [centralPhysicalCost,normalizer,actual_partitionNormalizer C D hC,outerScalar]
  field_simp

lemma centralPhysicalCost_pos (K H:ℝ) (hK:0<K) (hH:0<H) (n:Fin 4→ℤ) :
    0<centralPhysicalCost C D U K H n := by
  have hc:(0:ℝ)<C.absNorm:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1
  have hd:(0:ℝ)<D.absNorm:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1
  have hf:0<forcingNorm C D U:=common_product_pos C D hC _
  have hp:=common_product_pos C D hC Finset.univ
  have hu:=normalizer_pos C D hC U
  have hn0:=dyadicScale_pos <| n 0
  have hn1:=dyadicScale_pos <| n 1
  have hn2:=dyadicScale_pos <| n 2
  have hn3:=dyadicScale_pos <| n 3
  unfold centralPhysicalCost outerScalar
  positivity

end

variable (η:Character) (t:ℝ) (S:EisIdeals) (β:EisIdeal→ℂ) (C D:EisIdeal) (hC:Supported C)
  (hD:Supported D)

theorem actual_physical_cost_bound
    (U:Finset <| CommonIndex C D) (R:ℝ) (rows:Finset Eis) (W:𝒮ℂ) (K:ℝ) (n:Fin 4→ℤ)
    (hK:0<K) (H a Z:ℝ) (hH:0<H) (ha:0<a) (hZ:1<Z)
    (hlower:∀I:EisIdeal,β I≠0→a*H≤𝒩 I)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    centralPhysicalCost C D U K H n≤
      H ^ᵣ (1/3)*K ^ᵣ (5/6)*a ^ᵣ (-2/3)*Z^(-saving C D U Z) := by
  have hh:=actual_physical_log_ledger η t S β C D hC hD U R rows W K n hK H a Z hH ha hZ hlower hne
  apply Real.logb_le_logb hZ (centralPhysicalCost_pos C D hC hD U K H hK hH n)
    (show 0<H ^ᵣ (1/3)*K ^ᵣ (5/6)*a ^ᵣ (-2/3)*Z^(-saving C D U Z) by positivity) |>.mp
  simp (disch := positivity) only [Real.logb_mul,
    Real.logb_rpow_eq_mul_logb_of_pos hH,Real.logb_rpow_eq_mul_logb_of_pos hK,
    Real.logb_rpow_eq_mul_logb_of_pos ha,Real.logb_rpow (by linarith : 0<Z) hZ.ne']
  linarith

variable (hCD:primeSupport C=primeSupport D) (U:Finset <| CommonIndex C D)
include hCD

theorem actual_canonical_physical_cost (w:Eis) (hpart:canonicalPartition C D U w)
    (hcorr:idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0)
    (R:ℝ) (rows:Finset Eis) (W:𝒮ℂ) (K:ℝ) (n:Fin 4→ℤ)
    (hK:0<K) (H a Z:ℝ) (hH:0<H) (ha:0<a) (hZ:1<Z)
    (hlower:∀I:EisIdeal,β I≠0→a*H≤𝒩 I)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    centralPhysicalCost C D U K H n≤
      H ^ᵣ (1/3)*K ^ᵣ (5/6)*a ^ᵣ (-2/3)*
        Z^(-(Real.logb Z 𝒩 C+Real.logb Z 𝒩 D)/3) := by
  have hs:=actual_second_ledger_lower C D hC hD hCD U w hpart Z hZ hcorr
  change (Real.logb Z 𝒩 C+Real.logb Z 𝒩 D)/3≤saving C D U Z at hs
  exact actual_physical_cost_bound η t S β C D hC hD U R rows W K n hK H a Z hH ha hZ hlower hne |>.trans
    <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ.le <| by linarith) <| by positivity

variable (R:ℝ) (rows:Finset Eis) (hrows:∀z∈rows,z≠0) (W:𝒮ℂ) (K:ℝ)
include hrows

theorem physicalBlock_canonical_witness (hK:0<K) (n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    ∃z∈rows,canonicalPartition C D U (nonunitFrequencyGenerator C D U*z) ∧
      idealCorrelation C D hC hD
        (commonFrequencyGenerator C D*(nonunitFrequencyGenerator C D U*z))≠0 := by
  rw [physicalBlock_eq η t S β C D hC hD U R rows hrows W K hK n] at hne
  have hn:=right_ne_zero_of_mul hne
  unfold normalizedBlock at hn
  obtain ⟨z,hzr,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
  have hr:=left_ne_zero_of_mul hz
  refine ⟨z,hzr,by
    by_contra hp
    simp only [retainedScalar,canonicalPartitionScalar,hp,ite_false,zero_mul] at hr
    exact hr rfl,?_⟩
  intro hc
  let F:Eis→EisIdeal→EisIdeal→ℂ:=fun _ I J=>
    wholeKernel W (fun _=>CenteredMomentLogDyadic.logAnnulus)
      (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
      (Real.log <| secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K/
        dyadicScale (n 0)) (Real.log <| normValue z/dyadicScale (n 1))
      (Real.log <| 𝒩 I/dyadicScale (n 2))
      <| Real.log <| 𝒩 J/dyadicScale (n 3)
  have he:=sectorFrequency_zero_of_common η t S β C D hC hD hCD F
    (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*z)
    <| by simpa only [mul_assoc] using hc
  exact right_ne_zero_of_mul hz he

theorem original_block_physical_cost (n:Fin 4→ℤ)
    (hK:0<K) (H a Z:ℝ) (hH:0<H) (ha:0<a) (hZ:1<Z)
    (hlower:∀I:EisIdeal,β I≠0→a*H≤𝒩 I)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    centralPhysicalCost C D U K H n≤
      H ^ᵣ (1/3)*K ^ᵣ (5/6)*a ^ᵣ (-2/3)*
        Z^(-(Real.logb Z 𝒩 C+Real.logb Z 𝒩 D)/3) := by
  obtain ⟨z,hz,hpart,hcorr⟩:=physicalBlock_canonical_witness η t S β C D hC hD hCD U R rows hrows W K hK n hne
  apply actual_canonical_physical_cost <;> assumption

end OAI.SevenEighths.CenteredMomentSecondPhysicalLedger
