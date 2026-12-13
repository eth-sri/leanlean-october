module

public import OAI.NumberTheory.DirichletL.Moments.SecondChildRadialWidth
public import OAI.NumberTheory.DirichletL.Moments.SourceBlockWindows

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondNonexceptionalScalar
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve RayFourExpansion CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondWholeKernel
open CenteredMomentSectorLocalization CenteredMomentSecondExceptionalFamily
open CenteredMomentSecondRadicalBudget CenteredMomentSourceBlockWindows
open CenteredMomentSourceDyadicShell

lemma scalar_cancel (K G V U c d x y h q M:ℝ)
    (hc:0<c)(hd:0<d)(hx:0<x)(hy:0<y)(hU:0<U)(hq:0≤q) :
    K/(Real.sqrt c*Real.sqrt d*Real.sqrt x*Real.sqrt y)*(G/U)/Real.sqrt (c*d)*
      (M*U*V*h)/(1+q)=M*(K*G*V/(c*d)*h/(x*y))/(1+q)*Real.sqrt (x*y) := by
  rw [Real.sqrt_mul hc.le,Real.sqrt_mul hx.le]
  have hc' :=Real.sqrt_pos.mpr hc |>.ne'
  have hd' :=Real.sqrt_pos.mpr hd |>.ne'
  have hx' :=Real.sqrt_pos.mpr hx |>.ne'
  have hy' :=Real.sqrt_pos.mpr hy |>.ne'
  have hq':1+q≠0:=by positivity
  field_simp
  ; ring_nf
  ; simp [Real.sq_sqrt,hc.le,hd.le,hx.le,hy.le]

section
variable (η:Character) (t:ℝ) (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (C D:HeckeIdeal) (hC:Supported C)
  (hD:Supported D) (U:Finset <| CommonIndex C D)

theorem physical_effective_scale (R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)(K:ℝ)(n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K<
      dyadicScale (n 0) := by
  obtain ⟨z,hzr,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hz with hpart
  · obtain ⟨I,hI,hIs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨J,hJ,hterm⟩:=Finset.exists_ne_zero_of_sum_ne_zero hIs
    have hw: (_:ℝ)≠0:=Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hterm).2).2
    exact dyadicWeight_support (n 0) (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).1).1 |>.2
  · exact False.elim <| hz rfl

def childEnvelope (n:Fin 4→ℤ):ℝ :=
  (fixedFactor:ℝ)*η.modulus.absNorm*(∏P∈U,P.val).absNorm*
    ⟮nonunitFrequencyGenerator C D U⟯.absNorm*dyadicScale (n 1)

end

theorem family_child_envelope {η:Character}{C D:HeckeIdeal}{hC:Supported C}{hD:Supported D}
    {U:Finset <| CommonIndex C D}{τ:RayCharacter→Character}(hf:Family η C D hC hD U τ)
    (t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)(R:ℝ)(rows:Finset HeckeO)
    (W:𝒮ℂ)(K:ℝ)(hK:0<K)(n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)(χ:RayCharacter) :
    (τ χ |>.modulus.absNorm:ℝ)*dyadicScale (n 1)≤childEnvelope η C D U n := by
  have hh := hf.physical_budget t S β R rows W K hK n hne χ |>.1
  exact mul_le_mul_of_nonneg_right (by
    have hhcast : (τ χ |>.modulus.absNorm:ℝ)≤
        (η.modulus.absNorm:ℝ)*fixedFactor*(∏P∈U,P.val).absNorm*
          ⟮nonunitFrequencyGenerator C D U⟯.absNorm := by exact_mod_cast hh
    simpa only [mul_comm (η.modulus.absNorm:ℝ) (fixedFactor:ℝ)] using hhcast) (dyadicScale_pos _).le

theorem actual_residual_sqrt_cap (η:Character)(t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)
    (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(U:Finset <| CommonIndex C D)
    (R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)(K:ℝ)(n:Fin 4→ℤ)
    (Hsource:ℝ)(hsource:∀I,β I≠0→𝒩 I≤Hsource)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3))≤
      4*Hsource/Real.sqrt (𝒩 C*D.absNorm) := by
  obtain ⟨I,J,hI,hJ,hwi,hwj⟩:=physicalBlock_column_witnesses η t S β C D hC hD U R rows W K n hne
  have hH :=Nat.cast_nonneg (C*(I:HeckeIdeal)).absNorm |>.trans <| hsource _ hI
  have hc:0<𝒩 C:=by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1
  have hx :=
    residual_window_bounds C I hC.1 0 Hsource (n 2) (Nat.cast_nonneg _) (hsource _ hI) hwi |>.2
  have hh:=Real.sqrt_le_sqrt <| mul_le_mul hx (residual_window_bounds D J hD.1 0 Hsource (n 3) (Nat.cast_nonneg _) (hsource _ hJ) hwj).2 (dyadicScale_pos _).le <| by positivity
  rw [show 4*Hsource/𝒩 C*(4*Hsource/𝒩 D)=
      (4*Hsource)^2/(𝒩 C*D.absNorm) by ring,Real.sqrt_div <| sq_nonneg _,Real.sqrt_sq <| by positivity] at hh
  exact hh

end OAI.SevenEighths.CenteredMomentSecondNonexceptionalScalar

namespace OAI.SevenEighths.CenteredMomentSecondRetainedRatioScalar
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondCanonicalScalar CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalLedger
open CenteredMomentSecondWholeKernel CenteredMomentSectorLocalization
open CenteredMomentSecondRadicalBudget CenteredMomentSecondNonexceptionalScalar

theorem ratio_penalty_le (r a:ℝ) (hr:0<r) (_ha:0≤a) (ha1:a≤1) :
    r/(1+r)*(max 1 <| 1/r)^a≤1 := by
  by_cases h:r≤1
  · have hi:1≤1/r:=(le_div_iff₀ hr).mpr <| by linarith
    rw [max_eq_right hi]
    calc
      _ ≤ 1/(1+r) := le_of_le_of_eq (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hi ha1) <| by positivity) <| by field_simp
      _≤1:=(div_le_one (by positivity)).mpr <| by linarith
  · rw [max_eq_left <| (div_le_one hr).mpr <| by linarith,Real.one_rpow,mul_one]
    bound

def retainedRatio (n:Fin 4→ℤ):ℝ :=
  dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))

variable (η:Character) (t:ℝ) (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (C D:HeckeIdeal) (hC:Supported C)
  (hD:Supported D) (U:Finset <| CommonIndex C D) (R:ℝ) (rows:Finset HeckeO) (W:𝒮ℂ) (K:ℝ) (_hK:0<K)
  (hK:0<K) (n:Fin 4→ℤ) (Hsource:ℝ) (hsource:∀I,β I≠0→𝒩 I≤Hsource)
  (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) (a:ℝ) (ha:0≤a) (ha1:a≤1)
include hne ha ha1

include _hK in
theorem actual_envelope_scalar_ratio :
    (outerScalar C D K n*normalizer C D U)/Real.sqrt (𝒩 C*D.absNorm)*
      childEnvelope η C D U n/
      (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))*
      (max 1 <| 1/retainedRatio n)^a≤
    (fixedFactor:ℝ)*η.modulus.absNorm*Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3)) := by
  have hc:0<𝒩 C:=by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1
  have hd:0<𝒩 D:=by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1
  have hu:0<𝒩 (∏P∈U,P.val):=by
    rw [map_prod,Nat.cast_prod]
    apply Finset.prod_pos
    intro P hP
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| by rw [←commonPrime_span C D hC P]; exact (commonPrime_supported C D hC P).1
  have hn (i:Fin 4):0<dyadicScale (n i):=dyadicScale_pos _
  let r:=dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))
  have hr :=div_pos (mul_pos (hn 0) <| hn 1) <| mul_pos (hn 2) <| hn 3
  have hscale := (physical_effective_scale η t S β C D hC hD U R rows W K n hne).le
  have he : secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K=
      K*⟮commonFrequencyGenerator C D⟯.absNorm*
        ⟮nonunitFrequencyGenerator C D U⟯.absNorm/(𝒩 C*D.absNorm) := by
    rw [secondEffectiveScale,←normValue_eq_embedding,normValue_mul]
    dsimp only [normValue]
    ring
  have hfrac : (secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K*
      dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))/(1+r)*
        (max 1 <| 1/r)^a≤1 := by
    apply le_trans _ <| ratio_penalty_le r a hr ha ha1
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hscale (dyadicScale_pos _).le) (mul_pos (hn 2) <| hn 3).le) <| by positivity) <| Real.rpow_nonneg (by positivity) _
  rw [outerScalar,normalizer,actual_partitionNormalizer C D hC]
  change _≤(fixedFactor:ℝ)*η.modulus.absNorm*Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3))
  rw [childEnvelope,scalar_cancel _ _ _ _ _ _ _ _ _ r _ hc hd
    (dyadicScale_pos _) (dyadicScale_pos _) hu hr.le,
    ←he]
  calc
    _=((fixedFactor:ℝ)*η.modulus.absNorm*Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3)))*
      ((secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K*
        dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))/(1+r)*(max 1 <| 1/r)^a):=by
      dsimp only [retainedRatio,r];ring
    _≤_:=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac
        <| show 0≤(fixedFactor:ℝ)*η.modulus.absNorm*Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3)) by positivity

include hK hsource in
theorem actual_source_envelope_scalar_ratio :
    (outerScalar C D K n*normalizer C D U)/Real.sqrt (𝒩 C*D.absNorm)*
      childEnvelope η C D U n/
      (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))*
      (max 1 <| 1/retainedRatio n)^a≤
    4*(fixedFactor:ℝ)*η.modulus.absNorm*Hsource/Real.sqrt (𝒩 C*D.absNorm) := by
  apply (actual_envelope_scalar_ratio η t S β C D hC hD U R rows W K hK n hne a ha ha1).trans
  convert (mul_le_mul_of_nonneg_left
    (actual_residual_sqrt_cap η t S β C D hC hD U R rows W K n Hsource hsource hne)
    <| show 0≤(fixedFactor:ℝ)*η.modulus.absNorm by positivity) using 1 ; ring

end OAI.SevenEighths.CenteredMomentSecondRetainedRatioScalar
