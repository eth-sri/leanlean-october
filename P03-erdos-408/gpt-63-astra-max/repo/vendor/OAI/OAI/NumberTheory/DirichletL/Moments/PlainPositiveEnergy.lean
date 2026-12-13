module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionary
public import OAI.NumberTheory.DirichletL.Moments.NaturalRadialCutoff

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentPlainGlobalBound
open scoped Classical Topology ContDiff
open Set MeasureTheory Complex HeckeFamily HeckeDyadic

theorem weighted_central (χ:Character)(W:ℝ→ℂ)(D freq C K T:ℝ)
    (hD:0<D)(hC:0≤C)(hK:0≤K)(hT:0≤T)
    (hm:∀t:ℝ,(1+|t|)^4*‖mellin W <| ((1/2:ℝ):ℂ)+t*I‖≤C)
    (hs:∀t∈Icc (-T) T,‖series χ false <| ((1/2:ℝ):ℂ)+t*I+shift 0 freq‖≤K*(1+|t|)^2):
    ‖∫t:ℝ in -T..T,integrand χ false W D 0 freq (((1/2:ℝ):ℂ)+t*I)‖≤C*K*Real.pi:=by
  rw [intervalIntegral.integral_of_le (by linarith : -T≤T)]
  have hint:=integrable_inv_one_add_sq.const_mul <| C*K
  calc
    _ ≤ ∫t:ℝ,C*K*(1+t^2)⁻¹ :=
      le_trans (by
      apply norm_integral_le_of_norm_le hint.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [integrand_norm χ false W D 0 freq hD]
      have hm':(1+|t|)^2*(‖mellin W <| ((1/2:ℝ):ℂ)+t*I‖*(1+|t|)^2)≤C:=by
        nlinarith only [hm t]
      have hb:=CubicReflectionKernel.weighted_two_to_cauchy
        (mul_nonneg (norm_nonneg _) <| sq_nonneg _) t hm'
      have hh:=mul_le_mul_of_nonneg_left (hs t ⟨ht.1.le,ht.2⟩)
        <| norm_nonneg <| mellin W <| ((1/2:ℝ):ℂ)+t*I
      have hbK:=mul_le_mul_of_nonneg_right hb hK
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,mul_zero,I_im,zero_mul,
        sub_self,add_zero]
      norm_num only [add_zero,sub_self,Real.rpow_zero,mul_one]
      apply hh.trans
      convert hbK using 1 <;> ring) <| integral_mono_measure Measure.restrict_le_self (by filter_upwards [] with t; positivity) hint
    _=_:=by rw [integral_const_mul,integral_univ_inv_one_add_sq]

theorem finite_strip_bound (χ:Character)(hχ:χ.residue≠1)(W:ℝ→ℂ)(a b:ℝ)(ha:0<a)
    (hWs:Function.support W⊆Icc a b)(hW:ContDiff ℝ ∞ W)
    (D freq C K:ℝ)(hD:1≤D)(hC:0≤C)(hK:0≤K)
    (hm:∀x∈Icc (1/2:ℝ) 2,∀t:ℝ,(1+|t|)^6*‖mellin W <| (x:ℂ)+t*I‖≤C)
    (hs:∀x∈Icc (1/2:ℝ) 2,∀t:ℝ,
      ‖series χ false <| (x:ℂ)+t*I+shift 0 freq‖≤K*(1+|t|)^2):
    ‖polynomial χ false W D 0 freq‖≤1/(2*Real.pi)*
      (C*K*Real.pi+3*C*K+C*HeckeReciprocalBound.bound 2*Real.pi):=by
  have hD0 :=zero_lt_one.trans_le hD
  have hm4 (x:ℝ)(hx:x∈Icc (1/2:ℝ) 2)(t:ℝ):
      (1+|t|)^4*‖mellin W <| (x:ℂ)+t*I‖≤C:=by
    apply le_trans _ <| hm x hx t
    gcongr
    · simp
    · norm_num
  have hcent:=weighted_central χ W D freq C K D hD0 hC hK hD0.le
    (hm4 _ <| by norm_num) fun t _=>hs _ (by norm_num) t
  have hg (x:ℝ)(hx:x∈Icc (1/2:ℝ) 2)(y:ℝ)(hy:|y|=D):
      ‖series χ false <| (x:ℂ)+y*I+shift 0 freq‖≤K*(1+D)^2:=by
    simpa only [hy] using hs x hx y
  have hlo:=horizontal_join_bound χ false W D 0 freq (1/2) 2 (-D) C (K*(1+D)^2) 4
    hD (by norm_num) hC (by positivity) (fun x hx=>hm4 x hx <| -D)
    fun x hx=>hg x hx (-D) <| by simp [abs_of_nonneg hD0.le]
  have hhi:=horizontal_join_bound χ false W D 0 freq (1/2) 2 D C (K*(1+D)^2) 4
    hD (by norm_num) hC (by positivity) (fun x hx=>hm4 x hx D)
    fun x hx=>hg x hx D <| abs_of_nonneg hD0.le
  have htail:=absolute_tail_bound χ false W D 2 0 freq C D 4 hD0 (by norm_num) hC hD0.le
    <| hm _ <| by norm_num
  have hpower:D ^ᵣ (3/2)≤(1+D)^2:=by
    have hp:D ^ᵣ (3/2)≤D ^ᵣ 2:=Real.rpow_le_rpow_of_exponent_le hD <| by norm_num
    rw [Real.rpow_two] at hp
    nlinarith
  have hratio :=div_le_one (by positivity) |>.mpr hpower
  have hratio4:D ^ᵣ (3/2)/(1+D)^4≤1:=by
    apply div_le_one (by positivity) |>.mpr
    apply hpower.trans
    exact pow_le_pow_right₀ (by linarith : 1≤1+D) (by norm_num : 2≤4)
  have hj:C*D ^ᵣ (3/2)*(K*(1+D)^2)/(1+D)^4*(3/2)≤3/2*C*K:=by
    have he:C*D ^ᵣ (3/2)*(K*(1+D)^2)/(1+D)^4*(3/2)=
        3/2*C*K*(D ^ᵣ (3/2)/(1+D)^2):=by field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hratio
  have ht:C*D ^ᵣ (3/2)*HeckeReciprocalBound.bound 2/(1+D)^4*Real.pi≤
      C*HeckeReciprocalBound.bound 2*Real.pi:=by
    have hb:0≤HeckeReciprocalBound.bound 2:=tsum_nonneg fun _=>norm_nonneg _
    have he:C*D ^ᵣ (3/2)*HeckeReciprocalBound.bound 2/(1+D)^4*Real.pi=
        C*HeckeReciprocalBound.bound 2*Real.pi*(D ^ᵣ (3/2)/(1+D)^4):=by ring
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hratio4
  norm_num only [add_zero,show (2:ℝ)-1/2=3/2 by norm_num,show |(2:ℝ)-1/2|=3/2 by norm_num,
    abs_neg,abs_of_nonneg hD0.le] at hlo hhi htail
  rw [polynomial_finite_shift χ hχ false W a b ha hWs hW D 0 freq (1/2) 2 D hD0
    (by norm_num) hD0.le <| by simp,norm_mul]
  rw [show ‖(1/(2*Real.pi):ℂ)‖=(1/(2*Real.pi):ℝ) by
    simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]]
  apply mul_le_mul_of_nonneg_left (norm_four_sides _ _ _ _ |>.trans ?_) <| by positivity
  simp only [ofReal_neg] at hlo
  linarith [hlo.trans hj,hhi.trans hj,htail.trans ht]

end OAI.SevenEighths.CenteredMomentPlainGlobalBound

namespace OAI.SevenEighths.CenteredMomentPlainGlobalActual
open scoped Classical Topology ContDiff
open Set Complex HeckeFamily HeckeDyadic CenteredMomentPlainGlobalBound

theorem global_polynomial_bound (a b:ℝ)(ha:0<a):
    ∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
    ∀W:𝒮ℂ,Function.support (W:ℝ→ℂ)⊆Icc a b→
    ∀χ:Character,χ.residue≠1→∀D freq:ℝ,1≤D→
      ‖polynomial χ false W D 0 freq‖≤
        C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W*
          (χ.modulus.absNorm:ℝ)*(3+|freq|)^2:=by
  obtain ⟨S,Cm,hCm,hm⟩:=profile_strip_decay a b ha (1/2) 2 6
  obtain ⟨Cg,hCg,hg⟩:=original_upper_strip (3/10) <| by norm_num
  let E:=HeckeReciprocalBound.bound 2
  have hE:0≤E:=tsum_nonneg fun _=>norm_nonneg _
  let C :=Cm*(Cg*(Real.pi+3)+E*Real.pi)/(2*Real.pi)
  refine ⟨S,C,(div_pos (mul_pos hCm <| add_pos_of_pos_of_nonneg
    (mul_pos hCg <| by positivity) <| mul_nonneg hE Real.pi_pos.le) <| by positivity),?_⟩
  intro W hWs χ hχ D freq hD
  let Q:ℝ:=χ.modulus.absNorm
  let V :=3+|freq|
  let B :=S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hB:0≤B:=apply_nonneg _ _
  have hQ:1≤Q:=by
    dsimp [Q]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot
  have hV:1≤V:=by dsimp [V]; linarith [abs_nonneg freq]
  have hQ0 :=zero_le_one.trans hQ
  have hrad :=radical_norm_le_modulus χ
  have hcost:Q ^ᵣ (3/5)*𝒩 (HeckeDeletionBounds.radical χ.modulus) ^ᵣ (1/10+3/10)≤Q:=le_of_le_of_eq (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad <| by norm_num) <| Real.rpow_nonneg hQ0 _) <| by rw [←Real.rpow_add <| zero_lt_one.trans_le hQ]; norm_num
  have hgrowth (x:ℝ)(hx:x∈Icc (1/2:ℝ) 2)(t:ℝ):
      ‖series χ false <| (x:ℂ)+t*I+HeckeDyadic.shift 0 freq‖≤Cg*Q*V^2*(1+|t|)^2:=by
    have hs:-(1/10:ℝ)≤(((x:ℂ)+t*I+HeckeDyadic.shift 0 freq)).re:=by simp [HeckeDyadic.shift]; linarith [hx.1]
    have hh:=hg χ hχ _ hs
    rw [show (((x:ℂ)+t*I+HeckeDyadic.shift 0 freq)).im=t-freq by simp [HeckeDyadic.shift,sub_eq_add_neg]] at hh
    have ht:3+|t-freq|≤V*(1+|t|):=by
      dsimp [V]
      have hab:=abs_sub t freq
      nlinarith [abs_nonneg t,abs_nonneg freq,mul_nonneg (abs_nonneg t) (abs_nonneg freq)]
    apply hh.trans
    change Cg*Q ^ᵣ (3/5)*𝒩 (HeckeDeletionBounds.radical χ.modulus) ^ᵣ (1/10+3/10)*
      (3+|t-freq|)^2≤_
    convert (mul_le_mul (mul_le_mul_of_nonneg_left hcost hCg.le)
      (pow_le_pow_left₀ (by positivity) ht 2) (by positivity) <| mul_nonneg hCg.le hQ0) using 1 <;> ring
  have hb:=finite_strip_bound χ hχ W a b ha hWs (W.smooth ⊤) D freq (Cm*B) (Cg*Q*V^2)
    hD (mul_nonneg hCm.le hB) (by positivity) (hm W hWs) hgrowth
  have hQV:1≤Q*V^2:=one_le_mul_of_one_le_of_one_le hQ <| one_le_pow₀ hV
  have he:E≤E*(Q*V^2):=le_mul_of_one_le_right hE hQV
  apply hb.trans
  dsimp only [C]
  change _≤Cm*(Cg*(Real.pi+3)+E*Real.pi)/(2*Real.pi)*B*Q*V^2
  have hCe: Cm*B*E*Real.pi≤Cm*B*(E*(Q*V^2))*Real.pi:=by gcongr
  dsimp only [E] at hCe ⊢
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (add_le_add_right hCe _) <| by positivity) <| by ring

end OAI.SevenEighths.CenteredMomentPlainGlobalActual

namespace OAI.SevenEighths.CenteredMomentPlainGlobalEnergy
open scoped Classical ContDiff
open HeckeFamily HeckeDyadic CenteredMomentCoreFloor CenteredMomentPositiveSummability
open CenteredMomentRadialEligibleEnergy (Radial)
open QuadraticInitialBound ConcreteTraceCRT CenteredMomentHeckeTwist CenteredMomentTwist
open CenteredMomentDetectorDictionary HeckeInverseAmplification CenteredMomentHeckeHeight
open CenteredMomentLattice CenteredMomentHeckeCancellation CenteredMomentAbsoluteEnergy

theorem plain_height_norm (χ:Character)(W:ℝ→ℂ)(a b:ℝ)(ha:0<a)
    (hs:Function.support W⊆Set.Icc a b)(hW:ContDiff ℝ ∞ W)(t X:ℝ)(hX:0<X):
    ‖(Real.sqrt X:ℂ)⁻¹*twistedIdealSum χ W t X‖=
      ‖polynomial χ false W X 0 t‖:=by
  have hp:(normPowerProfile W a b ha hs hW t:ℝ→ℂ)=twistProfile W 0 t:=by
    funext x
    rw [normPowerProfile_apply]
    unfold twistProfile HeckeDyadic.shift
    simp only [Complex.ofReal_zero,zero_sub,neg_neg]
    rw [mul_comm Complex.I (t:ℂ)]
    ring
  rw [twistedIdealSum_scale χ W a b ha hs hW t X hX]
  rw [show idealSum χ (normPowerProfile W a b ha hs hW t) X=
      twistedIdealSum χ (normPowerProfile W a b ha hs hW t) 0 X by
    simp [idealSum,twistedIdealSum]]
  have he:(Real.sqrt X:ℂ)⁻¹*((X:ℂ)^(Complex.I*t)*
      twistedIdealSum χ (normPowerProfile W a b ha hs hW t) 0 X)=
      (X:ℂ)^(Complex.I*t)*polynomial χ false W X 0 t:=by
    rw [←polynomial_twistProfile,←hp,plain_zero_height _ _ X hX]
    ring
  rw [he,norm_mul,norm_real_imaginary_power X t hX,one_mul]

theorem zero_row_norm (η χ:Character)(mask A z:HeckeO)
    (hrow:∀n,elementCoeff χ n=CanonicalRowCompletion.rowTwist (HeckeRowClosure.elementHom η) mask 1 (A*z) n)
    (W₁ W₂:ℝ→ℂ)(a b:ℝ)(ha:0<a)(hs₁:Function.support W₁⊆Set.Icc a b)
    (hs₂:Function.support W₂⊆Set.Icc a b)(hW₁:ContDiff ℝ ∞ W₁)(hW₂:ContDiff ℝ ∞ W₂)
    (t X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂):
    ‖zeroRow η mask A z t W₁ W₂ X₁ X₂‖=
      ‖polynomial χ false W₁ X₁ 0 t‖*‖polynomial χ false W₂ X₂ 0 t‖:=by
  unfold zeroRow
  rw [rowTwistedSum_eq η χ mask A z hrow,rowTwistedSum_eq η χ mask A z hrow,
    Real.sqrt_mul hX₁.le,Complex.ofReal_mul,mul_inv_rev]
  have he:(Real.sqrt X₂:ℂ)⁻¹*(Real.sqrt X₁:ℂ)⁻¹*
      (twistedIdealSum χ W₁ t X₁*twistedIdealSum χ W₂ t X₂)=
      (Real.sqrt X₁:ℂ)⁻¹*twistedIdealSum χ W₁ t X₁*
      ((Real.sqrt X₂:ℂ)⁻¹*twistedIdealSum χ W₂ t X₂):=by ring
  rw [he,norm_mul,plain_height_norm χ W₁ a b ha hs₁ hW₁ t X₁ hX₁,
    plain_height_norm χ W₂ a b ha hs₂ hW₂ t X₂ hX₂]

theorem radial_bound_on_keep (F:HeckeO→ℂ)(r:Radial)(B:ℝ)(hB:0≤B)
    (hF:∀z,r.keep z→‖F z‖≤B):
    (∑'z:HeckeO,if r.keep z then ‖F z‖^2*(r.profile <| ‖eisEmbedding z‖^2/r.scale).re else 0)≤
      diagonalControl r.profile*max 1 r.scale*B^2:=by
  have hb:∀z,‖(if r.keep z then F z else 0)‖≤B:=by
    intro z
    by_cases h:r.keep z
    · simp [*]
    · simp [*]
  have hs:=bounded_radial_summable _ B hb r.keep r.profile r.scale r.scale_pos
  have heq:(fun z:HeckeO=>if r.keep z then
      ‖(if r.keep z then F z else 0)‖^2*(r.profile <| ‖eisEmbedding z‖^2/r.scale).re else 0)=
      (fun z:HeckeO=>if r.keep z then ‖F z‖^2*(r.profile <| ‖eisEmbedding z‖^2/r.scale).re else 0):=by
    funext z
    split_ifs <;> rfl
  rw [heq] at hs
  have hh:=hs.tsum_le_tsum (g:=fun z:HeckeO=>B^2*‖r.profile <| ‖eisEmbedding z‖^2/r.scale‖) (fun z=>by
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _) |>.trans
        <| mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF z hk) 2) <| norm_nonneg _
    · positivity) <| radial_norm_summable r.profile r.scale r.scale_pos |>.mul_left <| B^2
  rw [tsum_mul_left] at hh
  exact hh.trans <| mul_le_mul_of_nonneg_left
    (radial_weight_lattice_bound_all r.profile r.scale r.scale_pos) (sq_nonneg B) |>.trans_eq <| by ring

end OAI.SevenEighths.CenteredMomentPlainGlobalEnergy

namespace OAI.SevenEighths.CenteredMomentPlainPositiveScale
open scoped Classical ContDiff
open HeckeFamily HeckeDyadic CenteredMomentPlainGlobalActual CenteredMomentPlainGlobalEnergy
open CenteredMomentHeckeTwist

theorem small_polynomial (χ:Character)(W:𝒮ℂ)(a b:ℝ)(ha:0<a)
    (hWs:Function.support (W:ℝ→ℂ)⊆Set.Icc a b)(D freq:ℝ)(hD:0<D)(hD1:D≤1):
    ‖polynomial χ false W D 0 freq‖≤
      128*max 0 b*SchwartzMap.seminorm ℝ 0 0 W:=by
  let B:=SchwartzMap.seminorm ℝ 0 0 W
  have hB:0≤B:=apply_nonneg _ _
  have hs:=twistedIdealSum_absolute χ W a (max 0 b) B ha (le_max_left _ _) hB (by
    intro x hx
    exact ⟨hWs hx |>.1,hWs hx |>.2.trans <| le_max_right _ _⟩) (W.smooth ⊤)
    (SchwartzMap.norm_le_seminorm ℝ W) freq D hD
  rw [←plain_height_norm χ W a b ha hWs (W.smooth ⊤) freq D hD,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg _]
  apply mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr <| Real.sqrt_nonneg _) |>.trans
  have hsq :=Real.sq_sqrt hD.le
  have hle :=(Real.sqrt_le_one).mpr hD1
  have he:(Real.sqrt D)⁻¹*(128*max 0 b*B*D)=128*max 0 b*B*Real.sqrt D:=by
    trans 128*max 0 b*B*((Real.sqrt D)⁻¹*(Real.sqrt D*Real.sqrt D))
    · grind
    · rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hD).ne']
  rw [he]
  exact mul_le_of_le_one_right (by positivity) hle

theorem global_positive_scale (a b:ℝ)(ha:0<a):
    ∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
    ∀W:𝒮ℂ,Function.support (W:ℝ→ℂ)⊆Set.Icc a b→
    ∀χ:Character,χ.residue≠1→∀D freq:ℝ,0<D→
      ‖polynomial χ false W D 0 freq‖≤
        C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W*
          (χ.modulus.absNorm:ℝ)*(3+|freq|)^2:=by
  obtain ⟨S,C,hC,hg⟩:=global_polynomial_bound a b ha
  let S' :=insert (0,0) S
  let C' :=C+128*max 0 b
  have hC':0<C':=add_pos_of_pos_of_nonneg hC <| by positivity
  refine ⟨S',C',hC',?_⟩
  intro W hWs χ hχ D freq hD
  have hB:0≤S'.sup (schwartzSeminormFamily ℝ ℝ ℂ) W:=apply_nonneg _ _
  have hsup:S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W≤S'.sup (schwartzSeminormFamily ℝ ℝ ℂ) W:=
    Seminorm.le_def.mp (Finset.sup_mono <| Finset.subset_insert _ _) W
  have hzero :=
    Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ ℝ ℂ) (s:=S') (i:=(0,0)) (x:=W) <| Finset.mem_insert_self (0,0) S
  have hQ:1≤(χ.modulus.absNorm:ℝ):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot
  have hV:1≤(3+|freq|)^2:=one_le_pow₀ <| by linarith [abs_nonneg freq]
  by_cases hD1:1≤D
  · apply hg W hWs χ hχ D freq hD1 |>.trans
    gcongr
    linarith [le_max_left (0:ℝ) b]
  · apply small_polynomial χ W a b ha hWs D freq hD (le_of_lt <| lt_of_not_ge hD1) |>.trans
    calc
      _≤_:=by
        bound
      _ ≤ _ := le_of_le_of_eq (le_mul_of_one_le_right (mul_nonneg hC'.le hB) <| one_le_mul_of_one_le_of_one_le hQ hV) <| by ring

end OAI.SevenEighths.CenteredMomentPlainPositiveScale

namespace OAI.SevenEighths.CenteredMomentPlainPositiveEnergy
open scoped Classical
open HeckeFamily HeckeDyadic CenteredMomentPlainPositiveScale CenteredMomentPlainGlobalEnergy
open CenteredMomentOriginalRadialComparison
open CenteredMomentRadialEligibleEnergy (Radial)
open QuadraticInitialBound

theorem actual_radial_pair_bound (a b:ℝ)(ha:0<a):
    ∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
    ∀(W₁ W₂:𝒮ℂ),Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b→
      Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b→
    ∀(χ:HeckeO→Character)(r:Radial)(R X₁ X₂ freq₁ freq₂:ℝ),0≤R→0<X₁→0<X₂→
      (∀z,r.keep z→(χ z).residue≠1)→
      (∀z,r.keep z→(χ z |>.modulus.absNorm:ℝ)≤R)→
    radialEnergy (fun z=>polynomial (χ z) false W₁ X₁ 0 freq₁*
      polynomial (χ z) false W₂ X₂ 0 freq₂) r.keep r.profile r.scale≤
      C*diagonalControl r.profile*max 1 r.scale*
        (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁*
         S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2*R^4*
        (3+|freq₁|)^4*(3+|freq₂|)^4:=by
  obtain ⟨S,C,hC,hg⟩:=global_positive_scale a b ha
  refine ⟨S,C^4,pow_pos hC _,?_⟩
  intro W₁ W₂ hs₁ hs₂ χ r R X₁ X₂ freq₁ freq₂ hR hX₁ hX₂ hχ hmod
  let B₁:=S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁
  let B₂:=S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂
  let B:=C^2*(B₁*B₂)*R^2*(3+|freq₁|)^2*(3+|freq₂|)^2
  have hB:0≤B:=by dsimp [B];positivity
  have hp (z:HeckeO)(hz:r.keep z):
      ‖polynomial (χ z) false W₁ X₁ 0 freq₁*polynomial (χ z) false W₂ X₂ 0 freq₂‖≤B:=by
    rw [norm_mul]
    have h₁:‖polynomial (χ z) false W₁ X₁ 0 freq₁‖≤C*B₁*R*(3+|freq₁|)^2:=
      hg W₁ hs₁ (χ z) (hχ z hz) X₁ freq₁ hX₁ |>.trans <| by gcongr;exact hmod z hz
    have h₂:‖polynomial (χ z) false W₂ X₂ 0 freq₂‖≤C*B₂*R*(3+|freq₂|)^2:=
      hg W₂ hs₂ (χ z) (hχ z hz) X₂ freq₂ hX₂ |>.trans <| by gcongr;exact hmod z hz
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity) |>.trans_eq <| by dsimp [B];ring
  exact radial_bound_on_keep _ r B hB hp |>.trans_eq <| by ring

end OAI.SevenEighths.CenteredMomentPlainPositiveEnergy
