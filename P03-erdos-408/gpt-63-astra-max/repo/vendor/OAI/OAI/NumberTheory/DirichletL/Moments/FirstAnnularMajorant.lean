module

public import OAI.NumberTheory.DirichletL.Moments.WholeDivisorShell
public import OAI.NumberTheory.DirichletL.Energy.Profiles

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAnnularMajorant
open scoped Classical SchwartzMap ContDiff
open CenteredMomentSectorLocalization CenteredMomentDyadicCount

section
variable (x:ℝ)

def weight :ℝ:=cutoff (x/2)*(1-cutoff (4*x))

lemma weight_bounds :0≤weight x ∧ weight x≤1:=by
  have h₁:=cutoff_bounds <| x/2
  have h₂:=cutoff_bounds <| 4*x
  unfold weight
  constructor
  · bound
  · bound

lemma weight_zero_low (hx:x≤1/8):weight x=0:=by
  rw [weight,cutoff_one (4*x) <| by linarith,sub_self,mul_zero]

lemma weight_zero_high (hx:2≤x):weight x=0:=by
  rw [weight,cutoff_zero (x/2) <| by linarith,zero_mul]

lemma weight_one (hx:1/4≤x)(hx':x≤1):weight x=1:=by
  rw [weight,cutoff_one (x/2) <| by linarith,cutoff_zero (4*x) <| by linarith]
  norm_num

end

lemma weight_support:Function.support weight⊆Set.Icc (1/8:ℝ) 2:=fun x hx => ⟨lt_of_not_ge (fun h=>hx <| weight_zero_low x h) |>.le,
    lt_of_not_ge (fun h=>hx <| weight_zero_high x h) |>.le⟩

lemma weight_smooth:ContDiff ℝ ∞ weight:=by
  have hc:ContDiff ℝ ∞ cutoff:=
    Real.smoothTransition.contDiff.comp <| contDiff_const.sub <| contDiff_const.mul contDiff_id
  exact hc.comp (contDiff_id.div_const 2) |>.mul
    <| contDiff_const.sub <| hc.comp <| contDiff_const.mul contDiff_id

def profile:𝒮ℂ:=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support (fun x:ℝ=>(weight x:ℂ))⊆Set.Icc (1/8:ℝ) 2 from by
      intro x hx
      apply weight_support
      intro hz
      apply hx
      change (weight x:ℂ)=0
      rw [hz]
      rfl) |>.toSchwartzMap
    <| Complex.ofRealCLM.contDiff.comp weight_smooth

section
variable (x:ℝ)

lemma profile_apply :profile x=(weight x:ℂ):=rfl
lemma profile_nonneg :0≤(profile x).re:=weight_bounds x |>.1
lemma profile_le_one :(profile x).re≤1:=weight_bounds x |>.2

lemma profile_one (hx:1/4≤x)(hx':x≤1):profile x=1:=by
  rw [profile_apply,weight_one x hx hx'];rfl

end

lemma scaled_majorant (H q:ℝ)(hH:0<H)(hlo:H/4≤q)(hhi:q≤H):
    (profile <| q/H).re=1:=by
  rw [profile_one (q/H) (le_div_iff₀ hH |>.mpr <| by linarith)
    <| div_le_one hH |>.mpr hhi]
  rfl

section
variable (H:ℝ)

def bands :Finset ℤ:=indices (H/8) <| 2*H

lemma bands_scale (hH:0<H)(j:ℤ)(hj:j∈bands H):
    H/8≤dyadicScale j ∧ dyadicScale j≤8*H:=by
  have h:=mem_indices_iff_scale (H/8) (2*H) (by positivity) (by positivity) j |>.mp hj
  constructor
  · exact h.1
  · linarith [h.2]

lemma bands_card (hH:0<H):(bands H |>.card:ℝ)≤7:=by
  have h:=indices_card_bound (H/8) (2*H) (by positivity) <| by linarith
  rw [show 2*H/(H/8)=16 by field_simp;ring,show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.logb_pow] at h
  norm_num [Real.logb_self_eq_one] at h
  exact_mod_cast h

end

lemma weighted_partition (H q:ℝ)(hH:0<H):
    (profile <| q/H).re=(∑j∈bands H,dyadicWeight j q)*(profile <| q/H).re:=by
  by_cases h:weight (q/H)=0
  · simp only [profile_apply,Complex.ofReal_re,h,mul_zero]
  · have hx:=weight_support h
    rw [bands,dyadic_partition_on_interval (H/8) (2*H) q (by positivity) ⟨by linarith [(le_div_iff₀ hH).mp hx.1],
      div_le_iff₀ hH |>.mp hx.2⟩]
    simp

end OAI.SevenEighths.CenteredMomentFirstAnnularMajorant
