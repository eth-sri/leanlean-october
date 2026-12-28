module

public import OAI.NumberTheory.DirichletL.Moments.SuccessorPaidParameters
public import OAI.NumberTheory.DirichletL.Moments.LiveCapacity

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyWidthSchedule

open CenteredMomentFirstSecondLossParameters

def amplification (ε:ℝ) := min 1 (ε/16000)

def count (M ε) := depth M (amplification ε)

variable (M B : ℝ)

section
variable (ε : ℝ)

def scale := count M ε +M+10*B+30

def reserve :=
  min (amplification ε/100) (ε/(1000000*scale M B ε))

end

def mesh (κ ε) := reserve M B ε/(κ+1)

section
variable (ε : ℝ) (k : ℕ)

def width := reserve M B ε/16+ k *amplification ε/2

def loss := reserve M B ε+64* k *reserve M B ε

end

theorem bounds (κ ε)(hM:0≤M)(hB:0≤B)(hκ:0≤κ)(hε:0<ε):
    0<amplification ε ∧ amplification ε≤1 ∧ amplification ε≤ε/16000 ∧
    0<reserve M B ε ∧ 0<mesh M B κ ε ∧ mesh M B κ ε≤reserve M B ε ∧
    κ*mesh M B κ ε≤reserve M B ε ∧
    20*reserve M B ε≤amplification ε/2 ∧
    M<width M B ε (count M ε) ∧
    loss M B ε (count M ε)≤ε/1000 :=by
  have hs:0<amplification ε:=lt_min (by norm_num) (by positivity)
  have hs1:amplification ε≤1:=min_le_left _ _
  have hse:amplification ε≤ε/16000:=min_le_right _ _
  have hL:0<scale M B ε:=by unfold scale;positivity
  have hr:0<reserve M B ε:=lt_min (by positivity) (by positivity)
  have hrs:reserve M B ε≤amplification ε/100:=min_le_left _ _
  have hp:reserve M B ε*(1000000*scale M B ε)≤ε:=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hnL:(count M ε:ℝ)≤scale M B ε:=by unfold scale;linarith
  have h1L:1≤scale M B ε:=by unfold scale;linarith
  have hnR:(count M ε:ℝ)*reserve M B ε≤ε/1000000:=by
    nlinarith
  have hkm:κ*mesh M B κ ε≤reserve M B ε:=show κ*(OAI.SevenEighths.CenteredMomentEnergyWidthSchedule.reserve M B ε /(κ+1))≤ OAI.SevenEighths.CenteredMomentEnergyWidthSchedule.reserve M B ε by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
  refine ⟨hs,hs1,hse,hr,by
      unfold mesh
      positivity,by
          unfold mesh
          apply (div_le_iff₀ (by positivity)).mpr
          nlinarith,hkm,by linarith,by
      have hd:=show M<(depth M (amplification ε):ℝ)* amplification ε /2 by
          have hh:=Nat.le_ceil (2*M/ amplification ε)
          have hn:2*M≤(⌈2*M/ amplification ε ⌉₊:ℝ)* amplification ε :=(div_le_iff₀ hs).mp hh
          simp only [depth,Nat.cast_add,Nat.cast_one]
          nlinarith
      change M<(count M ε:ℝ)*amplification ε/2 at hd
      unfold width
      linarith,?_⟩
  unfold loss
  linarith

variable (ε : ℝ)

lemma reserve_cost (c)(hM:0≤M)(hB:0≤B)(hε:0<ε)
    (hc:c≤scale M B ε):c*reserve M B ε≤ε/1000000 :=by
  have hL:0<scale M B ε:=by unfold scale;positivity
  have hs:0<amplification ε:=lt_min (by norm_num) (by positivity)
  have hr:0<reserve M B ε:=lt_min (by positivity) (by positivity)
  have hre:reserve M B ε≤ε/(1000000*scale M B ε):=min_le_right _ _
  have hp:reserve M B ε*(1000000*scale M B ε)≤ε:=
    (le_div_iff₀ (by positivity)).mp hre
  nlinarith

lemma width_zero:width M B ε 0=reserve M B ε/16:=by simp [width]

lemma loss_zero:loss M B ε 0=reserve M B ε:=by simp [loss]

lemma loss_succ(k):
    loss M B ε (k+1)=loss M B ε k+64*reserve M B ε :=by
  simp only [loss,Nat.cast_add,Nat.cast_one]
  ring
