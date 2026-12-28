module

public import OAI.NumberTheory.DirichletL.Energy.WidthRanges
public import OAI.NumberTheory.DirichletL.Energy.WidthFloor
public import OAI.NumberTheory.DirichletL.Energy.StageReserveSchedule
public import OAI.NumberTheory.DirichletL.Energy.BandMonotonicity

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyWidthInduction

open CenteredMomentEnergyWidthSchedule CenteredMomentEnergyWidthRanges

def remaining (M ε)(k) :=count M ε-k

def lowerAt (a b M ε)(k) :=CenteredMomentEnergyProfiles.lower a b (remaining M ε k)

def lengthAt (M B L ε)(k) :=range M B L (remaining M ε k)

variable (a b M ε : ℝ)

lemma lowerAt_pos(ha:0<a)(k):0<lowerAt a b M ε k :=
  CenteredMomentEnergyProfiles.lower_pos a b ha _

lemma child_support(k)(hk:k<count M ε):
    lowerAt a b M ε k=lowerAt a b M ε (k+1)/max 1 b :=by
  simp only [lowerAt,show remaining M ε k=remaining M ε (k+1)+1 by
      unfold remaining
      omega,CenteredMomentEnergyProfiles.lower]
