module

public import OAI.NumberTheory.DirichletL.Energy.WidthRanges
public import OAI.NumberTheory.DirichletL.Energy.FirstLiveAdmission

public section

namespace OAI.SevenEighths.CenteredMomentEnergySourceCapSchedule

open CenteredMomentEnergyWidthSchedule CenteredMomentEnergyWidthRanges CenteredMomentEnergyFirstLiveAdmission

lemma readyBudget_le_schedule (M B L ε A P)(hM:0≤M)(hB:0≤B)
    (hA:A≤2*range M B L (count M ε)+M+1)(hP:P≤B):
    readyBudget A P≤finalSourceCap M B L ε :=by
  unfold readyBudget finalSourceCap sourceCap
  linarith [show 20≤range M B L (count M ε) by
      have hh:=range_mono M B L hM hB (show 0<count M ε by
          unfold count CenteredMomentFirstSecondLossParameters.depth
          omega)
      have hm:1≤max 1 L:=le_max_left _ _
      simp only [range,step] at hh
      linarith]
