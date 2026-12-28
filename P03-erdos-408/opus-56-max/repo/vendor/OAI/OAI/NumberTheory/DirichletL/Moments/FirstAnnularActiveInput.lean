module

public import OAI.NumberTheory.DirichletL.Moments.FirstAnnularInput

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAnnularInput

open CenteredMomentAmplificationChildInput CenteredMomentFirstAmplificationChoice CenteredMomentCommonRadialData

variable {ι:Type*}[Fintype ι]

variable (s : Input ι)

def activeInput :={s with
  slots:=fun i=>(s.slots i).filter (fun I=>s.W i (I.absNorm /s.P i)≠0)
  prime:=fun i I hI=>s.prime i I (Finset.mem_filter.mp hI).1
  coefficient_bound:=fun i I hI=>s.coefficient_bound i I (Finset.mem_filter.mp hI).1}

lemma original_active(R seed):
    original (activeInput s) R seed=(original s R seed).active :=by
  unfold original OriginalData.active
  congr 1
  funext j
  cases j <;> rfl

lemma active_volume:volume (activeInput s)=volume s:=rfl
