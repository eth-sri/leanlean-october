module

public import OAI.NumberTheory.DirichletL.Detector.DetectorMomentGates
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily InverseInitialDetectorSource HeckeDetectorBatch

variable (M:Ideal O)[NeZero M]

local instance:Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem sourceMoment_fiber_large_eventually
    (S)(hS:∀P∈S,Prime P)(η)
    {Slot }[Fintype Slot](ell:Slot→ℝ)(hell:∀s,0<ell s):
    ∀ᶠZ:ℝ in atTop,1≤Z ∧ ∀d:ℝ,0<d→
      ∀(a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch M H (Sum Bool (RayQuotient.Characters M H)) Slot (Z^d) a ε tstar T allowance i),
      B.data=sourceMomentData M H hH S hS η→B.widths=(fun s=>ell s/d)→
      ∀bin j J K,∀hne:(B.fiberRows bin j J K).Nonempty,∀s:Slot,
        ((baseCharacter (B.fiber bin j J K hne).rowData).modulus.absNorm:ℝ)<
          1*(Z^d)^ (B.fiber bin j J K hne).widths s :=by
  filter_upwards [show ∀ᶠZ:ℝ in atTop,1≤Z ∧ ∀d:ℝ,0<d→ ∀j:Sum Bool (RayQuotient.Characters M H),∀s:Slot, ((baseCharacter (sourceMomentData M H hH S hS η j)).modulus.absNorm:ℝ)< (Z^d)^(ell s/d) by
      have ht:∀ᶠZ:ℝ in atTop,∀s:Slot,sourceMomentConductorBound M H hH S hS η<Z^ ell s :=by
        apply Filter.eventually_all.mpr
        intro s
        exact (tendsto_rpow_atTop (hell s)).eventually (eventually_gt_atTop _)
      filter_upwards [eventually_ge_atTop 1,ht] with Z hZ ht
      refine ⟨hZ,?_⟩
      intro d hd j s
      rw [←Real.rpow_mul (by linarith),mul_div_cancel₀ _ hd.ne']
      grind [sourceMomentConductor_le]] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro d hd a ε tstar T allowance i B hdata hw bin j J K hne s
  change (baseCharacter (B.data j)).modulus.absNorm <1*(Z^d)^ B.widths s
  rw [hdata,hw,one_mul]
  grind
