module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFiberEnergy
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowCount

@[expose] public noncomputable section

namespace OAI

open Set

namespace SevenEighths.HeckeDetectorInverseFiberCount

open HeckeFamily HeckeDyadic HeckeDetectorWitnessRows HeckeDetectorProfiles HeckeDetectorDyadicProfiles HeckeDetectorPhysicalSelection HeckeDetectorRowwisePolynomial

def inverseTest (U tstar r : ℝ)  :=
  HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular (U^tstar) (U^r)

variable (M : Ideal O) (H : Subgroup (O ⧸ M)ˣ)

theorem inverse_fiber_count {Row Label Slot }
    (rows) (hne : rows.Nonempty) (χ : Row→Label→Character)
    (U a ε tstar T allowance) (i) (hU : 1<U) (ha : 1/2≤a)
    (witness : ∀ u,Witness (χ u) U a ε tstar T allowance i)
    (label) (J K)
    (hlabel : ∀ u∈rows,(witness u).label=label)
    (hJ : ∀ u∈rows,(witness u).left=J) (hK : ∀ u∈rows,(witness u).right=K)
    (slots) (row) (W) (b widths g) (zs)
    (mesh binWidth z εm C height) (hmesh : 0≤mesh) (hbin : 0<binWidth)
    (hw : ∀ s∈slots,0<widths s) (hwm : ∀ s∈slots,widths s≤mesh)
    (hL : 0<∑ s∈slots,widths s) (hz : 0≤z) (hzL : z≤∑ s∈slots,widths s)
    (hbins : ∀ u∈rows,∀ s∈slots,
      HeckePrimeAmplitudeBins.amplitude (U^ widths s) ((2*a-1)/2) binWidth
        (physical M H row W b widths zs U u s)=g s)
    (hC : 0≤C) (hheight : 0≤height)
    (hfreq : 2*Real.pi*allowance+(3*i : ℕ)*T≤height)
    (hcap1 : Real.logb U (2 ^J.val)+2*z<1)
    (hcap2 : 2*Real.logb U (2 ^J.val)+8*z<3)
    (hraw : ∀ selected : Finset Slot, selected⊆slots →
      Real.logb U (2 ^J.val)+2* ∑ s∈selected,widths s <1 →
      2*Real.logb U (2 ^J.val)+8* ∑ s∈selected,widths s <3 →
      ∀ n : ℕ,n≤2 → ∀ σ∈Icc 0 1,∀ freq∈Icc (-height) height,
        ∑ u∈rows,‖polynomial (χ u label) true
          ((logProfile^[n]) (inverseTest U tstar (Real.logb U (2 ^J.val))))
          (U^ Real.logb U (2 ^J.val)) σ freq*
            (∏ s∈selected,physical M H row W b widths zs U u s)‖^2≤C*U^(1+εm)) :
    rows.card ≤ 12*(1+height)*C *
      U^(1-(2*a-1)*Real.logb U (2 ^J.val)-2*weightedMean slots widths g*z+
        2*ε+(2*a-1)*mesh+εm) := by
  let r := Real.logb U (2^J.val)
  obtain ⟨selected,hsub,hpositive,hlen,hspike⟩ := select_physical_product M H rows hne slots
    row W b widths g zs U (2*a-1) mesh binWidth z hU (by linarith) hmesh hbin hw hwm hL hz hzL hbins
  have hUp := zero_lt_one.trans hU
  have he := HeckeDetectorFiberEnergy.inverse_energy rows χ U a ε tstar T allowance i
    (by linarith) witness label (inverseTest U tstar r) (U^r) (1/4) (9/4) (C*U^(1+εm))
    (fun u => ∏ s∈selected,physical M H row W b widths zs U u s) (Real.rpow_pos_of_pos hUp _) (by norm_num)
    (HeckeDetectorDyadicActual.inverse_profile_support _ _) (by positivity) height hheight hfreq
    (hraw selected hsub (by linarith) (by linarith))
  exact HeckeDetectorRowCount.inverse_count rows (fun u => χ u label)
    (inverseTest U tstar r) (U^r) (fun u => (witness u).zero.re) (fun u => (witness u).frequency)
    (fun u => ∏ s∈selected,physical M H row W b widths zs U u s)
    U (2*a-1) r (weightedMean slots widths g) z (2*ε) ((2*a-1)*mesh) εm
    (12*(1+height)*C) hUp (fun u hu => ((HeckeDetectorFiberSpikes.fiber_spikes rows χ U a ε tstar T allowance i hU
          (by linarith) witness label J K hlabel hJ hK) u hu).2.2.1) hspike (by linarith)
