module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorInverseFiberCount

public section

namespace OAI

open Set

namespace SevenEighths.HeckeDetectorPlainFiberCount

open HeckeFamily HeckeDyadic HeckeDetectorWitnessRows HeckeDetectorDyadicProfiles HeckeDetectorPhysicalSelection HeckeDetectorRowwisePolynomial

variable (M : Ideal O) (H : Subgroup (O ⧸ M)ˣ)

theorem plain_fiber_count {Row Label Slot }
    (rows) (hne : rows.Nonempty) (χ : Row→Label→Character)
    (U a ε tstar T allowance) (i) (hU : 1<U) (ha : 1/2≤a)
    (witness : ∀ u,Witness (χ u) U a ε tstar T allowance i)
    (label) (J K)
    (hlabel : ∀ u∈rows,(witness u).label=label)
    (hJ : ∀ u∈rows,(witness u).left=J) (hK : ∀ u∈rows,(witness u).right=K)
    (slots) (row) (W) (b widths g) (zs)
    (mesh binWidth z κplain εm C height) (hmesh : 0≤mesh) (hbin : 0<binWidth)
    (hw : ∀ s∈slots,0<widths s) (hwm : ∀ s∈slots,widths s≤mesh)
    (hL : 0<∑ s∈slots,widths s) (hz : 0≤z) (hzL : z≤∑ s∈slots,widths s)
    (hbins : ∀ u∈rows,∀ s∈slots,
      HeckePrimeAmplitudeBins.amplitude (U^ widths s) ((2*a-1)/2) binWidth
        (physical M H row W b widths zs U u s)=g s)
    (hκ : 0≤κplain) (hC : 0≤C) (hheight : 0≤height)
    (hfreq : 2*Real.pi*allowance+(3*i : ℕ)*T≤height)
    (hcap : 2*Real.logb U (2 ^K.val)+6*κplain*z≤1)
    (hraw : ∀ selected : Finset Slot, selected⊆slots →
      2*Real.logb U (2 ^K.val)+6*κplain* ∑ s∈selected,widths s ≤1 →
      ∀ j k : ℕ,j+k≤2 → ∀ σ∈Icc 0 1,∀ freq∈Icc (-height) height,
        ∑ u∈rows,‖polynomial (χ u label) false ((logProfile^[j]) positiveAnnular)
          (U^ Real.logb U (2 ^K.val)) σ freq*
          polynomial (χ u label) false ((logProfile^[k]) positiveAnnular)
          (U^ Real.logb U (2 ^K.val)) σ freq*
            (∏ s∈selected,physical M H row W b widths zs U u s)‖^2≤C*U^(1+εm)) :
    rows.card ≤ 192*(1+height)*C *
      U^(1-2*(2*a-1)*Real.logb U (2 ^K.val)-2*weightedMean slots widths g*z+
        4*ε+(2*a-1)*mesh+εm) := by
  let m := Real.logb U (2^K.val)
  obtain ⟨selected,hsub,hpositive,hlen,hspike⟩ := select_physical_product M H rows hne slots
    row W b widths g zs U (2*a-1) mesh binWidth z hU (by linarith) hmesh hbin hw hwm hL hz hzL hbins
  have hUp := zero_lt_one.trans hU
  have he := HeckeDetectorFiberEnergy.plain_energy rows χ U a ε tstar T allowance i
    (by linarith) witness label positiveAnnular (U^m) (1/4) (9/4) (C*U^(1+εm))
    (fun u => ∏ s∈selected,physical M H row W b widths zs U u s) (Real.rpow_pos_of_pos hUp _) (by norm_num)
    positiveAnnular_support (by positivity) height hheight hfreq (hraw selected hsub (by nlinarith))
  have hc := HeckeDetectorRowCount.plain_count rows (fun u => χ u label)
    positiveAnnular (U^m) (fun u => (witness u).zero.re) (fun u => (witness u).frequency)
    (fun u => ∏ s∈selected,physical M H row W b widths zs U u s)
    U (2*a-1) m (weightedMean slots widths g) z (2*ε) ((2*a-1)*mesh) εm
    (192*(1+height)*C) hUp (fun u hu => ((HeckeDetectorFiberSpikes.fiber_spikes rows χ U a ε tstar T allowance i hU
          (by linarith) witness label J K hlabel hJ hK) u hu).2.2.2) hspike (by linarith)
  grind
