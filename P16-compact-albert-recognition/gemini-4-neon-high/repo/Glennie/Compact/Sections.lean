module
public import Glennie.Compact.Sections.Reversal
public import Glennie.Compact.Rank20Reduction
public import Glennie.Compact.FlatBase
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section
namespace Glennie.Compact.Sections
open Glennie.Compact.Affine20 Glennie.Compact.NativeDictionary Glennie.Compact.FlowFamily
  Glennie.Compact.ChartTransfer Glennie.Compact.FlatBase Glennie.Compact.Rank20
noncomputable section
set_option autoImplicit false

theorem continuous_movedTriple_atom (T : Triple) (a i : Fin 3) :
    Continuous fun s : Fin 20 → ℝ => movedTriple T s a i := by
  let d : (Fin 27 → ℝ) →L[ℝ] Albert := LinearMap.toContinuousLinearMap extEquiv.toLinearMap
  have h := d.continuous.comp (continuous_movedFrame_coord contextDirection
    contextDirection_isJordanDerivation contextDirection_traceFree T a i)
  simpa only [d, movedTriple, Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h

theorem exists_section_of_equiv (T : Triple) (hT : ∀ a : Fin 3, Frame (T a))
    (e : (Fin 20 → ℝ) ≃L[ℝ] (Fin 20 → ℝ))
    (he : (e : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ)) = rowLedgerDeriv T) :
    ∃ W : Set (Fin 20 → ℝ), IsOpen W ∧ encode20 (ledger54 T) ∈ W ∧
      ∃ sec : (Fin 20 → ℝ) → Triple,
        ContinuousOn sec W ∧
        sec (encode20 (ledger54 T)) = T ∧
        (∀ b ∈ W, ∀ a : Fin 3, Frame (sec b a)) ∧
        (∀ b ∈ W, encode20 (ledger54 (sec b)) = b) := by
  have hd := hasStrictFDerivAt_rowLedger_of_equiv T e he
  obtain ⟨Psi, hcoe, hsrc, htgt⟩ :
      ∃ Psi : OpenPartialHomeomorph (Fin 20 → ℝ) (Fin 20 → ℝ),
        (Psi : (Fin 20 → ℝ) → (Fin 20 → ℝ)) = rowLedger T ∧
          (0 : Fin 20 → ℝ) ∈ Psi.source ∧ rowLedger T 0 ∈ Psi.target :=
    ⟨hd.toOpenPartialHomeomorph (rowLedger T), hd.toOpenPartialHomeomorph_coe,
      hd.mem_toOpenPartialHomeomorph_source, hd.image_mem_toOpenPartialHomeomorph_target⟩
  have hb0 : rowsOf (encode20 (ledger54 T)) = rowLedger T 0 := by
    have h := rowsOf_encode20_movedTriple T hT 0; rwa [movedTriple_zero] at h
  have hsigma : ContinuousOn (fun b => Psi.symm (rowsOf b)) (rowsOf ⁻¹' Psi.target) :=
    Psi.continuousOn_symm.comp' continuous_rowsOf.continuousOn fun _ hb => hb
  refine ⟨rowsOf ⁻¹' Psi.target, Psi.open_target.preimage continuous_rowsOf,
    by show rowsOf (encode20 (ledger54 T)) ∈ Psi.target; rwa [hb0],
    fun b => movedTriple T (Psi.symm (rowsOf b)),
    continuousOn_pi' fun a => continuousOn_pi' fun i =>
      (continuous_movedTriple_atom T a i).comp_continuousOn' hsigma,
    by show movedTriple T (Psi.symm (rowsOf (encode20 (ledger54 T)))) = T
       rw [hb0, ← hcoe, Psi.left_inv hsrc, movedTriple_zero],
    fun b _ a => movedTriple_frame T hT _ a, fun b hb => ?_⟩
  show encode20 (ledger54 (movedTriple T (Psi.symm (rowsOf b)))) = b
  rw [encode20_movedTriple_eq_chartVec T hT, ← hcoe, Psi.right_inv hb, chartVec_rowsOf]

def flatBase : Triple := ![flatFrameP, flatFrameQ, flatFrameR]

theorem flatBase_frames : ∀ a : Fin 3, Frame (flatBase a) :=
  fun a => match a with | 0 => flatFrameP_frame | 1 => flatFrameQ_frame | 2 => flatFrameR_frame

theorem phiOf_flatBase : phiOf flatBase = -4 / 27 := by
  have h0 : flatBase 0 = flatFrameP := rfl
  have h1 : flatBase 1 = flatFrameQ := rfl
  have h2 : flatBase 2 = flatFrameR := rfl
  rw [phiOf_apply, h0, h1, h2]; exact flat_phi

private theorem two_sections_of_one (b0 : Fin 20 → ℝ) (W0 : Set (Fin 20 → ℝ)) (hW0 : IsOpen W0)
    (hmem0 : b0 ∈ W0) (sec : (Fin 20 → ℝ) → Triple) (hcont0 : ContinuousOn sec W0)
    (hfr0 : ∀ b ∈ W0, ∀ a : Fin 3, Frame (sec b a))
    (hled0 : ∀ b ∈ W0, encode20 (ledger54 (sec b)) = b)
    (hphi0 : phiOf (sec b0) < 0) (htau : tau b0 = b0) :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ b0 ∈ V ∧
      ∃ secPos secNeg : (Fin 20 → ℝ) → Triple,
        ContinuousOn secPos V ∧ ContinuousOn secNeg V ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secPos b a)) ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secNeg b a)) ∧
        (∀ b ∈ V, encode20 (ledger54 (secPos b)) = b) ∧
        (∀ b ∈ V, encode20 (ledger54 (secNeg b)) = b) ∧
        (∀ b ∈ V, 0 < phiOf (secPos b)) ∧
        (∀ b ∈ V, phiOf (secNeg b) < 0) := by
  let W := W0 ∩ (fun b => phiOf (sec b)) ⁻¹' Set.Iio 0
  have hW : IsOpen W := (continuous_phiOf.comp_continuousOn' hcont0).isOpen_inter_preimage hW0 isOpen_Iio
  have hmem : b0 ∈ W := ⟨hmem0, hphi0⟩
  refine ⟨W ∩ tau ⁻¹' W, hW.inter (hW.preimage continuous_tau),
    ⟨hmem, by show tau b0 ∈ W; rw [htau]; exact hmem⟩,
    fun b => revTriple (sec (tau b)), sec,
    continuous_revTriple.comp_continuousOn'
      ((hcont0.mono Set.inter_subset_left).comp continuous_tau.continuousOn fun _ hb => hb.2),
    hcont0.mono (Set.inter_subset_left.trans Set.inter_subset_left),
    fun b hb => frame_revTriple _ (hfr0 _ hb.2.1),
    fun b hb => hfr0 _ hb.1.1,
    fun b hb => by
      rw [ledger54_revTriple, ← tau_encode20 _ (ledger54_inDomain _ (hfr0 _ hb.2.1)),
        hled0 _ hb.2.1, tau_tau],
    fun b hb => hled0 _ hb.1.1,
    fun b hb => by rw [phiOf_revTriple]; exact neg_pos.mpr hb.2.2,
    fun b hb => hb.1.2⟩

theorem flat_two_sections (e : (Fin 20 → ℝ) ≃L[ℝ] (Fin 20 → ℝ))
    (he : (e : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ)) = rowLedgerDeriv flatBase) :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ encode20 (ledger54 flatBase) ∈ V ∧
      ∃ secPos secNeg : (Fin 20 → ℝ) → Triple,
        ContinuousOn secPos V ∧ ContinuousOn secNeg V ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secPos b a)) ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secNeg b a)) ∧
        (∀ b ∈ V, encode20 (ledger54 (secPos b)) = b) ∧
        (∀ b ∈ V, encode20 (ledger54 (secNeg b)) = b) ∧
        (∀ b ∈ V, 0 < phiOf (secPos b)) ∧
        (∀ b ∈ V, phiOf (secNeg b) < 0) := by
  obtain ⟨W0, hW0, hmem0, sec, hcont0, hbase, hfr0, hled0⟩ :=
    exists_section_of_equiv flatBase flatBase_frames e he
  have hrev0 : revTriple flatBase 0 = flatFramePRev := by
    rw [flatFramePRev_eq_reverse]; funext i
    have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
    have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
    rcases fin3_cases i with rfl | rfl | rfl
    · change flatFrameP (Equiv.swap 0 2 0) = flatFrameP 2; rw [h0]
    · change flatFrameP (Equiv.swap 0 2 1) = flatFrameP 1; rw [h1]
    · change flatFrameP (Equiv.swap 0 2 2) = flatFrameP 0; rw [h2]
  have hledRev : ledger54 (revTriple flatBase) = ledger54 flatBase := by
    have h1 := uniform_pair_blocks flatFramePRev flatFrameQ flatFrameR
      flatFramePRev_frame flatFrameQ_frame flatFrameR_frame flatRev_uniform
    have h2 := uniform_pair_blocks flatFrameP flatFrameQ flatFrameR
      flatFrameP_frame flatFrameQ_frame flatFrameR_frame flat_uniform
    have hr1 : revTriple flatBase 1 = flatFrameQ := rfl
    have hr2 : revTriple flatBase 2 = flatFrameR := rfl
    have hb0 : flatBase 0 = flatFrameP := rfl
    have hb1 : flatBase 1 = flatFrameQ := rfl
    have hb2 : flatBase 2 = flatFrameR := rfl
    refine Prod.ext (funext fun i => funext fun j => funext fun k => ?_)
      (Prod.ext (funext fun i => funext fun j => ?_)
        (Prod.ext (funext fun j => funext fun k => ?_) (funext fun k => funext fun i => ?_)))
    · rw [ledger54_C, ledger54_C, hrev0, hr1, hr2, hb0, hb1, hb2, flatRev_uniform, flat_uniform]
    · rw [ledger54_P, ledger54_P, hrev0, hr1, hb0, hb1, (h1 i j).1, (h2 i j).1]
    · rw [ledger54_Q, ledger54_Q, hr1, hr2, hb1, hb2]
    · rw [ledger54_R, ledger54_R, hrev0, hr2, hb0, hb2, (h1 k i).2.2, (h2 k i).2.2]
  have htau : tau (encode20 (ledger54 flatBase)) = encode20 (ledger54 flatBase) := by
    rw [tau_encode20 _ (ledger54_inDomain flatBase flatBase_frames), ← ledger54_revTriple, hledRev]
  have hphi0 : phiOf (sec (encode20 (ledger54 flatBase))) < 0 := by
    rw [hbase, phiOf_flatBase]; norm_num
  exact two_sections_of_one _ W0 hW0 hmem0 sec hcont0 hfr0 hled0 hphi0 htau

end
end Glennie.Compact.Sections
