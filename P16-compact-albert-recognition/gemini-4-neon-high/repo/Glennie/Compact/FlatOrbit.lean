module

public import Glennie.Compact.PairNormNearby
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace Glennie.Compact.FlatOrbit

open Glennie Glennie.Compact.FlatBase Glennie.Compact.Affine20
open Glennie.Compact.FrameTopology Glennie.Compact.PairNormNearby Glennie.Compact.Sections

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem mapAtoms_refl (T : Triple) :
    mapAtoms Glennie.CompactAutomorphism.refl T = T := funext fun _ => funext fun _ => rfl

theorem mapAtoms_comp (g h : Glennie.CompactAutomorphism) (T : Triple) :
    mapAtoms g (mapAtoms h T) = mapAtoms (g.comp h) T := rfl

theorem mapAtoms_symm_mapAtoms (g : Glennie.CompactAutomorphism) (T : Triple) :
    mapAtoms g.symm (mapAtoms g T) = T :=
  funext fun a => funext fun i => g.equiv.symm_apply_apply (T a i)

def autOrbit (S : Triple) : Set Triple :=
  {T : Triple | ∃ g : Glennie.CompactAutomorphism, mapAtoms g S = T}

theorem autOrbit_eq_of_mem {S T : Triple} (h : T ∈ autOrbit S) :
    autOrbit T = autOrbit S := by
  obtain ⟨g, hg⟩ := h
  have hS : mapAtoms g.symm T = S := by rw [← hg, mapAtoms_symm_mapAtoms]
  exact Set.Subset.antisymm
    (fun _ ⟨k, hk⟩ => ⟨k.comp g, by rw [← mapAtoms_comp, hg, hk]⟩)
    (fun _ ⟨k, hk⟩ => ⟨k.comp g.symm, by rw [← mapAtoms_comp, hS, hk]⟩)

theorem frame_mapAtoms (g : Glennie.CompactAutomorphism) (T : Triple)
    (hT : ∀ a : Fin 3, Glennie.Frame (T a)) (a : Fin 3) :
    Glennie.Frame (mapAtoms g T a) := g.map_frame (T a) (hT a)

theorem phi_mapAtoms (g : Glennie.CompactAutomorphism) (T : Triple) :
    Glennie.phi (Glennie.encoder (mapAtoms g T 0)) (Glennie.encoder (mapAtoms g T 1))
        (Glennie.encoder (mapAtoms g T 2)) =
      Glennie.phi (Glennie.encoder (T 0)) (Glennie.encoder (T 1)) (Glennie.encoder (T 2)) := by
  have h (a : Fin 3) : Glennie.encoder (mapAtoms g T a) = g.equiv (Glennie.encoder (T a)) := by
    rw [mapAtoms_slot]; exact g.encoder_map (T a)
  rw [h 0, h 1, h 2, g.phi_map]

theorem phi_eq_of_mem_autOrbit {S T : Triple} (h : T ∈ autOrbit S) :
    Glennie.phi (Glennie.encoder (T 0)) (Glennie.encoder (T 1)) (Glennie.encoder (T 2)) =
      Glennie.phi (Glennie.encoder (S 0)) (Glennie.encoder (S 1)) (Glennie.encoder (S 2)) := by
  obtain ⟨g, rfl⟩ := h; exact phi_mapAtoms g S

theorem encoder_reverseFrame (p : Fin 3 → Albert) :
    Glennie.encoder (reverseFrame p) = -Glennie.encoder p := by
  change p 0 - p 2 = -(p 2 - p 0); abel

theorem continuous_mapAtoms (g : Glennie.CompactAutomorphism) :
    Continuous (fun T : Triple => mapAtoms g T) :=
  continuous_pi fun a => continuous_pi fun i =>
    g.equiv.toLinearMap.continuous_of_finiteDimensional.comp (continuous_entry a i)

def flatBaseRev3 : Triple := ![flatFrameP, flatFrameQ, reverseFrame flatFrameR]

theorem flatBaseRev3_frames (a : Fin 3) : Frame (flatBaseRev3 a) :=
  match a with
  | 0 => flatFrameP_frame
  | 1 => flatFrameQ_frame
  | 2 =>
    ⟨fun i => match i with
       | 0 => flatFrameR_frame.trace_one 2
       | 1 => flatFrameR_frame.trace_one 1
       | 2 => flatFrameR_frame.trace_one 0,
     fun i => match i with
       | 0 => flatFrameR_frame.idempotent 2
       | 1 => flatFrameR_frame.idempotent 1
       | 2 => flatFrameR_frame.idempotent 0,
     fun i j h => match i, j with
       | 0, 1 => flatFrameR_frame.orthogonal 2 1 (by decide)
       | 0, 2 => flatFrameR_frame.orthogonal 2 0 (by decide)
       | 1, 0 => flatFrameR_frame.orthogonal 1 2 (by decide)
       | 1, 2 => flatFrameR_frame.orthogonal 1 0 (by decide)
       | 2, 0 => flatFrameR_frame.orthogonal 0 2 (by decide)
       | 2, 1 => flatFrameR_frame.orthogonal 0 1 (by decide)
       | 0, 0 | 1, 1 | 2, 2 => absurd rfl h,
     by change flatFrameR 2 + flatFrameR 1 + flatFrameR 0 = 1
        rw [← flatFrameR_frame.sum_unit]; abel⟩

theorem ledger54_flatBaseRev3 : ledger54 flatBaseRev3 = ledger54 flatBaseTriple := by
  have hu : UniformLedger flatFrameP flatFrameQ (reverseFrame flatFrameR) := fun i j k =>
    match k with
    | 0 => flat_uniform i j 2
    | 1 => flat_uniform i j 1
    | 2 => flat_uniform i j 0
  have hb := uniform_pair_blocks flatFrameP flatFrameQ (reverseFrame flatFrameR)
    flatFrameP_frame flatFrameQ_frame (flatBaseRev3_frames 2) hu
  refine Prod.ext (funext fun i => funext fun j => funext fun k => ?_)
    (Prod.ext (funext fun i => funext fun j => ?_)
      (Prod.ext (funext fun j => funext fun k => ?_)
        (funext fun k => funext fun i => ?_)))
  · rw [ledger54_C, flatBaseTriple_ledger54_C]; exact hu i j k
  · rw [ledger54_P, flatBaseTriple_ledger54_P]; exact (hb i j).1
  · rw [ledger54_Q, flatBaseTriple_ledger54_Q]; exact (hb j k).2.1
  · rw [ledger54_R, flatBaseTriple_ledger54_R]; exact (hb k i).2.2

theorem phi_flatBase :
    Glennie.phi (Glennie.encoder (flatBaseTriple 0)) (Glennie.encoder (flatBaseTriple 1))
      (Glennie.encoder (flatBaseTriple 2)) = -4 / 27 := flat_phi

theorem phi_flatBaseRev3 :
    Glennie.phi (Glennie.encoder (flatBaseRev3 0)) (Glennie.encoder (flatBaseRev3 1))
      (Glennie.encoder (flatBaseRev3 2)) = 4 / 27 := by
  have hz : Glennie.encoder (reverseFrame flatFrameR) = (-1 : ℝ) • Glennie.encoder flatFrameR := by
    rw [encoder_reverseFrame, neg_one_smul]
  change Glennie.phi (Glennie.encoder flatFrameP) (Glennie.encoder flatFrameQ)
    (Glennie.encoder (reverseFrame flatFrameR)) = 4 / 27
  rw [hz, phi_smul_third, flat_phi]; norm_num

private lemma flatBaseTriple_frames' (a : Fin 3) : Frame (flatBaseTriple a) :=
  match a with | 0 => flatFrameP_frame | 1 => flatFrameQ_frame | 2 => flatFrameR_frame

theorem abs_phi_of_ledger54_eq_flat (T : Triple)
    (hT : ∀ a : Fin 3, Glennie.Frame (T a))
    (hL : ledger54 T = ledger54 flatBaseTriple) :
    |Glennie.phi (Glennie.encoder (T 0)) (Glennie.encoder (T 1)) (Glennie.encoder (T 2))| = 4 / 27 := by
  have hsq := (nearby_core flatBaseTriple T flatBaseTriple_frames' hT
    flatBaseTriple_mem_PBox hL.symm (by change phi (encoder _) _ _ ≠ 0; rw [phi_flatBase]; norm_num)).1
  have h1 : phiOf flatBaseTriple = -4 / 27 := phi_flatBase
  rw [h1] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with h | h <;>
    (change |phiOf T| = 4 / 27; rw [h]; norm_num)

theorem flatFibre_subset_union {T : Triple} (hT : ∀ a : Fin 3, Glennie.Frame (T a))
    (hL : ledger54 T = ledger54 flatBaseTriple) :
    T ∈ autOrbit flatBaseTriple ∪ autOrbit flatBaseRev3 := by
  have hcore0 := nearby_core flatBaseTriple T flatBaseTriple_frames' hT
    flatBaseTriple_mem_PBox hL.symm (by change phi (encoder _) _ _ ≠ 0; rw [phi_flatBase]; norm_num)
  have h1 : phiOf flatBaseTriple = -4 / 27 := phi_flatBase
  have h2 : phiOf flatBaseRev3 = 4 / 27 := phi_flatBaseRev3
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcore0.1 with h | h
  · obtain ⟨k, hk⟩ := hcore0.2 h
    exact Or.inl ⟨k.symm, by rw [← hk, mapAtoms_symm_mapAtoms]⟩
  · have hmem3 : flatBaseRev3 ∈ PBox := by
      intro i j; rw [ledger54_flatBaseRev3]; exact flatBaseTriple_mem_PBox i j
    have hcore3 := nearby_core flatBaseRev3 T flatBaseRev3_frames hT
      hmem3 (ledger54_flatBaseRev3.trans hL.symm) (by rw [h2]; norm_num)
    obtain ⟨k, hk⟩ := hcore3.2 (by linarith)
    exact Or.inr ⟨k.symm, by rw [← hk, mapAtoms_symm_mapAtoms]⟩

theorem exists_invariant_open (U : Set Triple) (hUopen : IsOpen U) :
    ∃ W : Set Triple, IsOpen W ∧ U ⊆ W ∧
      (∀ (g : Glennie.CompactAutomorphism) (T : Triple), T ∈ W → mapAtoms g T ∈ W) ∧
      ∀ T : Triple, T ∈ W → ∃ g : Glennie.CompactAutomorphism, mapAtoms g T ∈ U :=
  ⟨⋃ g : Glennie.CompactAutomorphism, (fun T : Triple => mapAtoms g T) ⁻¹' U,
    isOpen_iUnion fun g => hUopen.preimage (continuous_mapAtoms g),
    fun T hT => Set.mem_iUnion.mpr ⟨CompactAutomorphism.refl, by simpa [mapAtoms_refl] using hT⟩,
    fun g T hT => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hT
      exact Set.mem_iUnion.mpr ⟨k.comp g.symm, by
        change mapAtoms (k.comp g.symm) (mapAtoms g T) ∈ U
        rw [← mapAtoms_comp, mapAtoms_symm_mapAtoms]; exact hk⟩,
    fun T hT => Set.mem_iUnion.mp hT⟩

theorem flat_fibre_no_remote_components {W : Set Triple} (hW : IsOpen W)
    (h0 : flatBaseTriple ∈ W) (h3 : flatBaseRev3 ∈ W)
    (hinv : ∀ (g : Glennie.CompactAutomorphism) (T : Triple), T ∈ W → mapAtoms g T ∈ W) :
    ∃ V : Set Ledger54, IsOpen V ∧ ledger54 flatBaseTriple ∈ V ∧
      ∀ T : Triple, (∀ a : Fin 3, Glennie.Frame (T a)) → ledger54 T ∈ V → T ∈ W :=
  flatBase_ledger_saturated hW fun T hT hL => by
    rcases flatFibre_subset_union hT hL with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact hinv g flatBaseTriple h0
    · exact hinv g flatBaseRev3 h3

end
end Glennie.Compact.FlatOrbit
