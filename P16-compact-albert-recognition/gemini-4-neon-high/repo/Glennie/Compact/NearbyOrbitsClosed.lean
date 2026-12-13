module
public import Glennie.Compact.FlatOrbit
public import Glennie.Compact.NativeFlatRank20
public import Glennie.Compact.Sections

@[expose] public section
namespace Glennie.Compact.NearbyOrbits
open Glennie Glennie.Compact.FlatBase Glennie.Compact.Affine20
  Glennie.Compact.FrameTopology Glennie.Compact.FlatOrbit
  Glennie.Compact.Sections Glennie.Compact.PairNormNearby
noncomputable section
set_option autoImplicit false

theorem ledger54_eq_decode20 {T : Triple} (hT : ∀ a : Fin 3, Frame (T a))
    {b : Fin 20 → ℝ} (hb : encode20 (ledger54 T) = b) :
    ledger54 T = decode20 b := by subst hb; exact (decode_encode_frames T hT).symm

def fibre54 (b : Fin 20 → ℝ) : Set Triple :=
  {T : Triple | (∀ a : Fin 3, Frame (T a)) ∧ ledger54 T = decode20 b}

def fibre20 (b : Fin 20 → ℝ) : Set Triple :=
  {T : Triple | (∀ a : Fin 3, Frame (T a)) ∧ encode20 (ledger54 T) = b}

theorem phiOf_mapAtoms (g : CompactAutomorphism) (T : Triple) :
    phiOf (mapAtoms g T) = phiOf T := phi_mapAtoms g T

theorem phiOf_eq_of_mem_autOrbit {S T : Triple} (h : T ∈ autOrbit S) :
    phiOf T = phiOf S := phi_eq_of_mem_autOrbit h

theorem phi_bounded_away_near_flat :
    ∃ V : Set Ledger54, IsOpen V ∧ ledger54 flatBaseTriple ∈ V ∧
      ∀ T : Triple, (∀ a : Fin 3, Frame (T a)) → ledger54 T ∈ V → 1 / 27 < |phiOf T| :=
  flatBase_ledger_saturated (isOpen_lt continuous_const continuous_phiOf.abs) fun T hT hL => by
    change 1 / 27 < |phiOf T|
    rw [phiOf_apply, abs_phi_of_ledger54_eq_flat T hT hL]; norm_num

end
end Glennie.Compact.NearbyOrbits

@[expose] public section
namespace Glennie.Compact.NearbyOrbitsClosed
open Glennie Glennie.Compact.FlatBase Glennie.Compact.Affine20
  Glennie.Compact.FrameTopology Glennie.Compact.FlatOrbit
  Glennie.Compact.Sections Glennie.Compact.NearbyOrbits Glennie.Compact.PairNormNearby
noncomputable section
set_option autoImplicit false

theorem nearby_sign_rigidity_unconditional :
    ∃ V : Set Ledger54, IsOpen V ∧ ledger54 flatBaseTriple ∈ V ∧
      ∀ T S : Triple, (∀ a : Fin 3, Frame (T a)) →
        (∀ a : Fin 3, Frame (S a)) → ledger54 T ∈ V →
        ledger54 T = ledger54 S →
        ((phiOf T < 0 ∧ phiOf S < 0) ∨ (0 < phiOf T ∧ 0 < phiOf S)) →
        ∃ k : CompactAutomorphism, mapAtoms k S = T := by
  let U0 := PBox ∩ {T : Triple | phiOf T < 0}
  let U3 := PBox ∩ {T : Triple | 0 < phiOf T}
  have hopen : IsOpen (U0 ∪ U3) :=
    (isOpen_PBox.inter (isOpen_lt continuous_phiOf continuous_const)).union
      (isOpen_PBox.inter (isOpen_lt continuous_const continuous_phiOf))
  obtain ⟨W, hWopen, hUW, hWinv, hWmem⟩ := exists_invariant_open _ hopen
  have hmem0 : flatBaseTriple ∈ U0 :=
    ⟨flatBaseTriple_mem_PBox, by simp only [Set.mem_setOf_eq, phiOf_apply, phi_flatBase]; norm_num⟩
  have hmem3 : flatBaseRev3 ∈ U3 :=
    ⟨fun i j => by rw [ledger54_flatBaseRev3]; exact flatBaseTriple_mem_PBox i j,
      by simp only [Set.mem_setOf_eq, phiOf_apply, phi_flatBaseRev3]; norm_num⟩
  obtain ⟨V, hVopen, hVmem, hVsub⟩ :=
    flat_fibre_no_remote_components hWopen (hUW (Or.inl hmem0)) (hUW (Or.inr hmem3)) hWinv
  refine ⟨V, hVopen, hVmem, fun T S hT hS hTV hLTS hsign => ?_⟩
  obtain ⟨g, hgU⟩ := hWmem T (hVsub T hT hTV)
  obtain ⟨m, hmU⟩ := hWmem S (hVsub S hS (hLTS ▸ hTV))
  have hgP : mapAtoms g T ∈ PBox := by rcases hgU with h | h <;> exact h.1
  have hLmap : ledger54 (mapAtoms g T) = ledger54 (mapAtoms m S) := by
    rw [ledger54_map, ledger54_map, hLTS]
  have hgphi : phiOf (mapAtoms g T) = phiOf T := phiOf_mapAtoms g T
  have hmphi : phiOf (mapAtoms m S) = phiOf S := phiOf_mapAtoms m S
  have hne : phiOf (mapAtoms g T) ≠ 0 := by rw [hgphi]; rcases hsign with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  obtain ⟨hsq, himp⟩ := nearby_core _ _ (frame_mapAtoms g T hT) (frame_mapAtoms m S hS) hgP hLmap hne
  obtain ⟨k, hk⟩ := himp (by
    rw [hgphi, hmphi] at hsq ⊢
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith only [hsq, h1, h2])
  exact ⟨g.symm.comp (k.comp m), by
    rw [← mapAtoms_comp, ← mapAtoms_comp, hk, mapAtoms_symm_mapAtoms]⟩

theorem nearby_fibres_two_orbits_unconditional :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧
      encode20 (ledger54 flatBase) ∈ V ∧
      ∃ secPos secNeg : (Fin 20 → ℝ) → Triple,
        ContinuousOn secPos V ∧ ContinuousOn secNeg V ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secPos b a)) ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secNeg b a)) ∧
        (∀ b ∈ V, encode20 (ledger54 (secPos b)) = b) ∧
        (∀ b ∈ V, encode20 (ledger54 (secNeg b)) = b) ∧
        (∀ b ∈ V, ledger54 (secPos b) = decode20 b) ∧
        (∀ b ∈ V, ledger54 (secNeg b) = decode20 b) ∧
        (∀ b ∈ V, 0 < phiOf (secPos b)) ∧
        (∀ b ∈ V, phiOf (secNeg b) < 0) ∧
        (∀ b ∈ V, fibre54 b = autOrbit (secNeg b) ∪ autOrbit (secPos b)) ∧
        (∀ b ∈ V, Disjoint (autOrbit (secNeg b)) (autOrbit (secPos b))) ∧
        (∀ b ∈ V, fibre20 b = fibre54 b) := by
  obtain ⟨e, he, _, _, _⟩ := Glennie.Compact.NativeFlatRank20.native_rank20_strict_with_inverse
  obtain ⟨V0, hV0, hbase, secPos, secNeg, hcP, hcN, hfP, hfN, heP, heN, hpP, hpN⟩ :=
    flat_two_sections e (by simpa only [flatBase] using he)
  have hlP (b : Fin 20 → ℝ) (hb : b ∈ V0) : ledger54 (secPos b) = decode20 b :=
    ledger54_eq_decode20 (hfP b hb) (heP b hb)
  have hlN (b : Fin 20 → ℝ) (hb : b ∈ V0) : ledger54 (secNeg b) = decode20 b :=
    ledger54_eq_decode20 (hfN b hb) (heN b hb)
  obtain ⟨V1, hV1, hV1mem, hrig⟩ := nearby_sign_rigidity_unconditional
  obtain ⟨V2, hV2, hV2mem, hV2sub⟩ := phi_bounded_away_near_flat
  have hbL : ledger54 (secNeg (encode20 (ledger54 flatBase))) = ledger54 flatBaseTriple := by
    rw [hlN _ hbase]; exact decode_encode_frames flatBase flatBase_frames
  refine ⟨V0 ∩ (fun b => ledger54 (secNeg b)) ⁻¹' (V1 ∩ V2),
    (continuous_ledger54.comp_continuousOn' hcN).isOpen_inter_preimage hV0 (hV1.inter hV2),
    ⟨hbase, by show ledger54 (secNeg _) ∈ V1 ∩ V2; rw [hbL]; exact ⟨hV1mem, hV2mem⟩⟩,
    secPos, secNeg, hcP.mono Set.inter_subset_left, hcN.mono Set.inter_subset_left,
    fun b hb => hfP b hb.1, fun b hb => hfN b hb.1,
    fun b hb => heP b hb.1, fun b hb => heN b hb.1,
    fun b hb => hlP b hb.1, fun b hb => hlN b hb.1,
    fun b hb => hpP b hb.1, fun b hb => hpN b hb.1, ?_, ?_, ?_⟩
  · intro b hb
    refine Set.Subset.antisymm ?_ ?_
    · rintro T ⟨hT, hTL⟩
      have hTN : ledger54 T = ledger54 (secNeg b) := by rw [hTL, hlN b hb.1]
      have hTP : ledger54 T = ledger54 (secPos b) := by rw [hTL, hlP b hb.1]
      have hbd := hV2sub T hT (hTN.symm ▸ hb.2.2)
      rcases lt_trichotomy (phiOf T) 0 with hneg | h0 | hpos
      · exact Or.inl (hrig T (secNeg b) hT (hfN b hb.1) (hTN.symm ▸ hb.2.1) hTN (Or.inl ⟨hneg, hpN b hb.1⟩))
      · rw [h0, abs_zero] at hbd; norm_num at hbd
      · exact Or.inr (hrig T (secPos b) hT (hfP b hb.1) (hTN.symm ▸ hb.2.1) hTP (Or.inr ⟨hpos, hpP b hb.1⟩))
    · rintro T (⟨g, rfl⟩ | ⟨g, rfl⟩)
      · exact ⟨frame_mapAtoms g _ (hfN b hb.1), by rw [ledger54_map, hlN b hb.1]⟩
      · exact ⟨frame_mapAtoms g _ (hfP b hb.1), by rw [ledger54_map, hlP b hb.1]⟩
  · intro b hb; rw [Set.disjoint_left]; intro T hTN hTP
    have := phiOf_eq_of_mem_autOrbit hTN; have := phiOf_eq_of_mem_autOrbit hTP
    linarith [hpN b hb.1, hpP b hb.1]
  · intro b hb
    exact Set.Subset.antisymm (fun _ ⟨hT, he⟩ => ⟨hT, ledger54_eq_decode20 hT he⟩)
      (fun _ ⟨hT, hL⟩ => ⟨hT, by rw [hL, ← hlN b hb.1]; exact heN b hb.1⟩)

end
end Glennie.Compact.NearbyOrbitsClosed
