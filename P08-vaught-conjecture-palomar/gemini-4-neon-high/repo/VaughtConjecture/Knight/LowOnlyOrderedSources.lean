/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyNormalization
public import VaughtConjecture.Knight.SourcePrefixRows
public import VaughtConjecture.Knight.LadderScalarRendering
public import VaughtConjecture.Knight.FiniteCoverReceivingCore
public import VaughtConjecture.Knight.CappedDonorSource
public import VaughtConjecture.Knight.RelativeLadderRankRendering
public import VaughtConjecture.Knight.ReceivingRankLift
public import VaughtConjecture.Knight.WholeDonorBoundary
public import VaughtConjecture.Knight.ReceivingCatalogueRanks
public import VaughtConjecture.Knight.RecursiveRungRendering

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd

noncomputable section

/-! ## LOW separators (paired-slot and rank-ladder) and active state -/

namespace LowSeparator

open PairedSlotEncoding PairedSlotComparison SharpWitnessComposition SourcePrefixRows

section Scalar
variable {X : Type*} [Fintype X] (K : ℕ) (N : X → Prop) [DecidablePred N] (b : X)

def donorMax (s : X → ExtOrd) : ExtOrd := (Finset.univ.filter N).sup s

theorem le_donorMax (s : X → ExtOrd) {d : X} (hd : N d) : s d ≤ donorMax N s :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)

theorem donorMax_le {s : X → ExtOrd} {c : ExtOrd} (h : ∀ d, N d → s d ≤ c) : donorMax N s ≤ c :=
  Finset.sup_le fun d hd => h d (Finset.mem_filter.mp hd).2

theorem donorMax_congr {s a : X → ExtOrd} (h : ∀ d, N d → a d = s d) : donorMax N a = donorMax N s :=
  Finset.sup_congr rfl fun d hd => h d (Finset.mem_filter.mp hd).2

theorem donorMax_cases (s : X → ExtOrd) : donorMax N s = ⊥ ∨ ∃ d, N d ∧ s d = donorMax N s := by
  by_cases hne : (Finset.univ.filter N).Nonempty
  · obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ hne s
    exact Or.inr ⟨d, (Finset.mem_filter.mp hd).2, he.symm⟩
  · left; unfold donorMax; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]

def cutoffCut (s : X → ExtOrd) : ExtOrd := extVisibilityReplace (donorMax N s) K K

theorem donorMax_le_cutoffCut (s : X → ExtOrd) : donorMax N s ≤ cutoffCut K N s := TopSupport.le_evr_self _ _

def partner [DecidableEq X] (s : X → ExtOrd) : X → ExtOrd :=
  PairedSlotEncoding.normalize K (Function.update s b (cutoffCut K N s))

abbrev grid : Finset ExtOrd := sourceGrid K (Fintype.card X)

private theorem cutoffCut_eq_endpoint {s : X → ExtOrd} (hs : s ∈ CanonicalPairedProfiles.inventory X K) :
    cutoffCut K N s = ⊥ ∨
      ∃ (m₀ : Ordinal.{0}) (d₀ : X), N d₀ ∧ s d₀ = ofOrd m₀ ∧ donorMax N s = ofOrd m₀ ∧
        m₀ = Ordinal.omega0 * block K (values s) m₀ + offset K (values s) m₀ ∧
        cutoffCut K N s = ofOrd (Ordinal.omega0 * block K (values s) m₀ + K) := by
  rcases ExtOrd.cases (donorMax N s) with hM | hM | ⟨m₀, hM⟩
  · exact Or.inl (by unfold cutoffCut; rw [hM]; rfl)
  · exact absurd hM (ne_of_lt ((Finset.sup_lt_iff bot_lt_top).mpr fun d _ => lt_top_iff_ne_top.mpr (hs.2 d)))
  · right
    obtain ⟨d₀, hd₀, hd₀M⟩ := (donorMax_cases N s).resolve_left fun h => (ofOrd_ne_bot m₀) (hM.symm.trans h)
    have hm₀ : s d₀ = ofOrd m₀ := hd₀M.trans hM
    set bl := block K (values s) m₀
    set off := offset K (values s) m₀
    have hdec : m₀ = Ordinal.omega0 * bl + off := by
      have h := congrFun hs.1 d₀; rw [PairedSlotEncoding.normalize_ofOrd hm₀, hm₀] at h; exact (ofOrd_inj.mp h).symm
    refine ⟨m₀, d₀, hd₀, hm₀, hM, hdec, ?_⟩
    unfold cutoffCut; rw [hM]
    change extVisibilityReplace (ofOrd m₀) K K = ofOrd (Ordinal.omega0 * bl + K)
    have hfin : finitePart m₀ = off := by rw [hdec]; exact finitePart_mul_add _ _
    have hlim : limitPart m₀ = Ordinal.omega0 * bl := by rw [hdec]; exact limitPart_mul_add _ _
    have hoff : off ≤ K := offset_le K (values s) m₀
    rcases lt_or_eq_of_le hoff with hlt | heq
    · rw [extVisibilityReplace_of_finitePart_lt (hfin ▸ hlt) K, hlim]
    · rw [extVisibilityReplace_of_le_finitePart (by rw [hfin, heq]) K, hdec, heq]

private theorem encode_endpoint [DecidableEq X] {s : X → ExtOrd} {m₀ : Ordinal.{0}} {d₀ : X} (hm₀ : s d₀ = ofOrd m₀)
    (hdec : m₀ = Ordinal.omega0 * block K (values s) m₀ + offset K (values s) m₀)
    (hsb : ofOrd (Ordinal.omega0 * block K (values s) m₀ + K) < s b) :
    encode K (values (Function.update s b (ofOrd (Ordinal.omega0 * block K (values s) m₀ + K))))
      (Ordinal.omega0 * block K (values s) m₀ + K) =
      ofOrd (Ordinal.omega0 * block K (values s) m₀ + K) := by
  classical
  set S := values s; set bl := block K S m₀; set off := offset K S m₀
  set h₀ : Ordinal.{0} := Ordinal.omega0 * bl + K; set T := values (Function.update s b (ofOrd h₀))
  set S' : Finset Ordinal.{0} := insert h₀ S
  have hh₀lim : limitPart h₀ = Ordinal.omega0 * bl := limitPart_mul_add _ _
  have hh₀fin : finitePart h₀ = K := finitePart_mul_add _ _
  have hm₀lim : limitPart m₀ = Ordinal.omega0 * bl := by rw [hdec]; exact limitPart_mul_add _ _
  have hm₀fin : finitePart m₀ = off := by rw [hdec]; exact finitePart_mul_add _ _
  have horb (c : Ordinal.{0}) : Orbit K S' c ↔ Orbit K S c :=
    ⟨fun ⟨hf, e, he, hej, hec⟩ => (Finset.mem_insert.mp he).elim
      (fun h => by rw [h, hh₀fin] at hej; exact absurd hej (lt_irrefl K))
      (fun he => ⟨hf, e, he, hej, hec⟩), fun ⟨hf, e, he, hej, hec⟩ => ⟨hf, e, Finset.mem_insert_of_mem he, hej, hec⟩⟩
  have hkey (c : Ordinal.{0}) : key K S' c = key K S c := by
    by_cases ho : Orbit K S c
    · simp only [key, ite_eq_left ho, ite_eq_left ((horb c).mpr ho)]
    · simp only [key, ite_eq_right ho, ite_eq_right (fun h => ho ((horb c).mp h))]
  have horb₀ : Orbit K S h₀ ↔ Orbit K S m₀ :=
    ⟨by rintro ⟨-, e, he, hej, hec⟩; exact ⟨hm₀fin ▸ offset_le K S m₀, e, he, hej, hec.trans (hh₀lim.trans hm₀lim.symm)⟩,
     by rintro ⟨-, e, he, hej, hec⟩; exact ⟨hh₀fin ▸ le_rfl, e, he, hej, hec.trans (hm₀lim.trans hh₀lim.symm)⟩⟩
  have hkey₀ : key K S h₀ = key K S m₀ := by
    by_cases ho : Orbit K S m₀
    · simp only [key, ite_eq_left ho, ite_eq_left (horb₀.mpr ho), hh₀lim, hm₀lim]
    · have hoffK : off = K := by_contra fun hne =>
        ho (orbit_of_invisible (mem_values.mpr ⟨d₀, hm₀⟩) (hm₀fin ▸ lt_of_le_of_ne (offset_le K S m₀) hne))
      rw [show m₀ = h₀ by rw [hdec, hoffK]]
  have hrank' : PairedSlotEncoding.rank K S' h₀ = PairedSlotEncoding.rank K S m₀ := by
    unfold PairedSlotEncoding.rank; rw [hkey h₀, hkey₀]
    have himg : PairedSlotEncoding.keys K S' = insert (key K S h₀) (PairedSlotEncoding.keys K S) := by
      change S'.image (key K S') = insert (key K S h₀) (S.image (key K S))
      rw [Finset.image_insert, hkey h₀]; exact congrArg _ (Finset.image_congr fun c _ => hkey c)
    rw [himg, Finset.filter_insert, ite_eq_right (hkey₀ ▸ lt_irrefl _)]
  set h' : Ordinal.{0} := Ordinal.omega0 * bl + ((K + 1 : ℕ) : Ordinal.{0})
  have hh'fin : K ≤ finitePart h' := by rw [finitePart_mul_add]; exact Nat.le_succ K
  have hh₀h' : h₀ < h' := (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self K))
  have heq (c : Ordinal.{0}) (hc : c < h') : c ∈ T ↔ c ∈ S' := by
    rw [mem_values, Finset.mem_insert, mem_values]
    constructor
    · rintro ⟨d, hd⟩; by_cases hdb : d = b
      · subst hdb; rw [Function.update_self] at hd; exact Or.inl (ofOrd_inj.mp hd).symm
      · rw [Function.update_of_ne hdb] at hd; exact Or.inr ⟨d, hd⟩
    · rintro (rfl | ⟨d, hd⟩)
      · exact ⟨b, by rw [Function.update_self]⟩
      · by_cases hdb : d = b
        · subst hdb; exfalso
          have h1 : h₀ < c := ofOrd_lt_ofOrd.mp (hd ▸ hsb)
          have hc' : c < h₀ + 1 := by
            change c < Ordinal.omega0 * bl + ((K + 1 : ℕ) : Ordinal.{0}) at hc
            rw [Nat.cast_succ, ← add_assoc] at hc; exact hc
          exact absurd h1 (not_lt.mpr (Order.lt_add_one_iff.mp hc'))
        · exact ⟨d, by rw [Function.update_of_ne hdb]; exact hd⟩
  have hrankT := rank_congr_below hh'fin heq hh₀h'
  have horbT := orbit_congr_below hh'fin heq (by rw [hh₀lim]; exact hh₀h'.trans_le' le_self_add)
  have hblock : block K T h₀ = bl := by
    change block K T h₀ = block K S m₀; unfold block; rw [hrankT, hrank']
    by_cases ho : Orbit K S m₀
    · rw [ite_eq_left (((horbT.trans (horb h₀)).trans horb₀).mpr ho), ite_eq_left ho]
    · rw [ite_eq_right (fun h => ho (((horbT.trans (horb h₀)).trans horb₀).mp h)), ite_eq_right ho]
  have hoffT : offset K T h₀ = K := by unfold offset; split_ifs; exacts [hh₀fin, rfl]
  unfold encode; rw [hblock, hoffT]

theorem cut_partner [DecidableEq X] {s : X → ExtOrd} (hs : s ∈ CanonicalPairedProfiles.inventory X K)
    (hlt : cutoffCut K N s < s b) : cut (grid (X := X) K) s (partner K N b s) = cutoffCut K N s := by
  have hcut_eq : partner K N b s b = cutoffCut K N s := by
    unfold partner
    rcases cutoffCut_eq_endpoint K N hs with h0 | ⟨m₀, d₀, -, hm₀, -, hdec, hend⟩
    · rw [h0]; exact (PairedSlotEncoding.normalize_bot_iff K _ b).mpr (by rw [Function.update_self])
    · rw [PairedSlotEncoding.normalize_ofOrd (by rw [Function.update_self, hend]), hend]
      exact encode_endpoint K b hm₀ hdec (hend ▸ hlt)
  apply le_antisymm
  · refine le_of_not_gt fun hgt => ?_
    have hag := agree_cut (sourceGrid_bot K (Fintype.card X)) s (partner K N b s) b
    rw [hcut_eq, min_eq_left hgt.le] at hag
    exact lt_irrefl _ (hag ▸ lt_min hlt hgt)
  · refine le_cut ?_ fun x => ?_
    · rcases cutoffCut_eq_endpoint K N hs with h0 | ⟨m₀, d₀, -, hm₀, -, -, hend⟩
      · exact h0 ▸ sourceGrid_bot K _
      · exact hend ▸ sourceGrid_endpoint (by have := block_le_twice_card (j := K) (mem_values.mpr ⟨d₀, hm₀⟩); have := values_card_le s; omega)
    · rcases cutoffCut_eq_endpoint K N hs with h0 | ⟨m₀, d₀, -, hm₀, -, -, hend⟩
      · rw [h0, min_eq_right bot_le, min_eq_right bot_le]
      · unfold partner; rw [hend]
        exact (CanonicalPairedProfiles.normalize_cap X K hs (fun e => by
          by_cases heb : e = b
          · subst heb; rw [Function.update_self, min_self, min_eq_right (hend ▸ hlt).le]
          · rw [Function.update_of_ne heb]) x).symm

end Scalar

section Family
open LowOnly
variable {n K : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C K)

def donorField : LowOnly.Field P C → Prop
  | .inl d => F.p d ≠ ⊤
  | .inr _ => False

noncomputable instance : DecidablePred (donorField F) := Classical.decPred _

abbrev cutoffField : LowOnly.Field P C := Sum.inr (Sum.inr ())

theorem maximum_eq_donorMax (S : State P C) : F.maximum S = donorMax (donorField F) S.profile := by
  unfold LowOnly.Family.maximum LowOnly.nonTopMax donorMax
  exact le_antisymm (Finset.sup_le fun d hd => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact le_donorMax (donorField F) S.profile (d := .inl d) hd)
    (Finset.sup_le fun x hx => match x, (Finset.mem_filter.mp hx).2 with | .inl _, h => LowOnly.le_nonTopMax S.u h)

def partnerState (S : State P C) : State P C :=
  (⟨S.u, S.v, cutoffCut K (donorField F) S.profile⟩ : State P C).normalize K

theorem partnerState_profile (S : State P C) :
    (partnerState F S).profile = partner K (donorField F) (cutoffField (P := P) (C := C)) S.profile := by
  funext d; unfold partnerState partner; rw [State.profile_normalize]
  congr 1; funext e; rcases e with _ | _ | _ <;> rfl

theorem partnerState_mem {S : State P C} (hcan : S.profile ∈ CanonicalPairedProfiles.inventory (LowOnly.Field P C) K) :
    (partnerState F S).profile ∈ CanonicalPairedProfiles.inventory (LowOnly.Field P C) K := by
  rw [partnerState_profile]
  refine CanonicalPairedProfiles.normalize_mem_inventory _ _ fun d => ?_
  by_cases hdb : d = cutoffField
  · subst hdb; rw [Function.update_self]
    exact TopSupport.evr_ne_top (ne_of_lt ((Finset.sup_lt_iff bot_lt_top).mpr fun e _ => lt_top_iff_ne_top.mpr (hcan.2 e))) K K
  · rw [Function.update_of_ne hdb]; exact hcan.2 d

theorem partnerState_admissible {S : State P C} (hS : F.Admissible K S)
    (hlt : cutoffCut K (donorField F) S.profile < S.b) (hK : 1 ≤ K) : F.Admissible K (partnerState F S) :=
  F.normalize_admissible hK { hS with
    cutoff := by rw [min_self]; exact TopSupport.selfVis_evr_self K _
    low := fun hj _ d hd => (max_le_max hlt.le le_rfl).trans
      (hS.low hj (by rw [maximum_eq_donorMax]; exact (donorMax_le_cutoffCut K _ _).trans_lt hlt) d hd) }

theorem serving_readback {S A : State P C} (hA : F.Admissible K A)
    (hcan : S.profile ∈ CanonicalPairedProfiles.inventory (LowOnly.Field P C) K)
    (hlt : cutoffCut K (donorField F) S.profile < S.b) {σ : ExtOrd → ExtOrd} (hσ : Witness (gTop K) σ)
    (h : σ (cut (grid (X := LowOnly.Field P C) K) A.profile (partnerState F S).profile) <
      σ (cut (grid (X := LowOnly.Field P C) K) A.profile S.profile))
    (hc : σ (A.v F.gap.c) = ⊤) (hr : σ (A.v F.gap.r.1) = ⊤) (d : Cell P.scheme) (hd : F.p d = ⊤) :
    σ (A.u d) = ⊤ := by
  rw [partnerState_profile] at h
  have hltc : cut (grid (X := LowOnly.Field P C) K) A.profile (partner K (donorField F) cutoffField S.profile) <
      cut (grid (X := LowOnly.Field P C) K) A.profile S.profile :=
    lt_of_not_ge fun hle => not_lt.mpr (hσ.mono hle) h
  have h1 := cut_triangle (sourceGrid_bot K (Fintype.card (LowOnly.Field P C))) A.profile S.profile (partner K (donorField F) cutoffField S.profile)
  rw [cut_partner K (donorField F) cutoffField hcan hlt] at h1
  have hu : cutoffCut K (donorField F) S.profile < cut (grid (X := LowOnly.Field P C) K) A.profile S.profile := by
    by_contra hn; rw [min_eq_left (not_lt.mp hn)] at h1; exact lt_irrefl _ (h1.trans_lt hltc)
  have hag := agree_cut (sourceGrid_bot K (Fintype.card (LowOnly.Field P C))) A.profile S.profile
  have hmax : F.maximum A < A.b := by
    rw [maximum_eq_donorMax, donorMax_congr (donorField F) fun e he =>
      (eq_of_cap_eq_lt (hag e).symm (((le_donorMax _ S.profile he).trans (donorMax_le_cutoffCut K _ _)).trans_lt hu)).symm]
    exact (donorMax_le_cutoffCut K _ _).trans_lt (((lt_min hlt hu).trans_eq (hag cutoffField).symm).trans_le (min_le_left _ _))
  have hlow := hA.low le_rfl hmax d hd
  change max A.b (min (A.v F.gap.c) (extVisibilityReplace (A.v F.gap.r.1) K K)) ≤ A.u d at hlow
  have h1 := hσ.mono ((le_max_right _ _).trans hlow)
  rw [hσ.mono.map_min, hσ.comm_gTop _ le_rfl, hc, hr, extVisibilityReplace_top, min_self] at h1
  exact top_le_iff.mp h1

end Family

end LowSeparator

namespace LowSeparatorRank

open LadderScalarRendering FiniteProfileControllers SupportLadderRows LowSeparator

section Scalar
variable {X : Type*} [Fintype X] (N : X → Prop) [DecidablePred N] (b : X)

def rankPartner [DecidableEq X] (s : X → ExtOrd) : X → ExtOrd := Function.update s b (donorMax N s)

theorem rankPartner_apply_self [DecidableEq X] (s : X → ExtOrd) : rankPartner N b s b = donorMax N s :=
  Function.update_self b _ s

def rankCut (s : X → ExtOrd) : ℕ := LadderScalarRendering.rank (values s) (donorMax N s)

private theorem donorMax_mem_values {s : X → ExtOrd} (hne : donorMax N s ≠ ⊥) : donorMax N s ∈ values s := by
  obtain ⟨d, -, hd⟩ := (donorMax_cases N s).resolve_left hne; exact mem_values.mpr ⟨hne, d, hd⟩

private theorem cut_rankPartner [DecidableEq X] {s : X → ExtOrd} (hlt : donorMax N s < s b)
    {H : ℕ} (hH : Fintype.card X ≤ H) : cut H (fieldRank s) (fieldRank (rankPartner N b s)) = rankCut N s := by
  have hsb : s b ∈ values s := mem_values.mpr ⟨ne_of_gt (bot_le.trans_lt hlt), b, rfl⟩
  have hlt_rk : rankCut N s < fieldRank s b := rank_strict hsb hlt
  have hbelow (y : ExtOrd) (hy : y < s b) : y ∈ values (rankPartner N b s) ↔ y ∈ values s := by
    rw [mem_values, mem_values]; constructor
    · rintro ⟨hz, d, hd⟩; refine ⟨hz, ?_⟩
      by_cases hdb : d = b
      · rw [hdb, rankPartner_apply_self] at hd
        obtain ⟨_, e, he⟩ := mem_values.mp (donorMax_mem_values N (hd ▸ hz)); exact ⟨e, he.trans hd⟩
      · exact ⟨d, (Function.update_of_ne hdb _ s).symm.trans hd⟩
    · rintro ⟨hz, d, hd⟩; refine ⟨hz, ?_⟩
      by_cases hdb : d = b
      · subst hdb; exact absurd (hd ▸ hy) (lt_irrefl _)
      · exact ⟨d, (Function.update_of_ne hdb _ s).trans hd⟩
  have hcut : fieldRank (rankPartner N b s) b = rankCut N s := by
    unfold fieldRank rankCut; rw [rankPartner_apply_self]; exact rank_congr_below hbelow hlt
  apply le_antisymm
  · refine le_of_not_gt fun hgt => ?_
    have hag := agree_cut H (fieldRank s) (fieldRank (rankPartner N b s)) b
    rw [hcut, min_eq_left hgt.le] at hag; have := lt_min hlt_rk hgt; omega
  · refine le_cut (((rank_le_card _ _).trans (values_card_le s)).trans hH) fun d => ?_
    by_cases hdb : d = b
    · rw [hdb, hcut, min_self, min_eq_right hlt_rk.le]
    · unfold fieldRank; rw [show rankPartner N b s d = s d from Function.update_of_ne hdb _ s]
      by_cases hsd : s d < s b
      · rw [rank_congr_below hbelow hsd]
      · have h1 : rankCut N s ≤ rank (values s) (s d) := hlt_rk.le.trans (rank_mono _ (not_lt.mp hsd))
        have h2 : rankCut N s ≤ rank (values (rankPartner N b s)) (s d) :=
          (hcut.symm.trans (by unfold fieldRank; rw [rankPartner_apply_self])).le.trans
            (rank_mono _ (hlt.le.trans (not_lt.mp hsd)))
        rw [min_eq_right h1, min_eq_right h2]

theorem activation_of_cut_lt [DecidableEq X] {s : X → ExtOrd} (hlt : donorMax N s < s b)
    {H : ℕ} (hH : Fintype.card X ≤ H) {a : X → ℕ}
    (h : cut H a (fieldRank (rankPartner N b s)) < cut H a (fieldRank s)) :
    (∀ d, N d → a d ≤ rankCut N s) ∧ rankCut N s < a b := by
  have h1 := cut_triangle H a (fieldRank s) (fieldRank (rankPartner N b s))
  rw [cut_rankPartner N b hlt hH] at h1
  have hu : rankCut N s < cut H a (fieldRank s) := by omega
  have hag := agree_cut H a (fieldRank s)
  have hsb : rankCut N s < fieldRank s b := rank_strict (mem_values.mpr ⟨ne_of_gt (bot_le.trans_lt hlt), b, rfl⟩) hlt
  exact ⟨fun d hd => by have := hag d; have := rank_mono (values s) (le_donorMax N s hd); change fieldRank s d ≤ rankCut N s at this; omega,
    by have := hag b; omega⟩

theorem activation_of_source {k : ℕ} (a : X → ExtOrd)
    (hlow : ∀ d, N d → fieldRank a d ≤ k) (hb : k < fieldRank a b) : donorMax N a < a b := by
  have hab : ⊥ < a b := bot_lt_iff_ne_bot.mpr fun hz => by
    have : fieldRank a b = 0 := by unfold fieldRank; rw [hz]; exact rank_bot (bot_not_values a)
    omega
  refine (Finset.sup_lt_iff hab).mpr fun d hd => by_contra fun hn => ?_
  have := rank_mono (values a) (not_lt.mp hn); have := hlow d (Finset.mem_filter.mp hd).2; unfold fieldRank at *; omega

theorem render_tip_partner [DecidableEq X] {Q : Type*} {H : ℕ} (profile : Q → X → ℕ) (hH : 0 < H)
    {s : X → ExtOrd} (hlt : donorMax N s < s b) (hHX : Fintype.card X ≤ H) {qs qt : Q}
    (hqs : profile qs = fieldRank s) (hqt : profile qt = fieldRank (rankPartner N b s)) (C : ExtOrd) :
    render profile qs s C (leaf hH qt) = donorMax N s := by
  unfold render; rw [image, index_leaf, hqs, hqt, cut_rankPartner N b hlt hHX]
  by_cases hM : donorMax N s = ⊥
  · unfold rankCut; rw [hM, rank_bot (bot_not_values s), level_zero]
  · exact level_rank (donorMax_mem_values N hM) C

theorem render_tip_self {Q : Type*} {H : ℕ} (profile : Q → X → ℕ) (hH : 0 < H)
    (s : X → ExtOrd) (hHX : Fintype.card X < H) (qs : Q) (C : ExtOrd) :
    render profile qs s C (leaf hH qs) = C := by
  classical unfold render
  rw [image, index_leaf, cut_refl, LadderScalarRendering.level, ite_eq_left ((values_card_le s).trans_lt hHX)]

end Scalar

theorem low_min_le {n : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C 1) {A : LowOnly.State P C}
    (hA : F.Admissible 1 A) (hm : F.maximum A < A.b) (d : Cell P.scheme) (hd : F.p d = ⊤) :
    min (A.v F.gap.c) (A.v F.gap.r.1) ≤ A.u d := by
  have hlow := hA.low le_rfl hm d hd
  have hvis : SelfVis 1 (A.v F.gap.r.1) :=
    SelfVis.mono (hA.lawfulC.orderly (CellScheme.below.mono (F.gap.domLe le_rfl) F.gap.r)).symm (C.scheme.grade_pos _)
  change max A.b (min (A.v F.gap.c) (extVisibilityReplace (A.v F.gap.r.1) 1 1)) ≤ A.u d at hlow
  rw [evr_eq_self_of_selfVis hvis] at hlow; exact (le_max_right _ _).trans hlow

end LowSeparatorRank

namespace LowOnlyActualState
open CappedDonor LowOnly LowSeparator

theorem exists_active {n K : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C K) {α : LimitStage}
    (v : Cell C.scheme → ExtOrd) (hv : RespectsSemantics C.rows v) (hshared : F.root.Shared F.p v)
    (hpbound : ∀ d, F.p d ≠ ⊤ → F.p d < ofOrd α.1) :
    ∃ b : ExtOrd, b < ofOrd α.1 ∧ (∀ j, F.Admissible j (⟨F.p, v, b⟩ : State P C)) ∧
      cutoffCut K (donorField F) (State.profile (⟨F.p, v, b⟩ : State P C)) < b := by
  classical
  have hm : donorMax (donorField F) (⟨F.p, v, ⊥⟩ : State P C).profile < ofOrd α.1 :=
    (Finset.sup_lt_iff (bot_lt_ofOrd _)).mpr fun f hf =>
      match f, (Finset.mem_filter.mp hf).2 with | .inl d, hd => hpbound d hd
  have hcut : cutoffCut K (donorField F) (⟨F.p, v, ⊥⟩ : State P C).profile < ofOrd α.1 :=
    evr_lt_of_lt_limit (limitPart_eq_self_of_isNonSuccessor (Or.inr α.2)) hm K K
  obtain ⟨b, hbvis, hactive, hb⟩ : ∃ b : ExtOrd, SelfVis K b ∧
      cutoffCut K (donorField F) (⟨F.p, v, ⊥⟩ : State P C).profile < b ∧ b < ofOrd α.1 := by
    rcases ExtOrd.cases (cutoffCut K (donorField F) (⟨F.p, v, ⊥⟩ : State P C).profile) with h0 | h0 | ⟨ν, h0⟩ <;> rw [h0] at hcut ⊢
    · exact ⟨ofOrd ((K + 1 : ℕ) : Ordinal.{0}),
        by simpa only [zero_add] using (FiniteCoverReceiving.selfVis_ofOrd_add_nat 0 (K + 1)).mono (Nat.le_succ K),
        bot_lt_ofOrd _, ofOrd_lt_ofOrd.mpr (by simpa only [zero_add] using FiniteCoverReceiving.add_nat_lt_limitStage (α := α) α.2.pos (K + 1))⟩
    · exact (not_top_lt hcut).elim
    · exact ⟨ofOrd (ν + ((K + 1 : ℕ) : Ordinal.{0})),
        (FiniteCoverReceiving.selfVis_ofOrd_add_nat ν (K + 1)).mono (Nat.le_succ K),
        ofOrd_lt_ofOrd.mpr (lt_add_of_pos_right ν (by positivity)),
        ofOrd_lt_ofOrd.mpr (FiniteCoverReceiving.add_nat_lt_limitStage (ofOrd_lt_ofOrd.mp hcut) _)⟩
  have heq : cutoffCut K (donorField F) (⟨F.p, v, b⟩ : State P C).profile =
      cutoffCut K (donorField F) (⟨F.p, v, ⊥⟩ : State P C).profile :=
    congrArg (fun x => extVisibilityReplace x K K) (donorMax_congr _ fun d hd => match d, hd with | .inl _, _ => rfl)
  exact ⟨b, hb, fun j =>
    { lawfulP := F.p_lawful.toBelow _, lawfulC := hv.toBelow _, shared := hshared
      futureP := fun d _ => SelfVis.mono (F.p_lawful.orderly d).symm (P.scheme.grade_pos d)
      futureC := fun d _ => SelfVis.mono (hv.orderly d).symm (C.scheme.grade_pos d)
      cutoff := hbvis.mono (min_le_right _ _), low := fun _ _ _ hd => le_top.trans_eq hd.symm },
    heq.trans_lt hactive⟩

end LowOnlyActualState

/-! ## LOW catalogues, supported/protected repairs, rank anchors, and recursive charts -/

namespace LowOnly.Family

open AmalgamationPlan CappedDonor CappedDonor.Ref CanonicalPairedInverse
open LadderScalarRendering RelativeLadderLayer ReceivingCatalogueRanks

variable {n K j B : ℕ} {P C : SemScheme n} (F : Family P C K)

def catalogue (j : ℕ) : Set (Field P C → ExtOrd) :=
  {a | a ∈ CanonicalPairedProfiles.inventory (Field P C) j ∧ ∃ S : State P C, F.Admissible j S ∧ S.profile = a}

abbrev Anchor (j : ℕ) := {a // a ∈ F.catalogue j}

instance (j : ℕ) : Fintype (F.Anchor j) :=
  ((CanonicalPairedProfiles.inventory_finite (Field P C) j).subset fun _ h => h.1).fintype

def fields (j : ℕ) (a : F.Anchor j) : Field P C → ExtOrd := a.val

theorem exists_supported_decoder (hj : 1 ≤ j) {S : State P C} (hS : F.Admissible j S) :
    ∃ Q : State P C, F.Admissible j Q ∧ Q.profile ∈ CanonicalPairedProfiles.inventory (Field P C) j ∧
      ∃ δ : ExtOrd → ExtOrd, Witness (gTop j) δ ∧ (∀ d, δ (Q.profile d) = S.profile d) ∧
        (∀ d, δ (Q.profile d) = ⊥ → Q.profile d = ⊥) := by
  obtain ⟨β, hβvis, hβbot, hproper, hprefix, -, δ, hδ, hread, -⟩ := exists_terminal_block_decoder S.profile j 0
  let S₀ := S.map (fun x => min x β)
  have hS₀ : F.Admissible j S₀ := hS.map F (capWitness hβvis hβbot) hj (capWitness_reflects_bottom hβbot)
  have hpr (d : Field P C) : S₀.profile d ≠ ⊤ := (State.profile_map _ _ d).symm ▸ hproper d
  have hS₀p : S₀.profile = fun x => min (S.profile x) β := funext (State.profile_map _ _)
  have hrd (d : Field P C) : δ ((S₀.normalize j).profile d) = S.profile d := by
    rw [State.profile_normalize, hS₀p]; exact hread d
  refine ⟨S₀.normalize j, F.normalize_admissible hj hS₀, normalize_inventory j hpr, δ, hδ, hrd, fun d hd => ?_⟩
  rw [State.profile_normalize, hS₀p]
  exact (PairedSlotEncoding.normalize_bot_iff j _ d).mpr (by rw [(hrd d).symm.trans hd, min_bot_left])

structure ProtectedRepair (a : Field P C → ExtOrd) (S : State P C) (j B : ℕ) where
  encoded : State P C
  admitted : F.Admissible j encoded
  canonical : encoded.profile ∈ CanonicalPairedProfiles.inventory (Field P C) j
  prefix_eq : ∀ d, min (encoded.profile d) (grid j B) = min (a d) (grid j B)
  decoder : ExtOrd → ExtOrd
  witness : Witness (gTop j) decoder
  readback : ∀ d, decoder (encoded.profile d) = S.profile d
  grid_fixed : ∀ b < B, decoder (grid j b) = grid j b
  reaches : grid j B ≤ decoder (grid j B)
  boundary_fixed : ∀ d, a d < grid j B → decoder (a d) = a d

def ProtectedRepair.anchor {F : Family P C K} {a : Field P C → ExtOrd} {S : State P C}
    (r : F.ProtectedRepair a S j B) : F.Anchor j :=
  ⟨r.encoded.profile, r.canonical, r.encoded, r.admitted, rfl⟩

private theorem exists_protected_repair (hj : 1 ≤ j) {a : Field P C → ExtOrd}
    (ha : a ∈ CanonicalPairedProfiles.inventory (Field P C) j) {S : State P C} (hS : F.Admissible j S)
    (hag : ∀ d, min (a d) (grid j B) = min (S.profile d) (grid j B)) : Nonempty (F.ProtectedRepair a S j B) := by
  obtain ⟨β, hβ, hβbot, hproper, hprefix, δ, hδ, hread, hfix, hreach, hbfix⟩ := exists_protected_block_decoder j B ha hag
  let V := S.map (fun x => min x β)
  have hV : F.Admissible j V := hS.map F (capWitness hβ hβbot) hj (capWitness_reflects_bottom hβbot)
  have hVprof : V.profile = fun x => min (S.profile x) β := funext (State.profile_map _ _)
  exact ⟨⟨V.normalize j, F.normalize_admissible hj hV, normalize_inventory j fun d => (State.profile_map _ _ d).symm ▸ hproper d,
    fun d => by rw [State.profile_normalize, hVprof]; exact hprefix d,
    δ, hδ, fun d => by rw [State.profile_normalize, hVprof]; exact hread d, hfix, hreach, hbfix⟩⟩

theorem private_protected_repair (hj : 1 ≤ j) {S : State P C} (hS : F.Admissible j S)
    (hcanon : S.profile ∈ CanonicalPairedProfiles.inventory (Field P C) j)
    {v : C.scheme.below (effC n j) → ExtOrd} (hv : RespectsSemanticsBelow C.rows (effC n j) v)
    (hag : ∀ d, min (v d) (grid j B) = min (S.lowerC j d) (grid j B)) :
    ∃ S', F.Admissible j S' ∧ S'.lowerC j = v ∧ Nonempty (F.ProtectedRepair S.profile S' j B) := by
  obtain ⟨S', hS', hv', hcap⟩ := F.private_lift hS hv ((grid_visible j B).mono (min_le_left _ _)) hag
  exact ⟨S', hS', hv', F.exists_protected_repair hj hcanon hS' fun d => (State.capEq_iff_profile.mp hcap d).symm⟩

theorem donor_protected_repair (hj : 1 ≤ j) {S : State P C} (hS : F.Admissible j S)
    (hcanon : S.profile ∈ CanonicalPairedProfiles.inventory (Field P C) j)
    {u : P.scheme.below (effC n j) → ExtOrd} (hu : RespectsSemanticsBelow P.rows (effC n j) u)
    (hag : ∀ d, min (u d) (grid j B) = min (S.lowerP j d) (grid j B)) :
    ∃ S', F.Admissible j S' ∧ S'.lowerP j = u ∧ Nonempty (F.ProtectedRepair S.profile S' j B) := by
  obtain ⟨S', hS', hu', hcap⟩ := F.donor_lift hS hu ((grid_visible j B).mono (min_le_left _ _)) hag
  exact ⟨S', hS', hu', F.exists_protected_repair hj hcanon hS' fun d => (State.capEq_iff_profile.mp hcap d).symm⟩

theorem exists_rank_anchor (hj : 1 ≤ j) {S : State P C} (hs : F.Admissible j S) :
    ∃ a : F.Anchor j, ∀ d, fieldRank a.val d = fieldRank S.profile d := by
  let l := freshFloor S.profile 0
  have hl : limitPart l = l := limitPart_omega0_mul _
  let β : ExtOrd := ofOrd (l + j)
  have hv : SelfVis j β := selfVis_ofOrd_iff.mpr (by have h := finitePart_limitPart_add_nat l j; rw [hl] at h; exact h.ge)
  let S₀ := S.map (fun x => min x β)
  have hs₀ : F.Admissible j S₀ := hs.map F (capWitness hv (ofOrd_ne_bot _)) hj (capWitness_reflects_bottom (ofOrd_ne_bot _))
  have hp (d : Field P C) : S₀.profile d ≠ ⊤ := by rw [State.profile_map]; exact fun h => ofOrd_ne_top _ (min_eq_top.mp h).2
  have hc := collapseBlock_witness j hl
  have hS₀p : S₀.profile = fun d => min (S.profile d) β := funext (State.profile_map _ S)
  refine ⟨⟨(S₀.normalize j).profile, normalize_inventory j hp, S₀.normalize j, F.normalize_admissible hj hs₀, rfl⟩, fun d => ?_⟩
  change fieldRank (S₀.normalize j).profile d = _
  rw [show (S₀.normalize j).profile = PairedSlotEncoding.normalize j S₀.profile from funext (State.profile_normalize j S₀),
    fieldRank_normalize j S₀.profile hp d, hS₀p]
  exact fieldRank_of_leftInverse S.profile (fun _ _ h => min_le_min_right _ h) hc.mono (min_bot_left _) hc.bot
    (fun e => collapseBlock_min (ofOrd_le_ofOrd.mpr le_self_add) (profile_lt_freshFloor S.profile 0 e)) d

theorem profile_visible_one (hj : 1 ≤ j) {S : State P C} (hS : F.Admissible j S) (d : Field P C) :
    SelfVis 1 (S.profile d) := by
  have hlow {D : SemScheme n} {v : Cell D.scheme → ExtOrd}
      (hv : RespectsSemanticsBelow D.rows (effC n j) (fun e => v e.1))
      (hf : ∀ e, j < D.scheme.grade e → SelfVis 1 (v e)) (e : Cell D.scheme) : SelfVis 1 (v e) :=
    if he : D.scheme.grade e ≤ j then
      selfVis_mono (hv.orderly ⟨e, Finset.subset_univ _, le_min he (gradeC_le e)⟩).symm (D.scheme.grade_pos e)
    else hf e (Nat.lt_of_not_ge he)
  rcases d with d | d | _
  · exact hlow hS.lawfulP hS.futureP d
  · exact hlow hS.lawfulC hS.futureC d
  · exact selfVis_mono hS.cutoff (le_min hj F.gap.K_pos)

theorem anchor_proper (a : F.Anchor j) (d : Field P C) : F.fields j a d ≠ ⊤ := a.property.1.2 d

theorem anchor_bound (a : F.Anchor j) (d : Field P C) : F.fields j a d ≤ RecursiveRungRendering.ceiling (Field P C) j :=
  (CanonicalPairedProfiles.inventory_bound _ _ a.property.1 d).trans
    (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr; omega) le_rfl))

theorem admissible_down {i : ℕ} (hj : 1 ≤ j) (hij : i ≤ j) {S : State P C} (hS : F.Admissible j S) :
    F.Admissible i S where
  lawfulP := hS.lawfulP.mono (effC_mono hij)
  lawfulC := hS.lawfulC.mono (effC_mono hij)
  shared := hS.shared
  futureP d _ := F.profile_visible_one hj hS (.inl d)
  futureC d _ := F.profile_visible_one hj hS (.inr (.inl d))
  cutoff := selfVis_mono hS.cutoff (min_le_min_right K hij)
  low hKi hm d hd := hS.low (hKi.trans hij) hm d hd

def normalizedAnchor {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) {S : State P C} (hS : F.Admissible j S)
    (hp : ∀ d, S.profile d ≠ ⊤) : F.Anchor i :=
  ⟨(S.normalize i).profile, normalize_inventory i hp, S.normalize i,
    F.normalize_admissible hi (F.admissible_down (hi.trans hij) hij hS), rfl⟩

theorem normalizedAnchor_fields {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) {S : State P C} (hS : F.Admissible j S)
    (hp : ∀ d, S.profile d ≠ ⊤) : F.fields i (F.normalizedAnchor hi hij hS hp) = PairedSlotEncoding.normalize i S.profile :=
  funext (State.profile_normalize i S)

def sideAt {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (hA : 0 < A.card)
    {E : SemScheme n} (incl : E.scheme.below (effC n 1) → D.below (A, 1))
    (d : E.scheme.below (effC n 1)) : (carrier D hA (X := Field P C) (Q := F.Anchor 1)).below (A, 1) :=
  ⟨old D hA (incl d).1, by rw [old_index]; exact (incl d).2⟩

end LowOnly.Family

/-! ## Ordered two-face boundary lawfulness and grade-one lifts -/

namespace LowOnlyOrderedLadder

open AmalgamationPlan CappedDonor LowOnly RelativeLadderLayer CanonicalPairedInverse

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n K : ℕ}
  (I : WholeDonorBoundary.Input A B C R m n n) (F : LowOnly.Family I.left I.right K)
  (hroot : ∀ i : Cell I.common.scheme,
    ∃ a : I.left.scheme.below (F.root.A, F.root.A.card), a.1 = I.shared.f i ∧ (F.root.face a).1 = I.shared.g i)

def field (d : Cell I.boundary) : Field I.left I.right :=
  match (OrderedFaceBoundary.enumeration I.leftScheme I.rightScheme I.shared).symm d with
  | .inl c => .inl c
  | .inr c => .inr (.inl c.1)

theorem field_read (S : State I.left I.right) (d : Cell I.boundary) : S.profile (field I d) = I.paste S.u S.v d := by
  unfold field WholeDonorBoundary.Input.paste OrderedFaceBoundary.paste
  dsimp [Function.comp]
  cases (OrderedFaceBoundary.enumeration I.leftScheme I.rightScheme I.shared).symm d <;> rfl

include hroot in
theorem shared {S : State I.left I.right} (hs : F.root.Shared S.u S.v) (i : Cell I.common.scheme) :
    S.u (I.shared.f i) = S.v (I.shared.g i) := by
  obtain ⟨a, ha, hb⟩ := hroot i; exact ha ▸ hb ▸ hs a

theorem field_donor (S : State I.left I.right) (d : Cell I.left.scheme) : S.profile (field I (I.leftFace.map d)) = S.u d :=
  (field_read I S _).trans (I.paste_left S.u S.v d)

include hroot in
theorem field_private {S : State I.left I.right} (hs : F.root.Shared S.u S.v) (d : Cell I.right.scheme) :
    S.profile (field I (I.rightFace.map d)) = S.v d :=
  (field_read I S _).trans (I.paste_right S.u S.v (shared I F hroot hs) d)

theorem proper (hB : B ⊂ A) (hC : C ⊂ A) (d : Cell I.boundary) : I.boundary.scope d ≠ A := by
  rcases OrderedFaceBoundary.covered I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le d with
    ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have hs := I.leftScheme.isPlan.subset_of_mem (I.leftScheme.scope_mem_plan c)
    exact fun he => hB.not_ge (((congrArg Prod.fst (I.leftFace.index c)).symm.trans he) ▸ hs)
  · have hs := I.rightScheme.isPlan.subset_of_mem (I.rightScheme.scope_mem_plan c)
    exact fun he => hC.not_ge (((congrArg Prod.fst (I.rightFace.index c)).symm.trans he) ▸ hs)

include hroot in
theorem boundary_lawful_at (j : ℕ) (S : State I.left I.right) (hs : F.Admissible j S) :
    RespectsSemanticsBelow I.rows (A, j) (fun d => S.profile (field I d.1)) := by
  let u := CellScheme.zeroAbove (S.lowerP j)
  let v := CellScheme.zeroAbove (S.lowerC j)
  have hshared (i : Cell I.common.scheme) : u (I.shared.f i) = v (I.shared.g i) := by
    have hg : I.left.scheme.grade (I.shared.f i) = I.right.scheme.grade (I.shared.g i) :=
      congrArg (fun x : Finset ι × ℕ => x.2) (I.shared.shared i)
    by_cases hd : I.left.scheme.grade (I.shared.f i) ≤ min j n
    · have he : I.right.scheme.grade (I.shared.g i) ≤ min j n := hg ▸ hd
      rw [show u (I.shared.f i) = S.u (I.shared.f i) from CellScheme.zeroAbove_low (S.lowerP j) ⟨_, Finset.subset_univ _, hd⟩,
        show v (I.shared.g i) = S.v (I.shared.g i) from CellScheme.zeroAbove_low (S.lowerC j) ⟨_, Finset.subset_univ _, he⟩]
      exact shared I F hroot hs.shared i
    · exact (CellScheme.zeroAbove_high (S.lowerP j) hd).trans (CellScheme.zeroAbove_high (S.lowerC j) (hg ▸ hd)).symm
  have he : (fun d : I.boundary.below (A, j) => S.profile (field I d.1)) = fun d => I.paste u v d.1 := by
    funext d; rw [field_read]
    rcases OrderedFaceBoundary.covered I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le d.1 with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · have hi := d.2.2; change I.boundary.grade d.1 ≤ j at hi; rw [← hc] at hi
      have hgrade : I.boundary.grade (I.leftFace.map c) = I.left.scheme.grade c := congrArg Prod.snd (I.leftFace.index c)
      have hg : I.left.scheme.grade c ≤ min j n := le_min (hgrade ▸ hi) (gradeC_le c)
      rw [← hc]
      exact (I.paste_left S.u S.v c).trans
        ((CellScheme.zeroAbove_low (S.lowerP j) ⟨c, Finset.subset_univ _, hg⟩).symm.trans (I.paste_left u v c).symm)
    · have hi := d.2.2; change I.boundary.grade d.1 ≤ j at hi; rw [← hc] at hi
      have hgrade : I.boundary.grade (I.rightFace.map c) = I.right.scheme.grade c := congrArg Prod.snd (I.rightFace.index c)
      have hg : I.right.scheme.grade c ≤ min j n := le_min (hgrade ▸ hi) (gradeC_le c)
      rw [← hc]
      exact (I.paste_right S.u S.v (shared I F hroot hs.shared) c).trans
        ((CellScheme.zeroAbove_low (S.lowerC j) ⟨c, Finset.subset_univ _, hg⟩).symm.trans (I.paste_right u v hshared c).symm)
  exact he ▸ (I.paste_respects hs.lawfulP.zeroAbove hs.lawfulC.zeroAbove hshared).toBelow (A, j)

def privateIncl (d : I.right.scheme.below (effC n 1)) : I.boundary.below (A, 1) :=
  ⟨I.rightFace.map d.1, I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _),
    (congrArg Prod.snd (I.rightFace.index d.1)).le.trans (d.2.2.trans (min_le_left _ _))⟩

def donorIncl (d : I.left.scheme.below (effC n 1)) : I.boundary.below (A, 1) :=
  ⟨I.leftFace.map d.1, I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _),
    (congrArg Prod.snd (I.leftFace.index d.1)).le.trans (d.2.2.trans (min_le_left _ _))⟩

include hroot in
private theorem side_lift (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
    {E : SemScheme n} (incl : E.scheme.below (effC n 1) → I.boundary.below (A, 1))
    (toField : Cell E.scheme → Field I.left I.right) (lower : State I.left I.right → E.scheme.below (effC n 1) → ExtOrd)
    (hlaw : ∀ {S}, F.Admissible 1 S → RespectsSemanticsBelow E.rows (effC n 1) (lower S))
    (hread : ∀ {S}, F.Admissible 1 S → ∀ d, S.profile (field I (incl d).1) = lower S d)
    (heq : ∀ S d, S.profile (toField d.1) = lower S d)
    (hbot : ∀ {p : E.scheme.below (effC n 1) → ExtOrd}, RespectsSemanticsBelow E.rows (effC n 1) p →
      ∃ S, F.Admissible 1 S ∧ lower S = p)
    (hprot : ∀ {S : State I.left I.right}, F.Admissible 1 S →
      S.profile ∈ CanonicalPairedProfiles.inventory (Field I.left I.right) 1 →
      ∀ (B : ℕ) {v : E.scheme.below (effC n 1) → ExtOrd}, RespectsSemanticsBelow E.rows (effC n 1) v →
        (∀ d, min (v d) (grid 1 B) = min (lower S d) (grid 1 B)) →
        ∃ S', F.Admissible 1 S' ∧ lower S' = v ∧ Nonempty (F.ProtectedRepair S.profile S' 1 B))
    {p : E.scheme.below (effC n 1) → ExtOrd}
    {q : (carrier I.boundary hA (X := Field I.left I.right) (Q := F.Anchor 1)).below (A, 1) → ExtOrd}
    (hp : RespectsSemanticsBelow E.rows (effC n 1) p)
    (hq : RespectsSemanticsBelow (rows I.boundary I.rows hA (field I) (F.fields 1) (proper I hB hC)) (A, 1) q)
    {γ : ExtOrd} (hγ : SelfVis 1 γ)
    (hag : ∀ d, min (q (F.sideAt I.boundary hA incl d)) γ = min (p d) γ) :
    ∃ w, RespectsSemanticsBelow (rows I.boundary I.rows hA (field I) (F.fields 1) (proper I hB hC)) (A, 1) w ∧
      (∀ d, w (F.sideAt I.boundary hA incl d) = p d) ∧ ∀ d, min (w d) γ = min (q d) γ := by
  by_cases hz : γ = ⊥
  · obtain ⟨S, hs, he⟩ := hbot hp
    obtain ⟨a, ha⟩ := F.exists_rank_anchor le_rfl hs
    exact ⟨fun d => renderWith I.boundary hA (field I) (F.fields 1) a S.profile ⊤ d.1,
      renderWith_respects I.boundary I.rows hA (field I) (F.fields 1) (proper I hB hC) a S.profile ha
        (fun _ => le_top) (F.profile_visible_one le_rfl hs) (extVisibilityReplace_top 1 1) (boundary_lawful_at I F hroot 1 S hs),
      fun d => (renderWith_old I.boundary hA (field I) (F.fields 1) a S.profile ⊤ ha (incl d).1).trans
        ((hread hs d).trans (congrFun he d)),
      fun _ => by simp only [hz, min_bot_right]⟩
  · let seed : F.Anchor 1 := ⟨((Family.zero : State I.left I.right).normalize 1).profile,
      Family.normalize_inventory 1 (fun d => by rcases d with _ | _ | _ <;> exact bot_ne_top),
      _, F.normalize_admissible le_rfl (F.zero_admissible 1), rfl⟩
    exact ReceivingRankLift.exists_ladder_positive_lift I.boundary I.rows hA (field I) (F.fields 1) (proper I hB hC) seed
      (fun a => a.property.1)
      (fun a x => by obtain ⟨S, hS, he⟩ := a.property.2; change SelfVis 1 (a.val x); rw [← he]; exact F.profile_visible_one le_rfl hS x)
      (fun a => by obtain ⟨S, hs, he⟩ := a.property.2; exact (funext fun d => (congrFun he _).symm) ▸ boundary_lawful_at I F hroot 1 S hs)
      E.rows (min_le_left _ _) incl toField
      (fun a d => by obtain ⟨S, hs, he⟩ := a.property.2; change a.val _ = a.val _; rw [← he, hread hs d, heq S d])
      (fun a => by obtain ⟨S, hS, he⟩ := a.property.2; exact (funext fun d => (congrFun he _).symm.trans (heq S d)) ▸ hlaw hS)
      (fun a B p' hp' hcap => by
        obtain ⟨S, hS, heS⟩ := a.property.2
        obtain ⟨T, _, hT, ⟨r⟩⟩ := hprot hS (heS.symm ▸ a.property.1) B hp'
          (fun d => (hcap d).trans (by change min (a.val (toField d.1)) _ = _; rw [← heS, heq S d]))
        exact ⟨r.anchor, r.decoder, r.witness,
          fun d => (r.readback (toField d.1)).trans ((heq T d).trans (congrFun hT d)),
          fun f => (congrArg (fun z => min (z f) _) heS).symm.trans (r.prefix_eq f).symm⟩)
      hp hq hγ (bot_lt_iff_ne_bot.mpr hz) hag

include hroot in
theorem private_lift (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
    {p : I.right.scheme.below (effC n 1) → ExtOrd}
    {q : (carrier I.boundary hA (X := Field I.left I.right) (Q := F.Anchor 1)).below (A, 1) → ExtOrd}
    (hp : RespectsSemanticsBelow I.right.rows (effC n 1) p)
    (hq : RespectsSemanticsBelow (rows I.boundary I.rows hA (field I) (F.fields 1) (proper I hB hC)) (A, 1) q)
    {γ : ExtOrd} (hγ : SelfVis 1 γ)
    (hag : ∀ d, min (q (F.sideAt I.boundary hA (privateIncl I) d)) γ = min (p d) γ) :
    ∃ w, RespectsSemanticsBelow (rows I.boundary I.rows hA (field I) (F.fields 1) (proper I hB hC)) (A, 1) w ∧
      (∀ d, w (F.sideAt I.boundary hA (privateIncl I) d) = p d) ∧ ∀ d, min (w d) γ = min (q d) γ :=
  side_lift I F hroot hA hB hC (privateIncl I) (fun d => .inr (.inl d)) (fun S => S.lowerC 1)
    (fun hS => hS.lawfulC) (fun hS d => field_private I F hroot hS.shared d.1) (fun _ _ => rfl)
    (fun hp => F.private_bottom_supply hp) (fun {_} hS hcanon _ {_} hv hcap => F.private_protected_repair le_rfl hS hcanon hv hcap)
    hp hq hγ hag

include hroot in
theorem donor_lift (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
    {p : I.left.scheme.below (effC n 1) → ExtOrd}
    {q : (carrier I.boundary hA (X := Field I.left I.right) (Q := F.Anchor 1)).below (A, 1) → ExtOrd}
    (hp : RespectsSemanticsBelow I.left.rows (effC n 1) p)
    (hq : RespectsSemanticsBelow (rows I.boundary I.rows hA (field I) (F.fields 1) (proper I hB hC)) (A, 1) q)
    {γ : ExtOrd} (hγ : SelfVis 1 γ)
    (hag : ∀ d, min (q (F.sideAt I.boundary hA (donorIncl I) d)) γ = min (p d) γ) :
    ∃ w, RespectsSemanticsBelow (rows I.boundary I.rows hA (field I) (F.fields 1) (proper I hB hC)) (A, 1) w ∧
      (∀ d, w (F.sideAt I.boundary hA (donorIncl I) d) = p d) ∧ ∀ d, min (w d) γ = min (q d) γ :=
  side_lift I F hroot hA hB hC (donorIncl I) .inl (fun S => S.lowerP 1)
    (fun hS => hS.lawfulP) (fun _ d => field_donor I _ d.1) (fun _ _ => rfl)
    (fun hp => F.donor_bottom_supply hp) (fun {_} hS hcanon _ {_} hu hcap => F.donor_protected_repair le_rfl hS hcanon hu hcap)
    hp hq hγ hag

end LowOnlyOrderedLadder

end
end VaughtConjecture.Knight
