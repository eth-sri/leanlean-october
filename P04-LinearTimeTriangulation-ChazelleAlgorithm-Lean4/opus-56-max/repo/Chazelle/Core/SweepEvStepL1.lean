module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStepL0
public import Chazelle.Core.SweepEvTasks4
public import Chazelle.Core.SweepEvCand5
public import Chazelle.Core.SweepEvWinM
public import Chazelle.Core.SweepEvStopM2
public import Chazelle.Core.SweepEvOrigin

/-!
# The sweep (WP-D), stage 3: no cut between two keys (step 1 of Tasks L1 and L2)

* `attach_far`: the chord seen from a point of `C₂` (not the shared vertex) is attached on the
  `C₁` part only at its far end;
* `whole_lt_right`: a non-stop chord seen from an end of a chord of `S₂` on `C₂`, attached on the
  `C₁` part beyond the start, ends strictly before the far end of the chord of `S₂` (otherwise
  the far end is on `C₂`, the shared vertex, or a box-wall end, whose chord is a wall piece);
* **`no_cut_core`/`no_cut_between`**: in an iteration of the event loop (`LoopInv` at `c`, the
  window `WinOut c cw`, the reset `cs`, the batch of origins `co`), every chord of `F₂⁺` attached
  beyond the key of `c` is attached at or after a stop not yet passed, or at or after the best
  candidate, or strictly after the window end.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo WalkEmbed SweepRam Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp point_ext)

@[expose] public section

section Math

variable {a : Point} {σ t : ℝ} {p : ℕ}

variable {J : Merge.Junction}

theorem stp_gW_lt : gW J < J.whole.model.W.n := by
  have := tpos_lt J.whole J.m₁
  rw [cm_n J.whole]; unfold gW; omega

/-- **The chord seen from a point of `C₂` is attached on the `C₁` part only at its far end.** -/
theorem attach_far (hP : J.P.Simple) (hσ : σ = 1 ∨ σ = -1)
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared) (hfree : J.whole.FreeAt a σ)
    (hA : J.whole.model.W.SideAttach (J.whole.shoot a σ) p t)
    (hoff : (Lst J) ≤ J.oW (p + t)) :
    J.whole.model.W.sidePt p t = rayPt a σ (J.whole.hitParam a σ) := by
  obtain ⟨hτ, -, hint⟩ := Merge.hit_of_freeAt J.whole (J.whole.snd_le_top_of_mem_set (J.right_set_subset haR)) hσ hfree
  rcases (FactsChain.walkAx J.whole hP).attach_endpoint (fun s hs => by
      rw [lerp_rayPt]
      exact hint _ (mul_pos hs.1 hτ) (by nlinarith [hs.2])) hA with h | h
  · exfalso
    have := auto off_right_pt J hP (empty_subset _) finite_empty hA.1 hA.2.1 hA.2.2.1
    rw [← oW_eq, ← Lst_eq] at this
    grind
  omega

/-- **A non-stop chord from an end of a chord of `S₂` on `C₂`, attached beyond the start, ends
strictly before the far end of that chord.** -/
theorem whole_lt_right (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) {c : Set Point} (hc : c ∈ S₂)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared) (hfree : J.whole.FreeAt a σ)
    (hns : ¬ StopChord2 J S₂ (J.whole.shoot a σ))
    (hA : J.whole.model.W.SideAttach (J.whole.shoot a σ) p t)
    (hoff : (Lst J) < J.oW (p + t)) :
    J.whole.hitParam a σ < J.right.hitParam a σ := by
  have_hσ_2
  obtain ⟨-, ha₂, -, hR⟩ := right_hit_end (hS₂ hc) ha
  refine lt_of_le_of_ne (by
      rw [whole_hitParam_eq_min J (le_trans ha₂ J.right_top_le) hσ, right_hitParam_eq J ha₂]
      grind) fun heq => ?_
  have ha2 : a.2 ≤ J.whole.top.2 := le_trans ha₂ J.right_top_le
  obtain ⟨hτ, hwD, -⟩ := auto Merge.hit_of_freeAt J.whole
  have hpt := attach_far hP hσ haR hav hfree hA hoff.le
  have hAdm :=
    F₂plus_subset J hS₂ (auto shoot_end_mem)
  set τ := J.whole.hitParam a σ with hτd
  -- the far end of `c`
  obtain ⟨b, σ', hσ', hb, hwb⟩ : ∃ b σ', σ' = -σ ∧
      ((σ' = 1 ∧ b = Merge.lend c) ∨ (σ' = -1 ∧ b = Merge.rend c)) ∧ rayPt a σ τ = b := by
    grind
  have hbmem : b ∈ J.whole.shoot a σ := by
    rw [← hwb]; exact Chazelle.Geometry.right_mem_segment _ _
  have hbD : b ∉ J.whole.dom := by grind
  by_cases hbR : b ∈ J.right.set
  · by_cases hbv : b = J.shared
    · rw [hbv] at hbmem hbD
      obtain ⟨σ''⟩ := auto chord_eq_shoot_of_end J.whole
      exact hns (Or.inl (auto Or.inl))
    · have := auto off_right_pt J hP (empty_subset _) finite_empty hA.1 hA.2.1 hA.2.2.1
      rw [← oW_eq, ← Lst_eq] at this
      grind
  · obtain ⟨σ'', hσ'', hfr, he⟩ := auto chord_eq_shoot_of_end J.whole
    -- the direction from `b` is back towards `a`
    obtain ⟨hτ'', -⟩ := auto Merge.hit_of_freeAt J.whole _ hσ'' hfr
    have haIn := he ▸ origin_mem J
    obtain ⟨s, hs0, hs1, has⟩ := Chazelle.Geometry.mem_segment_iff_lerp.1 haIn
    rw [lerp_rayPt] at has
    have hx := congrArg Prod.fst has
    rw [rayPt_fst] at hx
    have hb1 : b.1 = a.1 + σ * τ := by grind
    generalize J.whole.hitParam b σ'' = τ'' at hx hτ''
    have hσσ : σ'' = σ' := by
      rw [hσ']
      rcases hσ with rfl | rfl <;> rcases hσ'' with rfl | rfl
      · nlinarith [mul_nonneg hs0 hτ''.le]
      · norm_num
      · norm_num
      · nlinarith [mul_nonneg hs0 hτ''.le]
    exact hns (Or.inl (auto Or.inr))

end Math

section Iter

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}
  {c cw cs co c' : Config}

/-- The registers kept by the window computation. -/
theorem stp_win_keep (hregW : agreesOn r cw c, bandOf r ∉ oracleBands → ¬ WR r → r ≠ ALLOC)
    {k : ℕ} (hk : (600 ≤ k ∧ k < 700) ∨ (2400 ≤ k ∧ k ≤ 2406) ∨ (2430 ≤ k ∧ k ≤ 2459) ∨
      (2600 ≤ k ∧ k ≤ 2699)) : cw.nreg (sw k) = c.nreg (sw k) :=
  auto hregW _ (band_sw_not (by grind))

/-- The registers kept by the reset and the batch of origins. -/
theorem stp_batch_keep (hR : ResetRel cw cs)
    (hregB : agreesOn r co cs, bandOf r ∉ oracleBands → ¬ OrgR r → ¬ LR r → r ≠ ALLOC)
    {k : ℕ} (hk : (600 ≤ k ∧ k < 700) ∨ (2400 ≤ k ∧ k ≤ 2409) ∨ (2418 ≤ k ∧ k ≤ 2459) ∨
      (2600 ≤ k ∧ k ≤ 2699)) : cs.nreg (sw k) = cw.nreg (sw k) ∧ co.nreg (sw k) = cw.nreg (sw k) := by
  refine ⟨auto hR.2.2.2, (hregB _ (band_sw_not (by grind)) ?_ ?_
    (by grind)).trans (auto hR.2.2.2)⟩
  · unfold OrgR CandR BestR LblR bF bE bH bN bL sw; omega
  · unfold LR oK oS sw; omega

set_option hygiene false

local macro "obtain_hregB" : tactic => `(tactic| (
    obtain ⟨hregB, -, A, hBA⟩ := hB
    have kW := fun {k : ℕ} hk => stp_win_keep hregW (k := k) hk
    have kB := fun {k : ℕ} hk => stp_batch_keep hR hregB (k := k) hk))

/-- **No cut before the candidates (core)**: a chord of `F₂⁺` attached beyond the key of `c`, with
no cut strictly between the key and it, is a stop not yet passed, or is accepted (so the best
candidate is at or before it), or lies beyond the window end. -/
theorem no_cut_core (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (L : LoopInv P J N₁ N₂ c₀ c)
    (hW : WinOut P J N₁ c cw) (hR : ResetRel cw cs)
    (hB : BatchInv P J N₂ cs
      (ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) (cs.nreg wGK) [])
      (iterO N₂ cs) co)
    {e : Set Point} (he : e ∈ J.F₂plus (N₂.F J.right.model P.sheared)) {p : ℕ} {t : ℝ}
    (hA : J.whole.model.W.SideAttach e p t) (hlt : P.keyOff J c < J.oW (p + t))
    (hgap : ∀ e' ∈ J.F₂plus (N₂.F J.right.model P.sheared), ∀ q s,
      J.whole.model.W.SideAttach e' q s →
        ¬ (P.keyOff J c < J.oW (q + s) ∧ J.oW (q + s) < J.oW (p + t))) :
    (∃ i, c.nreg sP ≤ i ∧ i < c.nreg sC ∧ stopOff P J c i = J.oW (p + t)) ∨
    (co.nreg bF = 1 ∧ P.offK J (co.nreg bE) (co.nreg bH) ≤ J.oW (p + t)) ∨
    (cw.nreg wX = 0 ∧ P.offK J (cw.nreg wE) (cw.nreg wH) < J.oW (p + t)) := by
  classical
  set_S₂
  have hP := E.hP
  have hS₂ : J.right.model.ChordFamily P.sheared S₂ := E.hNF₂.1
  have hS₂a : S₂ ⊆ J.right.augChords := hS₂.2.1
  have hLst : (Lst J) < J.oW (p + t) := lt_of_le_of_lt L.keyL hlt
  -- a stop chord at the position is a stop not yet passed
  have stopCase : ∀ s ∈ J.F₂plus S₂, J.whole.model.W.SideAttach s p t → StopChord2 J S₂ s →
      ∃ i, c.nreg sP ≤ i ∧ i < c.nreg sC ∧ stopOff P J c i = J.oW (p + t) := by
    intro s hs hsA hss
    obtain ⟨rs, ax, hlen, -, hrec, -, hok, -⟩ := L.stops
    obtain ⟨r, hr, hreq⟩ := List.mem_map.1 (hok.2.1 s hs hss p t hsA hLst.le)
    obtain_i_3
    obtain ⟨e0, e1, -⟩ := hrec i hi
    rw [auto List.getD_eq_getElem] at e0 e1
    have hoff : stopOff P J c i = J.oW (p + t) := by
      show_offK
      show J.oW ((rs[i].1) + J.whole.model.param P.sheared ⟨rs[i].1, rs[i].2.1⟩) = _
      grind
    refine ⟨i, ?_, hlen ▸ hi, hoff⟩
    by_contra hlt'
    push Not at hlt'
    have := (L.ptrL i (hlen ▸ hi)).1 hlt'
    grind
  by_cases hst : StopChord2 J S₂ e
  · grind
  obtain ⟨ch, hch, a, σ, ha, haR, hav, hat, hfree, rfl, hsrc⟩ :=
    auto nonstop_found hP hS₂ (F₂plus_chordFamily E) L.keyL L.inv hA.1 hA.2.1 hA.2.2.1
  rcases hsrc with ⟨V, hV, hVΛ, hT⟩ | ⟨s, hs, hsA, hss, -⟩
  swap
  · grind
  by_cases hwin : cw.nreg wX = 0 ∧ P.offK J (cw.nreg wE) (cw.nreg wH) < J.oW (p + t)
  · grind
  right; left
  have_hσ_2
  have hlt' := auto whole_lt_right
  have hpt := attach_far hP hσ haR hav hfree hA hLst.le
  have hnv : J.whole.model.W.sidePt p t ≠ J.shared := by
    intro h
    obtain ⟨σ'⟩ := chord_eq_shoot_of_end J.whole (F₂plus_subset J hS₂a he) (h ▸ hA.2.2.2.1) fun hd =>
        J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset J.shared_mem_left)
    exact hst (Or.inl (auto Or.inl))
  obtain ⟨-, -, d, hMV, hmE, hArr⟩ := auto cand_prep hP hS₂a hch ha haR hav (by
      rcases SweepStop.hit_cases (right_hit_end (hS₂a hch) ha).2.1 hσ with h | h
      all_goals grind)
  -- the endpoint query
  obtain ⟨i, hi, hci⟩ := Restore.mem_F_iff hch
  obtain ⟨j, hj, hji, hjO⟩ : ∃ j, j < 2 * N₂.nChords ∧ (∃ s, s ≤ 1 ∧ j = 2 * i + s) ∧
      J.endOrigin P.sheared N₂ j = a ∧ endDir j = σ := by
    unfold Merge.Junction.endOrigin endDir
    rcases_ha
    · refine ⟨2 * i, by omega, by grind, ?_, ?_⟩
      all_goals grind
    · refine ⟨2 * i + 1, by omega, by grind, ?_, ?_⟩
      all_goals grind
  -- the registers through the window, the reset and the batch
  obtain ⟨rs₁, -, -, hgk, -, -, -, -, -, hcov, -, hregW⟩ := hW
  obtain_hregB
  have ekN : cs.nreg kN = c.nreg kN := by grind
  have ekL : ∀ u, u < 4 → cs.nreg (kL + u) = c.nreg (kL + u) := fun u hu => by
    have := (auto kB (k := 2403 + u)).1.trans (auto kW)
    rwa [show sw (2403 + u) = kL + u by unfold kL sw; omega] at this
  have egN : cs.nreg gN = c.nreg gN := by grind
  have egR : ∀ u, u < 2 → cs.nreg (gR + u) = c.nreg (gR + u) := fun u hu => by
    have := (auto kB (k := 2441 + u)).1.trans (auto kW)
    rwa [show sw (2441 + u) = gR + u by unfold gR sw; omega] at this
  have hreg : ∀ l, l < N₂.nRegions → regOf J.right.model P.sheared N₂ l = V →
      j ∈ regO N₂ l := by
    intro l hl hlV
    refine ⟨i, ((((regOf_spec E.hNF₂).2.2.2.1) l hl).1 i).2 ⟨hi, ?_⟩, hji⟩
    rwa [← hci, hlV]
  have hoffd : (Lst J) + ψ J d + t = J.oW (p + t) := by
    rw [oW_def, off_key' stp_gW_lt hA.1 hA.2.1 hA.2.2.1, ← hmE]
    unfold mEdge
    rw [dOf_add_mod stp_gW_lt (Lst_ψ_lt hP hMV.1)]
    grind
  have hlo : rayPt a σ (J.whole.hitParam a σ) ∈
      ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) (cs.nreg wGK) [] := by
    have hin := auto hcov d t hMV hA.2.1 hA.2.2.1 (by rwa [hoffd])
    rw [hArr.2.2.2.1, ← hgk] at hin
    rw [hR.1, show cs.nreg wGB = cw.nreg wGB from (kB (by omega)).1, show cs.nreg wGK = cw.nreg wGK from (kB (by omega)).1]
    omega
  -- accepted, so the best candidate is at or before it
  obtain ⟨h, hh, hmA⟩ := auto hBA.comp j (by
      rcases hVΛ with ⟨l, hl, hlV⟩ | hg
      · obtain_u
      · obtain_u_3
        exact hreg _ (L.gapR u hu) hlV) hj ⟨by grind, by grind,
    by grind⟩ p t
  have hoT : offT P J (j, p, h) = J.oW (p + t) := by
    show J.oW (p + J.whole.model.param P.sheared ⟨p, h⟩) = _
    grind
  obtain ⟨hbF⟩ := hBA.bMin _ hmA (by rwa [hoT, show cs.nreg kE = c.nreg kE by grind, show cs.nreg kH = c.nreg kH by grind])
  grind

/-- **No cut before the candidates**: every chord of `F₂⁺` attached beyond the key of `c` is
attached at or after a stop not yet passed, or at or after the best candidate, or strictly after
the window end. -/
theorem no_cut_between (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (L : LoopInv P J N₁ N₂ c₀ c)
    (hW : WinOut P J N₁ c cw) (hR : ResetRel cw cs)
    (hB : BatchInv P J N₂ cs
      (ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) (cs.nreg wGK) [])
      (iterO N₂ cs) co)
    {e : Set Point} (he : e ∈ J.F₂plus (N₂.F J.right.model P.sheared)) {p : ℕ} {t : ℝ}
    (hA : J.whole.model.W.SideAttach e p t) (hlt : P.keyOff J c < J.oW (p + t)) :
    (∃ i, c.nreg sP ≤ i ∧ i < c.nreg sC ∧ stopOff P J c i ≤ J.oW (p + t)) ∨
    (co.nreg bF = 1 ∧ P.offK J (co.nreg bE) (co.nreg bH) ≤ J.oW (p + t)) ∨
    (cw.nreg wX = 0 ∧ P.offK J (cw.nreg wE) (cw.nreg wH) < J.oW (p + t)) := by
  classical
  set_S₂
  have hF := F₂plus_chordFamily E
  set K := {x : ℝ | J.whole.model.IsCut (J.F₂plus S₂) x ∧ P.keyOff J c < J.oW x} with hK
  obtain ⟨x, ⟨⟨e', he', p', t', hA', rfl⟩, hx⟩, hmin⟩ := Set.exists_min_image K J.oW (auto ((FactsChain.walkAx J.whole E.hP).finite_cuts hF.2.1 hF.1).subset) ⟨_, ⟨⟨e, he, p, t, hA, rfl⟩, hlt⟩⟩
  have hgap : ∀ e'' ∈ J.F₂plus S₂, ∀ q s, J.whole.model.W.SideAttach e'' q s →
      ¬ (P.keyOff J c < J.oW (q + s) ∧ J.oW (q + s) < J.oW (p' + t')) := by
    grind [Model.IsCut]
  rcases auto no_cut_core with ⟨i⟩ | ⟨h1⟩ | ⟨h1⟩
  all_goals grind

/-- The facts of an iteration seen at the configuration after the origins: the stop pointer and
the stops, the window. -/
theorem iter_stops (L : LoopInv P J N₁ N₂ c₀ c) (hI : IterRel P J N₁ N₂ c cw cs co c') :
    co.nreg sP = c.nreg sP ∧ co.nreg sC = c.nreg sC ∧
    (∀ i, i < c.nreg sC → stopOff P J co i = stopOff P J c i) ∧
    co.nreg wX = cw.nreg wX ∧ co.nreg wE = cw.nreg wE ∧ co.nreg wH = cw.nreg wH := by
  obtain ⟨hW, hAl, hR, hB, -⟩ := hI
  obtain ⟨rs₁, -, -, -, -, -, -, -, -, -, hmW, hregW⟩ := hW
  obtain_hregB
  have eAs : cs.nreg ALLOC = cw.nreg ALLOC := auto hR.2.2.2
  have hmem : ∀ x, x < c.nreg ALLOC → c.nreg cTB + 6 * N₂.nChords ≤ x → co.nmem x = c.nmem x := by
    intro x hx hx'
    rw [auto hBA.memT x, hR.1, hmW x hx]
  have hlay := L.lay1
  have hlay2 := L.lay2
  have hlay4 := L.lay4
  refine ⟨by grind, by grind, fun i hi => ?_, by grind⟩
  unfold stopOff stopE stopH
  rwd [show co.nreg sB = c.nreg sB by grind, hmem, hmem]

/-- **No cut strictly between the key of an iteration and the next key** (Task L1, step 1). -/
theorem no_cut_iter (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (L : LoopInv P J N₁ N₂ c₀ c)
    (hI : IterRel P J N₁ N₂ c cw cs co c') :
    NoCutIn J (N₂.F J.right.model P.sheared) (P.keyOff J c) (P.keyOff J c') := by
  rintro x ⟨e, he, p, t, hA, rfl⟩ - - ⟨h1, h2⟩
  obtain ⟨esP, esC, est, ewX, ewE, ewH⟩ := iter_stops L hI
  obtain ⟨hW, -, hR, hB, hK⟩ := hI
  obtain ⟨-, -, -, hK4⟩ := hK
  rcases auto no_cut_between with ⟨i, hi1, hi2, hi3⟩ | ⟨hbF, hb⟩ | ⟨hwX, hw⟩
  · obtain ⟨-, -, -, hKs, -⟩ := auto hK4
    have h3 := auto hKs
    rw [esP] at h3
    change P.keyOff J c' ≤ stopOff P J co (c.nreg sP) at h3
    have h4 := L.sorted (c.nreg sP) i hi1 hi2
    grind
  · obtain ⟨-, -, hKb, -⟩ := hK4 (Or.inl hbF)
    exact absurd ((hKb hbF).trans hb) (not_le.2 h2)
  · obtain ⟨-, -, -, -, hKw, -⟩ := auto hK4
    have h3 := hKw (by rwa [ewX])
    rw [ewE, ewH] at h3
    exact absurd (h3.trans hw.le) (not_le.2 h2)

/-- **No cut after the last key** (Task L2, `DoneNoCut`): when the iteration finishes, no cut lies
beyond the key. -/
theorem no_cut_done (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (L : LoopInv P J N₁ N₂ c₀ c)
    (hI : IterRel P J N₁ N₂ c cw cs co c') (hd : c'.nreg dF = 1) :
    NoCutIn J (N₂.F J.right.model P.sheared) (P.keyOff J c) J.whole.model.W.n := by
  rintro x ⟨e, he, p, t, hA, rfl⟩ - - ⟨h1, -⟩
  obtain ⟨esP, esC, -, ewX, -⟩ := iter_stops L hI
  obtain ⟨hW, -, hR, hB, hK⟩ := hI
  obtain ⟨-, -, -, hK4⟩ := hK
  rcases auto no_cut_between with ⟨i, hi1, hi2, -⟩ | ⟨hbF, -⟩ | ⟨hwX, -⟩
  all_goals omega
