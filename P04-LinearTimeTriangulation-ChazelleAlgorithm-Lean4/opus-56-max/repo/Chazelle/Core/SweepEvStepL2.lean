module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStepL1

/-!
# The sweep (WP-D), stage 3: the chords found at a key (Task L1)

* `stp_pre_frame`: the window and the reset keep the registers of the loop state and the memory below
  the allocator;
* `stp_stop_at`: a stop chord attached on the `C₁` part is a stop record;
* `stp_stop_near`: a stop record at the first cut beyond the key is the stop `sP` or `sP + 1`;
* `stp_query_tried`: the chord of `S₂` of a non-stop chord at the first cut beyond the key (given by
  `nonstop_found`) is tried in the iteration (both endpoint queries are in `iterO`);
* **`stp_accepted_of_found`**: a non-stop chord attached at the first cut beyond the key, not beyond
  the window end, is accepted by the batch of origins.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo WalkEmbed SweepRam Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {s ch e : Set Point} {p i pK : ℕ} {t o tK : ℝ}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}
  {c cw cs co c' : Config}

/-- **The window and the reset** keep the loop registers and the memory below the allocator. -/
theorem stp_pre_frame (hW : WinOut P J N₁ c cw) (hR : ResetRel cw cs) :
    (∀ k, (600 ≤ k ∧ k < 700) ∨ (2400 ≤ k ∧ k ≤ 2406) ∨ (2430 ≤ k ∧ k ≤ 2459) ∨
      (2600 ≤ k ∧ k ≤ 2699) → cs.nreg (sw k) = c.nreg (sw k)) ∧
    sameBelow (c.nreg ALLOC) cs.nmem c.nmem ∧
    cs.nreg wGB = cw.nreg wGB ∧ cs.nreg wGK = cw.nreg wGK := by
  obtain ⟨rs₁, -, -, -, -, -, -, -, -, -, hmW, hregW⟩ := hW
  refine ⟨fun k hk => ?_, fun x hx => by rw [hR.1, hmW x hx], ?_, ?_⟩
  · rw [auto hR.2.2.2]
    exact stp_win_keep hregW hk
  · exact auto hR.2.2.2
  · exact auto hR.2.2.2

section
variable (L : LoopInv P J N₁ N₂ c₀ c)
include L

/-- **A stop chord attached on the `C₁` part is a stop record.** -/
theorem stp_stop_at
    (hs : s ∈ J.F₂plus (N₂.F J.right.model P.sheared))
    (hss : StopChord2 J (N₂.F J.right.model P.sheared) s)
    (hsA : J.whole.model.W.SideAttach s p t) (hL : (Lst J) ≤ J.oW (p + t)) :
    ∃ rs ax, StopData P J N₂ c rs ax ∧ ∃ i, ∃ hi, rs[i].1 = p ∧
      J.whole.model.param P.sheared ⟨rs[i].1, rs[i].2.1⟩ = t ∧
      J.stopSet P.sheared N₂ rs[i].2.2.1 rs[i].2.2.2.1 rs[i].2.2.2.2 = s ∧
      i < c.nreg sC ∧ stopOff P J c i = J.oW (p + t) := by
  obtain ⟨rs, ax, hD⟩ := L.stops
  obtain ⟨hlen, -, hrec, -, hok, -⟩ := id hD
  obtain ⟨r, hr, hreq⟩ := List.mem_map.1 (hok.2.1 s hs hss p t hsA hL)
  obtain_i_3
  obtain ⟨e0, e1, -⟩ := hrec i hi
  rw [auto List.getD_eq_getElem] at e0 e1
  have hoff : stopOff P J c i = J.oW (p + t) := by
    show_offK
    show J.oW ((rs[i].1) + J.whole.model.param P.sheared ⟨rs[i].1, rs[i].2.1⟩) = _
    grind
  grind

/-- **Every stop record is a cut** of `F₂⁺` on the `C₁` part. -/
theorem stp_stop_cut (hi : i < c.nreg sC) :
    ∃ e ∈ J.F₂plus (N₂.F J.right.model P.sheared), ∃ p t,
      J.whole.model.W.SideAttach e p t ∧ stopOff P J c i = J.oW (p + t) ∧
      StopChord2 J (N₂.F J.right.model P.sheared) e := by
  obtain ⟨rs, ax, hD⟩ := L.stops
  obtain ⟨hlen, -, hrec, -, hok, -⟩ := hD
  have hi' := hlen ▸ hi
  have hmem : (stopsOf J P.sheared N₂ rs)[i]'(by simpa [stopsOf] using hi') ∈
      stopsOf J P.sheared N₂ rs := List.getElem_mem _
  obtain ⟨h1, h2, h3, -⟩ := hok.1 _ hmem
  obtain ⟨e0, e1, -⟩ := hrec i hi'
  rw [auto List.getD_eq_getElem] at e0 e1
  refine ⟨_, h1, _, _, h3, ?_, h2⟩
  show_offK
  simp [stopsOf]
  rfl

/-- **The stops at the first cut beyond the key** are the stops `sP` and `sP + 1`. -/
theorem stp_stop_near (ho : P.keyOff J c < o)
    (hgap : ∀ e ∈ J.F₂plus (N₂.F J.right.model P.sheared), ∀ q s,
      J.whole.model.W.SideAttach e q s → ¬ (P.keyOff J c < J.oW (q + s) ∧ J.oW (q + s) < o))
 (hi : i < c.nreg sC) (hio : stopOff P J c i = o) :
    i = c.nreg sP ∨ i = c.nreg sP + 1 := by
  have hpi : c.nreg sP ≤ i := by
    by_contra h
    have := auto (L.ptrL i hi).1
    linarith
  -- every stop from `sP` to `i` is at `o`
  have hat : ∀ i', c.nreg sP ≤ i' → i' ≤ i → stopOff P J c i' = o := by
    intro i' h1 h2
    have hi' : i' < c.nreg sC := by omega
    have hgt : P.keyOff J c < stopOff P J c i' := by
      by_contra h
      have := (L.ptrL i' hi').2 (not_lt.1 h)
      omega
    have hle := hio ▸ L.sorted i' i h2 hi
    grind [stp_stop_cut]
  by_contra hne
  have h2 : c.nreg sP + 2 ≤ i := by omega
  have := auto L.two (c.nreg sP)
  grind

end

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (L : LoopInv P J N₁ N₂ c₀ c)
  (hW : WinOut P J N₁ c cw) (hR : ResetRel cw cs)
include E L hW hR

/-- **The chord of `S₂` of a non-stop chord at the first cut beyond the key is tried** in the
iteration: it touches a region of the label set or a gap region (`regO`), or contains a stop chord
at the cut, the stop `sP` or `sP + 1` (`parO`). -/
theorem stp_query_tried
    (ho : P.keyOff J c < o)
    (hgap : ∀ e ∈ J.F₂plus (N₂.F J.right.model P.sheared), ∀ q s,
      J.whole.model.W.SideAttach e q s → ¬ (P.keyOff J c < J.oW (q + s) ∧ J.oW (q + s) < o))
 (hoK : J.oW (pK + tK) = o)
    (hch : ch ∈ N₂.F J.right.model P.sheared)
    (hsrc : (∃ V ∈ J.right.model.regions (N₂.F J.right.model P.sheared),
        (V ∈ curLab P J N₂ c ∨ J.GapLab (N₂.F J.right.model P.sheared) V) ∧
          Chazelle.Chain.TouchesIn J.right.model.D ch V) ∨
      (∃ s ∈ J.F₂plus (N₂.F J.right.model P.sheared),
        J.whole.model.W.SideAttach s pK tK ∧
          StopChord2 J (N₂.F J.right.model P.sheared) s ∧ s ⊆ ch)) :
    ∃ k, k < N₂.nChords ∧ (N₂.chord k).toSet J.right.model P.sheared = ch ∧
      ∀ s, s ≤ 1 → 2 * k + s ∈ iterO N₂ cs := by
  obtain ⟨hkp, hmem, -⟩ := stp_pre_frame hW hR
  have ekN : cs.nreg kN = c.nreg kN := by grind
  have ekL : ∀ u, u < 4 → cs.nreg (kL + u) = c.nreg (kL + u) := fun u hu => by
    have := auto hkp (2403 + u)
    rwa [show sw (2403 + u) = kL + u by unfold kL sw; omega] at this
  have egN : cs.nreg gN = c.nreg gN := by grind
  have egR : ∀ u, u < 2 → cs.nreg (gR + u) = c.nreg (gR + u) := fun u hu => by
    have := auto hkp (2441 + u)
    rwa [show sw (2441 + u) = gR + u by unfold gR sw; omega] at this
  rcases hsrc with ⟨V, -, hVΛ, hT⟩ | ⟨s₀, hs₀, hsA, hss, hsub⟩
  · obtain ⟨k, hk, hci⟩ := Restore.mem_F_iff hch
    refine ⟨k, hk, hci.symm, fun s hs => ?_⟩
    have hreg : ∀ l, l < N₂.nRegions → regOf J.right.model P.sheared N₂ l = V →
        2 * k + s ∈ regO N₂ l := by
      intro l hl hlV
      refine ⟨k, ((((regOf_spec E.hNF₂).2.2.2.1) l hl).1 k).2 ⟨hk, ?_⟩, s, hs, rfl⟩
      rwa [← hci, hlV]
    rcases hVΛ with ⟨l, hl, hlV⟩ | hg
    · obtain_u
    · obtain_u_3
      exact hreg _ (L.gapR u hu) hlV
  · -- the parent of a stop at the cut
    obtain ⟨rs, ax, hD, i, hi, -, -, hset, hic, hio⟩ := stp_stop_at L hs₀ hss hsA (by linarith [L.keyL])
    have hnear := stp_stop_near L ho hgap hic (hio.trans hoK)
    obtain ⟨-, hax, -, hrecA, -, -, hauxOK, -⟩ := hD
    have hiA := hax ▸ hi
    have hok := hauxOK i hi
    rw [auto List.getD_eq_getElem, hset, auto List.getD_eq_getElem] at hok
    obtain ⟨-, -, -, -, -, -, hparle, hpar, -⟩ := hok
    obtain ⟨hpar0, hpch⟩ := hpar ch hch hsub
    obtain ⟨-, -, -, -, e4⟩ := hrecA i hiA
    rw [auto List.getD_eq_getElem] at e4
    have esP : cs.nreg sP = c.nreg sP := by grind
    have esC : cs.nreg sC = c.nreg sC := by grind
    have hlay5 := L.lay5
    have hpo : parOf cs i = ax[i].2.2.2.2 := by
      grind [parOf]
    refine ⟨ax[i].2.2.2.2 - 1, by omega, hpch, fun s hs => Or.inr ⟨i, by omega,
      by omega, by omega, s, hs, by omega⟩⟩

/-- **A non-stop chord at the first cut beyond the key, not beyond the window end, is accepted**
by the batch of origins (at its far end, from a valid origin). -/
theorem stp_accepted_of_found
    {A : Set (ℕ × ℕ × ℕ)}
    (hBA : BatchA P J N₂ cs
      (ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) (cs.nreg wGK) [])
      (iterO N₂ cs) co A)
 (he : e ∈ J.F₂plus (N₂.F J.right.model P.sheared))
    (hA : J.whole.model.W.SideAttach e p t) (hlt : P.keyOff J c < J.oW (p + t))
    (hgap : ∀ e' ∈ J.F₂plus (N₂.F J.right.model P.sheared), ∀ q s,
      J.whole.model.W.SideAttach e' q s →
        ¬ (P.keyOff J c < J.oW (q + s) ∧ J.oW (q + s) < J.oW (p + t)))
    (hst : ¬ StopChord2 J (N₂.F J.right.model P.sheared) e)
    (hwin : cw.nreg wX = 0 → J.oW (p + t) ≤ P.offK J (cw.nreg wE) (cw.nreg wH)) :
    ∃ k, k < N₂.nChords ∧ ∃ a σ,
      ((σ = 1 ∧ a = Merge.lend ((N₂.chord k).toSet J.right.model P.sheared)) ∨
        (σ = -1 ∧ a = Merge.rend ((N₂.chord k).toSet J.right.model P.sheared))) ∧
      a ∈ J.right.set ∧ a ≠ J.shared ∧ a ≠ J.right.top ∧ J.whole.FreeAt a σ ∧
      e = J.whole.shoot a σ ∧ J.whole.hitParam a σ < J.right.hitParam a σ ∧
      ∃ j, j < 2 * N₂.nChords ∧ j / 2 = k ∧ J.endOrigin P.sheared N₂ j = a ∧ endDir j = σ ∧
        ∃ h, J.whole.model.param P.sheared ⟨p, h⟩ = t ∧ (j, p, h) ∈ A := by
  classical
  set_S₂
  have hP := E.hP
  have hS₂ : J.right.model.ChordFamily P.sheared S₂ := E.hNF₂.1
  have hS₂a : S₂ ⊆ J.right.augChords := hS₂.2.1
  have hF := F₂plus_chordFamily E
  have hLst : (Lst J) < J.oW (p + t) := lt_of_le_of_lt L.keyL hlt
  obtain ⟨ch, hch, a, σ, ha, haR, hav, hat, hfree, rfl, hsrc⟩ :=
    auto nonstop_found hP hS₂ hF L.keyL L.inv hA.1 hA.2.1 hA.2.2.1
  obtain ⟨k, hk, hkch, htried⟩ := stp_query_tried E L hW hR hlt hgap rfl hch hsrc
  have_hσ_2
  have hlt' := auto whole_lt_right
  have hpt := attach_far hP hσ haR hav hfree hA hLst.le
  have hnv : J.whole.model.W.sidePt p t ≠ J.shared := by
    intro h
    obtain ⟨σ'⟩ := chord_eq_shoot_of_end J.whole (F₂plus_subset J hS₂a he) (h ▸ hA.2.2.2.1) fun hd =>
        J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset J.shared_mem_left)
    exact hst (Or.inl (auto Or.inl))
  have ha₁ : a.2 ≤ J.left.top.2 := by
    rcases SweepStop.hit_cases (right_hit_end (hS₂a hch) ha).2.1 hσ with h | h
    all_goals grind
  obtain ⟨-, -, d, hMV, hmE, hArr⟩ := auto cand_prep
  rw [← hkch] at ha
  -- the endpoint query
  obtain ⟨j, hj, hjk⟩ : ∃ j, j < 2 * N₂.nChords ∧ j / 2 = k ∧
      (∃ s, s ≤ 1 ∧ j = 2 * k + s) ∧ J.endOrigin P.sheared N₂ j = a ∧ endDir j = σ := by
    unfold Merge.Junction.endOrigin endDir
    rcases_ha
    · refine ⟨2 * k, by omega, by omega, by grind, ?_, ?_⟩
      · rwd [ite_eq_left, show 2 * k / 2 = k by omega]
      grind
    · refine ⟨2 * k + 1, by omega, by omega, by grind, ?_, ?_⟩
      · rwd [ite_eq_right, show (2 * k + 1) / 2 = k by omega]
      grind
  have hjO' : j ∈ iterO N₂ cs := by
    grind
  -- the hit is on the gathered arcs
  obtain ⟨-, -, eGB, eGK⟩ := stp_pre_frame hW hR
  obtain ⟨rs₁, -, -, hgk, -, -, -, -, -, hcov, -⟩ := hW
  have hoffd : (Lst J) + ψ J d + t = J.oW (p + t) := by
    rw [oW_def, off_key' stp_gW_lt hA.1 hA.2.1 hA.2.2.1, ← hmE]
    unfold mEdge
    rw [dOf_add_mod stp_gW_lt (Lst_ψ_lt hP hMV.1)]
    grind
  have hlo : rayPt a σ (J.whole.hitParam a σ) ∈
      ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) (cs.nreg wGK) [] := by
    have hin := auto hcov d t hMV hA.2.1 hA.2.2.1 (by rwa [hoffd])
    rw [hArr.2.2.2.1, ← hgk] at hin
    rw [hR.1, eGB, eGK]
    omega
  obtain ⟨h⟩ := auto hBA.comp j hjO' hj ⟨by grind, by grind,
    by grind⟩ p t
  grind [NF.chord, NF.nChords]
