module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStepL6

/-!
# The sweep (WP-D), stage 3: the label set at the next key (Task L1)

**`SCtx.labels`**: the labels of the next key are region indices of `N₂`, and the label set of the
next key satisfies the invariant of the event loop there (`evInv_step`):

* a pocket chord at the key: any label set;
* an anchored chord at the key (`An`, the best candidate at the key or an anchored skipped stop):
  every anchored chord at the key is a skipped stop (labels of its auxiliary record, `AuxOK`) or
  the chord of an accepted triple (labels `up`, `dn` of its chord, `evSideLab_fused`); at most
  two chords at the key, each with at most two labels (`labsOf_card`), so the list of at most four
  labels holds them all (`addLs_all`, `mem_full`);
* otherwise only bracket stops are at the key and the label set is kept.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo Sweep

@[expose] public section

variable {x i : ℕ}

/-- The entries of a label list are register values. -/
theorem stp_lblOf_mem {c : Config} (hx : x ∈ c.lblOf kN kL) :
    ∃ i, i < c.nreg kN ∧ i < 4 ∧ c.nreg (kL + i) = x := by
  unfold Config.lblOf at hx
  grind

namespace SCtx

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}
  {c cw cs co c' : Config} {A : Set (ℕ × ℕ × ℕ)} {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  (S : SCtx sh Bs F X Ok P W c₀ J N₁ N₂ c cw cs co c' A rs ax)
include S

/-- The auxiliary records after the origins. -/
theorem auxRecs_co : AuxRecsAt co.nmem (co.nreg aB) ax := by
  obtain ⟨hlen, hax, -, hrecA, -⟩ := S.hD
  have l1 := S.L.lay1
  have l3 := S.L.lay3
  have l5 := S.L.lay5
  intro i hi
  obtain ⟨a0⟩ := hrecA i hi
  rw [show co.nreg aB = c.nreg aB from auto stp_co_keep S.hI]
  have hm : ∀ x, c.nreg aB ≤ x → x < c.nreg aB + 5 * c.nreg sC → co.nmem x = c.nmem x :=
    fun x h1 h2 => auto stp_co_mem S.L S.hI x
  grind

/-- The label list of the key is kept until the next-key step. -/
theorem lblOf_co : co.lblOf kN kL = c.lblOf kN kL ∧ co.nreg kN = c.nreg kN := by
  have ekN : co.nreg kN = c.nreg kN := auto stp_co_keep S.hI
  refine ⟨?_, ekN⟩
  unfold Config.lblOf
  rw [ekN]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have := auto stp_co_keep S.hI (k := 2403 + i)
  grind

/-- The auxiliary facts of a skipped stop. -/
theorem skip_aux (h1 : c.nreg sP ≤ i) (h2 : i < c'.nreg sP) :
    ∃ hi, ∃ hia,
      co.nmem (co.nreg aB + 5 * i) = ax[i].1 ∧
      AuxOK P J N₂ (J.stopSet P.sheared N₂ rs[i].2.2.1 rs[i].2.2.2.1 rs[i].2.2.2.2) ax[i] := by
  obtain ⟨hi, -⟩ := S.skip_at h1 h2
  have hax := S.hD.2.1
  obtain ⟨a0, -⟩ := auto S.auxRecs_co i
  have hok := S.hD.2.2.2.2.2.2.1 i hi
  grind

set_option hygiene false

local macro "obtain_i_7" : tactic => `(tactic| (
    obtain ⟨i, hi, h1, h2, hse⟩ := auto S.stop_idx
    obtain ⟨hi', hia, hfl, hok⟩ := S.skip_aux h1 h2))

/-- **The labels at the next key.** -/
theorem labels :
    (∀ i, i < c'.nreg kN → c'.nreg (kL + i) < N₂.nRegions) ∧
    EvInv J (N₂.F J.right.model P.sheared) (P.keyOff J c') (curLab P J N₂ c') := by
  classical
  have hF := F₂plus_chordFamily S.E
  obtain ⟨hlt, hpw, -⟩ := stp_next_key S.E S.L S.hI S.hd
  obtain ⟨esP, -⟩ := iter_stops S.L S.hI
  obtain ⟨-, -, -, -, -, -, -, -, -, hkN4, hlab1, hlab2, -⟩ := S.hI.2.2.2.2.2.2.2 (stp_key_some S.hI S.hd)
  obtain ⟨hLco, ekN⟩ := S.lblOf_co
  set pK := c'.nreg kE with hpK
  set tK := J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩ with htK
  -- the label universe at the key
  obtain ⟨e₁, e₂, h12⟩ := stp_two_chords (FactsChain.walkAx J.whole S.E.hP) hF.2.1 pK tK
  obtain ⟨hf₁, hc₁⟩ := S.labsOf_card e₁
  obtain ⟨hf₂, hc₂⟩ := S.labsOf_card e₂
  set U := hf₁.toFinset ∪ hf₂.toFinset with hU
  have hUc : U.card ≤ 4 := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [← ncard_eq_toFinset_card _ hf₁, ← ncard_eq_toFinset_card _ hf₂]
    omega
  have inU : ∀ e ∈ J.F₂plus (N₂.F J.right.model P.sheared),
      J.whole.model.W.SideAttach e pK tK → ∀ x, x ∈ labsOf P J N₂ c co c' A rs e →
      x ∈ U := by
    intro e he heK x hx
    rcases h12 e he heK with rfl | rfl
    · exact Finset.mem_union_left _ (hf₁.mem_toFinset.2 hx)
    · exact Finset.mem_union_right _ (hf₂.mem_toFinset.2 hx)
  -- the best list and the stop labels
  set Bst := co.nreg bF = 1 ∧
    P.offK J (co.nreg bE) (co.nreg bH) = P.offK J (c'.nreg kE) (c'.nreg kH) with hBst
  set L0 := if Bst then co.lblOf bN bL else [] with hL0
  set vs := (List.range' (co.nreg sP) (c'.nreg sP - co.nreg sP)).flatMap
    (stopLabs co.nmem (co.nreg aB)) with hvs
  have mem_vs : ∀ x, x ∈ vs ↔ ∃ i, c.nreg sP ≤ i ∧ i < c'.nreg sP ∧
      x ∈ stopLabs co.nmem (co.nreg aB) i := by
    grind
  have hL0src : ∀ x ∈ L0, ∃ t ∈ A, offT P J t = P.keyOff J c' ∧ (x = upOf N₂ t.1 ∨ x = dnOf N₂ t.1) := by
    intro x hx
    rw [hL0] at hx
    split_ifs at hx with hb
    · obtain ⟨t⟩ := S.hBA.lSrc hb.1 x hx
      grind [Polygon.keyOff]
    grind
  have hL0U : ∀ x ∈ L0, x ∈ U := by
    intro x hx
    obtain ⟨t, ht, hto, hx'⟩ := hL0src x hx
    obtain ⟨hmF, hat, -⟩ := S.triple_at ht hto
    exact inU _ hmF hat x (auto Or.inl)
  obtain ⟨-, -, -, hinL0, hinvs⟩ := stp_addLs_all hUc vs L0 (by
      rw [hL0]; split_ifs with hb
      · exact S.hBA.lNd hb.1
      grind) (by grind [Config.lblOf]) hL0U (by
      intro x hx
      obtain ⟨i, h1, h2, hx'⟩ := (mem_vs x).1 hx
      obtain ⟨hi, hmF, -, hat, -⟩ := S.skip_at h1 h2
      exact inU _ hmF hat x (auto Or.inr))
  -- the label set of the next key
  have hΛ' := stp_curLab_eq (P := P) (J := J) (N₂ := N₂) hkN4
  have hvs_lt : ∀ x ∈ vs, x < N₂.nRegions := by
    intro x hx
    obtain ⟨i, h1, h2, hx'⟩ := (mem_vs x).1 hx
    obtain ⟨hi, hia, -, hok⟩ := S.skip_aux h1 h2
    obtain ⟨-, -, -, hb0, hb1, -⟩ := hok
    rcases ((stp_mem_stopLabs S.auxRecs_co hia).1 hx').2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
    all_goals omega
  have hL0_lt : ∀ x ∈ L0, x < N₂.nRegions := by
    intro x hx
    obtain ⟨t, ht, -, hx'⟩ := hL0src x hx
    have hj := (S.hBA.acc t ht).2.1
    obtain ⟨hu, hd', -⟩ := auto ((regOf_spec S.E.hNF₂).2.1) (t.1 / 2)
    rcases hx' with rfl | rfl
    · exact hu
    · exact hd'
  -- the rule of the labels
  set An := Bst ∨ ∃ i, co.nreg sP ≤ i ∧ i < c'.nreg sP ∧ co.nmem (co.nreg aB + 5 * i) = 1
    with hAnd
  refine ⟨fun i hi => ?_, ?_⟩
  · -- the labels are region indices
    have hmem := stp_mem_lblOf hi hkN4
    by_cases hAn : An
    · rw [hlab1 hAn] at hmem
      rcases stp_addLs_sub vs L0 hmem with h | h
      all_goals grind
    · obtain ⟨h1, -⟩ := hlab2 hAn
      rw [h1, hLco] at hmem
      obtain ⟨i', hi', -, hx⟩ := stp_lblOf_mem hmem
      rw [← hx]
      exact S.L.labR i' hi'
  · refine evInv_step S.E.hP S.E.hNF₂.1 hF S.L.inv hpw.1 hpw.2.1.1 hpw.2.1.2.1 (le_trans S.L.keyL hlt.le) hlt.le S.gapK ?_
    by_cases hpock : ∃ e ∈ J.F₂plus (N₂.F J.right.model P.sheared),
        J.whole.model.W.SideAttach e pK tK ∧
        ∃ q s, J.whole.model.W.SideAttach e q s ∧ J.oW (q + s) = 0
    · grind
    push Not at hpock
    by_cases hAn : An
    · right; left
      refine ⟨?_, fun e he heK hnb => ?_⟩
      · -- an anchored chord at the key
        rcases hAn with ⟨hbF, hbo⟩ | ⟨i, h1, h2, hfl⟩
        · obtain ⟨⟨j, hj⟩, -⟩ := S.hBA.bAcc hbF
          obtain ⟨hmF, hat, -, hnb'⟩ := S.triple_at hj hbo
          grind
        · rw [esP] at h1
          obtain ⟨hi, hmF, -, hat, -⟩ := S.skip_at h1 h2
          obtain ⟨hi', hia, hfl', hok⟩ := S.skip_aux h1 h2
          exact ⟨_, hmF, hat, hok.2.1.1 (hfl'.symm.trans hfl)⟩
      · -- every anchored chord at the key has its labels
        by_cases hst : StopChord2 J (N₂.F J.right.model P.sheared) e
        · obtain_i_7
          obtain ⟨-, hiff, hnl, -, -, hlab, -⟩ := hok
          rw [hse] at hiff hlab
          refine evSideLab_mono ?_ (hlab (hiff.2 hnb) (hpock e he heK))
          rintro _ ⟨l, hl, rfl⟩
          apply (show ∀ l, l ∈ c'.lblOf kN kL →
      regOf J.right.model P.sheared N₂ l ∈ curLab P J N₂ c' by grind)
          rw [hlab1 hAn]
          apply hinvs
          rw [mem_vs]
          refine ⟨i, h1, h2, (stp_mem_stopLabs S.auxRecs_co hia).2 ⟨hiff.2 hnb, ?_⟩⟩
          rcases hl with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact auto absurd h.1
          · exact auto absurd h.1
        · obtain ⟨t, ht, hto, hte, hbF, hbo⟩ := auto S.nonstop_acc
          obtain ⟨-, hj, hfree, -⟩ := S.hBA.acc t ht
          obtain ⟨haR, hav, hat⟩ := S.hval t ht
          obtain ⟨-, ha⟩ := query_chord hj
          have hlab := evSideLab_fused S.E.hP S.E.hNF₂ hF (by omega) ha haR hav hat
            hfree
          rw [hte] at hlab
          have hB : Bst := ⟨hbF, hbo⟩
          have hinL : ∀ x, (x = upOf N₂ t.1 ∨ x = dnOf N₂ t.1) → x ∈ L0 := by
            intro x hx
            have hxU := inU _ he heK x (auto Or.inl)
            obtain ⟨c1, c2⟩ := S.hBA.lCov hbF t ht (hto.trans hbo.symm)
            rw [show L0 = co.lblOf bN bL by grind]
            rcases hx with rfl | rfl
            · rcases c1 with h | h
              · omega
              · exact auto stp_mem_full (S.hBA.lNd hbF) h _ hUc hxU
            · rcases c2 with h | h
              · omega
              · exact auto stp_mem_full (S.hBA.lNd hbF) h _ hUc hxU
          refine evSideLab_mono ?_ hlab
          rintro _ ⟨l, hl, rfl⟩
          grind [upOf, dnOf]
    · right; right
      refine ⟨fun e he heK => ?_, ?_⟩
      · by_contra hnb
        by_cases hst : StopChord2 J (N₂.F J.right.model P.sheared) e
        · obtain_i_7
          rw [hse] at hok
          exact hAn (Or.inr ⟨i, by omega, h2, hfl.trans (hok.2.1.2 hnb)⟩)
        · obtain ⟨t, -, -, -, hbF, hbo⟩ := auto S.nonstop_acc
          exact hAn (Or.inl ⟨hbF, hbo⟩)
      · obtain ⟨h1, h2⟩ := hlab2 hAn
        rw [hΛ', stp_curLab_eq S.L.labN, h1, hLco]
