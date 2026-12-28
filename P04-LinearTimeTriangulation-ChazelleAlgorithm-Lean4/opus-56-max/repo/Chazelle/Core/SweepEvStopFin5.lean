module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopFin4
public import Chazelle.Core.SweepEvStopFinS0
public import Chazelle.Core.SweepEvStopLabFinal
public import Chazelle.Core.SweepEvStepL0
public import Chazelle.Core.SweepEvLabM
public import Chazelle.Core.SweepMachine9

/-!
# The sweep (WP-D), stage 2, the finish of a stop origin: the side labels (mathematics)

The side labels of an anchored stop chord (not a pocket, with an attachment on the `C₁` part) from
`LabTask`: the regions above and below its parent (`slf_lab_par`), else the regions faced at the
counterpart of its stretch attachment (`slf_lab_str`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs Sweep SweepStop

@[expose] public section

variable {p kind k b i d la lb : ℕ} {t : ℝ}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

theorem slf_labSet2 (J : Merge.Junction) (Q : Polygon) (N : NF) (l₀ l₁ l₂ l₃ : ℕ) :
    labSet J Q N 2 l₀ l₁ l₂ l₃ =
      {regOf J.right.model Q N l₀, regOf J.right.model Q N l₁} := by
  grind [labSet]

/-- A stretch attachment: its offset `d`. -/
theorem slf_stretch (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N₂)
    (hp : p < J.whole.model.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1) (h0 : 0 < J.oW (p + t))
    (hL : J.oW (p + t) < Lst J) :
    ∃ d, d < Lst J ∧ (t = 0 → d ≠ 0) ∧ p = (gW J + d) % J.whole.model.W.n :=
  stretch_decomp J hP hN.1.2.1 hN.1.1 hp ht0 ht1 h0 (by exact_mod_cast hL)

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hD : OrgD P J N₂ kind k b)
  (hA : J.whole.model.W.SideAttach (J.stopSet P.sheared N₂ kind k b) p t)
include E hD hA

/-- **The side labels below and above the parent.** -/
theorem slf_lab_par
    (h0 : 0 < J.oW (p + t)) (hL : J.oW (p + t) < Lst J)
    (hnp : ∀ q s, J.whole.model.W.SideAttach (J.stopSet P.sheared N₂ kind k b)
      q s → J.oW (q + s) ≠ 0)
    (hC1 : ∃ q s, J.whole.model.W.SideAttach (J.stopSet P.sheared N₂ kind k b)
      q s ∧ (Lst J) ≤ J.oW (q + s))
 (hi : i < N₂.nChords)
    (hsub : J.stopSet P.sheared N₂ kind k b ⊆ (N₂.chord i).toSet J.right.model P.sheared) :
    EvSideLab J (N₂.F J.right.model P.sheared)
      (labSet J P.sheared N₂ 2 (N₂.chord i).up (N₂.chord i).dn 0 0)
      (J.stopSet P.sheared N₂ kind k b) := by
  have hN := E.hNF₂
  obtain ⟨d, hd, htd, hpd⟩ := slf_stretch E.hP hN hA.1 hA.2.1 hA.2.2.1 h0 hL
  obtain ⟨hm, hst⟩ := stop_mem E.hP hN hD.ok hD.free
  obtain ⟨hreg, -⟩ := regOf_spec hN
  obtain ⟨hu, hdn, -⟩ := (regOf_spec hN).2.1 i hi
  obtain ⟨s1, s2⟩ := sideOf_rec hN hi
  rw [slf_labSet2]
  exact ((auto labTask J P.sheared _ _ E.hP hN.1 (F₂plus_chordFamily E) hm hst hnp hC1 d t hd
      hA.2.1 hA.2.2.1).1) _ (chord_mem hi) hsub _ (hreg.1 _ hu) _ (hreg.1 _ hdn) s1 s2

/-- **The side labels faced at the counterpart of the stretch attachment.** -/
theorem slf_lab_str
    (hnp : ∀ q s, J.whole.model.W.SideAttach (J.stopSet P.sheared N₂ kind k b)
      q s → J.oW (q + s) ≠ 0)
    (hC1 : ∃ q s, J.whole.model.W.SideAttach (J.stopSet P.sheared N₂ kind k b)
      q s ∧ (Lst J) ≤ J.oW (q + s))
    (hnopar : ∀ cc ∈ N₂.F J.right.model P.sheared, ¬ J.stopSet P.sheared N₂ kind k b ⊆ cc)
 (hd : d < Lst J) (htd : t = 0 → d ≠ 0) (hpd : p = (gW J + d) % J.whole.model.W.n)
 (hla : la < N₂.nRegions) (hlb : lb < N₂.nRegions)
    (hAf : AfterFaces J.right.model (cpA J d) t (regOf J.right.model P.sheared N₂ la))
    (hB1 : 0 < t → BeforeFaces J.right.model (cpA J d) t
      (regOf J.right.model P.sheared N₂ lb))
    (hB0 : t = 0 → BeforeFaces J.right.model (cpB J d) 0
      (regOf J.right.model P.sheared N₂ lb)) :
    EvSideLab J (N₂.F J.right.model P.sheared) (labSet J P.sheared N₂ 2 la lb 0 0)
      (J.stopSet P.sheared N₂ kind k b) := by
  obtain ⟨hm, hst⟩ := stop_mem E.hP E.hNF₂ hD.ok hD.free
  obtain ⟨hreg, -⟩ := regOf_spec E.hNF₂
  rw [slf_labSet2]
  exact ((auto labTask J P.sheared _ _ E.hP E.hNF₂.1 (F₂plus_chordFamily E) hm hst hnp hC1 d t hd
      hA.2.1 hA.2.2.1).2) hnopar _ (hreg.1 _ hla) _ (hreg.1 _ hlb) hAf hB1 hB0
