module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStepL8

/-!
# The sweep (WP-D), stage 3: the endpoint table at the next key (Task L1)

**`SCtx.tab'`**: the table up to the next key.  A slot is the one of the key, or holds an accepted
triple; a valid query whose chord ends beyond the key and not beyond the next key ends at the next
key (no cut in between), so its chord is a non-stop chord at the next key, accepted by the batch.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

namespace SCtx

variable {j p : ℕ}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}
  {c cw cs co c' : Config} {A : Set (ℕ × ℕ × ℕ)} {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  (S : SCtx sh Bs F X Ok P W c₀ J N₁ N₂ c cw cs co c' A rs ax)
include S

/-- **A valid query ending beyond the key, not beyond the next key, is accepted.** -/
theorem comp_new (hj : j < 2 * N₂.nChords) (hv : ValidJ J P.sheared N₂ j)
    (hlt' : J.whole.hitParam (J.endOrigin P.sheared N₂ j) (endDir j) <
      J.right.hitParam (J.endOrigin P.sheared N₂ j) (endDir j)) {t : ℝ}
    (hA : J.whole.model.W.SideAttach
      (J.whole.shoot (J.endOrigin P.sheared N₂ j) (endDir j)) p t)
    (h1 : P.keyOff J c < J.oW (p + t)) (h2 : J.oW (p + t) ≤ P.keyOff J c') :
    ∃ t' ∈ A, t'.1 = j := by
  have hP := S.E.hP
  have hS₂a : N₂.F J.right.model P.sheared ⊆ J.right.augChords := S.E.hNF₂.1.2.1
  obtain_hc
  obtain ⟨haR, hav, hat⟩ := hv
  obtain ⟨-, hfree, -⟩ := auto origin_hit hP (hS₂a hc)
  have he := auto shoot_end_mem
  obtain ⟨e1, e2⟩ := S.posEq hA.1 hA.2.1 hA.2.2.1 (by
      rcases h2.lt_or_eq with h | h
      · exact auto absurd _ (S.gapK _ he p t hA)
      omega)
  rw [e1, e2] at hA
  obtain ⟨t', ht', -, hte, -⟩ := S.nonstop_acc he hA (origin_not_stop hP hS₂a (hS₂a hc) ha haR hav hat hlt')
  refine ⟨t', ht', ?_⟩
  obtain ⟨-, hj', -, -, -, -, -, -, hl'⟩ := S.hBA.acc t' ht'
  obtain ⟨haR', hav', hat'⟩ := S.hval t' ht'
  exact auto (originTask J P.sheared N₂ hP S.E.hNF₂ (F₂plus_chordFamily S.E)).2 t'.1 j

/-- **The table up to the next key.** -/
theorem tab' : TabInv P J N₂ c' (P.keyOff J c') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmK⟩ :=
    S.hI.2.2.2.2.2.2.2 (stp_key_some S.hI S.hd)
  obtain ⟨hW, -, hR, -⟩ := S.hI
  obtain ⟨hkp, hmemS, -⟩ := stp_pre_frame hW hR
  have elB : co.nreg lB = c.nreg lB := auto stp_co_keep S.hI
  have hAl := (stp_alloc_mono S.hI).1
  have l1 := S.L.lay1
  have l2 := S.L.lay2
  have l4 := S.L.lay4
  have hTc : sameBelow (c.nreg cTB + 6 * N₂.nChords) c'.nmem co.nmem := by grind
  have hTs : sameBelow (c.nreg cTB + 6 * N₂.nChords) cs.nmem c.nmem := by grind
  intro j hj
  rw [show c'.nreg cTB = c.nreg cTB from auto stp_iter_keep S.hI]
  obtain ⟨o0⟩ := S.L.tab j hj
  have hslot := S.hBA.slot j hj
  rw [show cs.nreg cTB = c.nreg cTB by grind] at hslot
  rw [show c'.nmem (c.nreg cTB + 3 * j) = co.nmem (c.nreg cTB + 3 * j) by grind, show c'.nmem (c.nreg cTB + 3 * j + 1) = co.nmem (c.nreg cTB + 3 * j + 1) by grind, show c'.nmem (c.nreg cTB + 3 * j + 2) = co.nmem (c.nreg cTB + 3 * j + 2) by grind]
  -- a flag of the key stays
  have hkeep : c.nmem (c.nreg cTB + 3 * j) = 1 → co.nmem (c.nreg cTB + 3 * j) = 1 := by
    grind
  refine ⟨?_, ?_, fun hv hlt' p t hA hpt hL hle => ?_⟩
  · grind
  · intro hf
    rcases hslot with ⟨s0, s1, s2⟩ | ⟨e, h', hmA, f0, f1, f2⟩
    · rwd [s0, hTs] at hf
      grind
    · rw [f1, f2]
      exact (S.hBA.acc _ hmA).2.2
  · by_cases hc : J.oW (p + t) ≤ P.keyOff J c
    · grind
    · obtain ⟨t', ht', rfl⟩ := S.comp_new hj hv hlt' hA (not_le.1 hc) hle
      have := S.hBA.flag t' ht'
      grind
