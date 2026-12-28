module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStepL9

/-!
# The sweep (WP-D), stage 3: Task L1 (one iteration of the event loop)

**`stepTask : StepTask`**: an iteration that does not finish keeps `LoopInv` (stops, layout,
next key and its labels, gap regions, stop pointer, log, measure, table) and lowers the number of
keys left.
-/

namespace Chazelle.Core.SweepEv

open Set SweepIo

@[expose] public section

/-- **Task L1: one iteration that does not finish.** -/
theorem stepTask : StepTask := by
  intro sh Bs F X Ok P W c₀ J N₁ N₂ c cw cs co c' E L hI hd
  obtain ⟨-, -, A, hBA⟩ := hI.2.2.2.1
  obtain ⟨rs, ax, hD⟩ := L.stops
  have S : SCtx sh Bs F X Ok P W c₀ J N₁ N₂ c cw cs co c' A rs ax :=
    ⟨E, L, hI, hd, hBA, hBA.val, hD⟩
  obtain ⟨hlt, hpw, -⟩ := auto stp_next_key
  obtain ⟨hmlt, hmeas, -⟩ := auto stp_meas_step
  obtain ⟨hstops, hso⟩ := auto stp_stops_c'
  obtain ⟨esB, eaB, esC, -⟩ := auto stp_arrays_c'
  obtain ⟨-, hptr, hptrL, -⟩ := auto stp_ptr_c'
  obtain ⟨hlabR, hinv⟩ := S.labels
  obtain ⟨-, -, -, -, -, -, -, -, -, hkN4, -⟩ := hI.2.2.2.2.2.2.2 (stp_key_some hI hd)
  have eTB : c'.nreg cTB = c.nreg cTB := auto stp_iter_keep
  have elB : c'.nreg lB = c.nreg lB := auto stp_iter_keep
  have egN : c'.nreg gN = c.nreg gN := auto stp_iter_keep
  have egR : ∀ u, u < 2 → c'.nreg (gR + u) = c.nreg (gR + u) := fun u hu => by
    have := auto stp_iter_keep hI (k := 2441 + u)
    grind
  have hAl := stp_alloc_mono hI
  have hgN := L.gapN
  refine ⟨{
    stops := hstops
    sorted := fun i i' hii hi' => by
      rw [esC] at hi'
      rw [(auto hso i).2.2, (hso i' hi').2.2]
      exact L.sorted i i' hii hi'
    two := fun i hi => by
      rw [esC] at hi
      rw [(auto hso i).2.2, (hso (i + 2) hi).2.2]
      exact L.two i hi
    tab0 := by rw [eTB]; exact L.tab0
    lay1 := by rw [eTB, elB]; exact L.lay1
    lay2 := by rw [elB, esB]; exact L.lay2
    lay3 := by rw [elB, eaB]; exact L.lay3
    lay4 := by rw [esB, esC]; have := L.lay4; omega
    lay5 := by rw [eaB, esC]; have := L.lay5; omega
    key := hpw
    keyL := le_trans L.keyL hlt.le
    labN := hkN4
    labR := hlabR
    inv := hinv
    gapN := by omega
    gapR := fun i hi => by
      rw [egN] at hi
      rwd [egR]
      exact L.gapR i hi
    gap := fun V hV => by
      obtain ⟨i⟩ := L.gap V hV
      grind
    ptr := hptr
    ptrL := hptrL
    log := S.log'
    meas := hmeas
    tab := S.tab'
    done0 := hd }, hmlt⟩
