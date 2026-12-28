module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvLoopStartQ

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0)

**`loopStartTask : LoopStartTask`**: the program `start` (`SweepEvLoopStartP`), cost
`200000 (TLR + 1)`.  The invariant `LoopInv` at the start key `(cGL, 0)` (offset `Lst`): the stops
of stage 2 (sorted, at most two per offset: `stops_sorted`, `stops_two`), the layout (`PrepOut`,
`StopOut`), the label set (`evInv_start`), the gap regions (`stGap`), the stop pointer past the
stops at the start key (`ptr_char`), the first log record (`LogPre` of one record, `LabIn` by
`labIn_of_evInv`), the measure (`countTask`), the empty table (`PrepOut`).
-/

namespace Chazelle.Core.SweepEv

open Set Programs SweepIo SweepRam Sweep

@[expose] public section

variable {P : Polygon} {J : Merge.Junction} {N₂ : NF} {c c' : Config}
  {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {i v : ℕ}

theorem stopData_transport'
    (h : StopData P J N₂ c rs ax)
    (hsC : c'.nreg sC = c.nreg sC) (hsB : c'.nreg sB = c.nreg sB) (haB : c'.nreg aB = c.nreg aB)
    (hm : ∀ a, ((c.nreg sB ≤ a ∧ a < c.nreg sB + 5 * c.nreg sC) ∨
      (c.nreg aB ≤ a ∧ a < c.nreg aB + 5 * c.nreg sC)) → c'.nmem a = c.nmem a) :
    StopData P J N₂ c' rs ax := by
  obtain_hl_2
  · rwd [hsB, hm, hm, hm,
      hm, hm]
    exact hSR i hi
  · rwd [haB, hm, hm, hm,
      hm, hm]
    exact hAR i hi

theorem stopOff_eq
    (hSR : StopRecsAt c.nmem (c.nreg sB) rs)
    (hi : i < rs.length) : stopOff P J c i = P.soff J rs[i] := by
  obtain ⟨h1, h2, -⟩ := hSR i hi
  rw [auto List.getD_eq_getElem] at h1 h2
  unfold stopOff stopE stopH Polygon.offK Polygon.soff Merge.Junction.oW
  rw [h1, h2]
  rfl

section
variable (h : v ∈ c.lblOf kN kL)
include h

theorem lblOf_mem :
    ∃ t, t < min (c.nreg kN) 4 ∧ v = c.nreg (kL + t) := by
  unfold Config.lblOf at h
  grind

theorem mem_curLab : regOf J.right.model P.sheared N₂ v ∈ curLab P J N₂ c := by
  obtain ⟨t, ht, rfl⟩ := lblOf_mem h
  refine ⟨c.nreg (kL + t), ?_, rfl⟩
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  all_goals grind

end

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **Task L0: the start of the event loop.** -/
theorem loopStartTask : LoopStartTask := by
  refine ⟨start, fun _ => 200000, ?_⟩
  intro sh Bs F X Ok P W c₀ c₁ c J N₁ N₂ E hPrep hStop hI hroom
  obtain ⟨rs, ax, hl, hlax, hSR, hAR, hst, hw, haux, hlen, hsB1, hsB2, haB1, haB2, hm1, hfr1⟩ :=
    hStop
  obtain ⟨hflag, hlay1, -, hlay2, -⟩ := hPrep
  have hSD : StopData P J N₂ c rs ax := ⟨hl, hlax, hSR, hAR, hst, hw, haux, hlen⟩
  have hP := E.hP
  have hNF := E.hNF₂
  set_S₂
  have hlBc : c.nreg lB = c₁.nreg lB := auto hfr1 _ (not_oracle_sw (by grind)
    (by grind))
  have hTB : c.nreg cTB = c₀.nreg cTB := auto hI.hin
  have hTB₀ := E.hTA
  have hlogB : c.nreg lB + 7 * logCap N₁ N₂ ≤ c₁.nreg ALLOC := by grind [logCap]
  have hcap7 : 7 ≤ 7 * logCap N₁ N₂ := by unfold logCap; omega
  refine (start_irs E hI hSD (by omega) (by omega) (by omega) (by grind)).mono
    (startK_le _) ?_
  rintro c' ⟨kE', kH', dF', lC', sPl, hptr, kN4, lreg, hΛ, hB, gN2, gR', gap, r0, r1, r2, r3, mem,
    fr, hA⟩
  -- registers kept
  have keep : ∀ j, j < 10000 → ¬ StR (sw j) → c'.nreg (sw j) = c.nreg (sw j) := by
    intro j hj h
    exact auto fr (sw j) (not_oracle_sw (by grind) (by grind))
  have nS : ∀ j, (j = 2600 ∨ j = 2601 ∨ j = 2602 ∨ j = 2430 ∨ j = 661) → ¬ StR (sw j) := by
    rintro j (rfl | rfl | rfl | rfl | rfl) <;> unfold StR <;>
      simp [kE, kH, kN, kL, gN, gR, sP, dF, lC, sw]
  have sB' : c'.nreg sB = c.nreg sB := auto keep 2600
  have sC' : c'.nreg sC = c.nreg sC := auto keep 2601
  have aB' : c'.nreg aB = c.nreg aB := auto keep 2602
  have lB' : c'.nreg lB = c.nreg lB := auto keep 2430
  have TB' : c'.nreg cTB = c.nreg cTB := auto keep 661
  -- the stop data
  have hSD' := stopData_transport' hSD sC' sB' aB' fun a ha =>
    auto mem a
  have hSR' := hSD'.2.2.1
  obtain ⟨hpw, hoK, -⟩ := startMathTask P J N₂ hP hNF
  have hkey : P.keyOff J c' = Lst J := by
    unfold Polygon.keyOff
    rw [kE', kH', show P.offK J (pK0 J) 0 = J.oW (((pK0 J : ℕ)) + 0) by rfl]; unfold pK0; omega
  have hge : ∀ i (hi : i < rs.length), (Lst J) ≤ P.soff J rs[i] := fun i hi =>
    (stop_facts hst hi).2.2.2
  -- the label set
  obtain ⟨hRC, -⟩ := regOf_spec hNF
  have hinv : EvInv J S₂ (Lst J) (curLab P J N₂ c') := by
    refine evInv_start hP hNF hlax hst (fun i hi => ?_) (fun i hi hik hia => ?_) fun hall => ?_
    · have := haux i hi
      rw [auto List.getD_eq_getElem, auto List.getD_eq_getElem] at this
      omega
    · rintro _ ⟨l, hl', rfl⟩
      have hx := haux i hi
      rw [auto List.getD_eq_getElem, auto List.getD_eq_getElem] at hx
      have hnl := hx.2.2.1
      exact mem_curLab (hΛ i hi hik (by rw [auto List.getD_eq_getElem]; omega) l (by
          rwd [List.getD_eq_getElem]
          unfold axLabs
          rw [ite_eq_left hia]
          rcases hl' with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩
          · simp [h0]
          · simp [h1]
          all_goals omega))
    · obtain ⟨h1, h2, h3⟩ := hB fun i hi hik => by
        rwd [List.getD_eq_getElem]; exact hall i hi hik
      refine ⟨regOf J.right.model P.sheared N₂ (c'.nreg kL), hRC.1 _ h2, h3, ?_⟩
      ext V
      simp only [curLab, labSet, h1, Set.mem_image, mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      all_goals grind
  have hlabR : ∀ i, i < c'.nreg kN → c'.nreg (kL + i) < N₂.nRegions := fun i hi =>
    lreg _ (List.mem_map.2 ⟨i, auto List.mem_range.2, rfl⟩)
  -- the log record
  set rec := (c'.nreg kE, c'.nreg kH, c'.nreg kN, c'.nreg kL,
    c'.nreg (kL + 1), c'.nreg (kL + 2), c'.nreg (kL + 3)) with hrec
  have hoW : J.oW (((pK0 J : ℕ)) + J.whole.model.param P.sheared ⟨pK0 J, 0⟩) = Lst J := by
    rw [show J.whole.model.param P.sheared ⟨pK0 J, 0⟩ = 0 from rfl]; unfold pK0; omega
  refine ⟨⟨⟨rs, ax, hSD'⟩, fun i i' hii hi' => ?_, fun i hi => ?_, by omega,
    by omega, ?_, ?_, ?_, ?_,
    by grind [pK0], by grind, kN4, hlabR, by grind, gN2, gR', gap,
    by omega, fun i hi => ?_, ⟨[rec], by rw [lC']; rfl,
      ?_, ?_, ?_, rfl⟩, ?_, ?_, dF'⟩, fr, by omega⟩
  · rwd [stopOff_eq, stopOff_eq]
    exact auto stops_sorted
  · rwd [stopOff_eq, stopOff_eq]
    exact auto stops_two
  · omega
  · omega
  · omega
  · omega
  · have hi' : i < rs.length := by omega
    rw [stopOff_eq hSR' hi', hkey, hptr i hi']
    constructor
    all_goals grind
  · -- the record in memory
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    rw [lB']
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, hrec]
    refine ⟨r0, r1, r2, ?_, ?_, ?_, ?_⟩
    · have := auto r3 0; omega
    · have := auto r3 1; omega
    · have := auto r3 2; omega
    · have := auto r3 3; omega
  · -- the word facts
    intro r hr
    grind [pK0]
  · -- the log so far
    rw [show logOf J P.sheared N₂ [rec] = [((pK0 J), J.whole.model.param P.sheared
        ⟨pK0 J, 0⟩, curLab P J N₂ c')] by
        simp only [logOf, List.map_cons, List.map_nil, hrec, kE', kH']
        rfl]
    refine ⟨by simp, ?_, ?_, List.pairwise_singleton _ _, fun i hi => by simp at hi, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨hpw.1, hpw.2.1.1, hpw.2.1.2.1, ?_⟩
      grind
    · intro x hx
      grind
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact labIn_of_evInv hP hNF.1.2.1 hNF.1.1 hpw.1 hpw.2.1.1 hpw.2.1.2.1 (by grind)
  · -- the measure
    rw [lC']
    have := Set.ncard_le_ncard (Set.inter_subset_left (s := keyS P J N₁ N₂)
      (t := Ioi (P.keyOff J c'))) ((countTask P J N₁ N₂ hP E.hNF₁ hNF).1)
    omega
  · -- the table
    intro j hj
    rw [show c'.nmem (c'.nreg cTB + 3 * j) = 0 by
        rwd [TB', hTB, mem, hm1]
        grind]
    grind
