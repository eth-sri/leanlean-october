module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLab0L
public import Chazelle.Core.SweepIoS0CandBsMain

/-!
# The sweep RAM (WP-D), answers: the label candidates of a side-0 query (`Lab0Spec`)

`lab0S ls sh`:

1. the binary search in the log (`ls`, `S0C.LSearchSpec`) for the arrival position `(zP, zPh)`
   of the query point: the number `t` of log keys before its key;
2. the list address `gL` and the gap regions (`gapS`): six words, the three regions at each of
   the two copies of the top at the slit of `C₂`;
3. the entries `t - 2, t - 1, t` and the twelve label slots (`slotsOf slotPairs`);
4. the gather of the arcs of the eighteen listed regions of `N₂` (`gather`), and the shot from the
   symbolic point `sO` at them in the model of `C₂`, offered with tag `1` (`symShot`).

**`lab0_of : S0C.LSearchSpec → Lab0Spec`**, **`lab0 : Lab0Spec`**.  Soundness: every candidate is
a hit of the shot (`symShot_irs`).  Completeness: the log entry `i` of the position is `t` or
`t - 1` (`logIdx_cases`), so the labels of `i` and `i - 1` are among the slots (`label_mem`); the
gap labels are among the gap regions (`gap_pos`, `gap_reg`); a ray starting in a listed region
exits on the gathered arcs (`exit_mem_gather`).
-/

namespace Chazelle.Core.SweepIo

namespace Lab0

open Set Machine Machine.Stmt Programs SweepRam WalkEmbed Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## The program -/

variable {Fg K K' j : ℕ}

/-- The log entries `t, t - 1, t - 2`. -/
def eIn : List Instr := [.copyN eR2 S0C.lsI, .subN eR1 eR2 K1, .subN eR0 eR1 K1]

/-- The inputs of the gather: the normal form of `C₂`, eighteen regions. -/
def gIn : List Instr := [.copyN gNF (sw 4), .constN gC 18]

/-- **The label candidates of a side-0 query.** -/
def lab0S (ls sh : Stmt) : Stmt :=
  (block lsIn ;; ls) ;; gapS ;; block eIn ;; slotsOf slotPairs ;;
    block gIn ;; gather (sw 21) ;; symShot sh (sw 31) gBase gK (sw 21) K1

/-- The bound on the gather. -/
def gB (D : ℕ) : ℕ := 11 + 18 * (regK (D + 1) + 2)

/-- The total budget. -/
def lab0Kt (κL T Fg D : ℕ) : ℕ :=
  (2 + κL * (T + 1)) + (gapK T + (3 + (slotK * 12 + (2 + (gB D + symShotK Fg (18 * (D + 1)))))))

attribute [grind =] gB lab0Kt

theorem lab0_cost (κL T Fg D : ℕ) :
    lab0Kt κL T Fg D ≤ (κL + 20000000) * (D + 2) * (Fg + T + 1) := by
  unfold lab0Kt gapK lh1K slotK gB regK arcK symShotK ShotList.shotCost offerK
  grind

theorem symShotK_mono (h : K ≤ K') : symShotK Fg K ≤ symShotK Fg K' := by
  unfold symShotK ShotList.shotCost
  have := Nat.mul_le_mul_right (16 * Fg + 500000) (Nat.add_le_add_right h 1)
  omega

section Run

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

set_option hygiene false

local macro "simp_eIn" : tactic => `(tactic| (
    simp only [eIn, regB, regI, upd, eR0, eR1, eR2, S0C.lsI, K1, sw]
    grind))

section
variable (m f : ℕ → ℕ)

theorem eIn_val (hk : f K1 = 1) :
    regB m eIn f eR2 = f S0C.lsI ∧ regB m eIn f eR1 = f S0C.lsI - 1 ∧
    regB m eIn f eR0 = f S0C.lsI - 1 - 1 ∧
    ∀ q, q ≠ eR0 → q ≠ eR1 → q ≠ eR2 → regB m eIn f q = f q := by
  refine ⟨?_, ?_, ?_, fun q h0 h1 h2 => regB_other _ _ _ fun i hi => ?_⟩
  · simp_eIn
  · simp_eIn
  · simp_eIn
  grind [eIn, dstI]

theorem gIn_val :
    regB m gIn f gNF = f (sw 4) ∧ regB m gIn f gC = 18 ∧
    ∀ q, q ≠ gNF → q ≠ gC → regB m gIn f q = f q := by
  refine ⟨?_, ?_, fun q h0 h1 => regB_other _ _ _ fun i hi => ?_⟩
  · simp only [gIn, regB, regI, upd, gNF, gC, sw]
    grind
  · simp only [gIn, regB, regI, upd, gNF, gC, sw]
    grind
  grind [gIn, dstI]

end

end Run

/-! ## The contract -/

theorem acc_regs (hj : j ≤ 12) : 240000 ≤ accA + j ∧ accA + j < 250000 ∧
    ¬ (sw 1000 ≤ accA + j ∧ accA + j ≤ sw 1119) ∧ ¬ (sw 4000 ≤ accA + j ∧ accA + j ≤ sw 4037) ∧
    accA + j ≠ ALLOC := by
  grind

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 40000 in
/-- **The label candidates of a side-0 query** from the binary search in the log. -/
theorem lab0_of (hLS : S0C.LSearchSpec) : Lab0Spec := by
  obtain ⟨ls, κL, hls⟩ := lsBody_of hLS
  refine ⟨lab0S ls, fun D => (κL + 20000000) * (D + 2), ?_⟩
  intro sh Bs F X Ok hsh hBs hXl P W c₀ c J H N₁ N₂ E L s z hA hI hz hzs hzt hfree hzPn hpp
    harr hs hsl hseval hbR hacc hroom
  beta_reduce at hroom ⊢
  have hcost := lab0_cost κL (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))
  have hroom' : c.nreg ALLOC + lab0Kt κL (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) ≤ W :=
    by omega
  unfold lab0Kt at hroom'
  have hK := hA.hK
  have hP : J.right.P.Simple := hA.hP
  have hN := hA.hNF₂
  have nO : ∀ q, 240000 ≤ q → q < 250000 → bandOf q ∉ oracleBands := fun q h1 h2 =>
    not_oracle_sw h1 h2
  unfold lab0S
  -- 1. the binary search
  refine (IRS.seq (K₁ := 2 + κL * (c₀.nreg TLR + 1))
    (K₂ := gapK (c₀.nreg TLR) + (3 + (slotK * 12 + (2 + (gB (c₀.nreg (sw 6)) + symShotK (F (c₀.nreg (sw 5))) (18 * (c₀.nreg (sw 6) + 1)))))))
    (auto search_irs) ?_).mono
    (le_trans (le_of_eq rfl) hcost) fun _ h => h
  rintro c₂ hI₂ hA₂ hA₂' ⟨t_le, t_lt, t_ge, fr2, m2⟩
  set t := c₂.nreg S0C.lsI with ht
  set G := c₂.nreg ALLOC with hG
  -- 2. the gap regions
  refine IRS.seq (K₁ := gapK (c₀.nreg TLR)) (K₂ := 3 + (slotK * 12 + (2 + (gB (c₀.nreg (sw 6)) + symShotK (F (c₀.nreg (sw 5))) (18 * (c₀.nreg (sw 6) + 1))))))
    (gap_irs hA hI₂ (by omega)) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨g1, g2, g3, g4, j₁, j₂, hj₁, hj₂, g5⟩
  -- 3. the entries
  refine IRS.seq (K₁ := 3) (K₂ := slotK * 12 + (2 + (gB (c₀.nreg (sw 6)) + symShotK (F (c₀.nreg (sw 5))) (18 * (c₀.nreg (sw 6) + 1)))))
    ((IRS.block eIn hI₃ ⟨iscr_sw (by decide) (by decide), iscr_sw (by decide) (by decide),
      iscr_sw (by decide) (by decide), trivial⟩).mono (by simp [eIn]) fun _ h => h) ?_
  rintro c₄ hI₄ hA₄ hA₄' rfl
  obtain ⟨e2v, e1v, e0v, eo⟩ := eIn_val c₃.nmem c₃.nreg (hK.fix hI₃).2.1
  set c₄ : Config := { c₃ with nreg := regB c₃.nmem eIn c₃.nreg } with hc₄
  have tl3 : c₃.nreg S0C.lsI = t :=
    auto g4 _ (nO _ (by decide) (by decide))
  have eA4 : c₄.nreg ALLOC = G + 6 := by
    show regB _ _ _ _ = _; rw [auto eo, g2]
  have egL4 : c₄.nreg gL = G := by
    show regB _ _ _ _ = _; rw [auto eo, g1]
  have em4 : c₄.nmem = c₃.nmem := rfl
  -- 4. the slots
  have hK₄ := hK.fix hI₄
  have f300 : ∀ c', IInv W c₀ c' → c'.nreg (sw 300) = rd c₀ bSweep 300 := fun c' h =>
    h.hin _ (by unfold IFix sw; omega)
  have f301 : ∀ c', IInv W c₀ c' → c'.nreg (sw 301) = rd c₀ bSweep 301 := fun c' h =>
    h.hin _ (by unfold IFix sw; omega)
  have hlog := hA.hlog
  have hitems : ∀ p ∈ slotPairs, ¬ SlotW p.1 ∧ ¬ SlotW p.2 ∧ p.1 ≠ ALLOC ∧ p.2 ≠ ALLOC ∧
      c₄.nreg p.2 ≤ 3 := by
    intro p hp
    obtain ⟨h1, h2⟩ := slotPairs_facts p hp
    refine_script_3
    · rcases h1 with h | h | h <;> rw [h] <;> unfold SlotW <;> decide
    · rcases h2 with h | h | h | h <;> rw [h] <;> unfold SlotW <;> decide
    · rcases h1 with h | h | h <;> rw [h] <;> decide
    · rcases h2 with h | h | h | h <;> rw [h] <;> decide
    · rcases h2 with h | h | h | h <;> rw [h]
      · rw [hK₄.1]; omega
      · rw [hK₄.2.1]; omega
      · rw [hK₄.2.2.2.2.2.1]; omega
      · rw [hK₄.2.2.2.2.2.2]
  refine IRS.seq (K₁ := slotK * 12) (K₂ := 2 + (gB (c₀.nreg (sw 6)) + symShotK (F (c₀.nreg (sw 5))) (18 * (c₀.nreg (sw 6) + 1))))
    (auto slots_irs slotPairs hI₄ hK hitems
      (by rw [f300 _ hI₄, f301 _ hI₄]; have := hI₄.hA; omega) _
      (by rw [eA4]; simp [slotPairs]; omega)) ?_
  rintro c₅ hI₅ hA₅ hA₅' ⟨s1, s2, s3, s4⟩
  simp only [show slotPairs.length = 12 from rfl] at s1 s4
  -- 5. the inputs of the gather
  refine IRS.seq (K₁ := 2) (K₂ := gB (c₀.nreg (sw 6)) + symShotK (F (c₀.nreg (sw 5))) (18 * (c₀.nreg (sw 6) + 1)))
    ((IRS.block gIn hI₅ ⟨iscr_sw (by decide) (by decide),
      ⟨iscr_sw (by decide) (by decide), by omega⟩, trivial⟩).mono
      (by simp [gIn]) fun _ h => h) ?_
  rintro c₆ hI₆ hA₆ hA₆' rfl
  obtain ⟨n6, c6v, go⟩ := gIn_val c₅.nmem c₅.nreg
  set c₆ : Config := { c₅ with nreg := regB c₅.nmem gIn c₅.nreg } with hc₆
  have egL6 : c₆.nreg gL = G := by
    show regB _ _ _ _ = _
    rw [auto go, auto s2 _ (by unfold SlotW gL sV sA sX sN sE sw; omega), egL4]
  have eA6 : c₆.nreg ALLOC = G + 18 := by
    show regB _ _ _ _ = _
    rw [auto go, s1, eA4]
  have em6 : c₆.nmem = c₅.nmem := rfl
  -- the words of the list
  have hI4m : sameBelow (c₀.nreg ALLOC) c₄.nmem c₀.nmem := fun a ha => hI₄.hm a ha
  have gap1 : ∀ i, i < 3 → c₆.nmem (G + i) = (Sweep.nbrRegs N₂ j₁).getD i 0 := fun i hi => by
    rw [em6, auto s3, em4]; exact (g5 i hi).1
  have gap2 : ∀ i, i < 3 → c₆.nmem (G + 3 + i) = (Sweep.nbrRegs N₂ j₂).getD i 0 := fun i hi => by
    rw [em6, auto s3, em4]; exact (g5 i hi).2
  have slotw : ∀ idx, idx < 12 → c₆.nmem (G + 6 + idx) =
      slotVal c₄.nmem (rd c₀ bSweep 300) (rd c₀ bSweep 301) (c₄.nmem G)
        (c₄.nreg (slotPairs.getD idx (0, 0)).1) (c₄.nreg (slotPairs.getD idx (0, 0)).2) := by
    intro idx hidx
    rw [em6, show G + 6 + idx = c₄.nreg ALLOC + idx by omega, s4 idx hidx, f300 _ hI₄,
      f301 _ hI₄, egL4]
  have nbr_lt : ∀ j, j < N₂.arcs.length → ∀ i, i < 3 → (Sweep.nbrRegs N₂ j).getD i 0 < N₂.nRegions :=
    fun j hj i hi => nbrRegs_lt hN hj _ (by
      rw [List.getD_eq_getElem _ _ (by simp [Sweep.nbrRegs]; omega)]; exact List.getElem_mem _)
  have hg0 : c₄.nmem G < N₂.nRegions := by
    have := (auto g5 0).1
    rw [add_zero] at this
    rw [em4, this]; exact auto nbr_lt j₁ hj₁.1 0
  have slot_lt : ∀ v w, w ≤ 3 →
      slotVal c₄.nmem (rd c₀ bSweep 300) (rd c₀ bSweep 301) (c₄.nmem G) v w < N₂.nRegions := by
    intro v w hw
    unfold slotVal
    split_ifs with hc
    · obtain ⟨hv, hwn⟩ := hc
      rw [auto hI4m] at hwn ⊢
      exact auto label_valid
    omega
  have valid : ∀ i, i < 18 → c₆.nmem (G + i) < N₂.nRegions := by
    intro i hi
    rcases (show i < 3 ∨ (3 ≤ i ∧ i < 6) ∨ 6 ≤ i by omega) with h | ⟨h1⟩ | h
    · rw [gap1 i h]; exact nbr_lt j₁ hj₁.1 i h
    · rw [show G + i = G + 3 + (i - 3) by omega, auto gap2 (i - 3)]
      exact auto nbr_lt j₂ hj₂.1
    · rw [show G + i = G + 6 + (i - 6) by omega, auto slotw (i - 6)]
      exact slot_lt _ _ (hitems _ (by
          rw [List.getD_eq_getElem _ _ (by simp [slotPairs]; omega)]; exact List.getElem_mem _)).2.2.2.2
  -- 6. the gather
  set rs : List ℕ := (List.range 18).map (fun i => c₆.nmem (G + i)) with hrs_def
  have hrs_len : rs.length = 18 := by simp [rs]
  have hrs_get : ∀ j, j < 18 → rs.getD j 0 = c₆.nmem (G + j) := fun j hj => by
    simp [rs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  have hrs : ∀ r ∈ rs, r < N₂.nRegions := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact valid i (List.mem_range.1 hi)
  obtain ⟨hAr, -⟩ := region_bounds' hP hN hA.hdeg₂
  have hArs : ∀ r ∈ rs, (N₂.region r).arcs.length ≤ c₀.nreg (sw 6) + 1 := fun r hr =>
    hAr r (hrs r hr)
  have hgK : gatherK N₂ rs ≤ gB (c₀.nreg (sw 6)) := by
    have := gatherK_le hArs
    rw [hrs_len] at this
    unfold gB; omega
  refine IRS.seq (K₁ := gB (c₀.nreg (sw 6)))
    (K₂ := symShotK (F (c₀.nreg (sw 5))) (18 * (c₀.nreg (sw 6) + 1)))
    ((gather_irs (C := J.right) (N := N₂) (B := c₀.nreg (sw 4)) (E := E) (rs := rs) hI₆ hK
      (hA.ctxR hI₆) ⟨by decide, by decide, by unfold GSet sw; omega⟩ hP hN
      (hA.hN₂.transport fun a ha => hI₆.hm a (by have := hA.hE; omega)) (by
      show regB _ _ _ _ = _; rw [n6]; exact hI₅.hin _ (by unfold IFix sw; omega))
      (hA.hE.trans hI₆.hA) hrs (fun j hj => by rw [egL6, auto hrs_get j])
      (by omega) (by grind)
      (by omega)).mono hgK fun _ h => h) ?_
  rintro c₇ hI₇ hA₇ hA₇' ⟨⟨w1, w2, w3, w4, w5, w6, -, -, -⟩, hctx7⟩
  -- 7. the shot
  have hlen : (regArcs N₂ rs).length ≤ 18 * (c₀.nreg (sw 6) + 1) := by
    have := regArcs_length_le hArs
    grind
  have keep7 : agreesOn r c₇ c, bandOf r ∉ oracleBands → ¬ (sw 1000 ≤ r ∧ r ≤ sw 1119) →
      ¬ (sw 4000 ≤ r ∧ r ≤ sw 4037) → r ≠ ALLOC := by
    intro r h1 h2 h3 h4
    unfold sw at h2 h3
    rw [w6 r h1 (by unfold GSet sw; omega) h4]
    show regB _ _ _ _ = _
    rw [go r (by unfold gNF sw; omega) (by unfold gC sw; omega),
      s2 r (by unfold SlotW sV sA sX sN sE sw; omega) h4]
    show regB _ _ _ _ = _
    rw [eo r (by unfold eR0 sw; omega) (by unfold eR1 sw; omega) (by unfold eR2 sw; omega),
      g4 r h1 (by unfold gL sw; omega) (by unfold sw; omega) h4,
      fr2 r h1 (by unfold sw; omega) h4]
  have qD7 : c₇.nreg qD = c.nreg qD :=
    auto keep7 _ (nO _ (by decide) (by decide))
  have hK₇ := hK.fix hI₇
  have hzD : z ∈ J.right.dom := auto S0C.z_mem_right_dom hA.hP
  have hbox := J.right.dom_subset_box hzD
  refine (symShot_irs (C := J.right) (H := H) (md := sw 31) (base := gBase) (cnt := gK)
    (dsc := sw 21) (tg := K1) hsh hBs hXl hI₇ hK hA.hG hA.hWh hA.hX hA.hcap hA.hOk₂
    (hA.mdR hI₇) hA.hostReg hctx7 (by
      intro j hj
      rw [w2] at hj
      rw [w1, w4 j hj]
      exact nArc_piece hP hN hA.hsg₂ (regArcs_lt hN hrs _ (by
        rw [auto List.getD_eq_getElem]; exact List.getElem_mem _))) (by omega) (symPtIn_copy hs
      (auto keep7 _ (nO _ (by decide) (by decide)))
      (auto keep7 _ (nO _ (by decide) (by decide)))
      (auto keep7 _ (nO _ (by decide) (by decide)))) hsl hseval hzD hbox.1 hbox.2
    hzt (show AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z
      (dirOf (c₇.nreg qD)) L c₇ by
      rw [qD7]
      refine hacc.transport fun j hj => ?_
      obtain ⟨hj1, hj2, hj3, hj4, hj5⟩ := acc_regs hj
      exact auto keep7 _ (nO _ hj1 hj2)) (by rw [hK₇.2.1]; omega) (by rw [hK₇.2.1, hbR]; simp [Merge.Junction.ModB]) rfl
    ⟨by unfold SRegOK; decide, by unfold SRegOK; decide, by unfold SRegOK; decide,
      by unfold SRegOK; decide, by unfold SRegOK; decide⟩
    (by rw [w2]; have := symShotK_mono (Fg := F (c₀.nreg (sw 5))) hlen; omega)).mono
    (by rw [w2]; exact symShotK_mono hlen) ?_
  rintro c' ⟨L', hacc', hL', hcomp, k8, hA8, hm8⟩
  rw [qD7] at hacc' hL' hcomp
  refine ⟨⟨L', hacc', ?_, fun τ hτ => ?_, ?_⟩, fun r h1 h2 h3 h4 h5 => ?_, ?_, fun a ha => ?_⟩
  · rcases hL' with rfl | ⟨τ, rfl, -⟩
    · grind
    · exact Set.subset_insert _ _
  · rcases hL' with rfl | ⟨τ', rfl, hτ0⟩
    · grind
    · rcases hτ with rfl | hτ
      all_goals grind
  · intro ls' hlsl hlsrec i hidx V hV hcase hray
    have eR2v : c₄.nreg eR2 = t := by grind
    have eR1v : c₄.nreg eR1 = t - 1 := by grind
    have eR0v : c₄.nreg eR0 = t - 1 - 1 := by grind
    have lab : ∀ e eR, (eR = eR0 ∨ eR = eR1 ∨ eR = eR2) → c₄.nreg eR = e → e < ls'.length →
        V ∈ logLab J P.sheared N₂ ls' e →
        ∃ q, q < 18 ∧ regOf J.right.model P.sheared N₂ (c₆.nmem (G + q)) = V := by
      intro e eR heR hev he hVe
      obtain ⟨k, hk3, hkn, hkV⟩ := label_mem hlsrec he hVe
      obtain ⟨idx, hidx', h1, h2⟩ := slotPairs_cover heR hk3
      refine ⟨6 + idx, by omega, ?_⟩
      rw [← add_assoc, slotw idx hidx', h1, hev, h2 c₄ hK₄]
      unfold slotVal
      rw [hI4m (rd c₀ bSweep 300 + 7 * e + 2) (by omega),
        ite_eq_left (by omega), hI4m (rd c₀ bSweep 300 + 7 * e + 3 + k) (by omega)]
      omega
    have hti := logIdx_cases hA t_le t_lt t_ge hlsl hlsrec hidx
    obtain ⟨q, hq18, hqV⟩ : ∃ q, q < 18 ∧
        regOf J.right.model P.sheared N₂ (c₆.nmem (G + q)) = V := by
      rcases hcase with h | ⟨hi0, h⟩ | h
      · rcases hti with hti | hti
        · exact lab i eR2 (by omega) (by omega) hidx.1 h
        · exact lab i eR1 (by omega) (by omega) hidx.1 h
      · have hi := hidx.1
        rcases hti with hti | hti
        · exact lab (i - 1) eR1 (by omega) (by omega) (by omega) h
        · exact lab (i - 1) eR0 (Or.inl rfl) (by omega) (by omega) h
      · obtain ⟨hV', hW⟩ := gap_pos J h
        have hn2 : J.right.model.W.n = 2 * J.right.m + 7 := cm_n J.right
        rcases hW with hW | hW
        · obtain ⟨r, hr, hrV⟩ := gap_reg hP hN (p := 2 * J.right.m + 6) (by omega) (by omega)
            hj₁.1 hj₁.2.1 hj₁.2.2 hV' (Or.inl hW)
          obtain ⟨ii, hii, hir⟩ := List.mem_iff_getElem.1 hr
          have hii3 : ii < 3 := by simpa [Sweep.nbrRegs] using hii
          refine ⟨ii, by omega, ?_⟩
          rw [gap1 ii hii3, List.getD_eq_getElem _ _ hii, hir, hrV]
        · obtain ⟨r, hr, hrV⟩ := gap_reg hP hN (p := 6) (by omega) (by omega)
            hj₂.1 hj₂.2.1 hj₂.2.2 hV' (Or.inr hW)
          obtain ⟨ii, hii, hir⟩ := List.mem_iff_getElem.1 hr
          have hii3 : ii < 3 := by simpa [Sweep.nbrRegs] using hii
          refine ⟨3 + ii, by omega, ?_⟩
          rw [← add_assoc, gap2 ii hii3, List.getD_eq_getElem _ _ hii, hir, hrV]
    obtain ⟨hfreeR⟩ := exit_mem_gather hP hN (rs := rs) (m := c₇.nmem)
      (A := c₆.nreg ALLOC) w4 (valid q hq18) ((fun i hi =>
        List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) q hq18) hzt (SweepPrim.dirOf_cases _) (by rw [hqV]; exact hray)
    grind
  · unfold sw at h2 h3 h4
    rw [k8 r h1 (by unfold RS; omega) (by unfold accA sw; omega) h5]
    exact keep7 r h1 (by unfold sw; omega) (by unfold sw; omega) h5
  · omega
  · rw [hm8 a (by omega), w5 a (by omega), em6, s3 a (by omega), em4, g3 a (by omega), m2 a ha]


end

end Lab0

@[expose] public section

/-- **The label candidates of a side-0 query** (piece E). -/
theorem lab0 : Lab0Spec := Lab0.lab0_of S0C.lsearchSpec
