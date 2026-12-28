module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopSort5

/-!
# The sweep (WP-D), stage 2: sorting the raw stop records, part 6 (task S)

**`sortTask : SortTask`**: the program `ssSrt` with the constant `κ = 40000`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine SweepIo WalkEmbed SweepRam Sweep SweepStop SortR SortL

@[expose] public section

variable {m : ℕ → ℕ} {A S i : ℕ}

set_option hygiene false in
/-- Register arithmetic with the hypotheses. -/
macro "sshSrt" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [srA0, srIB, srI, srA, srSB, srJ, srX,
                srP, srT, srS, srD, srE, srV, sr1, sr2, sr3, sr4, sB, sC, aB, gRB, gRC, K0, K1, ALLOC,
                sw, Nat.reduceAdd, ne_eq] at *; omega))

theorem ss_seg_range (h : ∀ i, i < S → m (A + i) = i) :
    seg m A S = List.range S := by
  unfold seg
  rw [auto List.map_congr_left (g := id), List.map_id]

theorem ss_seg_getD (hi : i < S) : (seg m A S).getD i 0 = m (A + i) :=
  seg_getD i hi

theorem ss_clog_mono (S : ℕ) : S * (Nat.clog 2 S + 1) ≤ (S + 1) * (Nat.clog 2 (S + 1) + 1) :=
  auto Nat.mul_le_mul _ (by have := Nat.clog_mono_right 2 (show S ≤ S + 1 by omega); omega)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Task S: sort and dedupe the raw stop records.** -/
theorem sortTask : SortTask := by
  refine ⟨ssSrt, 40000, fun sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hrec hRB hroom => ?_⟩
  set S := c.nreg gRC with hSd
  set A := c.nreg ALLOC with hAd
  set RB := c.nreg gRB with hRBd
  set m₀ := c.nmem with hm₀
  set d2 := c.nreg (sw 2) with hd2
  have hY := ss_clog_mono S
  have hX1 : S + 1 ≤ (S + 1) * (Nat.clog 2 (S + 1) + 1) := by grind
  have hsc : sortCost 12000 S = 12030 * (S * (Nat.clog 2 S + 1) + 1) := rfl
  rw [Nat.mul_assoc] at hroom ⊢
  generalize hXd : (S + 1) * (Nat.clog 2 (S + 1) + 1) = XX at hY hX1 hroom ⊢
  generalize hYd : S * (Nat.clog 2 S + 1) = Y at hY hsc
  clear hXd hYd
  obtain ⟨k0, k1, -⟩ := E.hK.fix hI
  have hgw := E.gw' hI
  obtain ⟨hG, hWh, hwf, ⟨H, hC, -⟩, -, hWm⟩ := E.ctxW' hI
  have hcmp : CmpOK P W ssCmp ssBc (SsCtx J d2 RB S A m₀) (ssLe P J m₀ RB S) 12000 :=
    ssCmp_ok hG hWh hwf hC hWm (by omega) hRB (by grind) (by unfold gW; rw [cm_n]; have := tpos_lt J.whole J.m₁; omega)
  -- 1. the indices
  obtain ⟨c₁, k₁, e₁, hk₁, a₁, q0₁, qB₁, t₁, m₁, r₁, rr₁, rm₁, o₁⟩ :=
    auto ssIdx_exec (P := P) hI.hw
  have kr₁ : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → r < sw 3000 ∨ sw 3003 < r := by grind
  -- 2. the inputs of the sort
  have e₂ := exec_regB (P := P) ssSortIn e₁.wb_right (by simp only [ssSortIn, okW, okWI]; grind)
  set c₂ := { c₁ with nreg := regB c₁.nmem ssSortIn c₁.nreg } with hc₂
  have r₂ : keeps c₂ c₁ [30003, 30004] := fun r a b => by
    simp only [hc₂, ssSortIn, regB, regI]; grind
  have v3 : c₂.nreg 30003 = A := by
    simp only [hc₂, ssSortIn, regB, regI]; grind
  have v4 : c₂.nreg 30004 = S := by
    simp only [hc₂, ssSortIn, regB, regI, upd_same]
    grind
  have kr₂ : agreesOn r c₂ c, 240000 ≤ r → r < 250000 → r < sw 3000 ∨ sw 3003 < r := by grind
  have A₂ : c₂.nreg ALLOC = A + S := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, ⟨p1, p2, pperm, ppair⟩, fr₃⟩ :=
    sort_meets bSort_not_ssBc 12000 (fun _ _ _ d => SsCtx J d2 RB S A m₀ d)
      (fun _ _ => ssLe P J m₀ RB S) P W c₂ e₂.wb_right
      ⟨by
      grind [SsCtx], hcmp, ssCtx_stable (by omega), ssLe_trans, ssLe_total,
        by grind [rd]⟩ (by grind [rd])
  have hk₃' : k₃ ≤ 12030 * (Y + 1) := by
    have : k₃ ≤ sortCost 12000 (c₂.nreg 30004) := hk₃
    grind
  set SBv := c₃.nreg 30005 with hSBv
  have p2' : SBv + S ≤ c₃.nreg ALLOC := by have := p2; rw [show rd c₂ bSort 4 = S from v4] at this
                                           exact this
  set L := seg c₃.nmem SBv S with hL
  have pperm' : L.Perm (List.range S) := by
    have := pperm; rw [show rd c₂ bSort 4 = S from v4, show seg c₂.nmem (rd c₂ bSort 3) S = List.range S by
                                                                    rw [show rd c₂ bSort 3 = A from v3]
                                                                    exact auto ss_seg_range] at this; exact this
  have hLm : ∀ x ∈ L, x < S := fun x hx => List.mem_range.1 (pperm'.mem_iff.1 hx)
  have hLlen : L.length = S := by grind [seg]
  have fb : ∀ r, 240000 ≤ r → r < 250000 → bandOf r ∉ insert bSort ssBc := fun r h1 h2 => by
    rw [band_sw h1 h2]; decide
  have kr₃ : agreesOn r c₃ c₂, 240000 ≤ r → r < 250000 := by grind
  have hB1 : A + S ≤ c₃.nreg ALLOC := by omega
  have hB1' : c₃.nreg ALLOC ≤ A + S + k₃ := by grind
  set B1 := c₃.nreg ALLOC with hB1d
  -- 4. the output arrays
  have e₄ := exec_regB (P := P) ssAllocL e₃.wb_right (ssAllocL_ok c₃.nmem c₃.nreg (by
    rw [kr₃ gRC (by ssoSrt) (by ssoSrt), kr₂ gRC (by ssoSrt) (by ssoSrt) (by ssoSrt)]; omega))
  set c₄ := { c₃ with nreg := regB c₃.nmem ssAllocL c₃.nreg } with hc₄
  obtain ⟨vSB, vsB, vaB, vAl, vsC, vqJ, vo⟩ := ssAllocL_val c₃.nmem c₃.nreg
  rw [show c₃.nreg gRC = S by
      grind] at vaB vAl
  have k₄ : keeps c₄ c₃ [srSB, sB, srT, aB, ALLOC, sC, srJ] := vo
  have kr₄ : agreesOn r c₄ c, 240000 ≤ r → r < 250000 → (r < sw 2600 ∨ sw 2602 < r) →
      (r < sw 3000 ∨ sw 3016 < r) := fun r h1 h2 h3 h4 => by
    rw [auto k₄ r (by sshSrt) (by sshSrt) (by sshSrt) (by sshSrt) _ (by sshSrt) (by sshSrt),
      kr₃ r h1 h2, kr₂ r h1 h2 (by sshSrt)]
  have q0₄ : c₄.nreg srA0 = A := by
    rw [k₄ srA0 (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt),
      kr₃ srA0 (by ssoSrt) (by ssoSrt), r₂ srA0 (by ssoSrt) (by ssoSrt), q0₁]
  have mA₄ : sameBelow A c₄.nmem m₀ := fun a ha => by
    grind
  have I₀ : SsDI P W J d2 RB S A m₀ L SBv B1 c₄ 0 c₄ :=
    { wb := e₄.wb_right, qj := vqJ, ctx := ⟨by grind,
        (kr₄ cGW (by simp [cGW, sw]) (by simp [cGW, sw]) (by simp [cGW, sw])
          (by simp [cGW, sw])).trans hgw,
        kr₄ gRB (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt), kr₄ gRC (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt),
        (kr₄ K0 (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt)).trans k0,
        (kr₄ K1 (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt)).trans k1, q0₄, mA₄⟩, sb := vSB, b1 := vsB,
      b2 := by grind,
      mem := by omega,
      recs := ⟨[], DInv.start L, vsC, le_rfl, by omega,
        fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp)⟩,
      regs := by omega, rr := by grind, rm := rfl, out := rfl }
  have hLmem : ∀ i, i < S → c₄.nmem (SBv + i) = L.getD i 0 := fun i hi => by
    grind [ss_seg_getD]
  -- 5. the dedupe pass
  obtain ⟨c₅, k₅, e₅, hk5a, hk5b, I5⟩ := auto ssDedup_exec hcmp hLlen hLm (auto (show L.Pairwise fun a b => ssLe P J m₀ RB S a b = true by
        have := ppair; rw [show rd c₂ bSort 4 = S from v4] at this; exact this).imp_of_mem)
  obtain ⟨w₅, -, -, -, b1₅, b2₅, mem₅, ⟨O, hD, hC₅, hO, -, hst, hax⟩, regs₅, rr₅, rm₅, out₅⟩ := I5
  have A₄ : c₄.nreg ALLOC = B1 + 10 * S := by grind
  have A₅ : c₅.nreg ALLOC = B1 + 10 * S := by
    rw [auto regs₅ _ _ _ (by unfold ALLOC sC sw; omega), A₄]
  -- registers of the band of the sweep outside the writes, through all steps
  have kr₅ : agreesOn r c₅ c, bandOf r ∉ oracleBands → r ≠ ALLOC → ¬ SoR r := by
    intro r ho hA hS
    unfold SoR at hS
    have hn : r ≠ sC := by rintro rfl; exact hS (Or.inr (Or.inl (by simp only [sC, sw]; omega)))
    rw [auto regs₅ r]
    by_cases hb : 240000 ≤ r ∧ r < 250000
    · exact auto kr₄ r hb.1 hb.2
    · have nb : ∀ q, 240000 ≤ q → q < 250000 → r ≠ q := by omega
      rw [auto k₄ r (nb _ (by ssoSrt) (by ssoSrt)) (nb _ (by ssoSrt) (by ssoSrt)) (nb _ (by ssoSrt) (by ssoSrt))
          (nb _ (by ssoSrt) (by ssoSrt)) hA _ (nb _ (by ssoSrt) (by ssoSrt)),
        fr₃.1 r (by
          intro h
          simp only [Finset.mem_insert, ssBc, bSign, bLocate, bOQuery, bSort,
            Finset.mem_singleton] at h
          apply ho
          rcases h with h | h | h | h <;> rw [h] <;> decide) hA,
        r₂ r (by intro h; subst h; exact auto ho) (by intro h; subst h; exact auto ho),
        auto r₁ r hA _ (nb _ (by ssoSrt) (by ssoSrt)) (nb _ (by ssoSrt) (by ssoSrt))]
  -- memory below the entry allocator
  have mem₅' : sameBelow A c₅.nmem m₀ := fun a ha => by
    grind
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, ?_, ⟨w₅, fun q hq => ?_, ?_,
    fun a ha => ?_, fun a ha => ?_⟩, ⟨fun r hr hrA => ?_, fun r hr => ?_, ?_, ?_, ?_⟩,
    ⟨O, fun i hi => hLm i (hD.sub i hi), hD.inc, fun i hi => ?_, hC₅, ?_, ?_, ?_, ?_, ?_, ?_,
      by omega, fun r h1 h2 h3 => auto kr₅ r⟩⟩
  · simp only [ssSortIn, ssAllocL, List.length_cons, List.length_nil]
    grind
  · unfold IFix at hq
    rw [auto kr₅ q (not_oracle_sw (by omega) (by omega))]
    exact hI.hin q (by unfold IFix; omega)
  · rw [A₅]; have := hI.hA; omega
  · rw [mem₅' a (by have := hI.hA; omega)]; exact hI.hm a ha
  · rw [rm₅]
    rw [fr₃.2.2.2.1 a (by rw [A₂]; have := hI.hA; omega)]
    rw [rm₁]; exact hI.hrm a ha
  · exact kr₅ r (fun h => hr (oracle_sub h)) hrA (by
      intro h
      apply hr
      unfold SoR at h
      simp only [sw] at h
      exact auto sw_io)
  · rw [rr₅ r fun h => hr (oracle_sub h)]
    rw [fr₃.2.1 r fun h => hr ((ssBc_oracle.trans oracle_sub) h)]
    grind
  · grind
  · grind
  · grind
  · -- covering
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (pperm'.mem_iff.2 (List.mem_range.2 hi))
    obtain ⟨y, hy, hk⟩ := auto hD.cov n _ i
    exact ⟨y, hy, hk⟩
  all_goals grind
