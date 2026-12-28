module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvRPlC

/-!
# Down-phase driver (RAM side): the leaf planner, part 4 (`plS_exec`)

**`plS_exec`**: for the host `H` at the handle `r219000` and the chunk size `C = r219002 ≥ 1`,
`plS` writes the table of `hostLeaves n C 0 H` at the entry allocator `A₀` (handle `r219003`,
count `r219004`) and moves the allocator past it, in `15 K + 70 |H| + 20` steps.
-/

namespace Chazelle.Core.DrvR

open Machine Programs BuildRam

@[expose] public section

variable {C HB : ℕ}

theorem hostLeaves_take_drop (n C : ℕ) (H : Host) (i : ℕ) :
    hostLeaves n C 0 H = hostLeaves n C 0 (H.take i) ++
      hostLeaves n C (Host.pts n (H.take i)).length (H.drop i) := by
  conv_lhs => rw [← List.take_append_drop i H]
  rw [hostLeaves_append, Nat.zero_add]

theorem hostLeaves_take_le (n C : ℕ) (H : Host) (i : ℕ) :
    (hostLeaves n C 0 (H.take i)).length ≤ (hostLeaves n C 0 H).length := by
  grind [hostLeaves_take_drop]

theorem pts_take_le (n : ℕ) (H : Host) (i : ℕ) :
    (Host.pts n (H.take i)).length ≤ (Host.pts n H).length := by
  conv_rhs => rw [← List.take_append_drop i H]
  grind [Host.pts]

/-- The loop invariant of the planner after `i` items. -/
structure PlI (W n C HB T len K : ℕ) (H : Host) (c₀ : Config) (i : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  kc : PlConst n C c
  r05 : c.nreg 219005 = i
  r06 : c.nreg 219006 = len
  r08 : c.nreg 219008 = HB + 1 + 3 * i
  r07 : c.nreg 219007 = (Host.pts n (H.take i)).length
  r16 : c.nreg 219016 = T + 3 * (hostLeaves n C 0 (H.take i)).length
  r04 : c.nreg 219004 = (hostLeaves n C 0 (H.take i)).length
  r03 : c.nreg 219003 = T
  rA : c.nreg ALLOC = T
  il : i ≤ len
  tab : ChordListAt c.nmem T (hostLeaves n C 0 (H.take i))
  low : ∀ a, a < T → c.nmem a = c₀.nmem a
  fr : FrameM Bpl c₀ c

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The leaf planner.** -/
theorem plS_exec (hC : 1 ≤ C) (hn3 : 3 ≤ P.n) (c : Config) (hw : WordsBounded W c)
    {H : Host} (h00 : c.nreg 219000 = HB) (h02 : c.nreg 219002 = C)
    (hH : HostAt c.nmem HB H) (hwf : HostWF P.n H)
    (hHB : HB + 3 * H.length + 1 ≤ c.nreg ALLOC)
    (hW1 : c.nreg ALLOC + 3 * (hostLeaves P.n C 0 H).length + 1 ≤ W)
    (hW2 : (Host.pts P.n H).length + 2 * P.n + 1 ≤ W) :
    runs P W plS c (15 * (hostLeaves P.n C 0 H).length + 70 * H.length + 20) c',
      WordsBounded W c' ∧
      c'.nreg 219003 = c.nreg ALLOC ∧ c'.nreg 219004 = (hostLeaves P.n C 0 H).length ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * (hostLeaves P.n C 0 H).length ∧
      ChordListAt c'.nmem (c.nreg ALLOC) (hostLeaves P.n C 0 H) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧ PlConst P.n C c' ∧
      (agreesOn r c' c, Bpl r = false) ∧ sameRest c' c := by
  set T := c.nreg ALLOC with hT
  set K := (hostLeaves P.n C 0 H).length with hK
  set len := H.length with hlen
  obtain ⟨c₁, k₁, e₁, hk₁, w₁, x01, x02, x17, x18, x19, x20, x26, x05, x06, x08, x07, x16, x04,
      x03, xA, xm⟩ : runsEq P W plInit c 13 c₁, WordsBounded W c₁ ∧
      c₁.nreg 219001 = P.n ∧ c₁.nreg 219002 = C ∧ c₁.nreg 219017 = 0 ∧ c₁.nreg 219018 = 1 ∧
      c₁.nreg 219019 = 2 ∧ c₁.nreg 219020 = 3 ∧ c₁.nreg 219026 = P.n - 1 ∧
      c₁.nreg 219005 = 0 ∧ c₁.nreg 219006 = len ∧ c₁.nreg 219008 = HB + 1 ∧
      c₁.nreg 219007 = 0 ∧ c₁.nreg 219016 = T ∧ c₁.nreg 219004 = 0 ∧ c₁.nreg 219003 = T ∧
      c₁.nreg ALLOC = T ∧ c₁.nmem = c.nmem := by
    have hl : c.nmem HB = len := hH.1
    have hT9 : c.nreg 9999 = T := rfl
    exec_block
    all_goals try (config_simp; (try simp only [h00, hl, h02, hT9]); omega)
    refine ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      (try simp only [show ALLOC = 9999 from rfl]) <;> config_simp <;>
      grind
  have h0 : hostLeaves P.n C 0 (H.take 0) = [] := by simp [hostLeaves]
  have h0p : (Host.pts P.n (H.take 0)).length = 0 := by simp [Host.pts]
  have I₁ : PlI W P.n C HB T len K H c 0 c₁ :=
    { wb := w₁, kc := ⟨x01, x02, x17, x18, x19, x20, x26⟩, r05 := x05, r06 := x06,
      r08 := by omega, r07 := by omega, r16 := by grind,
      r04 := by grind, r03 := x03, rA := xA, il := Nat.zero_le _,
      tab := fun i hi => by grind, low := by grind,
      fr := (auto exec_frameM) }
  -- the item loop
  have hstep : ∀ c₂, (∃ i, PlI W P.n C HB T len K H c i c₂) → c₂.nreg 219005 < c₂.nreg 219006 →
      ∃ c₃ k₃, Exec P W plItem c₂ c₃ k₃ ∧ (∃ i, PlI W P.n C HB T len K H c i c₃) ∧
        (70 * (len - c₃.nreg 219005) + 15 * (K - c₃.nreg 219004)) + k₃ + 2 ≤
          70 * (len - c₂.nreg 219005) + 15 * (K - c₂.nreg 219004) := by
    rintro c₂ ⟨i, I⟩ hlt
    rw [I.r05, I.r06] at hlt
    obtain ⟨it, hitd⟩ : ∃ it, it = H.getD i (.run 0 0) := by grind
    have hwfi := auto hwf it
    have hHi := hH.2 i hlt
    rw [← hitd] at hHi
    have haddr : HB + 1 + 3 * i + 3 ≤ T := by omega
    have l0 := auto I.low (HB + 1 + 3 * i)
    have l1 := auto I.low (HB + 1 + 3 * i + 1)
    have l2 := auto I.low (HB + 1 + 3 * i + 2)
    have hsucc := hostLeaves_take_succ P.n C H hlt
    rw [← hitd] at hsucc
    have hpsucc := pts_take_succ P.n H hlt
    rw [← hitd] at hpsucc
    have hle1 := hostLeaves_take_le P.n C H (i + 1)
    rw [hsucc, List.length_append] at hle1
    have hpt := pts_take_le P.n H i
    obtain ⟨c₃, k₃, e₃, hk₃, b05, b08, b07, b16, b04, bL, bm, bf⟩ := plItem_exec hC
      (by omega) c₂ I.wb I.kc (it := it) I.r05 I.r08 I.r07 I.r16 I.r04 (by grind [ItemWords]) (by grind [ItemOK]) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨c₃, k₃, e₃, ⟨i + 1, ?_⟩, ?_⟩
    · refine ⟨e₃.wb_right, I.kc.keep fun r hr => bf.1 r (by
          simp only [Bitem, Brun, Bch, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega),
        b05, by grind [PlI.r06], by omega, ?_, ?_, ?_,
        by grind [PlI.r03], by rwd [bf.1, I.rA], by omega, ?_, ?_, ?_⟩
      · omega
      · grind
      · grind
      · rw [hsucc]
        exact clAt_append (clAt_congr I.tab (by grind)) bL
      · grind [PlI.low]
      · exact I.fr.trans ⟨fun r hr => bf.1 r (by
            simp only [Bpl, Bitem, Brun, Bch, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr ⊢
            omega), fun r hr => bf.2.1 r (by
            simp only [Bpl, Bitem, Brun, Bch, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr ⊢
            omega), bf.2.2.1, bf.2.2.2⟩
    · rw [b05, b04, I.r04, I.r05]
      omega
  obtain ⟨c₂, k₂, e₂, ⟨i, I₂⟩, hend, hk₂⟩ := Exec.whileLtN_potential
    (fun c₂ => ∃ i, PlI W P.n C HB T len K H c i c₂)
    (fun c₂ => 70 * (len - c₂.nreg 219005) + 15 * (K - c₂.nreg 219004))
    (fun c₂ ⟨i, I⟩ => I.wb) hstep ⟨0, I₁⟩
  have hi : i = len := by rw [I₂.r05, I₂.r06] at hend; have := I₂.il; omega
  subst hi
  have tab₂ := I₂.tab
  have r16₂ := I₂.r16
  have r04₂ := I₂.r04
  rw [show H.take len = H by grind] at tab₂ r16₂ r04₂
  have e₃ := Exec.copyN (P := P) e₂.wb_right 9999 219016
  have h0 : (hostLeaves P.n C 0 (H.take 0)).length = 0 := by grind
  refine ⟨_, k₁ + (k₂ + 1), e₁ ;; e₂ ;; e₃, ?_, e₃.wb_right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · grind [PlI.r03]
  · grind
  · grind
  · omega
  · exact I₂.low
  · exact auto I₂.kc.keep
  · intro r hr
    simp only
    rw [auto Machine.upd_other]
    exact I₂.fr.1 r hr
  · funext r; exact exec_frameM2 (e₁ ;; e₂ ;; e₃) wrM2_plS r rfl
  · exact I₂.fr.2.2.1
  · exact I₂.fr.2.2.2
