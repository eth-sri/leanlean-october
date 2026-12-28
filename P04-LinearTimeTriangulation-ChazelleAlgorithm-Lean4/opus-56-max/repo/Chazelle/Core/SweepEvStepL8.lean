module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStepL7

/-!
# The sweep (WP-D), stage 3: the log at the next key (Task L1)

**`SCtx.log'`**: the log of the next key is the log of the key followed by the record of the next
key (written by the next-key step): word facts, increasing offsets, no cut between consecutive
keys (`no_cut_iter`), label facts (`labIn_of_evInv` from `SCtx.labels`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs Sweep

@[expose] public section

namespace SCtx

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}
  {c cw cs co c' : Config} {A : Set (ℕ × ℕ × ℕ)} {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  (S : SCtx sh Bs F X Ok P W c₀ J N₁ N₂ c cw cs co c' A rs ax)
include S

set_option maxHeartbeats 4000000 in
/-- **The log at the next key.** -/
theorem log' : ∃ ls, ls.length = c'.nreg lC ∧
    LogRecsAt c'.nmem (c'.nreg lB) ls ∧ LogWords P J N₂ ls ∧
    LogPre J (N₂.F J.right.model P.sheared) (logOf J P.sheared N₂ ls) ∧
    ls.getLast? = some (c'.nreg kE, c'.nreg kH, c'.nreg kN, c'.nreg kL, c'.nreg (kL + 1),
      c'.nreg (kL + 2), c'.nreg (kL + 3)) := by
  classical
  obtain ⟨hlt, hpw, -⟩ := stp_next_key S.E S.L S.hI S.hd
  obtain ⟨-, -, hcap⟩ := stp_meas_step S.E S.L S.hI S.hd
  obtain ⟨hlabR, hinv⟩ := S.labels
  obtain ⟨-, -, -, -, -, -, -, -, -, hkN4, -, -, -, r0, r1, r2, r3, -⟩ :=
    S.hI.2.2.2.2.2.2.2 (stp_key_some S.hI S.hd)
  have elC : co.nreg lC = c.nreg lC := auto stp_co_keep S.hI
  have elB' : c'.nreg lB = c.nreg lB := auto stp_iter_keep S.hI
  rw [show co.nreg lB = c.nreg lB from auto stp_co_keep S.hI, elC] at r0 r1 r2 r3
  obtain ⟨ls, hlen, hrec, hwords, hpre, hlast⟩ := S.L.log
  have l1 := S.L.lay1
  have l2 := S.L.lay2
  have l4 := S.L.lay4
  have hm : ∀ x, c.nreg lB ≤ x → x < c.nreg lB + 7 * c.nreg lC → c'.nmem x = c.nmem x :=
    fun x h1 h2 => auto stp_c'_mem S.L S.hI S.hd x _ _ (Or.inl h2)
  set r' := (c'.nreg kE, c'.nreg kH, c'.nreg kN, c'.nreg kL,
    c'.nreg (kL + 1), c'.nreg (kL + 2), c'.nreg (kL + 3)) with hr'
  refine ⟨ls ++ [r'], by grind, ?_, ?_, ?_, List.getLast?_concat⟩
  · -- the records
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [elB']
    rcases Nat.lt_or_ge i ls.length with h | h
    · rw [auto List.getD_append]
      obtain ⟨a0⟩ := hrec i h
      grind
    · rw [auto List.getD_append_right, show i - ls.length = 0 by omega, show i = ls.length by omega, hlen]
      simp only [List.getD_cons_zero]
      refine ⟨r0, r1, r2, ?_, ?_, ?_, ?_⟩
      · have := auto r3 0; omega
      · have := auto r3 1
        omega
      · have := auto r3 2
        omega
      · have := auto r3 3
        omega
  · -- the word facts
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact hwords r h
    grind
  · -- the log so far
    obtain ⟨hne, hall, hhead, hpwl, hcons⟩ := hpre
    set es := logOf J P.sheared N₂ ls with hes
    set x' := (c'.nreg kE,
      J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩, curLab P J N₂ c') with hx'
    rw [show logOf J P.sheared N₂ (ls ++ [r']) = es ++ [x'] by
        simp [logOf, hes, hx', hr', curLab]]
    -- the last entry of the old log is the key
    set xc := (c.nreg kE,
      J.whole.model.param P.sheared ⟨c.nreg kE, c.nreg kH⟩, curLab P J N₂ c) with hxc
    have hxcoff : J.oW (xc.1 + xc.2.1) = P.keyOff J c := rfl
    have hx'off : J.oW (x'.1 + x'.2.1) = P.keyOff J c' := rfl
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 (show es.getLast? = some xc by
        rw [hes, logOf, List.getLast?_map, hlast]
        simp [hxc, curLab])
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · grind
      · rw [List.mem_singleton] at h
        subst h
        exact ⟨hpw.1, hpw.2.1.1, hpw.2.1.2.1, by linarith [S.L.keyL]⟩
    · grind
    · refine List.pairwise_append.2 ⟨hpwl, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      grind
    · intro i hi
      rcases Nat.lt_or_ge (i + 1) es.length with h | h
      · grind
      · have hlen' : es.length = ys.length + 1 := by grind
        rw [show (es ++ [x']).getD i (0, 0, ∅) = xc by
            rw [auto List.getD_append, hys,
              auto List.getD_append_right, show i - ys.length = 0 by grind]
            simp, show (es ++ [x']).getD (i + 1) (0, 0, ∅) = x' by
            rwd [List.getD_append_right, show i + 1 - es.length = 0 by grind]
            simp, hxcoff, hx'off]
        exact no_cut_iter S.E S.L S.hI
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · grind
      · rw [List.mem_singleton] at h
        subst h
        exact labIn_of_evInv S.E.hP S.E.hNF₂.1.2.1 S.E.hNF₂.1.1 hpw.1 hpw.2.1.1 hpw.2.1.2.1 hinv
