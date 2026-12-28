module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFDecompRamBfs

/-!
# Tree decomposition (WP-C), part 15: the size pass on the RAM

`p1S_exec`: the size pass leaves in field `7` the fold of `p1` over all `R` search positions
(the component subtree sizes, `p1_full`), starting from the all-ones field.
-/

namespace Chazelle.Core.DecR

open Machine Machine.Stmt Programs Chazelle.Core.Dec

@[expose] public section

section p1ram

variable {c : Config} {r q j : ℕ}

variable {P : Polygon} {W : ℕ}
variable {A R K CB RB LB : ℕ}

section
variable (hw : WordsBounded W c)
include hw

/-- The last instruction of every pass body: `i := i + 1`. -/
theorem incr_exec (o : c.nreg 60011 = 1) (hW : c.nreg 60020 + 1 ≤ W) :
    runsEq P W (.instr (.addN 60020 60020 60011)) c 1 c', c'.nmem = c.nmem ∧
      Same [60020] c c' ∧ c'.nreg 60020 = c.nreg 60020 + 1 := by
  refine spec_instr (auto Exec.addN) fun _ => ⟨rfl, rfl, Same.upd1 (by simp), ?_⟩
  grind

/-- The addition of the size of `r` into its parent's. -/
theorem p1Add_exec (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) (h40 : c.nreg 60040 = r) (hr : r < R) (hq : q < R)
    (hprg : fv c.nmem A R 3 r = q)
    (hsum : fv c.nmem A R 7 q + fv c.nmem A R 7 r ≤ W) :
    runsEq P W p1Add c 8 c',
      c'.nmem = upd c.nmem (A + 12 + 7 * R + q) (fv c.nmem A R 7 q + fv c.nmem A R 7 r) ∧
      Same [60030, 60043, 60044, 60031, 60045] c c' := by
  have b3 := auto hR.b 3; have b7 := auto hR.b 7
  exec_block
  all_goals grind [fv, Same]

/-- **One step of the size pass** realises `p1` on field `7`. -/
theorem p1Body_exec (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) (h20 : c.nreg 60020 = j) (hj : j < R)
    (hr : fv c.nmem A R 1 (R - 1 - j) < R)
    (hpch : fv c.nmem A R 1 (R - 1 - j) ≠ 0 → fv c.nmem A R 4 (fv c.nmem A R 1 (R - 1 - j)) < R)
    (hprg : fv c.nmem A R 1 (R - 1 - j) ≠ 0 → fv c.nmem A R 3 (fv c.nmem A R 1 (R - 1 - j)) < R)
    (hsum : fv c.nmem A R 1 (R - 1 - j) ≠ 0 →
      fv c.nmem A R 7 (fv c.nmem A R 3 (fv c.nmem A R 1 (R - 1 - j))) +
        fv c.nmem A R 7 (fv c.nmem A R 1 (R - 1 - j)) ≤ W) :
    runs P W p1Body c 25 c', DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      c'.nreg 60020 = j + 1 ∧
      ∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if f = 7 then p1 R (fv c.nmem A R 1) (fv c.nmem A R 3) (fv c.nmem A R 4) (fv c.nmem A R 11)
          (fv c.nmem A R 7) j u else fv c.nmem A R f u := by
  have b1 := auto hR.b 1; have r1 := hR.rR1
  set r := fv c.nmem A R 1 (R - 1 - j) with hrdef
  have hr' : c.nmem (A + 12 + 1 * R + (R - 1 - j)) = r := rfl
  -- the first block
  obtain ⟨c1, k1, e1, rfl, hc1⟩ : runsEq P W (block [.subN 60039 60019 60020,
      .addN 60030 60101 60039, .loadN 60040 60030]) c 3 c1,
    c1 = { c with nreg := upd (upd (upd c.nreg 60039 (R - 1 - j)) 60030
        (A + 12 + 1 * R + (R - 1 - j))) 60040 r } := by
    exec_block
    all_goals grind
  have s1 : Same [60039, 60030, 60040] c c1 := by
    rw [hc1]; grind [Same]
  have_m1_2
  unfold p1Body
  -- the middle
  have hmid : runs P W (.ifLtN 60010 60040
        (ldF 60041 4 60040 ;; ldF 60042 11 60041 ;; ifEqN 60042 60011 .skip p1Add)
        .skip) c1 20 c2,
    Same [60041, 60042, 60030, 60043, 60044, 60031, 60045] c1 c2 ∧
      (∀ a, (a < A + 12 ∨ A + 12 + 19 * R ≤ a) → c2.nmem a = c.nmem a) ∧
      ∀ f u, f < 19 → u < R → fv c2.nmem A R f u =
        if f = 7 then p1 R (fv c.nmem A R 1) (fv c.nmem A R 3) (fv c.nmem A R 4) (fv c.nmem A R 11)
          (fv c.nmem A R 7) j u else fv c.nmem A R f u := by
    by_cases h0 : r = 0
    · refine spec_ifLtN_false (by omega) (spec_skip hw1 ?_)
      refine ⟨by omega, ⟨by omega, rfl, rfl, rfl⟩, by grind, fun f u _ _ => ?_⟩
      rw [show p1 R (fv c.nmem A R 1) (fv c.nmem A R 3) (fv c.nmem A R 4) (fv c.nmem A R 11)
          (fv c.nmem A R 7) j = fv c.nmem A R 7 by
          grind [p1], m1]; grind
    · refine spec_ifLtN_true (by rw [hR1.zero, r40]; omega) ?_
      have hpg := hprg h0
      obtain ⟨c2, k2, e2, rfl, m2, s2, r41⟩ := ldF_rel hw1 60041 4 60040
        (by rw [show fb 4 = 60104 from rfl, auto hR1.b 4, r40]; omega)
      rw [show fb 4 = 60104 from rfl, auto hR1.b 4, r40, m1] at r41
      have hR2 := auto hR1.of_same
      obtain ⟨c3, k3, e3, rfl, m3, s3, r42⟩ := ldF_rel e2.wb_right 60042 11 60041
        (by
          rw [show fb 11 = 60111 from rfl, auto hR2.b 11, r41]
          grind [fv])
      rw [show fb 11 = 60111 from rfl, auto hR2.b 11, r41, m2, m1] at r42
      have hR3 := auto hR2.of_same
      have s23 : Same [60041, 60042, 60030, 60043, 60044, 60031, 60045] c1 c3 :=
        (s2.mono (by simp)).trans (s3.mono (by simp))
      refine_spec_seq_3
      · refine ifEqN_eq (by rwa [r42, hR3.one]) (spec_skip e3.wb_right ?_)
        refine ⟨by omega, s23, by grind, fun f u _ _ => ?_⟩
        rw [show p1 R (fv c.nmem A R 1) (fv c.nmem A R 3) (fv c.nmem A R 4) (fv c.nmem A R 11)
            (fv c.nmem A R 7) j = fv c.nmem A R 7 by
            grind [p1], m3, m2, m1]; grind
      · refine ifEqN_ne (by rwa [r42, hR3.one]) ?_
        obtain ⟨c4, k4, e4, rfl, m4, s4⟩ := p1Add_exec e3.wb_right hR3 hAW (by rwd [s23.1, r40]) hr hpg
          (by grind) (by grind)
        refine ⟨c4, 8, e4, fun k' hk' => ⟨by omega, s23.trans (s4.mono (by simp)),
          fun a ha => ?_, fun f u hf hu => ?_⟩⟩
        · rw [m4, m3, m2, m1]; grind
        · rw [show p1 R (fv c.nmem A R 1) (fv c.nmem A R 3) (fv c.nmem A R 4) (fv c.nmem A R 11)
            (fv c.nmem A R 7) j = Function.update (fv c.nmem A R 7) (fv c.nmem A R 3 r)
              (fv c.nmem A R 7 (fv c.nmem A R 3 r) + fv c.nmem A R 7 r) by
              grind [p1], m4, m3, m2, m1]
          have := fv_store (m := c.nmem) (A := A) (f := 7)
            (v := fv c.nmem A R 7 (fv c.nmem A R 3 r) + fv c.nmem A R 7 r) (g := f) hpg hu
          grind
  obtain_c2
  obtain ⟨c3, k3, e3, rfl, m3, s3, r20⟩ := incr_exec (P := P) e2.wb_right (auto hR1.of_same).one
    (by rw [s2.1 _ (by simp), s1.1 _ (by simp), h20]; omega)
  have s13 : Same [60039, 60030, 60040, 60041, 60042, 60043, 60044, 60031, 60045, 60020] c c3 :=
    ((s1.mono (by simp)).trans (s2.mono (by simp))).trans (s3.mono (by simp))
  refine ⟨c3, 3 + (k2 + 1), e1 ;; e2 ;; e3, by omega, ?_, by
    rwd [r20, s2.1, s1.1, h20], by grind⟩
  exact auto DFr.of_same s13 (by simp [Prot])

end

/-- `p1` depends only on the entries it reads. -/
theorem p1_congr {R u : ℕ} {o o' p p' q q' rm rm' s s' : ℕ → ℕ} (hu : u < R)
    (ho : o (R - 1 - j) = o' (R - 1 - j)) (hp : p (o' (R - 1 - j)) = p' (o' (R - 1 - j)))
    (hq : q (o' (R - 1 - j)) = q' (o' (R - 1 - j)))
    (hrm : o' (R - 1 - j) ≠ 0 → rm (q' (o' (R - 1 - j))) = rm' (q' (o' (R - 1 - j))))
    (hs : sameBelow R s s') (hr : o' (R - 1 - j) < R) (hpR : o' (R - 1 - j) ≠ 0 → p' (o' (R - 1 - j)) < R) :
    p1 R o p q rm s j u = p1 R o' p' q' rm' s' j u := by
  unfold p1
  grind

/-- **The size pass**: field `7` ends with the subtree sizes of the components. -/
theorem p1S_exec (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) {up dn ord pos prg pch rem : ℕ → ℕ}
    (h : Rooted R K up dn ord pos prg pch)
    (hord : ∀ j, j < R → fv c.nmem A R 1 j = ord j) (hprg : ∀ j, j < R → fv c.nmem A R 3 j = prg j)
    (hpch : ∀ j, j < R → fv c.nmem A R 4 j = pch j) (hrem : ∀ j, j < R → fv c.nmem A R 11 j = rem j)
    (hsize : ∀ j, j < R → fv c.nmem A R 7 j = 1) :
    runs P W p1S c (27 * R + 3) c', WordsBounded W c' ∧
      DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      ∀ f u, f < 19 → u < R → fv c'.nmem A R f u =
        if f = 7 then sz R prg pch rem u else fv c.nmem A R f u := by
  have_hKR
  let S : ℕ → ℕ → ℕ := fun j => (List.range j).foldl (p1 R ord prg pch rem) ones
  -- the values stay below `R`
  have hSle : ∀ j, j ≤ R → ∀ u, u < R → S j u ≤ R := by
    intro j hj u hu
    show ((List.range j).foldl (p1 R ord prg pch rem) ones) u ≤ R
    rw [p1_fold h hj hu]
    have h1 := sz_rec h (rem := rem) hu
    have h2 : sz R prg pch rem u ≤ R := by
      grind [sub, sz]
    have h3 : ∑ c ∈ (kids R prg pch rem u).filter fun c => R - j ≤ pos c, sz R prg pch rem c ≤
        ∑ c ∈ kids R prg pch rem u, sz R prg pch rem c :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hS : ∀ j, S (j + 1) = p1 R ord prg pch rem (S j) j := fun j => by
    simp only [S, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine_spec_seq
  obtain ⟨c', k, e, ⟨hw', hf', hj', hv'⟩, htest, hk⟩ := Exec.whileLtN_potential (W := W)
    (a := 60020)
    (fun d => WordsBounded W d ∧ DFr (A + 12) (A + 12 + 19 * R) c d ∧ d.nreg 60020 ≤ R ∧
      ∀ f u, f < 19 → u < R → fv d.nmem A R f u = if f = 7 then S (d.nreg 60020) u else fv c.nmem A R f u)
    (fun d => 27 * (R - d.nreg 60020)) (by grind)
    (fun d ⟨hwd, hfd, hjd, hvd⟩ htest => by
      have hRd := hR.frame hfd
      rw [hRd.rR] at htest
      obtain_j_2
      rw [hjdef] at htest hjd
      have hp : R - 1 - j < R := by omega
      have_hv1
      have hv7 : ∀ v, v < R → fv d.nmem A R 7 v = S j v := by grind
      have hrR := h.ord_lt _ hp
      rw [← hv1 _ hp] at hrR
      obtain ⟨d', k', e', hk', hf'', h20', hv''⟩ := p1Body_exec (P := P) hwd hRd hAW hjdef htest hrR
        (fun h0 => by rw [hv1 _ hp] at h0 ⊢; rw [hv4 _ (h.ord_lt _ hp)]; have := h.pch_lt _ (h.ord_lt _ hp) h0; omega)
        (fun h0 => by rw [hv1 _ hp] at h0 ⊢; rw [hv3 _ (h.ord_lt _ hp)]; exact h.prg_lt _ (h.ord_lt _ hp) h0)
        fun h0 => by
          rw [hv1 _ hp] at h0 ⊢
          have hr := h.ord_lt _ hp
          rw [hv3 _ hr, hv7 _ (h.prg_lt _ hr h0), hv7 _ hr]
          have := hSle j (by omega) _ (h.prg_lt _ hr h0)
          grind
      have hr := h.ord_lt _ hp
      refine ⟨d', k', e', ⟨e'.wb_right, hfd.trans hf'', by omega, fun f u hf hu => ?_⟩, by
        omega⟩
      rw [hv'' f u hf hu, h20', hS j]
      split_ifs with h7
      · refine p1_congr hu (hv1 _ hp) (hv3 _ hr) (hv4 _ hr) (fun h0 => (show ∀ v, v < R → fv d.nmem A R 11 v = rem v by grind) _ ?_) hv7 hr
          (h.prg_lt _ hr)
        have := h.pch_lt _ hr h0; omega
      grind)
    ⟨hw1, DFr.nreg _ (by grind), by grind, fun f u hf hu => by
      simp only [hc1]; config_simp
      split_ifs with h7
      · rw [h7]; exact hsize u hu
      omega⟩
  rw_frame
  refine ⟨c', k, e, by omega, hw', hf', fun f u hf hu => ?_⟩
  rw [hv' f u hf hu, hjR]
  split_ifs
  · exact p1_full h hu
  omega
