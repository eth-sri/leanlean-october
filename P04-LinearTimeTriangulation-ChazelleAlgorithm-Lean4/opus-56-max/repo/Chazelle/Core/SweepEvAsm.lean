module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvInit5

/-!
# The sweep (WP-D), stages 2–3: the assembly (task Z)

**`asmTask : AsmTask`**: from an initialisation (`InitTask`) and the run steps (`RunTask`), the
program `init ; run sh ; fin` meets `SweepEvSpec`, with `κ D = κI + κR D + 5`.

* the junction and the normal form `N₂` quantified in `Post` are those of the environment: the
  junction by `junction_unique`; a normal form readable at the handle of `N₂` and valid has the
  same chord, arc, region and sequence records (`nf_recs_eq`), and the outputs `Out` depend on
  nothing else (`out_congr`);
* the frame: the initialisation's frame, the run steps' relative frame with the invariant `IInv`
  (`frame_of_irs`) and the register frame of `fin`.

-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam

@[expose] public section

/-! ## The normal form of the post -/

variable {B W : ℕ} {Q Q' P : Polygon} {N N' : NF} {c : Config}

/-- Lists with the same length and entries are equal. -/
theorem list_ext_getD' {α : Type} {l l' : List α} (x : α) (hl : l.length = l'.length)
    (h : ∀ i, i < l.length → l.getD i x = l'.getD i x) : l = l' :=
  auto List.ext_getElem

/-- **The layout and validity determine the records**: two valid normal forms readable at the
same handle have the same chord, arc, region and sequence records. -/
theorem nf_recs_eq {m : ℕ → ℕ} {M M' : Model}
    (h : NFAt m B N) (h' : NFAt m B N') (hN : M.IsNF Q N) (hN' : M'.IsNF Q' N') :
    N.chords = N'.chords ∧ N.arcs = N'.arcs ∧ N.regions = N'.regions ∧ N.seq = N'.seq := by
  obtain ⟨c0, a0, r0, -, -, hc, ha, hr, hs, -⟩ := h
  obtain ⟨c0', a0', r0', -, -, hc', ha', hr', hs', -⟩ := h'
  obtain ⟨-, -, -, reg, -, -, -, -, hS, -⟩ := hN
  obtain ⟨-, -, -, reg', -, -, -, -, hS', -⟩ := hN'
  have hl : N.seq.length = N.arcs.length := by rw [hS.1.length_eq, List.length_range]
  have hl' : N'.seq.length = N'.arcs.length := by rw [hS'.1.length_eq, List.length_range]
  refine ⟨list_ext_getD' ⟨0, 0, 0, 0, 0⟩ (by omega) fun i hi => ?_, auto list_ext_getD' ⟨0, ⟨0, 0⟩, ⟨0, 0⟩⟩ _ fun j hj => by
      change N.arc j = N'.arc j
      rcases hx : N.arc j with ⟨x1, ⟨x2⟩, ⟨x4⟩⟩
      rcases hy : N'.arc j with ⟨y1, ⟨y2⟩, ⟨y4⟩⟩
      grind,
    list_ext_getD' ⟨[], [], 0⟩ (by omega) fun q hq => ?_,
    auto list_ext_getD' 0⟩
  · change N.chord i = N'.chord i
    rcases hx : N.chord i with ⟨x1⟩
    rcases hy : N'.chord i with ⟨y1⟩
    grind
  · obtain ⟨a1, a2, a3, -⟩ := hr q hq
    obtain ⟨b1, b2, b3, -⟩ := auto hr' q
    change N.region q = N'.region q
    have harcs : (N.region q).arcs = (N'.region q).arcs :=
      auto list_ext_getD' 0
    have hchs : (N.region q).chords = (N'.region q).chords :=
      auto list_ext_getD' 0
    rcases hx : N.region q with ⟨x1⟩
    rcases hy : N'.region q with ⟨y1⟩
    grind

/-- **The outputs depend only on the chord, arc, region and sequence records** of the normal
form (the decomposition fields are not read). -/
theorem out_congr {J : Merge.Junction}
    (hc : N.chords = N'.chords) (ha : N.arcs = N'.arcs) (hr : N.regions = N'.regions)
    (hs : N.seq = N'.seq) : Out P J N c → Out P J N' c := by
  obtain ⟨c1, a, r, s, d, ro, l⟩ := N
  obtain ⟨c'⟩ := N'
  simp only at hc ha hr hs
  subst hc ha hr hs
  exact id

/-! ## The finalisation -/

set_option maxRecDepth 20000 in
theorem finCfg_val (c : Config) :
    c.finCfg.nreg (sw 200) = c.nreg sB ∧ c.finCfg.nreg (sw 201) = c.nreg sC ∧
      c.finCfg.nreg (sw 300) = c.nreg lB ∧ c.finCfg.nreg (sw 301) = c.nreg lC ∧
      c.finCfg.nreg (sw 302) = c.nreg cTB ∧
      ∀ r, r ≠ sw 200 → r ≠ sw 201 → r ≠ sw 300 → r ≠ sw 301 → r ≠ sw 302 →
        c.finCfg.nreg r = c.nreg r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 h5 => ?_⟩
  all_goals simp only [Config.finCfg, finL, regB, regI, Config.nreg_mk]
  all_goals try simp only [sB, sC, lB, lC, cTB, sw, Nat.reduceAdd, upd_same, ne_eq, upd_other,
    Nat.reduceEqDiff, not_false_eq_true]
  grind

theorem fin_exec (hw : WordsBounded W c) :
    Exec P W fin c c.finCfg 5 :=
  exec_regB finL hw (by simp only [finL, okW, okWI]; grind)

theorem fin_frame (c : Config) : Frame ioBands c c.finCfg 5 := by
  obtain ⟨-, -, -, -, -, ho⟩ := finCfg_val c
  refine frame_regs 5 (fun r hr => ho r ?_ ?_ ?_ ?_ ?_) rfl rfl rfl rfl <;> grind <;>
    grind

/-! ## Task Z -/

set_option maxRecDepth 20000 in
/-- **Task Z: the assembly.** -/
theorem asmTask : AsmTask := by
  rintro ⟨init, κI', hI⟩ ⟨run, κR, hR⟩
  refine ⟨fun sh => init ;; run sh ;; fin, fun D => κI' + κR D + 5,
    fun sh Bs F X Ok hXl hBs hsh => ?_⟩
  intro P W c hw hpre hroom
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, H₀, J₀, N₁₀, N₂₀, hpa₀⟩ := hpre'
  have hpa : PreAt X Ok P c H₀ J₀ N₁₀ N₂₀ := hpa₀
  set K := c.nmem (rd c bSweep 3) + c.nmem (rd c bSweep 4) + 1 with hKd
  set M := F (rd c bSweep 5) + Nat.clog 2 K + 1 with hMd
  set D := rd c bSweep 6 with hDd
  have hM1 : 1 ≤ M := by omega
  have hcost : cost (fun D => κI' + κR D + 5) F P c = (κI' + κR D + 5) * K * M := rfl
  rw [hcost] at hroom ⊢
  have hIK : κI' * K ≤ κI' * K * M := Nat.le_mul_of_pos_right _ hM1
  have hRK : (κI' + κR D + 5) * K * M = κI' * K * M + κR D * K * M + 5 * K * M := by ring
  have hKM : 1 ≤ K * M := by grind
  have hKM5 : 5 ≤ 5 * K * M := by grind
  obtain ⟨c₀, k₀, e₀, hk₀, fr₀, hw₀, hkeep, hEnv⟩ :=
    auto hI sh Bs F X Ok hXl hBs hsh P W c
  have hk₀' : k₀ ≤ κI' * K := hk₀
  have E := hEnv H₀ J₀ N₁₀ N₂₀ hpa
  have hK1 : N₁₀.nChords = c.nmem (rd c bSweep 3) := hpa.2.2.2.2.1.nfAt.1.symm
  have hK2 : N₂₀.nChords = c.nmem (rd c bSweep 4) := hpa.2.2.2.2.2.1.nfAt.1.symm
  have e5 : c₀.nreg (sw 5) = rd c bSweep 5 := auto hkeep 5
  have e6 : c₀.nreg (sw 6) = rd c bSweep 6 := auto hkeep 6
  have hA₀ := fr₀.2.2.2.2.2.2
  obtain ⟨c', k₁, e₁, hk₁, hII, hIFr, hout⟩ := auto hR sh Bs F X Ok P W c₀ J₀ N₁₀ N₂₀
  rw [e5, e6, hK1, hK2] at hk₁
  have hk₁' : k₁ ≤ κR D * K * M := hk₁
  obtain ⟨hOut, s1⟩ := hout
  obtain ⟨f200, f201, f300, f301, f302, fo⟩ := finCfg_val c'
  refine ⟨c'.finCfg, k₀ + (k₁ + 5), e₀ ;; e₁ ;; fin_exec e₁.wb_right, by omega,
    ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun H J N₂ hJ hN₂ hNF₂ => ?_⟩, ?_⟩
  · rw [auto fo, auto hII.hin]
    grind
  · show c.nreg ALLOC ≤ c'.finCfg.nreg (sw 200)
    grind
  · show c'.finCfg.nreg (sw 200) + 5 * c'.finCfg.nreg (sw 201) ≤ c'.finCfg.nreg ALLOC
    rw [f200, f201, auto fo]
    omega
  · show c.nreg ALLOC ≤ c'.finCfg.nreg (sw 300)
    grind
  · show c'.finCfg.nreg (sw 300) + 7 * c'.finCfg.nreg (sw 301) ≤ c'.finCfg.nreg ALLOC
    rw [f300, f301, auto fo]
    omega
  · show c.nreg ALLOC ≤ c'.finCfg.nreg (sw 302)
    rw [f302, auto hII.hin]; have := E.hT; grind
  · show c'.finCfg.nreg (sw 302) + 3 * (2 * c.nmem (rd c bSweep 4)) ≤ c'.finCfg.nreg ALLOC
    rw [f302, auto fo]
    omega
  · show c'.finCfg.nreg (sw 201) ≤ _
    omega
  · show c'.finCfg.nreg (sw 301) ≤ _
    omega
  · have hJJ := junction_unique hpa.1 hJ
    subst hJJ
    obtain ⟨hc, ha, hr, hs⟩ := nf_recs_eq hpa.2.2.2.2.2.1.nfAt hN₂ hpa.2.2.2.2.2.2.2.1 hNF₂
    exact auto out_congr
  · exact frame_ioB (fr₀.trans (frame_ioB ((frame_of_irs hII hIFr).trans (fin_frame c'))))
