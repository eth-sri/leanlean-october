module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvHLoop

/-!
# Down-phase driver, host RAM (D3a), part 8: the contract

`DrvH.hostRamSpec : DrvR.HostRamSpec`.  The program `hostS` (`DownPhaseDrvHProg`): `setupS`
(`setupS_exec`), the arc loop (`arcLoop_exec`), the host handle (`finS_exec`), the copy
(`cpyLoop_exec`) and the padding (`padLoopH_exec`); cost at most `3000`.  The contract quantifies
over every chord list whose normal form is readable at the handle; its host is the one computed,
since the layout determines the chord, arc and region records (`nfAt_recs`, `regHost_congr`).
-/

namespace Chazelle.Core.DrvH

open Machine Programs BuildRam DrvR

@[expose] public section

variable {B r A₀ : ℕ} {N N' : NF}

/-- Lists with the same length and entries are equal. -/
theorem list_ext_getD {α : Type} {l l' : List α} (x : α) (hl : l.length = l'.length)
    (h : ∀ i, i < l.length → l.getD i x = l'.getD i x) : l = l' :=
  auto List.ext_getElem

/-- **The layout determines the records**: two normal forms readable at the same handle have the
same chord, arc and region records. -/
theorem nfAt_recs {m : ℕ → ℕ} (h : NFAt m B N) (h' : NFAt m B N') :
    N.chords = N'.chords ∧ N.arcs = N'.arcs ∧ N.regions = N'.regions := by
  obtain ⟨c0, a0, r0, -, -, hc, ha, hr, -⟩ := h
  obtain ⟨c0', a0', r0', -, -, hc', ha', hr', -⟩ := h'
  refine ⟨list_ext_getD ⟨0, 0, 0, 0, 0⟩ (by omega) fun i hi => ?_,
    list_ext_getD ⟨0, ⟨0, 0⟩, ⟨0, 0⟩⟩ (by omega) fun j hj => ?_,
    list_ext_getD ⟨[], [], 0⟩ (by omega) fun q hq => ?_⟩
  · change N.chord i = N'.chord i
    rcases hx : N.chord i with ⟨x1⟩
    rcases hy : N'.chord i with ⟨y1⟩
    grind
  · change N.arc j = N'.arc j
    rcases hx : N.arc j with ⟨x1, ⟨x2⟩, ⟨x4⟩⟩
    rcases hy : N'.arc j with ⟨y1, ⟨y2⟩, ⟨y4⟩⟩
    grind
  · obtain ⟨a1, a2, a3, -⟩ := hr q hq
    obtain ⟨b1, b2, b3, -⟩ := auto hr' q
    change N.region q = N'.region q
    have harcs : (N.region q).arcs = (N'.region q).arcs :=
      auto list_ext_getD 0
    have hchs : (N.region q).chords = (N'.region q).chords :=
      auto list_ext_getD 0
    rcases hx : N.region q with ⟨x1⟩
    rcases hy : N'.region q with ⟨y1⟩
    grind

/-- `regHost` reads only the chord, arc and region records. -/
theorem regHost_congr (hc : N.chords = N'.chords) (ha : N.arcs = N'.arcs)
    (hr : N.regions = N'.regions) (li : Bool) (n r : ℕ) :
    regHost li n N r = regHost li n N' r := by
  obtain ⟨c, a, g, s, d, o, l⟩ := N
  subst hc ha hr
  rfl

section exec

variable {P : Polygon} {W : ℕ}

/-- **The setup**: constants, bases of the normal form and the record of region `r`. -/
theorem setupS_exec (c : Config) (hw : WordsBounded W c)
    (h00 : c.nreg 215000 = B) (h01 : c.nreg 215001 = r) (hA₀ : c.nreg 9999 = A₀)
    (hB7 : B + 7 < A₀) (hR : c.nmem (B + 5) + 5 * r + 4 < A₀) (hnW : P.n ≤ W)
    (hAW : A₀ + 4 ≤ W) :
    runsEq P W setupS c 33 d, d.nreg 215020 = 1 ∧ d.nreg 215021 = P.n ∧
      d.nreg 215022 = 0 ∧ d.nreg 215023 = 3 ∧ d.nreg 215024 = 2 ∧
      d.nreg 215025 = c.nmem (B + 3) ∧ d.nreg 215026 = c.nmem (B + 4) ∧
      d.nreg 215027 = c.nmem (B + 7) ∧
      d.nreg 215030 = c.nmem (c.nmem (B + 5) + 5 * r) ∧
      d.nreg 215028 = c.nmem (c.nmem (B + 5) + 5 * r + 1) ∧
      d.nreg 215031 = c.nmem (c.nmem (B + 5) + 5 * r + 2) ∧
      d.nreg 215029 = c.nmem (c.nmem (B + 5) + 5 * r + 3) ∧
      d.nreg 215032 = A₀ ∧ d.nreg 215040 = A₀ ∧ d.nreg 215011 = 0 ∧ d.nreg 215012 = 0 ∧
      d.nreg 215041 = 0 ∧ d.nreg 215002 = c.nreg 215002 ∧ d.nreg 9999 = A₀ ∧ d.nmem = c.nmem ∧
      FrameM Ball c d := by
  obtain ⟨d, k, ex, hk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, hm⟩ : runsEq P W setupS c 33 d, d.nreg 215020 = 1 ∧
      d.nreg 215021 = P.n ∧
      d.nreg 215022 = 0 ∧ d.nreg 215023 = 3 ∧ d.nreg 215024 = 2 ∧
      d.nreg 215025 = c.nmem (B + 3) ∧ d.nreg 215026 = c.nmem (B + 4) ∧
      d.nreg 215027 = c.nmem (B + 7) ∧
      d.nreg 215030 = c.nmem (c.nmem (B + 5) + 5 * r) ∧
      d.nreg 215028 = c.nmem (c.nmem (B + 5) + 5 * r + 1) ∧
      d.nreg 215031 = c.nmem (c.nmem (B + 5) + 5 * r + 2) ∧
      d.nreg 215029 = c.nmem (c.nmem (B + 5) + 5 * r + 3) ∧
      d.nreg 215032 = A₀ ∧ d.nreg 215040 = A₀ ∧ d.nreg 215011 = 0 ∧ d.nreg 215012 = 0 ∧
      d.nreg 215041 = 0 ∧ d.nreg 215002 = c.nreg 215002 ∧ d.nreg 9999 = A₀ ∧ d.nmem = c.nmem := by
    unfold setupS
    exec_block
    all_goals try (config_simp; (try simp only [h00, h01, add_5, add_1_1]); omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      config_simp <;> simp only [h00, h01, add_5, add_1_1, hA₀]
  exact ⟨d, k, ex, hk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, hm, exec_frameM ex wrM_setupS⟩


end exec

set_option maxHeartbeats 4000000 in
/-- **D3a: the host RAM.** -/
theorem hostRamSpec : DrvR.HostRamSpec := by
  refine ⟨hostS, 3000, ?_⟩
  intro P W c hw hPre hroom
  obtain ⟨hG, hWn, hli1, -, L, E, hLne, hL, hperm, hsort, hdeg, hNW, hr⟩ := hPre
  have_hAL
  rw [hAL] at hNW hroom
  have hroom' : c.nreg 9999 + 3000 ≤ W := hroom
  have hWn' : 256 * P.n + 16 ≤ W := hWn
  have hn3 := hG.1.1
  have_hQ
  have hqn : P.sheared.n = P.n := shear_n _ _
  have hF :=
    hqn ▸ auto hfacts_of
  generalize hNdef : BuildNF.buildNF P.sheared.interiorModel P.sheared L E = N at hF hNW hr
  generalize hlidef : decide (c.nreg 215002 = 1) = li
  have hliv : c.nreg 215002 = if li then 1 else 0 := by
    grind
  have hN := hNW.nfAt
  obtain ⟨hb7, hbc, hba, hbr, hbra⟩ := Restore.nf_bounds hNW
  obtain ⟨-, -, -, -, -, hNc, hNa, hNr, -⟩ := hN
  -- setup
  obtain ⟨d₁, k₁, e₁, hk₁, s20, s21, s22, s23, s24, s25, s26, s27, s30, s28, s31, s29, s32, s40,
    s11, s12, s41, s02, s99, sm, f₁⟩ := auto setupS_exec (P := P) c hw rfl rfl rfl hb7
    (hbr _ hr)
  have K₁ : Kst P.n li d₁ := ⟨s20, s21, s22, s23, s24, by omega⟩
  have hE₁ : HEnv W P.n N (c.nreg 215001) li (c.nreg 9999) d₁ := by
    refine ⟨K₁, hF, by rw [s30]; exact (hNr _ hr).1, by rw [s31]; exact (hNr _ hr).2.1, s32,
      fun t ht => ?_, fun v hv => ?_, fun j hj => ?_, fun i hi => ?_, by omega, by omega,
      by omega⟩
    all_goals grind [NF.nRegions, NF.nChords]
  have hB₁ : Buf P.n (c.nreg 9999) [] d₁ := ⟨ItemsAt.nil _ _, by omega,
    by omega, by rw [s12]; rfl⟩
  -- the arc loop
  obtain ⟨d₂, k₂, e₂, hk₂, B₂, E₂, m₂, f₂⟩ := auto arcLoop_exec (P := P) d₁ e₁.wb_right
  have hK20 : (walkItems li P.n N (c.nreg 215001)).length ≤ 20 := by
    have := pre_length_le li P.n N (c.nreg 215001) (N.region (c.nreg 215001)).arcs.length
    rw [pre_full] at this
    have := hF.hA
    omega
  generalize hxs : walkItems li P.n N (c.nreg 215001) = xs at B₂ hK20
  -- the host handle
  obtain ⟨d₃, k₃, e₃, hk₃, v10, vm₃, v80, v82, v81, v83, v84, f₃⟩ := auto finS_exec (P := P) d₂
    e₂.wb_right E₂.K B₂.2.1 B₂.2.2.1 E₂.tR
  have K₃ := auto E₂.K.frame
  have I₃ : ItemsAt d₃.nmem (c.nreg 9999) xs := B₂.1.congr fun a h1 h2 => by
    rwd [vm₃, Machine.upd_other]
  -- the copy
  obtain ⟨d₄, k₄, e₄, hk₄, I₄, w82, m₄, f₄⟩ := auto cpyLoop_exec (P := P) d₃ e₃.wb_right K₃ I₃
    (by rwd [f₃.1, B₂.2.2.1])
  -- the padding
  have p20 : d₄.nreg 215020 = 1 := by rwd [f₄.1, K₃.one]
  have p99 : d₄.nreg 9999 = c.nreg 9999 := by
    rwd [f₄.1, f₃.1, f₂.1, s99]
  have e₅ := auto padLoopH_exec (P := P) (6 * xs.length + 1) d₄ e₄.wb_right
  have ex : Exec P W hostS c { d₄ with nreg := upd d₄.nreg 9999 (d₄.nreg 215082) }
      (k₁ + (k₂ + (k₃ + (k₄ + (3 * (6 * xs.length + 1) + 2))))) :=
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅
  have fA := exec_frameM ex wrM_hostS
  have fR := exec_frameM2 ex wrM2_hostS
  have g₄ := f₄.1
  have a99 : (upd d₄.nreg 9999 (d₄.nreg 215082)) 9999 = c.nreg 9999 + 6 * xs.length + 1 := by
    grind
  have a10 : (upd d₄.nreg 9999 (d₄.nreg 215082)) 215010 = c.nreg 9999 + 3 * xs.length := by
    grind
  have a11 : (upd d₄.nreg 9999 (d₄.nreg 215082)) 215011 = xs.length := by
    rwd [Machine.upd_other, g₄, f₃.1, B₂.2.2.1]
  have a12 : (upd d₄.nreg 9999 (d₄.nreg 215082)) 215012 = ptsLen P.n xs := by
    rwd [Machine.upd_other, g₄, f₃.1, B₂.2.2.2]
  have hmem : sameBelow (c.nreg 9999) d₄.nmem c.nmem := fun a ha => by
    rw [auto m₄ a, vm₃, auto Machine.upd_other, m₂ a ha, sm]
  have hHB : d₄.nmem (c.nreg 9999 + 3 * xs.length) = xs.length := by
    rw [auto m₄, vm₃, Machine.upd_same]
  refine ⟨_, _, ex, by grind, ⟨fun q hq hq' => fA.1 q ?_,
    fun L' E' hLne' hL' hperm' hsort' hNA' => ?_⟩,
    ⟨fun q hq hqA => fA.1 q ?_, fun q _ => fR q rfl, hmem, fun a _ => by grind,
      fA.2.2.2, by grind⟩⟩
  · simp only [bandOf, bDownDrv] at hq
    simp only [Ball, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  · have hrec := nfAt_recs hNA' hNW.nfAt
    have hH : regHost li P.sheared.n (BuildNF.buildNF P.sheared.interiorModel P.sheared L' E')
        (c.nreg 215001) = if li then xs else xs.reverse := by
      rw [regHost_congr hrec.1 hrec.2.1 hrec.2.2, hqn, ← hxs]; rfl
    dsimp only
    rw [hlidef, hH]
    have hl : (if li then xs else xs.reverse).length = xs.length := by split_ifs <;> simp
    simp only [hAL, a99, a10, a11, a12, hl]
    refine ⟨by omega, by omega, auto hostAt_of, trivial, ?_⟩
    rw [hqn]
    split_ifs
    · rfl
    · exact (ptsLen_reverse P.n xs).symm
  grind
