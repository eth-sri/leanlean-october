module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepPhA

/-!
# Lemma 3.6 (WP-H), preprocessing part 29: phase B (the chords of the book)

* `starStage := frS; iS`: the star chords in two fresh chord arrays (`starStage_exec`);
* `zipStage := zS; spS`: the raw zipper pairs in two fresh arrays (`zipStage_exec`);
* `dedupStage := dSort; 60008 := 60003; dEmit`: the raw pairs sorted and appended without
  repetitions to the chord arrays after the star chords (`dedupStage_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Programs

@[expose] public section

variable {m m' σ rg : ℕ → ℕ} {AB SB A X W NB R A₁ lo A₃ lo' CH1 CH2 nI Z1 Z2 n A₄ : ℕ}
  {P : Polygon} {c c' : Config} {S : Finset ℕ}

theorem RgMem.congr (h : RgMem m AB SB A σ rg)
 (hX : sameBelow X m' m) (hS : SB + A ≤ X) (hA : AB + 5 * A ≤ X) :
    RgMem m' AB SB A σ rg :=
  ⟨fun p hp => by rwd [hX]; exact h.seq p hp, h.σ_lt,
    fun j hj => by rwd [hX]; exact h.reg j hj⟩

/-! ## The star chords -/

/-- **The star chords.** -/
def starStage : Stmt := frS ;; iS

section
variable (hw : WordsBounded W c)
include hw

theorem starStage_exec
    (hM : RgMem c.nmem AB SB A σ rg)
    (hNB : c.nreg 120014 = NB) (h2 : c.nreg 120048 = 2) (hR : c.nmem (NB + 2) = R)
    (hAB : c.nreg 120044 = AB) (hSB : c.nreg 120046 = SB) (hA : c.nreg 120030 = A)
    (h1 : c.nreg 120011 = 1) (hAl : c.nreg 9999 = A₁) (hNBA : NB + 2 < A₁) (hSA : SB + A ≤ A₁)
    (hABA : AB + 5 * A ≤ A₁) (hρR : ∀ p, p < A → rg (σ p) < R)
    (hW : A₁ + R + A + 2 * chCap A ≤ W) :
    runs P W starStage c (46 * A + 23) c',
      PF (fun r => BFR r || BIS r) A₁ c c' ∧ c'.nreg 9999 = A₁ + R + 2 * chCap A ∧
      c'.nreg 110072 = A₁ + R ∧ c'.nreg 110073 = A₁ + R + chCap A ∧
      c'.nreg 110074 = (starList (fun q => rg (σ q)) A).length ∧
      PairsAt c'.nmem (A₁ + R) (A₁ + R + chCap A) (starList (fun q => rg (σ q)) A) := by
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, a9, a60, afr⟩ := auto frS_exec (P := P)
  have K := F₁.1
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, b9, b72, b73, -, b74, pairs⟩ := auto iS_exec (P := P) e₁.wb_right (hM.congr F₁.2.2.1 hSA hABA)
    _ _ _
    _ a60 a9 _ _ _ hρR afr
  refine ⟨c₂, _, e₁ ;; e₂, by omega,
    (F₁.mono (by grind) le_rfl).trans
      (auto F₂.mono), b9, b72, b73, b74, pairs⟩

/-! ## The raw zipper pairs -/

/-- **The raw zipper pairs.** -/
def zipStage : Stmt := zS ;; spS

theorem zipStage_exec {C : Chain} {N : NF} {V : QV}
 (h : ZEnv P W lo C N V c) (hAl : c.nreg 9999 = A₃)
    (hlo : lo ≤ A₃) (hW : A₃ + 2 * zCap V.A + 10 ≤ W) :
    runs P W zipStage c (2 * V.A * (5500 * (V.L + 1) + 410) + 3 * (5500 * (V.L + 1) + 262) + 220) c',
      PF (fun r => BZS r || BSP r) A₃ c c' ∧ c'.nreg 9999 = A₃ + 2 * zCap V.A ∧
      c'.nreg 110293 = A₃ ∧ c'.nreg 110294 = A₃ + zCap V.A ∧
      c'.nreg 110295 = (OracleQ.zipRaw C P.sheared N).length ∧
      PairsAt c'.nmem A₃ (A₃ + zCap V.A) (OracleQ.zipRaw C P.sheared N) ∧ ZEnv P W lo C N V c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, a9, a93, a94, a97, a95, pairs₁, Z₁⟩ :=
    auto zS_exec
  have hA := h.loc.holds.1.A
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, rm₂, o₂, cnt, ⟨pairs₂, mem₂⟩, Z₂⟩ := spS_exec
    e₁.wb_right Z₁ a93 a94 a95 hlo (by grind [emitted])
    (by grind [emitted])
  have hraw : OracleQ.zipRaw C P.sheared N = (emitted (OracleQ.zipSk C P.sheared N) V.A ++
      emitted (OracleQ.zipEk C P.sheared N) V.A) ++ OracleQ.zipSp C P.sheared N := by
    grind [OracleQ.zipRaw]
  refine ⟨c₂, _, e₁ ;; e₂, by omega, (F₁.mono (by grind) le_rfl).trans ?_, by grind,
    by grind, by grind, ?_, ?_, Z₂⟩
  · grind [PF]
  · grind
  · rw [hraw]
    refine PairsAt.append (fun t ht => ?_) pairs₂
    rwd [mem₂, mem₂ _ (by grind [OracleQ.zipSp, OracleQ.zipSpO, emitted])]
    exact pairs₁ t ht

end

/-! ## The global frame -/

/-- **The frame of a phase** relative to a fixed bound `lo` (the allocator at the entry of the
preprocessing): registers outside the bands (and the allocator), real registers outside the
bands, memory below `lo`, output. -/
def GF (S : Finset ℕ) (lo : ℕ) (c c' : Config) : Prop :=
  (agreesOn r c' c, bandOf r ∉ S → r ≠ ALLOC) ∧
    (∀ r, bandOf r ∉ S → c'.rreg r = c.rreg r) ∧ sameBelow lo c'.nmem c.nmem ∧
    sameBelow lo c'.rmem c.rmem ∧ c'.output = c.output

theorem GF.trans {S : Finset ℕ} {lo : ℕ} {c₁ c₂ c₃ : Config} (h₁ : GF S lo c₁ c₂)
    (h₂ : GF S lo c₂ c₃) : GF S lo c₁ c₃ :=
  ⟨fun r a b => (h₂.1 r a b).trans (h₁.1 r a b), fun r a => (h₂.2.1 r a).trans (h₁.2.1 r a),
    fun a ha => (h₂.2.2.1 a ha).trans (h₁.2.2.1 a ha),
    fun a ha => (h₂.2.2.2.1 a ha).trans (h₁.2.2.2.1 a ha), h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem FrameN.gf (h : FrameN S c c')
    (hlo : lo ≤ c.nreg ALLOC) : GF S lo c c' :=
  ⟨h.1, h.2.1, fun a ha => auto h.2.2.1 a, fun a ha => auto h.2.2.2.1 a, h.2.2.2.2⟩

/-- A stage frame with the written registers in the bands (or the allocator), whose real registers
are preserved. -/
theorem PF.gf {B : ℕ → Bool} (h : PF B lo' c c')
    (hB : ∀ r, B r = true → bandOf r ∈ S ∨ r = ALLOC) (hrr : ∀ r, c'.rreg r = c.rreg r)
    (hlo : lo ≤ lo') : GF S lo c c' := by
  refine ⟨fun r hr hra => h.1 r ?_, by grind, fun a ha => auto h.2.2.1 a,
    fun a ha => auto h.2.2.2.1 a, h.2.2.2.2⟩
  grind

/-! ## The deduplication -/

/-- **The sorted, deduplicated zipper pairs after the star chords.** -/
def dedupStage : Stmt := dSort ;; .instr (.copyN 60008 60003) ;; dEmit

theorem dedupStage_exec (hw : WordsBounded W c)
 (h72 : c.nreg 110072 = CH1) (h73 : c.nreg 110073 = CH2)
    (h74 : c.nreg 110074 = nI) (h93 : c.nreg 110293 = Z1) (h94 : c.nreg 110294 = Z2)
    (h95 : c.nreg 110295 = n) (h1 : c.nreg 120011 = 1) (h0 : c.nreg 120012 = 0)
    (hAl : c.nreg 9999 = A₄) (hZ1 : Z1 + n ≤ A₄) (hZ2 : Z2 + n ≤ A₄)
    (hC : CH1 + nI + n ≤ CH2) (hZ : CH2 + nI + n ≤ Z1) (hZ12 : Z1 ≤ Z2)
    (hroom : A₄ + n + SortR.sortCost 20 n ≤ W) :
    runs P W dedupStage c (47 * n + SortR.sortCost 20 n + 25) c',
      (agreesOn r c' c, bandOf r ∉ dBands → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ dBands → c'.rreg r = c.rreg r) ∧
      (∀ a, (a < CH1 + nI ∨ (CH1 + nI + n ≤ a ∧ a < CH2 + nI) ∨ (CH2 + nI + n ≤ a ∧ a < A₄)) →
        c'.nmem a = c.nmem a) ∧
      sameBelow A₄ c'.rmem c.rmem ∧ c'.output = c.output ∧
      A₄ + n ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ A₄ + n + SortR.sortCost 20 n ∧
      c'.nreg 60001 = CH1 ∧ c'.nreg 60002 = CH2 ∧ c'.nreg 60008 = nI ∧
      ∃ D, c'.nreg 60003 = nI + D.length ∧ D.length ≤ n ∧
        PairsAt c'.nmem (CH1 + nI) (CH2 + nI) D ∧ D.Nodup ∧
        ∀ x, x ∈ D ↔ ∃ i, i < n ∧ (c.nmem (Z1 + i), c.nmem (Z2 + i)) = x := by
  have_hAL
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, al1a, al1b, v1, v2, v3, v4, v5, v6, sb1, sb2, hsort, hsurj, hlt⟩ :=
    auto dSort_exec (P := P)
  have hA₄ : c.nreg ALLOC = A₄ := hAl
  have e₂ := Exec.copyN (P := P) e₁.wb_right 60008 60003
  set c₂ := { c₁ with nreg := upd c₁.nreg 60008 (c₁.nreg 60003) } with hc₂
  have R₂ : keeps c₂ c₁ [60008] := by grind
  have g11 : c₁.nreg 120011 = 1 := by
    rwd [F₁.1, h1]
  have g12 : c₁.nreg 120012 = 0 := by
    rwd [F₁.1, h0]
  have hW9 := e₁.wb_right.1 9999
  have hDE : DEnv (c₁.nreg 60007) Z1 Z2 n (fun t => c₁.nmem (c₁.nreg 60007 + t))
      (fun i => c.nmem (Z1 + i)) (fun i => c.nmem (Z2 + i)) c₂ :=
    ⟨by grind, by grind, by grind,
      by grind, by grind,
      ⟨by grind, hlt, fun i hi => auto F₁.2.2.1,
        fun i hi => auto F₁.2.2.1⟩⟩
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, rr₃, cnt₃, pairs₃, mem₃, rm₃, o₃⟩ := auto dEmit_exec (P := P) e₂.wb_right
  set D := emitted (dedupF n (fun i => (c.nmem (Z1 + i), c.nmem (Z2 + i)))
    fun t => c₁.nmem (c₁.nreg 60007 + t)) n with hD
  have hDl : D.length ≤ n := emitted_length_le _ _
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, fun r hr hra => ?_, fun r hr => ?_,
    fun a ha => ?_, fun a ha => by rwd [rm₃, F₁.2.2.2.1],
    by rw [o₃, F₁.2.2.2.2], ?_, ?_, ?_, ?_, ?_, D, ?_, hDl, pairs₃, dedup_nodup hsort,
    fun x => mem_dedup hsurj hlt⟩
  · have h6 : ¬ bandOf r = 6 := by grind
    unfold bandOf at h6
    rw [auto (show ∀ r, BDB r = false → r ≠ 60010 → r ≠ 60003 → r ≠ 60014 → r ≠ 60008 →
      c₃.nreg r = c₁.nreg r by grind) r, F₁.1 r hr hra]
  · rw [auto rr₃ r]
    exact F₁.2.1 r hr
  · rwd [mem₃]
    exact auto F₁.2.2.1 a
  all_goals grind
