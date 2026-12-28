module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepArr

/-!
# Lemma 3.6 (WP-H), preprocessing part 7: the inner (star) chords

The spine position `p < A` is the arc `σ p` (the arc-sequence table), of region `ρ p`.

* `fpos ρ p`: the first spine position of the region of `p`; `starOf ρ p`: the star chord
  `(fpos ρ p, p)` when it is not a spine edge; `starList ρ A`: the inner chords
  (`emitted (starOf ρ) A`), and their properties (`starList_nodup`, `mem_starList`).
* `frS`: the table `FR[r]` of the first spine position of each region, by stores in decreasing
  order of positions (`frS_exec`);
* `iS`: the allocation of the two chord arrays (capacity `3 A + 5` each) and the emission of the
  star chords into them (`iS_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK
@[expose] public section

/-! ## The star chords -/

variable {ρ σ rg : ℕ → ℕ} {A p W AB SB NB R A₀ FR : ℕ} {c d : Config} {P : Polygon}

/-- The first spine position with the region of `p`. -/
noncomputable def fpos (ρ : ℕ → ℕ) (p : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨p, rfl⟩ : ∃ q, ρ q = ρ p)

theorem fpos_spec (ρ : ℕ → ℕ) (p : ℕ) :
    ρ (fpos ρ p) = ρ p ∧ fpos ρ p ≤ p ∧ ∀ q, ρ q = ρ p → fpos ρ p ≤ q := by
  classical
  unfold fpos
  refine ⟨by grind, Nat.find_min' _ rfl, fun q hq => ?_⟩
  exact Nat.find_min' _ hq

open Classical in
/-- The star chord of spine position `p`. -/
noncomputable def starOf (ρ : ℕ → ℕ) (p : ℕ) : Option (ℕ × ℕ) :=
  if fpos ρ p + 2 ≤ p then some (fpos ρ p, p) else none

/-- **The inner chords.** -/
noncomputable def starList (ρ : ℕ → ℕ) (A : ℕ) : List (ℕ × ℕ) := emitted (starOf ρ) A

theorem mem_starList {c : ℕ × ℕ} :
    c ∈ starList ρ A ↔ c.2 < A ∧ c.1 = fpos ρ c.2 ∧ fpos ρ c.2 + 2 ≤ c.2 := by
  unfold starList
  rw [mem_emitted]
  constructor
  · grind [starOf]
  · rintro ⟨h1, h2⟩
    refine ⟨c.2, h1, ?_⟩
    grind [starOf]

/-- Emitted pairs whose second component is the index have no repetition. -/
theorem emitted_nodup {φ : ℕ → Option (ℕ × ℕ)} (h : ∀ i x, φ i = some x → x.2 = i) (n : ℕ) :
    (emitted φ n).Nodup := by
  refine List.Nodup.filterMap (fun a a' b hb hb' => ?_) List.nodup_range
  rw [← h a b hb, ← h a' b hb']

theorem starList_nodup (ρ : ℕ → ℕ) (A : ℕ) : (starList ρ A).Nodup :=
  emitted_nodup (fun i x hx => by
    unfold starOf at hx; grind) A

theorem starList_length (ρ : ℕ → ℕ) (A : ℕ) : (starList ρ A).length ≤ A :=
  emitted_length_le _ A

/-- **The star chords are complete**: every spine position is its region's first, or joined to it
by a star chord or a spine edge. -/
theorem starList_complete (ρ : ℕ → ℕ) (hp : p < A) :
    fpos ρ p = p ∨ (fpos ρ p, p) ∈ starList ρ A ∨ p = fpos ρ p + 1 := by
  grind [mem_starList, fpos_spec]

/-! ## The region of a spine position -/

/-- `110065 := ρ p` for the spine position `p` in `110063`: `AB[5 SB[p]]` (scratch `110064`). -/
def rgS : Stmt :=
  block [.addN 110064 120046 110063, .loadN 110064 110064, .addN 110065 110064 110064,
    .addN 110065 110065 110065, .addN 110065 110065 110064, .addN 110065 110065 120044,
    .loadN 110065 110065]

/-- The memory facts of the arc and sequence tables. -/
structure RgMem (m : ℕ → ℕ) (AB SB A : ℕ) (σ rg : ℕ → ℕ) : Prop where
  seq : ∀ p, p < A → m (SB + p) = σ p
  σ_lt : ∀ p, p < A → σ p < A
  reg : ∀ j, j < A → m (AB + 5 * j) = rg j

theorem rgS_exec (hwd : WordsBounded W d)
 (hM : RgMem d.nmem AB SB A σ rg) (hAB : d.nreg 120044 = AB)
    (hSB : d.nreg 120046 = SB) (hp : d.nreg 110063 = p) (hpA : p < A) (hSW : SB + A ≤ W)
    (hAW : AB + 5 * A ≤ W) :
    runsEq P W rgS d 7 d',
      FrameB (fun r => decide (r = 110064 ∨ r = 110065)) d d' ∧ d'.nreg 110065 = rg (σ p) := by
  have hσ := hM.σ_lt p hpA
  have hs := hM.seq p hpA
  have hr := hM.reg (σ p) hσ
  obtain ⟨d', k, e, hk, v⟩ : runsEq P W rgS d 7 d', d'.nreg 110065 = rg (σ p) := by
    exec_block
    all_goals grind
  exact ⟨d', k, e, hk, auto exec_frameB, v⟩

/-! ## The first position of each region -/

/-- The body: `p := A - 1 - i`, address `FR + ρ p`, value `p`. -/
def frBody : Stmt :=
  block [.subN 110063 120030 120011, .subN 110063 110063 110069] ;;
    rgS ;; block [.addN 110067 110060 110065, .copyN 110066 110063]

/-- **The table of first positions** at the allocator (`110060`), `R` words (`R` in `110061`). -/
def frS : Stmt :=
  block [.addN 110062 120014 120048, .loadN 110061 110062, .copyN 110060 9999,
      .addN 9999 9999 110061] ;;
    scatS 110069 120030 120011 110067 110066 frBody

/-- The registers written by `frS`. -/
def BFR (r : ℕ) : Bool := decide (r = 9999) || decide (110060 ≤ r ∧ r ≤ 110069)

attribute [grind =] BFR

set_option hygiene false

local macro "have_hMd" : tactic => `(tactic| (
    have hMd : RgMem d.nmem AB SB A σ rg := ⟨fun p hp => by
        rwd [hJ.2, m₁]; exact hM.seq p hp, hM.σ_lt,
      fun j hj => by rwd [hJ.2, m₁]; exact hM.reg j hj⟩))

local macro "have_g44" : tactic => `(tactic| (
    have g44 : d.nreg 120044 = AB := by rwd [hJ.1, show c₁.nreg 120044 = AB by grind]
    have g46 : d.nreg 120046 = SB := by rwd [hJ.1, show c₁.nreg 120046 = SB by grind]))

section
variable (hw : WordsBounded W c) (hM : RgMem c.nmem AB SB A σ rg)
include hw hM

theorem frS_exec
    (hNB : c.nreg 120014 = NB)
    (h2 : c.nreg 120048 = 2) (hR : c.nmem (NB + 2) = R) (hAB : c.nreg 120044 = AB)
    (hSB : c.nreg 120046 = SB) (hA : c.nreg 120030 = A) (h1 : c.nreg 120011 = 1)
    (hAl : c.nreg 9999 = A₀) (hNBA : NB + 2 < A₀) (hSA : SB + A ≤ A₀) (hABA : AB + 5 * A ≤ A₀)
    (hρR : ∀ p, p < A → rg (σ p) < R) (hW : A₀ + R + A ≤ W) :
    runs P W frS c (16 * A + 8) c', PF BFR A₀ c c' ∧ c'.nreg 9999 = A₀ + R ∧
      c'.nreg 110060 = A₀ ∧
      ∀ p, p < A → c'.nmem (A₀ + rg (σ p)) = fpos (fun q => rg (σ q)) p := by
  set ρ : ℕ → ℕ := fun q => rg (σ q) with hρ
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, m₁, rr₁, rm₁⟩ : runsEq P W (block [.addN 110062 120014 120048,
      .loadN 110061 110062, .copyN 110060 9999, .addN 9999 9999 110061]) c 4 c₁,
    c₁.nreg = upd (upd (upd (upd c.nreg 110062 (NB + 2)) 110061 R) 110060 A₀) 9999 (A₀ + R) ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  have hr₁ : agreesOn r c₁ c, BFR r = false := fun r hr => by
    rw [n₁]; grind
  have v60 : c₁.nreg 110060 = A₀ := by rw [n₁]; config_simp
  have v30 : c₁.nreg 120030 = A := by grind
  have v11 : c₁.nreg 120011 = 1 := by grind
  let K : ℕ → Bool := fun r => decide (r = 110060) || decide (r = 120044) || decide (r = 120046) ||
    decide (r = 120030) || decide (r = 120011)
  let J := JK c₁ K A₀
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, mm₂, rm₂, o₂, -⟩ := scatS_exec (P := P) (W := W)
    (ri := 110069) (rn := 120030) (r1 := 120011) (ra := 110067) (rv := 110066) (body := frBody)
    (B := fun r => decide (110063 ≤ r ∧ r ≤ 110067)) (by decide) (by decide) (by decide)
    (by decide) (by decide) J A₀
    (fun d d' hJ hr hm => JK.stable (rs := [110069]) (fun r hr' => by
      simp only [K, Bool.or_eq_true, decide_eq_true_eq] at hr'
      rcases hr' with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide) hJ
      (fun r a b => hr r a (by simpa using b)) hm)
    (n := A) (κ := 12) (fun i => A₀ + ρ (A - 1 - i)) (fun i => A - 1 - i) (by omega)
    (fun i d hi hJ hwd hri => by
      have g60 : d.nreg 110060 = A₀ := by rwd [hJ.1, v60]
      have_g44
      have g30 : d.nreg 120030 = A := by rwd [hJ.1, v30]
      have g11 : d.nreg 120011 = 1 := by rwd [hJ.1, v11]
      have_hMd
      obtain ⟨d₁, k₁', e₁', hk₁', n₁', -⟩ : runsEq P W (block [.subN 110063 120030 120011, .subN 110063 110063 110069]) d 2 d₁,
        d₁.nreg = upd d.nreg 110063 (A - 1 - i) ∧ True := by
        exec_block
        grind
      have f₁' : keeps d₁ d [110063] := fun r hr => by
        rw [n₁']; grind
      obtain ⟨d₂, k₂', e₂', hk₂', f₂', v₂'⟩ := auto rgS_exec (P := P) e₁'.wb_right (p := A - 1 - i)
        (by rw [(auto exec_frameB e₁' (B := fun r => decide (r = 110063))).2.2.1]; omega) _
        _ (by rw [n₁']; config_simp)
      obtain ⟨d₃, k₃', e₃', hk₃', v67, v66⟩ : runsEq P W (block [.addN 110067 110060 110065, .copyN 110066 110063]) d₂ 2 d₃,
        d₃.nreg 110067 = A₀ + ρ (A - 1 - i) ∧ d₃.nreg 110066 = A - 1 - i := by
        have a63 : d₂.nreg 110063 = A - 1 - i := by rwd [f₂'.1, n₁']; config_simp
        have w₂ := e₂'.wb_right
        exec_block
        all_goals grind
      exact ⟨d₃, _, e₁' ;; e₂' ;; e₃', by omega, auto exec_frameB (e₁' ;; e₂' ;; e₃'), v67, v66⟩)
    e₁.wb_right (JK.refl _ _ _) v30 v11 (by omega)
  refine ⟨c₂, _, e₁ ;; e₂, by nlinarith, ⟨fun r hr => ?_, fun r hr => ?_, fun a ha => ?_,
    by grind⟩, ?_, ?_, fun p hp => ?_⟩
  · simp only [BFR, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
    rw [auto r₂ r (by simp; omega)]; exact hr₁ r (by simp [BFR]; omega)
  · rw [rr₂ r (by simp only [BFR, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr ⊢; omega),
      rr₁]
  · rw [mm₂, auto scat_below _ ha, m₁]
  · rwd_r₂
  · rwd [r₂, v60]
  · -- the last store at the region of `p` is that of its first position
    obtain ⟨hf1, hf2⟩ := fpos_spec ρ p
    set q := fpos ρ p
    have hq : q < A := by omega
    have := auto scat_at (m := c₁.nmem) (g := fun i => A₀ + ρ (A - 1 - i)) (f := fun i => A - 1 - i)
      (n := A) (i := A - 1 - q)
    rw [show A - 1 - (A - 1 - q) = q by omega, hf1] at this
    rw [mm₂, this]

/-! ## The emission of the star chords -/

/-- The body: the region of `p`, its first position `f = FR[ρ p]`, the flag `f + 2 ≤ p`. -/
def iBody : Stmt :=
  .instr (.copyN 110063 110079) ;;
    rgS ;; block [.addN 110070 110060 110065, .loadN 110076 110070, .copyN 110077 110063,
        .addN 110071 110076 120011] ;;
      .ifLtN 110071 110063 (.instr (.constN 110078 1)) (.instr (.constN 110078 0))

/-- The capacity of the chord arrays. -/
def chCap (A : ℕ) : ℕ := 3 * A + 5

/-- **The inner chords**: two chord arrays of capacity `3 A + 5` at the allocator (bases `110072`,
`110073`, capacity `110080`), and the star chords emitted into them (count `110074`). -/
def iS : Stmt :=
  block [.copyN 110072 9999, .addN 110073 120030 120030, .addN 110073 110073 120030,
      .constN 110071 5, .addN 110073 110073 110071, .copyN 110080 110073,
      .addN 110073 110073 110072, .addN 9999 110073 110080, .constN 110074 0] ;;
    emitS 110079 120030 120011 110078 110076 110077 110072 110073 110074 110075 iBody

/-- The registers written by `iS`. -/
def BIS (r : ℕ) : Bool := decide (r = 9999) || decide (110063 ≤ r ∧ r ≤ 110080)

attribute [grind =] chCap BIS

theorem iS_exec
    (hAB : c.nreg 120044 = AB)
    (hSB : c.nreg 120046 = SB) (hA : c.nreg 120030 = A) (h1 : c.nreg 120011 = 1)
    (hFR : c.nreg 110060 = FR) (hAl : c.nreg 9999 = A₀) (hSA : SB + A ≤ A₀) (hABA : AB + 5 * A ≤ A₀)
    (hFRA : FR + R ≤ A₀) (hρR : ∀ p, p < A → rg (σ p) < R)
    (hfr : ∀ p, p < A → c.nmem (FR + rg (σ p)) = fpos (fun q => rg (σ q)) p)
    (hW : A₀ + 2 * chCap A ≤ W) :
    runs P W iS c (30 * A + 15) c', PF BIS A₀ c c' ∧
      c'.nreg 9999 = A₀ + 2 * chCap A ∧ c'.nreg 110072 = A₀ ∧ c'.nreg 110073 = A₀ + chCap A ∧
      c'.nreg 110080 = chCap A ∧
      c'.nreg 110074 = (starList (fun q => rg (σ q)) A).length ∧
      PairsAt c'.nmem A₀ (A₀ + chCap A) (starList (fun q => rg (σ q)) A) := by
  set ρ : ℕ → ℕ := fun q => rg (σ q) with hρ
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, m₁, rr₁⟩ : runsEq P W (block [.copyN 110072 9999,
      .addN 110073 120030 120030, .addN 110073 110073 120030, .constN 110071 5,
      .addN 110073 110073 110071, .copyN 110080 110073, .addN 110073 110073 110072,
      .addN 9999 110073 110080, .constN 110074 0]) c 9 c₁,
    c₁.nreg = upd (upd (upd (upd (upd (upd c.nreg 110072 A₀) 110073 (A₀ + chCap A)) 110071 5)
        110080 (chCap A)) 9999 (A₀ + 2 * chCap A)) 110074 0 ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    unfold chCap at hW ⊢
    exec_block
    · grind
    · grind
    all_goals grind
  have hr₁ : agreesOn r c₁ c, BIS r = false := fun r hr => by
    simp only [BIS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
    rw [n₁]; grind
  have v72 : c₁.nreg 110072 = A₀ := by rw [n₁]; config_simp
  have v73 : c₁.nreg 110073 = A₀ + chCap A := by rw [n₁]; config_simp
  have v74 : c₁.nreg 110074 = 0 := by rw [n₁]; config_simp
  have v80 : c₁.nreg 110080 = chCap A := by rw [n₁]; config_simp
  have v9 : c₁.nreg 9999 = A₀ + 2 * chCap A := by rw [n₁]; config_simp
  have v30 : c₁.nreg 120030 = A := by grind
  have v11 : c₁.nreg 120011 = 1 := by grind
  let K : ℕ → Bool := fun r => decide (r = 110060) || decide (r = 120044) || decide (r = 120046) ||
    decide (r = 120011)
  let J := JK c₁ K A₀
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, cnt₂, pr₂, mm₂, rm₂, o₂, -⟩ := emitS_exec (P := P) (W := W)
    (ri := 110079) (rn := 120030) (r1 := 120011) (rf := 110078) (rv1 := 110076) (rv2 := 110077)
    (rR1 := 110072) (rR2 := 110073) (rc := 110074) (rt := 110075) (body := iBody)
    (B := fun r => decide (110063 ≤ r ∧ r ≤ 110071) || decide (110076 ≤ r ∧ r ≤ 110078))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (R1 := A₀) (c₀ := 0) J
    (fun d d' hJ hr hm => auto JK.stable (rs := [110079, 110074, 110075]) (fun r hr' => by
      simp only [K, Bool.or_eq_true, decide_eq_true_eq] at hr'
      rcases hr' with ((rfl | rfl) | rfl) | rfl <;> decide) hJ
      fun r a b => hr r a (by simp at b; omega) (by simp at b; omega) (by simp at b; omega))
    (n := A) (κ := 20) (starOf ρ)
    (fun i d hi hJ hwd hri => by
      have g60 : d.nreg 110060 = FR := by rwd [hJ.1, show c₁.nreg 110060 = FR by grind]
      have_g44
      have_hMd
      have e₀ := Exec.copyN (P := P) hwd 110063 110079
      set d₀ := { d with nreg := upd d.nreg 110063 (d.nreg 110079) } with hd₀
      obtain ⟨d₂, k₂', e₂', hk₂', f₂', v₂'⟩ := auto rgS_exec (P := P) e₀.wb_right
      have hρl : ρ i < R := hρR i hi
      have hρl' := hρR i hi
      have hfp : d₂.nmem (FR + ρ i) = fpos ρ i := by
        rwd [f₂'.2.2.1, show d₀.nmem = d.nmem from rfl, hJ.2, m₁]; grind
      have a60 : d₂.nreg 110060 = FR := by grind
      have a63 : d₂.nreg 110063 = i := by grind
      have a11 : d₂.nreg 120011 = 1 := by
        rwd [f₂'.1, (show ∀ r, r ≠ 110063 → d₀.nreg r = d.nreg r by grind) _ (by decide), hJ.1, v11]
      have hfi := (fpos_spec ρ i).2.1
      have w₂ := e₂'.wb_right
      obtain ⟨d₃, k₃', e₃', hk₃'⟩ : runsEq P W (block [.addN 110070 110060 110065, .loadN 110076 110070, .copyN 110077 110063,
            .addN 110071 110076 120011]) d₂ 4 d₃,
        d₃.nreg 110076 = fpos ρ i ∧ d₃.nreg 110077 = i ∧ d₃.nreg 110071 = fpos ρ i + 1 ∧
          d₃.nreg 110063 = i := by
        exec_block
        all_goals grind
      have hcase : runs P W (.ifLtN 110071 110063 (.instr (.constN 110078 1))
          (.instr (.constN 110078 0))) d₃ 3 d₄,
        d₄.nreg 110078 = (if fpos ρ i + 2 ≤ i then 1 else 0) ∧
          keeps d₄ d₃ [110078] := by
        by_cases h : fpos ρ i + 2 ≤ i
        · exact ⟨_, _, auto .ifLtN_true _ (auto Exec.constN e₃'.wb_right 110078 1), by grind⟩
        · exact ⟨_, _, auto .ifLtN_false _ (Exec.constN e₃'.wb_right 110078 0 (Nat.zero_le _)), by grind⟩
      obtain ⟨d₄, k₄', e₄', hk₄'⟩ := hcase
      have ex : Exec P W iBody d d₄ _ := e₀ ;; e₂' ;; e₃' ;; e₄'
      refine ⟨d₄, _, ex, by omega, exec_frameB ex (by decide), fun hn => ?_, fun x hx => ?_⟩
      · unfold starOf at hn
        grind
      · unfold starOf at hx
        grind)
    e₁.wb_right (JK.refl _ _ _) v30 v11 v72 v73 v74
    (by grind) (by grind)
  rw [Nat.zero_add] at cnt₂
  simp only [Nat.add_zero] at pr₂
  refine ⟨c₂, _, e₁ ;; e₂, by nlinarith, ⟨by grind, by grind, by grind,
    by grind, by grind⟩, ?_, ?_, ?_, ?_, cnt₂, pr₂⟩
  · grind
  all_goals grind
