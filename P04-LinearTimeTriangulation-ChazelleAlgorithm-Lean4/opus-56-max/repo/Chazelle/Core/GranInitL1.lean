module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranInitHdr

/-!
# WP-F, init part 7: the chord arrays and the worklist

* `chLoop`: for every chord record `i < K`: `live i := 1`, `s0 i := up`, `s1 i := dn`
  (`chLoop_exec`);
* `stkLoop`: `stk t := t` for `t < K + D K` (`stkLoop_exec`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

variable {P : Polygon} {W K CB : ℕ} {d : Dm} {chords : ℕ → CRec} {c₀ c : Config}

/-- One chord record (`r70 = i`, `r71 = CB + 5 i`, `r76 = 5`). -/
def chBody : Stmt := block [.addN 90072 90030 90070, .constN 90073 1, .storeN 90072 90073,
  .addN 90074 90071 90020, .loadN 90075 90074, .addN 90072 90031 90070, .storeN 90072 90075,
  .addN 90074 90074 90019, .loadN 90075 90074, .addN 90072 90032 90070, .storeN 90072 90075,
  .addN 90071 90071 90076, .addN 90070 90070 90019]

/-- The chord loop. -/
def chLoop : Stmt := block [.constN 90070 0, .copyN 90071 90013, .constN 90076 5] ;;
  .whileLtN 90070 90010 chBody

/-- Registers written by the init loops. -/
def Binit (r : ℕ) : Bool := decide (90070 ≤ r ∧ r < 90100)

attribute [grind =] Binit

theorem wrS_chLoop : wrS Binit chLoop = true := by decide

/-- The chord-loop invariant. -/
structure ChI (W K CB : ℕ) (d : Dm) (chords : ℕ → CRec) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 90070 ≤ K
  ptr : c.nreg 90071 = CB + 5 * c.nreg 90070
  c76 : c.nreg 90076 = 5
  regs : ∀ r, Binit r = false → c.nreg r = c₀.nreg r
  live : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + u) = 1
  s0 : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oS0 + u) = (chords u).up
  s1 : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oS1 + u) = (chords u).dn
  mem : ∀ a, (a < d.b0 ∨ d.b0 + d.oNd0 ≤ a) → c.nmem a = c₀.nmem a

set_option maxHeartbeats 1000000 in
theorem chBody_exec
    (hI : ChI W K CB d chords c₀ c) (hB : Bases c₀ d) (hK : d.K = K)
    (h10 : c₀.nreg 90010 = K) (h19 : c₀.nreg 90019 = 1) (h20 : c₀.nreg 90020 = 3)
    (hrec : ∀ i, i < K → c₀.nmem (CB + 5 * i + 3) = (chords i).up ∧
      c₀.nmem (CB + 5 * i + 4) = (chords i).dn)
    (hCB : CB + 5 * K ≤ d.b0) (hW : d.b0 + d.oEnd ≤ W) (ht : c.nreg 90070 < K) :
    ∃ c' k, Exec P W chBody c c' k ∧ ChI W K CB d chords c₀ c' ∧ k ≤ 13 ∧
      c'.nreg 90070 = c.nreg 90070 + 1 := by
  obtain ⟨hw, hi, hp, h76, hr, hl, hs0⟩ := hI
  obtain ⟨y1, y2, y3, y4, y5, y6, -⟩ := d.lay
  have yN : d.oNd0 = 3 * d.K := rfl
  have b30 : c.nreg 90030 = d.b0 := by rwd [hr, hB.bLive]
  have b31 : c.nreg 90031 = d.b0 + d.oS0 := by rwd [hr, hB.bS0]
  have b32 : c.nreg 90032 = d.b0 + d.oS1 := by rwd [hr, hB.bS1]
  have c19 : c.nreg 90019 = 1 := by grind
  have c20 : c.nreg 90020 = 3 := by grind
  obtain ⟨rup⟩ := hrec _ ht
  have mup : c.nmem (CB + 5 * c.nreg 90070 + 3) = (chords (c.nreg 90070)).up := by
    grind
  have mdn : c.nmem (CB + 5 * c.nreg 90070 + 4) = (chords (c.nreg 90070)).dn := by
    grind
  have hEnd : d.oNd0 ≤ d.oEnd := by dm_simp; omega
  have v2 : upd (upd c.nmem (d.b0 + c.nreg 90070) 1) (d.b0 + d.oS0 + c.nreg 90070)
      (chords (c.nreg 90070)).up (CB + 5 * c.nreg 90070 + 3 + 1) = (chords (c.nreg 90070)).dn := by
    grind
  exec_block
  all_goals try (have : d.oNd0 ≤ d.oEnd := hEnd; omega)
  all_goals try (config_simp; simp only [b30, b31, b32, c19, c20, hp, h76]; omega)
  refine ⟨⟨by assumption, ?_, ?_, ?_, fun r hr' => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun a ha => ?_⟩, by omega, ?_⟩ <;>
    config_simp <;> simp only [b30, b31, b32, c19, c20, hp, h76, show upd c.nmem (d.b0 + c.nreg 90070) 1 (CB + 5 * c.nreg 90070 + 3) =
      (chords (c.nreg 90070)).up by
                        grind] <;>
    (try simp only [v2])
  · omega
  · omega
  · have := hr r hr'
    simp only [Binit, decide_eq_false_iff_not] at hr'
    simp only [upd]
    grind
  · config_simp at hu; simp only [c19] at hu
    by_cases hui : u = c.nreg 90070
    · subst hui
      rwd [Machine.upd_other, Machine.upd_other]
      simp [upd]
    · rwd [Machine.upd_other, Machine.upd_other,
        Machine.upd_other]
      exact auto hl u
  · config_simp at hu; simp only [c19] at hu
    by_cases hui : u = c.nreg 90070
    · grind
    · grind
  · by_cases hui : u = c.nreg 90070
    · grind
    · grind
  · grind

theorem chLoop_exec
    (hw : WordsBounded W c₀) (hB : Bases c₀ d) (hK : d.K = K)
    (h10 : c₀.nreg 90010 = K) (h13 : c₀.nreg 90013 = CB) (h19 : c₀.nreg 90019 = 1)
    (h20 : c₀.nreg 90020 = 3)
    (hrec : ∀ i, i < K → c₀.nmem (CB + 5 * i + 3) = (chords i).up ∧
      c₀.nmem (CB + 5 * i + 4) = (chords i).dn)
    (hCB : CB + 5 * K ≤ d.b0) (hW : d.b0 + d.oEnd ≤ W) (hW5 : 5 ≤ W) :
    runs P W chLoop c₀ (15 * K + 5) c',
      (∀ u, u < K → c'.nmem (d.b0 + u) = 1 ∧ c'.nmem (d.b0 + d.oS0 + u) = (chords u).up ∧
        c'.nmem (d.b0 + d.oS1 + u) = (chords u).dn) ∧
      (∀ a, (a < d.b0 ∨ d.b0 + d.oNd0 ≤ a) → c'.nmem a = c₀.nmem a) ∧
      FrameS Binit c₀ c' := by
  suffices hh : ∃ c' k, Exec P W chLoop c₀ c' k ∧ k ≤ 15 * K + 5 ∧
      (∀ u, u < K → c'.nmem (d.b0 + u) = 1 ∧ c'.nmem (d.b0 + d.oS0 + u) = (chords u).up ∧
        c'.nmem (d.b0 + d.oS1 + u) = (chords u).dn) ∧
      (∀ a, (a < d.b0 ∨ d.b0 + d.oNd0 ≤ a) → c'.nmem a = c₀.nmem a) by
    obtain_c_9
    exact ⟨c', k, e, h1, h2, h3, exec_frameS e wrS_chLoop⟩
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.constN 90070 0, .copyN 90071 90013,
      .constN 90076 5]) c₀ 3 c₁,
    ChI W K CB d chords c₀ c₁ ∧ c₁.nreg 90070 = 0 := by
    exec_block
    · omega
    · omega
    · refine ⟨rfl, ⟨by assumption, by grind, by grind, ?_, by grind, by grind, by grind,
        by grind, by grind⟩, ?_⟩
      all_goals grind
  obtain ⟨q, q0⟩ := q
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (P := P) (a := 90070) (b := 90010)
    (body := chBody) (ChI W K CB d chords c₀) (fun c => K - c.nreg 90070) 13 (fun _ h => h.wb)
    (fun c I ht => by
      have t : c.nreg 90070 < K := by grind [ChI.regs]
      obtain ⟨c'⟩ := auto chBody_exec (P := P)
      grind) q
  have hK' : c'.nreg 90070 = K := by
    rw [auto I'.regs 90010, h10] at hx; have := I'.i_le; omega
  refine ⟨c', _, e₁ ;; e, ?_, by grind [ChI.live, ChI.s0, ChI.s1], I'.mem⟩
  omega

/-! ## The worklist -/

/-- One stack entry (`r70 = t`). -/
def stkBody : Stmt := block [.addN 90072 90043 90070, .storeN 90072 90070, .addN 90070 90070 90019]

/-- `stk t := t` for `t < K + D K` (`r77`). -/
def stkLoop : Stmt := block [.constN 90070 0, .addN 90077 90010 90026] ;;
  .whileLtN 90070 90077 stkBody

theorem wrS_stkLoop : wrS Binit stkLoop = true := by decide

/-- The stack-loop invariant. -/
structure StkI (W : ℕ) (d : Dm) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  t_le : c.nreg 90070 ≤ d.cap
  cap : c.nreg 90077 = d.cap
  regs : ∀ r, Binit r = false → c.nreg r = c₀.nreg r
  stk : ∀ u, u < c.nreg 90070 → c.nmem (d.b0 + d.oStk + u) = u
  mem : ∀ a, (a < d.b0 + d.oStk ∨ d.b0 + d.oTmp ≤ a) → c.nmem a = c₀.nmem a

theorem stkLoop_exec
    (hw : WordsBounded W c₀) (hB : Bases c₀ d) (h10 : c₀.nreg 90010 = d.K)
    (h26 : c₀.nreg 90026 = d.D * d.K) (h19 : c₀.nreg 90019 = 1) (hW : d.b0 + d.oEnd ≤ W) :
    runs P W stkLoop c₀ (5 * d.cap + 4) c', (∀ u, u < d.cap → c'.nmem (d.b0 + d.oStk + u) = u) ∧
      (∀ a, (a < d.b0 + d.oStk ∨ d.b0 + d.oTmp ≤ a) → c'.nmem a = c₀.nmem a) ∧
      FrameS Binit c₀ c' := by
  suffices hh : ∃ c' k, Exec P W stkLoop c₀ c' k ∧ k ≤ 5 * d.cap + 4 ∧
      (∀ u, u < d.cap → c'.nmem (d.b0 + d.oStk + u) = u) ∧
      (∀ a, (a < d.b0 + d.oStk ∨ d.b0 + d.oTmp ≤ a) → c'.nmem a = c₀.nmem a) by
    obtain_c_9
    exact ⟨c', k, e, h1, h2, h3, exec_frameS e wrS_stkLoop⟩
  obtain ⟨y1, y2, y3, y4, -⟩ := d.lay
  have hcap : d.cap = d.K + d.D * d.K := rfl
  obtain ⟨c₁, k₁, e₁, hk₁, q, q0⟩ : runsEq P W (block [.constN 90070 0,
      .addN 90077 90010 90026]) c₀ 2 c₁,
    StkI W d c₀ c₁ ∧ c₁.nreg 90070 = 0 := by
    exec_block
    · omega
    · grind
    · refine ⟨rfl, ⟨by assumption, ?_, ?_, by grind, by grind, by grind⟩, ?_⟩
      all_goals grind
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (P := P) (a := 90070)
    (body := stkBody) (StkI W d c₀) (fun c => d.cap - c.nreg 90070) 3 (fun _ h => h.wb)
    (fun c I ht => by
      obtain ⟨hwc, hle, hc77, hr, hs⟩ := I
      rw [hc77] at ht
      have b43 : c.nreg 90043 = d.b0 + d.oStk := by rwd [hr, hB.bStk]
      have c19 : c.nreg 90019 = 1 := by grind
      exec_block
      · omega
      · grind
      · refine ⟨⟨by assumption, ?_, ?_, by grind, by grind, by grind⟩, by omega,
          ?_⟩
        all_goals grind) q
  have hfull : c'.nreg 90070 = d.cap := by rw [I'.cap] at hx; have := I'.t_le; omega
  refine ⟨c', _, e₁ ;; e, ?_, fun u hu => auto I'.stk u, I'.mem⟩
  omega
