module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildPassRam

/-!
# WP-C (BuildNF), RAM part 15: counting the arcs and exit chords of the regions

Three arrays of `R` words at `CA` (arc counts), `CA + R` (chord counts), `CA + 2R` (largest arc
weight) — `regMem` — are filled by:

* `zeroLoop`: all zero;
* `arcCntLoop`: for each arc `j < A` (region `key j = AT[5 j]`, weight `WT[j]`), count it and take
  the maximum of the weights (`cntF`, `wmaxF`);
* `chCntLoop`: for each chord `i < K` (regions `u i = CT[5 i + 3]`, `v i = CT[5 i + 4]`), count it
  once in each of its regions (`cnt2F`).

Registers: `r43200 = R`, `r43201` the counter, `r43202 … r43209` scratch, `r44008 = CA`,
`r44002 = AT`, `r44007 = WT`, `r44001 = CT`, `r43102 = A`, `r43002 = K`, `r43010 = 0`,
`r43011 = 1`, `r43013 = 3`.
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The counts -/

variable {r v a CA R A AT WT K CT : ℕ} {fA fC fW gA gC gW m₀ : ℕ → ℕ}

/-- The items below `n` with key `r`. -/
def lstF (key : ℕ → ℕ) (n r : ℕ) : List ℕ := (List.range n).filter fun j => key j = r

/-- Their number. -/
def cntF (key : ℕ → ℕ) (n r : ℕ) : ℕ := (lstF key n r).length

/-- The largest weight among them. -/
def wmaxF (key w : ℕ → ℕ) (n r : ℕ) : ℕ := ((lstF key n r).map w).foldr max 0

/-- The chords below `n` with a side `r`. -/
def lst2F (u v : ℕ → ℕ) (n r : ℕ) : List ℕ := (List.range n).filter fun i => u i = r ∨ v i = r

/-- Their number. -/
def cnt2F (u v : ℕ → ℕ) (n r : ℕ) : ℕ := (lst2F u v n r).length

theorem lstF_succ (key : ℕ → ℕ) (n r : ℕ) :
    lstF key (n + 1) r = lstF key n r ++ (if key n = r then [n] else []) := by
  unfold lstF
  rw [List.range_succ, List.filter_append]
  grind

theorem lst2F_succ (u v : ℕ → ℕ) (n r : ℕ) :
    lst2F u v (n + 1) r = lst2F u v n r ++ (if u n = r ∨ v n = r then [n] else []) := by
  unfold lst2F
  rw [List.range_succ, List.filter_append]
  grind

theorem cntF_succ (key : ℕ → ℕ) (n r : ℕ) :
    cntF key (n + 1) r = cntF key n r + (if key n = r then 1 else 0) := by
  grind [cntF, lstF_succ]

theorem cnt2F_succ (u v : ℕ → ℕ) (n r : ℕ) :
    cnt2F u v (n + 1) r = cnt2F u v n r + (if u n = r ∨ v n = r then 1 else 0) := by
  grind [cnt2F, lst2F_succ]

theorem foldr_max_append (l : List ℕ) (x : ℕ) :
    (l ++ [x]).foldr max 0 = max (l.foldr max 0) x := by
  induction l with
  | nil => simp
  | cons y l ih => grind

theorem wmaxF_succ (key w : ℕ → ℕ) (n r : ℕ) :
    wmaxF key w (n + 1) r = if key n = r then max (wmaxF key w n r) (w n) else wmaxF key w n r := by
  grind [wmaxF, foldr_max_append, lstF_succ]

/-! ## The three arrays -/

/-- The memory with the three arrays at `CA`. -/
def regMem (m₀ : ℕ → ℕ) (CA R : ℕ) (fA fC fW : ℕ → ℕ) (a : ℕ) : ℕ :=
  if CA ≤ a ∧ a < CA + R then fA (a - CA)
  else if CA + R ≤ a ∧ a < CA + 2 * R then fC (a - (CA + R))
  else if CA + 2 * R ≤ a ∧ a < CA + 3 * R then fW (a - (CA + 2 * R)) else m₀ a

theorem regMem_A (m₀ : ℕ → ℕ) (CA R : ℕ) (fA fC fW : ℕ → ℕ) (hr : r < R) :
    upd (regMem m₀ CA R fA fC fW) (CA + r) v = regMem m₀ CA R (Function.update fA r v) fC fW := by
  grind [regMem]

theorem regMem_C (m₀ : ℕ → ℕ) (CA R : ℕ) (fA fC fW : ℕ → ℕ) (hr : r < R) :
    upd (regMem m₀ CA R fA fC fW) (CA + R + r) v =
      regMem m₀ CA R fA (Function.update fC r v) fW := by
  grind [regMem]

theorem regMem_W (m₀ : ℕ → ℕ) (CA R : ℕ) (fA fC fW : ℕ → ℕ) (hr : r < R) :
    upd (regMem m₀ CA R fA fC fW) (CA + 2 * R + r) v =
      regMem m₀ CA R fA fC (Function.update fW r v) := by
  grind [regMem]

theorem regMem_rdA (m₀ : ℕ → ℕ) (CA R : ℕ) (fA fC fW : ℕ → ℕ) (hr : r < R) :
    regMem m₀ CA R fA fC fW (CA + r) = fA r := by
  grind [regMem]

theorem regMem_rdC (m₀ : ℕ → ℕ) (CA R : ℕ) (fA fC fW : ℕ → ℕ) (hr : r < R) :
    regMem m₀ CA R fA fC fW (CA + R + r) = fC r := by
  grind [regMem]

theorem regMem_rdW (m₀ : ℕ → ℕ) (CA R : ℕ) (fA fC fW : ℕ → ℕ) (hr : r < R) :
    regMem m₀ CA R fA fC fW (CA + 2 * R + r) = fW r := by
  grind [regMem]

theorem regMem_out (m₀ : ℕ → ℕ) (CA R : ℕ) (fA fC fW : ℕ → ℕ)
    (ha : a < CA ∨ CA + 3 * R ≤ a) : regMem m₀ CA R fA fC fW a = m₀ a := by
  grind [regMem]

theorem regMem_congr (m₀ : ℕ → ℕ) (CA R : ℕ)
    (hA : sameBelow R fA gA) (hC : sameBelow R fC gC)
    (hW : sameBelow R fW gW) : regMem m₀ CA R fA fC fW = regMem m₀ CA R gA gC gW := by
  grind [regMem]

/-! ## The programs -/

/-- Zero the three arrays. -/
def zeroLoop : Stmt :=
  .whileLtN 43201 43200 (block [.addN 43202 44008 43201, .storeN 43202 43010,
    .addN 43202 43202 43200, .storeN 43202 43010, .addN 43202 43202 43200, .storeN 43202 43010,
    .addN 43201 43201 43011])

/-- Count the arcs by region and take the largest weight. -/
def arcCntLoop : Stmt :=
  .whileLtN 43201 43102
    (block [.addN 43202 43201 43201, .addN 43202 43202 43202, .addN 43202 43202 43201,
        .addN 43202 43202 44002, .loadN 43203 43202,
        .addN 43204 44008 43203, .loadN 43205 43204, .addN 43205 43205 43011,
        .storeN 43204 43205,
        .addN 43206 44007 43201, .loadN 43207 43206,
        .addN 43208 44008 43200, .addN 43208 43208 43200, .addN 43208 43208 43203,
        .loadN 43209 43208] ;;
      .ifLtN 43209 43207 (.instr (.storeN 43208 43207)) .skip ;;
        .instr (.addN 43201 43201 43011))

/-- One increment of a chord count. -/
def incV : Stmt :=
  block [.addN 43207 44008 43200, .addN 43207 43207 43204, .loadN 43208 43207,
    .addN 43208 43208 43011, .storeN 43207 43208]

/-- Count the chords by side region. -/
def chCntLoop : Stmt :=
  .whileLtN 43201 43002
    (block [.addN 43202 43201 43201, .addN 43202 43202 43202, .addN 43202 43202 43201,
        .addN 43202 43202 44001, .addN 43202 43202 43013, .loadN 43203 43202,
        .addN 43202 43202 43011, .loadN 43204 43202,
        .addN 43205 44008 43200, .addN 43205 43205 43203, .loadN 43206 43205,
        .addN 43206 43206 43011, .storeN 43205 43206] ;;
      .ifLtN 43203 43204 incV (.ifLtN 43204 43203 incV .skip) ;;
        .instr (.addN 43201 43201 43011))

theorem wr_zeroLoop : wrM (fun r => decide (43201 ≤ r ∧ r < 43210)) zeroLoop = true := by decide
theorem wr_arcCntLoop : wrM (fun r => decide (43201 ≤ r ∧ r < 43210)) arcCntLoop = true := by
  decide
theorem wr_chCntLoop : wrM (fun r => decide (43201 ≤ r ∧ r < 43210)) chCntLoop = true := by
  decide

/-- `f` with its first `i` values zeroed. -/
def zU (i : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ := if r < i then 0 else f r

theorem zU_succ (i : ℕ) (f : ℕ → ℕ) : Function.update (zU i f) i 0 = zU (i + 1) f := by
  grind [zU]

set_option hygiene false

local macro "have_X" : tactic => `(tactic| (
    have X := Exec.seq x₁ (Exec.seq x₂ (auto Exec.addN x₂.wb_right 43201 43201 43011))
    refine ⟨_, _, X, ⟨X.wb_right, j + 1, by simp [e1011, e1201], by omega,
      hfe.trans (exec_frameM X (by decide)), by simpa using m₂⟩, ?_⟩
    simp only [upd_same, e1011, e1201]))

local macro "have_r1_2" : tactic => `(tactic| (
    have r1 : e.nreg 44008 = CA := by rwd [hfe.1, hCA]
    have r2 : e.nreg 43200 = R := by rwd [hfe.1, hR]))

local macro "have_r4" : tactic => `(tactic| (
    have r4 : e.nreg 43011 = 1 := by rwd [hfe.1, h1]))

section exec

variable {P : Polygon} {W : ℕ}

/-- **Zeroing the arrays.** -/
theorem zeroLoop_exec (d : Config) (hw : WordsBounded W d)
 (hCA : d.nreg 44008 = CA) (hR : d.nreg 43200 = R) (h0 : d.nreg 43010 = 0)
    (h1 : d.nreg 43011 = 1) (hi : d.nreg 43201 = 0) (hRW : CA + 3 * R ≤ W)
    (hm : d.nmem = regMem m₀ CA R fA fC fW) :
    runs P W zeroLoop d (9 * R + 2) d', WordsBounded W d' ∧
      FrameM (fun r => decide (43201 ≤ r ∧ r < 43210)) d d' ∧
      d'.nmem = regMem m₀ CA R (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  obtain ⟨d', k, e, ⟨hw', i, hi', hiR, hf, hm'⟩, htest⟩ := Exec.whileLtN_potential (b := 43200)
    (fun e => WordsBounded W e ∧ ∃ i, e.nreg 43201 = i ∧ i ≤ R ∧
      FrameM (fun r => decide (43201 ≤ r ∧ r < 43210)) d e ∧
      e.nmem = regMem m₀ CA R (zU i fA) (zU i fC) (zU i fW))
    (fun e => 9 * (R - e.nreg 43201)) (fun e he => he.1)
    (fun e ⟨hwe, i, hie, hiR, hfe, hme⟩ htest => by
      have_r1_2
      have r3 : e.nreg 43010 = 0 := by rwd [hfe.1, h0]
      have_r4
      rw [hie, r2] at htest
      have X : runsEq P W (block [.addN 43202 44008 43201, .storeN 43202 43010,
          .addN 43202 43202 43200, .storeN 43202 43010, .addN 43202 43202 43200,
          .storeN 43202 43010, .addN 43201 43201 43011]) e 7 e',
        e'.nreg 43201 = i + 1 ∧
          e'.nmem = upd (upd (upd e.nmem (CA + i) 0) (CA + R + i) 0) (CA + 2 * R + i) 0 := by
        exec_block <;> grind
      obtain ⟨e', k, x, hk, hi', hm'⟩ := X
      refine ⟨e', k, x, ⟨x.wb_right, i + 1, hi', by omega,
        hfe.trans (auto exec_frameM), ?_⟩, ?_⟩
      · rwd [hm', hme, regMem_A, regMem_C,
          regMem_W, zU_succ, zU_succ, zU_succ]
      · omega)
    ⟨hw, 0, hi, Nat.zero_le _, FrameM.refl _ _, by
      congr 1⟩
  have hiR' : i = R := by
    grind
  subst hiR'
  refine ⟨d', k, e, by omega, hw', hf, ?_⟩
  rw [hm']
  exact regMem_congr _ _ _ (fun r hr => by simp [zU, hr]) (fun r hr => by simp [zU, hr])
    fun r hr => by simp [zU, hr]

end exec

theorem cntF_update (key : ℕ → ℕ) (j : ℕ) :
    Function.update (cntF key j) (key j) (cntF key j (key j) + 1) = cntF key (j + 1) := by
  grind [cntF_succ]

section
variable (key w : ℕ → ℕ) (j : ℕ)

theorem wmaxF_update (hlt : wmaxF key w j (key j) < w j) :
    Function.update (wmaxF key w j) (key j) (w j) = wmaxF key w (j + 1) := by
  grind [wmaxF_succ]

theorem wmaxF_same (hge : ¬ wmaxF key w j (key j) < w j) :
    wmaxF key w j = wmaxF key w (j + 1) := by
  grind [wmaxF_succ]

end

section exec

variable {P : Polygon} {W : ℕ}

/-- **Counting the arcs by region**, with the largest weight. -/
theorem arcCntLoop_exec (d : Config) (hw : WordsBounded W d)
 (hCA : d.nreg 44008 = CA) (hR : d.nreg 43200 = R) (h1 : d.nreg 43011 = 1)
    (hi : d.nreg 43201 = 0) (hA : d.nreg 43102 = A) (hAT : d.nreg 44002 = AT)
    (hWT : d.nreg 44007 = WT) (hRW : CA + 3 * R ≤ W) (hATC : AT + 5 * A ≤ CA) (hWTC : WT + A ≤ CA)
    (hkey : ∀ j, j < A → m₀ (AT + 5 * j) < R)
    (hm : d.nmem = regMem m₀ CA R (fun _ => 0) fC fun _ => 0) :
    runs P W arcCntLoop d (21 * A + 2) d', WordsBounded W d' ∧
      FrameM (fun r => decide (43201 ≤ r ∧ r < 43210)) d d' ∧
      d'.nmem = regMem m₀ CA R (cntF (fun j => m₀ (AT + 5 * j)) A) fC
        (wmaxF (fun j => m₀ (AT + 5 * j)) (fun j => m₀ (WT + j)) A) := by
  obtain ⟨key, hkeydef⟩ : ∃ f : ℕ → ℕ, f = fun j => m₀ (AT + 5 * j) := ⟨_, rfl⟩
  obtain ⟨wt, hwdef⟩ : ∃ f : ℕ → ℕ, f = fun j => m₀ (WT + j) := ⟨_, rfl⟩
  rw [← hkeydef, ← hwdef]
  have hkey' : ∀ j, j < A → key j < R := fun j hj => by rw [hkeydef]; exact hkey j hj
  obtain ⟨d', k, e, ⟨hw', i, hi', hiA, hf, hm'⟩, htest⟩ := Exec.whileLtN_potential (P := P)
    (W := W) (a := 43201) (b := 43102) (body := _)
    (fun e => WordsBounded W e ∧ ∃ i, e.nreg 43201 = i ∧ i ≤ A ∧
      FrameM (fun r => decide (43201 ≤ r ∧ r < 43210)) d e ∧
      e.nmem = regMem m₀ CA R (cntF key i) fC (wmaxF key wt i))
    (fun e => 21 * (A - e.nreg 43201)) (fun e he => he.1)
    (fun e ⟨hwe, j, hje, hjA, hfe, hme⟩ htest => by
      have_r1_2
      have_r4
      have r5 : e.nreg 44002 = AT := by rwd [hfe.1, hAT]
      have r6 : e.nreg 44007 = WT := by rwd [hfe.1, hWT]
      have r7 : e.nreg 43102 = A := by rwd [hfe.1, hA]
      rw [hje, r7] at htest
      have hkj := hkey' j htest
      have mk : e.nmem (AT + 5 * j) = key j := by
        rwd [hme, regMem_out, hkeydef]
      have mc : e.nmem (CA + key j) = cntF key j (key j) := by
        rw [hme, auto regMem_rdA]
      have hcW : cntF key j (key j) + 1 ≤ W := by
        have : cntF key j (key j) ≤ j := by
          exact (List.length_filter_le _ _).trans (by simp)
        omega
      obtain ⟨e₁, k₁, x₁, hk₁, v7, v8, v9, v1, m₁, g₁⟩ : runsEq P W (block [.addN 43202 43201 43201, .addN 43202 43202 43202, .addN 43202 43202 43201,
            .addN 43202 43202 44002, .loadN 43203 43202,
            .addN 43204 44008 43203, .loadN 43205 43204, .addN 43205 43205 43011,
            .storeN 43204 43205,
            .addN 43206 44007 43201, .loadN 43207 43206,
            .addN 43208 44008 43200, .addN 43208 43208 43200, .addN 43208 43208 43203,
            .loadN 43209 43208]) e 15 e₁,
        e₁.nreg 43207 = wt j ∧ e₁.nreg 43208 = CA + 2 * R + key j ∧
          e₁.nreg 43209 = wmaxF key wt j (key j) ∧ e₁.nreg 43201 = j ∧
          e₁.nmem = regMem m₀ CA R (cntF key (j + 1)) fC (wmaxF key wt j) ∧
          (agreesOn r e₁ e, (r < 43202 ∨ 43209 < r)) := by
        exec_block
        all_goals first
          | (config_simp; simp only [r1, r2, r4, r5,
              r6, hje, show j + j + (j + j) + j + AT = AT + 5 * j by omega, mk, mc]; omega)
          | skip
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩ <;> config_simp
        · rwd [r1, r5, r6, r4, hje, show j + j + (j + j) + j + AT = AT + 5 * j by omega, mk,
            upd_other, show e.nmem (WT + j) = wt j by
              rwd [hme, regMem_out, hwdef]]
        · rw [r1, r2, hje, r5, show j + j + (j + j) + j + AT = AT + 5 * j by omega, mk]; omega
        · rw [r1, r2, hje, r5, r4, show j + j + (j + j) + j + AT = AT + 5 * j by omega, mk, mc,
            hme, auto regMem_A, show CA + R + R + key j = CA + 2 * R + key j by omega,
            auto regMem_rdW]
        · rw [hje]
        · rw [r1, r5, r4, hje, show j + j + (j + j) + j + AT = AT + 5 * j by omega, mk, mc,
            hme, auto regMem_A, cntF_update]
        · simp_disch_4
      obtain ⟨e₂, k₂, x₂, hk₂, v1', m₂⟩ : runs P W (.ifLtN 43209 43207 (.instr (.storeN 43208 43207)) .skip) e₁ 2 e₂,
        e₂.nreg = e₁.nreg ∧
          e₂.nmem = regMem m₀ CA R (cntF key (j + 1)) fC (wmaxF key wt (j + 1)) := by
        by_cases hlt : wmaxF key wt j (key j) < wt j
        · refine spec_ifLtN_true (by rwa [v9, v7])
            (spec_instr (Exec.storeN x₁.wb_right _ _) fun _ => ⟨by omega, rfl, ?_⟩)
          rw [v8, v7, m₁, auto regMem_W, auto wmaxF_update]
        · refine spec_ifLtN_false (by rwa [v9, v7]) (spec_skip x₁.wb_right ⟨by omega, rfl, ?_⟩)
          rw [m₁, auto wmaxF_same]
      have e1011 : e₂.nreg 43011 = 1 := by rwd [v1', g₁, r4]
      have e1201 : e₂.nreg 43201 = j := by rw [v1', v1]
      have_X
      omega)
    ⟨hw, 0, hi, Nat.zero_le _, FrameM.refl _ _, by
      rw [hm]; exact regMem_congr _ _ _ (fun r _ => by simp [cntF, lstF]) (fun _ _ => rfl)
        fun r _ => by simp [wmaxF, lstF]⟩
  have hiA' : i = A := by
    grind
  subst hiA'
  exact_d

end exec

theorem cnt2_update_eq (u v : ℕ → ℕ) (i : ℕ) (h : u i = v i) :
    Function.update (cnt2F u v i) (u i) (cnt2F u v i (u i) + 1) = cnt2F u v (i + 1) := by
  grind [cnt2F_succ]

theorem cnt2_update_ne (u v : ℕ → ℕ) (i : ℕ) :
    Function.update (Function.update (cnt2F u v i) (u i) (cnt2F u v i (u i) + 1)) (v i)
      (cnt2F u v i (v i) + 1) = cnt2F u v (i + 1) := by
  grind [cnt2F_succ]

section exec

variable {P : Polygon} {W : ℕ}

theorem incV_exec (e : Config) (hw : WordsBounded W e) (hCA : e.nreg 44008 = CA)
    (hR : e.nreg 43200 = R) (hv : e.nreg 43204 = v) (h1 : e.nreg 43011 = 1)
    (hW : CA + R + v ≤ W) (hc : e.nmem (CA + R + v) + 1 ≤ W) :
    runsEq P W incV e 5 e', e'.nmem = upd e.nmem (CA + R + v) (e.nmem (CA + R + v) + 1) ∧
      (agreesOn r e' e, (r < 43207 ∨ 43208 < r)) := by
  exec_block
  all_goals grind

/-- **Counting the chords by side region.** -/
theorem chCntLoop_exec (d : Config) (hw : WordsBounded W d)
 (hCA : d.nreg 44008 = CA) (hR : d.nreg 43200 = R) (h1 : d.nreg 43011 = 1)
    (h3 : d.nreg 43013 = 3) (hi : d.nreg 43201 = 0) (hK : d.nreg 43002 = K)
    (hCT : d.nreg 44001 = CT) (hRW : CA + 3 * R ≤ W) (hCTC : CT + 5 * K ≤ CA)
    (hu : ∀ i, i < K → m₀ (CT + 5 * i + 3) < R) (hv : ∀ i, i < K → m₀ (CT + 5 * i + 4) < R)
    (hm : d.nmem = regMem m₀ CA R fA (fun _ => 0) fW) :
    runs P W chCntLoop d (26 * K + 2) d', WordsBounded W d' ∧
      FrameM (fun r => decide (43201 ≤ r ∧ r < 43210)) d d' ∧
      d'.nmem = regMem m₀ CA R fA
        (cnt2F (fun i => m₀ (CT + 5 * i + 3)) (fun i => m₀ (CT + 5 * i + 4)) K) fW := by
  obtain ⟨u, hudef⟩ : ∃ f : ℕ → ℕ, f = fun i => m₀ (CT + 5 * i + 3) := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ f : ℕ → ℕ, f = fun i => m₀ (CT + 5 * i + 4) := ⟨_, rfl⟩
  rw [← hudef, ← hvdef]
  have hu' : ∀ i, i < K → u i < R := fun i hi => by rw [hudef]; exact hu i hi
  have hv' : ∀ i, i < K → v i < R := fun i hi => by rw [hvdef]; exact hv i hi
  obtain ⟨d', k, e, ⟨hw', i, hi', hiK, hf, hm'⟩, htest⟩ := Exec.whileLtN_potential (P := P)
    (W := W) (a := 43201) (b := 43002) (body := _)
    (fun e => WordsBounded W e ∧ ∃ i, e.nreg 43201 = i ∧ i ≤ K ∧
      FrameM (fun r => decide (43201 ≤ r ∧ r < 43210)) d e ∧
      e.nmem = regMem m₀ CA R fA (cnt2F u v i) fW)
    (fun e => 26 * (K - e.nreg 43201)) (fun e he => he.1)
    (fun e ⟨hwe, j, hje, hjK, hfe, hme⟩ htest => by
      have_r1_2
      have_r4
      have r3 : e.nreg 43013 = 3 := by rwd [hfe.1, h3]
      have r5 : e.nreg 44001 = CT := by rwd [hfe.1, hCT]
      have r7 : e.nreg 43002 = K := by rwd [hfe.1, hK]
      rw [hje, r7] at htest
      have huj := hu' j htest
      have hvj := hv' j htest
      have mu : e.nmem (CT + 5 * j + 3) = u j := by
        rwd [hme, regMem_out, hudef]
      have mv : e.nmem (CT + 5 * j + 4) = v j := by
        rwd [hme, regMem_out, hvdef]
      have mc : e.nmem (CA + R + u j) = cnt2F u v j (u j) := by
        rw [hme, auto regMem_rdC]
      have hcle : ∀ r, cnt2F u v j r ≤ j := fun r => by
        exact (List.length_filter_le _ _).trans (by simp)
      have hcW : cnt2F u v j (u j) + 1 ≤ W := by have := hcle (u j); omega
      obtain ⟨e₁, k₁, x₁, hk₁, v3, v4, v1, m₁, g₁⟩ : runsEq P W (block [.addN 43202 43201 43201, .addN 43202 43202 43202, .addN 43202 43202 43201,
            .addN 43202 43202 44001, .addN 43202 43202 43013, .loadN 43203 43202,
            .addN 43202 43202 43011, .loadN 43204 43202,
            .addN 43205 44008 43200, .addN 43205 43205 43203, .loadN 43206 43205,
            .addN 43206 43206 43011, .storeN 43205 43206]) e 13 e₁,
        e₁.nreg 43203 = u j ∧ e₁.nreg 43204 = v j ∧ e₁.nreg 43201 = j ∧
          e₁.nmem = regMem m₀ CA R fA
            (Function.update (cnt2F u v j) (u j) (cnt2F u v j (u j) + 1)) fW ∧
          (agreesOn r e₁ e, (r < 43202 ∨ 43209 < r)) := by
        exec_block
        all_goals first
          | (config_simp; simp only [r1, r2, r3, r4, r5,
              hje, show j + j + (j + j) + j + CT + 3 = CT + 5 * j + 3 by omega,
              show CT + 5 * j + 3 + 1 = CT + 5 * j + 4 by omega, mu, mv, mc]; omega)
          | skip
        refine ⟨rfl, ?_, ?_, ?_, ?_, fun r hr => ?_⟩ <;> config_simp
        · rw [r3, r5, hje, show j + j + (j + j) + j + CT + 3 = CT + 5 * j + 3 by omega, mu]
        · rw [r3, r4, r5, hje, show j + j + (j + j) + j + CT + 3 + 1 = CT + 5 * j + 4 by omega,
            mv]
        · rw [hje]
        · rw [r1, r2, r3, r4, r5, hje, show j + j + (j + j) + j + CT + 3 = CT + 5 * j + 3 by omega,
            mu, mc, hme, auto regMem_C]
        · simp_disch_4
      obtain ⟨e₂, k₂, x₂, hk₂, g₂, m₂⟩ : runs P W (.ifLtN 43203 43204 incV (.ifLtN 43204 43203 incV .skip)) e₁ 9 e₂,
        (agreesOn r e₂ e₁, (r < 43207 ∨ 43208 < r)) ∧
          e₂.nmem = regMem m₀ CA R fA (cnt2F u v (j + 1)) fW := by
        have inc : u j ≠ v j → runsEq P W incV e₁ 5 e₂,
          (agreesOn r e₂ e₁, (r < 43207 ∨ 43208 < r)) ∧
            e₂.nmem = regMem m₀ CA R fA (cnt2F u v (j + 1)) fW := fun hne => by
          have hrd : e₁.nmem (CA + R + v j) = cnt2F u v j (v j) := by
            rw [m₁, auto regMem_rdC, Function.update_of_ne (Ne.symm hne)]
          obtain ⟨e₂, k₂, x₂, hk₂, m₂, g₂⟩ := incV_exec e₁ x₁.wb_right (by rwd [g₁, r1]) (by rwd [g₁, r2]) v4
            (by rwd [g₁, r4]) (by omega) (by rw [hrd]; have := hcle (v j); omega)
          refine ⟨e₂, k₂, x₂, hk₂, g₂, ?_⟩
          rw [m₂, hrd, m₁, auto regMem_C, cnt2_update_ne u v j]
        by_cases a1 : u j < v j
        · obtain ⟨e₂, k₂, x₂, hk₂, g₂, m₂⟩ := auto inc
          exact ⟨e₂, _, .ifLtN_true (by rwa [v3, v4]) x₂, by omega, g₂, m₂⟩
        by_cases a2 : v j < u j
        · obtain ⟨e₂, k₂, x₂, hk₂, g₂, m₂⟩ := auto inc
          exact ⟨e₂, _, .ifLtN_false (by rwa [v3, v4])
            (.ifLtN_true (by rwa [v3, v4]) x₂), by omega, g₂, m₂⟩
        · refine ⟨e₁, _, .ifLtN_false (by rwa [v3, v4])
            (.ifLtN_false (by rwa [v3, v4]) (.skip x₁.wb_right)), by omega, fun _ _ => rfl, ?_⟩
          rwd [m₁, cnt2_update_eq]
      have e1011 : e₂.nreg 43011 = 1 := by rwd [g₂, g₁, r4]
      have e1201 : e₂.nreg 43201 = j := by rwd [g₂, v1]
      have_X
      omega)
    ⟨hw, 0, hi, Nat.zero_le _, FrameM.refl _ _, by
      rw [hm]; exact regMem_congr _ _ _ (fun _ _ => rfl) (fun r _ => by simp [cnt2F, lst2F])
        fun _ _ => rfl⟩
  have hiK' : i = K := by
    grind
  subst hiK'
  exact_d
