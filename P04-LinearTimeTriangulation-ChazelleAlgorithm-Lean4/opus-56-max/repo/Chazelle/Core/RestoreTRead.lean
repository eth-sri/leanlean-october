module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTEnv

/-!
# WP-E, the candidate test on the RAM, part 4: reading the normal form

The candidate test reads the arcs and the exit chords of its region from the normal form (handle
in `83001`, region in `83002`) with the readers of `SweepPrimNF`.

* `nf_bounds`: the words of a normal form readable below `E` lie below `E`.
* `callB`: a copy block followed by a statement with a `Meets … {bLocate}` contract.
* `tRegLen`, `tRegItem`, `tChordF`, `tArcF`: the reads under the run invariant.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim NFLoc

/-! ## Addresses of a normal form -/

variable {E b₁ p₂ t v B K f tr ir jr : ℕ} {m : ℕ → ℕ}

/-- A word reached through the sum of two pointers (the second one below the bound) that robustly
holds a value lies below the bound. -/
theorem robust_addr3' (hp₂ : p₂ < E)
    (h : Robust E m fun m' => m' (m' b₁ + m' p₂ + t) = v) : m b₁ + m p₂ + t < E := by
  have_hb₁

/-- **The words of a normal form readable below `E`** lie below `E`. -/
theorem nf_bounds {N : NF} (h : NFWithin m B E N) :
    B + 7 < E ∧
    (∀ i, i < N.nChords → m (B + 3) + 5 * i + 4 < E) ∧
    (∀ j, j < N.arcs.length → m (B + 4) + 5 * j + 4 < E) ∧
    (∀ r, r < N.nRegions → m (B + 5) + 5 * r + 4 < E) ∧
    (∀ r, r < N.nRegions → ∀ t, t < (N.region r).arcs.length →
      m (B + 7) + m (m (B + 5) + 5 * r + 1) + t < E) ∧
    (∀ r, r < N.nRegions → ∀ t, t < (N.region r).chords.length →
      m (B + 7) + m (m (B + 5) + 5 * r + 3) + t < E) := by
  have hB := robust_addr fun m' hm' => (h m' hm').2.2.2.2.1
  have hreg : ∀ r, r < N.nRegions → m (B + 5) + 5 * r + 4 < E := fun r hr => by
    have_robust_addr2
  refine ⟨by omega, fun i hi => ?_, fun j hj => ?_, hreg, fun r hr t ht => ?_,
    fun r hr t ht => ?_⟩
  · have_robust_addr2_2
  · have_robust_addr2_3
  · have hp := hreg r hr
    exact auto robust_addr3' _
      (v := (N.region r).arcs.getD t 0) fun m' hm' => by
        have := ((h m' hm').2.2.2.2.2.2.2.1 r hr).2.2.2.1 t ht
        grind
  · have hp := hreg r hr
    exact auto robust_addr3' _
      (v := (N.region r).chords.getD t 0) fun m' hm' => by
        have_h
        grind

/-! ## Calls of the readers -/

/-- **A copy block followed by a statement of band `bLocate`.** -/
theorem callB {p : Stmt} {Pre : Polygon → ℕ → Config → Prop}
    {Post : Polygon → Config → Config → Prop}
    (hp : Meets p {bLocate} Pre Post fun _ _ => K)
    (l : List (ℕ × ℕ)) (hd : ∀ q ∈ l, ∀ r ∈ l, q.1 ≠ r.2) (hnd : (l.map Prod.fst).Nodup)
    (hl : ∀ q ∈ l, 50000 ≤ q.1 ∧ q.1 < 60000)
    {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c)
    (hPre : ∀ c₁ : Config, (∀ q ∈ l, c₁.nreg q.1 = c.nreg q.2) →
      (agreesOn r c₁ c, r ∉ l.map Prod.fst) → c₁.nmem = c.nmem → Pre P W c₁)
    (hroom : c.nreg ALLOC + K ≤ W) :
    ∃ c₁ c' k, (∀ q ∈ l, c₁.nreg q.1 = c.nreg q.2) ∧
      (agreesOn r c₁ c, r ∉ l.map Prod.fst) ∧ c₁.nmem = c.nmem ∧
      Exec P W (block (copies l) ;; p) c c' k ∧ k ≤ l.length + K ∧ Post P c₁ c' ∧
      Frame primBands c c' k := by
  obtain ⟨c₁, e₁, h1, h2, h3, h4, h5⟩ := auto copies_exec (P := P) l c
  obtain ⟨c', k, e, hk, hpost, hf⟩ := auto hp P W c₁ e₁.wb_right
  refine ⟨c₁, c', l.length + k, h1, h2, h4, e₁ ;; e, by grind, hpost, ?_⟩
  grind

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- **The length of a list of region `83002`**: `f = 0` its arcs, `f = 2` its exit chords. -/
def tRegLen (f : ℕ) : Stmt := block (copies [(50200, 83001), (50201, 83002)]) ;; regRd f

set_option hygiene false

local macro "have_hb_3" : tactic => `(tactic| (
    have hb := nf_bounds hN
    have hAW : c₀.nreg ALLOC ≤ W := (hI.hA.trans (hI.hw.1 ALLOC))))

local macro "have_q0" : tactic => `(tactic| (
    have q0 := h1 (50200, 83001) (by simp)))

local macro "refine_c_3" : tactic => `(tactic| (
    refine ⟨c', k, ex, by omega, ?_, hI.prim ex.wb_right hf'⟩))

theorem tRegLen_exec (hf : f = 0 ∨ f = 2) (hE : TGood P W M N c₀)
    (hI : TInv W c₀ c) (hroom : c.nreg ALLOC + 11 ≤ W) :
    ∃ c' k, Exec P W (tRegLen f) c c' k ∧ k ≤ 13 ∧
      c'.nreg 50210 = rrFld (N.region (c₀.nreg 83002)) f ∧
      TStep W c₀ c c' k := by
  have hN := hI.nfWithin hE
  have hNA := hN.holds
  have hr := hE.hr
  have r02 := auto hI.hin 83002
  have_hb_3
  obtain ⟨c₁, c', k, h1, -, hm1, ex, hk, hpost, hf⟩ := callB (regRd_meets (f := f)
    (by omega)) [(50200, 83001), (50201, 83002)]
    (by simp) (by simp) (by grind) hI.hw (fun c₁ h1 _ hm => by
      grind [NFRdOK]) hroom
  have_q0
  have q1 := h1 (50201, 83002) (by simp)
  refine ⟨c', k, ex, by omega, ?_, hI.prim ex.wb_right hf⟩
  rw [auto hpost N _ (by rwa [q1, r02]), q1, r02]

/-- **Item `t` (register `tr`) of a list of region `83002`**: `f = 1` its arcs, `f = 3` its exit
chords. -/
def tRegItem (f tr : ℕ) : Stmt :=
  block (copies [(50200, 83001), (50201, 83002), (50202, tr)]) ;; nfLst f

theorem nfLst_meets (f : ℕ) : Meets (nfLst f) {bLocate}
    (fun _ W c => NFLstOK f W c)
    (fun _ c c' => c'.nreg 50210 =
      c.nmem (c.nmem (c.nreg 50200 + 7) + nfVal 5 5 f c + c.nreg 50202))
    (fun _ _ => 17) := by
  intro P W c hw h _
  obtain ⟨c'⟩ := nfLst_exec (P := P) f c hw h
  grind

theorem tRegItem_exec (hf : f = 1 ∨ f = 3) (htr : InR tr) (hE : TGood P W M N c₀)
    (hI : TInv W c₀ c)
    (ht : c.nreg tr < if f = 1 then (N.region (c₀.nreg 83002)).arcs.length
      else (N.region (c₀.nreg 83002)).chords.length)
    (hroom : c.nreg ALLOC + 17 ≤ W) :
    ∃ c' k, Exec P W (tRegItem f tr) c c' k ∧ k ≤ 20 ∧
      c'.nreg 50210 = (if f = 1 then (N.region (c₀.nreg 83002)).arcs
        else (N.region (c₀.nreg 83002)).chords).getD (c.nreg tr) 0 ∧
      TStep W c₀ c c' k := by
  have hN := hI.nfWithin hE
  have hr := hE.hr
  have r02 := auto hI.hin 83002
  have_hb_3
  obtain ⟨c₁, c', k, h1, -, hm1, ex, hk, hpost, hf'⟩ := callB (nfLst_meets f)
    [(50200, 83001), (50201, 83002), (50202, tr)]
    (by grind)
    (by grind) (by grind) hI.hw (fun c₁ h1 _ hm => by
      unfold NFLstOK NFRdOK nfVal
      rw [hm, h1 (50200, 83001) (by simp), h1 (50201, 83002) (by simp), h1 (50202, tr) (by simp), r02]
      rcases hf with rfl | rfl
      all_goals grind) hroom
  refine_c_3
  rw [hpost]
  unfold nfVal
  rw [hm1, h1 (50200, 83001) (by simp), h1 (50201, 83002) (by simp), h1 (50202, tr) (by simp), r02]
  have hR := hN.holds.2.2.2.2.2.2.2.1 _ hr
  rcases hf with rfl | rfl
  all_goals grind

/-- **Field `f` of chord `i` (register `ir`).** -/
def tChordF (f ir : ℕ) : Stmt := block (copies [(50200, 83001), (50201, ir)]) ;; chordRd f

section
variable (hf : f < 5)
include hf

theorem tChordF_exec (hir : InR ir) (hE : TGood P W M N c₀)
    (hI : TInv W c₀ c) (hi : c.nreg ir < N.nChords) (hroom : c.nreg ALLOC + 11 ≤ W) :
    ∃ c' k, Exec P W (tChordF f ir) c c' k ∧ k ≤ 13 ∧
      c'.nreg 50210 = crFld (N.chord (c.nreg ir)) f ∧
      TStep W c₀ c c' k := by
  have hN := hI.nfWithin hE
  have hNA := hN.holds
  have_hb_3
  obtain ⟨c₁, c', k, h1, -, hm1, ex, hk, hpost, hf'⟩ := callB (chordRd_meets hf)
    [(50200, 83001), (50201, ir)]
    (by grind)
    (by simp) (by grind) hI.hw (fun c₁ h1 _ hm => by
      grind [NFRdOK]) hroom
  have_q0
  have q1 := h1 (50201, ir) (by simp)
  refine_c_3
  rw [auto hpost N _ (by rwa [q1]), q1]

/-- **Field `f` of arc `j` (register `jr`).** -/
def tArcF (f jr : ℕ) : Stmt := block (copies [(50200, 83001), (50201, jr)]) ;; arcRd f

theorem tArcF_exec (hjr : InR jr) (hE : TGood P W M N c₀)
    (hI : TInv W c₀ c) (hj : c.nreg jr < N.arcs.length) (hroom : c.nreg ALLOC + 11 ≤ W) :
    ∃ c' k, Exec P W (tArcF f jr) c c' k ∧ k ≤ 13 ∧
      c'.nreg 50210 = arFld (N.arc (c.nreg jr)) f ∧
      TStep W c₀ c c' k := by
  have hN := hI.nfWithin hE
  have hNA := hN.holds
  have_hb_3
  obtain ⟨c₁, c', k, h1, -, hm1, ex, hk, hpost, hf'⟩ := callB (arcRd_meets hf)
    [(50200, 83001), (50201, jr)]
    (by grind)
    (by simp) (by grind) hI.hw (fun c₁ h1 _ hm => by
      have_q0
      grind [NFRdOK]) hroom
  have_q0
  have q1 := h1 (50201, jr) (by simp)
  refine_c_3
  grind
