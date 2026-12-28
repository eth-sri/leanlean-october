module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepRot

/-!
# Lemma 3.6 (WP-H), preprocessing part 23: the planar map of the book in memory

`mapS`: from the chord arrays of a valid book, the dart arrays (tails, keys, opposite darts), the
darts sorted by (tail, key), the first positions, the rotation and the three handle words; the
result is robustly a planar map (`PlanarMapAt`) whose graph is the book graph (`mapS_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleBook OracleBook.BookData

@[expose] public section

variable {B : BookData} {m s : ℕ → ℕ} {Bh VT ROT W E A₀ rb rn A n OPP r CH1 CH2 : ℕ} {P : Polygon}
  {c : Config}

/-- **The planar map from the arrays.** -/
theorem planar_of_mem (hV : B.Valid)
    (hsd : SortedDarts (2 * B.E) (fun d => View.tail B.N (B.view d))
      (fun d => View.key B.N (B.view d)) s)
    (hvt : ∀ d, d < 2 * B.E → m (VT + d) = View.tail B.N (B.view d))
    (hop : ∀ d, d < 2 * B.E → m (VT + 4 * B.E + d) = oppN d)
    (hrot : ∀ t, t < 2 * B.E → m (ROT + s t) = rotN (2 * B.E) (fun d => View.tail B.N (B.view d)) s t)
    (h0 : m Bh = VT + 4 * B.E) (h1 : m (Bh + 1) = ROT) (h2 : m (Bh + 2) = VT) :
    PlanarMapAt m Bh B.N B.E ∧ memGraph m Bh B.N B.E = OracleQ.bookGraph B := by
  refine ⟨planarMapAt_of_arrays hV (by grind) (fun d hd => ?_) (by grind), auto memGraph_eq⟩
  obtain ⟨t, ht, rfl⟩ := hsd.surj d hd
  rw [h1, hrot t ht, ← auto rot_eq_csucc]

/-! ## The set-up blocks -/

/-- The dart arrays at the allocator: `VT` (`60050`), `VT + 2 E` (`60051`), `VT + 4 E`
(`60052`); the allocator grows by `6 E`. -/
def vtS : Stmt :=
  block [.copyN 60050 9999, .addN 60051 60050 60037, .addN 60051 60051 60037,
    .addN 60052 60051 60037, .addN 60052 60052 60037, .addN 9999 60052 60037,
    .addN 9999 9999 60037]

section
variable (hw : WordsBounded W c)
include hw

theorem vtS_exec
    (hE : c.nreg 60037 = E) (hA : c.nreg 9999 = A₀) (hW : A₀ + 6 * E ≤ W) :
    runsEq P W vtS c 7 c',
      FrameB (fun r => decide (r = 60050 ∨ r = 60051 ∨ r = 60052 ∨ r = 9999)) c c' ∧
      c'.rreg = c.rreg ∧ c'.nreg 60050 = A₀ ∧ c'.nreg 60051 = A₀ + 2 * E ∧ c'.nreg 60052 = A₀ + 4 * E ∧
      c'.nreg 9999 = A₀ + 6 * E := by
  suffices H : ∃ c' k, Exec P W vtS c c' k ∧ k = 7 ∧ c'.rreg = c.rreg ∧
      c'.nreg 60050 = A₀ ∧ c'.nreg 60051 = A₀ + 2 * E ∧ c'.nreg 60052 = A₀ + 4 * E ∧
      c'.nreg 9999 = A₀ + 6 * E by
    obtain ⟨c', k, ex, hk, rr, a, b, d, e⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, rr, a, b, d, e⟩
  exec_block
  · grind
  all_goals grind

/-- The inputs of the sort of the darts. -/
def sortPrep : Stmt :=
  block [.copyN 60004 60050, .copyN 60005 60051, .addN 60006 60037 60037, .copyN 60060 60006]

theorem sortPrep_exec
    (hE : c.nreg 60037 = E) (h50 : c.nreg 60050 = VT) (h51 : c.nreg 60051 = VT + 2 * E)
    (hW : 2 * E ≤ W) :
    runsEq P W sortPrep c 4 c',
      FrameB (fun r => decide ((60004 ≤ r ∧ r ≤ 60006) ∨ r = 60060)) c c' ∧
      c'.nreg 60004 = VT ∧ c'.nreg 60005 = VT + 2 * E ∧ c'.nreg 60006 = 2 * E ∧
      c'.nreg 60060 = 2 * E := by
  suffices H : ∃ c' k, Exec P W sortPrep c c' k ∧ k = 4 ∧
      c'.nreg 60004 = VT ∧ c'.nreg 60005 = VT + 2 * E ∧ c'.nreg 60006 = 2 * E ∧
      c'.nreg 60060 = 2 * E by
    obtain ⟨c', k, ex, hk, a, b, d, e⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, a, b, d, e⟩
  exec_block
  all_goals grind

/-- Allocate `n` (register `rn`) words, base into `rb`. -/
def allocS (rb rn : ℕ) : Stmt := block [.copyN rb 9999, .addN 9999 9999 rn]

theorem allocS_exec
    (hrb : rb ≠ 9999) (hA : c.nreg 9999 = A) (hn : c.nreg rn = n) (hrn : rn ≠ rb) (hW : A + n ≤ W) :
    runsEq P W (allocS rb rn) c 2 c',
      FrameB (fun r => decide (r = rb ∨ r = 9999)) c c' ∧ c'.rreg = c.rreg ∧ c'.nreg rb = A ∧
      c'.nreg 9999 = A + n := by
  suffices H : ∃ c' k, Exec P W (allocS rb rn) c c' k ∧ k = 2 ∧ c'.rreg = c.rreg ∧
      c'.nreg rb = A ∧ c'.nreg 9999 = A + n by
    obtain ⟨c', k, ex, hk, rr, a, b⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex (by simp [allocS, block, wr, wrOK]), rr, a, b⟩
  exec_block
  all_goals grind

/-- The three handle words (`OPP`, `ROT`, `VT`) at the allocator; the handle into `60071`. -/
def hdS : Stmt :=
  block [.copyN 60071 9999, .addN 9999 9999 120048, .addN 9999 9999 120011, .storeN 60071 60052,
    .addN 60072 60071 120011, .storeN 60072 60062, .addN 60072 60072 120011, .storeN 60072 60050]

theorem hdS_exec
    (hA : c.nreg 9999 = A) (h1 : c.nreg 120011 = 1) (h2 : c.nreg 120048 = 2)
    (h52 : c.nreg 60052 = OPP) (h62 : c.nreg 60062 = ROT) (h50 : c.nreg 60050 = VT)
    (hW : A + 3 ≤ W) :
    runsEq P W hdS c 8 c', keeps c' c [60071, 60072, 9999] ∧
      c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output ∧
      c'.nmem = upd (upd (upd c.nmem A OPP) (A + 1) ROT) (A + 2) VT ∧
      c'.nreg 60071 = A ∧ c'.nreg 9999 = A + 3 := by
  exec_block
  all_goals grind

end

/-! ## The map stage -/

/-- **The planar map of the book.** -/
def mapS : Stmt :=
  vtS ;; passesS 6 ;; sortPrep ;; sortCore ;; allocS 60061 60034 ;;
    fpS ;; allocS 60062 60060 ;; rotS ;; hdS

/-- The registers kept by `mapS`. -/
def MPres (r : ℕ) : Prop :=
  (60000 ≤ r ∧ r < 70000 ∧ (r < 60004 ∨ (60008 ≤ r ∧ r ≤ 60015) ∨ r = 60034 ∨ r = 60037 ∨
    60080 ≤ r)) ∨ (bandOf r ≠ 3 ∧ bandOf r ≠ 6 ∧ bandOf r ≠ 11 ∧ r ≠ 9999)

attribute [grind =] MPres

theorem MPres_not (h : MPres r) : ¬ ((60004 ≤ r ∧ r ≤ 60007) ∨ (60016 ≤ r ∧ r ≤ 60033) ∨
    (60035 ≤ r ∧ r ≤ 60036) ∨ (60038 ≤ r ∧ r ≤ 60079) ∨ r = 9999) := by
  grind

theorem b6_ne (hr : (decide (bandOf r = 6) || decide (r = 9999)) = false) :
    r ≠ 9999 ∧ (r < 60000 ∨ 70000 ≤ r) := by
  grind

set_option maxHeartbeats 2000000 in
theorem mapS_exec (hw : WordsBounded W c)
    (hV : B.Valid) (hN : c.nreg 60034 = B.N) (hI : c.nreg 60008 = B.I.length)
    (h1r : c.nreg 60001 = CH1) (h2r : c.nreg 60002 = CH2) (hone : c.nreg 120011 = 1)
    (htwo : c.nreg 120048 = 2) (hE : c.nreg 60037 = B.E) (hAl : c.nreg 9999 = A₀)
    (hP : PairsAt c.nmem CH1 CH2 (B.I ++ B.O)) (hC1 : CH1 + (B.I ++ B.O).length ≤ A₀)
    (hC2 : CH2 + (B.I ++ B.O).length ≤ A₀)
    (hroom : A₀ + 10 * B.E + SortR.sortCost 20 (2 * B.E) + B.N + 3 ≤ W) (hNW : 2 * B.N + 2 ≤ W) :
    runs P W mapS c (400 * B.E + SortR.sortCost 20 (2 * B.E) + 100) c',
      FrameN dBands c c' ∧ A₀ ≤ c'.nreg ALLOC ∧
      c'.nreg ALLOC ≤ A₀ + 10 * B.E + SortR.sortCost 20 (2 * B.E) + B.N + 3 ∧
      c'.nreg 60071 + 3 = c'.nreg ALLOC ∧
      (agreesOn r c' c, MPres r) ∧
      Robust (c'.nreg ALLOC) c'.nmem (fun m => PlanarMapAt m (c'.nreg 60071) B.N B.E ∧
        memGraph m (c'.nreg 60071) B.N B.E = OracleQ.bookGraph B) := by
  have_hAL
  set E := B.E with hEdef
  set N := B.N with hNdef
  have hLE : E = N + (B.I ++ B.O).length := by
    grind [E]
  -- 1. the dart arrays
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, rr₁, v50, v51, v52, v99⟩ :=
    auto vtS_exec (P := P)
  have K₁ : agreesOn r c₁ c, MPres r := by grind
  have mp : ∀ r, (r = 60001 ∨ r = 60002 ∨ r = 60008 ∨ r = 60034 ∨ r = 60037) → MPres r :=
    by grind
  have mq : ∀ r, (r = 120011 ∨ r = 120048) → MPres r :=
    by grind
  have DE : DartEnv N B.I.length CH1 CH2 A₀ E A₀ (B.I ++ B.O) c₁ :=
    { rN := by grind
      rI := by grind
      r1 := by grind
      r2 := by grind
      one := by grind
      two := by grind
      rV := v50
      rK := v51
      rO := v52
      rE := by grind
      pairs := by grind
      hE := hLE
      hC1 := hC1
      hC2 := hC2
      hlo := le_rfl
      ends := fun t ht => by
        rcases List.mem_append.1 (getD_mem ht) with h | h
        · have := hV.2.2.2.1 _ h; unfold ChordOK at this; omega
        · have := hV.2.2.2.2.1 _ h; unfold ChordOK at this; omega
      hI := by simp }
  -- 2. the passes
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, D₂, m₂, rm₂, o₂, J₂⟩ :=
    auto passesS_exec (P := P) e₁.wb_right le_rfl DE hNW
  have arrs := fun d (hd : d < 2 * E) => auto darts_of B
  have K₂ : agreesOn r c₂ c₁, MPres r := by grind
  -- 3. the inputs of the sort
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, w4, w5, w6, w60⟩ :=
    auto sortPrep_exec (P := P) e₂.wb_right J₂.rE J₂.rV J₂.rK
  have K₃ : agreesOn r c₃ c₂, MPres r := by grind
  have a99₃ : c₃.nreg 9999 = A₀ + 6 * E := by
    grind
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, al₄a, al₄b, R₄, sb₁, sb₂, hsort, hsurj, hlt⟩ :=
    auto sortCore_exec (P := P) e₃.wb_right
  rw [hAL] at al₄a al₄b
  have K₄ : agreesOn r c₄ c₃, MPres r := fun r hr => by
    rcases hr with h | h
    · exact auto R₄ r
    · exact auto F₄.1 r (by simp [dBands, bSort, bDecomp, bOPrep]; omega)
  have mem₄ : sameBelow (A₀ + 6 * E) c₄.nmem c₂.nmem := fun a ha => by
    rw [auto F₄.2.2.1 a, F₃.2.2.1]
  have k50 : c₄.nreg 60050 = A₀ := by
    grind
  have k52 : c₄.nreg 60052 = A₀ + 4 * E := by
    grind
  have k60 : c₄.nreg 60060 = 2 * E := by
    grind
  have k34 : c₄.nreg 60034 = N := by
    grind
  -- the sorted darts
  set Sb := c₄.nreg 60007 with hSb
  set F := c₄.nreg 9999 with hF
  -- 5. the first positions
  obtain ⟨c₅, k₅, e₅, hk₅, F₅, rr₅, f61, f99⟩ := auto allocS_exec (P := P) e₄.wb_right (rb := 60061) (A := F) _ rfl k34
  have K₅ : agreesOn r c₅ c₄, MPres r := fun r hr => F₅.1 r (by grind [MPres_not])
  have hGt : ∀ d, d < 2 * E → c₄.nmem (A₀ + d) = View.tail N (B.view d) := by grind
  have hGl : ∀ d, d < 2 * E → View.tail N (B.view d) < N := fun d hd =>
    tail_lt hV (view_ok hd)
  have hJ5 : FPJ Sb A₀ (2 * E) F c₅.nmem c₅ :=
    ⟨by grind, by grind,
      by grind, f61,
      by grind, by omega⟩
  obtain ⟨c₆, k₆, e₆, hk₆, r₆, rr₆, mm₆, rm₆, o₆, J₆⟩ := auto fpS_exec (P := P) e₅.wb_right (N := N)
  have K₆ : agreesOn r c₆ c₅, MPres r := fun r hr => auto r₆ r
    _
    (by have := MPres_not hr; omega)
  -- 6. the rotation
  obtain ⟨c₇, k₇, e₇, hk₇, F₇, rr₇, g62, g99⟩ := auto allocS_exec (P := P) e₆.wb_right (rb := 60062) _
    (by rwd [r₆, f99]) J₆.2.2.1
  have K₇ : agreesOn r c₇ c₆, MPres r := fun r hr => auto F₇.1 r
  have below7 : sameBelow F c₇.nmem c₄.nmem := fun a ha => by
    rw [F₇.2.2.1, mm₆, auto scat_below _ ha, F₅.2.2.1]
  have mS7 : ∀ t, t < 2 * E → c₇.nmem (Sb + t) = c₄.nmem (Sb + t) := fun t ht =>
    auto below7
  have mV7 : ∀ d, d < 2 * E → c₇.nmem (A₀ + d) = View.tail N (B.view d) := fun d hd => by
    grind
  have hcong : ∀ t, t < 2 * E → c₇.nmem (A₀ + c₇.nmem (Sb + t)) =
      View.tail N (B.view (c₄.nmem (Sb + t))) := fun t ht => by
    grind
  have hfpv : ∀ t, t < 2 * E → c₇.nmem (F + View.tail N (B.view (c₄.nmem (Sb + t)))) =
      fpN (2 * E) (fun d => View.tail N (B.view d)) (fun t => c₄.nmem (Sb + t))
        (View.tail N (B.view (c₄.nmem (Sb + t)))) := fun t ht => by
    rw [F₇.2.2.1, mm₆]
    refine fp_scat (G := fun d => View.tail N (B.view d)) (s := fun t => c₄.nmem (Sb + t))
      (fun i hi => ?_) _ ht
    rw [F₅.2.2.1, hGt _ (auto hlt)]
  have hJ7 : RotJ Sb A₀ (2 * E) F (F + N) c₇.nmem c₇ :=
    ⟨by rwd [F₇.1]; exact J₆.1, by rwd [F₇.1]; exact J₆.2.1,
      by rwd [F₇.1]; exact J₆.2.2.1, by rwd [F₇.1]; exact J₆.2.2.2.1,
      g62, by rwd [F₇.1]; exact J₆.2.2.2.2.1, by omega⟩
  obtain ⟨c₈, k₈, e₈, hk₈, r₈, rr₈, mm₈, rm₈, o₈, J₈⟩ := rotS_exec (P := P) e₇.wb_right
    (N := N) hJ7 (by omega) (by omega) le_rfl (by omega)
    (fun t ht => by grind)
    (fun d hd => by grind)
    (fun t ht => by
      rw [hcong t ht, hfpv t ht, fpN_congr (s := fun t => c₇.nmem (Sb + t))
        (G' := fun d => View.tail N (B.view d)) (by omega)])
    fun t ht => by
      exact (fpN_spec' ht).1
  have K₈ : agreesOn r c₈ c₇, MPres r := fun r hr => auto r₈ r
    _
    (by have := MPres_not hr; omega)
  -- 7. the handle
  obtain ⟨c₉, k₉, e₉, hk₉, K₉', rr₉, rm₉, o₉, mm₉, b71, b99⟩ := auto hdS_exec (P := P) e₈.wb_right
    (A := F + N + 2 * E) (OPP := A₀ + 4 * E) (ROT := F + N) (VT := A₀)
    (by rwd [r₈, g99])
    J₈.2.2.2.2.2.1
    _
    _
    J₈.2.2.2.2.1 J₈.2.1
  have K₉ : agreesOn r c₉ c₈, MPres r := fun r hr =>
    auto K₉' r (by have := MPres_not hr; omega) (by have := MPres_not hr; omega)
  refine ⟨c₉, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉, by omega, ?_, by grind, by grind,
    by grind, by grind, ?_⟩
  · have hB6 : ∀ r, (decide (bandOf r = 6) || decide (r = 9999)) = true →
        bandOf r ∈ dBands ∨ r = ALLOC := fun r hr => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
      rcases hr with h | h
      · left; simp [dBands, bDecomp, h]
      omega
    have FA : FrameN dBands c c₃ := PF.frameN (B := fun r => decide (bandOf r = 6) || decide (r = 9999))
      ⟨fun r hr => by
        have := b6_ne hr
        rw [F₃.1 r (by simp only [decide_eq_false_iff_not]; omega),
          auto r₂ r (by unfold BEd; simp only [decide_eq_false_iff_not]; omega),
          F₁.1 r (by simp only [decide_eq_false_iff_not]; omega)],
      fun r hr => by
        have := b6_ne hr
        rw [F₃.2.1 r (by simp only [decide_eq_false_iff_not]; omega),
          auto rr₂ r (by unfold BEd; simp only [decide_eq_false_iff_not]; omega), rr₁],
      (by grind),
      fun a ha => by grind,
      by grind⟩ hB6
      (by rwd [hAL, F₃.2.1, rr₂, rr₁])
    have FC : FrameN dBands c₄ c₉ :=
      PF.frameN (B := fun r => decide (bandOf r = 6) || decide (r = 9999))
      ⟨fun r hr => by
        rw [auto K₉' r,
          auto r₈ r,
          auto F₇.1 r,
          auto r₆ r,
          auto F₅.1 r],
      fun r hr => by
        rw [rr₉, auto rr₈ r, rr₇,
          auto rr₆ r, rr₅],
      fun a ha => by
        rw [hAL] at ha
        rw [mm₉, upd_other _ _ _ (by grind),
          upd_other _ _ _ (by grind),
          upd_other _ _ _ (by grind), mm₈,
          scat_below (fun i _ => by omega) (show a < F + N by omega), F₇.2.2.1, mm₆,
          scat_below (by omega) ha, F₅.2.2.1],
      fun a ha => by grind,
      by grind⟩ hB6
      (by rwd [hAL, rr₉, rr₈, rr₇, rr₆, rr₅])
    exact (FA.trans F₄ (by grind)).trans FC
      (by grind)
  · intro m' hm'
    rw [b71]
    have hA9 : c₉.nreg ALLOC = F + N + 2 * E + 3 := by grind
    have below9' : sameBelow (F + N + 2 * E) m' c₈.nmem := by
      intro a ha
      rwd [hm', mm₉]
      simp only [upd_apply]
      rwd [ite_eq_right, ite_eq_right, ite_eq_right]
    have below9 : sameBelow (F + N) m' c₇.nmem := fun a ha => by
      rw [below9' a (by omega), mm₈, scat_below (by omega) ha]
    refine planar_of_mem hV (VT := A₀) (ROT := F + N) (sortedDarts_of (SortedSeq.congr
            hsort (by grind)) hlt hsurj fun d d' hd hd' hg hk =>
          congrArg Fin.val (keyInj hV ⟨d, hd⟩ ⟨d', hd'⟩ hg hk)) (fun d hd => ?_) (fun d hd => ?_)
      (fun t ht => ?_) ?_ ?_ ?_
    · rwd [below9, mV7 d hd]
    · rw [below9 _ (by omega), below7 _ (by omega), mem₄ _ (by omega)]; grind
    · rw [below9' _ (by grind), mm₈, show F + N + c₄.nmem (Sb + t) = (fun t => F + N + c₇.nmem (Sb + t)) t by
          grind, scat_at ht fun j hj htj e => by
        rw [mS7 j hj, mS7 t ht] at e
        have := inj_of_surj hlt hsurj hj ht (by omega)
        omega]
      exact auto rotN_congr
    · rwd [hm', mm₉, upd_other,
        upd_other]
      grind
    · rwd [hm', mm₉,
        upd_other]
      grind
    · rwd [hm', mm₉]
      grind
