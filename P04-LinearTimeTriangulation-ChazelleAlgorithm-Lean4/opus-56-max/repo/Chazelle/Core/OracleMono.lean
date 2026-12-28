module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleChordGeo

/-!
# Lemma 3.6 (WP-H), part 17: the chord search predicate is monotone

The chord table is sorted by height vertex, then by the class and the abscissa of the left end
(`ChLe`).  Two distinct chords of the domain at the same height do not overlap, so along the
table the right ends grow with the left ends; hence the search predicate `chPr` (the chord is
below the ray's height, or at it and not ahead of the origin) holds on a prefix of the table
(`chPr_mono`), which is what the binary search needs.
-/

namespace Chazelle.Core.OracleR

open Chazelle.Visibility (rayPt hseg)

@[expose] public section

variable {i w h a b w' h' : ℕ}

variable {P : Polygon} {C : Chain} {V : QV}

/-- **The chord records in memory.** -/
structure ChordRecOK (P : Polygon) (C : Chain) (V : QV) (m : ℕ → ℕ) (N : NF) : Prop where
  hT : TopOK P C V
  hN : C.model.IsNF P.sheared N
  nf : NFAt m V.NB N
  CB : m (V.NB + 3) = V.CB
  K : V.K = N.chords.length
  lt : ∀ q, q < V.K → chAt m V q < V.K
  inj : ∀ q q', q < V.K → q' < V.K → chAt m V q = chAt m V q' → q = q'
  sorted : ∀ q q', q ≤ q' → q' < V.K → ChLe P C V m (chAt m V q) (chAt m V q')

variable {m : ℕ → ℕ} {N : NF}

theorem ChordRecOK.recs (h : ChordRecOK P C V m N) (hi : i < V.K) :
    chH m V i = (N.chord i).h ∧ chL m V i = (N.chord i).lp ∧ chR m V i = (N.chord i).rp := by
  have := h.nf.2.2.2.2.2.1 i (by grind [K])
  grind [chL, CB, chH, chR]

/-- The facts of the chord record `i` in memory. -/
theorem ChordRecOK.facts (h : ChordRecOK P C V m N) (hi : i < V.K) :
    chH m V i < P.n ∧ (P.sheared.vtx (chH m V i)).2 ≤ C.top.2 ∧
    Chazelle.Chain.IsHChordIn C.dom (P.sheared.vtx (chH m V i)).2
      (xv P C V (chL m V i) (chH m V i)) (xv P C V (chR m V i) (chH m V i)) ∧
    (N.chord i).toSet C.model P.sheared = hseg (P.sheared.vtx (chH m V i)).2
      (xv P C V (chL m V i) (chH m V i)) (xv P C V (chR m V i) (chH m V i)) ∧
    EndFacts P C V (chL m V i) (chH m V i) ∧ EndFacts P C V (chR m V i) (chH m V i) := by
  obtain ⟨e1, e2, e3⟩ := h.recs hi
  rw [e1, e2, e3]
  exact chord_facts h.hT h.hN (by grind [K])

theorem xv_c0 (hc : xpClass w = 0) : xv P C V w h = -C.radius := by
  grind [xv]
theorem xv_c2 (hc : xpClass w = 2) : xv P C V w h = C.radius := by
  grind [xv]

theorem xv_ge (P : Polygon) (C : Chain) (V : QV) (he : EndGood P C V w h) :
    -C.radius ≤ xv P C V w h := by
  have hR := C.radius_pos
  unfold xv
  rcases_xpClass_cases
  · grind
  · rwd [ite_eq_right, ite_eq_right]; exact (abs_lt.1 (he h1)).1.le
  grind

theorem xv_le (P : Polygon) (C : Chain) (V : QV) (he : EndGood P C V w h) :
    xv P C V w h ≤ C.radius := by
  have hR := C.radius_pos
  unfold xv
  rcases_xpClass_cases
  · grind
  · rwd [ite_eq_right, ite_eq_right]; exact (abs_lt.1 (he h1)).2.le
  grind

/-- The order of the table on the left ends is the order of their abscissae. -/
theorem chLe_xv (ha : EndGood P C V (chL m V a) (chH m V a))
    (hb : EndGood P C V (chL m V b) (chH m V b)) (hle : ChLe P C V m a b)
    (hh : chH m V a = chH m V b) :
    xv P C V (chL m V a) (chH m V a) ≤ xv P C V (chL m V b) (chH m V b) := by
  grind [xv_ge, xpX, ChLe, xv, xpX', xv_le]

/-- **Two chords at one height do not overlap**: with the left end of `a` not after the left end
of `b`, the right end of `a` is not after the left end of `b`. -/
theorem chord_disjoint (h : ChordRecOK P C V m N) (ha : a < V.K) (hb : b < V.K)
    (hab : a ≠ b) (hh : chH m V a = chH m V b)
    (hl : xv P C V (chL m V a) (chH m V a) ≤ xv P C V (chL m V b) (chH m V b)) :
    xv P C V (chR m V a) (chH m V a) ≤ xv P C V (chL m V b) (chH m V b) := by
  obtain ⟨-, -, Ha, Sa, -⟩ := h.facts ha
  obtain ⟨-, -, Hb, Sb, -⟩ := h.facts hb
  rw [← hh] at Hb Sb hl ⊢
  set y := (P.sheared.vtx (chH m V a)).2
  set la := xv P C V (chL m V a) (chH m V a)
  set ra := xv P C V (chR m V a) (chH m V a)
  set lb := xv P C V (chL m V b) (chH m V a)
  set rb := xv P C V (chR m V b) (chH m V a)
  by_contra hc
  have hbb := Hb.lt
  -- a point inside both
  set x := (lb + min ra rb) / 2 with hx
  have hx1 : lb < x := by grind
  have hx2 : x < min ra rb := by grind
  have hxa : ((x, y) : Point) ∈ hseg y la ra :=
    ⟨rfl, by grind⟩
  rcases Chazelle.Chain.hchordIn_inter Ha Hb hxa ⟨rfl, by grind, by grind⟩ with ⟨-, e1⟩ | ⟨-, hp⟩
  · -- the same chord
    obtain ⟨-, hinj, -⟩ := h.hN
    exact hab (auto hinj a b (show a < N.chords.length by grind [ChordRecOK.K])
      (show b < N.chords.length by grind [ChordRecOK.K]))
  grind

set_option hygiene false

local macro "have_hR" : tactic => `(tactic| (
    have hR := C.radius_pos
    have c1 : ∀ {u k : ℕ}, xpClass u = 1 → xv P C V u k = xpX P C V u k := fun hc => by
      grind [xv]
    have c2 : ∀ {u k : ℕ}, xpClass u = 2 → xv P C V u k = C.radius := fun hc => by
      grind [xv]
    have c0 : ∀ {u k : ℕ}, xpClass u = 0 → xv P C V u k = -C.radius := fun hc => by
      grind [xv]))

section
variable (he : EndGood P C V w h) (he' : EndGood P C V w' h')
  (hle : xv P C V w h ≤ xv P C V w' h')
include he he' hle

/-- `EndGtZ` is upward closed along good ends. -/
theorem endGtZ_mono
    (hg : EndGtZ P C V w h) : EndGtZ P C V w' h' := by
  have_hR
  unfold EndGtZ at hg ⊢
  rcases xpClass_cases w' with h0 | h1 | h2
  · exfalso
    rw [c0 h0] at hle
    rcases hg with hg | ⟨hg1, -⟩
    · grind
    · rw [c1 hg1] at hle; linarith [(abs_lt.1 (he hg1)).1]
  · right; refine ⟨h1, ?_⟩
    rcases hg with hg | ⟨hg1⟩
    · exfalso; rw [c2 hg, c1 h1] at hle; linarith [(abs_lt.1 (he' h1)).2]
    grind
  omega

/-- `EndLtZ` is downward closed along good ends. -/
theorem endLtZ_mono
    (hg : EndLtZ P C V w' h') : EndLtZ P C V w h := by
  have_hR
  unfold EndLtZ at hg ⊢
  rcases_xpClass_cases
  · omega
  · right; refine ⟨h1, ?_⟩
    rcases hg with hg | ⟨hg1⟩
    · exfalso; rw [c0 hg, c1 h1] at hle; linarith [(abs_lt.1 (he h1)).1]
    grind
  · exfalso
    rw [c2 h2] at hle
    rcases hg with hg | ⟨hg1, -⟩
    · grind
    · rw [c1 hg1] at hle; linarith [(abs_lt.1 (he' hg1)).2]

end

/-- **The search predicate holds on a prefix of the table.** -/
theorem chPr_iff (x : ℕ) : chPr P C V m x = true ↔ (x < V.K ∧ (chH m V x < V.hz ∨
    (chH m V x = V.hz ∧ ((V.σb = 1 → ¬ EndGtZ P C V (chR m V x) V.hz) ∧
      (V.σb ≠ 1 → EndLtZ P C V (chL m V x) V.hz))))) := by
  grind

theorem chPr_mono (h : ChordRecOK P C V m N) :
    ∀ i j, i ≤ j → j < V.K → chPr P C V m (chAt m V j) = true →
      chPr P C V m (chAt m V i) = true := by
  intro i j hij hj hpj
  have hle := h.sorted i j hij hj
  obtain ⟨a, hadef⟩ : ∃ a, chAt m V i = a := by grind
  obtain ⟨b, hbdef⟩ : ∃ b, chAt m V j = b := by grind
  have ha := hadef ▸ h.lt i (by omega)
  have hb : b < V.K := by grind
  rw [hadef, hbdef] at hle
  rw [hbdef] at hpj
  rw [hadef]
  obtain ⟨-, -, -, -, ELa, ERa⟩ := h.facts ha
  obtain ⟨-, -, Hb, -, ELb, ERb⟩ := h.facts hb
  rw [chPr_iff] at hpj ⊢
  refine ⟨ha, ?_⟩
  obtain ⟨-, hpj⟩ := hpj
  have hle' := hle
  rcases hle with hlt | ⟨hh, -⟩
  · omega
  rcases hpj with h1 | ⟨h1, h2, h3⟩
  · omega
  right
  have hx := chLe_xv ELa.good ELb.good hle' hh
  have hA' : chH m V a = V.hz := by omega
  rw [hA'] at ELa ERa hx
  rw [h1] at ELb ERb hx Hb
  refine ⟨hA', ?_, ?_⟩
  · intro hσ hg
    apply h2 hσ
    by_cases hab : a = b
    · grind
    have hd := chord_disjoint h ha hb hab hh (by grind)
    rw [hA', h1] at hd
    exact endGtZ_mono ERa.good ERb.good (by linarith [Hb.lt]) hg
  · intro hσ
    exact endLtZ_mono ELa.good ELb.good hx (h3 hσ)
