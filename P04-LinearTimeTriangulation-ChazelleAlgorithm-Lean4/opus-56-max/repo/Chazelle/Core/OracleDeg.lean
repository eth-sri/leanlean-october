module

public import Chazelle.Auto
public import Chazelle.Core.OracleShift

/-!
# Lemma 3.6 (WP-H), part 20: the answer of a degenerate start

When the origin of the ray lies on the chord at the ray's height next to it (the near end not
ahead), the ray runs along the chord and first meets the chain at the far end of the chord if
that end is on the chain (class `1`), and misses the chain otherwise (`deg_answer`).  Origins
outside the box, before it or past it, are covered: before the box the ray meets nothing, and it
enters the box on the chord.
-/

namespace Chazelle.Core.OracleR

open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)

@[expose] public section

variable {x y : ℝ} {b t flag edge : ℕ}

/-- **The answer of the query** in the output registers `flag`, `edge`. -/
def Answer (P : Polygon) (C : Chain) (z : Point) (σ : ℝ) (flag edge : ℕ) : Prop :=
  (flag = 1 → ∃ t, FirstHit C.set z σ t ∧ edge < P.n ∧ rayPt z σ t ∈ P.sheared.edge edge) ∧
    (flag ≠ 1 → NoHit C.set z σ)

variable {P : Polygon} {C : Chain} {V : QV}

theorem not_mem_set_of_abs (hx : C.radius ≤ |x|) : ((x, y)) ∉ C.set :=
  fun hm => by have := abs_fst_lt_radius_of_mem hm; grind

theorem not_mem_set_of_chord {a b : ℝ} (h : Chazelle.Chain.IsHChordIn C.dom y a b)
    (hax : a < x) (hxb : x < b) : ((x, y)) ∉ C.set := fun hm =>
  (h.open_mem x hax hxb).2 (Or.inl hm)

theorem sgnOf_one (h : b = 1) : sgnOf b = 1 := by grind [sgnOf]
theorem sgnOf_ne (h : b ≠ 1) : sgnOf b = -1 := by grind [sgnOf]

theorem rayPt_left (z : Point) (t : ℝ) : rayPt z (-1) t = ((z.1 - t, z.2)) := by
  simp only [rayPt]; grind

/-- **The answer of a degenerate start.** -/
theorem deg_answer {m : ℕ → ℕ} {N : NF} (h : ChordRecOK P C V m N) {z : Point}
    (hs : SemOK P C V z) (hpart : PartC P C V m t) (hf : FoundC V m t)
    (hdeg : DegC P C V m t)
    (h1 : xpClass (farC V m t) = 1 → flag = 1 ∧ edge = symIdx (xpSym C V P.n (farC V m t) V.hz))
    (h0 : xpClass (farC V m t) ≠ 1 → flag = 0) :
    Answer P C z (sgnOf V.σb) flag edge := by
  have hR := C.radius_pos
  obtain ⟨ht⟩ := hpart
  obtain ⟨hK, hH⟩ := hf
  have hcs := C.set_subset_box
  by_cases hσ : V.σb = 1
  · -- rightwards: the chord `CH[t]`
    have hσ1 := sgnOf_one hσ
    rw [ite_eq_left hσ] at hK
    have hj : jCOf V t = t := by grind [jCOf]
    unfold DegC nearC at hdeg
    unfold farC at h1 h0
    rw [hj, ite_eq_left hσ] at hdeg h1 h0
    rw [ite_eq_left hσ] at hdeg
    rw [hj] at hH
    set i := chAt m V t
    have hi := h.lt t hK
    obtain ⟨-, -, hC, -, EL, ER⟩ := h.facts hi
    rw [hH] at hC EL ER
    have hgt : EndGtZ P C V (chR m V i) V.hz := by
      grind
    have hy := hs.zy
    rw [hσ1]
    by_cases hp : C.radius ≤ z.1
    · -- past the box
      have hnh := noHit_past hcs (Or.inl rfl) (by grind) (z := z)
      have hc2 : xpClass (chR m V i) ≠ 1 := by
        intro hc1
        rcases hgt with h2 | ⟨-, hz⟩
        · omega
        · have hx := abs_lt.1 (ER.good hc1)
          rcases hs.zo with e | ⟨e, hz1⟩
          · grind
          · rw [hσ1] at hz1; linarith
      grind [Answer]
    have hb := (endGtZ_iff hσ hs.zo ⟨by grind, by omega⟩ ER.good).1 hgt
    have ha := not_lt.1 fun h' => hdeg ((endGtZ_iff hσ hs.zo ⟨by grind, by omega⟩ EL.good).2 h')
    unfold ζOf at hb ha; rw [ite_eq_left hσ] at hb ha
    set a := xv P C V (chL m V i) V.hz
    set b := xv P C V (chR m V i) V.hz
    have hza := le_max_left z.1 (-C.radius)
    have hRa := le_max_right z.1 (-C.radius)
    -- no chain point strictly between the origin and the far end
    have hfree : ∀ s, 0 < s → z.1 + s < b → rayPt z 1 s ∉ C.set := by
      grind [not_mem_set_of_abs, not_mem_set_of_chord]
    refine ⟨fun hf1 => ?_, fun hf1 => ?_⟩
    · have hc1 : xpClass (chR m V i) = 1 := by
        omega
      obtain ⟨hmem, hlt, hedge⟩ := ER.2.1 hc1
      rw [ER.1] at hmem hedge
      have hpt : rayPt z 1 (b - z.1) = ((b, (P.sheared.vtx V.hz).2) : Point) := by
        grind
      grind [FirstHit]
    · grind [NoHit, not_mem_set_of_abs, xv]
  · -- leftwards: the chord `CH[t - 1]`
    have hσ1 := sgnOf_ne hσ
    rw [ite_eq_right hσ] at hK
    have hj : jCOf V t = t - 1 := by grind [jCOf]
    unfold DegC nearC at hdeg
    unfold farC at h1 h0
    rw [hj, ite_eq_right hσ] at hdeg h1 h0
    rw [ite_eq_right hσ] at hdeg
    rw [hj] at hH
    set i := chAt m V (t - 1)
    obtain ⟨-, -, hC, -, EL, ER⟩ := h.facts (auto h.lt (t - 1))
    rw [hH] at hC EL ER
    have hlt' : EndLtZ P C V (chL m V i) V.hz := by
      grind
    have hy := hs.zy
    rw [hσ1]
    by_cases hp : z.1 ≤ -C.radius
    · have hnh := noHit_past hcs (Or.inr rfl) (by linarith)
      have hc2 : xpClass (chL m V i) ≠ 1 := by
        intro hc1
        rcases hlt' with h2 | ⟨-, hz⟩
        · omega
        · have hx := abs_lt.1 (EL.good hc1)
          rcases hs.zo with e | ⟨e⟩
          all_goals grind
      grind [Answer]
    have ha := (endLtZ_iff hσ hs.zo ⟨by omega, by grind⟩ EL.good).1 hlt'
    have hb := not_lt.1 fun h' => hdeg ((endLtZ_iff hσ hs.zo ⟨by omega, by grind⟩ ER.good).2 h')
    unfold ζOf at hb ha; rw [ite_eq_right hσ] at hb ha
    set a := xv P C V (chL m V i) V.hz
    have hRa := min_le_right z.1 C.radius
    have hfree : ∀ s, 0 < s → a < z.1 - s → rayPt z (-1) s ∉ C.set := by
      intro s hs0 hsa
      rw [rayPt_left, hy]
      by_cases hx : C.radius ≤ z.1 - s
      all_goals grind [not_mem_set_of_abs, not_mem_set_of_chord]
    refine ⟨fun hf1 => ?_, fun hf1 => ?_⟩
    · have hc1 : xpClass (chL m V i) = 1 := by
        omega
      obtain ⟨-, he⟩ := h1 hc1
      obtain ⟨hmem, hlt, hedge⟩ := EL.2.1 hc1
      rw [EL.1] at hmem hedge
      have hpt : rayPt z (-1) (z.1 - a) = ((a, (P.sheared.vtx V.hz).2) : Point) := by
        grind
      grind [FirstHit]
    · have hc : xpClass (chL m V i) ≠ 1 := by omega
      have haR : a = -C.radius := xv_c0 (by grind [xv])
      intro s hs0
      by_cases hsa : a < z.1 - s
      · grind
      · grind [not_mem_set_of_abs]
