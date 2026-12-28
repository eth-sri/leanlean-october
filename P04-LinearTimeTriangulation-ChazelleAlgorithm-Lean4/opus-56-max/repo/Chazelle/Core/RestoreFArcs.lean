module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFStart

/-!
# WP-E, the search on the RAM (`FindOK`), part 30: the arcs of the region

When the region has an exit chord, every arc of it meets `ArcOK` (proper ends on the walk, inside
the box band, normalised ends inner or vertices, weight `≤ γ`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Programs

variable {j t : ℕ}

variable {E : FEnv} {c₀ : Config}

section
variable (hE : FGood E c₀)
include hE

theorem FGood.kind :
    (∃ C : Chain, C.P.Simple ∧ E.M = C.model) ∨ E.M = E.P.sheared.interiorModel := by
  rcases hE.hOkM _ _ hE.hOk with ⟨H, C, -, -, -, hs⟩ | hI
  all_goals grind

theorem FGood.end_ok {x : WPos}
    (hx : E.M.ProperPos E.P.sheared E.P.sheared.n x) (hk : E.M.key E.P.sheared x < E.M.W.n)
    (hy : ∀ C : Chain, E.M = C.model → |(E.M.pos E.P.sheared x).2| < C.radius) :
    x.edge < E.M.W.n ∧
      ((E.M.normOf E.P.sheared x).hgt = 0 ∨ E.M.InnerPt (E.M.pos E.P.sheared x)) := by
  have_hQn_2
  rw [hQn] at hx
  obtain ⟨-, -, hpos, -, hcase⟩ := normOf_facts hx
  have hkey : E.M.key E.P.sheared x = x.edge + E.M.param E.P.sheared x := rfl
  have hxe : x.edge < E.M.W.n := by
    have : (x.edge : ℝ) < E.M.W.n := by linarith [hx.1]
    exact_mod_cast this
  refine ⟨hxe, ?_⟩
  rcases hcase with h0 | hp
  · omega
  right
  have hp' : 0 < E.M.param E.P.sheared x := by
    unfold Core.Model.normOf at hp; grind [Model.param]
  rcases_kind_3
  · have hy' := hy C hM
    rw [hM] at hxe hx hy' ⊢
    exact innerPt_chain_walk C E.P.sheared hxe hx.1 hx.2.1.le hy'
  · rw [hM] at hxe hx ⊢
    obtain ⟨e⟩ := x
    exact auto innerPt_mi_edge (ShootCut.goodEnv_distinct hE.hG) (by rw [hQn]; exact hE.hG.1.1)
      (by rw [IOrc.mi_n] at hxe; omega) _ hx.2.1

theorem FGood.arc_abs (hne : (E.N.F E.M E.P.sheared).Nonempty)
    (hj : j < E.N.arcs.length) :
    (∀ C : Chain, E.M = C.model → |(E.M.pos E.P.sheared (E.N.arc j).s).2| < C.radius) ∧
      (∀ C : Chain, E.M = C.model → |(E.M.pos E.P.sheared (E.N.arc j).e).2| < C.radius) := by
  refine ⟨fun C hM => ?_, fun C hM => ?_⟩ <;>
  · obtain ⟨C', hs, hM'⟩ : ∃ C' : Chain, C'.P.Simple ∧ E.M = C'.model := by
      rcases hE.kind with h | hI
      · omega
      · exact absurd (hM.symm.trans hI) (chainModel_ne_interior C E.P.sheared)
    have hNF := hE.hNF
    rw [hM'] at hNF hne
    have := auto arc_abs_lt
    rw [radius_eq_of_model (hM.symm.trans hM'), hM']
    grind

/-- **The arcs of a region with an exit chord.** -/
theorem FGood.arcOK (hch : (E.N.region E.r).chords ≠ [])
    (ht : t < (E.N.region E.r).arcs.length) : ArcOK E t := by
  obtain ⟨-, -, -, reg, hRC, -, hArcs, hRg, -, -, hpp⟩ := hE.hNF
  have_hQn_2
  -- the family is nonempty
  set j := (E.N.region E.r).arcs.getD t 0 with hjdef
  obtain ⟨hj, -⟩ := auto (hArcs.2.2.2 E.r hE.hr j).1
  obtain ⟨hjr, harc⟩ := hArcs.1 j hj
  obtain ⟨-, ha, -, hb, -⟩ := harc
  obtain ⟨sy, ey⟩ := hE.arc_abs (by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hch
      obtain ⟨hi', -⟩ := ((hRg E.r hE.hr).1 i).1 hi
      exact ⟨_, E.N.chord i, by
          unfold NF.chord
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
          grind, rfl⟩) hj
  have hs := hE.end_ok (by grind) ha sy
  have he := hE.end_ok (by grind) hb ey
  exact ⟨ht, hj, hs.1, he.1, (show E.M.ProperPos E.P.sheared E.P.n (E.N.arc j).s by grind), (show E.M.ProperPos E.P.sheared E.P.n (E.N.arc j).e by grind), sy, ey, hs.2, he.2,
    (BoxT.arcWt_le_weight (hArcs.1 j hj).2).trans (hE.hsg _ (hRC.1 _ hjr))⟩
