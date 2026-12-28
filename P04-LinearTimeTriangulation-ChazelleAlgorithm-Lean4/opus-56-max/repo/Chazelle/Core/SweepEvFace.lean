module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLocal
public import Chazelle.Core.SweepMachine10
public import Chazelle.Core.RestoreTArcs
public import Chazelle.Core.RestoreTNorm
public import Chazelle.Core.Facts2

/-!
# The sweep (WP-D), stages 2–3: the region faced at a walk vertex (task D1, mathematics)

For a walk vertex `fe` of a chain model (key `fe`, position `(fe, 0)`) and an answer `j` of
double identification for its key (`locJ`: inside the arc at spine position `j` if the key is not
a cut, at its start or its end if it is), the regions of the normal form faced just before and
just after the vertex are recorded by the arcs at the spine positions `j - 1`, `j`, `j + 1`:

* just after: the arc at `j + 1` if the arc at `j` ends at the key (`face_after_eq`), else the
  arc at `j` (`face_after_ne`);
* just before: the arc at `j - 1` if the arc at `j` starts at the key (`face_before_eq`), else
  the arc at `j` (`face_before_ne`).

`key_eq_nat_iff`: the key of a proper position is the walk vertex `fe` iff its edge is `fe` and
its normalised height code is `0` (the RAM test).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

namespace Sweep

section FaceMath

variable {a b x t : ℝ} {F : Set (Set Point)} {U : Set Point} {p n : ℕ}

/-- **The interior of an arc is open.** -/
theorem sideInArc_nhds (h : sideInArc a b x) :
    ∃ δ > 0, ∀ s, 0 < s → s < δ → sideInArc a b (x - s) ∧ sideInArc a b (x + s) := by
  unfold_sideInArc
  · refine ⟨min (x - a) (b - x), by grind,
      fun s hs0 hs => ?_⟩
    have h1 := min_le_left (x - a) (b - x)
    have h2 := min_le_right (x - a) (b - x)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rcases h with h | h
    · exact ⟨x - a, by linarith, by grind⟩
    · exact ⟨b - x, by linarith, by grind⟩

variable {M : Model}

section
variable (harc : M.IsArc F U a b)
include harc

/-- **A walk vertex strictly inside an arc**: its region is faced just after it. -/
theorem afterFaces_of_inArc
    (hp : p < M.W.n) (hin : sideInArc a b p) :
    AfterFaces M p 0 U := by
  obtain_δ
  refine ⟨δ, hδ, fun s hs0 hs1 hs2 => ?_⟩
  exact auto harc.2.2.2.2.2.2 p (0 + s) hp (by linarith)

/-- **A walk vertex strictly inside an arc**: its region is faced just before it. -/
theorem beforeFaces_of_inArc
    (hp : p < M.W.n) (hin : sideInArc a b p) :
    BeforeFaces M p 0 U := by
  obtain_δ
  have hn : 0 < M.W.n := by omega
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · -- the arc wraps around the start of the walk
    have ha0 := harc.1
    have han := harc.2.1
    refine ⟨min 1 (M.W.n - a), lt_min one_pos (by linarith), by grind,
      fun _ s hs0 hs1 => ?_⟩
    have h1 := min_le_left 1 (M.W.n - a)
    rw [show (0 + M.W.n - 1) % M.W.n = M.W.n - 1 by
        rw [Nat.zero_add]; exact auto Nat.mod_eq_of_lt]
    refine harc.2.2.2.2.2.2 (M.W.n - 1) (1 - s) (by omega) (by linarith) (by linarith) ?_
    have e2 : ((M.W.n - 1 : ℕ)) + (1 - s) = M.W.n - s := by
      rwd [Nat.cast_sub]; grind
    grind [sideInArc]
  · refine ⟨min δ 1, lt_min hδ one_pos, by grind, fun _ s hs0 hs1 => ?_⟩
    have h2 := min_le_right δ 1
    rw [prev_mod hp hp1]
    refine_2
    have e2 : ((p - 1 : ℕ)) + (1 - s) = p - s := by
      rw [Nat.cast_sub hp1]; grind
    grind

/-- **The empty family**: the region of any arc is faced at every position inside a walk edge. -/
theorem faces_of_empty
    (hF : F = ∅) (hp : p < M.W.n) (ht0 : 0 < t) (ht1 : t < 1) : M.Faces p t U := by
  have hab : a = 0 ∧ b = 0 := by
    rcases_1
  refine harc.2.2.2.2.2.2 p t hp ht0 ht1 ?_
  grind [sideInArc]

theorem afterFaces_of_empty
    (hF : F = ∅) (hp : p < M.W.n) : AfterFaces M p 0 U :=
  ⟨1, one_pos, fun s hs0 _ hs2 => faces_of_empty harc hF hp (by linarith) hs2⟩

theorem beforeFaces_of_empty
    (hF : F = ∅) (hp : p < M.W.n) : BeforeFaces M p 0 U := by
  exact ⟨1, one_pos, by grind, fun _ s hs0 hs1 =>
    faces_of_empty harc hF (auto Nat.mod_lt) (by linarith) (by linarith)⟩

end

/-- **The key test**: the key of a proper position is the walk vertex `fe` iff its edge is `fe`
and its normalised height code is `0`. -/
theorem key_eq_nat_iff {Q : Polygon} {x : WPos} (hx : M.ProperPos Q n x) (fe : ℕ) :
    M.key Q x = fe ↔ x.edge = fe ∧ (M.normOf Q x).hgt = 0 := by
  have hk : M.key Q x = x.edge + M.param Q x := rfl
  have hp0 : x.hgt = 0 → M.param Q x = 0 := fun h => by simp [Model.param, h]
  constructor
  · intro h
    have e1 : x.edge ≤ fe := by exact_mod_cast (show (x.edge : ℝ) ≤ fe by linarith [hx.1])
    have e2 : fe < x.edge + 1 := by exact_mod_cast (show (fe : ℝ) < x.edge + 1 by linarith [hx.2.1])
    grind [Core.Model.normOf]
  grind [Core.Model.normOf]

/-- The key of the walk vertex `(p, 0)`. -/
theorem key_vertex (Q : Polygon) (p : ℕ) : M.key Q ⟨p, 0⟩ = p := by
  simp [Model.key, Model.param]

end FaceMath

section FaceNF

variable {C : Chain} {P : Polygon} {N : NF}

/-- The arc at a spine position is an arc of its recorded region. -/
theorem arc_regOf {M : Model} {Q : Polygon} (hN : M.IsNF Q N) {p : ℕ}
    (hp : p < N.arcs.length) :
    (N.arc (sj N p)).reg < N.nRegions ∧
      M.IsArc (N.F M Q) (regOf M Q N (N.arc (sj N p)).reg) (sk M Q N p) (ek M Q N p) :=
  (regOf_spec hN).2.2.1.1 _ (NFLoc.seq_lt hN hp)

/-- **A cut at a walk vertex** is not the top of the slit: an arc end at the key `fe` has
`1 ≤ fe`. -/
theorem one_le_of_arc_end (hP : C.P.Simple) (hN : C.model.IsNF P.sheared N)
    (hne : (N.F C.model P.sheared).Nonempty) {p fe : ℕ} (hp : p < N.arcs.length)
    (h : sk C.model P.sheared N p = fe ∨ ek C.model P.sheared N p = fe) : 1 ≤ fe := by
  have hi := NFLoc.seq_lt hN hp
  obtain ⟨hs, he⟩ := auto Restore.arc_abs_lt
  obtain ⟨pps, ppe⟩ := (regOf_spec hN).2.2.2.2.2.2 _ hi
  have go : ∀ x : WPos, C.model.ProperPos P.sheared P.sheared.n x →
      |(C.model.pos P.sheared x).2| < C.radius → C.model.key P.sheared x = fe →
      1 ≤ fe := by
    intro x hx hb hk
    obtain ⟨he'⟩ := (key_eq_nat_iff hx fe).1 hk
    have := key_pos_of_band C hb (by grind [Model.key])
    omega
  rcases h with h | h
  · exact go _ pps hs h
  · exact auto go

variable (hP : C.P.Simple) (hN : C.model.IsNF P.sheared N) {fe j : ℕ}
  (hfe : fe < C.model.W.n) (hj : j < N.arcs.length)
  (hl1 : ¬ C.model.IsCut (N.F C.model P.sheared) fe →
    N.F C.model P.sheared = ∅ ∨
      sideInArc (sk C.model P.sheared N j) (ek C.model P.sheared N j) fe)
  (hl2 : C.model.IsCut (N.F C.model P.sheared) fe →
    sk C.model P.sheared N j = fe ∨ ek C.model P.sheared N j = fe)
include hP hN hfe hj

/-- **Just after, the arc at `j` ends at the vertex**: the region of the arc at `j + 1`. -/
theorem face_after_eq (hE : ek C.model P.sheared N j = fe) :
    AfterFaces C.model fe 0
      (regOf C.model P.sheared N (N.arc (sj N (succP N.arcs.length j))).reg) := by
  obtain ⟨-, harcN⟩ := arc_regOf hN (OracleQ.succP_lt hj)
  by_cases hF : N.F C.model P.sheared = ∅
  · exact auto afterFaces_of_empty
  have hne := Set.nonempty_iff_ne_empty.2 hF
  obtain ⟨-, hce, -⟩ := auto OracleQ.arc_facts
  rw [hE] at hce
  obtain ⟨U, hU, b, hab⟩ := (arcCover _ _ _ (auto Or.inl) hN.1).2 _ hce
  obtain ⟨i, hi, his, -⟩ := auto NFLoc.listed_of_isArc
  obtain ⟨q, hq, hqi⟩ := NFLoc.seq_surj hN hi
  have hsq : sk C.model P.sheared N q = fe := by
    show C.model.key P.sheared (N.arc (N.seq.getD q 0)).s = _
    grind
  have hq' := OracleQ.end_start_adj hN (auto Or.inl) hne hj hq (hE.trans hsq.symm)
  subst hq'
  obtain ⟨-, harc⟩ := arc_regOf hN hq
  obtain ⟨-, -, hne', -⟩ := auto OracleQ.arc_facts
  rw [hsq] at harc hne'
  refine afterFaces_of_arc harc hfe le_rfl ?_
  filter_upwards [WalkAx.eventually_after_start hne'] with s hs
  grind

include hl1 hl2 in
omit hP hN hfe hj hl1 hl2 in
/-- **Just after, the arc at `j` does not end at the vertex**: the region of the arc at `j`. -/
theorem face_after_ne (hN : C.model.IsNF P.sheared N)
    (hfe : fe < C.model.W.n) (hj : j < N.arcs.length)
    (hl1 : ¬ C.model.IsCut (N.F C.model P.sheared) fe → N.F C.model
    P.sheared = ∅ ∨ sideInArc (sk C.model P.sheared N j) (ek C.model P.sheared N j) fe)
    (hl2 : C.model.IsCut (N.F C.model P.sheared) fe → sk C.model
    P.sheared N j = fe ∨ ek C.model P.sheared N j = fe) (hE : ek C.model
    P.sheared N j ≠ fe) :
    AfterFaces C.model fe 0 (regOf C.model P.sheared N (N.arc (sj N j)).reg) := by
  obtain ⟨-, harc⟩ := arc_regOf hN hj
  by_cases hF : N.F C.model P.sheared = ∅
  · exact auto afterFaces_of_empty
  by_cases hc : C.model.IsCut (N.F C.model P.sheared) fe
  · rcases hl2 hc with hs | he
    · obtain ⟨-, -, hne', -⟩ := OracleQ.arc_facts hN (Set.nonempty_iff_ne_empty.2 hF) hj
      rw [hs] at harc hne'
      refine afterFaces_of_arc harc hfe le_rfl ?_
      filter_upwards [WalkAx.eventually_after_start hne'] with s hs
      grind
    grind
  grind [afterFaces_of_inArc]

/-- **Just before, the arc at `j` starts at the vertex**: the region of the arc at `j - 1`. -/
theorem face_before_eq (hS : sk C.model P.sheared N j = fe) :
    BeforeFaces C.model fe 0
      (regOf C.model P.sheared N (N.arc (sj N (predP N.arcs.length j))).reg) := by
  obtain ⟨-, harcP⟩ := arc_regOf hN (OracleQ.predP_lt hj)
  by_cases hF : N.F C.model P.sheared = ∅
  · exact auto beforeFaces_of_empty
  have hne := Set.nonempty_iff_ne_empty.2 hF
  obtain ⟨hcs, -⟩ := auto OracleQ.arc_facts
  rw [hS] at hcs
  obtain ⟨c, hc, p', t', hA, hkey⟩ := hcs
  obtain ⟨-, V, l, -, -, hV, -, -, harcV, -⟩ := (walkAx_chainModel hP).attach_face hN.1.2.1 hN.1.1 hc hA
  rw [← hkey] at harcV
  obtain ⟨i, hi, -, hie⟩ := auto NFLoc.listed_of_isArc
  obtain ⟨q, hq, hqi⟩ := NFLoc.seq_surj hN hi
  have heq : ek C.model P.sheared N q = fe := by
    show C.model.key P.sheared (N.arc (N.seq.getD q 0)).e = _
    grind
  have hjq := OracleQ.end_start_adj hN (auto Or.inl) hne hq hj (heq.trans hS.symm)
  have hqP : q = predP N.arcs.length j := by grind
  subst hqP
  obtain ⟨-, harc⟩ := arc_regOf hN hq
  obtain ⟨-, -, hne', -⟩ := auto OracleQ.arc_facts
  rw [heq] at harc hne'
  refine auto beforeFaces_of_arc_end hfe (one_le_of_arc_end hP hN hne hj (Or.inl hS)) (by rw [add_zero]; omega)

include hl1 hl2 in
/-- **Just before, the arc at `j` does not start at the vertex**: the region of the arc at `j`. -/
theorem face_before_ne (hS : sk C.model P.sheared N j ≠ fe) :
    BeforeFaces C.model fe 0 (regOf C.model P.sheared N (N.arc (sj N j)).reg) := by
  obtain ⟨-, harc⟩ := arc_regOf hN hj
  by_cases hF : N.F C.model P.sheared = ∅
  · exact auto beforeFaces_of_empty
  have hne := Set.nonempty_iff_ne_empty.2 hF
  by_cases hc : C.model.IsCut (N.F C.model P.sheared) fe
  · rcases hl2 hc with hs | he
    · grind
    · have h1 := one_le_of_arc_end hP hN hne hj (Or.inr he)
      obtain ⟨-, -, hne', -⟩ := auto OracleQ.arc_facts
      rw [he] at harc hne'
      exact auto beforeFaces_of_arc_end hfe h1 (by rw [add_zero]; omega)
  grind [beforeFaces_of_inArc]
