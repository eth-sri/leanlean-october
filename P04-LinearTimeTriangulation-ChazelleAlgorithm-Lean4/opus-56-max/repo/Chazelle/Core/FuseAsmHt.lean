module

public import Chazelle.Auto
public import Chazelle.Core.FuseAsmPt
public import Chazelle.Core.SweepMachine8
public import Chazelle.Core.FuseAsmSet

/-!
# WP-F fusion assembly, part 11: records with the height index of their query

`SeesInWhole` does not bound the height index of a reported record (an index `≥ n` names the
height `0`).  The fusion therefore takes the height index of a reported chord from its query:
a record depends on its height index only through the height (`toSet_congr`, `attached_congr`),
and the query point lies on the chord it sees (`Sweep.origin_mem`), so the chord is at the
height of the query.  `collectQ L R` is the list of the triples `(code - 1, lp, rp)` of the
answers with flag `1` (`collectQ_spec`).
-/

namespace Chazelle.Core.FuseAsm

@[expose] public section


variable {r r' : CRec}

section
variable (M : Model) (Q : Polygon)

theorem pos_congr (e : ℕ) {h h' : ℕ}
    (hh : (Q.vtx h).2 = (Q.vtx h').2) : M.pos Q ⟨e, h + 1⟩ = M.pos Q ⟨e, h' + 1⟩ := by
  grind [Model.pos, Model.param]

theorem toSet_congr (hh : (Q.vtx r.h).2 = (Q.vtx r'.h).2)
    (hl : r.lp = r'.lp) (hr : r.rp = r'.rp) : r.toSet M Q = r'.toSet M Q := by
  grind [CRec.rpos, CRec.toSet, CRec.lpos, pos_congr]

theorem attached_congr
    (hh : (Q.vtx r.h).2 = (Q.vtx r'.h).2) (hl : r.lp = r'.lp) (hr : r.rp = r'.rp)
    (hA : r.Attached M Q) : r'.Attached M Q := by
  grind [CRec.rpos, toSet_congr, Model.param, CRec.lpos, CRec.Attached]

end

/-- The height of a query agrees with its height code. -/
def HeightOK (J : Merge.Junction) (Q : Polygon) (i : ℕ) (q : ℕ × ℕ × ℕ) : Prop :=
  ((J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩).2 = (Q.vtx (q.2.1 - 1)).2

/-- The triple of an answer, with the height index of its query. -/
def qtrip (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) : ℕ × ℕ × ℕ :=
  (p.1.2.1 - 1, p.2.2.2.1, p.2.2.2.2)

/-- The triples of the answers with flag `1`, with the height indices of their queries. -/
def collectQ (L : List (ℕ × ℕ × ℕ)) (R : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  ((L.zip R).filter fun p => p.2.1 == 1).map qtrip

theorem collectQ_append {L : List (ℕ × ℕ × ℕ)} {R : List (ℕ × ℕ × ℕ × ℕ)}
    (hlen : L.length = R.length) (q : ℕ × ℕ × ℕ) (r : ℕ × ℕ × ℕ × ℕ) :
    collectQ (L ++ [q]) (R ++ [r]) =
      collectQ L R ++ (if r.1 = 1 then [(q.2.1 - 1, r.2.2.1, r.2.2.2)] else []) := by
  grind [collectQ, qtrip]

theorem collectQ_length_le (L : List (ℕ × ℕ × ℕ)) (R : List (ℕ × ℕ × ℕ × ℕ)) :
    (collectQ L R).length ≤ L.length := by
  grind [collectQ]

section
variable (J : Merge.Junction) (Q : Polygon) (i : ℕ)

/-- The chord seen from a query of a reported answer is at the height of the query. -/
theorem qtrip_eq {q : ℕ × ℕ × ℕ}
    {r : ℕ × ℕ × ℕ × ℕ} (hs : SeesInWhole J Q i q r) (hH : HeightOK J Q i q) (h1 : r.1 = 1) :
    (recOf (qtrip (q, r))).toSet J.whole.model Q = (recOf r.2).toSet J.whole.model Q ∧
      (recOf (qtrip (q, r))).Attached J.whole.model Q := by
  obtain ⟨-, hrec⟩ := hs
  obtain ⟨hset, hatt⟩ := hrec h1
  have hz := Sweep.origin_mem J (a := (J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩)
    (σ := dirOf q.2.2)
  rw [← hset] at hz
  have hh : (Q.vtx (recOf r.2).h).2 = (Q.vtx (recOf (qtrip (q, r))).h).2 := by
    rwa [← hz.1]
  grind [attached_congr, recOf, toSet_congr, qtrip]

/-- **The chords reported by the sweep**, with the height indices of the queries. -/
theorem collectQ_spec (L : List (ℕ × ℕ × ℕ))
    (R : List (ℕ × ℕ × ℕ × ℕ)) (hlen : R.length = L.length)
    (hs : ∀ j, j < L.length → SeesInWhole J Q i (L.getD j (0, 0, 0)) (R.getD j (0, 0, 0, 0)))
    (hq : ∀ q ∈ L, QueryOK J Q i q ∧ HeightOK J Q i q) :
    {d | ∃ t ∈ collectQ L R, d = (recOf t).toSet J.whole.model Q} =
        shots J (geoQ J Q i L) ∧
      ∀ t ∈ collectQ L R, (recOf t).Attached J.whole.model Q ∧ t.1 < Q.n := by
  have key : ∀ t ∈ collectQ L R, ∃ j, j < L.length ∧ (R.getD j (0, 0, 0, 0)).1 = 1 ∧
      t = qtrip (L.getD j (0, 0, 0), R.getD j (0, 0, 0, 0)) := by
    intro t ht
    simp only [collectQ, List.mem_map, List.mem_filter, beq_iff_eq] at ht
    obtain ⟨p, ⟨hp, h1⟩, rfl⟩ := ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    grind
  refine ⟨?_, fun t ht => ?_⟩
  · ext d
    simp only [shots, geoQ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨j, hj, h1, rfl⟩ := key t ht
      grind [qtrip_eq, SeesInWhole]
    · rintro ⟨x, ⟨q, hq', rfl⟩, hf, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq'
      have hs' := hs j hj
      rw [getD_lt hj] at hs'
      have h1 := hs'.1.2 hf
      refine ⟨_, (show ∀ j, j < L.length → (R.getD j (0, 0, 0, 0)).1 = 1 →
      qtrip (L.getD j (0, 0, 0), R.getD j (0, 0, 0, 0)) ∈ collectQ L R by
          intro j hj h1
          have hjR : j < R.length := by omega
          simp only [collectQ, List.mem_map, List.mem_filter, beq_iff_eq]
          refine ⟨(L[j], R[j]), ⟨?_, ?_⟩, ?_⟩
          · have : (L.zip R)[j]'(by grind) = (L[j], R[j]) := by simp
            grind
          all_goals grind) j hj h1, ?_⟩
      obtain ⟨e1, -⟩ := auto qtrip_eq J Q i
      rw [getD_lt hj, e1, (hs'.2 h1).1]
  · obtain ⟨j, hj, h1, rfl⟩ := key t ht
    obtain ⟨hQ, hH⟩ := hq _ (show L.getD j (0, 0, 0) ∈ L by grind)
    refine ⟨(qtrip_eq J Q i (hs j hj) hH h1).2, ?_⟩
    grind [QueryOK, qtrip]
