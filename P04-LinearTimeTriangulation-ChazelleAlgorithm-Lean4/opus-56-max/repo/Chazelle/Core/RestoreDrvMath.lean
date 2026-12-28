module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreDrvReg

/-!
# WP-E, part 9: the restoration driver — the mathematics of one round

After the region loop of a round, the list at `LB` is `oldL N ++ newL.map Prod.snd`, where
`newL` pairs the high regions of the current normal form `N` with sound chords (`FoundOK`).

* `round_list_ok`: the list is a valid input of `BuildNF` (`ChordTriplesOK`);
* `round_lset`: its chords are `N.F ∪ E` with `E` the new chords;
* `round_data`: `E` is round data (`RoundData`: one well-splitting chord per high region);
* `round_all`: every region with more than `D` exit chords received a chord.
-/

namespace Chazelle.Core.Restore

open Chazelle.Chain (regionsIn TouchesIn)
open Chazelle.Merge (exitsIn)

@[expose] public section

variable {D r r' i : ℕ} {t t' : ℕ × ℕ × ℕ} {l newL : List (ℕ × (ℕ × ℕ × ℕ))}
  {p p' : ℕ × (ℕ × ℕ × ℕ)}

variable {M : Model} {Q : Polygon} {N : NF} {reg : ℕ → Set Point}

theorem recOf_toSet (x : CRec) : (recOf (x.h, x.lp, x.rp)).toSet M Q = x.toSet M Q := rfl

/-- The new chords of a round. -/
def newSet (M : Model) (Q : Polygon) (newL : List (ℕ × (ℕ × ℕ × ℕ))) : Set (Set Point) :=
  {c | ∃ p ∈ newL, c = (recOf p.2).toSet M Q}

theorem mem_highList : r' ∈ highList N D r ↔ r' < r ∧ D < degOf N r' := by
  unfold highList; simp

theorem highList_nodup (D r : ℕ) : (highList N D r).Nodup := List.nodup_range.filter _

theorem chords_map_nodup (hN : M.IsNF Q N) : (N.chords.map fun x => x.toSet M Q).Nodup := by
  rw [List.nodup_iff_injective_get]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  simp only [List.get_eq_getElem, List.getElem_map] at h
  simp only [List.length_map] at hi hj
  have e : ∀ k hk, N.chords[k] = N.chord k := fun k hk => by
    grind [NF.chord]
  rw [e i hi, e j hj] at h
  exact Fin.ext (auto hN.2.1 i j)

theorem chord_toSet_mem (hi : i < N.nChords) : (N.chord i).toSet M Q ∈ N.F M Q :=
  ⟨N.chord i, OutNF.chord_mem hi, rfl⟩

/-- The new chord of a region lies in that region. -/
theorem found_sub (h : FoundOK M Q N reg r t) :
    (recOf t).toSet M Q ∩ M.D ⊆ reg r := h.2.2.2.2.1

/-- **Distinct high regions get distinct chords** (and a chord determines its region). -/
theorem found_region (hM : WalkAx M) (hregs : M.NFRegs Q N reg)
    (hr : r < N.nRegions) (hr' : r' < N.nRegions)
    (h : FoundOK M Q N reg r t) (h' : FoundOK M Q N reg r' t')
    (he : (recOf t).toSet M Q = (recOf t').toSet M Q) : r = r' := by
  obtain ⟨z, hz⟩ := inter_nonempty_of_adm hM h.2.2.1
  obtain ⟨hRC, -⟩ := hregs
  exact hRC.2.1 r r' hr hr' (by
      rw [Chazelle.Chain.regionsIn_eq_component (hRC.1 r hr) (found_sub h hz), Chazelle.Chain.regionsIn_eq_component (hRC.1 r' hr') (found_sub h' (he ▸ hz))])

theorem fst_inj (hl : (l.map Prod.fst).Nodup)
    (hp : p ∈ l) (hp' : p' ∈ l) (h : p.1 = p'.1) : p = p' := by
  induction l with
  | nil => grind
  | cons a l ih =>
    grind

/-- The data of the end of a region loop. -/
structure NewOK (M : Model) (Q : Polygon) (N : NF) (reg : ℕ → Set Point) (D : ℕ)
    (newL : List (ℕ × (ℕ × ℕ × ℕ))) : Prop where
  fst : newL.map Prod.fst = highList N D N.nRegions
  good : ∀ p ∈ newL, FoundOK M Q N reg p.1 p.2

section
variable (h : NewOK M Q N reg D newL)
include h

theorem NewOK.lt
    (hp : p ∈ newL) : p.1 < N.nRegions := by
  have : p.1 ∈ newL.map Prod.fst := List.mem_map_of_mem hp
  rw [h.fst, mem_highList] at this
  omega

theorem NewOK.nodup_fst :
    (newL.map Prod.fst).Nodup := by rw [h.fst]; exact highList_nodup _ _

end

/-- **The list of a round is a valid input of the normal-form construction.** -/
theorem round_list_ok (hM : WalkAx M) (hN : M.IsNF Q N) (hregs : M.NFRegs Q N reg)
 (h : NewOK M Q N reg D newL) :
    M.ChordTriplesOK Q (oldL N ++ newL.map Prod.snd) := by
  have hmem : ∀ x ∈ oldL N ++ newL.map Prod.snd,
      (recOf x).toSet M Q ∈ M.Adm ∧ x.1 < Q.n ∧ (recOf x).Attached M Q := by
    intro_x_3
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      rw [show N.chords[i] = N.chord i by
          grind [NF.chord]]
      obtain ⟨-, -, -, -, -, -, hh, -⟩ := hN.2.2.2
      exact ⟨hN.1.2.1 (chord_toSet_mem hi), hh i hi, hN.2.2.1 i hi⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, h2, h3, -⟩ := h.good p hp
      grind
  refine ⟨⟨(List.finite_toSet ((oldL N ++ newL.map Prod.snd).map
      fun x => (recOf x).toSet M Q)).subset ?_, by grind,
    by grind [CRec.toSet, recOf]⟩, ?_, by grind⟩
  · grind
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · have : (oldL N).map (fun x => (recOf x).toSet M Q) = N.chords.map fun x => x.toSet M Q := by
        simp [oldL, recOf_toSet]
      grind [chords_map_nodup]
    · rw [List.map_map]
      refine List.Nodup.map_on ?_ (List.Nodup.of_map _ h.nodup_fst)
      intro p hp p' hp' he
      exact fst_inj h.nodup_fst hp hp' (found_region hM hregs (h.lt hp) (h.lt hp')
        (h.good p hp) (h.good p' hp') he)
    · intro a ha b hb hab
      subst hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨t, ht, hpe⟩ := List.mem_map.1 hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact (h.good p hp).2.2.2.1 (hpe ▸ (by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ⟨y, hy, rfl⟩))

/-- **The chords of the list of a round.** -/
theorem round_lset :
    Gran.lset M Q (oldL N ++ newL.map Prod.snd) = N.F M Q ∪ newSet M Q newL := by
  ext c
  simp only [Gran.lset, newSet, oldL, List.mem_append, List.mem_map, Set.mem_union,
    Set.mem_ofPred_eq, NF.F]
  constructor
  · rintro ⟨x, hx | ⟨p, hp, rfl⟩, rfl⟩
    · left
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, rfl⟩
    grind
  · rintro (⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨_, Or.inl ⟨y, hy, rfl⟩, rfl⟩
    grind

/-- **The new chords of a round are round data.** -/
theorem round_data (hM : WalkAx M) (hregs : M.NFRegs Q N reg)
 (h : NewOK M Q N reg D newL) :
    RoundData M (N.F M Q) (newSet M Q newL) := by
  obtain ⟨hRC, -⟩ := hregs
  refine ⟨fun c ⟨p, hp, hc⟩ => hc ▸ (h.good p hp).2.2.1, (List.finite_toSet (newL.map fun p =>
    (recOf p.2).toSet M Q)).subset (by grind [newSet]),
    fun c ⟨p, hp, hc⟩ => ⟨reg p.1, hRC.1 _ (h.lt hp), hc ▸ (h.good p hp).2.2.2⟩, ?_⟩
  rintro e ⟨p, hp, rfl⟩ e' ⟨p', hp', rfl⟩ R hR hw hw'
  obtain ⟨z, hz⟩ := inter_nonempty_of_adm hM (h.good p hp).2.2.1
  obtain ⟨z', hz'⟩ := inter_nonempty_of_adm hM (h.good p' hp').2.2.1
  have hreg : ∀ q ∈ newL, ∀ y ∈ (recOf q.2).toSet M Q ∩ M.D,
      SplitsWell M (N.F M Q) R ((recOf q.2).toSet M Q) → reg q.1 = R := by
    intro q hq y hy hwq
    rw [Chazelle.Chain.regionsIn_eq_component (hRC.1 _ (h.lt hq)) (found_sub (h.good q hq) hy),
      Chazelle.Chain.regionsIn_eq_component hR (hwq.2.1 hy)]
  rw [fst_inj h.nodup_fst hp hp' (hRC.2.1 _ _ (h.lt hp) (h.lt hp') ((hreg p hp z hz hw).trans (hreg p' hp' z' hz' hw').symm))]

/-- **Every high region received a chord.** -/
theorem round_all (hN : M.IsNF Q N) (hregs : M.NFRegs Q N reg)
 (h : NewOK M Q N reg D newL) :
    ∀ R ∈ regionsIn M.D (N.F M Q), D < (exitsIn M.D (N.F M Q) R).ncard →
      ∃ e ∈ newSet M Q newL, SplitsWell M (N.F M Q) R e := by
  obtain ⟨hRC, -, -, hRO⟩ := hregs
  intro R hR hD
  obtain ⟨r, hr, rfl⟩ := hRC.2.2 R hR
  have hdeg : (exitsIn M.D (N.F M Q) (reg r)).ncard = degOf N r :=
    auto Gran.deg_region
  have : r ∈ newL.map Prod.fst := by
    rw [h.fst, mem_highList]; omega
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
  exact ⟨_, ⟨p, hp, rfl⟩, (h.good p hp).2.2.2⟩
