module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStepL4

/-!
# The sweep (WP-D), stage 3: the chords at the next key (Task L1)

`SCtx`: the context of one iteration that does not finish (the environment, the invariant at
`c`, the iteration, a set `A` of accepted triples of the batch, their valid origins, the stop
records `rs`, `ax` of `c`).  At the next key `K' = (pK, tK)` (offset `o'`):

* `SCtx.stop_idx`: a stop chord at `K'` is a stop skipped by the next-key step;
* `SCtx.skip_at`: a skipped stop is attached at `K'`;
* `SCtx.nonstop_acc`: a non-stop chord at `K'` is the chord of an accepted triple at `o'`, and the
  best candidate is at `o'`;
* `SCtx.triple_at`: the chord of an accepted triple at `o'` is attached at `K'`, is not a stop
  chord and is anchored.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {q i : ℕ} {e : Set Point}

/-- **The context of one iteration that does not finish.** -/
structure SCtx (sh : Stmt) (Bs : Finset ℕ) (F : ℕ → ℕ) (X : MemCtx)
    (Ok : Polygon → Model → Prop) (P : Polygon) (W : ℕ) (c₀ : Config) (J : Merge.Junction)
    (N₁ N₂ : NF) (c cw cs co c' : Config) (A : Set (ℕ × ℕ × ℕ))
    (rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop where
  E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂
  L : LoopInv P J N₁ N₂ c₀ c
  hI : IterRel P J N₁ N₂ c cw cs co c'
  hd : c'.nreg dF = 0
  hBA : BatchA P J N₂ cs
    (ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB) (cs.nreg wGK) [])
    (iterO N₂ cs) co A
  hval : ∀ t ∈ A, ValidJ J P.sheared N₂ t.1
  hD : StopData P J N₂ c rs ax

namespace SCtx

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}
  {c cw cs co c' : Config} {A : Set (ℕ × ℕ × ℕ)} {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  (S : SCtx sh Bs F X Ok P W c₀ J N₁ N₂ c cw cs co c' A rs ax)
include S

/-- The parameter of the next key. -/
theorem posK : c'.nreg kE < J.whole.model.W.n ∧
    0 ≤ J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩ ∧
    J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩ < 1 :=
  let h := (stp_next_key S.E S.L S.hI S.hd).2.1
  ⟨h.1, h.2.1.1, h.2.1.2.1⟩

/-- No cut strictly between the key and the next key. -/
theorem gapK : ∀ e ∈ J.F₂plus (N₂.F J.right.model P.sheared), ∀ q s,
    J.whole.model.W.SideAttach e q s →
      ¬ (P.keyOff J c < J.oW (q + s) ∧ J.oW (q + s) < P.keyOff J c') := by
  intro e he q s hA
  exact no_cut_iter S.E S.L S.hI (q + s) ⟨e, he, q, s, hA, rfl⟩ (by have := hA.2.1; positivity)
    (by have := hA.2.2.1; have : ((q : ℕ) : ℝ) + 1 ≤ J.whole.model.W.n := by
          exact_mod_cast hA.1
        linarith)

/-- A position at the offset of the next key is the next key. -/
theorem posEq {s : ℝ} (hq : q < J.whole.model.W.n) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h : J.oW (q + s) = P.keyOff J c') :
    q = c'.nreg kE ∧ s = J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩ := by
  obtain ⟨h1, h2, h3⟩ := S.posK
  exact auto pos_eq_of_oW S.E.hP S.E.hNF₂.1.2.1 S.E.hNF₂.1.1

/-- The stop offsets read from the records. -/
theorem stopOff_rs (hi : i < rs.length) :
    stopOff P J c i = P.soff J rs[i] := by
  obtain ⟨-, -, hrec, -⟩ := S.hD
  obtain ⟨e0, e1, -⟩ := hrec i hi
  rw [auto List.getD_eq_getElem] at e0 e1
  show_offK
  rfl

/-- **A skipped stop is attached at the next key.** -/
theorem skip_at (h1 : c.nreg sP ≤ i) (h2 : i < c'.nreg sP) :
    ∃ hi,
      J.stopSet P.sheared N₂ rs[i].2.2.1 rs[i].2.2.2.1 rs[i].2.2.2.2 ∈
        J.F₂plus (N₂.F J.right.model P.sheared) ∧
      StopChord2 J (N₂.F J.right.model P.sheared)
        (J.stopSet P.sheared N₂ rs[i].2.2.1 rs[i].2.2.2.1 rs[i].2.2.2.2) ∧
      J.whole.model.W.SideAttach
        (J.stopSet P.sheared N₂ rs[i].2.2.1 rs[i].2.2.2.1 rs[i].2.2.2.2) (c'.nreg kE)
        (J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩) ∧
      rs[i].1 = c'.nreg kE ∧ J.whole.model.param P.sheared ⟨rs[i].1, rs[i].2.1⟩ =
        J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩ := by
  obtain ⟨-, hle, -, hk3⟩ := stp_ptr_c' S.E S.L S.hI S.hd
  obtain ⟨-, -, esC', -⟩ := stp_arrays_c' S.E S.L S.hI S.hd
  have hlen := S.hD.1
  have hi : i < rs.length := by omega
  refine ⟨hi, ?_⟩
  obtain ⟨f0, f1, a0, -⟩ := stop_facts S.hD.2.2.2.2.1 hi
  grind [Polygon.SideAttach, Polygon.soff, posEq, stopOff_rs]

section
variable (he : e ∈ J.F₂plus (N₂.F J.right.model P.sheared))
  (hA : J.whole.model.W.SideAttach e (c'.nreg kE) (J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩))
include he hA

/-- **A stop chord at the next key is a skipped stop.** -/
theorem stop_idx
    (hs : StopChord2 J (N₂.F J.right.model P.sheared) e) :
    ∃ i, ∃ hi, c.nreg sP ≤ i ∧ i < c'.nreg sP ∧
      J.stopSet P.sheared N₂ rs[i].2.2.1 rs[i].2.2.2.1 rs[i].2.2.2.2 = e := by
  obtain ⟨hlt, -⟩ := stp_next_key S.E S.L S.hI S.hd
  obtain ⟨hlen, -, -, -, hok, -⟩ := S.hD
  obtain ⟨r, hr, hreq⟩ := List.mem_map.1 (hok.2.1 e he hs _ _ hA (by
        have := S.L.keyL
        show (Lst J) ≤ P.keyOff J c'
        linarith))
  obtain_i_3
  simp only [Prod.mk.injEq] at hreq
  obtain ⟨h1, h2, h3⟩ := hreq
  have ho : stopOff P J c i = P.keyOff J c' := by
    rw [S.stopOff_rs hi]
    unfold Polygon.soff
    rw [h2, h1]
    rfl
  have hic := hlen ▸ hi
  obtain ⟨-, -, hptr, -⟩ := stp_ptr_c' S.E S.L S.hI S.hd
  obtain ⟨-, -, esC', -⟩ := stp_arrays_c' S.E S.L S.hI S.hd
  have hso := (stp_stops_c' S.E S.L S.hI S.hd).2 i hic
  refine ⟨i, hi, ?_, ?_, h3⟩
  · by_contra h
    have := auto (S.L.ptrL i hic).1
    linarith
  grind

/-- **A non-stop chord at the next key** is the chord of an accepted triple at its offset, and
the best candidate is there. -/
theorem nonstop_acc
    (hs : ¬ StopChord2 J (N₂.F J.right.model P.sheared) e) :
    ∃ t ∈ A, offT P J t = P.keyOff J c' ∧
      J.whole.shoot (J.endOrigin P.sheared N₂ t.1) (endDir t.1) = e ∧
      co.nreg bF = 1 ∧ P.offK J (co.nreg bE) (co.nreg bH) = P.keyOff J c' := by
  obtain ⟨hlt, -⟩ := stp_next_key S.E S.L S.hI S.hd
  obtain ⟨-, -, -, ewX, ewE, ewH⟩ := iter_stops S.L S.hI
  obtain ⟨hW, -, hR, -, hK⟩ := S.hI
  obtain ⟨hkp, -⟩ := stp_pre_frame hW hR
  obtain ⟨-, -, hKb, -, hKw, -⟩ := hK.2.2.2 (stp_key_some S.hI S.hd)
  obtain ⟨k, hk, a, σ, ha, haR, hav, hat, hfree, rfl, hlt', j, hj, hjk, hjO, hjD, h, hh, hmA⟩ :=
    stp_accepted_of_found S.E S.L hW hR S.hBA he hA hlt S.gapK hs fun h0 => by
      have := hKw (by rwa [ewX])
      rw [ewE, ewH] at this
      exact this
  have hoT : offT P J (j, c'.nreg kE, h) = P.keyOff J c' := by
    show J.oW (_ + J.whole.model.param P.sheared ⟨_, h⟩) = _
    rw [hh]
    rfl
  obtain ⟨hbF⟩ := S.hBA.bMin _ hmA (by grind [Polygon.keyOff])
  grind [Polygon.keyOff]

end

/-- **The chord of an accepted triple at the offset of the next key** is attached there, is not
a stop chord and is anchored. -/
theorem triple_at {t : ℕ × ℕ × ℕ} (ht : t ∈ A) (hto : offT P J t = P.keyOff J c') :
    J.whole.shoot (J.endOrigin P.sheared N₂ t.1) (endDir t.1) ∈
        J.F₂plus (N₂.F J.right.model P.sheared) ∧
      J.whole.model.W.SideAttach
        (J.whole.shoot (J.endOrigin P.sheared N₂ t.1) (endDir t.1)) (c'.nreg kE)
        (J.whole.model.param P.sheared ⟨c'.nreg kE, c'.nreg kH⟩) ∧
      ¬ StopChord2 J (N₂.F J.right.model P.sheared)
        (J.whole.shoot (J.endOrigin P.sheared N₂ t.1) (endDir t.1)) ∧
      ¬ EvBrk J (J.whole.shoot (J.endOrigin P.sheared N₂ t.1) (endDir t.1)) := by
  obtain ⟨-, hj, hfree, hmemF, hAt, -, -, hpw, hlt'⟩ := S.hBA.acc t ht
  obtain ⟨haR, hav, hat⟩ := S.hval t ht
  obtain_hc
  obtain ⟨e1⟩ := S.posEq hpw.1 hpw.2.1.1 hpw.2.1.2.1 hto
  refine ⟨hmemF, by grind,
    origin_not_stop S.E.hP S.E.hNF₂.1.2.1 (S.E.hNF₂.1.2.1 hc) ha haR hav hat hlt', fun hbr => ?_⟩
  obtain ⟨q, s, hq, hqpt⟩ := endpoint_attach (FactsChain.walkAx J.whole S.E.hP) (F₂plus_subset J S.E.hNF₂.1.2.1 hmemF) (origin_mem J) fun hd =>
      J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset haR)
  have := auto off_right_pt J S.E.hP (empty_subset _) finite_empty hq.1 hq.2.1 hq.2.2.1
  rw [← oW_eq, ← Lst_eq] at this
  have := hbr q s hq
  linarith
