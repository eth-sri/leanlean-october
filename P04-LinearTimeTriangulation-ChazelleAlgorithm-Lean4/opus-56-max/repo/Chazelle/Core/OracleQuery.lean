module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleCand

/-!
# Lemma 3.6 (WP-H), part 9: correctness of the query from the quantities it computes

The query program of Lemma 3.6 computes, for the ray from `z` in direction `σ`:
* a stopping parameter `T` (the first hit on the scanned edges of the regions of `D*`, the first
  point of a chord ahead of `z`, or the side of the box, whichever comes first);
* candidate nodes at the stopping point (the arcs located by double identification at the walk
  positions of the stopping point, with their neighbours in the table);
* the first hit `best` on the scanned edges of the regions of the nodes of `D*` and of the
  clusters of the candidates.

`query_main` proves that `best` is the answer (`FirstHit` / `NoHit` on the chain), from exactly
these facts; the RAM establishes them.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc regionsIn freeIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open OracleBook

namespace OracleQ

variable {reg : ℕ → Set Point} {x z : Point} {a b σ T : ℝ}

variable {C : Chain} {Q : Polygon} {N : NF}

/-- **The scanned points of a node**: the scanned edges of all arcs of its region (nothing for
padding). -/
noncomputable def nodeScan (C : Chain) (Q : Polygon) (N : NF) (v : ℕ) : Set Point :=
  {x | v < N.arcs.length ∧ ∃ p, p < N.arcs.length ∧ N.rgi p = N.rgi v ∧ x ∈ scanSet C Q N p}

theorem nodeScan_subset (v : ℕ) : nodeScan C Q N v ⊆ C.set := by
  rintro x ⟨-, p, -, -, hx⟩
  exact scanSet_subset C Q N p hx

set_option hygiene false

local macro "have_hsk" : tactic => `(tactic| (
    have hsk : sk C.model Q N p = a := by
      show C.model.key Q (N.arc (N.seq.getD p 0)).s = a
      grind
    have hek : ek C.model Q N p = b := by
      show C.model.key Q (N.arc (N.seq.getD p 0)).e = b
      grind))

/-- A point of the chain on a closed arc of a region lies on the scanned points of every node of
that region. -/
theorem mem_nodeScan (hN : C.model.IsNF Q N)
    (_hR : RegionCorr C.model Q N reg) (hA : ArcsOK C.model Q N reg)
    {v : ℕ} (hv : v < N.arcs.length) (hxC : x ∈ C.set)
    (hx : ArcHit C (N.F C.model Q) (reg (N.rgi v)) x) : x ∈ nodeScan C Q N v := by
  obtain ⟨a, b, harc, hmem⟩ := hx
  obtain ⟨j, hj, hjr, hja⟩ := hA.2.2.1 _ ((hA.1 _ (NFLoc.seq_lt hN hv)).1) a b harc
  obtain ⟨p, hp, hpj⟩ := NFLoc.seq_surj hN hj
  have_hsk
  refine ⟨hv, p, hp, ?_, ?_⟩
  · show (N.arc (N.seq.getD p 0)).reg = N.rgi v
    rw [hpj, hjr]; rfl
  · -- the ends of the arc record are proper positions on walk edges
    obtain ⟨-, -, -, reg', -, -, -, -, -, -, hprop⟩ := id hN
    obtain ⟨hs, he⟩ := hprop _ (NFLoc.seq_lt hN hp)
    have hkey : ∀ w, C.model.ProperPos Q Q.n w →
        C.model.key Q w < C.model.W.n → w.edge < C.model.W.n := by
      intro_w
      exact_mod_cast this
    exact auto mem_scan C Q N hs he (hkey _ hs (show C.model.key Q (N.arc (sj N p)).s < C.model.W.n by
          rw [show C.model.key Q (N.arc (sj N p)).s = sk C.model Q N p from rfl, hsk]; exact harc.2.1)) (hkey _ he (show C.model.key Q (N.arc (sj N p)).e < C.model.W.n by
          rw [show C.model.key Q (N.arc (sj N p)).e = ek C.model Q N p from rfl, hek]; exact harc.2.2.2.1))

/-- A ray point in the open box at height at most the top that lies on an arc is on the chain. -/
theorem mem_set_of_arcSet (hbox : x ∈ Chain.box C.radius) (hy : x.2 ≤ C.top.2)
 (hx : x ∈ C.model.arcSet a b) (hP : C.P.Simple) : x ∈ C.set := by
  rcases (Merge.not_mem_dom_iff C hy).1 (Sweep.arcSet_subset_compl_dom C hP a b hx) with h | h
  all_goals grind

/-- Near `0`, the points of a finite set are only `0`. -/
theorem eventually_not_mem_of_finite {X : Set ℝ} (hX : X.Finite) : ∀ᶠ t in 𝓝[>] 0, t ∉ X := by
  have hc : IsClosed (X \ {0}) := (hX.sdiff).isClosed
  have ho : (X \ {0})ᶜ ∈ 𝓝 0 := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with t h1 h2
  grind

/-- No point lies on an arc of the empty set (arcs face their region at their inner keys). -/
theorem not_arcHit_empty {F : Set (Set Point)} : ¬ ArcHit C F ∅ x := by
  rintro ⟨a, b, harc, -⟩
  obtain ⟨ha0, han, -, -, hends, -, hfac⟩ := harc
  -- a non-vertex key inside the arc
  obtain ⟨p, t, hp, ht0, ht1, hin⟩ : ∃ p : ℕ, ∃ t : ℝ, p < C.model.W.n ∧ 0 < t ∧ t < 1 ∧
      sideInArc a b (p + t) := by
    rcases hends with ⟨-, -, hab⟩ | ⟨-, rfl, rfl⟩
    · -- just after `a`
      obtain ⟨q, hq, hqa⟩ : ∃ q : ℕ, q < C.model.W.n ∧ q ≤ a ∧ a < q + 1 := by
        refine ⟨⌊a⌋₊, ?_, Nat.floor_le ha0, Nat.lt_floor_add_one a⟩
        exact_mod_cast (lt_of_le_of_lt (Nat.floor_le ha0) han)
      set ε := (if a < b then min (q + 1 - a) (b - a) else q + 1 - a) / 2 with hε
      have_hε0_4
      have hεq : a + ε < q + 1 := by
        grind
      refine ⟨q, a + ε - q, hq, by grind, by linarith, ?_⟩
      grind [sideInArc]
    · refine ⟨0, 1 / 2, by rw [walk_n]; omega, by norm_num, by norm_num, ?_⟩
      unfold sideInArc; norm_num
  have := auto hfac p t
  obtain ⟨δ, hδ, -⟩ := this.exists

/-- **Correctness of the query of Lemma 3.6** from the quantities it computes.

* `hlab`: the labels (from `ClusterSpec`) are constant along the walks of the book graph that
  avoid `D*`.
* The ray from `z` (height `≤` top, `z` in the closed box, not starting along a chord) is followed
  up to the stopping parameter `T`: inside the box, off the chords, and off the scanned points of
  the nodes of `D*` (the first scan found nothing before `T`); the stopping point is off the domain.
* `hcand`: every node whose arc contains the stopping point (closed arc) is a candidate.
* `hSN`: the scanned nodes contain `D*` and the clusters of the candidates.
* `hbest`: `best` answers the first hit on the scanned points.

Then `best` is the answer: a first hit of the chain, or no hit. -/
theorem query_main (hP : C.P.Simple) (hD : C.P.DistinctHeights)
    (hN : C.model.IsNF Q N)
    (hR : RegionCorr C.model Q N reg) (hA : ArcsOK C.model Q N reg)
    {B : BookData} (hB : GraphOK C Q N B)
    (Dm : Fin B.N → Prop) (ℓ : Fin B.N → ℕ)
    (hlab : ∀ u v (w : (bookGraph B).Walk u v), (∀ x ∈ w.support, ¬ Dm x) → ℓ u = ℓ v)
 (hz : z.2 ≤ C.top.2) (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hbox : ∀ t, 0 < t → t < T → rayPt z σ t ∈ Chain.box C.radius)
    (hnoF : ∀ t, 0 < t → t < T → rayPt z σ t ∉ ⋃₀ (N.F C.model Q))
    (hnoD : ∀ i, Dm i → ∀ s, 0 < s → s < T → rayPt z σ s ∉ nodeScan C Q N i)
    (hstop : rayPt z σ T ∉ C.dom)
    (Cand : Fin B.N → Prop)
    (hcand : ∀ v : Fin B.N, v.1 < N.arcs.length →
      rayPt z σ T ∈ C.model.arcSet (sk C.model Q N v) (ek C.model Q N v) →
        Cand v)
    (SN : Fin B.N → Prop)
    (hSN : ∀ i, (Dm i ∨ ∃ c, Cand c ∧ ℓ i = ℓ c) → SN i)
    {S : Set Point} (hS1 : ∀ i, SN i → nodeScan C Q N i ⊆ S) (hSC : S ⊆ C.set)
    {best : Option ℝ} (hbest : Sweep.FirstHitOpt S z σ best) :
    (∀ t, best = some t → FirstHit C.set z σ t) ∧ (best = none → NoHit C.set z σ) := by
  set F := N.F C.model Q with hFdef
  have hFam : C.model.ChordFamily Q F := hN.1
  have hfin := finite_crossings C (fun k _ => vertex_snd_ne C hD) z hσ
  -- the initial part of the ray is free
  have hini : ∀ᶠ t in 𝓝[>] 0, rayPt z σ t ∈ freeIn C.dom F := by
    filter_upwards [eventually_not_mem_of_finite hfin, Ioo_mem_nhdsGT hT] with t h1 h2
    exact mem_freeIn_of_ray C hz (hbox t h2.1 h2.2) h1 (hnoF t h2.1 h2.2)
  have hfree : C.FreeAt z σ := hini.mono fun t ht => ht.1
  obtain ⟨hT0⟩ := auto Merge.hit_of_freeAt C
  set t₀ := C.hitParam z σ
  by_cases hon : rayPt z σ t₀ ∈ C.set
  · -- the true hit is on the chain: it is scanned
    have hfirst := auto firstHit_chain_of_hit C
    obtain ⟨U, hU, hUi⟩ := exists_initial_region C hfree (hini.mono fun t ht => ht.2)
    obtain ⟨R, hRr, hRi⟩ := exists_final_region C hz hT hbox hfin hnoF
    -- the node of `R` at the stopping point
    obtain ⟨a₀, ha₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hRi
    have hRhit :=
      arcHit_left C hP hFam hRr hz hσ ha₀ (fun t h1 h2 => hsub (by grind)) hstop
    obtain ⟨a, b, harc, hmem⟩ := hRhit
    obtain ⟨r, hr, rfl⟩ := hR.2.2 R hRr
    obtain ⟨j, hj, hjr⟩ := hA.2.2.1 r hr a b harc
    obtain ⟨p, hp, hpj⟩ := NFLoc.seq_surj hN hj
    have hpN : p < B.N := lt_of_lt_of_le hp hB.arcs_le
    have hrp : N.rgi p = r := by
      show (N.arc (N.seq.getD p 0)).reg = r
      grind
    let iR : Fin B.N := ⟨p, hpN⟩
    have hrgR : rgNode reg N B iR = reg r := by
      grind [rgNode]
    have hcandR : Cand iR := by
      refine hcand iR hp ?_
      have_hsk
      grind
    -- no node of `D*` is hit before `T`
    obtain ⟨iU, hiU, hsel⟩ := auto cluster_query_nodes C hP hFam (rgNode reg N B) (bookGraph B)
      (conn_of_graphOK hN hR hA hB) (cross_of_graphOK hP hN hR hA hB) Dm ℓ hlab hz hσ hT hbox
      hfin hnoF (by
        grind [mem_set_of_arcSet, mem_nodeScan, not_arcHit_empty, rgNode, ArcHit]) hU hUi (iR := iR) _ (by rwa [hrgR])
    have hSN : SN iU := by grind
    -- the true hit is on an arc of `U`, hence scanned
    obtain ⟨a₁⟩ := Sweep.local_shoot C hP hFam hU hz hσ hUi
    have hiUA : iU.1 < N.arcs.length := by
      by_contra hc
      rw [show rgNode reg N B iU = ∅ by
          grind [rgNode]] at hiU
      rw [← hiU] at hU
      exact (Chazelle.Chain.regionsIn_nonempty hU).ne_empty rfl
    grind [NoHit, FirstHit, Sweep.FirstHitOpt, mem_nodeScan, rgNode, ArcHit]
  · -- the true hit is the side of the box: no hit at all
    have hno := noHit_chain_of_hit C hz hσ hfree hon
    refine ⟨fun t ht => ?_, fun _ => hno⟩
    subst ht
    exact absurd (hSC hbest.2.1) (hno t hbest.1)
