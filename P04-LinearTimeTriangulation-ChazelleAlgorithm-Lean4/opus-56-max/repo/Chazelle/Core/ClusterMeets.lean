module

public import Chazelle.Auto
public import Chazelle.Core.ClusterMain

/-!
# WP-I, part 73: the specification of the cluster decomposition

`clusters : ClusterSpec`.
-/

namespace Chazelle.Core

open Machine Chazelle.Core.Cluster

@[expose] public section

set_option maxHeartbeats 16000000 in
open Classical in
/-- **The cluster decomposition meets its specification.** -/
theorem clusterProg_meets : Meets clusterProg {bCluster}
    (fun P W c => P.n + 3 ≤ W ∧ 1 ≤ rd c bCluster 3 ∧ rd c bCluster 1 ≤ rd c bCluster 3 ^ 3 ∧
      Robust (c.nreg ALLOC) c.nmem
        fun m => PlanarMapAt m (rd c bCluster 0) (rd c bCluster 1) (rd c bCluster 2))
    (fun _ c c' =>
      c.nreg ALLOC ≤ rd c' bCluster 4 ∧ c.nreg ALLOC ≤ rd c' bCluster 5 ∧
      rd c' bCluster 4 + rd c bCluster 1 ≤ c'.nreg ALLOC ∧
      rd c' bCluster 5 + rd c bCluster 1 ≤ c'.nreg ALLOC ∧
      (Finset.univ.filter fun v : Fin (rd c bCluster 1) =>
        c'.nmem (rd c' bCluster 4 + v) = 1).card ≤ 7 * rd c bCluster 3 ^ 2 ∧
      (∀ u v (w : (memGraph c.nmem (rd c bCluster 0) (rd c bCluster 1) (rd c bCluster 2)).Walk u v),
        (∀ x ∈ w.support, c'.nmem (rd c' bCluster 4 + x) ≠ 1) →
          c'.nmem (rd c' bCluster 5 + u) = c'.nmem (rd c' bCluster 5 + v)) ∧
      (∀ l, (Finset.univ.filter fun v : Fin (rd c bCluster 1) =>
        c'.nmem (rd c' bCluster 4 + v) ≠ 1 ∧ c'.nmem (rd c' bCluster 5 + v) = l).card ≤
          rd c bCluster 3 ^ 2))
    (fun _ c => clusterK * ((rd c bCluster 1 + rd c bCluster 2) *
      (Nat.clog 2 (rd c bCluster 1 + rd c bCluster 2) + 1) + 1)) := by
  intro P W c hw ⟨hPn, hk, hμk, hrob⟩ hbud
  beta_reduce at hbud
  have e0 : rd c bCluster 0 = c.nreg 130000 := rfl
  have e1 : rd c bCluster 1 = (gOf c).μ := rfl
  have e2 : rd c bCluster 2 = (gOf c).E := rfl
  have e3 : rd c bCluster 3 = (gOf c).k := rfl
  have eA : c.nreg ALLOC = (gOf c).A0 := rfl
  obtain ⟨F, iF, dF, M, hpl, hmap, hμ, hE, hμN, hB2, hO, hR, hV⟩ := inputFacts hrob
  rw [e1, e3] at hμk; rw [e3] at hk
  have hcost := auto totalCost_le (gOf c)
  set g := gOf c with hg
  have hcb : c.nreg ALLOC + totalCost g ≤ W := by
    grind
  have hEND : g.END ≤ W := by
    grind [totalCost]
  have hU := g.U_ge; have hEe := g.END_eq
  -- phase 1
  obtain ⟨c1, k1, x1, hk1, hw1, hG1, hr1, hrr1, hrm1, ho1, hm1, T, a, ha, C, R, first, preE, slot,
    ρ, hD1⟩ := auto phase1_exec (P := P) hw (g := g) rfl
  -- phase 2a
  obtain ⟨c2, k2, x2, hk2, hw2, hG2, hr2, hrr2, hrm2, ho2, hm2, hcard2, H, D, fin, nsp,
    ⟨act, hI2⟩, hflag2⟩ := auto phase2a_exec (P := P)
  have hO' : g.bO + g.N ≤ g.A0 := hO
  have hR' : g.bR + g.N ≤ g.A0 := hR
  have hV' : g.bV + g.N ≤ g.A0 := hV
  have b2 := g.base_eq 2; have b6 := g.base_eq 6; have b48 := g.base_eq 48
  have b43 := g.base_eq 43; have b49 := g.base_eq 49; have b0 := g.base_eq 0
  have b1 := g.base_eq 1
  have hm12 : sameBelow g.A0 c2.nmem c.nmem := by grind
  have hmap2 : MapArrays c2.nmem g.bO g.bR g.bV g.μ g.N M := fun d => by
    have := d.2
    rw [auto hm2, auto hm2, auto hm2]; exact hD1.map d
  have hF2 : ∀ u, u < g.μ → c2.nmem (g.base 0 + u) < g.N ∧
      c2.nmem (g.bV + c2.nmem (g.base 0 + u)) = u := fun u hu => by
    have h := hD1.firstF u hu
    rw [auto hm2 (g.base 0 + u), auto hm2 (g.bV + c1.nmem (g.base 0 + u))]; omega
  have hz2 : ∀ d, d < g.N → c2.nmem (g.base 1 + d) = 0 := fun d hd => by
    rwd [hm2]; exact hD1.zero d hd
  -- the labels
  obtain ⟨c3, k3, x3, hk3, hw3, hr3, hrr3, hrm3, ho3, hm3, hlab3⟩ := auto labS_exec (P := P)
  have hG3 := hG2.frame fun r hr => auto hr3 r
  -- the outputs
  obtain ⟨c4, k4, x4, hk4, hw4, h04, h05, hr4, hm4, hrr4⟩ : runsEq P W outS c3 2 c4,
    WordsBounded W c4 ∧ c4.nreg 130004 = g.base 48 ∧ c4.nreg 130005 = g.base 2 ∧
      keeps c4 c3 [130004, 130005] ∧ c4.nmem = c3.nmem ∧
      sameRest c4 c3 := by
    exec_block
    refine ⟨rfl, ‹_›, by exact auto hG3.rbase 48,
      by exact auto hG3.rbase 2, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
    simp only
    rw [auto Machine.upd_other, auto Machine.upd_other]
  have hA4 : c4.nreg ALLOC = c.nreg ALLOC := by
    grind
  -- the allocator
  obtain ⟨c5, k5, x5, hk5, hw5, hA5, hA5k, hr5, hm5, hrr5⟩ := bumpS_exec (P := P) hw4 (by rwd [hr4]; exact hG3.one)
    (by rwd [hr4]; exact hG3.rEND)
    (by grind) hEND
  have r5 : c5.nreg 130005 = g.base 2 := by grind
  have hrd4 : rd c5 bCluster 4 = g.base 48 := (show c5.nreg 130004 = g.base 48 by grind)
  have hrd5 : rd c5 bCluster 5 = g.base 2 := r5
  have hDF : ∀ v, v < g.μ → c5.nmem (g.base 48 + v) = c2.nmem (g.base 48 + v) := by grind
  have hLAB : ∀ v, c5.nmem (g.base 2 + v) = c3.nmem (g.base 2 + v) := by grind
  refine ⟨c5, k1 + (k2 + (k3 + (k4 + k5))),
    x1 ;; x2 ;; x3 ;; x4 ;; x5, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- cost
    exact le_trans (by unfold totalCost; grind) hcost
  · grind
  · grind
  · grind
  · grind
  · rw [e1, e3, hrd4, card_fin_filter (p := fun v => c5.nmem (g.base 48 + v) = 1), Finset.filter_congr fun v hv => by rw [hDF v (Finset.mem_range.mp hv)]]
    omega
  · intro u v w hw'
    rw [hrd4] at hw'
    rw [hrd5, hLAB, hLAB]
    have hBl : rd c bCluster 0 + 2 < g.A0 := hB2
    have hgraph : memGraph c.nmem (rd c bCluster 0) (rd c bCluster 1) (rd c bCluster 2) =
        memGraph c2.nmem (rd c bCluster 0) (rd c bCluster 1) (rd c bCluster 2) :=
      (memGraph_congr hm12 hB2 hO hV fun d hd => by
        rw [(hmap ⟨d, hd⟩).1]; omega).symm
    have hreach := reach_of_walk (m := c2.nmem) (bF := g.base 0) (bDB := g.base 1)
      (bVB := g.base 48) hmap2 (by grind)
      (B := rd c bCluster 0) (E := rd c bCluster 2) (by rw [hm12 _ (by omega)]; rfl)
      (by rwd [hm12]; rfl) rfl (w.mapLe (le_of_eq hgraph)) fun x hx => by
        have hx' : x ∈ w.support := cast (congrArg (x ∈ ·) (SimpleGraph.Walk.support_mapLe_eq_support (h := le_of_eq hgraph) (p := w))) hx
        grind
    exact (hlab3 u v u.2 v.2 (by rw [← hDF u u.2]; exact hw' u w.start_mem_support)
      (by rw [← hDF v v.2]; exact hw' v w.end_mem_support)).mpr hreach
  · intro l
    rw [e1, e3, hrd4, hrd5,
      card_fin_filter (p := fun v => c5.nmem (g.base 48 + v) ≠ 1 ∧ c5.nmem (g.base 2 + v) = l), show (Finset.range g.μ).filter (fun v => c5.nmem (g.base 48 + v) ≠ 1 ∧
        c5.nmem (g.base 2 + v) = l) = ((Finset.range g.μ).filter
        fun v => c2.nmem (g.base 48 + v) ≠ 1).filter (fun v => c3.nmem (g.base 2 + v) = l) by
        ext v
        grind]
    exact le_trans (auto class_card hI2 (show ∀ u w, (primalEnv c2.nmem g.bO g.bR g.bV (g.base 0) (g.base 1) (g.base 48) g.μ
      g.N).Step u w → AdjN M u w ∧ u ∉ H ∧ u ∉ D ∧ w ∉ H ∧ w ∉ D by
          rintro u w ⟨d, hd, -, hv, hh, hu, hw'⟩
          replace hd : d < g.N := hd
          have ho : c2.nmem (g.bO + d) < g.N := by rw [(hmap2 ⟨d, hd⟩).1]; omega
          simp only [primalEnv] at hv
          rw [view_lt hd] at hv
          simp only [Env.head, primalEnv] at hh
          rw [view_lt hd, view_lt ho] at hh
          rw [(hmap2 ⟨d, hd⟩).2.2] at hv
          rw [(hmap2 ⟨d, hd⟩).1] at hh
          replace hh : (M.vert (M.opp ⟨d, hd⟩) : ℕ) = w := (hmap2 (M.opp ⟨d, hd⟩)).2.2.symm.trans hh
          have huμ : u < g.μ := by omega
          have hwμ : w < g.μ := by omega
          simp only [primalEnv] at hu hw'
          rw [view_lt huμ] at hu
          rw [view_lt hwμ] at hw'
          have hu' := (hflag2 u huμ).not.mp hu
          have hw'' := (hflag2 w hwμ).not.mp hw'
          push Not at hu' hw''
          exact ⟨⟨⟨d, hd⟩, hv, hh⟩, hu'.2, hu'.1, hw''.2, hw''.1⟩)
        _
        _ l) (s_le_sq rfl rfl)
  · -- the frame
    refine ⟨fun r hr hra => ?_, by grind,
      fun x hx => ?_, by grind⟩
    · rw [hr5 r hra, auto hr4 r, auto hr3 r,
        auto hr2 r, auto hr1 r]
    · grind
