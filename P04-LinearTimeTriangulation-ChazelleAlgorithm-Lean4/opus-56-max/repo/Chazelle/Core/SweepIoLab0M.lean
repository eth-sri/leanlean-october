module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand0L
public import Chazelle.Core.SweepIoBruteShot
public import Chazelle.Core.SweepIoS0CandBsSpec
public import Chazelle.Core.SweepIoS0CandQMath
public import Chazelle.Core.SweepIoLHit5

/-!
# The sweep RAM (WP-D), answers: the label candidates of a side-0 query, the mathematics

* `gap_reg`: a region faced just after or just before a walk vertex `p` (parameter `0`) is one of
  the three regions `nbrRegs N j` at an answer `j` of double identification for the key `p`;
* `gap_pos`: the gap labels (`GapLab`) are faced just after the walk vertex `2 m₂ + 6` or just
  before the walk vertex `6` of the walk of `C₂` (the two copies of the top at the slit);
* `logIdx_cases`: the log entry of the key of a position is the result `t` of the binary search
  (number of log keys before it) or `t - 1`;
* `exit_mem_gather`: a ray starting in a listed region exits on the gathered arcs.
-/

namespace Chazelle.Core.SweepIo

namespace Lab0

open Set Filter Topology Programs SweepRam WalkEmbed Sweep
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek)

@[expose] public section

/-! ## Regions faced at a walk vertex -/

variable {a b x σ : ℝ} {C : Chain} {N : NF} {j AL i t A r : ℕ} {V : Set Point}
  {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} {m : ℕ → ℕ}

/-- Keys just before a key inside an open cyclic interval are inside it. -/
theorem sideInArc_eventually_sub (h : sideInArc a b x) :
    ∀ᶠ s in 𝓝[>] 0, sideInArc a b (x - s) := by
  unfold_sideInArc
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < x - a by linarith [h.1])]
      with s hs hs'
    grind
  · rcases h with h | h
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < x - a by linarith)] with s hs
      grind
    · filter_upwards [self_mem_nhdsWithin] with s hs
      grind

/-- An interval of `𝓝[>] 0`. -/
theorem exists_Ioo_of_eventually {p : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] 0, p s) :
    ∃ u > 0, ∀ s, 0 < s → s < u → p s := by
  obtain_u_4
  exact ⟨u, hu, fun s h0 h1 => hsub (by grind)⟩

/-- **The regions faced at a walk vertex** `p` (parameter `0`) are among the three regions of an
answer of double identification for its key. -/
theorem gap_reg (hP : C.P.Simple) {Q : Polygon}
    (hN : C.model.IsNF Q N) {p : ℕ} (hp : p < C.model.W.n) (hp1 : 1 ≤ p)
 (hj : j < N.arcs.length)
    (hloc1 : ¬ C.model.IsCut (N.F C.model Q) p →
      N.F C.model Q = ∅ ∨
        sideInArc (sk C.model Q N j) (ek C.model Q N j) p)
    (hloc2 : C.model.IsCut (N.F C.model Q) p →
      sk C.model Q N j = p ∨ ek C.model Q N j = p)
 (hV : V ∈ C.model.regions (N.F C.model Q))
    (hW : AfterFaces C.model p 0 V ∨ BeforeFaces C.model p 0 V) :
    ∃ r ∈ nbrRegs N j, regOf C.model Q N r = V := by
  set M := C.model with hMdef
  set F := N.F M Q with hFdef
  have hGM : M.GoodModel := auto Or.inl
  have hFam : M.ChordFamily Q F := hN.1
  obtain_hRC
  by_cases hcut : M.IsCut F p
  · obtain ⟨c, hc, -⟩ := id hcut
    obtain ⟨hfa, hfb⟩ := auto faced_arcs (walkAx_of_goodModel hGM) hFam.2.1 hFam.1 hp _ zero_lt_one fun _ => hp1
    obtain ⟨r, hr, rfl⟩ := regOf_surj hN hV
    refine ⟨r, ?_, rfl⟩
    rcases hW with hW | hW
    · obtain ⟨b, harc⟩ := hfa hW
      rw [add_zero _] at harc
      exact region_of_arc_at hN hGM ⟨c, hc⟩ hj (hloc2 hcut) hr harc (Or.inl rfl)
    · obtain ⟨a, harc⟩ := hfb hW
      rw [add_zero _] at harc
      exact region_of_arc_at hN hGM ⟨c, hc⟩ hj (hloc2 hcut) hr harc (Or.inr rfl)
  · obtain ⟨hr0, harc0⟩ := hArcs.1 (sj N j) (NFLoc.seq_lt hN hj)
    have hin : sideInArc (sk M Q N j) (ek M Q N j) p := by
      rcases hloc1 hcut with hF0 | hin
      · rcases harc0.2.2.2.2.1 with ⟨⟨c, hc, -⟩, -⟩ | ⟨-, ha⟩
        · grind
        · have hk0 : (0 : ℝ) < p := by exact_mod_cast hp1
          grind [sideInArc, sk, ek]
      omega
    set U₀ := regOf M Q N (N.arc (sj N j)).reg with hU₀
    refine ⟨_, (show (N.arc (sj N j)).reg ∈ nbrRegs N j by simp [nbrRegs]), ?_⟩
    rw [← hU₀]
    rcases hW with hW | hW
    · obtain ⟨u, hu, hsub⟩ := exists_Ioo_of_eventually (sideInArc_eventually_add hin)
      exact after_unique zero_lt_one (hRC.1 _ hr0) hV (by
          refine ⟨u, hu, fun s hs0 hsu hs1 => ?_⟩
          refine harc0.2.2.2.2.2.2 p (0 + s) hp (by linarith) hs1 ?_
          have := hsub s hs0 hsu
          rwa [zero_add]) hW
    · obtain ⟨u, hu, hsub⟩ := exists_Ioo_of_eventually (sideInArc_eventually_sub hin)
      exact before_unique (le_refl _) (hRC.1 _ hr0) hV (by
          refine ⟨min u 1, lt_min hu one_pos, by grind, fun _ s hs0 hsu => ?_⟩
          have hs1 : s < 1 := by grind
          rw [show (p + M.W.n - 1) % M.W.n = p - 1 by
              rwd [show p + M.W.n - 1 = (p - 1) + M.W.n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt]]
          refine harc0.2.2.2.2.2.2 (p - 1) (1 - s) (by omega) (by linarith) (by linarith) ?_
          rw [show ((p - 1 : ℕ)) + (1 - s) = p - s by
              rw [Nat.cast_sub hp1]; grind]; exact auto hsub s) hW

/-! ## The gap labels -/

/-- **The gap labels** are faced just after the walk vertex `2 m₂ + 6` or just before the walk
vertex `6` of the walk of `C₂`. -/
theorem gap_pos (J : Merge.Junction) {S₂ : Set (Set Point)}
    (h : J.GapLab S₂ V) :
    V ∈ J.right.model.regions S₂ ∧
      (AfterFaces J.right.model (2 * J.right.m + 6) 0 V ∨
        BeforeFaces J.right.model 6 0 V) := by
  obtain ⟨hδ, hV, hW⟩ := h
  refine ⟨hV, ?_⟩
  have ht := tpos_lt J.right 0
  have key : J.rL1 = 2 * J.right.m - J.right.tpos 0 ∧ J.rδ = 7 := by
    grind [Merge.Junction.rL1, Merge.Junction.rδ]
  obtain ⟨k1, k2⟩ := key
  have e1 : (6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n = 2 * J.right.m + 6 := by
    rw [cm_n J.right, k1, auto Nat.mod_eq_of_lt]; omega
  have e2 : (6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n = 6 := by
    rwd [cm_n J.right, k1, k2, show 6 + J.right.tpos 0 + (2 * J.right.m - J.right.tpos 0) + 7 =
      6 + (2 * J.right.m + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
  grind

/-! ## The log entry of the query key -/

section Log

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {E : ℕ} {c₀ : Config}

/-- The key of a log entry is the key of its record in memory. -/
theorem logKey_eq
    (hls : LogRecsAt m AL ls) (hi : i < ls.length) :
    logKey J P.sheared N₂ ls i = J.whole.model.key P.sheared (S0C.logPos m AL i) := by
  obtain ⟨a1⟩ := S0C.logOf_getD J P.sheared N₂ hi
  obtain ⟨m1, m2, -⟩ := hls i hi
  unfold logKey Model.key S0C.logPos
  grind

/-- **The log entry of the key of `x`** is the result `t` of the binary search or `t - 1`. -/
theorem logIdx_cases (hA : AEnv P W X Ok J H N₁ N₂ E c₀) {x : WPos}
    (ht0 : t ≤ rd c₀ bSweep 301)
    (ht1 : ∀ j, j < t → S0C.lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) x j)
    (ht2 : ∀ j, t ≤ j → j < rd c₀ bSweep 301 →
      ¬ S0C.lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) x j)
 (hlsl : ls.length = rd c₀ bSweep 301)
    (hls : LogRecsAt c₀.nmem (rd c₀ bSweep 300) ls)
    (hi : LogIdx J P.sheared N₂ ls (J.whole.model.key P.sheared x) i) : i = t ∨ i + 1 = t := by
  obtain ⟨hil, hle, hlt⟩ := hi
  have hg := S0C.aenv_gW hA
  have hoW : ∀ y, J.oW y = off J.whole.model.W.n (c₀.nreg (sw 40)) y := fun y => by
    grind [Merge.Junction.oW]
  by_contra hne
  rcases (show i + 1 < t ∨ t < i by omega) with h | h
  · have h2 := auto hlt
    rw [auto logKey_eq, hoW, hoW] at h2
    exact absurd (lt_trans (ht1 (i + 1) h) h2) (lt_irrefl _)
  · apply ht2 t le_rfl (by omega)
    unfold S0C.lsPr
    have h3 := auto S0C.log_sorted
    rw [logKey_eq hls hil, hoW, hoW] at hle
    exact lt_of_lt_of_le h3 hle

end Log

/-! ## The exit point on the gathered arcs -/

/-- **A ray starting in a listed region exits on the gathered arcs**, and its direction is free. -/
theorem exit_mem_gather {P : Polygon} (hP : C.P.Simple)
    (hN : C.model.IsNF P.sheared N) {rs : List ℕ}
    (harcs : ∀ k, k < (regArcs N rs).length →
      ShotList.arcAt m A k = nArc C.model P.sheared N ((regArcs N rs).getD k 0))
 (hr : r < N.nRegions) (hrs : r ∈ rs) {z : Point} (hzt : z.2 ≤ C.top.2)
    (hσ : σ = 1 ∨ σ = -1)
    (hray : ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ regOf C.model P.sheared N r) :
    C.FreeAt z σ ∧ rayPt z σ (C.hitParam z σ) ∈
      ShotList.loSet C.model P.sheared m A (regArcs N rs).length [] := by
  set M := C.model with hMdef
  set F := N.F M P.sheared with hFdef
  obtain_hRC
  refine ⟨hray.mono fun t ht => (Chazelle.Chain.regionsIn_subset (show regOf M P.sheared N r ∈
        Chazelle.Chain.regionsIn C.dom F from (hRC.1 r hr)) ht).1, ?_⟩
  set K := (regArcs N rs).length with hK
  set L := (List.range K).map (fun i => (M.key P.sheared (ShotList.arcAt m A i).1,
    M.key P.sheared (ShotList.arcAt m A i).2)) with hLdef
  have hL : ∀ a b, M.IsArc F (regOf M P.sheared N r) a b → (a, b) ∈ L := by
    intro a b harc
    obtain ⟨i₀, hi₀⟩ := hArcs.2.2.1 r hr a b harc
    have hmem := auto (hArcs.2.2.2 r hr i₀).2
    have hmem' : i₀ ∈ regArcs N rs := auto List.mem_flatMap.2
    obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.1 hmem'
    refine List.mem_map.2 ⟨k, List.mem_range.2 hk, ?_⟩
    have hg : (regArcs N rs).getD k 0 = i₀ := by grind
    grind [Model.key, Model.param, Core.Model.normOf, nArc]
  have hw := (firstHit_arcs C hP hN.1 (hRC.1 r hr) hzt hσ hray L hL).2.1
  simp_mem_iUnion
  exact ⟨p', t', hp', ht0', ht1', by grind,
    by grind, hpt'⟩
