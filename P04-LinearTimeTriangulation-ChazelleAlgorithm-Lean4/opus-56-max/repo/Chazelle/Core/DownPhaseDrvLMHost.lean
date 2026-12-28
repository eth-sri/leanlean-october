module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBSize
public import Chazelle.Core.DownPhaseDrvRLvlSpec
public import Chazelle.Core.DownPhaseMathRec2

/-!
# Down-phase level math (D7), part 1: the sizes of the region hosts

For region `r` of the interior normal form `N = buildNF I Q L E` (degree `≤ 4`, weight `≤ γ`),
the host description `regHost li n N r` written by the host RAM has

* at most `4` items per arc of `r`, hence at most `20` items (`regHost_length_le`);
* runs of at most `γ` edges (`run_le`): a run lists the walk vertices strictly inside an arc,
  at most its number of walk edges (`DrvB.arcCnt_le`) less two;
* between `3` and `5 γ + 8` points (`DownHost.three_le_nk`, `DrvB.regPts_length_le`).
-/

namespace Chazelle.Core.DrvLM

@[expose] public section

open DrvR (regHost walkItems arcItems runItems runCnt atVtx ptI)
open BuildNF (wposOf)

/-! ## Item counts -/

variable {n a ℓ r jp j γ : ℕ} {N : NF}

theorem runItems_length (li : Bool) (n : ℕ) (s e : WPos) : (runItems li n s e).length ≤ 1 := by
  grind [runItems]

theorem arcItems_length (li : Bool) (n : ℕ) (N : NF) (r jp j : ℕ) :
    (arcItems li n N r jp j).length ≤ 4 := by
  grind [arcItems, runItems_length]

theorem walkItems_length (li : Bool) (n : ℕ) (N : NF) (r : ℕ) :
    (walkItems li n N r).length ≤ 4 * (N.region r).arcs.length := by
  unfold walkItems
  rw [List.length_flatMap]
  have : ∀ x ∈ (List.range (N.region r).arcs.length).map fun t => (arcItems li n N r
      ((N.region r).arcs.getD t 0) ((N.region r).arcs.getD ((t + 1) %
        (N.region r).arcs.length) 0)).length, x ≤ 4 := by
    grind [arcItems_length]
  have h := List.sum_le_length_nsmul _ 4 this
  simp only [List.length_map, List.length_range, smul_eq_mul] at h
  omega

theorem regHost_length (li : Bool) (n : ℕ) (N : NF) (r : ℕ) :
    (regHost li n N r).length ≤ 4 * (N.region r).arcs.length := by
  grind [walkItems_length, regHost]

/-! ## Runs -/

theorem run_mem_runItems {li : Bool} {s e : WPos}
    (h : HostItem.run a ℓ ∈ runItems li n s e) : runCnt li n s e ≠ 0 ∧ ℓ = runCnt li n s e - 1 := by
  unfold runItems at h
  grind

theorem run_mem_arcItems {li : Bool}
    (h : HostItem.run a ℓ ∈ arcItems li n N r jp j) :
    runCnt li n (N.arc j).s (N.arc j).e ≠ 0 ∧ ℓ = runCnt li n (N.arc j).s (N.arc j).e - 1 := by
  unfold arcItems at h
  simp only [List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · grind [ptI]
  · unfold ptI at h; grind
  · exact run_mem_runItems h
  · cases h

/-- A run of the host comes from an arc of the region. -/
theorem run_mem_regHost {li : Bool}
    (h : HostItem.run a ℓ ∈ regHost li n N r) :
    ∃ j ∈ (N.region r).arcs,
      runCnt li n (N.arc j).s (N.arc j).e ≠ 0 ∧ ℓ = runCnt li n (N.arc j).s (N.arc j).e - 1 := by
  obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.1 (show HostItem.run a ℓ ∈ walkItems li n N r by
      unfold regHost at h
      grind)
  rw [List.mem_range] at ht
  refine ⟨_, ?_, run_mem_arcItems hmem⟩
  have hk : (t + 1) % (N.region r).arcs.length < (N.region r).arcs.length :=
    auto Nat.mod_lt
  grind

variable {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point} {li : Bool}

section
variable (B : DrvB.BaseCtx Q L E reg li)
  (hr : r < (BuildNF.buildNF Q.interiorModel Q L E).nRegions)
include B hr

/-- **The run of an arc has at most `γ + 1` walk vertices.** -/
theorem runCnt_le
    (hwt : Q.interiorModel.Semigranular
      ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) γ)
    (hj : j ∈ ((BuildNF.buildNF Q.interiorModel Q L E).region r).arcs)
    (hne : runCnt li Q.n ((BuildNF.buildNF Q.interiorModel Q L E).arc j).s
      ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e ≠ 0) :
    runCnt li Q.n ((BuildNF.buildNF Q.interiorModel Q L E).arc j).s
      ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e ≤ γ + 1 := by
  set N := BuildNF.buildNF Q.interiorModel Q L E with hN
  have hac := auto DrvB.arcCnt_le
  obtain ⟨hjA, -⟩ := (B.hregs.2.2.1.2.2.2 r hr j).1 hj
  have_hE
  have_hA_5
  obtain ⟨sn, s0, s1⟩ := DrvB.evPos_ok B (DrvD.gs_lt_len hjA')
  obtain ⟨en, e0, e1⟩ := DrvB.evPos_ok B (Nat.mod_lt (DrvD.gs Q.interiorModel Q L E j + 1) hE)
  rw [← DrvD.arc_s B.hK hjA'] at sn s0 s1
  rw [← DrvD.arc_e B.hK hjA'] at en e0 e1
  obtain ⟨-, hpe⟩ := DownMath.arc_pos B.hQ B.hL B.hperm B.hsort B.hK hjA
  have hvtx := DownMath.atVtx_iff ((BuildNF.isNF_goodModel (Or.inr ⟨Q, B.hQ, rfl⟩) B.hL B.hperm B.hsort).1) B.hdh B.hli hpe
  unfold DrvB.arcCnt at hac
  unfold runCnt at hne ⊢
  generalize hsg : (N.arc j).s = s at *
  generalize heg : (N.arc j).e = e at *
  have kb : Q.interiorModel.key Q e = e.edge + Q.interiorModel.param Q e := rfl
  have ka : Q.interiorModel.key Q s = s.edge + Q.interiorModel.param Q s := rfl
  by_cases hv : atVtx li Q.n e = true
  · rw [ite_eq_left hv] at hne ⊢
    by_cases hxy : s.edge < e.edge
    · rwd [show e.edge + 0 + Q.n - 1 - s.edge = (e.edge - s.edge - 1) + Q.n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt]
      rw [show e.edge + Q.n - s.edge = (e.edge - s.edge) + Q.n by omega, Nat.add_mod_right,
        auto Nat.mod_eq_of_lt] at hac
      omega
    by_cases hyx : e.edge < s.edge
    · rwd [Nat.mod_eq_of_lt]
      rw [auto Nat.mod_eq_of_lt] at hac
      omega
    · -- the degenerate case: both ends on one walk edge, the end at its start vertex
      exfalso
      have hk : Q.interiorModel.key Q e = e.edge := by
        have h1 := hvtx.1 hv
        rw [kb, DownHost.floor_add e0 e1] at h1
        grind
      by_cases hlast : j + 1 < (Q.interiorModel.gapStarts Q L E).length
      · have hlt := DrvD.key_s_lt_e B.hK hE hlast
        grind
      · have hne' := DrvB.last_arc_edges B
        grind
  grind

/-- The host has as many points as the region has host keys. -/
theorem pts_length :
    ((regHost li Q.n (BuildNF.buildNF Q.interiorModel Q L E) r).pts Q.n).length =
      DownHost.nk Q.interiorModel
        ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r) := by
  obtain ⟨-, -, -, hlen, -⟩ := DownMath.walk_rep (B.rc hr) B.hli
  rw [DownMath.regHost_pts]
  grind

/-- **The sizes of a region host** (degree `≤ 4`, weight `≤ γ`). -/
theorem host_facts
    (hdeg : Q.interiorModel.DegLe
      ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) 4)
    (hwt : Q.interiorModel.Semigranular
      ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) γ) :
    (regHost li Q.n (BuildNF.buildNF Q.interiorModel Q L E) r).length ≤ 20 ∧
      (∀ a ℓ, HostItem.run a ℓ ∈ regHost li Q.n (BuildNF.buildNF Q.interiorModel Q L E) r →
        ℓ ≤ γ) ∧
      3 ≤ ((regHost li Q.n (BuildNF.buildNF Q.interiorModel Q L E) r).pts Q.n).length ∧
      ((regHost li Q.n (BuildNF.buildNF Q.interiorModel Q L E) r).pts Q.n).length ≤
        5 * γ + 8 := by
  have hR := B.hregs.1.1 r hr
  have hd := hdeg _ hR
  have hnA := DrvB.arcs_length_le B hr
  refine ⟨?_, fun a ℓ h => ?_, ?_, ?_⟩
  · grind [regHost_length]
  · obtain ⟨j, hj, hne, rfl⟩ := run_mem_regHost h
    have := auto runCnt_le
    omega
  · rw [pts_length B hr]
    exact DownHost.three_le_nk B.hQ B.fam (by
        refine ⟨((BuildNF.buildNF Q.interiorModel Q L E).chord 0).toSet Q.interiorModel Q,
          (BuildNF.buildNF Q.interiorModel Q L E).chord 0, ?_, rfl⟩
        unfold NF.chord
        have h0 : 0 < (BuildNF.buildNF Q.interiorModel Q L E).chords.length := by
          simp [BuildNF.buildNF]; exact B.hK
        grind) hR
  · have h1 := auto DrvB.regPts_length_le
    rw [DrvB.regPts, DrvB.wlist_length] at h1
    have h2 : (Q.interiorModel.deg ((BuildNF.buildNF Q.interiorModel Q L E).F
        Q.interiorModel Q) (reg r) + 1) * γ ≤ 5 * γ :=
      auto Nat.mul_le_mul_right
    omega
