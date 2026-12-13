module

public import ThreeSumApsp.Lang.Lib.Emod
public import ThreeSumApsp.Lang.Lib.MergeSort
public import ThreeSumApsp.Lang.Lib.Sieve
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Bits
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Distinct
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Grid
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Host
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Modulus
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.NodeArray
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Parameters
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Prepare
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Reduction
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.TimeBound

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp

def chBodies (κ pC3 o : ℕ) : Program :=
  [emodBody, log2Body, clog2Body, sqrtBody, sieveBody, halfBody, mergeBody, copyBody, fillBody,
   sortBody (o + 9) (o + 5) (o + 6) (o + 7),
   residBody o, tallyBody, collBody (o + 10) (o + 11), heavyBody (o + 10) (o + 11),
   searchBody (o + 12), modulusBody (o + 14) (o + 12), nodeArrayBody (o + 10) (o + 11),
   nodesBody (o + 17) (o + 15) (o + 16) pC3 (o + 13),
   distinctBody, twiceBody, zeroThreeBody, bitsBody, pickBody,
   roundBody (o + 22) (o + 17), rowBody (o + 23), gridBody (o + 24),
   paramsBody (o + 1) (o + 2) (o + 3),
   prepBody (o + 4) (o + 8) (o + 7) (o + 9) (o + 18) (o + 21),
   coreBody (o + 26) (o + 27) (o + 25) (o + 19) (o + 20) (o + 17),
   hostBody κ (o + 28)]

theorem claim_CH20_Theorem_5_1 : Claim.CH20_Theorem_5_1 lightModel :=
  claim_CH20_Theorem_5_1_of_host fun κ =>
    ⟨fun P₀ pC3 T r hsol => ⟨chBodies κ pC3 P₀.length, P₀.length + 29,
      hostBody κ (P₀.length + 28),
      by simpa using getElem?_append_append (P₀ := P₀) (B := chBodies κ pC3 P₀.length) [] (i := 29) rfl,
      fun R lim d x μ fr hpre hok => by
        rw [List.append_assoc]
        have L : ∀ {i : ℕ} {body : Stmt}, (chBodies κ pC3 P₀.length)[i]? = some body →
            (P₀ ++ (chBodies κ pC3 P₀.length ++ R))[P₀.length + i]? = some body :=
          fun h => getElem?_append_append R h
        have hclog : ∀ k, Nat.clog 2 k ≤ Nat.log 2 k + 1 := fun k =>
          Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) k).le
        have hEmod : EmodSpec lim _ _ := fun _ _ V M x _ hM hx ho => by
          have := emodRounds_le (M := M) (show x.natAbs ≤ V by have := abs_le.mp hx; omega)
          have hw := ho.word; simp only [emodNeed] at hw; push_cast at hw
          exact (emod_meets (L (i := 0) rfl) ⟨hM, ho.space, hw, ho.cells⟩ hx).mono_time (by unfold tEmod emodTime; omega)
        have hResid := resid_spec (L (i := 10) rfl) hEmod
        have hTally := tally_spec (lim := lim) (L (i := 11) rfl)
        have hColl := coll_spec (L (i := 12) rfl) hResid hTally
        have hNodes := nodes_spec ⟨hsol, L (i := 17) rfl,
          modulusSpec_of (L (i := 15) rfl) (L (i := 14) rfl) hColl,
          nodeArray_spec (L (i := 16) rfl) hResid hTally,
          heavy_spec (L (i := 13) rfl) hResid hTally⟩
        exact host_spec (core_spec (L (i := 28) rfl)
          (params_spec (L (i := 26) rfl)
            (fun _ _ _ hw => (log2_meets (L (i := 1) rfl) _ (by push_cast; omega)).mono_time (by unfold tLog2 log2Time; omega))
            (fun _ z _ hw => (clog2_meets (L (i := 2) rfl) _ (by push_cast; omega)).mono_time (by have := hclog z; unfold tLog2 clog2Time; omega))
            (L (i := 3) rfl))
          (prep_spec (L (i := 27) rfl)
            (fun _ _ m _ _ hout ho => by
              have hw := ho.word; simp only [primesNeed] at hw; push_cast at hw
              exact (sieve_meets (L (i := 4) rfl) ⟨ho.space, by omega, hout, ho.cells⟩).mono
                (by unfold tPrimes sieveTime; rw [mul_assoc 15, mul_assoc 60, mul_add m, mul_add m]; omega)
                fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono fun _ ha => ⟨ha.2, Or.inl ha.1⟩⟩)
            (L (i := 8) rfl) (L (i := 7) rfl)
            (fun _ _ _ _ xs _ hseg _ hbl ho => by
              have hw := ho.word; have hd := ho.depth; simp only [sortNeed] at hw hd; push_cast at hw
              have hc := hclog xs.length
              exact (sort_meets ⟨L (i := 9) rfl, L (i := 5) rfl, L (i := 6) rfl, L (i := 7) rfl⟩
                ho.space (by omega) hseg hbl ho.cells _ (by omega)).mono
                (by have := Nat.mul_le_mul_left xs.length hc; unfold tSort sortTime; rw [mul_assoc 80, mul_add xs.length] at *; omega)
                fun _ _ h => h)
            (distinct_spec (L (i := 18) rfl)) (bits_spec (L (i := 21) rfl)))
          (grid_spec (L (i := 25) rfl) (row_spec (L (i := 24) rfl) (round_spec (L (i := 23) rfl) (pick_spec (L (i := 22) rfl)) hNodes)))
          (twice_spec (L (i := 19) rfl)) (zeroThree_spec (L (i := 20) rfl)) hNodes) hpre hok⟩,
      fun r hr => polyNeed_chNeed κ r hr⟩

end Light.Sec3.ChanHe
