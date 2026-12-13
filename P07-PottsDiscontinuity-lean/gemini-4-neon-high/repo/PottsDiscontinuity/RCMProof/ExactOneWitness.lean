module

public import PottsDiscontinuity.TorusRC.MeasureFacts
public import PottsDiscontinuity.TorusTopology.BarrierEvent

@[expose] public section

namespace PottsDiscontinuity.RCMProof

open PottsDiscontinuity Torus TorusRC CorrLength

def exactOneWitnessConfig (N M : ℕ) : RCConfig N M := fun e => decide (e.1.val ≠ 1)

theorem exactOneProbability_pos_of_large_eight_width
    {N M : ℕ} (q : Set.Ici (1 : ℝ)) (hN : Even N) (hM : Even M)
    (hNdiv : 8 ∣ N) (hNlarge : 8 ≤ N) (hMpos : 0 < M) (hMlarge : N / 2 < M) :
    0 < TorusRC.torusRCProbability hN hM q
      {A | rcVerticalWinding hN hM ⟨0, hMpos⟩ A = 1} := by
  have hNpos : 0 < N := by omega
  have hB : exactOneWitnessConfig N M ∈ TorusRC.torusRCBarrier hNpos hMpos 1 := by
    refine ⟨?_, ⟨⟨1, by omega⟩, by simp [exactOneWitnessConfig], fun i hi => by
      simpa [exactOneWitnessConfig] using fun h => hi (Fin.ext h)⟩⟩
    rintro ⟨u, v, hu, hv, ⟨w⟩⟩
    cases w with
    | nil => omega
    | cons hadj _ =>
      rename_i z _
      have hzx : z.val.1 = 1 := by
        have h1 : |z.val.1| = 1 := by simpa [hu] using hadj.1.1
        rw [abs_of_nonneg hadj.2.2.2.1] at h1; exact h1
      have hfirst : (TorusRC.liftedEdgeIndex hNpos hMpos u z).1.val = 1 := by
        change (TorusRC.periodicCoordinate hNpos (max u.val.1 z.val.1)).val = 1
        rw [hu, hzx, max_eq_right (by norm_num : (0 : ℤ) ≤ 1)]
        exact congrArg Fin.val (TorusTopology.periodicCoordinate_nat hNpos (⟨1, by omega⟩ : Fin N))
      exact Bool.noConfusion ((by simp [exactOneWitnessConfig, hfirst] :
        exactOneWitnessConfig N M (TorusRC.liftedEdgeIndex hNpos hMpos u z) = false).symm.trans hadj.2.1)
  have hC : exactOneWitnessConfig N M ∈ TorusRC.torusCPrime hNpos hMpos hNdiv hM 1 := by
    have hxEven := TorusRC.sourceRightColumn_even hNdiv
    have hcolLt : 3 * (N / 4) + 1 < N := by obtain ⟨k, rfl⟩ := hNdiv; omega
    have hcolIdx : TorusRC.periodicCoordinate hNpos (TorusRC.sourceRightColumn N + 1) = ⟨3 * (N / 4) + 1, hcolLt⟩ := by
      simpa [TorusRC.sourceRightColumn] using TorusTopology.periodicCoordinate_nat hNpos (⟨3 * (N / 4) + 1, hcolLt⟩ : Fin N)
    have hopen : ∀ j : Fin M, exactOneWitnessConfig N M (⟨3 * (N / 4) + 1, hcolLt⟩, j) = true := fun _ =>
      decide_eq_true_eq.mpr (by change 3 * (N / 4) + 1 ≠ 1; obtain ⟨k, rfl⟩ := hNdiv; omega)
    refine ⟨fun j _ => ?_, ?_⟩
    · let t : ℤ := 2 * (j : ℤ)
      let u := TorusRC.liftedChainSite (TorusRC.sourceRightColumn N) hxEven 1 j
      let v := TorusRC.liftedChainSite (TorusRC.sourceRightColumn N) hxEven 1 (j + 1)
      let z : RotatedVertex := ⟨(TorusRC.sourceRightColumn N + 1, t + 1), by
        rcases hxEven with ⟨x, hx⟩; exact ⟨x + j + 1, by dsimp [t]; omega⟩⟩
      have huy : u.val.2 = t := by change 2 * (1 : ℤ) * (j : ℤ) = t; simp [t]
      have hvy : v.val.2 = t + 2 := by change 2 * (1 : ℤ) * ((j + 1 : ℕ) : ℤ) = t + 2; simp [t]; ring
      have hstrip : (N / 2 : ℤ) ≤ TorusRC.sourceRightColumn N ∧ TorusRC.sourceRightColumn N + 1 ≤ (N : ℤ) := by
        obtain ⟨k, hk⟩ := hNdiv; subst hk; dsimp [TorusRC.sourceRightColumn]
        exact ⟨by exact_mod_cast (show (8 * k) / 2 ≤ 3 * ((8 * k) / 4) by omega),
               by exact_mod_cast (show 3 * ((8 * k) / 4) + 1 ≤ 8 * k by omega)⟩
      have hxu : (N / 2 : ℤ) ≤ TorusRC.sourceRightColumn N ∧ TorusRC.sourceRightColumn N ≤ (N : ℤ) :=
        ⟨hstrip.1, le_trans (by omega) hstrip.2⟩
      have hxz : (N / 2 : ℤ) ≤ TorusRC.sourceRightColumn N + 1 ∧ TorusRC.sourceRightColumn N + 1 ≤ (N : ℤ) :=
        ⟨hstrip.1.trans (by omega), hstrip.2⟩
      have hAdj1 : (TorusRC.liftedStripGraph hNpos hMpos (exactOneWitnessConfig N M) (N / 2 : ℤ) (N : ℤ)).Adj u z := by
        refine ⟨⟨by change |TorusRC.sourceRightColumn N - (TorusRC.sourceRightColumn N + 1)| = 1; norm_num,
          by rw [huy]; change |t - (t + 1)| = 1; norm_num⟩, ?_, hxu, hxz⟩
        have h1 : (TorusRC.liftedEdgeIndex hNpos hMpos u z).1 = ⟨3 * (N / 4) + 1, hcolLt⟩ := by
          change TorusRC.periodicCoordinate hNpos (max (TorusRC.sourceRightColumn N) (TorusRC.sourceRightColumn N + 1)) = _
          rw [max_eq_right (by omega)]; exact hcolIdx
        have hp : TorusRC.liftedEdgeIndex hNpos hMpos u z = (⟨3 * (N / 4) + 1, hcolLt⟩, (TorusRC.liftedEdgeIndex hNpos hMpos u z).2) := Prod.ext h1 rfl
        rw [hp]; exact hopen _
      have hAdj2 : (TorusRC.liftedStripGraph hNpos hMpos (exactOneWitnessConfig N M) (N / 2 : ℤ) (N : ℤ)).Adj z v := by
        refine ⟨⟨by change |(TorusRC.sourceRightColumn N + 1) - TorusRC.sourceRightColumn N| = 1; norm_num,
          by rw [hvy]; change |(t + 1) - (t + 2)| = 1; norm_num⟩, ?_, hxz, hxu⟩
        have h1 : (TorusRC.liftedEdgeIndex hNpos hMpos z v).1 = ⟨3 * (N / 4) + 1, hcolLt⟩ := by
          change TorusRC.periodicCoordinate hNpos (max (TorusRC.sourceRightColumn N + 1) (TorusRC.sourceRightColumn N)) = _
          rw [max_eq_left (by omega)]; exact hcolIdx
        have hp : TorusRC.liftedEdgeIndex hNpos hMpos z v = (⟨3 * (N / 4) + 1, hcolLt⟩, (TorusRC.liftedEdgeIndex hNpos hMpos z v).2) := Prod.ext h1 rfl
        rw [hp]; exact hopen _
      refine ⟨.cons hAdj1 (.cons hAdj2 .nil), fun w hw => ?_⟩
      have hR : 2 ≤ (N / 4 : ℤ) := by exact_mod_cast (show 2 ≤ N / 4 by omega)
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · simp [TorusRC.inLiftedBox]; positivity
      · change |TorusRC.sourceRightColumn N + 1 - TorusRC.sourceRightColumn N| ≤ _ ∧ |(t + 1) - u.val.2| ≤ _
        rw [huy]; constructor <;> norm_num <;> omega
      · change |TorusRC.sourceRightColumn N - TorusRC.sourceRightColumn N| ≤ _ ∧ |v.val.2 - u.val.2| ≤ _
        rw [huy, hvy]; constructor <;> norm_num <;> omega
    · have hy : TorusRC.liftedChainSite (TorusRC.sourceRightColumn N) hxEven 1 (M / (2 * 1)) =
          TorusRC.liftedColumnSite (TorusRC.sourceRightColumn N) M hxEven (by exact_mod_cast hM) := by
        rcases hM with ⟨m, rfl⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · change 2 * (1 : ℤ) * (((m + m) / (2 * 1) : ℕ) : ℤ) = ((m + m : ℕ) : ℤ)
          have : (m + m) / (2 * 1) = m := by omega
          rw [this]; push_cast; ring
      rw [hy]; exact ⟨.nil, by simp [TorusRC.inLiftedBox]; positivity⟩
  exact (TorusRC.torusRCProbability_pos_iff hN hM q _).2
    ⟨exactOneWitnessConfig N M, TorusTopology.hBCU_proved hN hM hNpos hMpos hNdiv 1 (by omega) hMlarge _ hB hC⟩

end PottsDiscontinuity.RCMProof
