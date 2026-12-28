module

public import Mathlib
public import PottsDiscontinuity.SixVertex.Cor34BethePF

/-! # Corollary 3.4: nonvanishing of the normalized block wave -/

@[expose] public section

open Filter Topology

namespace PottsDiscontinuity.SixVertex

/-- The nonzero source coordinate wave transfers to the zero-based particle block by the
one-site shift phase. -/
theorem cor34_final_eventually_normalizedBlockWave_ne_zero {N n : ℕ}
    {p : ℝ → Fin n → ℝ} (hp : ContinuousAt p 0)
    (hp0 : p 0 = Bethe.discreteBaseSolution N n)
    (hN : 0 < N) (hn : 2 * n ≤ N) :
    ∀ᶠ ε in 𝓝[<] 0,
      cor34_normalizedBlockWave (N := N) ε (p ε) ≠ 0 := by
  have hsource := cor34_eventually_normalizedCoordinate_ne_zero hp hp0 hN hn
  filter_upwards [(hsource.filter_mono
      (by grind [nhdsWithin_le_nhds])), self_mem_nhdsWithin] with ε hsource hε
  have hpos : cor34_sourceEvenPositions =
      fun k => BetheAnsatz.positions (cor34_evenCoordinateState hn) k + 1 := by
    grind [cor34_evenCoordinateState_positions, cor34_sourceEvenPositions]
  have hcoordinate :
      cor34_normalizedCoordinate ε (p ε) cor34_sourceEvenPositions =
        Complex.exp (Complex.I * (∑ j, p ε j)) *
          cor34_normalizedCoordinate ε (p ε)
            (BetheAnsatz.positions (cor34_evenCoordinateState hn)) := by
    grind [cor34_normalizedCoordinate_eq_scaled_coordinateWave, BetheAnsatz.coordinateWave_add_one]
  have hblock :
      cor34_normalizedCoordinate ε (p ε) cor34_sourceEvenPositions =
        Complex.exp (Complex.I * (∑ j, p ε j)) *
          cor34_normalizedBlockWave  ε (p ε) (cor34_evenCoordinateState hn) := by
    assumption
  have hphase : Complex.exp (Complex.I * (∑ j, p ε j)) ≠ 0 :=
    by simp
  have hvalue :
      cor34_normalizedBlockWave  ε (p ε) (cor34_evenCoordinateState hn) ≠ 0 := by
    grind
  intro hwave
  exact hvalue (congrFun hwave _)

end PottsDiscontinuity.SixVertex
