module

public import PottsDiscontinuity.FK.FrozenBridge
public import PottsDiscontinuity.Torus.DiamondGraph

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusRC

open MeasureTheory Torus Finset
open scoped Classical

variable {N M : ℕ}

/-!
# The critical random-cluster probability on the indexed diamond torus

Normalize the actual indexed-edge weight `torusRCWeight` of `Torus/DiamondGraph.lean`,
retaining loops and parallel edges
for small periods. No identification with a simple-graph configuration space
is required to define this law.
-/

theorem criticalParameter_pos (q : Set.Ici 1) :
    0 < (rcCriticalParameter q).val := 
  div_pos (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one q.property)) (by positivity)

theorem criticalParameter_lt_one (q : Set.Ici 1) :
    (rcCriticalParameter q).val < 1 := (div_lt_one (by positivity)).2 (by linarith)

theorem torusRCWeight_pos (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    0 < torusRCWeight hN hM q A := mul_pos (mul_pos (pow_pos (criticalParameter_pos q) _) (pow_pos (sub_pos.2 (criticalParameter_lt_one q)) _)) (pow_pos (lt_of_lt_of_le zero_lt_one q.property) _)

/-- Sum over all indexed configurations, including isolated vertices in the weight. -/
def torusRCPartition (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) : ℝ :=
  FK.FiniteProbability.partition (torusRCWeight hN hM q)

theorem torusRCPartition_pos (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) : 0 < torusRCPartition hN hM q :=
  FK.FiniteProbability.partition_pos _ (torusRCWeight_pos hN hM q)

/-- The normalized mass of an indexed configuration. -/
def torusRCMass (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (A : RCConfig N M) : ℝ :=
  torusRCWeight hN hM q A / torusRCPartition hN hM q

theorem torusRCMass_pos (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    0 < torusRCMass hN hM q A :=
  div_pos (torusRCWeight_pos hN hM q A) (torusRCPartition_pos hN hM q)

theorem sum_torusRCMass (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) : ∑ A, torusRCMass hN hM q A = 1 :=
  FK.FiniteProbability.sum_probability _ (torusRCWeight_pos hN hM q)

/-- The probability mass function of the critical indexed diamond-torus law. -/
def torusRCPMF (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) : PMF (RCConfig N M) :=
  FK.FiniteProbability.pmf _ (torusRCWeight_pos hN hM q)

theorem torusRCPMF_apply (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCPMF hN hM q A = ENNReal.ofReal (torusRCMass hN hM q A) := rfl

/-- The critical torus RC probability measure, with the product discrete sigma-field. -/
def torusRCMeasure (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) : Measure (RCConfig N M) :=
  (torusRCPMF hN hM q).toMeasure

instance torusRCMeasure_isProbabilityMeasure (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) : IsProbabilityMeasure (torusRCMeasure hN hM q) := by
  unfold torusRCMeasure
  infer_instance

/-- Real-valued event probability under the critical torus RC measure. -/
def torusRCProbability (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (E : Set (RCConfig N M)) : ℝ :=
  (torusRCMeasure hN hM q).real E

theorem torusRCMeasure_singleton (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCMeasure hN hM q {A} = ENNReal.ofReal (torusRCMass hN hM q A) := (PMF.toMeasure_apply_singleton _ A (measurableSet_singleton A)).trans
    (torusRCPMF_apply hN hM q A)

theorem torusRCProbability_singleton (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCProbability hN hM q {A} = torusRCMass hN hM q A := by
  unfold torusRCProbability Measure.real
  rw [torusRCMeasure_singleton, ENNReal.toReal_ofReal (torusRCMass_pos hN hM q A).le]

/-! # Finite-event formulas for the indexed torus probability -/

theorem torusRCProbability_eq_sum (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    torusRCProbability hN hM q E = ∑ A, E.indicator (torusRCMass hN hM q) A := by
  have hn (A : RCConfig N M) : 0 ≤ E.indicator (torusRCMass hN hM q) A := by
    by_cases h : A ∈ E <;> simp only [Set.indicator, h, ite_true, ite_false]
    · exact (torusRCMass_pos hN hM q A).le
    · exact le_rfl
  have he : torusRCMeasure hN hM q E =
      ENNReal.ofReal (∑ A, E.indicator (torusRCMass hN hM q) A) := by
    rw [torusRCMeasure, PMF.toMeasure_apply_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun A _ => hn A)]
    apply sum_congr rfl
    intro A _
    by_cases h : A ∈ E <;> simp [h, torusRCPMF_apply]
  unfold torusRCProbability Measure.real
  rw [he, ENNReal.toReal_ofReal (sum_nonneg (fun A _ => hn A))]

theorem torusRCProbability_nonneg (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    0 ≤ torusRCProbability hN hM q E := ENNReal.toReal_nonneg

theorem torusRCProbability_le_one (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    torusRCProbability hN hM q E ≤ 1 := measureReal_le_one

theorem torusRCProbability_mono (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) {E F : Set (RCConfig N M)} (hEF : E ⊆ F) :
    torusRCProbability hN hM q E ≤ torusRCProbability hN hM q F := measureReal_mono hEF

@[simp] theorem torusRCProbability_univ (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) : torusRCProbability hN hM q Set.univ = 1 := by
  rw [torusRCProbability_eq_sum]
  simp [Set.indicator_univ, sum_torusRCMass]

@[simp] theorem torusRCProbability_empty (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) : torusRCProbability hN hM q ∅ = 0 := by
  rw [torusRCProbability_eq_sum]
  simp [Set.indicator_empty, sum_const_zero]

theorem torusRCProbability_pos_iff (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    0 < torusRCProbability hN hM q E ↔ E.Nonempty := by
  constructor
  · intro h
    by_contra he
    simp_all [torusRCProbability_empty, Set.not_nonempty_iff_eq_empty.mp]
  · rintro ⟨A, hA⟩
    have hm := torusRCProbability_mono hN hM q (Set.singleton_subset_iff.mpr hA)
    rw [torusRCProbability_singleton] at hm
    exact (torusRCMass_pos hN hM q A).trans_le hm

end PottsDiscontinuity.TorusRC
