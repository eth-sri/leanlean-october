module

public import PottsDiscontinuity.TorusRC.CPrimeEstimate
public import PottsDiscontinuity.TorusTopology.CylinderCount

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusRC

open Torus Finset SixVertex CorrLength
open scoped Classical

section

variable {N M : ℕ}

/-! # The self-dual torus weight used in the crossing argument -/

/-- The source's self-dual weight: the standard RC loop weight with the
`q^s` net correction removed. Its normalized law is the measure denoted
`\widetilde φ_T` in the proof of (3.15). -/
def torusRCTiltWeight (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (A : RCConfig N M) : ℝ :=
  torusNormalization q N M * Real.sqrt q.val ^ rcLoopCount hN hM A

theorem torusRCTiltWeight_eq_standard_div_net (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCTiltWeight hN hM q A =
      torusRCWeight hN hM q A / q.val ^ rcNetIndicator hN hM A := by
  have hpow : q.val ^ rcNetIndicator hN hM A =
      Real.sqrt q.val ^ (2 * rcNetIndicator hN hM A) := by
    calc
      _ =
          (Real.sqrt q.val ^ 2) ^ rcNetIndicator hN hM A :=
        congrArg (fun t : ℝ => t ^ rcNetIndicator hN hM A) (by
          rw [Real.sq_sqrt]
          grind)
      _ = _ := by rw [pow_mul]
  have hden : Real.sqrt q.val ^ (2 * rcNetIndicator hN hM A) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one q.property)).ne'
  rw [torusRCTiltWeight, torusRCWeight_eq_loopWeight, hpow]
  grind

/-- The tilted weight is invariant under the translated complementary duality. -/
theorem torusRCTiltWeight_translatedDual (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCTiltWeight hN hM q A =
      torusRCTiltWeight hN hM q (translatedDualConfig A) := congrArg (fun k => torusNormalization q N M * Real.sqrt q.val ^ k)
    (rcLoopCount_translatedDual hN hM A)

/-! # Comparing the self-dual tilt with the standard torus law -/

private theorem tiltWeight_pos (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    0 < torusRCTiltWeight hN hM q A := by
  rw [torusRCTiltWeight_eq_standard_div_net]
  exact div_pos (torusRCWeight_pos hN hM q A)
    (pow_pos (lt_of_lt_of_le zero_lt_one q.property) _)

/-- The self-dual tilted partition function on the indexed torus. -/
def torusRCTiltPartition (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) : ℝ := ∑ A, torusRCTiltWeight hN hM q A

theorem torusRCTiltPartition_pos (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) : 0 < torusRCTiltPartition hN hM q := Finset.sum_pos (fun A _ => tiltWeight_pos hN hM q A) Finset.univ_nonempty

/-- The unnormalized tilted mass of an event. -/
def torusRCTiltEventWeight (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (E : Set (RCConfig N M)) : ℝ :=
  ∑ A, E.indicator (torusRCTiltWeight hN hM q) A

/-- Event probability for the normalized self-dual tilted weight. -/
def torusRCTiltProbability (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (E : Set (RCConfig N M)) : ℝ :=
  torusRCTiltEventWeight hN hM q E / torusRCTiltPartition hN hM q

private theorem torusRCWeight_eq_tilt_mul_net (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCWeight hN hM q A =
      torusRCTiltWeight hN hM q A * q.val ^ rcNetIndicator hN hM A := by
  rw [torusRCTiltWeight_eq_standard_div_net]
  field_simp [(pow_pos (lt_of_lt_of_le zero_lt_one q.property) _).ne']

private theorem netCorrection_bounds (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (A : RCConfig N M) :
    1 ≤ q.val ^ rcNetIndicator hN hM A ∧
      q.val ^ rcNetIndicator hN hM A ≤ q.val := by
  have hnet : rcNetIndicator hN hM A = 0 ∨ rcNetIndicator hN hM A = 1 := by
    unfold rcNetIndicator
    split <;> simp
  aesop

private theorem torusRCWeight_tilt_bounds (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusRCTiltWeight hN hM q A ≤ torusRCWeight hN hM q A ∧
      torusRCWeight hN hM q A ≤ q.val * torusRCTiltWeight hN hM q A := by
  rw [torusRCWeight_eq_tilt_mul_net]
  have h := netCorrection_bounds hN hM q A
  refine ⟨?_, ?_⟩
  · calc
      _ = torusRCTiltWeight hN hM q A * 1 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left h.1 (tiltWeight_pos hN hM q A).le
  · calc
      _ ≤
          torusRCTiltWeight hN hM q A * q.val :=
        mul_le_mul_of_nonneg_left h.2 (tiltWeight_pos hN hM q A).le
      _ = _ := by ring

theorem torusRCTiltPartition_le_standard (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) :
    torusRCTiltPartition hN hM q ≤ torusRCPartition hN hM q := Finset.sum_le_sum fun A _ => (torusRCWeight_tilt_bounds hN hM q A).1

theorem torusRCPartition_le_q_mul_tilt (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) :
    torusRCPartition hN hM q ≤ q.val * torusRCTiltPartition hN hM q := by
  unfold torusRCTiltPartition torusRCPartition FK.FiniteProbability.partition
  calc
    _ ≤ ∑ A, q.val * torusRCTiltWeight hN hM q A :=
      Finset.sum_le_sum fun A _ => (torusRCWeight_tilt_bounds hN hM q A).2
    _ = _ := by rw [Finset.mul_sum]

private theorem torusRCTiltEventWeight_nonneg (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    0 ≤ torusRCTiltEventWeight hN hM q E := by
  unfold torusRCTiltEventWeight
  apply Finset.sum_nonneg
  intro A _
  by_cases hA : A ∈ E
  · simp [Set.indicator, hA]
    exact (tiltWeight_pos hN hM q A).le
  · simp_all

private theorem torusRCTiltEventWeight_le_standard_numerator
    (hN : Even N) (hM : Even M) (q : Set.Ici 1)
    (E : Set (RCConfig N M)) :
    torusRCTiltEventWeight hN hM q E ≤
      ∑ A, E.indicator (torusRCWeight hN hM q) A := by
  unfold torusRCTiltEventWeight
  apply Finset.sum_le_sum
  intro A _
  by_cases hA : A ∈ E
  · simp [Set.indicator, hA]
    exact (torusRCWeight_tilt_bounds hN hM q A).1
  · simp_all

private theorem torusRCEventWeight_le_q_mul_tilt_numerator
    (hN : Even N) (hM : Even M) (q : Set.Ici 1)
    (E : Set (RCConfig N M)) :
    ∑ A, E.indicator (torusRCWeight hN hM q) A ≤
      q.val * torusRCTiltEventWeight hN hM q E := by
  unfold torusRCTiltEventWeight
  calc
    _ ≤ ∑ A, q.val * E.indicator (torusRCTiltWeight hN hM q) A := by
      apply Finset.sum_le_sum
      intro A _
      by_cases hA : A ∈ E
      · simp [Set.indicator, hA]
        exact (torusRCWeight_tilt_bounds hN hM q A).2
      · simp_all
    _ = _ := by rw [Finset.mul_sum]

private theorem torusRCProbability_eq_standard_weight_ratio
    (hN : Even N) (hM : Even M) (q : Set.Ici 1)
    (E : Set (RCConfig N M)) :
    torusRCProbability hN hM q E =
      (∑ A, E.indicator (torusRCWeight hN hM q) A) /
        torusRCPartition hN hM q := by
  rw [torusRCProbability_eq_sum]
  calc
    _ = ∑ A, E.indicator (torusRCWeight hN hM q) A /
          torusRCPartition hN hM q := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : A ∈ E
      · simp [Set.indicator, hA, torusRCMass]
      · simp_all
    _ = _ := by
      rw [← Finset.sum_div]

/-- Standard and self-dual tilted event probabilities differ by at most one
factor of `q`, uniformly in the event and the torus periods. -/
theorem torusRCTiltProbability_comparison (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    torusRCTiltProbability hN hM q E / q.val ≤
        torusRCProbability hN hM q E ∧
      torusRCProbability hN hM q E ≤
        q.val * torusRCTiltProbability hN hM q E := by
  have hstdZ := torusRCPartition_pos hN hM q
  have htiltZ := torusRCTiltPartition_pos hN hM q
  have hnumT := torusRCTiltEventWeight_nonneg hN hM q E
  have hdenSupper := torusRCPartition_le_q_mul_tilt hN hM q
  have hdenSlower := torusRCTiltPartition_le_standard hN hM q
  have hnumLower := torusRCTiltEventWeight_le_standard_numerator hN hM q E
  have hnumUpper := torusRCEventWeight_le_q_mul_tilt_numerator hN hM q E
  rw [torusRCTiltProbability, torusRCProbability_eq_standard_weight_ratio]
  constructor
  · simpa [div_div, mul_comm] using by
        apply (div_le_div_iff₀
          (mul_pos (lt_of_lt_of_le zero_lt_one q.property) htiltZ) hstdZ).2
        nlinarith
  · have hratio : (∑ A, E.indicator (torusRCWeight hN hM q) A) /
        torusRCPartition hN hM q ≤
          (q.val * torusRCTiltEventWeight hN hM q E) /
            torusRCTiltPartition hN hM q := by
      apply (div_le_div_iff₀ hstdZ htiltZ).2
      nlinarith
    grind

/-! # Complementary duality invariance of the tilted torus law -/

private theorem translatedDualConfig_apply_nxt (A : RCConfig N M)
    (v : Fin N × Fin M) :
    translatedDualConfig A (nxt v.1, v.2) = Bool.not (A v) := by
  rw [translatedDualConfig, shiftRCConfig_nxt]
  rfl

/-- Translation followed by complementation is a bijection of indexed torus
configurations. Its inverse uses the opposite horizontal shift. -/
def translatedDualConfigEquiv : RCConfig N M ≃ RCConfig N M where
  toFun := translatedDualConfig
  invFun A := fun v => Bool.not (A (nxt v.1, v.2))
  left_inv A := by
    funext v
    change Bool.not (translatedDualConfig A (nxt v.1, v.2)) = A v
    rw [translatedDualConfig_apply_nxt]
    simp
  right_inv A := by
    funext v
    simpa only [nxt, prv, Equiv.apply_symm_apply, Bool.not_not] using translatedDualConfig_apply_nxt
      (fun w => Bool.not (A (nxt w.1, w.2))) (prv v.1, v.2)

private theorem torusRCTiltEventWeight_translatedDual
    (hN : Even N) (hM : Even M) (q : Set.Ici 1)
    (E : Set (RCConfig N M)) :
    torusRCTiltEventWeight hN hM q E =
      torusRCTiltEventWeight hN hM q
        (translatedDualConfig ⁻¹' E) := by
  unfold torusRCTiltEventWeight
  calc
    _ =
        ∑ A, E.indicator (torusRCTiltWeight hN hM q)
          (translatedDualConfigEquiv A) := (Equiv.sum_comp translatedDualConfigEquiv
        (E.indicator (torusRCTiltWeight hN hM q))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      change (if translatedDualConfig A ∈ E then
          torusRCTiltWeight hN hM q (translatedDualConfig A) else 0) =
        if translatedDualConfig A ∈ E then torusRCTiltWeight hN hM q A else 0
      by_cases hA : translatedDualConfig A ∈ E
      · simp [hA, ite_true]
        exact (torusRCTiltWeight_translatedDual hN hM q A).symm
      · simp_all

/-- The normalized self-dual tilt assigns the same probability to an event and
to its inverse image under translated complementary duality. -/
theorem torusRCTiltProbability_translatedDual (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    torusRCTiltProbability hN hM q E =
      torusRCTiltProbability hN hM q (translatedDualConfig ⁻¹' E) := by
  unfold torusRCTiltProbability
  rw [torusRCTiltEventWeight_translatedDual]

/-- Translated complementary duality transfers a standard-law event bound with
the exact `q^2` loss used for the source's torus duality step. -/
theorem torusRCProbability_translatedDual_lower (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    torusRCProbability hN hM q (translatedDualConfig ⁻¹' E) / q.val ^ 2 ≤
      torusRCProbability hN hM q E := by
  have hqpos := lt_of_lt_of_le zero_lt_one q.property
  calc
    _ ≤
        (q.val * torusRCTiltProbability hN hM q (translatedDualConfig ⁻¹' E)) /
          q.val ^ 2 :=
      div_le_div_of_nonneg_right (torusRCTiltProbability_comparison hN hM q
        (translatedDualConfig ⁻¹' E)).2 (pow_pos hqpos _).le
    _ = torusRCTiltProbability hN hM q E / q.val := by
      rw [torusRCTiltProbability_translatedDual hN hM q E]
      field_simp [hqpos.ne']
    _ ≤ _ := (torusRCTiltProbability_comparison hN hM q E).1

/-! # Winding by finite energy at the seam -/

/-- A uniform surgery factor covering both openings and closings. Its square
allows one complete block to be reserved for the seam-free terminal surgery. -/
def torusRCSurgeryEnergy (q : Set.Ici (1 : ℝ)) : ℝ :=
  min (1-(rcCriticalParameter q).val) (fkOpenEnergy (torusRCBridgeParameters q)) ^ 2

theorem torusRCSurgeryEnergy_pos (q : Set.Ici 1) : 0 < torusRCSurgeryEnergy q :=
  pow_pos (lt_min (sub_pos.mpr (criticalParameter_lt_one q)) (fkOpenEnergy_pos _)) _

/-- Finite-energy completion with k=floor(M/(2n))-1. Reserving the final
complete block guarantees that the chain itself never uses the seam. -/
theorem primalWinding_probability_ge_double (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (q : Set.Ici 1) (n : ℕ) (hn : 0 < n) (h4n : 4*n ≤ M)
    (i : Fin (3*n+1)) (hi : Even (i.val : ℤ)) :
    torusRCSurgeryEnergy q ^ (2*n+N) *
      torusRCProbability hN hM q (rectangleDoubleConnection hNp hMp n i) ^
        (M/(2*n)-1) ≤
      torusRCProbability hN hM q (primalWindingSingleSeam hNp hMp hM (3*n+1)) := by
  let k := M/(2*n)-1
  have hdiv : 2 ≤ M/(2*n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hk : k+1 = M/(2*n) := by omega
  have hmod := Nat.mod_lt M (show 0 < 2*n by omega)
  have hsplit := Nat.mod_add_div M (2*n)
  rw [← hk,Nat.mul_add,Nat.mul_one] at hsplit
  let d := min (1-(rcCriticalParameter q).val) (fkOpenEnergy (torusRCBridgeParameters q))
  have hd0 : 0 ≤ d :=
    (lt_min (sub_pos.mpr (criticalParameter_lt_one q)) (fkOpenEnergy_pos _)).le
  have hc0 := (sub_pos.mpr (criticalParameter_lt_one q)).le
  have hfac : torusRCSurgeryEnergy q ^ (2*n+N) ≤
      (1-(rcCriticalParameter q).val)^N *
        fkOpenEnergy (torusRCBridgeParameters q)^(M-2*n*k) := by
    change (d^2)^(2*n+N) ≤ _
    rw [← pow_mul]
    apply (pow_le_pow_of_le_one hd0
      ((min_le_right _ _).trans (fkOpenEnergy_le_one _)) (show N+(M-2*n*k) ≤ 2*(2*n+N) by omega)).trans
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hd0 (min_le_left _ _) N)
      (pow_le_pow_left₀ hd0 (min_le_right _ _) (M-2*n*k))
      (pow_nonneg hd0 _) (pow_nonneg hc0 N)
  have hmul := mul_le_mul hfac (boundedRectangleChain_probability_ge hN hM hNp hMp q n i hi k)
    (pow_nonneg (torusRCProbability_nonneg hN hM q _) _)
    (mul_nonneg (pow_nonneg hc0 _) (pow_nonneg (fkOpenEnergy_pos (torusRCBridgeParameters q)).le _))
  exact hmul.trans (primalWinding_probability_ge_boundedChain hN hM hN4 hM4
    hNp hMp q n i hi k (by omega))

/-! # The source barrier lower bound from crossing, surgery, and duality -/

/-- Translated complementary duality transfers the genuine winding event into
B, with exactly the q-squared loss of the source. -/
theorem barrier_probability_ge_winding (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (q : Set.Ici 1)
    (K n : ℕ) (hmargin : K+1 ≤ 3*n) :
    torusRCProbability hN hM q (primalWindingSingleSeam hNp hMp hM K) / q.val^2 ≤
      torusRCProbability hN hM q (torusRCBarrier hNp hMp n) := by
  have hd := div_le_div_of_nonneg_right
    (torusRCProbability_mono hN hM q (primalWinding_translatedDual_mem_barrier hM hNp hMp K n hmargin)) (sq_nonneg q.val)
  exact hd.trans (torusRCProbability_translatedDual_lower hN hM q
    (torusRCBarrier hNp hMp n))

/-! # Quantitative reductions with the torus topology premises discharged

The premises that B ∩ C′ forces `U = 1` and that `U ≥ r` forces `r` distinct bottom-to-top
clusters after the seam row is closed are discharged by `TorusTopology.hBCU_proved` and
`TorusTopology.hUr_proved`. -/

/-- The proved implication B ∩ C′ ⇒ `U = 1` (`TorusTopology.hBCU_proved`) turns the full
corrected chain bound into an actual U=1 probability bound. No topological premise remains in
this finite-volume result. -/
theorem torusRCU_one_probability_ge_chain (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (hNp : 0 < N) (hMp : 0 < M)
    (hNdiv : 8 ∣ N) (q : Set.Ici 1) (n : ℕ)
    (hn : 0 < n) (h8n : 8 * n ≤ N) (hNM : N / 2 < M) :
    (fkOpenEnergy (torusRCBridgeParameters q) ^ (2 * (N / 4 + 2 * n)) *
      liftedBoxFreeConnectionProbability (torusRCBridgeParameters q) rotatedLatticeOrigin
        (N / 4) rotatedLatticeOrigin (rotatedDiagonalSite n) ^ (M / (2 * n))) *
      torusRCProbability hN hM q (torusRCBarrier hNp hMp n) ≤
      torusRCProbability hN hM q {A | rcVerticalWinding hN hM ⟨0,hMp⟩ A = 1} := by
  apply (torusCPrime_mul_barrier_lower_bound hN hM hN4 hM4 hNp hMp hNdiv q n
    hn h8n hNM).trans
  apply torusRCProbability_mono
  intro A hA
  exact TorusTopology.hBCU_proved hN hM hNp hMp hNdiv n h8n hNM A hA.1 hA.2

/-- The proved statement that `U ≥ r` forces `r` distinct bottom-to-top clusters after the
seam row is closed (`TorusTopology.hUr_proved`) discharges the premise in the finite-energy
seam cut.
The remaining step for (3.16) is the cylinder exploration estimate. -/
theorem torusRCVerticalTail_close_seam_le_unconditional
    (hN : Even N) (hM : Even M) (hMp : 0 < M)
    (q : Set.Ici 1) (r : ℕ) :
    (1 - (rcCriticalParameter q).val) ^ N *
        torusRCProbability hN hM q
          (torusRCVerticalTail hN hM ⟨0,hMp⟩ r) ≤
      torusRCProbability hN hM q
        (torusRCSeamClosedCrossingEvent hN hM r ∩ torusRCSeamRowClosed hMp) :=
  torusRCVerticalTail_close_seam_le hN hM hMp q r
    (TorusTopology.hUr_proved hN hM hMp r)

end

end PottsDiscontinuity.TorusRC
