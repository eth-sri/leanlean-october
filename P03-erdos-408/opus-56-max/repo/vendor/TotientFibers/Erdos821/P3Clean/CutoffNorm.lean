module

public import Erdos821.P3Clean.SmallAverage
public import Erdos821.P3Clean.ConditionedNorm
public import Erdos821.P3Clean.Damping

/-! The finite conditioned estimate controls the original projected clean memory kernel. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph Erdos821.S2Core

theorem clean_projected_norm (F) (r : MemoryParameters F) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J m n B : ℕ) (A : Model F P J m) (theta : ℝ) (i : Fin n) (C : ℝ), 0 ≤ C →
        (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
        (∀ theta' : ℝ, ∀ forward : Bool,
          NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta' forward) C) →
        NormBound (P.memoryMass F J n)
          (projectKernel (fun s => P.memorySize s ≤ B)
            (memoryEdgeKernel A n r.rho theta i .clean (fun _ _ _ => 1)))
          (C * L x ^ Cs) := by
  obtain ⟨Cs, hraw⟩ := show ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x → ∀ (J m n B : ℕ) [Fintype (CutPendingState P B)] (A : Model F P J m) (theta : ℝ) (forward : Bool) (C : ℝ), 0 ≤ C → (∀ a : BetweenState P (J + F.ell) B, 0 ≤ betweenMass F n a) → (∀ d : SmallLabels P J, NormBound (betweenMass F n (B := B)) (bigAveragedConditionedKernel A n theta forward (B := B) d) C) → NormBound (coordinateMass F J n B) (bigAveragedRawKernel A n theta forward (B := B)) (C * L x ^ Cs) by
      obtain ⟨Cs, hentryNorm⟩ := clean_norm_from_entry F
      refine ⟨Cs, ?_⟩
      intro x P hP hL J m n B _ A theta forward C hC hm hH
      apply hentryNorm x P hP hL J n B
        _
        _ C hC hm hH
      intro a b
      have hV (g : P.SmallGroup) : 0 < P.V g.val := F.vMin_pos.trans_le ((hP.2.2.2.2.1 g.val).1)
      have h := show (smallMarkMass P (J + F.ell) : ℂ) * bigAveragedRawKernel A n theta forward a b = if smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val then star (physicalSmallCoefficient F P J a.2.2.val.1) * physicalSmallCoefficient F P J b.2.2.val.1 * bigAveragedConditionedKernel A n theta forward (smallArrayPrefix J F.ell a.1) a.2 b.2 else 0 by
          have he (p q : P.BigPermutations (J + F.ell)) :
              smallMarkMass P (J + F.ell) *
                coordinateRawKernel A n theta forward (permuteCoordinateBig p a) (permuteCoordinateBig q b) =
              if smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val then
                star (physicalSmallCoefficient F P J a.2.2.val.1) *
                  physicalSmallCoefficient F P J b.2.2.val.1 *
                  cutoffConditionedKernel A n theta forward (smallArrayPrefix J F.ell a.1)
                    (permuteBetween p a.2) (permuteBetween q b.2) else 0 := show (smallMarkMass P (J + F.ell) : ℂ) * rawCleanKernel A n theta forward (a.2.2.val.1, joinLabels a.1 (P.actBig p a.2.1), a.2.2.val.2) (b.2.2.val.1, joinLabels b.1 (P.actBig q b.2.1), b.2.2.val.2) = if smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val then star (physicalSmallCoefficient F P J a.2.2.val.1) * physicalSmallCoefficient F P J b.2.2.val.1 * conditionedKernel A n theta forward (smallArrayPrefix J F.ell a.1) (P.actBig p a.2.1, a.2.2.val) (P.actBig q b.2.1, b.2.2.val) else 0 by
                        unfold rawCleanKernel
                        rw [Finset.mul_sum]
                        simp_rw [rawCleanPattern_sum_split A n theta forward _ a.1 b.1 (P.actBig p a.2.1) (P.actBig q b.2.1) a.2.2.val b.2.2.val hV]
                        by_cases hs : smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val
                        · simp only [ite_eq_left hs]
                          rw [← Finset.mul_sum]
                          rfl
                        · simp only [ite_eq_right hs, Finset.sum_const_zero]
          unfold bigAveragedRawKernel bigAveragedConditionedKernel
          rw [mul_left_comm, Finset.mul_sum]
          simp_rw [Finset.mul_sum, he]
          by_cases hs : smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val
          · simp only [ite_eq_left hs]
            ring
          · simp only [ite_eq_right hs, Finset.sum_const_zero, mul_zero]
      by_cases hs : smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val
      · rw [ite_eq_left hs] at h
        simp only [smallCleanGate] at hs
        grind
      · rw [ite_eq_right hs] at h
        simp only [smallCleanGate] at hs
        grind
  refine ⟨Cs, ?_⟩
  intro x P hP hL J m n B A theta i C hC hb hbig
  let : Fintype (CutPendingState P B) := Fintype.ofFinite _
  have hV (g : P.Group) : 0 < P.V g := F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1
  have hm := memoryMass_nonneg (P := P) (F := F) J n hV hb
  have hCC : 0 ≤ C * L x ^ Cs := by positivity
  let e := cutoffStateCoordinates P (J + F.ell) B
  have hcut := show NormBound (fun b => (coordinateMass F J n B) (e b)) (fun a b => (averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (edgeForward i) (B := B))) (e a) (e b)) (C * L x ^ Cs) by
      classical
      intro s t f g
      have h := (normBound_averageSmallCoordinateKernel F J n B _ _ (hraw x P hP hL J m n B A theta (edgeForward i) C hC (by
          intro a
          apply mul_nonneg
          · apply Finset.prod_nonneg
            intro g _
            apply Finset.prod_nonneg
            grind [tiltedMu_pos]
          · unfold pendingMass
            apply mul_nonneg
            · positivity
            · apply Finset.prod_nonneg
              intro g _
              exact groupMemoryMass_nonneg F P n g.val (hb g) _) (fun d => by
          have hm (a : P.BigLabels (J + F.ell)) : 0 ≤ tiltedIdealMass F n a := by
            exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ =>
              (tiltedMu_pos F P n g.val (a g i) (hb g _)).le))
          have hw (a : CutPendingState P B) : 0 ≤ pendingMass F n a.val := by
            unfold pendingMass
            exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun g _ =>
              groupMemoryMass_nonneg F P n g.val (hb g) (a.val.2 g)))
          have hf (psi : AddChar (PendingCycle P B) ℂ) :
              NormBound (tiltedIdealMass F n) (fourierFibre (symmetricCycleKernel A n B theta (edgeForward i) d) psi) C := by
            obtain ⟨theta', he⟩ := show ∃ theta' : ℝ, ∀ a b : P.BigLabels (J + F.ell), fourierFibre (symmetricCycleKernel A n B theta (edgeForward i) d) psi a b = smallSignedCoefficient A (edgeForward i) d * tiltedBannedKernel A n theta' (edgeForward i) a b by
                obtain ⟨theta', ht⟩ := show ∃ theta' : ℝ, ∀ a b : P.BigLabels (J + F.ell), fourierFibre (regularCycleKernel A n B theta (edgeForward i) d) psi a b = smallSignedCoefficient A (edgeForward i) d * tiltedBannedRaw A n theta' (edgeForward i) a b by
                    obtain ⟨t, ht⟩ := show ∃ theta : ℝ, ∀ (ν : Pattern P J F.ell m) (a : P.BigLabels (J + F.ell)) (u : P.BigAux J), psi (cycleDisplacement A B ν (edgeForward i) d a u) = phase (theta * (ν.DBig a u : ℝ)) by
                        obtain ⟨theta, ht⟩ := show ∃ theta : ℝ, ∀ n : ℕ, psi (n • dilationCycleStep A B (edgeForward i) d) = phase (theta * n) by
                            obtain ⟨theta, ht⟩ := exists_phase_of_norm_one _ (psi.norm_apply (dilationCycleStep A B (edgeForward i) d))
                            refine ⟨theta, ?_⟩
                            intro n
                            rw [AddChar.map_nsmul_eq_pow, ← ht, phase_nat_mul]
                        exact ⟨theta, fun ν a u => ht _⟩
                    let base : ℝ := ((if edgeForward i then A.k else -A.k) * prefixPrimeProduct J d : ℤ)
                    refine ⟨theta * base + t, ?_⟩
                    intro a b
                    rw [regularCycleKernel_fibre]
                    simp only [tiltedBannedRaw, Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro v _
                    apply Finset.sum_congr rfl
                    intro u _
                    by_cases h : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u
                    · simp only [ite_eq_left h, bigCleanCoefficient, ht, bigStep_real]
                      have hp : phase (theta * (base * (A.pattern v).DBig a u)) *
                          phase (t * (A.pattern v).DBig a u) =
                          phase ((theta * base + t) * (A.pattern v).DBig a u) := by
                        rw [← mul_assoc]
                        rw [← phase_add]
                        congr 1
                        ring
                      grind
                    grind
                refine ⟨theta', ?_⟩
                intro a b
                rw [symmetricCycleKernel_fibre]
                simp only [ht, tiltedBannedKernel, Finset.mul_sum]
                ring
            have h := normBound_mul_endpoints hm hC ((fun theta' => hbig theta' (edgeForward i)) theta')
              (fun _ => smallSignedCoefficient A (edgeForward i) d) (fun _ => 1)
              (fun _ => (show ‖smallSignedCoefficient A (edgeForward i) d‖ = 1 by
                  unfold smallSignedCoefficient
                  split_ifs <;> simp only [norm_star, imaginaryPower_norm]).le) (fun _ => by simp)
            have hk : fourierFibre (symmetricCycleKernel A n B theta (edgeForward i) d) psi =
                fun a b => smallSignedCoefficient A (edgeForward i) d * tiltedBannedKernel A n theta' (edgeForward i) a b :=
              by grind
            grind
          rw [show bigAveragedConditionedKernel A n theta (edgeForward i) (B := B) d = controlledKernel (symmetricCycleKernel A n B theta (edgeForward i) d) (cycleAct (pendingTranslationEquiv (P := P) B 1)) by
              funext a b
              simp only [bigAveragedConditionedKernel, cutoffConditionedKernel_cycle, permuteBetween]
              change (bigSymmetryFactor P (J + F.ell) *
                ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), ∑ r : PendingCycle P B,
                  if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
                    regularCycleKernel A n B theta (edgeForward i) d (P.actBig p a.1) (P.actBig q b.1) r else 0) = _
              rw [show (∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), ∑ r : PendingCycle P B, if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then regularCycleKernel A n B theta (edgeForward i) d (P.actBig p a.1) (P.actBig q b.1) r else 0) = ∑ r : PendingCycle P B, ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then regularCycleKernel A n B theta (edgeForward i) d (P.actBig p a.1) (P.actBig q b.1) r else 0 by
                  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                    (f := fun q r => if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
                      regularCycleKernel A n B theta (edgeForward i) d (P.actBig _ a.1) (P.actBig q b.1) r else 0)]
                  rw [Finset.sum_comm], Finset.mul_sum]
              unfold controlledKernel
              apply Finset.sum_congr rfl
              intro r _
              by_cases h : cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2
              · simp only [ite_eq_left h, symmetricCycleKernel]
              · simp only [ite_eq_right h, Finset.sum_const_zero, mul_zero]]
          exact normBound_controlledKernel (tiltedIdealMass F n) (fun a : CutPendingState P B => pendingMass F n a.val)
            (cycleAct (pendingTranslationEquiv (P := P) B 1))
            (cycleAct_preserves_weight (pendingTranslationEquiv (P := P) B 1)
              (fun a => pendingMass F n a.val)
              (fun a => show pendingMass F n (translatePending 1 a.val) = pendingMass F n a.val by simp only [pendingMass, translatePending, translateMemory_groupMass]))
            (by
                intro r d v
                rw [add_comm _ _]
                rfl) (symmetricCycleKernel A n B theta (edgeForward i) d) C hm hw hC hf))) (s.map e.toEmbedding) (t.map e.toEmbedding)
        (fun a => f (e.symm a)) (fun b => g (e.symm b))
      simpa  using h
  rw [show (fun s : {s : P.MemoryState (J + F.ell) // P.memorySize s ≤ B} => coordinateMass F J n B (e s)) = fun s => P.memoryMass F J n s.val by
      funext s
      simpa only [e, Equiv.symm_apply_apply] using coordinateMass_eq_memoryMass F J n B (e s), show (fun s t : {s : P.MemoryState (J + F.ell) // P.memorySize s ≤ B} => averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (edgeForward i) (B := B)) (e s) (e t)) = fun s t => cleanEdgeKernel A n 1 theta i s.val t.val by
      funext s t
      simpa only [e, Equiv.symm_apply_apply] using averageSmallCoordinateKernel_clean A n theta i (e s) (e t)] at hcut
  have h := normBound_mul_endpoints hm hCC (normBound_subtype_project (P.memoryMass F J n) (cleanEdgeKernel A n 1 theta i)
        (fun s => P.memorySize s ≤ B) (C * L x ^ Cs) hm hCC hcut)
    (fun s => (pendingDamping r.rho s : ℂ)) (fun s => (pendingDamping r.rho s : ℂ))
    (fun s => by simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pendingDamping_nonneg r s)] using pendingDamping_le_one r s)
    (fun s => by simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pendingDamping_nonneg r s)] using pendingDamping_le_one r s)
  have he : (fun s t => pendingDamping r.rho s *
      projectKernel (fun s => P.memorySize s ≤ B) (cleanEdgeKernel A n 1 theta i) s t *
        pendingDamping r.rho t) =
      projectKernel (fun s => P.memorySize s ≤ B)
        (memoryEdgeKernel A n r.rho theta i .clean (fun _ _ _ => 1)) := by
    funext s t
    unfold projectKernel
    rw [memoryEdgeKernel_rho, memoryEdgeKernel_clean]
    simp
  grind
