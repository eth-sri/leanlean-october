module

public import Erdos821.P4Cancel.Reindex
public import Erdos821.P4Bridge.Bridge
public import Mathlib.Algebra.Order.Ring.Star

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Cancel

open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups}

/-- `SymmetricFullComponentTask`, transported to big labels: the tail-averaged
full component of one side of a symmetric test is small. -/
lemma sideFull_tail_norm (hSFC : SymmetricFullComponentTask) (hV : ∀ g, 0 < P.V g)
    (J ell m) (hm : 1 ≤ m) (hell : 1 ≤ ell) (hmJ : m ≤ J)
    (hcond : (m + ell) * (m + ell - 1) ≤ J + ell)
    (block) (side) (F)
    (hF : ∀ π a, F (P.actBig π a) = F a) :
    idealVectorNorm P (J + ell)
        (bigCoordinateAverage P (J + ell) (tailCoordinates P J ell)
          (sideFull (sideSites (P := P) (M := J + ell) m block side) F)) ≤
      Real.sqrt ((2 * ell ^ ell / m ^ ell) ^
          (Finset.univ.filter (fun g => block g = side)).card) *
        idealVectorNorm P (J + ell) F := by
  rw [tail_sideFull hV, idealVectorNorm_flat, idealVectorNorm_flat, flatTest_of,
    ← Real.sqrt_mul (pow_nonneg (by positivity) _)]
  apply Real.sqrt_le_sqrt
  let f : ProbeSample (rowAlpha P) (J + ell) → ℂ := fun x => F ((toRows P (J + ell)).symm x)
  have hft : flatTest F = fun y => f _ := rfl
  rw [show productProbeProjection (flatW P (J + ell)) (tailSites J ell) (sideSites m block side) (flatTest F) = fun y => fullProbeComponent (rowW P) (tailSites J ell) (sideSites m block side) f (flattenRows.symm y) by
      funext y
      rw [hft]
      have h := flat_fullProbe (rowW P) (rowW_sum hV) (tailSites J ell) (sideSites m block side)
        f (flattenRows.symm y)
      grind, hft, flatSqNorm_eq (rowW P)
      (fullProbeComponent (rowW P) (tailSites J ell) (sideSites m block side) f),
    flatSqNorm_eq (rowW P) f, ← blockSet_card]
  exact hSFC _ J ell m _ _ _ f
    (rowW_nonneg hV) (rowW_sum hV) hm hell hmJ hcond (fun π x => by
        have h : (toRows P (J + ell)).symm (fun g i => x g (π g i)) =
            P.actBig (fun h => π ((rowEquiv P).symm h)) ((toRows P (J + ell)).symm x) := by
          apply (toRows P (J + ell)).injective
          rw [Equiv.apply_symm_apply]
          funext g i
          simp [PrimeGroups.actBig]
        grind)

end

end Erdos821.P4Cancel

namespace Erdos821.P4Probe

open Blueprint.Graph Erdos821.P4Cancel

noncomputable section

theorem FiniteProbeCancellationTask_proof : FiniteProbeCancellationTask := by
  intro hSFC Fd P J m hj block Q h ξ θ ζ ε hV hm hcond hε hLC
  dsimp only
  set beta : ℝ := 2 * (Fd.ell : ℝ) ^ Fd.ell / (m : ℝ) ^ Fd.ell with hbeta
  set b₁ := (Finset.univ.filter (fun g : P.BigGroup => block g = false)).card with hb₁
  set b₂ := (Finset.univ.filter (fun g : P.BigGroup => block g = true)).card with hb₂
  apply normBound_of_full_pair
  intro f g
  change ‖idealFullPair (fun a b =>
      ((Fintype.card (P.BigPermutations (J + Fd.ell)) : ℂ) ^ 2)⁻¹ *
        ∑ π : P.BigPermutations (J + Fd.ell), ∑ τ : P.BigPermutations (J + Fd.ell),
          ((probeFamily Fd P J m hj block Q h ξ).model 1 ζ).idealRaw θ
            (P.actBig π a) (P.actBig τ b)) f g‖ ≤
    (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
        (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε) *
      idealVectorNorm P (J + Fd.ell) f * idealVectorNorm P (J + Fd.ell) g
  rw [symmetrized_pair]
  set Fs := symTest P (J + Fd.ell) f with hFs
  set Gs := symTest P (J + Fd.ell) g with hGs
  set R := ((rawFamily Fd P J m).model 1 ζ).idealRaw θ with hR
  set Kp := ((probeFamily Fd P J m hj block Q h ξ).model 1 ζ).idealRaw θ with hKp
  set u := sideFull (sideSites (P := P) (M := J + Fd.ell) m block false) Fs with hu
  set v := sideFull (sideSites (P := P) (M := J + Fd.ell) m block true) Gs with hv
  set nF := idealVectorNorm P (J + Fd.ell) Fs with hnF
  set nG := idealVectorNorm P (J + Fd.ell) Gs with hnG
  set nf := idealVectorNorm P (J + Fd.ell) f with hnf
  set ng := idealVectorNorm P (J + Fd.ell) g with hng
  have hnF0 : 0 ≤ nF := Real.sqrt_nonneg _
  have hnG0 : 0 ≤ nG := Real.sqrt_nonneg _
  have hFf := symTest_norm_le hV f
  have hGg : nG ≤ ng := symTest_norm_le hV g
  have hsplit : idealFullPair R Fs Gs -
      idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b) =
      idealFullPair R u Gs + idealFullPair R (fun a => Fs a - u a) v := by
    rw [idealFullPair_sub_target, idealFullPair_sub_source]
    ring
  have hcard := show (Fintype.card (ProbeChoice P m block) : ℝ) ≤ (3 : ℝ) ^ (m * Fintype.card P.BigGroup) by
      have h1 := Fintype.card_le_of_injective (fun c : ProbeChoice P m block => c.val) Subtype.val_injective
      rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ← pow_mul] at h1
      exact_mod_cast h1.trans (Nat.pow_le_pow_left (by norm_num) _)
  have hβ1 : 0 ≤ Real.sqrt (beta ^ b₁) := Real.sqrt_nonneg _
  have hβ2 : 0 ≤ Real.sqrt (beta ^ b₂) := Real.sqrt_nonneg _
  have h3 : 0 ≤ 3 ^ (m * Fintype.card P.BigGroup) * ε := by positivity
  rw [show idealFullPair Kp Fs Gs = idealFullPair Kp Fs Gs - idealFullPair R Fs Gs + idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b) + (idealFullPair R u Gs + idealFullPair R (fun a => Fs a - u a) v) by grind]
  calc _ ≤ _ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ :=
        add_le_add (show ‖idealFullPair Kp Fs Gs - idealFullPair R Fs Gs + idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b)‖ ≤ Fintype.card (ProbeChoice P m block) * ε * nF * nG by
            rw [← correction_sum_eq hV hj block Q h ξ R Fs Gs]
            exact probeFamily_comparison_bound (by
                intro F P J m hj block Q h ξ θ ζ ε c hV hε hLC f g
                dsimp only
                let ν : Pattern P J F.ell m := choiceBase hj c.val
                let sigma : ℂ := (-1) ^ ∑ j, (ν.changed j).card
                let fA := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f
                let gB := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g
                have hmarg := Erdos821.P4Marg.PatternAveragingTask_proof
                  F P J m hj block Q h ξ θ ζ c hV f g
                rw [hmarg, Erdos821.P4Bridge.signedFullPair_eq, show ((rawFamily F P J m).model 1 ζ).idealRaw θ = rawPrefixKernel P J F.ell θ ζ by
                    funext a b
                    exact rawModel_idealRaw_eq F P J m hV θ ζ a b]
                change ‖-sigma * idealFullPair (Erdos821.P4Bridge.unsignedKernel ν block Q h ξ θ ζ) fA gB +
                  sigma * idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB‖ ≤ _
                rw [show -sigma * idealFullPair (Erdos821.P4Bridge.unsignedKernel ν block Q h ξ θ ζ) fA gB + sigma * idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB = sigma * (idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB - idealFullPair (Erdos821.P4Bridge.unsignedKernel ν block Q h ξ θ ζ) fA gB) by ring, norm_mul, show ‖sigma‖ = 1 by simp [sigma], one_mul, show idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB - idealFullPair (Erdos821.P4Bridge.unsignedKernel ν block Q h ξ θ ζ) fA gB = ∑ s : Erdos821.P4Bridge.SharedRows ν, Erdos821.P4Bridge.rowWeight (Erdos821.P4Bridge.sharedRows ν) s * Blueprint.Analytic.mellin (Erdos821.P4Bridge.rowProduct (Erdos821.P4Bridge.sharedRows ν) s) ζ * Blueprint.Analytic.comparisonError (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block false) (Erdos821.P4Bridge.sideCounts ν block true) Q h ξ (θ * Erdos821.P4Bridge.rowProduct (Erdos821.P4Bridge.sharedRows ν) s) ζ (Erdos821.P4Bridge.conditionalF ν block fA s) (Erdos821.P4Bridge.conditionalG ν block gB s) by
                    rw [Erdos821.P4Bridge.rawFullPair_conditional ν block hV θ ζ fA gB (by
                        intro s a a' b t
                        apply Erdos821.P4Bridge.bigAverage_congr_outside
                        intro g i
                        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
                        · intro hnot
                          rw [show Fin.castAdd F.ell j = ν.slot j from rfl] at hnot ⊢
                          rw [Erdos821.P4Bridge.labelJoin_slot, Erdos821.P4Bridge.labelJoin_slot]
                          by_cases hi : j ∈ ν.changed g.val
                          · by_cases hb : block g = false
                            · have hmem : ν.slot j ∈ patternSideCoordinates ν block false g := by
                                simp only [patternSideCoordinates, hb, ite_true]
                                grind
                              grind
                            · simp [Erdos821.P4Bridge.rowJoin, hi, hb]
                          · simp only [Erdos821.P4Bridge.rowJoin, hi, dite_false]
                        simp) (by
                        intro s a b b' t
                        apply Erdos821.P4Bridge.bigAverage_congr_outside
                        intro g i
                        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
                        · intro hnot
                          rw [show Fin.castAdd F.ell j = ν.slot j from rfl] at hnot ⊢
                          rw [Erdos821.P4Bridge.labelJoin_slot, Erdos821.P4Bridge.labelJoin_slot]
                          by_cases hi : j ∈ ν.changed g.val
                          · by_cases hb : block g = false
                            · simp only [Erdos821.P4Bridge.rowJoin, hi, hb, dite_true]
                            · have hmem : ν.slot j ∈ patternSideCoordinates ν block true g := by
                                simp only [patternSideCoordinates, show block g = true by grind, ite_true]
                                grind
                              grind
                          · simp only [Erdos821.P4Bridge.rowJoin, hi, dite_false]
                        simp),
                      Erdos821.P4Bridge.unsignedFullPair_conditional ν block hV, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro s _
                    rw [Erdos821.P4Bridge.analyticError_eq]
                    ring]
                obtain ⟨gF, hgF, hneF⟩ := c.property false
                obtain ⟨gT, hgT, hneT⟩ := c.property true
                let a : Erdos821.P4Bridge.SharedRows ν → ℝ := fun s => ∑ y,
                  Blueprint.Analytic.tupleWeight (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block true) y *
                    ‖Erdos821.P4Bridge.conditionalF ν block fA s y‖ ^ 2
                let b : Erdos821.P4Bridge.SharedRows ν → ℝ := fun s => ∑ x,
                  Blueprint.Analytic.tupleWeight (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block false) x *
                    ‖Erdos821.P4Bridge.conditionalG ν block gB s x‖ ^ 2
                apply (weighted_error_sum_bound (Erdos821.P4Bridge.rowWeight (Erdos821.P4Bridge.sharedRows ν)) a b
                      (fun s => Blueprint.Analytic.mellin (Erdos821.P4Bridge.rowProduct (Erdos821.P4Bridge.sharedRows ν) s) ζ)
                      (fun s => Blueprint.Analytic.comparisonError (analyticGroups P)
                        (Erdos821.P4Bridge.sideCounts ν block false) (Erdos821.P4Bridge.sideCounts ν block true) Q h ξ
                        (θ * Erdos821.P4Bridge.rowProduct (Erdos821.P4Bridge.sharedRows ν) s) ζ
                        (Erdos821.P4Bridge.conditionalF ν block fA s) (Erdos821.P4Bridge.conditionalG ν block gB s)) ε
                      (fun s => (Erdos821.P4Bridge.rowWeight_pos hV _ s).le) (fun s => Finset.sum_nonneg (fun y _ =>
                            mul_nonneg (Erdos821.P4Bridge.sideWeight_pos hV _ y).le (sq_nonneg _))) (fun s => Finset.sum_nonneg (fun x _ =>
                            mul_nonneg (Erdos821.P4Bridge.sideWeight_pos hV _ x).le (sq_nonneg _)))
                      (fun s => (Erdos821.P4Bridge.analytic_mellin_norm _ _).le) hε (fun s =>
                        hLC _ _ (by
                            change Blueprint.Analytic.bigSlots (analyticGroups P)
                              (selectedCounts (patternAuxCoordinates ν block false)) m
                            rw [Erdos821.P4Bridge.sideCounts_false_eq]
                            refine ⟨?_, fun gF => ⟨Erdos821.P4Bridge.kFalse_le _ _ gF, Erdos821.P4Bridge.kFalse_small _ _ gF⟩⟩
                            exact lt_of_lt_of_le (show 0 < Erdos821.P4Bridge.kFalse (choiceBase hj c.val : Pattern P J F.ell m) block gF.val by
                                have hcard : 0 < ((choiceBase hj c.val : Pattern P J F.ell m).changed gF.val).card :=
                                  Finset.card_pos.mpr (Erdos821.P4Bridge.choiceBase_changed_nonempty hj c.val gF hneF)
                                have hkeq : Erdos821.P4Bridge.kFalse (choiceBase hj c.val : Pattern P J F.ell m) block gF.val =
                                    ((choiceBase hj c.val : Pattern P J F.ell m).changed gF.val).card := by
                                  unfold Erdos821.P4Bridge.kFalse
                                  grind
                                omega) (by
                                apply Finset.single_le_sum (fun i _ => Nat.zero_le _)
                                exact Finset.mem_univ _)) (by
                            change Blueprint.Analytic.bigSlots (analyticGroups P)
                              (selectedCounts (patternAuxCoordinates ν block true)) m
                            rw [Erdos821.P4Bridge.sideCounts_true_eq]
                            refine ⟨?_, fun gT => ⟨Erdos821.P4Bridge.kTrue_le _ _ gT, Erdos821.P4Bridge.kTrue_small _ _ gT⟩⟩
                            exact lt_of_lt_of_le (show 0 < Erdos821.P4Bridge.kTrue (choiceBase hj c.val : Pattern P J F.ell m) block gT.val by
                                have hcard : 0 < ((choiceBase hj c.val : Pattern P J F.ell m).changed gT.val).card :=
                                  Finset.card_pos.mpr (Erdos821.P4Bridge.choiceBase_changed_nonempty hj c.val gT hneT)
                                have hkeq : Erdos821.P4Bridge.kTrue (choiceBase hj c.val : Pattern P J F.ell m) block gT.val =
                                    ((choiceBase hj c.val : Pattern P J F.ell m).changed gT.val).card := by
                                  unfold Erdos821.P4Bridge.kTrue
                                  grind
                                omega) (by
                                apply Finset.single_le_sum (fun i _ => Nat.zero_le _)
                                exact Finset.mem_univ _)) _ _ _)).trans
                unfold idealVectorNorm
                exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((show ∑ s, Erdos821.P4Bridge.rowWeight (Erdos821.P4Bridge.sharedRows ν) s * ∑ y, Blueprint.Analytic.tupleWeight (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block true) y * ‖Erdos821.P4Bridge.conditionalF ν block fA s y‖ ^ 2 ≤ ∑ a, P.idealMass a * ‖fA a‖ ^ 2 by
                    let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block false)
                    let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block true)
                    have hmean (s : Erdos821.P4Bridge.SharedRows ν) (y : Erdos821.P4Bridge.SideTuple ν block true) :
                        ‖Erdos821.P4Bridge.conditionalF ν block fA s y‖ ^ 2 ≤
                          ∑ x, ∑ t : P.BigLabels F.ell, wx x * P.idealMass t * ‖fA _‖ ^ 2 :=
                      Erdos821.P4Bridge.mean_product_sq_le wx (P.idealMass (M := F.ell))
                        (fun x => (Erdos821.P4Bridge.sideWeight_pos hV _ x).le) (fun t => (idealMass_pos P F.ell hV t).le)
                        (Erdos821.P4Bridge.sideWeight_sum hV _) (idealMass_sum P F.ell hV) (fun x t => fA _)
                    calc
                      _ ≤ ∑ s, Erdos821.P4Bridge.rowWeight (Erdos821.P4Bridge.sharedRows ν) s * ∑ y, wy y *
                          ∑ x, ∑ t : P.BigLabels F.ell, wx x * P.idealMass t * ‖fA (Erdos821.P4Bridge.labelJoin ν block s x y t)‖ ^ 2 := by
                        apply Finset.sum_le_sum
                        intro s _
                        apply mul_le_mul_of_nonneg_left _ (Erdos821.P4Bridge.rowWeight_pos hV _ s).le
                        apply Finset.sum_le_sum
                        intro y _
                        exact mul_le_mul_of_nonneg_left (hmean s y) (Erdos821.P4Bridge.sideWeight_pos hV _ y).le
                      _ = _ := by
                        rw [Erdos821.P4Bridge.sum_labels ν block]
                        simp only [Erdos821.P4Bridge.idealMass_labelJoin]
                        simp_rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro s _
                        rw [Finset.sum_comm]
                        grind).trans
                      (bigCoordinateAverage_sqNorm_le P (J + F.ell) hV (patternSideCoordinates ν block false) f))) hε)
                  (Real.sqrt_le_sqrt ((show ∑ s, Erdos821.P4Bridge.rowWeight (Erdos821.P4Bridge.sharedRows ν) s * ∑ x, Blueprint.Analytic.tupleWeight (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block false) x * ‖Erdos821.P4Bridge.conditionalG ν block gB s x‖ ^ 2 ≤ ∑ a, P.idealMass a * ‖gB a‖ ^ 2 by
                      let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block false)
                      let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) (Erdos821.P4Bridge.sideCounts ν block true)
                      have hmean (s : Erdos821.P4Bridge.SharedRows ν) (x : Erdos821.P4Bridge.SideTuple ν block false) :
                          ‖Erdos821.P4Bridge.conditionalG ν block gB s x‖ ^ 2 ≤
                            ∑ y, ∑ t : P.BigLabels F.ell, wy y * P.idealMass t * ‖gB _‖ ^ 2 :=
                        Erdos821.P4Bridge.mean_product_sq_le wy (P.idealMass (M := F.ell))
                          (fun y => (Erdos821.P4Bridge.sideWeight_pos hV _ y).le) (fun t => (idealMass_pos P F.ell hV t).le)
                          (Erdos821.P4Bridge.sideWeight_sum hV _) (idealMass_sum P F.ell hV) (fun y t => gB _)
                      calc
                        _ ≤ ∑ s, Erdos821.P4Bridge.rowWeight (Erdos821.P4Bridge.sharedRows ν) s * ∑ x, wx x *
                            ∑ y, ∑ t : P.BigLabels F.ell, wy y * P.idealMass t * ‖gB (Erdos821.P4Bridge.labelJoin ν block s x y t)‖ ^ 2 := by
                          apply Finset.sum_le_sum
                          intro s _
                          apply mul_le_mul_of_nonneg_left _ (Erdos821.P4Bridge.rowWeight_pos hV _ s).le
                          apply Finset.sum_le_sum
                          intro x _
                          exact mul_le_mul_of_nonneg_left (hmean s x) (Erdos821.P4Bridge.sideWeight_pos hV _ x).le
                        _ = _ := by
                          rw [Erdos821.P4Bridge.sum_labels ν block]
                          simp only [Erdos821.P4Bridge.idealMass_labelJoin]
                          simp_rw [Finset.mul_sum]
                          grind).trans
                        (bigCoordinateAverage_sqNorm_le P (J + F.ell) hV (patternSideCoordinates ν block true) g))) (Real.sqrt_nonneg _) (mul_nonneg hε (Real.sqrt_nonneg _))) Fd P J m hj block
                  Q h ξ θ ζ ε hV hε hLC Fs Gs) (add_le_add (show ‖idealFullPair R u Gs‖ ≤ Real.sqrt (beta ^ b₁) * nF * nG by
                rw [rawFullPair_tail_average Fd P J m hV θ ζ u Gs]
                refine (rawFullPair_bound Fd P J m hV θ ζ _ _).trans ?_
                apply mul_le_mul
                · exact sideFull_tail_norm hSFC hV J Fd.ell m hm Fd.ell_pos hj hcond block false Fs (fun π a => symTest_invariant f π a)
                · exact bigCoordinateAverage_norm_le P (J + Fd.ell) hV _ Gs
                · exact Real.sqrt_nonneg _
                · exact mul_nonneg (Real.sqrt_nonneg _) hnF0) (show ‖idealFullPair R (fun a => Fs a - u a) v‖ ≤ nF * (Real.sqrt (beta ^ b₂) * nG) by
            rw [rawFullPair_tail_average Fd P J m hV θ ζ _ v]
            refine (rawFullPair_bound Fd P J m hV θ ζ _ _).trans ?_
            apply mul_le_mul
            · exact (bigCoordinateAverage_norm_le P (J + Fd.ell) hV _ _).trans
                (show idealVectorNorm P (J + Fd.ell) (fun a => Fs a - sideFull (Erdos821.P4Cancel.sideSites m block Bool.false) Fs a) ≤ idealVectorNorm P (J + Fd.ell) Fs by
                    rw [idealVectorNorm_flat, idealVectorNorm_flat]
                    apply Real.sqrt_le_sqrt
                    rw [show flatTest (fun a => Fs a - sideFull (Erdos821.P4Cancel.sideSites m block Bool.false) Fs a) = fun x => flatTest Fs x - productFull (flatW P (J + Fd.ell)) (Erdos821.P4Cancel.sideSites m block Bool.false) (flatTest Fs) x by
                        rw [← flatTest_sideFull]
                        rfl]
                    exact productFull_complement_sqNorm_le (flatW P (J + Fd.ell)) (fun z a => rowW_nonneg hV z.1 a) (flatW_sum hV) (Erdos821.P4Cancel.sideSites m block Bool.false) _)
            · exact sideFull_tail_norm hSFC hV J Fd.ell m hm Fd.ell_pos hj hcond block true Gs (fun π a => symTest_invariant g π a)
            · exact Real.sqrt_nonneg _
            · exact hnF0))
    _ = (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
          (Fintype.card (ProbeChoice P m block) : ℝ) * ε) * (nF * nG) := by ring
    _ ≤ (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
          (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε) * (nf * ng) := by
        apply mul_le_mul
        · gcongr
        · exact mul_le_mul hFf hGg hnG0 (hnF0.trans hFf)
        · exact mul_nonneg hnF0 hnG0
        grind
    _ = _ := by ring
