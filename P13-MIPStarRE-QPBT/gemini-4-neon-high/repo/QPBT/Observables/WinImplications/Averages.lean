module

public import QPBT.Observables.WinImplications.Setup

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

namespace WinImplications

scoped instance pauliEdgeNonempty : Nonempty PauliEdge := pauliEdge_nonempty

theorem avgOver_uniform_fixed_le_card_mul_prod
    {X Y : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x0 : X) :
    avgOver (uniformDistribution Y) (f x0) ≤
      (Fintype.card X : ℝ) * avgOver (uniformDistribution (X × Y)) (fun xy => f xy.1 xy.2) := by
  rw [avgOver_uniform_prod]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : (Fintype.card X : ℝ) *
      avgOver (uniformDistribution X) (fun x => avgOver (uniformDistribution Y) (f x)) =
      ∑ x : X, avgOver (uniformDistribution Y) (f x) := by
    unfold avgOver uniformDistribution Distribution.uniformOnFinset
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  rw [hsum]
  exact Finset.single_le_sum (fun x _ => avgOver_nonneg (uniformDistribution Y) (f x) (hf x))
    (Finset.mem_univ x0)

theorem avgOver_eq_sum_univ {X : Type*} [Fintype X] (μ : Distribution X) (f : X → ℝ) :
    avgOver μ f = ∑ x : X, μ.weight x * f x := by
  classical
  exact (Distribution.sum_univ_eq_sum_support μ (fun x => μ.weight x * f x)
    (fun x hx => by rw [μ.outsideSupport x hx, zero_mul])).symm

theorem avgOver_mix {X : Type*} [Finite X] [DecidableEq X]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (μ ν : Distribution X) (f : X → ℝ) :
    avgOver (Distribution.mix t ht0 ht1 μ ν) f = t * avgOver μ f + (1 - t) * avgOver ν f := by
  letI := Fintype.ofFinite X
  simp only [avgOver_eq_sum_univ, Distribution.mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cardRatio_mul_avgOver_filter {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (p : X → Prop) [DecidablePred p] (hp : (Finset.univ.filter p).Nonempty) (f : X → ℝ) :
    ((Finset.univ.filter p).card : ℝ) / Fintype.card X *
        avgOver (Distribution.uniformOnFinset (Finset.univ.filter p)) f =
      avgOver (uniformDistribution X) (fun x => if p x then f x else 0) := by
  have hcardX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcardp : ((Finset.univ.filter p).card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hp
  unfold avgOver uniformDistribution
  simp only [Distribution.uniformOnFinset_support, Distribution.uniformOnFinset_weight,
    Finset.mem_filter, Finset.mem_univ, true_and, if_true, Finset.card_univ]
  rw [show (∑ x ∈ Finset.univ.filter p, (if p x then 1 / ((Finset.univ.filter p).card : ℝ) else 0) * f x) =
        1 / ((Finset.univ.filter p).card : ℝ) * ∑ x ∈ Finset.univ.filter p, f x by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2],
    show (∑ x : X, 1 / (Fintype.card X : ℝ) * (if p x then f x else 0)) =
        1 / (Fintype.card X : ℝ) * ∑ x ∈ Finset.univ.filter p, f x by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by by_cases hx : p x <;> simp [hx]]
  field_simp

theorem avgOver_comm_le_two_mul_gated (P : AdmissibleParams)
    (f : PauliTuple P → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    avgOver (commTupleDist P) f ≤
      2 * avgOver (uniformDistribution (PauliTuple P)) (fun ω => if IsCommuting ω then f ω else 0) := by
  have hne : (Finset.univ.filter (@IsCommuting P)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsCommuting, gammaValue, fixedBinTrace, binTrace, dotProduct]⟩⟩
  have heq : commProb P * avgOver (commTupleDist P) f = _ := cardRatio_mul_avgOver_filter _ hne f
  nlinarith [commProb_ge_half P, avgOver_nonneg (commTupleDist P) f hf]

theorem avgOver_anticomm_le_sixteen_mul_gated (P : AdmissibleParams)
    (f : PauliTuple P → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    avgOver (anticommTupleDist P) f ≤
      16 * avgOver (uniformDistribution (PauliTuple P)) (fun ω => if IsAnticommuting ω then f ω else 0) := by
  have hne : (Finset.univ.filter (@IsAnticommuting P)).Nonempty := by
    by_contra h
    have hp := anticommTupleDist_isProbability P
    unfold anticommTupleDist Distribution.IsProbability Distribution.totalWeight at hp
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hp; simp at hp
  have heq : anticommProb P * avgOver (anticommTupleDist P) f = _ := cardRatio_mul_avgOver_filter _ hne f
  have hqpos : 0 < P.q := by obtain ⟨k, _, hk⟩ := P.hq; rw [hk]; positivity
  have hprob := anticommProb_ge_of_m_le_q P (Nat.le_of_dvd hqpos P.hdvd)
  norm_num at hprob
  nlinarith [avgOver_nonneg (anticommTupleDist P) f hf]

theorem consistencyDefect_postprocess_eq_mismatch
    {G : Game} {X β : Type*} [Fintype X] [DecidableEq X] [Fintype β] [DecidableEq β]
    (μ : Distribution X) (S : Strategy G)
    (qA : X → G.QuestionA) (qB : X → G.QuestionB)
    (fA : X → G.AnswerA → β) (fB : X → G.AnswerB → β) :
    consistencyDefect μ
        (fun x c => heteroKron (((S.A (qA x)).postprocess (fA x)).effect c) 1)
        (fun x c => heteroKron 1 (((S.B (qB x)).postprocess (fB x)).effect c)) S.ψ =
      avgOver μ (fun x => outcomeEventWeight S (qA x) (qB x) (fun a b => fA x a ≠ fB x b)) := by
  refine avgOver_congr _ _ _ fun x => ?_
  simp only [DistanceCalculus.consistency_term_eq_stateQForm, Measurement.postprocess_effect,
    DistanceCalculus.placed_product_stateQForm_eq]
  have hmass (c d : β) :
      DistanceCalculus.stateQForm S.ψ
          (heteroKron (∑ a ∈ Finset.univ.filter (fun a => fA x a = c), (S.A (qA x)).effect a)
            (∑ b ∈ Finset.univ.filter (fun b => fB x b = d), (S.B (qB x)).effect b)) =
        ∑ a ∈ Finset.univ.filter (fun a => fA x a = c),
          ∑ b ∈ Finset.univ.filter (fun b => fB x b = d), outcomeWeight S (qA x) (qB x) a b := by
    rw [DistanceCalculus.heteroKron_finset_sum_left, DistanceCalculus.stateQForm_finset_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [DistanceCalculus.heteroKron_finset_sum_right, DistanceCalculus.stateQForm_finset_sum]; rfl
  simp_rw [hmass]
  symm
  calc
    (∑ a, ∑ b, if fA x a ≠ fB x b then outcomeWeight S (qA x) (qB x) a b else 0)
        = ∑ c : β, ∑ a ∈ Finset.univ.filter (fun a => fA x a = c),
            ∑ b, if c ≠ fB x b then outcomeWeight S (qA x) (qB x) a b else 0 := by
          rw [← Finset.sum_fiberwise Finset.univ (fA x)]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a ha => by
            rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ c : β, ∑ a ∈ Finset.univ.filter (fun a => fA x a = c),
          ∑ d : β, ∑ b ∈ Finset.univ.filter (fun b => fB x b = d),
            if c ≠ d then outcomeWeight S (qA x) (qB x) a b else 0 :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by
            rw [← Finset.sum_fiberwise Finset.univ (fB x)]
            exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b hb => by
              rw [(Finset.mem_filter.mp hb).2]
    _ = ∑ c : β, ∑ d : β, if c = d then 0 else
          ∑ a ∈ Finset.univ.filter (fun a => fA x a = c),
            ∑ b ∈ Finset.univ.filter (fun b => fB x b = d), outcomeWeight S (qA x) (qB x) a b :=
          Finset.sum_congr rfl fun c _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun d _ => by by_cases h : c = d <;> simp [h]

def pauliSourceQuestions (P : AdmissibleParams) (e : PauliEdge)
    (z : PauliSpace P) : PauliQuestion P × PauliQuestion P :=
  ((e.1.1, pauliCL P e.1.1 z), (e.1.2, pauliCL P e.1.2 z))

def pauliRejectionAt {P : AdmissibleParams} (S : Strategy (pauliBasisTest P))
    (e : PauliEdge) (z : PauliSpace P) : ℝ :=
  let q := pauliSourceQuestions P e z
  outcomeEventWeight S q.1 q.2 fun a b => (pauliBasisTest P).decide q.1 q.2 a b = false

theorem pauliRejectionAt_nonneg {P : AdmissibleParams} (S : Strategy (pauliBasisTest P))
    (e : PauliEdge) (z : PauliSpace P) : 0 ≤ pauliRejectionAt S e z :=
  outcome_event_weight_nonneg S _ _ _

theorem rejectionEventAverage_eq_one_sub_value {G : Game} (S : Strategy G) :
    avgOver G.μ (fun questions =>
      outcomeEventWeight S questions.1 questions.2 fun a b =>
        G.decide questions.1 questions.2 a b = false) = 1 - S.value := by
  classical
  simpa only [outcomeEventWeight, Bool.eq_false_iff, ite_not] using
    MIPStarRE.QPBT.rejectionMass_eq_one_sub_value S

theorem fixedEdgeRejection_le_error {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (e : PauliEdge) :
    avgOver (uniformDistribution (PauliSpace P)) (pauliRejectionAt S.toStrategy e) ≤
      (Fintype.card PauliEdge : ℝ) * ε := by
  have havg : avgOver (uniformDistribution (PauliEdge × PauliSpace P))
      (fun ez => pauliRejectionAt S.toStrategy ez.1 ez.2) ≤ ε := by
    have h : avgOver (uniformDistribution (PauliEdge × PauliSpace P))
        (fun ez => pauliRejectionAt S.toStrategy ez.1 ez.2) = 1 - S.toStrategy.value := by
      rw [← rejectionEventAverage_eq_one_sub_value S.toStrategy]
      unfold pauliBasisTest pauliQuestionDistribution
      rw [Distribution.avgOver_map]; rfl
    linarith [S.win]
  exact (avgOver_uniform_fixed_le_card_mul_prod _ (fun edge z => pauliRejectionAt_nonneg S.toStrategy edge z) e).trans
    (mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _))

def pauliLoopEdge (t : PauliType) : PauliEdge := ⟨(t, t), by simp [pauliEdges]⟩

theorem loopMismatch_le_rejection {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (t : PauliType) (z : PauliSpace P) :
    outcomeEventWeight S.toStrategy (t, pauliCL P t z) (t, pauliCL P t z) (fun A B => A ≠ B) ≤
      pauliRejectionAt S.toStrategy (pauliLoopEdge t) z := by
  refine outcome_event_weight_mono _ _ _ _ _ fun A B hne => ?_
  change pauliWinPredicate P (t, pauliCL P t z) (t, pauliCL P t z) A B = false
  simp only [pauliWinPredicate, Bool.and_eq_true, ↓reduceIte, Bool.if_false_right,
    Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_false_imp, decide_eq_false_iff_not, and_imp]
  exact fun _ _ => hne

end WinImplications

end

end MIPStarRE.QPBT
