module

public import Mathlib

@[expose] public section

noncomputable section

namespace NearlyMinimax

section
/-!
# The actual finite heap deletion polynomial

For a finite partially ordered history, coefficients enumerate all successive
deletions of maximal pieces, with their signed mark weights. Dividing the
degree-k coefficient by k! is the combinatorial order-volume coefficient.
The derivative identity is proved from this enumeration, without assuming
a transport recurrence.
-/

variable {α : Type*} [PartialOrder α] [DecidableEq α]

section
variable (S : Finset α)

def historyMaximalPieces : Finset α := by
  classical
  exact S.filter (fun x => ∀ y ∈ S, x ≤ y → y = x)

theorem mem_historyMaximalPieces {S : Finset α} {x : α} :
    x ∈ historyMaximalPieces S ↔ x ∈ S ∧ ∀ y ∈ S, x ≤ y → y = x := by
  classical
  simp only [historyMaximalPieces, Finset.mem_filter]

theorem historyMaximalPieces_subset : historyMaximalPieces S ⊆ S := fun x hx =>
  (mem_historyMaximalPieces.1 hx).1

end

def historyDeletionCoefficient (weight : α → ℝ) : ℕ → Finset α → ℝ
  | 0, _ => 1
  | k + 1, S => ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionCoefficient weight k (S.erase x)

variable (weight : α → ℝ) (k : ℕ) (S : Finset α) (t : ℝ)

@[simp] theorem historyDeletionCoefficient_succ :
    historyDeletionCoefficient weight (k + 1) S =
      ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionCoefficient weight k (S.erase x) := rfl

def historyDeletionPolynomial : ℝ :=
  ∑ k ∈ Finset.range (S.card + 1), t ^ k / (k.factorial : ℝ) * historyDeletionCoefficient weight k S

@[simp] theorem historyDeletionPolynomial_at_zero :
    historyDeletionPolynomial weight S 0 = 1 := by
  unfold historyDeletionPolynomial
  rw [Finset.sum_eq_single 0]
  · simp [historyDeletionCoefficient]
  · intro k hk hk0
    simp [zero_pow hk0]
  · simp

theorem historyDeletionPolynomial_derivative_formula :
    HasDerivAt (historyDeletionPolynomial weight S)
      (∑ k ∈ Finset.range (S.card + 1),
        (k : ℝ) * t ^ (k - 1) / (k.factorial : ℝ) * historyDeletionCoefficient weight k S) t := by
  apply HasDerivAt.fun_sum
  intro k hk
  simpa only [id_eq, mul_one] using! (((hasDerivAt_id t).pow k).div_const (k.factorial : ℝ)).mul_const
    (historyDeletionCoefficient weight k S)

theorem historyDeletionPolynomial_derivative_shift :
    (∑ k ∈ Finset.range (S.card + 1),
      (k : ℝ) * t ^ (k - 1) / (k.factorial : ℝ) * historyDeletionCoefficient weight k S) =
    ∑ k ∈ Finset.range S.card, t ^ k / (k.factorial : ℝ) * historyDeletionCoefficient weight (k + 1) S := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem historyDeletionPolynomial_derivative_deletion :
    (∑ k ∈ Finset.range S.card, t ^ k / (k.factorial : ℝ) * historyDeletionCoefficient weight (k + 1) S) =
      ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionPolynomial weight (S.erase x) t := by
  simp_rw [historyDeletionCoefficient_succ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hxS := historyMaximalPieces_subset S hx
  have hc : (S.erase x).card + 1 = S.card := by
    have hcard := Finset.card_erase_of_mem hxS
    have hpos := Finset.card_pos.2 ⟨x, hxS⟩
    omega
  unfold historyDeletionPolynomial
  rw [hc, Finset.mul_sum]
  grind

end

section
/-!
# Combinatorial order volumes of finite heap pieces

The normalized maximal-deletion count is the combinatorial order-volume
coefficient. This module proves its finite recursion, positivity bounds, and
factorization across disjoint incomparable parts. The Lebesgue chamber
identification with the paper's geometric definition is a separate bridge.
-/

variable {α : Type*} [PartialOrder α] [DecidableEq α]

def IncomparableHistoryParts (P Q : Finset α) : Prop :=
  ∀ p ∈ P, ∀ q ∈ Q, ¬ p ≤ q ∧ ¬ q ≤ p

omit [DecidableEq α] in
theorem IncomparableHistoryParts.disjoint {P Q : Finset α} (h : IncomparableHistoryParts P Q) :
    Disjoint P Q := by
  apply Finset.disjoint_left.2
  intro x hxP hxQ
  exact (h x hxP x hxQ).1 le_rfl

section
variable (S : Finset α)

def historyOrderCount : ℝ := historyDeletionCoefficient (fun _ : α => (1 : ℝ)) S.card S

def historyOrderVolume : ℝ := historyOrderCount S / (S.card.factorial : ℝ)

end

@[simp] theorem historyOrderCount_empty : historyOrderCount (∅ : Finset α) = 1 := rfl

@[simp] theorem historyOrderVolume_empty : historyOrderVolume (∅ : Finset α) = 1 := by
  simp [historyOrderVolume]

section
variable (weight : α → ℝ) (ρ t : ℝ) {P Q : Finset α} (hinc : IncomparableHistoryParts P Q)
  {S : Finset α}

theorem historyOrderCount_recursion (hS : S.Nonempty) :
    historyOrderCount S = ∑ x ∈ historyMaximalPieces S, historyOrderCount (S.erase x) := by
  have hpos := Finset.card_pos.2 hS
  have hc : S.card = (S.card - 1) + 1 := by omega
  unfold historyOrderCount
  rw [hc, historyDeletionCoefficient_succ]
  apply Finset.sum_congr rfl
  intro x hx
  have hxS := historyMaximalPieces_subset S hx
  grind

theorem historyOrderCount_le_factorial : historyOrderCount S ≤ (S.card.factorial : ℝ) := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases he : S = ∅
  · subst S; simp
  · have hS := Finset.nonempty_iff_ne_empty.2 he
    have hn := Finset.card_pos.2 hS
    rw [historyOrderCount_recursion hS]
    calc
      _ ≤ ∑ x ∈ historyMaximalPieces S, ((S.card - 1).factorial : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxS := historyMaximalPieces_subset S hx
        grind
      _ = (historyMaximalPieces S).card * ((S.card - 1).factorial : ℝ) := by simp
      _ ≤ (S.card : ℝ) * ((S.card - 1).factorial : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card (historyMaximalPieces_subset S)
      _ = _ := by
        have hc : S.card = (S.card - 1) + 1 := by omega
        conv_rhs => rw [hc, Nat.factorial_succ]
        push_cast
        congr 1
        exact_mod_cast hc

theorem historyOrderVolume_nonneg : 0 ≤ historyOrderVolume S :=
  div_nonneg (by
      have hh : ∀ k (T : Finset α), 0 ≤ historyDeletionCoefficient (fun _ : α => (1 : ℝ)) k T := by
        intro k
        induction k with
        | zero => intro T; simp [historyDeletionCoefficient]
        | succ k ih =>
          intro T
          rw [historyDeletionCoefficient_succ]
          apply Finset.sum_nonneg
          simp [*]
      exact hh S.card S) (by positivity)

theorem historyOrderVolume_le_one : historyOrderVolume S ≤ 1 := (div_le_one (by positivity : 0 < (S.card.factorial : ℝ))).2 (historyOrderCount_le_factorial)

theorem historyOrderVolume_recursion :
    (S.card : ℝ) * historyOrderVolume S = ∑ x ∈ historyMaximalPieces S, historyOrderVolume (S.erase x) := by
  classical
  by_cases he : S = ∅
  · subst S
    simp [historyMaximalPieces]
  · have hS := Finset.nonempty_iff_ne_empty.2 he
    have hn := Finset.card_pos.2 hS
    have hc : S.card = (S.card - 1) + 1 := by omega
    unfold historyOrderVolume
    rw [historyOrderCount_recursion hS]
    conv_lhs => arg 2; arg 2; rw [hc, Nat.factorial_succ]
    push_cast
    trans (∑ x ∈ historyMaximalPieces S, historyOrderCount (S.erase x)) /
        ((S.card - 1).factorial : ℝ)
    · have hr : (S.card : ℝ) = ((S.card - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
      grind
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.card_erase_of_mem (historyMaximalPieces_subset S hx)]

include hinc in
/-- Order-volume coefficients multiply across disjoint incomparable history parts. -/
theorem historyOrderVolume_union :
    historyOrderVolume (P ∪ Q) = historyOrderVolume P * historyOrderVolume Q := by
  classical
  have hmain : ∀ n : ℕ, ∀ P Q : Finset α, (P ∪ Q).card = n → IncomparableHistoryParts P Q →
      historyOrderVolume (P ∪ Q) = historyOrderVolume P * historyOrderVolume Q := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro P Q hn hinc
    by_cases he : P ∪ Q = ∅
    · simp [(Finset.union_eq_empty.1 he).1, (Finset.union_eq_empty.1 he).2]
    · have hdis := hinc.disjoint
      have hleft : (∑ x ∈ historyMaximalPieces P, historyOrderVolume ((P ∪ Q).erase x)) =
          (P.card : ℝ) * historyOrderVolume P * historyOrderVolume Q := by
        calc
          _ = ∑ x ∈ historyMaximalPieces P, historyOrderVolume (P.erase x) * historyOrderVolume Q := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxP := historyMaximalPieces_subset P hx
            have hU : (P ∪ Q).erase x = P.erase x ∪ Q := by
              rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
                (fun hxQ => Finset.disjoint_left.1 hdis hxP hxQ)]
            have hinc' : IncomparableHistoryParts (P.erase x) Q :=
              fun p hp q hq => hinc p (Finset.mem_of_mem_erase hp) q hq
            rw [hU]
            refine ih _ ?_ (P.erase x) Q rfl hinc'
            rw [← hU, ← hn]
            exact Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_union_left _ hxP))
          _ = _ :=
            (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [← historyOrderVolume_recursion]
      have hright : (∑ x ∈ historyMaximalPieces Q, historyOrderVolume ((P ∪ Q).erase x)) =
          (Q.card : ℝ) * historyOrderVolume P * historyOrderVolume Q := by
        calc
          _ = ∑ x ∈ historyMaximalPieces Q, historyOrderVolume P * historyOrderVolume (Q.erase x) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxQ := historyMaximalPieces_subset Q hx
            have hU : (P ∪ Q).erase x = P ∪ Q.erase x := by
              rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
                (fun hxP => Finset.disjoint_left.1 hdis hxP hxQ)]
            have hinc' : IncomparableHistoryParts P (Q.erase x) :=
              fun p hp q hq => hinc p hp q (Finset.mem_of_mem_erase hq)
            rw [hU]
            refine ih _ ?_ P (Q.erase x) rfl hinc'
            rw [← hU, ← hn]
            exact Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_union_right _ hxQ))
          _ = _ :=
            (Finset.mul_sum _ _ _).symm
          _ = _ := by rw [← historyOrderVolume_recursion]; ring
      have hrec := historyOrderVolume_recursion (S := P ∪ Q)
      have historyMaximalPieces_union :
          historyMaximalPieces (P ∪ Q) = historyMaximalPieces P ∪ historyMaximalPieces Q := by
        classical
        ext x
        rw [mem_historyMaximalPieces, Finset.mem_union]
        constructor
        · rintro ⟨hx, hm⟩
          rcases hx with hxP | hxQ
          · exact Finset.mem_union.2 (Or.inl (mem_historyMaximalPieces.2 ⟨hxP, fun y hy hxy => hm y
            (Finset.mem_union_left _ hy) hxy⟩))
          · exact Finset.mem_union.2 (Or.inr (mem_historyMaximalPieces.2 ⟨hxQ, fun y hy hxy => hm y
            (Finset.mem_union_right _ hy) hxy⟩))
        · intro hx
          rcases Finset.mem_union.1 hx with hxP | hxQ
          · obtain ⟨hxP, hm⟩ := mem_historyMaximalPieces.1 hxP
            refine ⟨Or.inl hxP, ?_⟩
            intro y hy hxy
            rcases Finset.mem_union.1 hy with hyP | hyQ
            · simp [*]
            · exact ((hinc x hxP y hyQ).1 hxy).elim
          · obtain ⟨hxQ, hm⟩ := mem_historyMaximalPieces.1 hxQ
            refine ⟨Or.inr hxQ, ?_⟩
            intro y hy hxy
            rcases Finset.mem_union.1 hy with hyP | hyQ
            · exact ((hinc y hyP x hxQ).2 hxy).elim
            simp [*]
      rw [historyMaximalPieces_union, Finset.sum_union
        (hdis.mono (historyMaximalPieces_subset P) (historyMaximalPieces_subset Q)), hleft, hright] at hrec
      have hpos : 0 < ((P ∪ Q).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 he)
      apply (mul_left_cancel₀ hpos.ne')
      rw [hrec, Finset.card_union_of_disjoint hdis]
      push_cast
      ring
  simp [*]

def historyComponentWeight (P : Finset α) : ℝ :=
  (t / ρ) ^ P.card * historyOrderVolume P * ∏ x ∈ P, weight x

include hinc

/-- The exact signed polynomial component weights multiply on incomparable parts. -/
theorem historyComponentWeight_union :
    historyComponentWeight weight ρ t (P ∪ Q) =
      historyComponentWeight weight ρ t P * historyComponentWeight weight ρ t Q := by
  have hdis := hinc.disjoint
  unfold historyComponentWeight
  rw [Finset.card_union_of_disjoint hdis, pow_add, historyOrderVolume_union hinc, Finset.prod_union hdis]
  ring

end

end

section
/-!
# Upper subsets of a finite history

The actual finite upper-subset sum uses the combinatorial order-volume
coefficients from `HistoryOrderVolume`. Maximal deletion is reindexed by a
proved insertion/erasure bijection. No density derivative is assumed.
-/

variable {α : Type*} [PartialOrder α] [DecidableEq α]

def IsHistoryUpper (S U : Finset α) : Prop :=
  U ⊆ S ∧ ∀ x ∈ U, ∀ y ∈ S, x ≤ y → y ∈ U

def historyUpperSets (S : Finset α) : Finset (Finset α) := by
  classical
  exact S.powerset.filter (IsHistoryUpper S)

omit [DecidableEq α] in
theorem mem_historyUpperSets {S U : Finset α} :
    U ∈ historyUpperSets S ↔ IsHistoryUpper S U := by
  classical
  simp only [historyUpperSets, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

omit [DecidableEq α] in
@[simp] theorem empty_historyUpper {S : Finset α} : IsHistoryUpper S ∅ := by
  simp [IsHistoryUpper]

omit [DecidableEq α] in
@[simp] theorem empty_mem_historyUpperSets (S : Finset α) : ∅ ∈ historyUpperSets S :=
  mem_historyUpperSets.2 (empty_historyUpper)

section
variable {S U : Finset α} (hU : IsHistoryUpper S U)
include hU

theorem historyUpper_maximal_subset :
    historyMaximalPieces U ⊆ historyMaximalPieces S := by
  intro x hx
  obtain ⟨hxU, hmax⟩ := mem_historyMaximalPieces.1 hx
  apply mem_historyMaximalPieces.2
  exact ⟨hU.1 hxU, fun y hy hxy => hmax y (hU.2 x hxU y hy hxy) hxy⟩

theorem historyUpper_maximal_eq_inter :
    historyMaximalPieces U = U ∩ historyMaximalPieces S := by
  ext x
  constructor
  · intro hx
    exact Finset.mem_inter.2 ⟨historyMaximalPieces_subset U hx, historyUpper_maximal_subset hU hx⟩
  · intro hx
    obtain ⟨hxU, hxS⟩ := Finset.mem_inter.1 hx
    exact mem_historyMaximalPieces.2 ⟨hxU, fun y hy hxy =>
      (mem_historyMaximalPieces.1 hxS).2 y (hU.1 hy) hxy⟩

end

section
variable {S U : Finset α} {x : α} (hx : x ∈ historyMaximalPieces S)
  (hU : IsHistoryUpper (S.erase x) U)
include hx hU

theorem historyUpper_insert :
    IsHistoryUpper S (insert x U) := by
  obtain ⟨hxS, hmax⟩ := mem_historyMaximalPieces.1 hx
  refine ⟨Finset.insert_subset hxS (hU.1.trans (Finset.erase_subset _ _)), ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.1 ha with rfl | haU
  · simp [*]
  · by_cases hbx : b = x
    · simp [*]
    · exact Finset.mem_insert_of_mem (hU.2 a haU b (Finset.mem_erase.2 ⟨hbx, hb⟩) hab)

omit hx

theorem historyUpper_not_mem_deleted : x ∉ U := fun hxU => Finset.notMem_erase x S (hU.1 hxU)

end

omit [DecidableEq α] in
theorem historyUpper_disjoint_incomparable {S P Q : Finset α}
    (hP : IsHistoryUpper S P) (hQ : IsHistoryUpper S Q) (hdis : Disjoint P Q) :
    IncomparableHistoryParts P Q := by
  intro p hp q hq
  refine ⟨?_, ?_⟩
  · intro hpq
    exact Finset.disjoint_left.1 hdis (hP.2 p hp q (hQ.1 hq) hpq) hq
  · intro hqp
    exact Finset.disjoint_left.1 hdis hp (hQ.2 q hq p (hP.1 hp) hqp)

section
variable {S P Q : Finset α} (hP : IsHistoryUpper S P) (hQ : IsHistoryUpper S Q)

include hP hQ

theorem historyUpper_disjoint_iff :
    Disjoint P Q ↔ Disjoint (historyMaximalPieces P) (historyMaximalPieces Q) := by
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.not_nonempty_iff_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  apply not_congr
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hxP, hxQ⟩ := Finset.mem_inter.1 hx
    obtain ⟨y, hxy, hyS, hmax⟩ := S.exists_le_maximal (hP.1 hxP)
    have hyP := hP.2 x hxP y hyS hxy
    have hyQ := hQ.2 x hxQ y hyS hxy
    have hymax :=
      mem_historyMaximalPieces.2 ⟨hyS, fun z hz hyz => le_antisymm (hmax hz hyz) hyz⟩
    refine ⟨y, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
    · rw [historyUpper_maximal_eq_inter hP]; simp [*]
    · rw [historyUpper_maximal_eq_inter hQ]; simp [*]
  · rintro ⟨x, hx⟩
    obtain ⟨hxP, hxQ⟩ := Finset.mem_inter.1 hx
    exact ⟨x, Finset.mem_inter.2 ⟨historyMaximalPieces_subset P hxP,
      historyMaximalPieces_subset Q hxQ⟩⟩

end

variable (weight : α → ℝ) (ρ : ℝ) (S : Finset α) (t : ℝ)

/-- The upper-subset maximal-deletion sum is an actual finite bijection. -/
theorem historyUpper_maximal_sum (F : Finset α → α → ℝ) :
    (∑ U ∈ historyUpperSets S, ∑ x ∈ historyMaximalPieces U, F U x) =
      ∑ x ∈ historyMaximalPieces S, ∑ U ∈ historyUpperSets (S.erase x), F (insert x U) x := by
  classical
  suffices hh :
      (∑ i ∈ (historyUpperSets S).sigma historyMaximalPieces, F i.1 i.2) =
        ∑ i ∈ (historyMaximalPieces S).sigma (fun x => historyUpperSets (S.erase x)),
          F (insert i.1 i.2) i.1 by
    simpa only [Finset.sum_sigma] using hh
  apply Finset.sum_bij (fun i _ => ⟨i.2, i.1.erase i.2⟩)
  · intro i hi
    obtain ⟨hiU, hix⟩ := Finset.mem_sigma.1 hi
    have hU := mem_historyUpperSets.1 hiU
    exact Finset.mem_sigma.2 ⟨historyUpper_maximal_subset hU hix,
      mem_historyUpperSets.2 (by
          refine ⟨Finset.erase_subset_erase _ hU.1, ?_⟩
          intro a ha b hb hab
          exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hb).1,
            hU.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab⟩)⟩
  · intro i hi j hj heq
    obtain ⟨hiU, hix⟩ := Finset.mem_sigma.1 hi
    obtain ⟨hjU, hjx⟩ := Finset.mem_sigma.1 hj
    have hx : i.2 = j.2 := congrArg Sigma.fst heq
    have hrest : i.1.erase i.2 = j.1.erase j.2 :=
      congrArg (fun z : Sigma (fun _ : α => Finset α) => z.2) heq
    have hwhole : i.1 = j.1 := by
      rw [← Finset.insert_erase (historyMaximalPieces_subset i.1 hix),
        ← Finset.insert_erase (historyMaximalPieces_subset j.1 hjx), hrest, hx]
    grind
  · intro i hi
    obtain ⟨hix, hiU⟩ := Finset.mem_sigma.1 hi
    have hU := mem_historyUpperSets.1 hiU
    refine ⟨⟨insert i.1 i.2, i.1⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, ?_⟩
    · exact mem_historyUpperSets.2 (historyUpper_insert hix hU)
    · apply mem_historyMaximalPieces.2
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      intro y hy hxy
      exact (mem_historyMaximalPieces.1 hix).2 y ((historyUpper_insert hix hU).1 hy) hxy
    · simp only [Finset.erase_insert (historyUpper_not_mem_deleted hU)]
  · intro i hi
    have hx := historyMaximalPieces_subset i.1 (Finset.mem_sigma.1 hi).2
    simp [*]

def historyUpperDensity : ℝ :=
  ∑ U ∈ historyUpperSets S, t ^ U.card * historyOrderVolume U * ∏ x ∈ U, weight x

@[simp] theorem historyUpperDensity_at_zero :
    historyUpperDensity weight S 0 = 1 := by
  unfold historyUpperDensity
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro U hU hne
    simp only [zero_pow (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hne)), zero_mul]
  · simp

theorem historyUpperDensity_term_derivative (U : Finset α) (t : ℝ) :
    ((U.card : ℝ) * t ^ (U.card - 1)) * historyOrderVolume U * (∏ x ∈ U, weight x) =
      ∑ x ∈ historyMaximalPieces U,
        weight x * (t ^ (U.erase x).card * historyOrderVolume (U.erase x) *
          ∏ y ∈ U.erase x, weight y) := by
  trans t ^ (U.card - 1) * ((U.card : ℝ) * historyOrderVolume U) *
      (∏ x ∈ U, weight x)
  · ring
  trans t ^ (U.card - 1) * (∑ x ∈ historyMaximalPieces U, historyOrderVolume (U.erase x)) *
      (∏ x ∈ U, weight x)
  · rw [historyOrderVolume_recursion]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hxU := historyMaximalPieces_subset U hx
  rw [Finset.card_erase_of_mem hxU, ← Finset.mul_prod_erase U weight hxU]
  ring

/-- The actual finite upper-set sum satisfies the source deletion derivative. -/
theorem historyUpperDensity_hasDerivAt :
    HasDerivAt (historyUpperDensity weight S)
      (∑ x ∈ historyMaximalPieces S, weight x * historyUpperDensity weight (S.erase x) t) t := by
  have hh :
      HasDerivAt (historyUpperDensity weight S)
        (∑ U ∈ historyUpperSets S,
          ((U.card : ℝ) * t ^ (U.card - 1)) * historyOrderVolume U * ∏ x ∈ U, weight x) t := by
    apply HasDerivAt.fun_sum
    intro U hU
    simpa only [id_eq, mul_one] using! ((hasDerivAt_id t).pow U.card).mul_const
      (historyOrderVolume U) |>.mul_const (∏ x ∈ U, weight x)
  simp_rw [historyUpperDensity_term_derivative] at hh
  rw [historyUpper_maximal_sum] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro x hx
  unfold historyUpperDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.erase_insert (historyUpper_not_mem_deleted (mem_historyUpperSets.1 hU))]

/-- The deletion enumeration is exactly the finite upper-subset volume sum. -/
theorem historyUpperDensity_eq_deletionPolynomial :
    historyUpperDensity weight S t = historyDeletionPolynomial weight S t := by
  induction S using Finset.strongInductionOn generalizing t
  rename_i S ih
  have hd : ∀ u, HasDerivAt (fun v => historyUpperDensity weight S v -
      historyDeletionPolynomial weight S v) 0 u := by
    intro u
    have hh := (historyUpperDensity_hasDerivAt weight S u).sub
      (by
        have hh := historyDeletionPolynomial_derivative_formula weight S u
        rw [historyDeletionPolynomial_derivative_shift, historyDeletionPolynomial_derivative_deletion] at hh
        exact hh)
    have hsum : (∑ x ∈ historyMaximalPieces S, weight x * historyUpperDensity weight (S.erase x) u) =
        ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionPolynomial weight (S.erase x) u := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ih (S.erase x) (Finset.erase_ssubset (historyMaximalPieces_subset S hx)) u]
    rw [hsum, sub_self] at hh
    exact hh
  have hh := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simp only [historyUpperDensity_at_zero, historyDeletionPolynomial_at_zero, sub_self] at hh
  linarith

def historyScaledUpperDensity : ℝ :=
  historyUpperDensity (fun x => weight x / ρ) S t

/-- The source's finite density formula with `rho^{-|U|}` component weights. -/
theorem historyScaledUpperDensity_eq_components :
    historyScaledUpperDensity weight ρ S t =
      ∑ U ∈ historyUpperSets S, historyComponentWeight weight ρ t U := by
  unfold historyScaledUpperDensity historyUpperDensity historyComponentWeight
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.prod_div_distrib, Finset.prod_const, div_pow]
  ring

/-- Exact finite source deletion equation, including the reference-weight factor. -/
theorem historyScaledUpperDensity_hasDerivAt :
    HasDerivAt (historyScaledUpperDensity weight ρ S)
      (ρ⁻¹ * ∑ x ∈ historyMaximalPieces S, weight x * historyScaledUpperDensity weight ρ (S.erase x) t) t := by
  unfold historyScaledUpperDensity
  convert historyUpperDensity_hasDerivAt (fun x => weight x / ρ) S t using 1
  rw [Finset.mul_sum]
  ring
end

/-! Positivity from the local deletion recurrence in lower_heaps.
This proves the algebraic positivity induction.  Constructing the history
space, its connected-component recurrence and its reference law is separate.
-/

section
variable {α β : Type*} [DecidableEq α] {F : Finset α → ℝ} (rows : Finset α → α → Finset β)
  {removed : β → Finset α} {weight : β → ℝ} (hempty : F ∅ = 1)

theorem deletion_comparison
    (T U : Finset α) (hUT : U ⊆ T)
    (hstep : ∀ V ⊆ T, ∀ x ∈ V, F (V.erase x) ≤ 2 * F V) :
    F U ≤ (2 : ℝ) ^ (T.card - U.card) * F T := by
  induction T using Finset.strongInductionOn generalizing U
  rename_i T ih
  by_cases heq : U = T
  · subst U
    simp
  · obtain ⟨x, hxT, hxU⟩ := Finset.not_subset.mp (fun hTU => heq (Finset.Subset.antisymm hUT hTU))
    have hue : U ⊆ T.erase x := by
      grind
    have hsmall := ih (T.erase x) (Finset.erase_ssubset hxT) U hue
      (fun V hV => hstep V (hV.trans (Finset.erase_subset _ _)))
    have hscale : (2 : ℝ) ^ ((T.erase x).card - U.card) * F (T.erase x) ≤
        (2 : ℝ) ^ ((T.erase x).card - U.card) * (2 * F T) :=
      mul_le_mul_of_nonneg_left (hstep T Finset.Subset.rfl x hxT) (by positivity)
    have hcard : T.card - U.card = ((T.erase x).card - U.card) + 1 := by
      have hle := Finset.card_le_card hue
      grind
    apply le_trans hsmall
    apply LE.le.trans_eq hscale
    grind
include hempty

/-- A signed finite recurrence with sufficiently small weighted local activity
has a positive partition function, uniformly in the number of labels. -/
theorem positive_deletion_recurrence
    (hremove : ∀ S x, x ∈ S → ∀ P ∈ rows S x, x ∈ removed P ∧ removed P ⊆ S)
    (hrec : ∀ S x, x ∈ S →
      F S = F (S.erase x) + ∑ P ∈ rows S x, weight P * F (S \ removed P))
    (hactivity : ∀ S x, x ∈ S →
      (∑ P ∈ rows S x, |weight P| * (2 : ℝ) ^ ((removed P).card - 1)) ≤ 1 / 2) :
    ∀ S, 0 < F S ∧ ∀ x ∈ S,
      F (S.erase x) / 2 ≤ F S ∧ F S ≤ 3 / 2 * F (S.erase x) := by
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases he : S = ∅
  · simp [*]
  · have hratio : ∀ x ∈ S,
        0 < F (S.erase x) ∧
        F (S.erase x) / 2 ≤ F S ∧ F S ≤ 3 / 2 * F (S.erase x) := by
      intro x hx
      have hprevious := ih (S.erase x) (Finset.erase_ssubset hx)
      have hterms : ∀ P ∈ rows S x,
          0 ≤ F (S \ removed P) ∧
          F (S \ removed P) ≤ (2 : ℝ) ^ ((removed P).card - 1) * F (S.erase x) := by
        intro P hP
        obtain ⟨hxP, hPS⟩ := hremove S x hx P hP
        have hsub : S \ removed P ⊆ S.erase x := by
          intro y hy
          obtain ⟨hyS, hyn⟩ := Finset.mem_sdiff.mp hy
          exact Finset.mem_erase.mpr ⟨by intro h; subst y; exact hyn hxP, hyS⟩
        have hc : (S.erase x).card - (S \ removed P).card = (removed P).card - 1 := by
          have hRcard := Finset.card_le_card hPS
          have hRpos := Finset.card_pos.mpr ⟨x, hxP⟩
          rw [Finset.card_erase_of_mem hx, Finset.card_sdiff_of_subset hPS]
          omega
        refine ⟨(ih (S \ removed P) (hsub.trans_ssubset (Finset.erase_ssubset hx))).1.le, ?_⟩
        rw [← hc]
        apply deletion_comparison (S.erase x) (S \ removed P) hsub
        intro V hV y hy
        have hlower := (ih V (hV.trans_ssubset (Finset.erase_ssubset hx))).2 y hy |>.1
        linarith
      have herr : |F S - F (S.erase x)| ≤ F (S.erase x) / 2 := by
        rw [hrec S x hx, add_sub_cancel_left]
        apply le_trans (Finset.abs_sum_le_sum_abs _ _)
        calc
          _ = ∑ P ∈ rows S x, |weight P| * F (S \ removed P) := by
            apply Finset.sum_congr rfl
            intro P hP
            rw [abs_mul, abs_of_nonneg (hterms P hP).1]
          _ ≤ ∑ P ∈ rows S x,
              |weight P| * ((2 : ℝ) ^ ((removed P).card - 1) * F (S.erase x)) := by
            apply Finset.sum_le_sum
            intro P hP
            exact mul_le_mul_of_nonneg_left (hterms P hP).2 (abs_nonneg _)
          _ = (∑ P ∈ rows S x, |weight P| * (2 : ℝ) ^ ((removed P).card - 1)) *
              F (S.erase x) := by simp_rw [← mul_assoc]; rw [Finset.sum_mul]
          _ ≤ 1 / 2 * F (S.erase x) :=
            mul_le_mul_of_nonneg_right (hactivity S x hx) hprevious.1.le
          _ = F (S.erase x) / 2 := by ring
      refine ⟨hprevious.1, ?_, ?_⟩
      · linarith [neg_le_abs (F S - F (S.erase x))]
      · linarith [le_abs_self (F S - F (S.erase x))]
    grind

/-- Multiplying the deletion ratios gives the history density bounds in
lower_heaps, independently of the total number of pieces. -/
theorem deletion_ratios_global_bounds
    (hstep : ∀ S x, x ∈ S →
      F (S.erase x) / 2 ≤ F S ∧ F S ≤ 3 / 2 * F (S.erase x)) :
    ∀ S, (1 / 2 : ℝ) ^ S.card ≤ F S ∧ F S ≤ (3 / 2 : ℝ) ^ S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp [hempty]
  | @insert x S hx ih =>
    have h := hstep (insert x S) x (by simp)
    simp only [Finset.erase_insert hx] at h
    rw [Finset.card_insert_of_notMem hx, pow_succ, pow_succ]
    grind

end

section
/-!
# A concrete finite signed history-component gas

The connected upper components in `lower_heaps` carry nonempty supports of
maximal history pieces. Compatible families have pairwise disjoint supports.
This module defines the genuine finite sum over such families and proves its
deletion recurrence, so the positivity theorem can be applied without assuming
the recurrence of the partition function.

The identification of these polymers with all connected upper sets of a marked
history, and the multiplicativity of their order-volume coefficients, are
separate from this finite combinatorial module.
-/

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

section
variable (P : Finset β) (support : β → Finset α) (weight : β → ℝ) (S : Finset α)

def CompatibleHistoryFamily (F : Finset β) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (support p) (support q)

def historyGasFamilies : Finset (Finset β) := by
  classical
  exact P.powerset.filter (fun F => CompatibleHistoryFamily support F ∧ ∀ p ∈ F, support p ⊆ S)

def historyGasPartition : ℝ :=
  ∑ F ∈ historyGasFamilies P support S, ∏ p ∈ F, weight p

def historyGasRows (x : α) : Finset β :=
  P.filter (fun p => x ∈ support p ∧ support p ⊆ S)

end

omit [DecidableEq β] in
theorem mem_historyGasFamilies {P : Finset β} {support : β → Finset α} {S : Finset α} {F : Finset β} :
    F ∈ historyGasFamilies P support S ↔
      F ⊆ P ∧ CompatibleHistoryFamily support F ∧ ∀ p ∈ F, support p ⊆ S := by
  classical
  simp only [historyGasFamilies, Finset.mem_filter, Finset.mem_powerset]

omit [DecidableEq β] in
theorem historyGasPartition_empty {P : Finset β} {support : β → Finset α} {weight : β → ℝ}
    (hne : ∀ p ∈ P, (support p).Nonempty) : historyGasPartition P support weight ∅ = 1 := by
  classical
  unfold historyGasPartition
  have hfamilies : historyGasFamilies P support ∅ = {∅} := by
    ext F
    rw [Finset.mem_singleton, mem_historyGasFamilies]
    constructor
    · rintro ⟨hFP, _, hs⟩
      apply Finset.eq_empty_iff_forall_notMem.2
      intro p hp
      obtain ⟨x, hx⟩ := hne p (hFP hp)
      simpa using hs p hp hx
    · intro hF
      subst F
      simp [CompatibleHistoryFamily]
  simp [*]

section
variable {P : Finset β} {support : β → Finset α} {S : Finset α} {F : Finset β}
  (hF : F ∈ historyGasFamilies P support S) {p : β}
include hF in
theorem historyGasFamily_unique_at {q : β} {x : α}
    (hp : p ∈ F) (hq : q ∈ F) (hxp : x ∈ support p) (hxq : x ∈ support q) : p = q := by
  by_contra hpq
  exact Finset.disjoint_left.1 ((mem_historyGasFamilies.1 hF).2.1 p hp q hq hpq) hxp hxq

theorem historyGasFamily_insert_component
    (hF : F ∈ historyGasFamilies P support (S \ support p))
    (hp : p ∈ P) (hps : support p ⊆ S) : insert p F ∈ historyGasFamilies P support S := by
  obtain ⟨hFP, hcompat, hsupport⟩ := mem_historyGasFamilies.1 hF
  rw [mem_historyGasFamilies]
  refine ⟨Finset.insert_subset hp hFP, ?_, ?_⟩
  · intro q hq r hr hqr
    by_cases hqp : q = p
    · subst q
      apply Finset.disjoint_left.2
      intro x hx hx'
      exact (Finset.mem_sdiff.1 (hsupport r (Finset.mem_of_mem_insert_of_ne hr (Ne.symm hqr)) hx')).2 hx
    · have hqF := Finset.mem_of_mem_insert_of_ne hq hqp
      by_cases hrp : r = p
      · subst r
        apply Finset.disjoint_left.2
        intro x hx hx'
        exact (Finset.mem_sdiff.1 (hsupport q hqF hx)).2 hx'
      · exact hcompat q hqF r (Finset.mem_of_mem_insert_of_ne hr hrp) hqr
  grind

end

omit [DecidableEq β] in
theorem historyGasComponent_not_mem {P : Finset β} {support : β → Finset α} {S : Finset α}
    {F : Finset β} {p : β} {x : α} (hF : F ∈ historyGasFamilies P support (S \ support p))
    (hxp : x ∈ support p) : p ∉ F := fun hp =>
  (Finset.mem_sdiff.1 ((mem_historyGasFamilies.1 hF).2.2 p hp hxp)).2 hxp

variable (P : Finset β) (support : β → Finset α) {weight : β → ℝ} (S : Finset α) (x : α)

def historyGasActiveFamilies :
    Finset (Finset β) := by
  classical
  exact (historyGasFamilies P support S).filter (fun F => ∃ p ∈ F, x ∈ support p)

theorem historyGas_active_sum :
    (∑ F ∈ historyGasActiveFamilies P support S x, ∏ p ∈ F, weight p) =
      ∑ p ∈ historyGasRows P support S x, weight p * historyGasPartition P support weight (S \ support p) := by
  classical
  have hsum : (∑ i ∈ (historyGasRows P support S x).sigma (fun p => historyGasFamilies P support (S \ support p)), weight i.1 * ∏ p ∈ i.2, weight p) =
      ∑ F ∈ historyGasActiveFamilies P support S x, ∏ p ∈ F, weight p := by
    apply Finset.sum_bij (fun i _ => insert i.1 i.2)
    · intro i hi
      obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi
      obtain ⟨hiP, hix, hiS⟩ := Finset.mem_filter.1 hip
      apply Finset.mem_filter.2
      refine ⟨historyGasFamily_insert_component hiF hiP hiS, i.1, ?_, hix⟩
      simp
    · intro i hi j hj heq
      obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi
      obtain ⟨hjp, hjF⟩ := Finset.mem_sigma.1 hj
      obtain ⟨hiP, hix, hiS⟩ := Finset.mem_filter.1 hip
      obtain ⟨hjP, hjx, hjS⟩ := Finset.mem_filter.1 hjp
      have hpq := historyGasFamily_unique_at (historyGasFamily_insert_component hiF hiP hiS) (Finset.mem_insert_self _ _) (by simp [*]) hix hjx
      cases i with | mk p F =>
        cases j with | mk q G =>
          dsimp at hpq heq hix hiF hjF
          subst q
          have hFG := congrArg (fun T : Finset β => T.erase p) heq
          simp only [Finset.erase_insert (historyGasComponent_not_mem hiF hix), Finset.erase_insert (historyGasComponent_not_mem hjF hix)] at hFG
          subst G
          rfl
    · intro F hF
      obtain ⟨hfamily, p, hp, hxp⟩ := Finset.mem_filter.1 hF
      obtain ⟨hFP, _, hs⟩ := mem_historyGasFamilies.1 hfamily
      refine ⟨⟨p, F.erase p⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.2 ⟨hFP hp, hxp, hs p hp⟩
      · obtain ⟨hFP, hcompat, hsupport⟩ := mem_historyGasFamilies.1 hfamily
        rw [mem_historyGasFamilies]
        refine ⟨(Finset.erase_subset _ _).trans hFP, ?_, ?_⟩
        · intro q hq r hr hqr
          exact hcompat q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr) hqr
        · intro q hq x hx
          obtain ⟨hqp, hqF⟩ := Finset.mem_erase.1 hq
          exact Finset.mem_sdiff.2 ⟨hsupport q hqF hx,
            fun hxp => Finset.disjoint_left.1 (hcompat q hqF p hp hqp) hx hxp⟩
      · exact Finset.insert_erase hp
    · intro i hi
      obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi
      obtain ⟨_, hix, _⟩ := Finset.mem_filter.1 hip
      rw [Finset.prod_insert (historyGasComponent_not_mem hiF hix)]
  rw [← hsum, Finset.sum_sigma]
  unfold historyGasPartition
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]

/-- The actual signed finite partition sum satisfies the paper's deletion recurrence. -/
theorem historyGasPartition_deletion :
    historyGasPartition P support weight S = historyGasPartition P support weight (S.erase x) +
      ∑ p ∈ historyGasRows P support S x, weight p * historyGasPartition P support weight (S \ support p) := by
  classical
  have historyGasFamilies_erase :
      historyGasFamilies P support (S.erase x) =
        (historyGasFamilies P support S).filter (fun F => ¬ ∃ p ∈ F, x ∈ support p) := by
    classical
    ext F
    rw [mem_historyGasFamilies, Finset.mem_filter, mem_historyGasFamilies]
    grind
  rw [← historyGas_active_sum, historyGasPartition, historyGasPartition, historyGasFamilies_erase]
  unfold historyGasActiveFamilies
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

end

section
/-!
# Connected upper-subset components

Connectivity is the equivalence closure of comparability edges inside the
finite subset. This is a concrete finite construction. Components of an upper
set are upper, pairwise disjoint and incomparable, and their order weights
multiply. The separate cover-chain bridge identifies these with components of
the heap's bounded-degree cover graph.
-/

variable {α : Type*} [PartialOrder α] [DecidableEq α]

section
variable (U : Finset α) (a b : α)

def historyComparableEdge : Prop :=
  a ∈ U ∧ b ∈ U ∧ (a ≤ b ∨ b ≤ a)

def HistoryConnected : Prop :=
  Relation.EqvGen (historyComparableEdge U) a b

def historyComponent : Finset α := by
  classical
  exact U.filter (HistoryConnected U a)

end

omit [DecidableEq α] in
theorem mem_historyComponent {U : Finset α} {a b : α} :
    b ∈ historyComponent U a ↔ b ∈ U ∧ HistoryConnected U a b := by
  classical
  exact Finset.mem_filter

omit [DecidableEq α] in
theorem historyComponent_subset (U : Finset α) (a : α) : historyComponent U a ⊆ U :=
  fun _ h => (mem_historyComponent.1 h).1

omit [DecidableEq α] in
theorem self_mem_historyComponent {U : Finset α} {a : α} (ha : a ∈ U) :
    a ∈ historyComponent U a := mem_historyComponent.2 ⟨ha, .refl _⟩

omit [DecidableEq α] in
theorem historyComponent_eq_of_connected {U : Finset α} {a b : α}
    (h : HistoryConnected U a b) : historyComponent U a = historyComponent U b := by
  ext x
  rw [mem_historyComponent, mem_historyComponent]
  constructor
  · rintro ⟨hx, hax⟩
    exact ⟨hx, .trans _ _ _ (.symm _ _ h) hax⟩
  · rintro ⟨hx, hbx⟩
    exact ⟨hx, .trans _ _ _ h hbx⟩

omit [DecidableEq α] in
omit [DecidableEq α] in
theorem historyComponent_connected_lift {U : Finset α} {r a b : α}
    (h : HistoryConnected U a b) :
    HistoryConnected U r a → HistoryConnected (historyComponent U r) a b := by
  induction h with
  | rel a b hab =>
    intro hra
    apply Relation.EqvGen.rel
    exact ⟨mem_historyComponent.2 ⟨hab.1, hra⟩,
      mem_historyComponent.2 ⟨hab.2.1, .trans _ _ _ hra (.rel _ _ hab)⟩, hab.2.2⟩
  | refl a => intro _; exact .refl _
  | symm a b hab ih =>
    intro hrb
    exact .symm _ _ (ih (.trans _ _ _ hrb (.symm _ _ hab)))
  | trans a b c hab hbc ihab ihbc =>
    intro hra
    exact .trans _ _ _ (ihab hra) (ihbc (.trans _ _ _ hra hab))

def IsConnectedHistorySubset (U : Finset α) : Prop :=
  U.Nonempty ∧ ∀ a ∈ U, ∀ b ∈ U, HistoryConnected U a b

omit [DecidableEq α] in
theorem historyComponent_upper {S U : Finset α} (hU : IsHistoryUpper S U) {r : α} :
    IsHistoryUpper S (historyComponent U r) := by
  refine ⟨(historyComponent_subset U r).trans hU.1, ?_⟩
  intro a ha b hb hab
  obtain ⟨haU, hra⟩ := mem_historyComponent.1 ha
  have hbU := hU.2 a haU b hb hab
  exact mem_historyComponent.2 ⟨hbU, .trans _ _ _ hra (.rel _ _ ⟨haU, hbU, Or.inl hab⟩)⟩

def historyComponents (U : Finset α) : Finset (Finset α) := U.image (historyComponent U)

section
variable {S U P : Finset α} (hU : IsHistoryUpper S U) (hP : P ∈ historyComponents U)

theorem mem_historyComponents :
    P ∈ historyComponents U ↔ ∃ r ∈ U, historyComponent U r = P := Finset.mem_image

include hP

theorem historyComponents_subset : P ⊆ U := by
  obtain ⟨r, _, rfl⟩ := mem_historyComponents.1 hP
  exact historyComponent_subset U r

theorem historyComponents_connected :
    IsConnectedHistorySubset P := by
  obtain ⟨r, hr, rfl⟩ := mem_historyComponents.1 hP
  refine ⟨⟨r, self_mem_historyComponent hr⟩, ?_⟩
  intro a ha b hb
  have hra := (mem_historyComponent.1 ha).2
  exact historyComponent_connected_lift (.trans _ _ _ (.symm _ _ hra) (mem_historyComponent.1 hb).2) hra

include hU

theorem historyComponents_upper : IsHistoryUpper S P := by
  obtain ⟨r, _, rfl⟩ := mem_historyComponents.1 hP
  exact historyComponent_upper hU

end

section
variable {weight : α → ℝ} {ρ t : ℝ} {S : Finset α} {U : Finset α}

theorem historyComponents_pairwise_disjoint :
    ∀ P ∈ historyComponents U, ∀ Q ∈ historyComponents U, P ≠ Q → Disjoint P Q := by
  intro P hP Q hQ hpq
  obtain ⟨p, _, rfl⟩ := mem_historyComponents.1 hP
  obtain ⟨q, _, rfl⟩ := mem_historyComponents.1 hQ
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  exact fun hi => hpq (by
      obtain ⟨x, hx⟩ := hi
      obtain ⟨hxa, hxb⟩ := Finset.mem_inter.1 hx
      apply historyComponent_eq_of_connected
      exact .trans _ _ _ (mem_historyComponent.1 hxa).2 (.symm _ _ (mem_historyComponent.1 hxb).2))

theorem historyComponents_biUnion : (historyComponents U).biUnion id = U := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨P, hP, hx⟩
    exact historyComponents_subset hP hx
  · intro hx
    exact ⟨historyComponent U x, mem_historyComponents.2 ⟨x, hx, rfl⟩, self_mem_historyComponent hx⟩

theorem historyUpper_biUnion {F : Finset (Finset α)}
    (hF : ∀ P ∈ F, IsHistoryUpper S P) : IsHistoryUpper S (F.biUnion id) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hx
    exact (hF P hP).1 hxP
  · intro x hx y hy hxy
    obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hx
    exact Finset.mem_biUnion.2 ⟨P, hP, (hF P hP).2 x hxP y hy hxy⟩

theorem historyComponentWeight_biUnion
    {F : Finset (Finset α)} (hF : ∀ P ∈ F, IsHistoryUpper S P)
    (hdis : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q) :
    historyComponentWeight weight ρ t (F.biUnion id) = ∏ P ∈ F, historyComponentWeight weight ρ t P := by
  induction F using Finset.induction_on with
  | empty => simp [historyComponentWeight]
  | @insert P F hPF ih =>
    have hFin := fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)
    have hPdis : Disjoint P (F.biUnion id) := by
      apply Finset.disjoint_left.2
      intro x hxP hxF
      obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hxF
      exact Finset.disjoint_left.1 (hdis P (Finset.mem_insert_self _ _) Q
        (Finset.mem_insert_of_mem hQ) (fun heq => hPF (heq ▸ hQ))) hxP hxQ
    rw [Finset.biUnion_insert, id_eq, historyComponentWeight_union weight ρ t
      (historyUpper_disjoint_incomparable (hF P (Finset.mem_insert_self _ _))
        (historyUpper_biUnion hFin) hPdis),
      Finset.prod_insert hPF, ih hFin
        (fun Q hQ R hR hQR => hdis Q (Finset.mem_insert_of_mem hQ) R (Finset.mem_insert_of_mem hR) hQR)]

end

def historyUpperPolymers (S : Finset α) : Finset (Finset α) := by
  classical
  exact (historyUpperSets S).filter IsConnectedHistorySubset

omit [DecidableEq α] in
theorem mem_historyUpperPolymers {S P : Finset α} :
    P ∈ historyUpperPolymers S ↔ IsHistoryUpper S P ∧ IsConnectedHistorySubset P := by
  classical
  simp only [historyUpperPolymers, Finset.mem_filter, mem_historyUpperSets]

theorem historyUpperPolymer_support_nonempty {S P : Finset α} (hP : P ∈ historyUpperPolymers S) :
    (historyMaximalPieces P).Nonempty :=
  by
    obtain ⟨x, hx, hmax⟩ := P.exists_maximal (mem_historyUpperPolymers.1 hP).2.1
    refine ⟨x, mem_historyMaximalPieces.2 ⟨hx, ?_⟩⟩
    grind

theorem historyComponents_mem_gas {S U : Finset α} (hU : IsHistoryUpper S U) :
    historyComponents U ∈ historyGasFamilies (historyUpperPolymers S) historyMaximalPieces (historyMaximalPieces U) := by
  rw [mem_historyGasFamilies]
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    exact mem_historyUpperPolymers.2 ⟨historyComponents_upper hU hP, historyComponents_connected hP⟩
  · intro P hP Q hQ hpq
    exact (historyUpper_disjoint_iff (historyComponents_upper hU hP)
      (historyComponents_upper hU hQ)).1 (historyComponents_pairwise_disjoint P hP Q hQ hpq)
  · intro P hP
    obtain ⟨r, _, rfl⟩ := mem_historyComponents.1 hP
    exact historyUpper_maximal_subset (historyComponent_upper ⟨Finset.Subset.refl _,
      fun _ _ _ hy _ => hy⟩)

omit [DecidableEq α] in
theorem historyConnected_mono {P U : Finset α} (hsub : P ⊆ U) {a b : α}
    (h : HistoryConnected P a b) : HistoryConnected U a b :=
  Relation.EqvGen.mono (r := historyComparableEdge P) (p := historyComparableEdge U)
    (fun _ _ hab => ⟨hsub hab.1, hsub hab.2.1, hab.2.2⟩) a b h

section
variable {S R : Finset α} {F : Finset (Finset α)}
  (hF : F ∈ historyGasFamilies (historyUpperPolymers S) historyMaximalPieces R)
  {P Q : Finset α} (hinc : IncomparableHistoryParts P Q)
include hinc

theorem historyConnected_preserves_incomparable_part
    {a b : α} (h : HistoryConnected (P ∪ Q) a b) :
    a ∈ P ↔ b ∈ P := by
  induction h with
  | rel a b hab =>
    constructor
    · intro haP
      rcases Finset.mem_union.1 hab.2.1 with hbP | hbQ
      · exact hbP
      · exact hab.2.2.elim
          (fun hab => ((hinc a haP b hbQ).1 hab).elim)
          (fun hba => ((hinc a haP b hbQ).2 hba).elim)
    · intro hbP
      rcases Finset.mem_union.1 hab.1 with haP | haQ
      · exact haP
      · exact hab.2.2.elim
          (fun hab => ((hinc b hbP a haQ).2 hab).elim)
          (fun hba => ((hinc b hbP a haQ).1 hba).elim)
  | refl a => exact Iff.rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ihab ihbc => exact ihab.trans ihbc

omit hinc
include hF

theorem historyGasFamily_piece_disjoint :
    ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q := by
  obtain ⟨hFP, hc, _⟩ := mem_historyGasFamilies.1 hF
  intro P hP Q hQ hpq
  exact (historyUpper_disjoint_iff (mem_historyUpperPolymers.1 (hFP hP)).1
    (mem_historyUpperPolymers.1 (hFP hQ)).1).2 (hc P hP Q hQ hpq)

theorem historyGasFamily_component_at
    (hP : P ∈ F) {p : α} (hp : p ∈ P) :
    historyComponent (F.biUnion id) p = P := by
  have hupper : ∀ Q ∈ F, IsHistoryUpper S Q :=
    fun _ hQ => (mem_historyUpperPolymers.1 ((mem_historyGasFamilies.1 hF).1 hQ)).1
  have hinc := historyUpper_disjoint_incomparable (hupper P hP)
    (historyUpper_biUnion (fun Q hQ => hupper Q (Finset.mem_of_mem_erase hQ))) (by
        apply Finset.disjoint_left.2
        intro x hxP hxF
        obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hxF
        obtain ⟨hQP, hQF⟩ := Finset.mem_erase.1 hQ
        exact Finset.disjoint_left.1 (historyGasFamily_piece_disjoint hF P hP Q hQF hQP.symm) hxP hxQ)
  have hUnion : F.biUnion id = P ∪ (F.erase P).biUnion id := by
    grind
  rw [hUnion]
  ext x
  constructor
  · intro hx
    exact (historyConnected_preserves_incomparable_part hinc (mem_historyComponent.1 hx).2).1 hp
  · intro hx
    exact mem_historyComponent.2 ⟨Finset.mem_union_left _ hx,
      historyConnected_mono Finset.subset_union_left ((mem_historyUpperPolymers.1 ((mem_historyGasFamilies.1 hF).1
        hP)).2.2 p hp x hx)⟩

def historyRestrictedUpperSets (S R : Finset α) : Finset (Finset α) := by
  classical
  exact (historyUpperSets S).filter (fun U => historyMaximalPieces U ⊆ R)

omit hF

theorem mem_historyRestrictedUpperSets {U : Finset α} :
    U ∈ historyRestrictedUpperSets S R ↔ IsHistoryUpper S U ∧ historyMaximalPieces U ⊆ R := by
  classical
  simp only [historyRestrictedUpperSets, Finset.mem_filter, mem_historyUpperSets]

include hF

theorem historyGasFamily_biUnion_restricted :
    F.biUnion id ∈ historyRestrictedUpperSets S R := by
  apply mem_historyRestrictedUpperSets.2
  refine ⟨historyUpper_biUnion (fun _ hP => (mem_historyUpperPolymers.1 ((mem_historyGasFamilies.1 hF).1 hP)).1), ?_⟩
  intro x hx
  obtain ⟨hxU, hm⟩ := mem_historyMaximalPieces.1 hx
  obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hxU
  exact (mem_historyGasFamilies.1 hF).2.2 P hP
    (mem_historyMaximalPieces.2 ⟨hxP, fun y hy hxy =>
      hm y (Finset.mem_biUnion.2 ⟨P, hP, hy⟩) hxy⟩)

end

variable (weight : α → ℝ) (ρ t : ℝ) (S R : Finset α)

def historyRestrictedUpperDensity : ℝ :=
  ∑ U ∈ historyRestrictedUpperSets S R, historyComponentWeight weight ρ t U

/-- The actual restricted upper-set density equals the concrete finite component gas. -/
theorem historyRestrictedUpperDensity_eq_gas :
    historyRestrictedUpperDensity weight ρ t S R =
      historyGasPartition (historyUpperPolymers S) historyMaximalPieces
        (historyComponentWeight weight ρ t) R := by
  unfold historyRestrictedUpperDensity historyGasPartition
  apply Finset.sum_bij (fun U _ => historyComponents U)
  · intro U hU
    obtain ⟨hupper, hmax⟩ := mem_historyRestrictedUpperSets.1 hU
    obtain ⟨hcP, hcompat, hcSupport⟩ := mem_historyGasFamilies.1 (historyComponents_mem_gas hupper)
    exact mem_historyGasFamilies.2 ⟨hcP, hcompat, fun P hP => (hcSupport P hP).trans hmax⟩
  · intro U hU V hV hUV
    simpa only [historyComponents_biUnion] using congrArg (fun F : Finset (Finset α) => F.biUnion id) hUV
  · intro F hF
    exact ⟨F.biUnion id, historyGasFamily_biUnion_restricted hF, by
      ext P
      constructor
      · intro hP
        obtain ⟨p, hp, rfl⟩ := mem_historyComponents.1 hP
        obtain ⟨Q, hQ, hpQ⟩ := Finset.mem_biUnion.1 hp
        rw [historyGasFamily_component_at hF hQ hpQ]
        exact hQ
      · intro hP
        obtain ⟨p, hp⟩ := (mem_historyUpperPolymers.1 ((mem_historyGasFamilies.1 hF).1 hP)).2.1
        exact mem_historyComponents.2 ⟨p, Finset.mem_biUnion.2 ⟨P, hP, hp⟩,
          historyGasFamily_component_at hF hP hp⟩⟩
  · intro U hU
    refine Eq.trans ?_ (historyComponentWeight_biUnion
      (fun _ hP => historyComponents_upper (mem_historyRestrictedUpperSets.1 hU).1 hP)
        (historyComponents_pairwise_disjoint))
    rw [historyComponents_biUnion]

theorem historyRestrictedUpperSets_full :
    historyRestrictedUpperSets S (historyMaximalPieces S) = historyUpperSets S := by
  ext U
  rw [mem_historyRestrictedUpperSets, mem_historyUpperSets]
  exact ⟨fun h => h.1, fun h => ⟨h, historyUpper_maximal_subset h⟩⟩

/-- Positivity of the actual upper-set density follows from its explicit connected-set activity sum. -/
theorem historyRestrictedUpperDensity_positive
    (hactivity : ∀ R x, x ∈ R →
      (∑ P ∈ historyGasRows (historyUpperPolymers S) historyMaximalPieces R x,
        |historyComponentWeight weight ρ t P| * (2 : ℝ) ^ ((historyMaximalPieces P).card - 1)) ≤ 1 / 2) :
    ∀ R, 0 < historyRestrictedUpperDensity weight ρ t S R ∧ ∀ x ∈ R,
      historyRestrictedUpperDensity weight ρ t S (R.erase x) / 2 ≤ historyRestrictedUpperDensity weight ρ t S R ∧
      historyRestrictedUpperDensity weight ρ t S R ≤ 3 / 2 * historyRestrictedUpperDensity weight ρ t S (R.erase x) := by
  simp_rw [historyRestrictedUpperDensity_eq_gas]
  let P := historyUpperPolymers S
  let weight := historyComponentWeight weight ρ t
  apply positive_deletion_recurrence
    (historyGasRows P historyMaximalPieces) (historyGasPartition_empty (fun _ hP => historyUpperPolymer_support_nonempty hP))
  · intro S x hx p hp
    exact (Finset.mem_filter.1 hp).2
  · intro S x hx
    exact historyGasPartition_deletion P historyMaximalPieces S x
  · exact hactivity
end

/-!
# The actual dependency partial order of a finite history word

Pieces are occurrences in the word. Earlier dependent occurrences generate
the heap order. Antisymmetry is proved using their positions. In particular,
dependent labels are comparable, maximal pieces have distinct labels, and
the cover graph has at most one upper and one lower cover of each dependent
label. These are the combinatorial facts used in `lower_heaps`.
-/

structure WordHeapPiece {J : Type*} (word : List J) (dependent : J → J → Prop) where
  position : Fin word.length

@[ext] theorem WordHeapPiece.ext {J : Type*} {word : List J} {dependent : J → J → Prop}
    {x y : WordHeapPiece word dependent} (h : x.position = y.position) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance wordHeapPiece_decidableEq {J : Type*} (word : List J) (dependent : J → J → Prop) :
    DecidableEq (WordHeapPiece word dependent) := Classical.decEq _

instance wordHeapPiece_fintype {J : Type*} (word : List J) (dependent : J → J → Prop) :
    Fintype (WordHeapPiece word dependent) :=
  Fintype.ofEquiv (Fin word.length) {
    toFun := fun i => ⟨i⟩
    invFun := WordHeapPiece.position
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

section
variable {J : Type*} {word : List J} {dependent : J → J → Prop}
  (x : WordHeapPiece word dependent)

def wordHeapLabel : J := word.get x.position

def wordHeapStep (y : WordHeapPiece word dependent) : Prop :=
  x.position < y.position ∧ dependent (wordHeapLabel x) (wordHeapLabel y)

theorem wordHeap_reachable_position_le
    {x y : WordHeapPiece word dependent} (h : Relation.ReflTransGen wordHeapStep x y) :
    x.position ≤ y.position := by
  induction h with
  | refl => exact le_rfl
  | tail hreach hstep ih => exact ih.trans hstep.1.le

end

instance wordHeap_partialOrder {J : Type*} (word : List J) (dependent : J → J → Prop) :
    PartialOrder (WordHeapPiece word dependent) where
  le := Relation.ReflTransGen wordHeapStep
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    apply WordHeapPiece.ext
    exact le_antisymm (wordHeap_reachable_position_le hxy) (wordHeap_reachable_position_le hyx)

section
variable {J : Type*} {word : List J} {dependent : J → J → Prop}
  (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  {x y z : WordHeapPiece word dependent}

theorem wordHeapStep_le
    (h : wordHeapStep x y) : x ≤ y :=
  Relation.ReflTransGen.single h

include hsymm in
theorem wordHeap_dependent_comparable
    (hdep : dependent (wordHeapLabel x) (wordHeapLabel y)) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy x.position y.position with hxy | heq | hyx
  · exact Or.inl (wordHeapStep_le ⟨hxy, hdep⟩)
  · have hxy := WordHeapPiece.ext heq
    simp [*]
  · exact Or.inr (wordHeapStep_le ⟨hyx, hsymm hdep⟩)

theorem wordHeap_cover_dependent
    (hcov : x ⋖ y) :
    dependent (wordHeapLabel x) (wordHeapLabel y) := by
  cases hcov.le with
  | refl => exact (hcov.ne rfl).elim
  | @tail z y hxz hzy =>
    rcases hcov.eq_or_eq hxz (wordHeapStep_le hzy) with rfl | hzyEq
    · exact hzy.2
    · have hh : z.position < z.position := by simpa only [hzyEq] using hzy.1
      grind

include hrefl hsymm

theorem wordHeap_equal_labels_comparable
    (hlab : wordHeapLabel x = wordHeapLabel y) :
    x ≤ y ∨ y ≤ x := by
  apply wordHeap_dependent_comparable hsymm
  simp [*]

theorem wordHeap_maximal_label_injective
    {S : Finset (WordHeapPiece word dependent)} :
    Set.InjOn wordHeapLabel (historyMaximalPieces S : Set (WordHeapPiece word dependent)) := by
  intro x hx y hy hlab
  obtain ⟨hxS, hxmax⟩ := mem_historyMaximalPieces.1 hx
  obtain ⟨hyS, hymax⟩ := mem_historyMaximalPieces.1 hy
  rcases wordHeap_equal_labels_comparable hrefl hsymm hlab with hxy | hyx
  · exact (hxmax y hyS hxy).symm
  grind

omit hrefl hsymm

theorem wordHeap_maximal_card_le_labels [Fintype J] [DecidableEq J]
    {word : List J} {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (S : Finset (WordHeapPiece word dependent)) :
    (historyMaximalPieces S).card ≤ Fintype.card J := by
  rw [← Finset.card_image_iff.2 (wordHeap_maximal_label_injective hrefl hsymm)]
  exact Finset.card_le_card (Finset.subset_univ _)

def wordHeapUpperCovers
    (x : WordHeapPiece word dependent) : Finset (WordHeapPiece word dependent) := by
  classical
  exact Finset.univ.filter (fun y => x ⋖ y)

def wordHeapLowerCovers
    (x : WordHeapPiece word dependent) : Finset (WordHeapPiece word dependent) := by
  classical
  exact Finset.univ.filter (fun y => y ⋖ x)

def dependentLabelFinset [Fintype J] (dependent : J → J → Prop) (j : J) : Finset J := by
  classical
  exact Finset.univ.filter (fun i => dependent j i)

end

section
variable {J : Type*} [Fintype J] {word : List J} {dependent : J → J → Prop}
  (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (x : WordHeapPiece word dependent)
include hrefl hsymm

theorem wordHeap_upper_covers_card :
    (wordHeapUpperCovers x).card ≤ (dependentLabelFinset dependent (wordHeapLabel x)).card := by
  classical
  apply Finset.card_le_card_of_injOn wordHeapLabel
  · intro y hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, wordHeap_cover_dependent (Finset.mem_filter.1 hy).2⟩
  · intro y hy z hz hlab
    have hxy := (Finset.mem_filter.1 hy).2
    have hxz := (Finset.mem_filter.1 hz).2
    rcases wordHeap_equal_labels_comparable hrefl hsymm hlab with hyz | hzy
    · rcases hxz.eq_or_eq hxy.le hyz with hyx | hyz
      · exact (hxy.ne hyx.symm).elim
      · exact hyz
    · rcases hxy.eq_or_eq hxz.le hzy with hzx | hzy
      · exact (hxz.ne hzx.symm).elim
      · exact hzy.symm

theorem wordHeap_lower_covers_card :
    (wordHeapLowerCovers x).card ≤ (dependentLabelFinset dependent (wordHeapLabel x)).card := by
  classical
  apply Finset.card_le_card_of_injOn wordHeapLabel
  · intro y hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsymm (wordHeap_cover_dependent
      (Finset.mem_filter.1 hy).2)⟩
  · intro y hy z hz hlab
    have hyx := (Finset.mem_filter.1 hy).2
    have hzx := (Finset.mem_filter.1 hz).2
    rcases wordHeap_equal_labels_comparable hrefl hsymm hlab with hyz | hzy
    · rcases hyx.eq_or_eq hyz hzx.le with hzy | hzxEq
      · exact hzy.symm
      · exact (hzx.ne hzxEq).elim
    · rcases hzx.eq_or_eq hzy hyx.le with hyz | hyxEq
      · exact hyz
      · exact (hyx.ne hyxEq).elim

end

def wordHeapCoverGraph {J : Type*} (word : List J) (dependent : J → J → Prop) :
    SimpleGraph (WordHeapPiece word dependent) where
  Adj x y := x ⋖ y ∨ y ⋖ x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> exact h.ne rfl⟩

instance wordHeapCoverGraph_neighbor_fintype {J : Type*} (word : List J) (dependent : J → J → Prop)
    (x : WordHeapPiece word dependent) : Fintype ((wordHeapCoverGraph word dependent).neighborSet x) :=
  Fintype.ofFinite _

section
variable {J : Type*}

/-- The cover graph's degree is bounded by twice the number of dependent labels, uniformly in history size. -/
theorem wordHeapCoverGraph_degree_le [Fintype J] {word : List J} {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (x : WordHeapPiece word dependent) :
    (wordHeapCoverGraph word dependent).degree x ≤
      2 * (dependentLabelFinset dependent (wordHeapLabel x)).card := by
  classical
  change ((wordHeapCoverGraph word dependent).neighborFinset x).card ≤ _
  have wordHeapCoverGraph_neighbors :
      (wordHeapCoverGraph word dependent).neighborFinset x = wordHeapUpperCovers x ∪ wordHeapLowerCovers x := by
    classical
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [wordHeapUpperCovers, wordHeapLowerCovers, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  rw [wordHeapCoverGraph_neighbors]
  have hupper := wordHeap_upper_covers_card hrefl hsymm x
  have hlower := wordHeap_lower_covers_card hrefl hsymm x
  grind

end

section
/-!
# Upper-set connectivity in the actual cover graph

In a finite partially ordered history, an upward comparability edge is a
chain of covering edges. All its vertices remain inside an upper subset.
Thus the previously constructed components are exactly the cover-connected
components; this connects them to the actual heap degree bound in `WordHeap`.
-/

variable {α : Type*} [PartialOrder α] [DecidableEq α]

section
variable (U : Finset α) (a b : α)

def historyCoverEdge : Prop :=
  a ∈ U ∧ b ∈ U ∧ (a ⋖ b ∨ b ⋖ a)

def HistoryCoverConnected : Prop :=
  Relation.EqvGen (historyCoverEdge U) a b

end

omit [DecidableEq α] in
theorem historyCoverConnected_comparable {U : Finset α} {a b : α}
    (h : HistoryCoverConnected U a b) : HistoryConnected U a b := Relation.EqvGen.mono (r := historyCoverEdge U) (p := historyComparableEdge U)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)⟩) a b h

omit [DecidableEq α] in
theorem historyCoverConnected_of_le [Fintype α] {U : Finset α}
    (hU : IsHistoryUpper Finset.univ U) {a b : α} (ha : a ∈ U) (hab : a ≤ b) :
    HistoryCoverConnected U a b := by
  classical
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  induction le_iff_reflTransGen_covBy.1 hab with
  | refl => exact .refl _
  | @tail c b hac hcb ih =>
    have hac' := le_iff_reflTransGen_covBy.2 hac
    exact .trans _ _ _ (ih hac') (.rel _ _ ⟨hU.2 a ha c (Finset.mem_univ _) hac', hU.2 a ha b (Finset.mem_univ _) (hac'.trans hcb.le), Or.inl hcb⟩)

omit [DecidableEq α] in
/-- Actual upper-set comparability connectivity equals cover connectivity. -/
theorem historyConnected_iff_coverConnected [Fintype α] {U : Finset α}
    (hU : IsHistoryUpper Finset.univ U) {a b : α} :
    HistoryConnected U a b ↔ HistoryCoverConnected U a b := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab.2.2 with hab' | hba'
      · exact historyCoverConnected_of_le hU hab.1 hab'
      · exact .symm _ _ (historyCoverConnected_of_le hU hab.2.1 hba')
    | refl a => exact .refl _
    | symm a b hab ih => exact .symm _ _ ih
    | trans a b c hab hbc ihab ihbc => exact .trans _ _ _ ihab ihbc
  · exact historyCoverConnected_comparable

def historyInducedCoverGraph (U : Finset α) : SimpleGraph U where
  Adj a b := (a : α) ⋖ b ∨ (b : α) ⋖ a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.ne rfl)⟩

def historyCoverGraph (α : Type*) [PartialOrder α] : SimpleGraph α where
  Adj a b := a ⋖ b ∨ b ⋖ a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.ne rfl)⟩

instance historyCoverGraph_locallyFinite [Fintype α] : (historyCoverGraph α).LocallyFinite :=
  fun _ => Fintype.ofFinite _

theorem historyCoverConnected_reachable {U : Finset α} {a b : α}
    (ha : a ∈ U) (hb : b ∈ U) (h : HistoryCoverConnected U a b) :
    (historyInducedCoverGraph U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | rel a b hab => exact (show (historyInducedCoverGraph U).Adj ⟨a, hab.1⟩ ⟨b, hab.2.1⟩ from hab.2.2).reachable
  | refl a => simp
  | symm a b hab ih => exact (ih hb ha).symm
  | trans a b c hab hbc ihab ihbc =>
    by_cases hbU : b ∈ U
    · exact (ihab ha hbU).trans (ihbc hbU hb)
    · have hs : ∀ {x y}, HistoryCoverConnected U x y → x = y ∨ x ∈ U ∧ y ∈ U := by
        intro x y h
        induction h with
        | rel x y h => exact Or.inr ⟨h.1, h.2.1⟩
        | refl x => exact Or.inl rfl
        | symm x y h ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
        | trans x y z hxy hyz ihxy ihyz =>
          rcases ihxy with rfl | ⟨hx, hy⟩
          · exact ihyz
          · rcases ihyz with rfl | ⟨_, hz⟩
            · exact Or.inr ⟨hx, hy⟩
            · exact Or.inr ⟨hx, hz⟩
      rcases hs hab with hab' | hab'
      · exact (hbU (hab' ▸ ha)).elim
      grind

omit [DecidableEq α] in
theorem historyInducedCoverGraph_reachable_connected {U : Finset α} {a b : U}
    (h : (historyInducedCoverGraph U).Reachable a b) :
    HistoryCoverConnected U a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons a c b hac p ih => exact .trans _ _ _ (.rel _ _ ⟨a.prop, c.prop, hac⟩) ih

variable [Fintype α]

theorem historyUpperPolymer_coverGraph_connected {P : Finset α}
    (hP : P ∈ historyUpperPolymers Finset.univ) :
    ((historyCoverGraph α).induce (P : Set α)).Connected := by
  obtain ⟨hupper, hconn⟩ := mem_historyUpperPolymers.1 hP
  obtain ⟨x, hx⟩ := hconn.1
  let : Nonempty (P : Set α) := ⟨⟨x, hx⟩⟩
  constructor
  intro a b
  change (historyInducedCoverGraph P).Reachable a b
  exact (show HistoryConnected P a.1 b.1 ↔ (historyInducedCoverGraph P).Reachable ⟨a.1, a.prop⟩ ⟨b.1, b.prop⟩ by
    rw [historyConnected_iff_coverConnected hupper]
    exact ⟨historyCoverConnected_reachable a.prop b.prop, historyInducedCoverGraph_reachable_connected⟩).1 (hconn.2 a a.prop b b.prop)
end

section
/-!
# Closed spanning walks of finite connected graphs

A finite connected graph has a closed walk based at any specified vertex,
visiting all vertices, of length twice the number of vertices minus two.
The proof constructs a spanning tree and deletes a leaf different from the
base vertex. This supplies the concrete encoding for the source's connected
upper-set count.
-/

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
  {T : SimpleGraph V} (hT : T.IsTree) (r : V)
include hT

theorem finite_tree_closed_spanning_walk :
    ∃ p : T.Walk r r, p.length = 2 * (Fintype.card V - 1) ∧ ∀ v, v ∈ p.support := by
  classical
  have hmain : ∀ n : ℕ, ∀ (V : Type u) [Fintype V], Fintype.card V = n →
      ∀ (T : SimpleGraph V), T.IsTree → ∀ r : V,
        ∃ p : T.Walk r r, p.length = 2 * (Fintype.card V - 1) ∧ ∀ v, v ∈ p.support := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro V instV hcard T hT r
    by_cases hs : Subsingleton V
    · let : Subsingleton V := hs
      let : Unique V := { default := r, uniq := fun v => Subsingleton.elim v r }
      refine ⟨.nil, by simp, ?_⟩
      intro v
      simp [Subsingleton.elim v r]
    · let : Nontrivial V := not_subsingleton_iff_nontrivial.1 hs
      obtain ⟨a, b, hab, ha, hb⟩ := hT.exists_ne_and_degree_eq_one
      have hleaf : ∃ v : V, v ≠ r ∧ T.degree v = 1 := by
        by_cases har : a = r
        · exact ⟨b, fun hbr => hab (har.trans hbr.symm), hb⟩
        · exact ⟨a, har, ha⟩
      obtain ⟨v, hvr, hdeg⟩ := hleaf
      let S : Set V := {v}ᶜ
      let T' := T.induce S
      have hcard' : Fintype.card S = Fintype.card V - 1 := by
        simp only [S, Fintype.card_compl_set, Fintype.card_unique]
      obtain ⟨p', hp'len, hp'all⟩ := ih (Fintype.card S) (by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := v) (by simp [S])) S rfl T'
        ({
          connected := hT.connected.induce_compl_singleton_of_degree_eq_one hdeg
          isAcyclic := hT.isAcyclic.induce S })
        ⟨r, by simpa [S] using hvr.symm⟩
      let f : T' →g T := { toFun := Subtype.val, map_rel' := fun h => h }
      let p : T.Walk r r := p'.map f
      have hplen : p.length = 2 * (Fintype.card S - 1) := by
        simpa only [p, SimpleGraph.Walk.length_map] using hp'len
      have hpall : ∀ x : V, x ≠ v → x ∈ p.support := by
        intro x hxv
        rw [show p = p'.map f from rfl, SimpleGraph.Walk.support_map]
        exact List.mem_map.2 ⟨⟨x, by simpa [S] using hxv⟩, hp'all _, rfl⟩
      obtain ⟨w, hvw, _⟩ := T.degree_eq_one_iff_existsUnique_adj.1 hdeg
      have hwp := hpall w hvw.ne.symm
      let left := p.takeUntil w hwp
      let right := p.dropUntil w hwp
      let excursion : T.Walk w w := .cons hvw.symm (.cons hvw .nil)
      let q := (left.append excursion).append right
      have hsplit : left.length + right.length = p.length := by
        simpa only [SimpleGraph.Walk.length_append] using congrArg SimpleGraph.Walk.length (p.take_spec hwp)
      refine ⟨q, by
          simp only [q, excursion, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil]
          have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.2 inferInstance
          omega, ?_⟩
      intro x
      by_cases hxv : x = v
      · subst x
        simp only [q, SimpleGraph.Walk.mem_support_append_iff, excursion,
          SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons]
        exact Or.inl (Or.inr (Or.inr (Or.inl trivial)))
      · have hx := hpall x hxv
        have hxsplit : x ∈ left.support ∨ x ∈ right.support := by
          rw [← p.take_spec hwp, SimpleGraph.Walk.mem_support_append_iff] at hx
          exact hx
        simp only [q, SimpleGraph.Walk.mem_support_append_iff]
        exact hxsplit.elim (fun hx => Or.inl (Or.inl hx)) Or.inr
  simp [*]

omit hT
include hG

/-- The source's DFS encoding is available for every actual finite connected graph. -/
theorem finite_connected_closed_spanning_walk :
    ∃ p : G.Walk r r, p.length = 2 * (Fintype.card V - 1) ∧ ∀ v, v ∈ p.support := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨p, hplen, hpall⟩ := finite_tree_closed_spanning_walk hT r
  exact ⟨p.mapLe hTG, by simp [*],
    fun v => by simp [*]⟩
end

/-!
# The actual bounded-degree connected-subset count

A connected k-vertex subset containing a specified root is the support of a
closed walk of length 2(k-1). Distinct subsets give distinct support walks.
The walk count follows directly from the finite neighbor recursion. Thus the
source's connected-set bound is proved, rather than assumed as an activity
premise.
-/

theorem graph_walk_count_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {n : ℕ} (u v : V) :
    (G.finsetWalkLength n u v).card ≤ D ^ n := by
  induction n generalizing u with
  | zero =>
    simp only [SimpleGraph.finsetWalkLength]
    bound
  | succ n ih =>
    rw [SimpleGraph.finsetWalkLength]
    apply le_trans Finset.card_biUnion_le
    simp
    apply le_trans (Finset.sum_le_sum (fun _ _ => ih _))
    simp
    apply LE.le.trans_eq (Nat.mul_le_mul_right _ (hD u))
    ring

section
variable {V : Type*} [Fintype V]

def graphConnectedSubsets (G : SimpleGraph V) (x : V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter (fun P => x ∈ P ∧ P.card = k ∧ (G.induce (P : Set V)).Connected)

theorem mem_graphConnectedSubsets {G : SimpleGraph V} {x : V} {k : ℕ} {P : Finset V} :
    P ∈ graphConnectedSubsets G x k ↔ x ∈ P ∧ P.card = k ∧ (G.induce (P : Set V)).Connected := by
  classical
  simp [graphConnectedSubsets]

theorem graphConnectedSubset_closed_walk [DecidableEq V] {G : SimpleGraph V} {x : V} {k : ℕ}
    {P : Finset V} (hP : P ∈ graphConnectedSubsets G x k) :
    ∃ p : G.Walk x x, p.length = 2 * (k - 1) ∧ p.support.toFinset = P := by
  classical
  obtain ⟨hx, hcard, hconn⟩ := mem_graphConnectedSubsets.1 hP
  obtain ⟨p, hplen, hpall⟩ := finite_connected_closed_spanning_walk hconn ⟨x, hx⟩
  refine ⟨p.map ({ toFun := Subtype.val, map_rel' := fun h => h }), ?_, ?_⟩
  · simp [*]
  · ext y
    rw [List.mem_toFinset, SimpleGraph.Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact hzy ▸ z.prop
    · intro hy
      exact ⟨⟨y, hy⟩, hpall _, rfl⟩

end

section
/-!
# Uniform positivity of the actual finite history density

The connected-subset count is applied to the actual upper polymers, and their
actual signed order weights are bounded by the uniform mark bound. A finite
geometric sum then gives the source activity estimate and positivity threshold.
No activity, partition positivity, or deletion equation is assumed.
-/

theorem history_finite_geom_sum_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, r ^ j) ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.2 hr1)).2
  rw [geom_sum_mul_neg]
  simp [*]

theorem history_degree_activity_threshold {D ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε ≤ 1 / (2 + 2 * D ^ 2)) :
    0 ≤ 2 * D ^ 2 * ε ∧ 2 * D ^ 2 * ε < 1 ∧ ε / (1 - 2 * D ^ 2 * ε) ≤ 1 / 2 := by
  have hs := (le_div_iff₀ (by positivity)).1 hsmall
  have hp : 0 < 1 - 2 * D ^ 2 * ε := by
    by_cases he : ε = 0
    · simp [he]
    grind
  refine ⟨by positivity, by linarith, (div_le_iff₀ hp).2 ?_⟩
  nlinarith

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

section
variable {weight : α → ℝ} {ρ t B : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B)
  (hw : ∀ x, |weight x| ≤ B) {D : ℕ} (hD : ∀ x : α, (historyCoverGraph α).degree x ≤ D)
  (hsmall : t * B / ρ ≤ 1 / (2 + 2 * (D : ℝ) ^ 2)) (R : Finset α) (x : α)
include hD

theorem historyUpperRows_card_by_size
    (j : ℕ) :
    ((historyGasRows (historyUpperPolymers Finset.univ) historyMaximalPieces R x).filter
      (fun P => P.card - 1 = j)).card ≤ D ^ (2 * j) := by
  classical
  calc
    _ ≤ (graphConnectedSubsets (historyCoverGraph α) x (j + 1)).card := by
      apply Finset.card_le_card
      intro P hP
      obtain ⟨hProw, hsize⟩ := Finset.mem_filter.1 hP
      obtain ⟨hPpoly, hxmax, _⟩ := Finset.mem_filter.1 hProw
      have hxP := historyMaximalPieces_subset P hxmax
      refine mem_graphConnectedSubsets.2 ⟨hxP, ?_, historyUpperPolymer_coverGraph_connected hPpoly⟩
      grind
    _ ≤ _ := by
      have graph_connected_subsets_card_le :
          (graphConnectedSubsets (historyCoverGraph α) x (j + 1)).card ≤ D ^ (2 * ((j + 1) - 1)) := by
        let G := historyCoverGraph α
        let k := j + 1
        classical
        let f := fun P =>
          if hP : P ∈ graphConnectedSubsets G x k then Classical.choose (graphConnectedSubset_closed_walk hP)
            else .nil
        have hf : ∀ P ∈ graphConnectedSubsets G x k,
            (f P).length = 2 * (k - 1) ∧ (f P).support.toFinset = P := by
          grind
        trans (G.finsetWalkLength (2 * (k - 1)) x x).card
        · apply Finset.card_le_card_of_injOn f
          · intro P hP
            exact SimpleGraph.mem_finsetWalkLength_iff.2 (hf P hP).1
          · intro P hP Q hQ hPQ
            grind
        exact graph_walk_count_le hD _ _
      simpa only [Nat.add_sub_cancel] using
        graph_connected_subsets_card_le

include hρ ht hB hw hsmall

theorem historyUpperRows_activity_le :
    (∑ P ∈ historyGasRows (historyUpperPolymers Finset.univ) historyMaximalPieces R x,
      |historyComponentWeight weight ρ t P| * (2 : ℝ) ^ ((historyMaximalPieces P).card - 1)) ≤ 1 / 2 := by
  classical
  let A := historyGasRows (historyUpperPolymers Finset.univ) historyMaximalPieces R x
  let ε := t * B / ρ
  have hε := div_nonneg (mul_nonneg ht hB) hρ.le
  have hthreshold := history_degree_activity_threshold hε hsmall
  have hmap : ∀ P ∈ A, P.card - 1 ∈ Finset.range (Fintype.card α) := by
    intro P hP
    have hpos := Finset.card_pos.2 ⟨x, historyMaximalPieces_subset P (Finset.mem_filter.1 hP).2.1⟩
    have hle := Finset.card_le_univ P
    grind
  have hterm : ∀ P ∈ A,
      |historyComponentWeight weight ρ t P| * (2 : ℝ) ^ ((historyMaximalPieces P).card - 1) ≤
        ε ^ P.card * (2 : ℝ) ^ (P.card - 1) := by
    intro P hP
    have hc : |historyComponentWeight weight ρ t P| ≤ (t * B / ρ) ^ P.card := by
      have hp := div_nonneg ht hρ.le
      have hprod : (∏ x ∈ P, |weight x|) ≤ B ^ P.card := by
        apply LE.le.trans_eq (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun y _ => hw y))
        simp
      unfold historyComponentWeight
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp _),
        abs_of_nonneg (historyOrderVolume_nonneg), Finset.abs_prod]
      apply LE.le.trans_eq (mul_le_mul (mul_le_mul_of_nonneg_left (historyOrderVolume_le_one)
        (pow_nonneg hp _))
        hprod (by positivity) (by positivity))
      ring
    have hm :=
      Nat.sub_le_sub_right (Finset.card_le_card (historyMaximalPieces_subset P)) 1
    bound
  have hfiber : ∀ j,
      (∑ P ∈ A.filter (fun P => P.card - 1 = j),
        |historyComponentWeight weight ρ t P| * (2 : ℝ) ^ ((historyMaximalPieces P).card - 1)) ≤
          (D : ℝ) ^ (2 * j) * (ε ^ (j + 1) * (2 : ℝ) ^ j) := by
    intro j
    trans ∑ _P ∈ A.filter (fun P => P.card - 1 = j), ε ^ (j + 1) * (2 : ℝ) ^ j
    · apply Finset.sum_le_sum
      intro P hP
      obtain ⟨hPA, hsize⟩ := Finset.mem_filter.1 hP
      have hxP := historyMaximalPieces_subset P (Finset.mem_filter.1 hPA).2.1
      grind
    trans ((A.filter (fun P => P.card - 1 = j)).card : ℝ) * (ε ^ (j + 1) * (2 : ℝ) ^ j)
    · simp
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast historyUpperRows_card_by_size hD R x j
  change (∑ P ∈ A, _) ≤ _
  apply Eq.trans_le (Finset.sum_fiberwise_of_maps_to hmap _).symm
  apply le_trans (Finset.sum_le_sum (fun j _ => hfiber j))
  apply le_trans _ hthreshold.2.2
  calc
    _ = ε * ∑ j ∈ Finset.range (Fintype.card α), (2 * (D : ℝ) ^ 2 * ε) ^ j := by
      rw [Finset.mul_sum]
      ring
    _ ≤ ε * (1 / (1 - 2 * (D : ℝ) ^ 2 * ε)) :=
      mul_le_mul_of_nonneg_left (history_finite_geom_sum_le hthreshold.1 hthreshold.2.1 _) hε
    _ = ε / (1 - 2 * (D : ℝ) ^ 2 * ε) := by ring

end

omit [Fintype α] in
@[simp] theorem historyRestrictedUpperDensity_empty {weight : α → ℝ} {ρ t : ℝ} {S : Finset α} :
    historyRestrictedUpperDensity weight ρ t S ∅ = 1 := by
  rw [historyRestrictedUpperDensity_eq_gas]
  exact historyGasPartition_empty (fun _ hP => historyUpperPolymer_support_nonempty hP)

/-- The actual finite history density has the source's uniform maximal-piece bounds. -/
theorem historyUpperDensity_bounds_of_degree_bound (weight : α → ℝ) {ρ t B : ℝ}
    (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B) (hw : ∀ x, |weight x| ≤ B)
    {D : ℕ} (hD : ∀ x : α, (historyCoverGraph α).degree x ≤ D)
    (hsmall : t * B / ρ ≤ 1 / (2 + 2 * (D : ℝ) ^ 2)) :
    (1 / 2 : ℝ) ^ (historyMaximalPieces (Finset.univ : Finset α)).card ≤
        historyScaledUpperDensity weight ρ Finset.univ t ∧
      historyScaledUpperDensity weight ρ Finset.univ t ≤
        (3 / 2 : ℝ) ^ (historyMaximalPieces (Finset.univ : Finset α)).card := by
  have hpos :
      ∀ R, 0 < historyRestrictedUpperDensity weight ρ t Finset.univ R ∧ ∀ x ∈ R,
        historyRestrictedUpperDensity weight ρ t Finset.univ (R.erase x) / 2 ≤
          historyRestrictedUpperDensity weight ρ t Finset.univ R ∧
        historyRestrictedUpperDensity weight ρ t Finset.univ R ≤
          3 / 2 * historyRestrictedUpperDensity weight ρ t Finset.univ (R.erase x) := by
    apply historyRestrictedUpperDensity_positive
    intro R x hx
    exact historyUpperRows_activity_le hρ ht hB hw hD hsmall R x
  have hb := deletion_ratios_global_bounds
    (historyRestrictedUpperDensity_empty) (fun R x hx => (hpos R).2 x hx)
    (historyMaximalPieces (Finset.univ : Finset α))
  have heq : historyRestrictedUpperDensity weight ρ t Finset.univ (historyMaximalPieces Finset.univ) =
      historyScaledUpperDensity weight ρ Finset.univ t := by
    unfold historyRestrictedUpperDensity
    rw [historyRestrictedUpperSets_full, historyScaledUpperDensity_eq_components]
  grind

end

end NearlyMinimax
