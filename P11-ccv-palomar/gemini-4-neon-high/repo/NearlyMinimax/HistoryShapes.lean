module

public import Mathlib

@[expose] public section

noncomputable section
open scoped BigOperators
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section PolyAndOrder
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def historyMaximalPieces (S : Finset α) : Finset α := by
  classical exact S.filter fun x => ∀ y ∈ S, x ≤ y → y = x

theorem mem_historyMaximalPieces {S : Finset α} {x : α} :
    x ∈ historyMaximalPieces S ↔ x ∈ S ∧ ∀ y ∈ S, x ≤ y → y = x := by
  classical simp only [historyMaximalPieces, Finset.mem_filter]

theorem historyMaximalPieces_subset (S : Finset α) : historyMaximalPieces S ⊆ S :=
  fun _ hx => (mem_historyMaximalPieces.1 hx).1

def historyDeletionCoefficient (weight : α → ℝ) : ℕ → Finset α → ℝ
  | 0, _ => 1
  | k + 1, S => ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionCoefficient weight k (S.erase x)

@[simp] theorem historyDeletionCoefficient_zero (weight : α → ℝ) (S : Finset α) :
    historyDeletionCoefficient weight 0 S = 1 := rfl
@[simp] theorem historyDeletionCoefficient_succ (weight : α → ℝ) (k : ℕ) (S : Finset α) :
    historyDeletionCoefficient weight (k + 1) S =
      ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionCoefficient weight k (S.erase x) := rfl

def historyDeletionPolynomial (weight : α → ℝ) (S : Finset α) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (S.card + 1), t ^ k / (k.factorial : ℝ) * historyDeletionCoefficient weight k S

@[simp] theorem historyDeletionPolynomial_at_zero (weight : α → ℝ) (S : Finset α) :
    historyDeletionPolynomial weight S 0 = 1 := by
  unfold historyDeletionPolynomial
  rw [Finset.sum_eq_single 0] <;> [simp; (intro k _ hk0; simp [zero_pow hk0]); simp]

private theorem historyDeletionPolynomial_hasDerivAt (weight : α → ℝ) (S : Finset α) (t : ℝ) :
    HasDerivAt (historyDeletionPolynomial weight S)
      (∑ x ∈ historyMaximalPieces S, weight x * historyDeletionPolynomial weight (S.erase x) t) t := by
  have hd : HasDerivAt (historyDeletionPolynomial weight S)
      (∑ k ∈ Finset.range (S.card + 1), (k : ℝ) * t ^ (k - 1) / (k.factorial : ℝ) * historyDeletionCoefficient weight k S) t :=
    HasDerivAt.fun_sum fun k _ => by
      simpa only [id_eq, mul_one] using! (((hasDerivAt_id t).pow k).div_const (k.factorial : ℝ)).mul_const _
  convert hd using 1
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
  have h1 : (∑ k ∈ Finset.range S.card, ((k + 1 : ℕ) : ℝ) * t ^ k / ((k + 1).factorial : ℝ) * historyDeletionCoefficient weight (k + 1) S) =
      ∑ k ∈ Finset.range S.card, t ^ k / (k.factorial : ℝ) * historyDeletionCoefficient weight (k + 1) S :=
    Finset.sum_congr rfl fun k _ => by rw [Nat.factorial_succ]; push_cast; field_simp
  rw [h1]; simp_rw [historyDeletionCoefficient_succ, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxS := historyMaximalPieces_subset S hx
  have hc : (S.erase x).card + 1 = S.card := by have := Finset.card_erase_of_mem hxS; have := Finset.card_pos.2 ⟨x, hxS⟩; omega
  unfold historyDeletionPolynomial; rw [hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def IncomparableHistoryParts (P Q : Finset α) : Prop := ∀ p ∈ P, ∀ q ∈ Q, ¬ p ≤ q ∧ ¬ q ≤ p

omit [DecidableEq α] in
theorem IncomparableHistoryParts.disjoint {P Q : Finset α} (h : IncomparableHistoryParts P Q) : Disjoint P Q :=
  Finset.disjoint_left.2 fun x hxP hxQ => (h x hxP x hxQ).1 le_rfl

private theorem historyMaximalPieces_union {P Q : Finset α} (h : IncomparableHistoryParts P Q) :
    historyMaximalPieces (P ∪ Q) = historyMaximalPieces P ∪ historyMaximalPieces Q := by
  classical
  ext x; rw [mem_historyMaximalPieces, Finset.mem_union]
  constructor
  · rintro ⟨hx, hm⟩
    rcases hx with hxP | hxQ
    · exact Finset.mem_union.2 (Or.inl (mem_historyMaximalPieces.2 ⟨hxP, fun y hy hxy => hm y (Finset.mem_union_left _ hy) hxy⟩))
    · exact Finset.mem_union.2 (Or.inr (mem_historyMaximalPieces.2 ⟨hxQ, fun y hy hxy => hm y (Finset.mem_union_right _ hy) hxy⟩))
  · intro hx
    rcases Finset.mem_union.1 hx with hxP | hxQ
    · obtain ⟨hxP, hm⟩ := mem_historyMaximalPieces.1 hxP
      exact ⟨Or.inl hxP, fun y hy hxy => (Finset.mem_union.1 hy).elim (fun hyP => hm y hyP hxy) (fun hyQ => ((h x hxP y hyQ).1 hxy).elim)⟩
    · obtain ⟨hxQ, hm⟩ := mem_historyMaximalPieces.1 hxQ
      exact ⟨Or.inr hxQ, fun y hy hxy => (Finset.mem_union.1 hy).elim (fun hyP => ((h y hyP x hxQ).2 hxy).elim) (fun hyQ => hm y hyQ hxy)⟩

def historyOrderCount (S : Finset α) : ℝ := historyDeletionCoefficient (fun _ : α => (1 : ℝ)) S.card S
def historyOrderVolume (S : Finset α) : ℝ := historyOrderCount S / (S.card.factorial : ℝ)

@[simp] theorem historyOrderVolume_empty : historyOrderVolume (∅ : Finset α) = 1 := by simp [historyOrderVolume, historyOrderCount]

private theorem historyOrderCount_recursion (S : Finset α) (hS : S.Nonempty) :
    historyOrderCount S = ∑ x ∈ historyMaximalPieces S, historyOrderCount (S.erase x) := by
  have hc : S.card = (S.card - 1) + 1 := by have := Finset.card_pos.2 hS; omega
  unfold historyOrderCount; rw [hc, historyDeletionCoefficient_succ]
  exact Finset.sum_congr rfl fun x hx => by rw [Finset.card_erase_of_mem (historyMaximalPieces_subset S hx), one_mul]

private theorem historyOrderVolume_nonneg (S : Finset α) : 0 ≤ historyOrderVolume S := by
  have hh : ∀ k (T : Finset α), 0 ≤ historyDeletionCoefficient (fun _ : α => (1 : ℝ)) k T := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih => intro T; rw [historyDeletionCoefficient_succ]; exact Finset.sum_nonneg fun x _ => by simpa using ih (T.erase x)
  exact div_nonneg (hh S.card S) (by positivity)

private theorem historyOrderVolume_le_one (S : Finset α) : historyOrderVolume S ≤ 1 := by
  have hle : historyOrderCount S ≤ (S.card.factorial : ℝ) := by
    induction S using Finset.strongInductionOn
    rename_i S ih
    by_cases he : S = ∅
    · subst S; simp [historyOrderCount]
    · have hS := Finset.nonempty_iff_ne_empty.2 he
      have hn := Finset.card_pos.2 hS
      rw [historyOrderCount_recursion S hS]
      have h1 : (∑ x ∈ historyMaximalPieces S, historyOrderCount (S.erase x)) ≤
          ((historyMaximalPieces S).card : ℝ) * ((S.card - 1).factorial : ℝ) :=
        (Finset.sum_le_sum fun x hx => by
          have hxS := historyMaximalPieces_subset S hx
          simpa only [Finset.card_erase_of_mem hxS] using ih (S.erase x) (Finset.erase_ssubset hxS)).trans_eq (by simp)
      refine h1.trans ((mul_le_mul_of_nonneg_right (show ((historyMaximalPieces S).card : ℝ) ≤ S.card by exact_mod_cast Finset.card_le_card (historyMaximalPieces_subset S)) (by positivity)).trans_eq ?_)
      have hc : S.card = (S.card - 1) + 1 := by omega
      conv_rhs => rw [hc, Nat.factorial_succ]
      push_cast; congr 1; exact_mod_cast hc
  exact (div_le_one (by positivity : 0 < (S.card.factorial : ℝ))).2 hle

private theorem historyOrderVolume_recursion (S : Finset α) :
    (S.card : ℝ) * historyOrderVolume S = ∑ x ∈ historyMaximalPieces S, historyOrderVolume (S.erase x) := by
  classical
  by_cases he : S = ∅
  · subst S; simp [historyMaximalPieces]
  · have hS := Finset.nonempty_iff_ne_empty.2 he
    have hc : S.card = (S.card - 1) + 1 := by have := Finset.card_pos.2 hS; omega
    unfold historyOrderVolume; rw [historyOrderCount_recursion S hS]
    conv_lhs => arg 2; arg 2; rw [hc, Nat.factorial_succ]
    push_cast
    have hr : (S.card : ℝ) = ((S.card - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    calc _ = (∑ x ∈ historyMaximalPieces S, historyOrderCount (S.erase x)) / ((S.card - 1).factorial : ℝ) := by
          rw [hr]; field_simp [show (((S.card - 1 : ℕ) : ℝ) + 1) ≠ 0 by positivity]
      _ = _ := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => by rw [Finset.card_erase_of_mem (historyMaximalPieces_subset S hx)]

private theorem historyOrderVolume_union {P Q : Finset α} (hinc : IncomparableHistoryParts P Q) :
    historyOrderVolume (P ∪ Q) = historyOrderVolume P * historyOrderVolume Q := by
  classical
  have hmain : ∀ n : ℕ, ∀ P Q : Finset α, (P ∪ Q).card = n → IncomparableHistoryParts P Q →
      historyOrderVolume (P ∪ Q) = historyOrderVolume P * historyOrderVolume Q := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P Q hn hinc
      by_cases he : P ∪ Q = ∅
      · rcases Finset.union_eq_empty.1 he with ⟨rfl, rfl⟩; simp
      · have hdis := hinc.disjoint
        have hleft : (∑ x ∈ historyMaximalPieces P, historyOrderVolume ((P ∪ Q).erase x)) =
            (P.card : ℝ) * historyOrderVolume P * historyOrderVolume Q := by
          calc _ = ∑ x ∈ historyMaximalPieces P, historyOrderVolume (P.erase x) * historyOrderVolume Q :=
                Finset.sum_congr rfl fun x hx => by
                  have hxP := historyMaximalPieces_subset P hx
                  have hU : (P ∪ Q).erase x = P.erase x ∪ Q := by
                    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (fun hxQ => Finset.disjoint_left.1 hdis hxP hxQ)]
                  rw [hU]; exact ih _ (by rw [← hU, ← hn]; exact Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_union_left _ hxP)))
                    _ _ rfl fun p hp q hq => hinc p (Finset.mem_of_mem_erase hp) q hq
            _ = (∑ x ∈ historyMaximalPieces P, historyOrderVolume (P.erase x)) * historyOrderVolume Q := (Finset.sum_mul ..).symm
            _ = _ := by rw [← historyOrderVolume_recursion]
        have hright : (∑ x ∈ historyMaximalPieces Q, historyOrderVolume ((P ∪ Q).erase x)) =
            (Q.card : ℝ) * historyOrderVolume P * historyOrderVolume Q := by
          calc _ = ∑ x ∈ historyMaximalPieces Q, historyOrderVolume P * historyOrderVolume (Q.erase x) :=
                Finset.sum_congr rfl fun x hx => by
                  have hxQ := historyMaximalPieces_subset Q hx
                  have hU : (P ∪ Q).erase x = P ∪ Q.erase x := by
                    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (fun hxP => Finset.disjoint_left.1 hdis hxP hxQ)]
                  rw [hU]; exact ih _ (by rw [← hU, ← hn]; exact Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_union_right _ hxQ)))
                    _ _ rfl fun p hp q hq => hinc p hp q (Finset.mem_of_mem_erase hq)
            _ = historyOrderVolume P * (∑ x ∈ historyMaximalPieces Q, historyOrderVolume (Q.erase x)) := (Finset.mul_sum ..).symm
            _ = _ := by rw [← historyOrderVolume_recursion]; ring
        have hrec := historyOrderVolume_recursion (P ∪ Q)
        rw [historyMaximalPieces_union hinc, Finset.sum_union (hdis.mono (historyMaximalPieces_subset P) (historyMaximalPieces_subset Q)),
          hleft, hright] at hrec
        have hpos : 0 < ((P ∪ Q).card : ℝ) := by exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 he)
        apply mul_left_cancel₀ hpos.ne'
        rw [hrec, Finset.card_union_of_disjoint hdis]; push_cast; ring
  exact hmain (P ∪ Q).card P Q rfl hinc

def historyComponentWeight (weight : α → ℝ) (ρ t : ℝ) (P : Finset α) : ℝ :=
  (t / ρ) ^ P.card * historyOrderVolume P * ∏ x ∈ P, weight x

private theorem historyComponentWeight_union (weight : α → ℝ) (ρ t : ℝ) {P Q : Finset α}
    (hinc : IncomparableHistoryParts P Q) :
    historyComponentWeight weight ρ t (P ∪ Q) = historyComponentWeight weight ρ t P * historyComponentWeight weight ρ t Q := by
  have hdis := hinc.disjoint; unfold historyComponentWeight
  rw [Finset.card_union_of_disjoint hdis, pow_add, historyOrderVolume_union hinc, Finset.prod_union hdis]; ring

private theorem historyComponentWeight_abs_le {weight : α → ℝ} {ρ t B : ℝ} (P : Finset α)
    (hρ : 0 < ρ) (ht : 0 ≤ t) (hw : ∀ x ∈ P, |weight x| ≤ B) :
    |historyComponentWeight weight ρ t P| ≤ (t * B / ρ) ^ P.card := by
  have hp : 0 ≤ t / ρ := div_nonneg ht hρ.le
  have hprod : (∏ x ∈ P, |weight x|) ≤ B ^ P.card :=
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hw).trans_eq (by simp)
  unfold historyComponentWeight
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp _), abs_of_nonneg (historyOrderVolume_nonneg P), Finset.abs_prod]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (historyOrderVolume_le_one P) (pow_nonneg hp _)) hprod (by positivity) (by positivity)).trans_eq
    (by rw [mul_one, ← mul_pow]; congr 1; ring)

def IsHistoryUpper (S U : Finset α) : Prop := U ⊆ S ∧ ∀ x ∈ U, ∀ y ∈ S, x ≤ y → y ∈ U
def historyUpperSets (S : Finset α) : Finset (Finset α) := by classical exact S.powerset.filter (IsHistoryUpper S)

omit [DecidableEq α] in
theorem mem_historyUpperSets {S U : Finset α} : U ∈ historyUpperSets S ↔ IsHistoryUpper S U := by
  classical simp only [historyUpperSets, Finset.mem_filter, Finset.mem_powerset]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private theorem historyUpper_maximal_subset {S U : Finset α} (hU : IsHistoryUpper S U) :
    historyMaximalPieces U ⊆ historyMaximalPieces S := fun x hx =>
  let ⟨hxU, hmax⟩ := mem_historyMaximalPieces.1 hx
  mem_historyMaximalPieces.2 ⟨hU.1 hxU, fun y hy hxy => hmax y (hU.2 x hxU y hy hxy) hxy⟩

private theorem historyUpper_disjoint_iff {S P Q : Finset α} (hP : IsHistoryUpper S P) (hQ : IsHistoryUpper S Q) :
    Disjoint P Q ↔ Disjoint (historyMaximalPieces P) (historyMaximalPieces Q) := by
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.not_nonempty_iff_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  refine not_congr ⟨?_, fun ⟨x, hx⟩ => ⟨x, Finset.mem_inter.2 ⟨historyMaximalPieces_subset P (Finset.mem_inter.1 hx).1,
      historyMaximalPieces_subset Q (Finset.mem_inter.1 hx).2⟩⟩⟩
  rintro ⟨x, hx⟩
  obtain ⟨hxP, hxQ⟩ := Finset.mem_inter.1 hx
  obtain ⟨y, hxy, hyS, hmax⟩ := S.exists_le_maximal (hP.1 hxP)
  have hymax : ∀ T, IsHistoryUpper S T → y ∈ T → y ∈ historyMaximalPieces T := fun T hT hyT =>
    mem_historyMaximalPieces.2 ⟨hyT, fun z hz hyz => le_antisymm (hmax (hT.1 hz) hyz) hyz⟩
  exact ⟨y, Finset.mem_inter.2 ⟨hymax P hP (hP.2 x hxP y hyS hxy), hymax Q hQ (hQ.2 x hxQ y hyS hxy)⟩⟩

def historyUpperDensity (weight : α → ℝ) (S : Finset α) (t : ℝ) : ℝ :=
  ∑ U ∈ historyUpperSets S, t ^ U.card * historyOrderVolume U * ∏ x ∈ U, weight x

@[simp] theorem historyUpperDensity_at_zero (weight : α → ℝ) (S : Finset α) : historyUpperDensity weight S 0 = 1 := by
  unfold historyUpperDensity
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro U _ hne; simp only [zero_pow (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hne)), zero_mul]
  · intro h; exact (h (mem_historyUpperSets.2 ⟨Finset.empty_subset _, by simp⟩)).elim

private theorem historyUpperDensity_hasDerivAt (weight : α → ℝ) (S : Finset α) (t : ℝ) :
    HasDerivAt (historyUpperDensity weight S)
      (∑ x ∈ historyMaximalPieces S, weight x * historyUpperDensity weight (S.erase x) t) t := by
  classical
  have hh : HasDerivAt (historyUpperDensity weight S)
      (∑ U ∈ historyUpperSets S, ((U.card : ℝ) * t ^ (U.card - 1)) * historyOrderVolume U * ∏ x ∈ U, weight x) t :=
    HasDerivAt.fun_sum fun U _ => by simpa only [id_eq, mul_one] using! ((hasDerivAt_id t).pow U.card).mul_const _ |>.mul_const _
  have hterm (U : Finset α) : ((U.card : ℝ) * t ^ (U.card - 1)) * historyOrderVolume U * (∏ x ∈ U, weight x) =
      ∑ x ∈ historyMaximalPieces U, weight x * (t ^ (U.erase x).card * historyOrderVolume (U.erase x) * ∏ y ∈ U.erase x, weight y) := by
    calc _ = t ^ (U.card - 1) * ((U.card : ℝ) * historyOrderVolume U) * (∏ x ∈ U, weight x) := by ring
      _ = t ^ (U.card - 1) * (∑ x ∈ historyMaximalPieces U, historyOrderVolume (U.erase x)) * (∏ x ∈ U, weight x) := by rw [historyOrderVolume_recursion]
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx => by
          have hxU := historyMaximalPieces_subset U hx
          rw [Finset.card_erase_of_mem hxU, ← Finset.mul_prod_erase U weight hxU]; ring
  simp_rw [hterm] at hh
  convert hh using 1
  have hbij : (∑ i ∈ (historyUpperSets S).sigma historyMaximalPieces,
        weight i.2 * (t ^ (i.1.erase i.2).card * historyOrderVolume (i.1.erase i.2) * ∏ y ∈ i.1.erase i.2, weight y)) =
      ∑ i ∈ (historyMaximalPieces S).sigma (fun x => historyUpperSets (S.erase x)),
        weight i.1 * (t ^ i.2.card * historyOrderVolume i.2 * ∏ y ∈ i.2, weight y) := by
    apply Finset.sum_bij (fun i _ => ⟨i.2, i.1.erase i.2⟩)
    · intro i hi
      obtain ⟨hiU, hix⟩ := Finset.mem_sigma.1 hi; have hU := mem_historyUpperSets.1 hiU
      refine Finset.mem_sigma.2 ⟨historyUpper_maximal_subset hU hix, mem_historyUpperSets.2 ⟨Finset.erase_subset_erase _ hU.1, fun a ha b hb hab =>
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hb).1, hU.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab⟩⟩⟩
    · intro i hi j hj heq
      obtain ⟨_, hix⟩ := Finset.mem_sigma.1 hi; obtain ⟨_, hjx⟩ := Finset.mem_sigma.1 hj
      have hx : i.2 = j.2 := congrArg Sigma.fst heq
      have hrest : i.1.erase i.2 = j.1.erase j.2 := congrArg (fun z : Sigma (fun _ : α => Finset α) => z.2) heq
      have hwhole : i.1 = j.1 := by rw [← Finset.insert_erase (historyMaximalPieces_subset i.1 hix), ← Finset.insert_erase (historyMaximalPieces_subset j.1 hjx), hrest, hx]
      cases i; cases j; dsimp at hx hwhole; subst_vars; rfl
    · intro i hi
      obtain ⟨hix, hiU⟩ := Finset.mem_sigma.1 hi; have hU := mem_historyUpperSets.1 hiU
      obtain ⟨hxS, hmax⟩ := mem_historyMaximalPieces.1 hix
      have hU' : IsHistoryUpper S (insert i.1 i.2) :=
        ⟨Finset.insert_subset hxS (hU.1.trans (Finset.erase_subset _ _)), fun a ha b hb hab => by
          rcases Finset.mem_insert.1 ha with rfl | haU
          · rw [hmax b hb hab]; exact Finset.mem_insert_self _ _
          · by_cases hbx : b = i.1
            · subst b; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hU.2 a haU b (Finset.mem_erase.2 ⟨hbx, hb⟩) hab)⟩
      refine ⟨⟨insert i.1 i.2, i.1⟩, Finset.mem_sigma.2 ⟨mem_historyUpperSets.2 hU',
        mem_historyMaximalPieces.2 ⟨Finset.mem_insert_self _ _, fun y hy hxy => hmax y (hU'.1 hy) hxy⟩⟩, ?_⟩
      simp only [Finset.erase_insert (fun hxU => Finset.notMem_erase i.1 S (hU.1 hxU))]
    · intro _ _; rfl
  rw [Finset.sum_sigma, Finset.sum_sigma] at hbij
  rw [hbij]
  exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..

theorem historyUpperDensity_eq_deletionPolynomial (weight : α → ℝ) (S : Finset α) (t : ℝ) :
    historyUpperDensity weight S t = historyDeletionPolynomial weight S t := by
  induction S using Finset.strongInductionOn generalizing t
  rename_i S ih
  have hd (u : ℝ) : HasDerivAt (fun v => historyUpperDensity weight S v - historyDeletionPolynomial weight S v) 0 u := by
    have hh := (historyUpperDensity_hasDerivAt weight S u).sub (historyDeletionPolynomial_hasDerivAt weight S u)
    have hsum : (∑ x ∈ historyMaximalPieces S, weight x * historyUpperDensity weight (S.erase x) u) =
        ∑ x ∈ historyMaximalPieces S, weight x * historyDeletionPolynomial weight (S.erase x) u :=
      Finset.sum_congr rfl fun x hx => by rw [ih (S.erase x) (Finset.erase_ssubset (historyMaximalPieces_subset S hx)) u]
    rwa [hsum, sub_self] at hh
  have hh := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  simp only [historyUpperDensity_at_zero, historyDeletionPolynomial_at_zero, sub_self] at hh
  exact sub_eq_zero.1 hh

def historyScaledUpperDensity (weight : α → ℝ) (ρ : ℝ) (S : Finset α) (t : ℝ) : ℝ :=
  historyUpperDensity (fun x => weight x / ρ) S t

theorem historyScaledUpperDensity_eq_components (weight : α → ℝ) (ρ : ℝ) (S : Finset α) (t : ℝ) :
    historyScaledUpperDensity weight ρ S t = ∑ U ∈ historyUpperSets S, historyComponentWeight weight ρ t U :=
  Finset.sum_congr rfl fun _ _ => by unfold historyComponentWeight; rw [Finset.prod_div_distrib, Finset.prod_const, div_pow]; ring

theorem historyScaledUpperDensity_hasDerivAt (weight : α → ℝ) (ρ : ℝ) (S : Finset α) (t : ℝ) :
    HasDerivAt (historyScaledUpperDensity weight ρ S)
      (ρ⁻¹ * ∑ x ∈ historyMaximalPieces S, weight x * historyScaledUpperDensity weight ρ (S.erase x) t) t := by
  unfold historyScaledUpperDensity
  convert historyUpperDensity_hasDerivAt (fun x => weight x / ρ) S t using 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

end PolyAndOrder

section PositivityAndGas

private theorem positive_deletion_recurrence {α β : Type*} [DecidableEq α]
    (F : Finset α → ℝ) (rows : Finset α → α → Finset β) (removed : β → Finset α) (weight : β → ℝ)
    (hempty : F ∅ = 1) (hremove : ∀ S x, x ∈ S → ∀ P ∈ rows S x, x ∈ removed P ∧ removed P ⊆ S)
    (hrec : ∀ S x, x ∈ S → F S = F (S.erase x) + ∑ P ∈ rows S x, weight P * F (S \ removed P))
    (hactivity : ∀ S x, x ∈ S → (∑ P ∈ rows S x, |weight P| * (2 : ℝ) ^ ((removed P).card - 1)) ≤ 1 / 2) :
    ∀ S, (1 / 2 : ℝ) ^ S.card ≤ F S ∧ F S ≤ (3 / 2 : ℝ) ^ S.card := by
  have hcomp : ∀ (T U : Finset α), U ⊆ T → (∀ V ⊆ T, ∀ x ∈ V, F (V.erase x) ≤ 2 * F V) →
      F U ≤ (2 : ℝ) ^ (T.card - U.card) * F T := by
    intro T; induction T using Finset.strongInductionOn
    rename_i T ih
    intro U hUT hstep
    by_cases heq : U = T
    · subst U; simp
    · obtain ⟨x, hxT, hxU⟩ := Finset.not_subset.mp fun hTU => heq (Finset.Subset.antisymm hUT hTU)
      have hue : U ⊆ T.erase x := fun y hy => Finset.mem_erase.mpr ⟨fun h => hxU (h ▸ hy), hUT hy⟩
      have hsmall := ih (T.erase x) (Finset.erase_ssubset hxT) U hue fun V hV => hstep V (hV.trans (Finset.erase_subset _ _))
      have hcard : T.card - U.card = ((T.erase x).card - U.card) + 1 := by
        have := Finset.card_le_card hue; have := Finset.card_erase_of_mem hxT; have := Finset.card_pos.mpr ⟨x, hxT⟩; omega
      exact hsmall.trans ((mul_le_mul_of_nonneg_left (hstep T Finset.Subset.rfl x hxT) (by positivity)).trans_eq (by rw [hcard, pow_succ]; ring))
  have hstep : ∀ S, 0 < F S ∧ ∀ x ∈ S, F (S.erase x) / 2 ≤ F S ∧ F S ≤ 3 / 2 * F (S.erase x) := by
    intro S; induction S using Finset.strongInductionOn
    rename_i S ih
    by_cases he : S = ∅
    · subst S; simp [hempty]
    · have hratio : ∀ x ∈ S, 0 < F (S.erase x) ∧ F (S.erase x) / 2 ≤ F S ∧ F S ≤ 3 / 2 * F (S.erase x) := by
        intro x hx
        have hprev := ih (S.erase x) (Finset.erase_ssubset hx)
        have hterms : ∀ P ∈ rows S x, 0 ≤ F (S \ removed P) ∧ F (S \ removed P) ≤ (2 : ℝ) ^ ((removed P).card - 1) * F (S.erase x) := by
          intro P hP
          obtain ⟨hxP, hPS⟩ := hremove S x hx P hP
          have hsub : S \ removed P ⊆ S.erase x := fun y hy =>
            let ⟨hyS, hyn⟩ := Finset.mem_sdiff.mp hy
            Finset.mem_erase.mpr ⟨fun h => hyn (h ▸ hxP), hyS⟩
          have hc : (S.erase x).card - (S \ removed P).card = (removed P).card - 1 := by
            have := Finset.card_le_card hPS; have := Finset.card_pos.mpr ⟨x, hxP⟩
            rw [Finset.card_erase_of_mem hx, Finset.card_sdiff_of_subset hPS]; omega
          refine ⟨(ih (S \ removed P) (hsub.trans_ssubset (Finset.erase_ssubset hx))).1.le, ?_⟩
          rw [← hc]; exact hcomp (S.erase x) (S \ removed P) hsub fun V hV y hy =>
            by linarith [(ih V (hV.trans_ssubset (Finset.erase_ssubset hx))).2 y hy |>.1]
        have herr : |F S - F (S.erase x)| ≤ F (S.erase x) / 2 := by
          rw [hrec S x hx, add_sub_cancel_left]
          calc |∑ P ∈ rows S x, weight P * F (S \ removed P)|
              ≤ ∑ P ∈ rows S x, |weight P * F (S \ removed P)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ P ∈ rows S x, |weight P| * F (S \ removed P) :=
                Finset.sum_congr rfl fun P hP => by rw [abs_mul, abs_of_nonneg (hterms P hP).1]
            _ ≤ ∑ P ∈ rows S x, |weight P| * ((2 : ℝ) ^ ((removed P).card - 1) * F (S.erase x)) :=
                Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hterms P hP).2 (abs_nonneg _)
            _ = (∑ P ∈ rows S x, |weight P| * (2 : ℝ) ^ ((removed P).card - 1)) * F (S.erase x) := by simp_rw [← mul_assoc]; rw [Finset.sum_mul]
            _ ≤ 1 / 2 * F (S.erase x) := mul_le_mul_of_nonneg_right (hactivity S x hx) hprev.1.le
            _ = F (S.erase x) / 2 := by ring
        exact ⟨hprev.1, by linarith [neg_le_abs (F S - F (S.erase x))], by linarith [le_abs_self (F S - F (S.erase x))]⟩
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      exact ⟨by linarith [(hratio x hx).1, (hratio x hx).2.1], fun y hy => (hratio y hy).2⟩
  intro S; induction S using Finset.induction_on with
  | empty => simp [hempty]
  | @insert x S hx ih =>
    have h := (hstep (insert x S)).2 x (by simp)
    simp only [Finset.erase_insert hx] at h
    rw [Finset.card_insert_of_notMem hx, pow_succ, pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

private def historyGasFamilies {α β : Type*} [DecidableEq α] (P : Finset β) (support : β → Finset α) (S : Finset α) : Finset (Finset β) := by
  classical exact P.powerset.filter fun F => (∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (support p) (support q)) ∧ ∀ p ∈ F, support p ⊆ S

private theorem mem_historyGasFamilies {α β : Type*} [DecidableEq α] {P : Finset β} {support : β → Finset α} {S : Finset α} {F : Finset β} :
    F ∈ historyGasFamilies P support S ↔ F ⊆ P ∧ (∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (support p) (support q)) ∧ ∀ p ∈ F, support p ⊆ S := by
  classical simp [historyGasFamilies]

private def historyGasPartition {α β : Type*} [DecidableEq α] (P : Finset β) (support : β → Finset α) (weight : β → ℝ) (S : Finset α) : ℝ :=
  ∑ F ∈ historyGasFamilies P support S, ∏ p ∈ F, weight p

private def historyGasRows {α β : Type*} [DecidableEq α] (P : Finset β) (support : β → Finset α) (S : Finset α) (x : α) : Finset β :=
  P.filter fun p => x ∈ support p ∧ support p ⊆ S

private theorem historyGasPartition_bounds {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset β) (support : β → Finset α) (weight : β → ℝ) (hne : ∀ p ∈ P, (support p).Nonempty)
    (hactivity : ∀ S x, x ∈ S → (∑ p ∈ historyGasRows P support S x, |weight p| * (2 : ℝ) ^ ((support p).card - 1)) ≤ 1 / 2) :
    ∀ S, (1 / 2 : ℝ) ^ S.card ≤ historyGasPartition P support weight S ∧
      historyGasPartition P support weight S ≤ (3 / 2 : ℝ) ^ S.card := by
  classical
  have hmem {S : Finset α} {F : Finset β} : F ∈ historyGasFamilies P support S ↔
      F ⊆ P ∧ (∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (support p) (support q)) ∧ ∀ p ∈ F, support p ⊆ S := by
    simp only [historyGasFamilies, Finset.mem_filter, Finset.mem_powerset]
  have hempty : historyGasPartition P support weight ∅ = 1 := by
    unfold historyGasPartition
    have hf : historyGasFamilies P support ∅ = {∅} := by
      ext F; rw [Finset.mem_singleton, hmem]
      refine ⟨fun ⟨hFP, _, hs⟩ => Finset.eq_empty_iff_forall_notMem.2 fun p hp =>
        let ⟨x, hx⟩ := hne p (hFP hp); by simpa using hs p hp hx, fun h => by subst F; simp⟩
    rw [hf]; simp
  have hrec (S : Finset α) (x : α) (_ : x ∈ S) : historyGasPartition P support weight S =
      historyGasPartition P support weight (S.erase x) +
        ∑ p ∈ historyGasRows P support S x, weight p * historyGasPartition P support weight (S \ support p) := by
    have her : historyGasFamilies P support (S.erase x) = (historyGasFamilies P support S).filter fun F => ¬ ∃ p ∈ F, x ∈ support p := by
      ext F; rw [hmem, Finset.mem_filter, hmem]
      refine ⟨fun ⟨hFP, hc, hs⟩ => ⟨⟨hFP, hc, fun p hp => (hs p hp).trans (Finset.erase_subset _ _)⟩,
          fun ⟨p, hp, hxp⟩ => (Finset.mem_erase.1 (hs p hp hxp)).1 rfl⟩,
        fun ⟨⟨hFP, hc, hs⟩, hn⟩ => ⟨hFP, hc, fun p hp y hy => Finset.mem_erase.2 ⟨fun h => hn ⟨p, hp, h ▸ hy⟩, hs p hp hy⟩⟩⟩
    have hact : (∑ F ∈ (historyGasFamilies P support S).filter fun F => ∃ p ∈ F, x ∈ support p, ∏ p ∈ F, weight p) =
        ∑ p ∈ historyGasRows P support S x, weight p * historyGasPartition P support weight (S \ support p) := by
      have hins {F : Finset β} {p : β} (hF : F ∈ historyGasFamilies P support (S \ support p)) (hp : p ∈ P) (hps : support p ⊆ S) :
          insert p F ∈ historyGasFamilies P support S := by
        obtain ⟨hFP, hc, hs⟩ := hmem.1 hF
        refine hmem.2 ⟨Finset.insert_subset hp hFP, fun q hq r hr hqr => ?_, fun q hq =>
          (Finset.mem_insert.1 hq).elim (fun h => h ▸ hps) fun h => (hs q h).trans Finset.sdiff_subset⟩
        by_cases hqp : q = p
        · subst q; exact Finset.disjoint_left.2 fun z hz hz' => (Finset.mem_sdiff.1 (hs r (Finset.mem_of_mem_insert_of_ne hr (Ne.symm hqr)) hz')).2 hz
        · by_cases hrp : r = p
          · subst r; exact Finset.disjoint_left.2 fun z hz hz' => (Finset.mem_sdiff.1 (hs q (Finset.mem_of_mem_insert_of_ne hq hqp) hz)).2 hz'
          · exact hc q (Finset.mem_of_mem_insert_of_ne hq hqp) r (Finset.mem_of_mem_insert_of_ne hr hrp) hqr
      have hnmem {F : Finset β} {p : β} (hF : F ∈ historyGasFamilies P support (S \ support p)) (hxp : x ∈ support p) : p ∉ F :=
        fun hp => (Finset.mem_sdiff.1 ((hmem.1 hF).2.2 p hp hxp)).2 hxp
      have hsum : (∑ i ∈ (historyGasRows P support S x).sigma fun p => historyGasFamilies P support (S \ support p),
            weight i.1 * ∏ p ∈ i.2, weight p) =
          ∑ F ∈ (historyGasFamilies P support S).filter fun F => ∃ p ∈ F, x ∈ support p, ∏ p ∈ F, weight p := by
        apply Finset.sum_bij (fun i _ => insert i.1 i.2)
        · intro i hi; obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi; obtain ⟨hiP, hix, hiS⟩ := Finset.mem_filter.1 hip
          exact Finset.mem_filter.2 ⟨hins hiF hiP hiS, i.1, Finset.mem_insert_self _ _, hix⟩
        · intro i hi j hj heq
          obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi; obtain ⟨hjp, hjF⟩ := Finset.mem_sigma.1 hj
          obtain ⟨hiP, hix, hiS⟩ := Finset.mem_filter.1 hip; obtain ⟨_, hjx, _⟩ := Finset.mem_filter.1 hjp
          have hfam := hins hiF hiP hiS
          have hpq : i.1 = j.1 := by
            by_contra hne; exact Finset.disjoint_left.1 ((hmem.1 hfam).2.1 i.1 (Finset.mem_insert_self _ _) j.1 (by rw [heq]; exact Finset.mem_insert_self _ _) hne) hix hjx
          cases i with | mk p F => cases j with | mk q G =>
            dsimp at hpq heq hix hiF hjF; subst q
            have hFG := congrArg (fun T : Finset β => T.erase p) heq
            rw [Finset.erase_insert (hnmem hiF hix), Finset.erase_insert (hnmem hjF hix)] at hFG; subst G; rfl
        · intro F hF
          obtain ⟨hfam, p, hp, hxp⟩ := Finset.mem_filter.1 hF; obtain ⟨hFP, hc, hs⟩ := hmem.1 hfam
          refine ⟨⟨p, F.erase p⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hFP hp, hxp, hs p hp⟩,
            hmem.2 ⟨(Finset.erase_subset _ _).trans hFP, fun q hq r hr => hc q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr),
              fun q hq z hz => Finset.mem_sdiff.2 ⟨hs q (Finset.mem_of_mem_erase hq) hz,
                fun hzp => Finset.disjoint_left.1 (hc q (Finset.mem_of_mem_erase hq) p hp (Finset.mem_erase.1 hq).1) hz hzp⟩⟩⟩, Finset.insert_erase hp⟩
        · intro i hi; obtain ⟨hip, hiF⟩ := Finset.mem_sigma.1 hi
          rw [Finset.prod_insert (hnmem hiF (Finset.mem_filter.1 hip).2.1)]
      rw [← hsum, Finset.sum_sigma]; unfold historyGasPartition
      exact Finset.sum_congr rfl fun _ _ => by dsimp; rw [Finset.mul_sum]
    rw [← hact, historyGasPartition, historyGasPartition, her, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  exact positive_deletion_recurrence (historyGasPartition P support weight) (historyGasRows P support)
    support weight hempty (fun _ _ _ _ hp => (Finset.mem_filter.1 hp).2) hrec hactivity

end PositivityAndGas

section ShapesAndCount

inductive IndependentHistoryExchange {α : Type*} (independent : α → α → Prop) : List α → List α → Prop
  | swap (before after : List α) (x y : α) (hxy : independent x y) :
      IndependentHistoryExchange independent (before ++ x :: y :: after) (before ++ y :: x :: after)

def historyShapeSetoid {α : Type*} (independent : α → α → Prop) : Setoid (List α) where
  r := Relation.EqvGen (IndependentHistoryExchange independent)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h, fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

def HistoryShape {α : Type*} (independent : α → α → Prop) := Quotient (historyShapeSetoid independent)

def historyWordState {α X : Type*} (update : α → X → X) (initial : X) (word : List α) : X :=
  word.foldl (fun state piece => update piece state) initial

instance historyShape_countable {α : Type*} [Countable α] (independent : α → α → Prop) :
    Countable (HistoryShape independent) := by unfold HistoryShape; infer_instance

def affinePatchUpdate {X : Type*} (patch : Set X) (A B : X → ℝ) (state : X → ℝ) : X → ℝ := by
  classical exact fun x => if x ∈ patch then A x * state x + B x else state x

def responseCoordinateUpdate {α E : Type*} [DecidableEq α] (j : α) (response : E → E) (state : α → E) : α → E :=
  Function.update state j (response (state j))

def rawPatchUpdate {α X E : Type*} [DecidableEq α] (j : α) (patch : Set X)
    (A B : X → ℝ) (response : E → E) (state : (X → ℝ) × (α → E)) : (X → ℝ) × (α → E) :=
  (affinePatchUpdate patch A B state.1, responseCoordinateUpdate j response state.2)

theorem rawPatchUpdate_commute {α X E : Type*} [DecidableEq α] {i j : α}
    (P Q : Set X) (A B C D : X → ℝ) (f g : E → E) (hij : i ≠ j) (hPQ : Disjoint P Q)
    (state : (X → ℝ) × (α → E)) :
    rawPatchUpdate j Q C D g (rawPatchUpdate i P A B f state) =
      rawPatchUpdate i P A B f (rawPatchUpdate j Q C D g state) := by
  classical
  unfold rawPatchUpdate
  refine Prod.ext (funext fun x => ?_) ?_
  · by_cases hxP : x ∈ P
    · simp [affinePatchUpdate, hxP, fun hxQ => Set.disjoint_left.1 hPQ hxP hxQ]
    · by_cases hxQ : x ∈ Q <;> simp [affinePatchUpdate, hxP, hxQ]
  · unfold responseCoordinateUpdate
    simp only [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
    exact Function.update_comm hij _ _ state.2

def historyPairProjection {J : Type*} [DecidableEq J] (i j : J) (word : List J) : List J :=
  word.filter fun x => decide (x = i ∨ x = j)

theorem historyShapeRelation_cons {J : Type*} {independent : J → J → Prop} (a : J) {u v : List J}
    (h : Relation.EqvGen (IndependentHistoryExchange independent) u v) :
    Relation.EqvGen (IndependentHistoryExchange independent) (a :: u) (a :: v) := by
  induction h with
  | rel _ _ h => cases h with | swap before after x y hxy => exact .rel _ _ (.swap (a :: before) after x y hxy)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem historyPairProjection_shape_invariant {J : Type*} [DecidableEq J]
    {dependent : J → J → Prop} (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {i j : J} (hij : dependent i j) {u v : List J}
    (h : Relation.EqvGen (IndependentHistoryExchange (fun a b => ¬ dependent a b)) u v) :
    historyPairProjection i j u = historyPairProjection i j v := by
  induction h with
  | rel _ _ h =>
    cases h with
    | swap before after x y hxy =>
      by_cases hx : x = i ∨ x = j
      · have hy : ¬ (y = i ∨ y = j) := fun hy => hxy <| by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> [exact hrefl _; exact hij; exact hsymm hij; exact hrefl _]
        simp [historyPairProjection, List.filter_append, hx, hy]
      · by_cases hy : y = i ∨ y = j <;> simp [historyPairProjection, List.filter_append, hx, hy]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem historyShapeRelation_of_pair_projections {J : Type*} [DecidableEq J]
    {dependent : J → J → Prop} (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {u v : List J} (hproj : ∀ i j, dependent i j → historyPairProjection i j u = historyPairProjection i j v) :
    Relation.EqvGen (IndependentHistoryExchange (fun a b => ¬ dependent a b)) u v := by
  have hfirst {a : J} {w : List J} (ha : a ∈ w) : ∃ before after, w = before ++ a :: after ∧ a ∉ before := by
    induction w with
    | nil => simp at ha
    | cons b w ih =>
      by_cases hba : b = a
      · subst b; exact ⟨[], w, rfl, by simp⟩
      · obtain ⟨before, after, hw, hb⟩ := ih ((List.mem_cons.1 ha).resolve_left (Ne.symm hba))
        exact ⟨b :: before, after, by simp [hw], by simp [hb, Ne.symm hba]⟩
  have hhead {a b : J} {before after : List J} (ha : a ∉ before) (hb : b ∈ before) :
      (historyPairProjection a b (before ++ a :: after)).head? = some b := by
    induction before with
    | nil => simp at hb
    | cons c before ih =>
      have hca : c ≠ a := fun h => ha (List.mem_cons.2 (Or.inl h.symm))
      by_cases hcb : c = b
      · subst c; simp [historyPairProjection]
      · simpa [historyPairProjection, hca, hcb] using ih (fun h => ha (List.mem_cons.2 (Or.inr h))) ((List.mem_cons.1 hb).resolve_left (Ne.symm hcb))
  have hmove {a : J} (before after : List J) (hb : ∀ b ∈ before, ¬ dependent b a) :
      Relation.EqvGen (IndependentHistoryExchange (fun b c => ¬ dependent b c)) (before ++ a :: after) (a :: (before ++ after)) := by
    induction before with
    | nil => exact .refl _
    | cons b before ih =>
      exact .trans _ _ _ (historyShapeRelation_cons b (ih fun c hc => hb c (List.mem_cons_of_mem _ hc)))
        (.rel _ _ (.swap [] (before ++ after) b a (hb b List.mem_cons_self)))
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact .refl _
    | cons b v => have hh := congrArg List.head? (hproj b b (hrefl b)); simp [historyPairProjection] at hh
  | cons a u ih =>
    have hamem : a ∈ v := by
      have hm : a ∈ historyPairProjection a a (a :: u) := by simp [historyPairProjection]
      rw [hproj a a (hrefl a)] at hm; exact (List.mem_filter.1 hm).1
    obtain ⟨before, after, hv, ha⟩ := hfirst hamem
    have hmv := hmove before after fun b hb hba => by
      have hh := congrArg List.head? (hproj a b (hsymm hba))
      rw [hv, hhead ha hb] at hh; exact ha ((by simpa [historyPairProjection] using hh : a = b) ▸ hb)
    have hrest : ∀ i j, dependent i j → historyPairProjection i j u = historyPairProjection i j (before ++ after) := by
      intro i j hij
      have hh := (hproj i j hij).trans (hv ▸ historyPairProjection_shape_invariant hrefl hsymm hij hmv)
      by_cases hai : a = i ∨ a = j <;> simpa [historyPairProjection, hai] using hh
    rw [hv]; exact .trans _ _ _ (historyShapeRelation_cons a (ih hrest)) (.symm _ _ hmv)

def historyShapePairCode {J : Type*} [DecidableEq J] (dependent : J → J → Prop)
    (hrefl : ∀ i, dependent i i) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) :
    HistoryShape (fun a b => ¬ dependent a b) → ({p : J × J // dependent p.1 p.2} → List J) :=
  Quotient.lift (fun word p => historyPairProjection p.val.1 p.val.2 word)
    fun _ _ h => funext fun p => historyPairProjection_shape_invariant hrefl hsymm p.prop h

def historyShapeMultiplicity {J : Type*} [DecidableEq J] (dependent : J → J → Prop) (j : J) :
    HistoryShape (fun a b => ¬ dependent a b) → ℕ :=
  Quotient.lift (List.count j) fun _ _ h => by
    induction h with
    | rel _ _ h => cases h with | swap _ _ _ _ _ => simp [List.count_append, List.count_cons, Nat.add_comm, Nat.add_left_comm]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

abbrev HistoryMultiplicityShape {J : Type*} [DecidableEq J] (dependent : J → J → Prop) (n : J → ℕ) :=
  {g : HistoryShape (fun a b => ¬ dependent a b) // ∀ j, historyShapeMultiplicity dependent j g = n j}

def dependentLabelFinset {J : Type*} [Fintype J] (dependent : J → J → Prop) (j : J) : Finset J := by
  classical exact Finset.univ.filter fun i => dependent j i

theorem historyMultiplicityShape_card_le_degree {J : Type*} [Fintype J] [LinearOrder J]
    (dependent : J → J → Prop) (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) (n : J → ℕ) :
    Finite (HistoryMultiplicityShape dependent n) ∧
      Nat.card (HistoryMultiplicityShape dependent n) ≤ 2 ^ ((Δ - 1) * ∑ j : J, n j) := by
  classical
  let Pair := {p : J × J // p.1 < p.2 ∧ dependent p.1 p.2}
  let _ : Fintype Pair := Fintype.ofFinite _
  have hlen {i j : J} (hij : i ≠ j) (w : List J) : (historyPairProjection i j w).length = w.count i + w.count j := by
    induction w with
    | nil => simp [historyPairProjection]
    | cons a w ih =>
      by_cases hai : a = i
      · subst a; simp [historyPairProjection] at ih; simp [historyPairProjection, hij]; omega
      · by_cases haj : a = j
        · subst a; simp [historyPairProjection] at ih; simp [historyPairProjection, Ne.symm hij]; omega
        · simpa [historyPairProjection, List.count_cons, hai, haj] using ih
  have hout (j : J) (g : HistoryShape (fun a b => ¬ dependent a b)) : g.out.count j = historyShapeMultiplicity dependent j g :=
    congrArg (historyShapeMultiplicity dependent j) (Quotient.out_eq g)
  let code (g : HistoryMultiplicityShape dependent n) : ∀ p : Pair, List.Vector Bool (n p.val.1 + n p.val.2) := fun p =>
    ⟨(historyPairProjection p.val.1 p.val.2 g.val.out).map (fun x => decide (x = p.val.2)), by
      rw [List.length_map, hlen p.prop.1.ne, hout, hout, g.prop p.val.1, g.prop p.val.2]⟩
  have hrec {i j : J} (hij : i ≠ j) (w : List J) :
      ((historyPairProjection i j w).map fun x => decide (x = j)).map (fun b => if b then j else i) = historyPairProjection i j w := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id (historyPairProjection i j w)]
    exact List.map_congr_left fun x hx => (of_decide_eq_true (List.mem_filter.1 hx).2).elim (fun h => by simp [h, hij]) (fun h => by simp [h])
  have hself (j : J) (w : List J) : historyPairProjection j j w = List.replicate (w.count j) j := by
    induction w with
    | nil => simp [historyPairProjection]
    | cons a w ih =>
      by_cases haj : a = j
      · subst a; simpa [historyPairProjection, List.replicate_succ] using congrArg (List.cons j) ih
      · simpa [historyPairProjection, haj] using ih
  have hinj : Function.Injective code := by
    intro g h hcode
    have hproj : ∀ i j, dependent i j → historyPairProjection i j g.val.out = historyPairProjection i j h.val.out := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have he := congrArg Subtype.val (congrFun hcode ⟨⟨i, j⟩, hlt, hij⟩)
        dsimp only [code] at he
        rw [← hrec hlt.ne g.val.out, ← hrec hlt.ne h.val.out, he]
      · rw [hself, hself, hout, hout, g.prop i, h.prop i]
      · have he := congrArg Subtype.val (congrFun hcode ⟨⟨j, i⟩, hgt, hsymm hij⟩)
        dsimp only [code] at he
        have hsym (w : List J) : historyPairProjection i j w = historyPairProjection j i w := by
          unfold historyPairProjection; congr 1; funext x; simp only [or_comm]
        rw [hsym, hsym, ← hrec hgt.ne g.val.out, ← hrec hgt.ne h.val.out, he]
    exact Subtype.ext ((Quotient.out_eq g.val).symm.trans ((Quotient.sound (historyShapeRelation_of_pair_projections hrefl hsymm hproj)).trans (Quotient.out_eq h.val)))
  have hfin : Finite (HistoryMultiplicityShape dependent n) := Finite.of_injective code hinj
  refine ⟨hfin, ?_⟩
  have hcard : Nat.card (HistoryMultiplicityShape dependent n) ≤ ∏ p : Pair, 2 ^ (n p.val.1 + n p.val.2) := by
    have hh := Nat.card_le_card_of_injective code hinj
    rw [Nat.card_eq_fintype_card (α := ∀ p : Pair, List.Vector Bool (n p.val.1 + n p.val.2))] at hh
    simpa only [Fintype.card_pi, card_vector, Fintype.card_bool] using hh
  refine hcard.trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
  let inc (j : J) : Finset Pair := Finset.univ.filter fun p => p.val.1 = j ∨ p.val.2 = j
  have hinc : (∑ p : Pair, (n p.val.1 + n p.val.2)) = ∑ j : J, (inc j).card * n j := by
    have hp (p : Pair) : n p.val.1 + n p.val.2 = ∑ j : J, if p.val.1 = j ∨ p.val.2 = j then n j else 0 := by
      have ht (j : J) : (if p.val.1 = j ∨ p.val.2 = j then n j else 0) =
          (if p.val.1 = j then n j else 0) + (if p.val.2 = j then n j else 0) := by
        by_cases h1 : p.val.1 = j
        · have h2 : p.val.2 ≠ j := fun h => p.prop.1.ne (h1.trans h.symm); simp [h1, h2]
        · by_cases h2 : p.val.2 = j <;> simp [h1, h2]
      simp_rw [ht]; rw [Finset.sum_add_distrib]; simp [eq_comm]
    calc _ = ∑ p : Pair, ∑ j : J, if p.val.1 = j ∨ p.val.2 = j then n j else 0 := Finset.sum_congr rfl fun p _ => hp p
      _ = ∑ j : J, ∑ p : Pair, if p.val.1 = j ∨ p.val.2 = j then n j else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]; simp [inc]
  rw [hinc, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right (n j) ((?_ : (inc j).card ≤ (dependentLabelFinset dependent j).card - 1).trans (Nat.sub_le_sub_right (hlabels j) 1))
  unfold dependentLabelFinset
  rw [← Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrefl j⟩)]
  let other (p : Pair) : J := if p.val.1 = j then p.val.2 else p.val.1
  refine Finset.card_le_card_of_injOn other ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.1 hp).2 with h1 | h2
    · rw [show other p = p.val.2 by simp [other, h1]]
      exact Finset.mem_erase.2 ⟨by rw [← h1]; exact p.prop.1.ne.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 ▸ p.prop.2⟩⟩
    · have h1 : p.val.1 ≠ j := h2 ▸ p.prop.1.ne
      rw [show other p = p.val.1 by simp [other, h1]]
      exact Finset.mem_erase.2 ⟨h1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsymm (h2 ▸ p.prop.2)⟩⟩
  · intro p hp q hq hpq
    have hre (r : Pair) (hr : r ∈ inc j) : r.val = if j < other r then (j, other r) else (other r, j) := by
      rcases r with ⟨⟨a, b⟩, hab, _⟩; rcases (Finset.mem_filter.1 hr).2 with rfl | rfl <;>
        simp [other, hab, hab.ne, not_lt_of_gt]
    exact Subtype.ext (by rw [hre p hp, hre q hq, hpq])

end ShapesAndCount

section WordHeapAndActivity

structure WordHeapPiece {J : Type*} (word : List J) (dependent : J → J → Prop) where
  position : Fin word.length

@[ext] theorem WordHeapPiece.ext {J : Type*} {word : List J} {dependent : J → J → Prop}
    {x y : WordHeapPiece word dependent} (h : x.position = y.position) : x = y := by cases x; cases y; cases h; rfl

instance wordHeapPiece_decidableEq {J : Type*} (word : List J) (dependent : J → J → Prop) :
    DecidableEq (WordHeapPiece word dependent) := Classical.decEq _

instance wordHeapPiece_fintype {J : Type*} (word : List J) (dependent : J → J → Prop) :
    Fintype (WordHeapPiece word dependent) :=
  Fintype.ofEquiv (Fin word.length) ⟨fun i => ⟨i⟩, WordHeapPiece.position, fun _ => rfl, fun _ => rfl⟩

def wordHeapLabel {J : Type*} {word : List J} {dependent : J → J → Prop} (x : WordHeapPiece word dependent) : J :=
  word.get x.position

def wordHeapStep {J : Type*} {word : List J} {dependent : J → J → Prop} (x y : WordHeapPiece word dependent) : Prop :=
  x.position < y.position ∧ dependent (wordHeapLabel x) (wordHeapLabel y)

theorem wordHeap_reachable_position_le {J : Type*} {word : List J} {dependent : J → J → Prop}
    {x y : WordHeapPiece word dependent} (h : Relation.ReflTransGen wordHeapStep x y) : x.position ≤ y.position := by
  induction h with | refl => exact le_rfl | tail _ hstep ih => exact ih.trans hstep.1.le

instance wordHeap_partialOrder {J : Type*} (word : List J) (dependent : J → J → Prop) :
    PartialOrder (WordHeapPiece word dependent) where
  le := Relation.ReflTransGen wordHeapStep
  le_refl _ := .refl
  le_trans _ _ _ := .trans
  le_antisymm _ _ hxy hyx := WordHeapPiece.ext (le_antisymm (wordHeap_reachable_position_le hxy) (wordHeap_reachable_position_le hyx))

theorem wordHeapStep_le {J : Type*} {word : List J} {dependent : J → J → Prop}
    {x y : WordHeapPiece word dependent} (h : wordHeapStep x y) : x ≤ y := .single h

theorem wordHeap_dependent_comparable {J : Type*} {word : List J} {dependent : J → J → Prop}
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {x y : WordHeapPiece word dependent}
    (hdep : dependent (wordHeapLabel x) (wordHeapLabel y)) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy x.position y.position with hxy | heq | hyx
  · exact Or.inl (wordHeapStep_le ⟨hxy, hdep⟩)
  · rw [WordHeapPiece.ext heq]; exact Or.inl le_rfl
  · exact Or.inr (wordHeapStep_le ⟨hyx, hsymm hdep⟩)

theorem wordHeap_maximal_label_injective {J : Type*} {word : List J} {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (S : Finset (WordHeapPiece word dependent)) :
    Set.InjOn wordHeapLabel (historyMaximalPieces S : Set (WordHeapPiece word dependent)) := by
  intro x hx y hy hlab
  obtain ⟨hxS, hxmax⟩ := mem_historyMaximalPieces.1 hx; obtain ⟨hyS, hymax⟩ := mem_historyMaximalPieces.1 hy
  have hdep : dependent (wordHeapLabel x) (wordHeapLabel y) := by rw [hlab]; exact hrefl _
  rcases wordHeap_dependent_comparable hsymm hdep with hxy | hyx
  · exact (hxmax y hyS hxy).symm
  · exact hymax x hxS hyx

theorem wordHeap_maximal_card_le_labels {J : Type*} [Fintype J] [DecidableEq J]
    {word : List J} {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (S : Finset (WordHeapPiece word dependent)) :
    (historyMaximalPieces S).card ≤ Fintype.card J := by
  rw [← Finset.card_image_iff.2 (wordHeap_maximal_label_injective hrefl hsymm S)]
  exact Finset.card_le_card (Finset.subset_univ _)

private theorem finite_connected_closed_spanning_walk {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (r : V) :
    ∃ p : G.Walk r r, p.length = 2 * (Fintype.card V - 1) ∧ ∀ v, v ∈ p.support := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have htree : ∀ n : ℕ, ∀ (W : Type _) [Fintype W], Fintype.card W = n →
      ∀ (T : SimpleGraph W), T.IsTree → ∀ r : W, ∃ p : T.Walk r r, p.length = 2 * (Fintype.card W - 1) ∧ ∀ v, v ∈ p.support := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ hcard T hT r
      by_cases hs : Subsingleton W
      · haveI : Unique W := ⟨⟨r⟩, fun v => Subsingleton.elim v r⟩
        exact ⟨.nil, by simp [Fintype.card_unique], fun v => by simpa using Subsingleton.elim v r⟩
      · haveI : Nontrivial W := not_subsingleton_iff_nontrivial.1 hs
        obtain ⟨a, b, hab, ha, hb⟩ := hT.exists_ne_and_degree_eq_one
        obtain ⟨v, hvr, hdeg⟩ : ∃ v : W, v ≠ r ∧ T.degree v = 1 :=
          if har : a = r then ⟨b, fun hbr => hab (har.trans hbr.symm), hb⟩ else ⟨a, har, ha⟩
        let S : Set W := {v}ᶜ; let T' := T.induce S; let r' : S := ⟨r, by simpa [S] using hvr.symm⟩
        have hcard' : Fintype.card S = Fintype.card W - 1 := by simp only [S, Fintype.card_compl_set, Fintype.card_unique]
        obtain ⟨p', hp'len, hp'all⟩ := ih (Fintype.card S) (hcard ▸ Fintype.card_subtype_lt (x := v) (by simp [S])) S rfl T'
          ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce S⟩ r'
        let f : T' →g T := ⟨Subtype.val, fun h => h⟩; let p : T.Walk r r := p'.map f
        have hpall (x : W) (hxv : x ≠ v) : x ∈ p.support := by
          rw [show p = p'.map f from rfl, SimpleGraph.Walk.support_map]
          exact List.mem_map.2 ⟨⟨x, by simpa [S] using hxv⟩, hp'all _, rfl⟩
        obtain ⟨w, hvw, _⟩ := T.degree_eq_one_iff_existsUnique_adj.1 hdeg
        have hwp := hpall w hvw.ne.symm
        let q := ((p.takeUntil w hwp).append (.cons hvw.symm (.cons hvw .nil))).append (p.dropUntil w hwp)
        have hsplit : (p.takeUntil w hwp).length + (p.dropUntil w hwp).length = p.length := by
          simpa only [SimpleGraph.Walk.length_append] using congrArg SimpleGraph.Walk.length (p.take_spec hwp)
        have h2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff_nontrivial.2 inferInstance
        refine ⟨q, by simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; rw [SimpleGraph.Walk.length_map] at hsplit; omega, fun x => ?_⟩
        by_cases hxv : x = v
        · subst x; simp only [q, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons]
          exact Or.inl (Or.inr (Or.inr (Or.inl trivial)))
        · have hx := hpall x hxv
          rw [← p.take_spec hwp, SimpleGraph.Walk.mem_support_append_iff] at hx
          simp only [q, SimpleGraph.Walk.mem_support_append_iff]; exact hx.elim (fun h => Or.inl (Or.inl h)) Or.inr
  obtain ⟨p, hplen, hpall⟩ := htree (Fintype.card V) V rfl T hT r
  exact ⟨p.mapLe hTG, by simpa only [SimpleGraph.Walk.length_mapLe] using hplen, fun v => by simpa only [SimpleGraph.Walk.support_mapLe_eq_support] using hpall v⟩

theorem history_finite_geom_sum_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, r ^ j) ≤ 1 / (1 - r) :=
  (le_div_iff₀ (sub_pos.2 hr1)).2 <| by rw [geom_sum_mul_neg]; exact sub_le_self _ (pow_nonneg hr N)

theorem wordHeap_density_bounds {J : Type*} [Fintype J] [DecidableEq J]
    (word : List J) (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (weight : WordHeapPiece word dependent → ℝ) (ρ t B : ℝ)
    (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B) (hw : ∀ x, |weight x| ≤ B)
    (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) :
    (1 / 2 : ℝ) ^ Fintype.card J ≤ historyScaledUpperDensity weight ρ Finset.univ t ∧
      historyScaledUpperDensity weight ρ Finset.univ t ≤ (3 / 2 : ℝ) ^ Fintype.card J := by
  classical
  let α := WordHeapPiece word dependent
  let G : SimpleGraph α := ⟨fun a b => a ⋖ b ∨ b ⋖ a, ⟨fun _ _ h => h.symm⟩, ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.ne rfl)⟩⟩
  let _ : G.LocallyFinite := fun _ => Fintype.ofFinite _
  let D := 2 * Δ
  have hcovDep {x y : α} (hcov : x ⋖ y) : dependent (wordHeapLabel x) (wordHeapLabel y) := by
    have hxy : Relation.ReflTransGen wordHeapStep x y := hcov.le
    cases hxy with
    | refl => exact (hcov.ne rfl).elim
    | @tail z y hxz hzy =>
      rcases hcov.eq_or_eq hxz (wordHeapStep_le hzy) with rfl | hzyEq
      · exact hzy.2
      · exact (lt_irrefl _ (hzyEq ▸ hzy.1)).elim
  have hD (x : α) : G.degree x ≤ D := by
    have hsub : G.neighborFinset x = Finset.univ.filter (fun y => x ⋖ y) ∪ Finset.univ.filter (fun y => y ⋖ x) := by
      ext y; simp [SimpleGraph.mem_neighborFinset, G]
    change (G.neighborFinset x).card ≤ 2 * Δ; rw [hsub]
    have hu : (Finset.univ.filter fun y : α => x ⋖ y).card ≤ (dependentLabelFinset dependent (wordHeapLabel x)).card :=
      Finset.card_le_card_of_injOn wordHeapLabel
        (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, hcovDep (Finset.mem_filter.1 hy).2⟩)
        (fun y hy z hz hlab => by
          have hxy := (Finset.mem_filter.1 hy).2; have hxz := (Finset.mem_filter.1 hz).2
          have hdep : dependent (wordHeapLabel y) (wordHeapLabel z) := by rw [hlab]; exact hrefl _
          rcases wordHeap_dependent_comparable hsymm hdep with hyz | hzy
          · exact (hxz.eq_or_eq hxy.le hyz).resolve_left fun h => hxy.ne h.symm
          · exact ((hxy.eq_or_eq hxz.le hzy).resolve_left fun h => hxz.ne h.symm).symm)
    have hl : (Finset.univ.filter fun y : α => y ⋖ x).card ≤ (dependentLabelFinset dependent (wordHeapLabel x)).card :=
      Finset.card_le_card_of_injOn wordHeapLabel
        (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsymm (hcovDep (Finset.mem_filter.1 hy).2)⟩)
        (fun y hy z hz hlab => by
          have hyx := (Finset.mem_filter.1 hy).2; have hzx := (Finset.mem_filter.1 hz).2
          have hdep : dependent (wordHeapLabel y) (wordHeapLabel z) := by rw [hlab]; exact hrefl _
          rcases wordHeap_dependent_comparable hsymm hdep with hyz | hzy
          · exact ((hyx.eq_or_eq hyz hzx.le).resolve_right fun h => hzx.ne h).symm
          · exact (hzx.eq_or_eq hzy hyx.le).resolve_right fun h => hyx.ne h)
    have := Finset.card_union_le (Finset.univ.filter fun y : α => x ⋖ y) (Finset.univ.filter fun y : α => y ⋖ x)
    have := hlabels (wordHeapLabel x); omega
  -- Components & gas partition
  let edge (U : Finset α) (a b : α) : Prop := a ∈ U ∧ b ∈ U ∧ (a ≤ b ∨ b ≤ a)
  let conn (U : Finset α) (a b : α) : Prop := Relation.EqvGen (edge U) a b
  let comp (U : Finset α) (a : α) : Finset α := U.filter (conn U a)
  let isConn (U : Finset α) : Prop := U.Nonempty ∧ ∀ a ∈ U, ∀ b ∈ U, conn U a b
  let polys : Finset (Finset α) := (historyUpperSets (Finset.univ : Finset α)).filter isConn
  let comps (U : Finset α) : Finset (Finset α) := U.image (comp U)
  have hcomp_eq {U : Finset α} {a b : α} (h : conn U a b) : comp U a = comp U b := by
    ext z; simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hz, haz⟩ => ⟨hz, .trans _ _ _ (.symm _ _ h) haz⟩, fun ⟨hz, hbz⟩ => ⟨hz, .trans _ _ _ h hbz⟩⟩
  have hcomp_conn {U : Finset α} {r : α} (hr : r ∈ U) : isConn (comp U r) := by
    have hlift : ∀ {a b : α}, conn U a b → conn U r a → conn (comp U r) a b := by
      intro a b h; induction h with
      | rel a b hab => intro hra; exact .rel _ _ ⟨Finset.mem_filter.2 ⟨hab.1, hra⟩, Finset.mem_filter.2 ⟨hab.2.1, .trans _ _ _ hra (.rel _ _ hab)⟩, hab.2.2⟩
      | refl _ => intro _; exact .refl _
      | symm _ _ hab ih => intro hrb; exact .symm _ _ (ih (.trans _ _ _ hrb (.symm _ _ hab)))
      | trans _ _ _ hab _ ih1 ih2 => intro hra; exact .trans _ _ _ (ih1 hra) (ih2 (.trans _ _ _ hra hab))
    exact ⟨⟨r, Finset.mem_filter.2 ⟨hr, .refl _⟩⟩, fun a ha b hb =>
      hlift (.trans _ _ _ (.symm _ _ (Finset.mem_filter.1 ha).2) (Finset.mem_filter.1 hb).2) (Finset.mem_filter.1 ha).2⟩
  have hcomp_upper {S U : Finset α} (hU : IsHistoryUpper S U) (r : α) : IsHistoryUpper S (comp U r) :=
    ⟨(Finset.filter_subset _ _).trans hU.1, fun a ha b hb hab =>
      let ⟨haU, hra⟩ := Finset.mem_filter.1 ha; let hbU := hU.2 a haU b hb hab
      Finset.mem_filter.2 ⟨hbU, .trans _ _ _ hra (.rel _ _ ⟨haU, hbU, Or.inl hab⟩)⟩⟩
  have hbiU (U : Finset α) : (comps U).biUnion id = U := by
    ext x; rw [Finset.mem_biUnion]
    exact ⟨fun ⟨P, hP, hx⟩ => let ⟨r, _, hr⟩ := Finset.mem_image.1 hP; (Finset.mem_filter.1 (hr ▸ hx)).1,
      fun hx => ⟨comp U x, Finset.mem_image.2 ⟨x, hx, rfl⟩, Finset.mem_filter.2 ⟨hx, .refl _⟩⟩⟩
  have hbiU_upper {F : Finset (Finset α)} (hF : ∀ P ∈ F, IsHistoryUpper Finset.univ P) : IsHistoryUpper Finset.univ (F.biUnion id) :=
    ⟨Finset.subset_univ _, fun x hx y hy hxy => let ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hx; Finset.mem_biUnion.2 ⟨P, hP, (hF P hP).2 x hxP y hy hxy⟩⟩
  have hdis_inc {P Q : Finset α} (hP : IsHistoryUpper Finset.univ P) (hQ : IsHistoryUpper Finset.univ Q) (hdis : Disjoint P Q) :
      IncomparableHistoryParts P Q := fun p hp q hq =>
    ⟨fun hpq => Finset.disjoint_left.1 hdis (hP.2 p hp q (Finset.mem_univ _) hpq) hq,
     fun hqp => Finset.disjoint_left.1 hdis hp (hQ.2 q hq p (Finset.mem_univ _) hqp)⟩
  have hw_biU : ∀ (F : Finset (Finset α)), (∀ P ∈ F, IsHistoryUpper Finset.univ P) →
      (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q) →
      historyComponentWeight weight ρ t (F.biUnion id) = ∏ P ∈ F, historyComponentWeight weight ρ t P := by
    intro F; induction F using Finset.induction_on with
    | empty => intro _ _; simp [historyComponentWeight]
    | @insert P F hPF ih =>
      intro hF hdis
      have hPdis : Disjoint P (F.biUnion id) := Finset.disjoint_left.2 fun x hxP hxF => by
        obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hxF
        exact Finset.disjoint_left.1 (hdis P (Finset.mem_insert_self _ _) Q (Finset.mem_insert_of_mem hQ) (fun h => hPF (h ▸ hQ))) hxP hxQ
      rw [Finset.biUnion_insert, id_eq, historyComponentWeight_union weight ρ t
        (hdis_inc (hF P (Finset.mem_insert_self _ _)) (hbiU_upper fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)) hPdis),
        Finset.prod_insert hPF, ih (fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ))
          (fun Q hQ R hR => hdis Q (Finset.mem_insert_of_mem hQ) R (Finset.mem_insert_of_mem hR))]
  -- Equate scaled upper density with gas partition at R = historyMaximalPieces univ
  have heq_gas : historyScaledUpperDensity weight ρ Finset.univ t =
      historyGasPartition polys historyMaximalPieces (historyComponentWeight weight ρ t) (historyMaximalPieces Finset.univ) := by
    rw [historyScaledUpperDensity_eq_components]; unfold historyGasPartition
    refine Finset.sum_bij (fun U _ => comps U) ?_ ?_ ?_ ?_
    · intro U hU
      have hUu := mem_historyUpperSets.1 hU
      refine mem_historyGasFamilies.2 ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_, fun P hP => ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hP
        exact Finset.mem_filter.2 ⟨mem_historyUpperSets.2 (hcomp_upper hUu r), hcomp_conn hr⟩
      · refine (historyUpper_disjoint_iff (let ⟨r, _, hr⟩ := Finset.mem_image.1 hP; hr ▸ hcomp_upper hUu r)
          (let ⟨r, _, hr⟩ := Finset.mem_image.1 hQ; hr ▸ hcomp_upper hUu r)).1 ?_
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hP; obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hQ
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        rintro ⟨z, hz⟩; obtain ⟨hzp, hzq⟩ := Finset.mem_inter.1 hz
        exact hPQ (hcomp_eq (.trans _ _ _ (Finset.mem_filter.1 hzp).2 (.symm _ _ (Finset.mem_filter.1 hzq).2)))
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hP
        exact historyUpper_maximal_subset (hcomp_upper hUu r)
    · intro U _ V _ hUV; simpa only [hbiU] using congrArg (fun F : Finset (Finset α) => F.biUnion id) hUV
    · intro F hF
      obtain ⟨hFP, hc, _⟩ := mem_historyGasFamilies.1 hF
      have hUp : ∀ P ∈ F, IsHistoryUpper Finset.univ P := fun P hP => mem_historyUpperSets.1 (Finset.mem_filter.1 (hFP hP)).1
      have hDis : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q := fun P hP Q hQ hPQ =>
        (historyUpper_disjoint_iff (hUp P hP) (hUp Q hQ)).2 (hc P hP Q hQ hPQ)
      have hcomp_at {P : Finset α} (hP : P ∈ F) {p : α} (hp : p ∈ P) : comp (F.biUnion id) p = P := by
        have hdis : Disjoint P ((F.erase P).biUnion id) := Finset.disjoint_left.2 fun z hzP hzF => by
          obtain ⟨Q, hQ, hzQ⟩ := Finset.mem_biUnion.1 hzF
          exact Finset.disjoint_left.1 (hDis P hP Q (Finset.mem_of_mem_erase hQ) (Finset.mem_erase.1 hQ).1.symm) hzP hzQ
        have hinc := hdis_inc (hUp P hP) (hbiU_upper fun Q hQ => hUp Q (Finset.mem_of_mem_erase hQ)) hdis
        have hUn : F.biUnion id = P ∪ (F.erase P).biUnion id := by conv_lhs => rw [← Finset.insert_erase hP]; rw [Finset.biUnion_insert, id_eq]
        have hpres {a b : α} (h : conn (P ∪ (F.erase P).biUnion id) a b) : a ∈ P ↔ b ∈ P := by
          induction h with
          | rel a b hab =>
            refine ⟨fun haP => (Finset.mem_union.1 hab.2.1).resolve_right fun hbQ => hab.2.2.elim (hinc a haP b hbQ).1 (hinc a haP b hbQ).2,
              fun hbP => (Finset.mem_union.1 hab.1).resolve_right fun haQ => hab.2.2.elim (hinc b hbP a haQ).2 (hinc b hbP a haQ).1⟩
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        ext z; rw [hUn]; simp only [comp, Finset.mem_filter]
        refine ⟨fun ⟨_, hpz⟩ => (hpres hpz).1 hp, fun hz => ⟨Finset.mem_union_left _ hz, ?_⟩⟩
        exact Relation.EqvGen.mono (fun _ _ hab => ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩) _ _
          ((Finset.mem_filter.1 (hFP hP)).2.2 p hp z hz)
      refine ⟨F.biUnion id, mem_historyUpperSets.2 (hbiU_upper hUp), ?_⟩
      ext P; simp only [comps, Finset.mem_image]
      refine ⟨fun ⟨p, hp, hpe⟩ => let ⟨Q, hQ, hpQ⟩ := Finset.mem_biUnion.1 hp; hpe ▸ (hcomp_at hQ hpQ).symm ▸ hQ,
        fun hP => let ⟨p, hp⟩ := (Finset.mem_filter.1 (hFP hP)).2.1; ⟨p, Finset.mem_biUnion.2 ⟨P, hP, hp⟩, hcomp_at hP hp⟩⟩
    · intro U hU
      have hUu := mem_historyUpperSets.1 hU
      rw [← hbiU U]
      refine (hw_biU (comps U) (fun P hP => let ⟨r, _, hr⟩ := Finset.mem_image.1 hP; hr ▸ hcomp_upper hUu r) ?_).trans (by rw [hbiU])
      intro P hP Q hQ hPQ; obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hP; obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hQ
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨z, hz⟩; exact hPQ (hcomp_eq (.trans _ _ _ (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2 (.symm _ _ (Finset.mem_filter.1 (Finset.mem_inter.1 hz).2).2)))
  -- Connectedness of polymers in cover graph G and walk-count bound
  have hpoly_conn {P : Finset α} (hP : P ∈ polys) : (G.induce (P : Set α)).Connected := by
    obtain ⟨hPu, hPc⟩ := Finset.mem_filter.1 hP; have hUu := mem_historyUpperSets.1 hPu
    obtain ⟨r, hr⟩ := hPc.1; haveI : Nonempty (P : Set α) := ⟨⟨r, hr⟩⟩
    let _ : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
    have hle_reach {a b : α} (ha : a ∈ P) (hab : a ≤ b) : (G.induce (P : Set α)).Reachable ⟨a, ha⟩ ⟨b, hUu.2 a ha b (Finset.mem_univ _) hab⟩ := by
      have hh := le_iff_reflTransGen_covBy.1 hab
      induction hh with
      | refl => exact .refl _
      | @tail c b hac hcb ih =>
        have hac' : a ≤ c := le_iff_reflTransGen_covBy.2 hac
        exact (ih hac').trans (SimpleGraph.Adj.reachable (show G.Adj c b from Or.inl hcb))
    constructor; intro a b
    have hrel := hPc.2 a a.prop b b.prop
    have hreach : ∀ {x y : α}, conn P x y → ∀ (hx : x ∈ P) (hy : y ∈ P), (G.induce (P : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y h; induction h with
      | rel x y hxy =>
        intro hx hy; rcases hxy.2.2 with h1 | h2
        · exact hle_reach hx h1
        · exact (hle_reach hy h2).symm
      | refl _ => intro _ _; exact .refl _
      | symm _ _ _ ih => intro hx hy; exact (ih hy hx).symm
      | trans x y z hxy hyz ih1 ih2 =>
        intro hx hz
        have hmem : ∀ {u v : α}, conn P u v → u = v ∨ (u ∈ P ∧ v ∈ P) := by
          intro u v h; induction h with
          | rel _ _ h => exact Or.inr ⟨h.1, h.2.1⟩
          | refl _ => exact Or.inl rfl
          | symm _ _ _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
          | trans _ _ _ _ _ i1 i2 =>
            rcases i1 with rfl | ⟨hu, hv⟩
            · exact i2
            · rcases i2 with rfl | ⟨_, hw⟩
              · exact Or.inr ⟨hu, hv⟩
              · exact Or.inr ⟨hu, hw⟩
        rcases hmem hxy with rfl | ⟨_, hy⟩
        · exact ih2 hx hz
        · exact (ih1 hx hy).trans (ih2 hy hz)
    exact hreach hrel a.prop b.prop
  have hwalk (n : ℕ) (u v : α) : (G.finsetWalkLength n u v).card ≤ D ^ n := by
    induction n generalizing u with
    | zero =>
      simp only [SimpleGraph.finsetWalkLength]
      split_ifs with h
      · subst h; simp
      · simp
    | succ n ih =>
      rw [SimpleGraph.finsetWalkLength]
      calc _ ≤ ∑ w : G.neighborSet u, ((G.finsetWalkLength n w v).map ⟨fun p => SimpleGraph.Walk.cons w.prop p, fun _ _ h => by cases h; rfl⟩).card := Finset.card_biUnion_le
        _ = ∑ w : G.neighborSet u, (G.finsetWalkLength n w v).card := by simp
        _ ≤ ∑ _w : G.neighborSet u, D ^ n := Finset.sum_le_sum fun _ _ => ih _
        _ = G.degree u * D ^ n := by simp
        _ ≤ D * D ^ n := Nat.mul_le_mul_right _ (hD u)
        _ = D ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
  -- Activity bound
  have hact (R : Finset α) (x : α) (_ : x ∈ R) :
      (∑ P ∈ historyGasRows polys historyMaximalPieces R x, |historyComponentWeight weight ρ t P| * (2 : ℝ) ^ ((historyMaximalPieces P).card - 1)) ≤ 1 / 2 := by
    let A := historyGasRows polys historyMaximalPieces R x
    let ε := t * B / ρ
    have hε : 0 ≤ ε := div_nonneg (mul_nonneg ht hB) hρ.le
    have hsmD : ε ≤ 1 / (2 + 2 * (D : ℝ) ^ 2) := by convert hsmall using 1; dsimp [D]; push_cast; ring
    have h2ε : 2 * (D : ℝ) ^ 2 * ε < 1 := by
      have hs := (le_div_iff₀ (by positivity : 0 < 2 + 2 * (D : ℝ) ^ 2)).1 hsmD
      by_cases he : ε = 0
      · simp [he]
      · have : 0 < ε := lt_of_le_of_ne hε (Ne.symm he); nlinarith
    have hmap : ∀ P ∈ A, P.card - 1 ∈ Finset.range (Fintype.card α) := fun P hP => by
      have := Finset.card_pos.2 ⟨x, historyMaximalPieces_subset P (Finset.mem_filter.1 hP).2.1⟩
      have := Finset.card_le_univ P; exact Finset.mem_range.2 (by omega)
    have hcard_j (j : ℕ) : (A.filter fun P => P.card - 1 = j).card ≤ D ^ (2 * j) := by
      have hex (P : Finset α) (hP : P ∈ A.filter fun P => P.card - 1 = j) :
          ∃ p : G.Walk x x, p.length = 2 * j ∧ p.support.toFinset = P := by
        obtain ⟨hPA, hsize⟩ := Finset.mem_filter.1 hP; obtain ⟨hPp, hxm, _⟩ := Finset.mem_filter.1 hPA
        have hxP := historyMaximalPieces_subset P hxm
        obtain ⟨p, hplen, hpall⟩ := finite_connected_closed_spanning_walk (G.induce (P : Set α)) (hpoly_conn hPp) ⟨x, hxP⟩
        refine ⟨p.map ⟨Subtype.val, fun h => h⟩, ?_, ?_⟩
        · have hc : Fintype.card (P : Set α) = P.card := Fintype.card_ofFinset P fun _ => Iff.rfl
          simpa only [SimpleGraph.Walk.length_map, hc, hsize] using hplen
        · ext y; rw [List.mem_toFinset, SimpleGraph.Walk.support_map, List.mem_map]
          exact ⟨fun ⟨z, _, hzy⟩ => hzy ▸ z.prop, fun hy => ⟨⟨y, hy⟩, hpall _, rfl⟩⟩
      let f : Finset α → G.Walk x x := fun P => if h : P ∈ A.filter (fun P => P.card - 1 = j) then (hex P h).choose else .nil
      have hf (P) (hP : P ∈ A.filter fun P => P.card - 1 = j) : (f P).length = 2 * j ∧ (f P).support.toFinset = P := by
        simp only [f, dite_eq_left hP]; exact (hex P hP).choose_spec
      exact (Finset.card_le_card_of_injOn f (fun P hP => SimpleGraph.mem_finsetWalkLength_iff.2 (hf P hP).1)
        (fun P hP Q hQ hPQ => (hf P hP).2.symm.trans ((congrArg (fun w : G.Walk x x => w.support.toFinset) hPQ).trans (hf Q hQ).2))).trans (hwalk (2 * j) x x)
    calc (∑ P ∈ A, |historyComponentWeight weight ρ t P| * (2 : ℝ) ^ ((historyMaximalPieces P).card - 1))
        = ∑ j ∈ Finset.range (Fintype.card α), ∑ P ∈ A.filter (fun P => P.card - 1 = j),
            |historyComponentWeight weight ρ t P| * (2 : ℝ) ^ ((historyMaximalPieces P).card - 1) :=
          (Finset.sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ j ∈ Finset.range (Fintype.card α), (D : ℝ) ^ (2 * j) * (ε ^ (j + 1) * (2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j _ => by
            have h1 : (∑ P ∈ A.filter (fun P => P.card - 1 = j),
                |historyComponentWeight weight ρ t P| * (2 : ℝ) ^ ((historyMaximalPieces P).card - 1)) ≤
                ((A.filter (fun P => P.card - 1 = j)).card : ℝ) * (ε ^ (j + 1) * (2 : ℝ) ^ j) :=
              (Finset.sum_le_sum fun P hP => by
                obtain ⟨hPA, hsize⟩ := Finset.mem_filter.1 hP
                have hcard : P.card = j + 1 := by have := Finset.card_pos.2 ⟨x, historyMaximalPieces_subset P (Finset.mem_filter.1 hPA).2.1⟩; omega
                simpa only [hcard, hsize] using mul_le_mul (historyComponentWeight_abs_le P hρ ht fun y _ => hw y)
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le_sub_right (Finset.card_le_card (historyMaximalPieces_subset P)) 1))
                  (by positivity) (pow_nonneg hε _)).trans_eq (by simp [ε])
            exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_j j) (by positivity))
      _ = ε * ∑ j ∈ Finset.range (Fintype.card α), (2 * (D : ℝ) ^ 2 * ε) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_mul, pow_succ, mul_pow, mul_pow]; ring
      _ ≤ ε * (1 / (1 - 2 * (D : ℝ) ^ 2 * ε)) := mul_le_mul_of_nonneg_left (history_finite_geom_sum_le (by positivity) h2ε _) hε
      _ ≤ 1 / 2 := by
          have hs := (le_div_iff₀ (by positivity : 0 < 2 + 2 * (D : ℝ) ^ 2)).1 hsmD
          rw [mul_one_div]; exact (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have hne : ∀ P ∈ polys, (historyMaximalPieces P).Nonempty := fun P hP => by
    obtain ⟨x, hx, hmax⟩ := P.exists_maximal (Finset.mem_filter.1 hP).2.1
    exact ⟨x, mem_historyMaximalPieces.2 ⟨hx, fun y hy hxy => le_antisymm (hmax hy hxy) hxy⟩⟩
  have hb := historyGasPartition_bounds polys historyMaximalPieces (historyComponentWeight weight ρ t) hne hact (historyMaximalPieces Finset.univ)
  rw [← heq_gas] at hb
  have hc := wordHeap_maximal_card_le_labels hrefl hsymm (Finset.univ : Finset α)
  exact ⟨(pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hc).trans hb.1,
    hb.2.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hc)⟩

end WordHeapAndActivity
end NearlyMinimax
