module

public import Erdos821.S2.HighRankTask
public import Erdos821.P3LowRank.LowRank
public import Erdos821.P3High.PathSum

/-! Absolute truncated history sums with real local multipliers are finite real path sums. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding permuteActive

open Erdos821.S2Core Erdos821.P3Lowrank

attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Absolute ghost kernel with a real multiplier on each local choice. -/
def ghostK (F : FixedData) (J n) (rho) (i)
    (φ : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ)
    (s t)  :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * φ s t c
      else 0
  else 0

section
variable (A : Model F P J m) (n : ℕ)

/-- Absolute edge kernel with a real multiplier on each local choice. -/
def edgeK (rho theta) (i)
    (φ : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ)
    (s t)  :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A .all i s t c then
      ‖edgeChoiceCoefficient A n rho theta i s t c‖ * φ s t c else 0

def localFactorR
    (Φ0 : P.MemoryState (J + F.ell) → ℝ)
    (φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ)
    (φE : Fin n → (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ)
    (H : MemoryHistory A n)  :=
  Φ0 (H.before 0) * (∏ i, φG i (H.before i) (H.after i) (H.ghost i)) *
    ∏ i, φE i (H.after i.castSucc) (H.before i.succ) (H.edge i)

end

theorem norm_weight_eq {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n) (rho theta : ℝ) :
    ‖H.Weight rho theta‖ = |P.memoryMass F J n (H.before 0)| *
      (∏ i, |ghostChoiceWeight F n rho i (H.ghost i)|) *
      ∏ i, edgeSymmetryFactor P (J + F.ell) *
        ‖edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ)
          (H.edge i)‖ := by
  simp only [S2Core.MemoryHistory.Weight, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell))]

variable (A : Model F P J m) (n : ℕ)

/-- Exact absolute choice expansion for one fixed state path. -/
theorem abs_choice_sum (rho theta)
    (Φ0)
    (φG)
    (φE)
    (bf af) :
    ∑ c1 : (i : Fin (n + 1)) → GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        (if (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid then
          ‖(⟨bf, af, c1, c2⟩ : MemoryHistory A n).Weight rho theta‖ *
            localFactorR A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
      (if ∀ g, (bf 0).2.2 g = 0 then |P.memoryMass F J n (bf 0)| * Φ0 (bf 0) else 0) *
        (∏ i, ghostK F J n rho i (φG i) (bf i) (af i)) *
        (∏ i : Fin n, edgeK A n rho theta i (φE i) (af i.castSucc) (bf i.succ)) *
        if ∀ g, (af (Fin.last n)).2.2 g = 0 then 1 else 0 := by
  set X0 : ℝ := if ∀ g, (bf 0).2.2 g = 0 then |P.memoryMass F J n (bf 0)| * Φ0 (bf 0) else 0
    with hX0
  set Y0 : ℝ := if ∀ g, (af _).2.2 g = 0 then 1 else 0 with hY0
  let gT : (i : Fin (n + 1)) → GhostChoice (bf i) (af i) → ℝ := fun i c =>
    if (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧ ghostChoiceValid c then
      |ghostChoiceWeight F n rho i c| * φG i _ _ c else 0
  let eT : (i : Fin n) → EdgeChoice A (af i.castSucc) → ℝ := fun i c =>
    if edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c then
      edgeSymmetryFactor P (J + F.ell) *
        ‖edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) c‖ *
          φE i _ (bf i.succ) c else 0
  have hsplit : ∀ c1 : (i : Fin (n + 1)) → GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 =
      X0 * (∏ i, gT i (c1 i)) * Y0 * ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        ∏ i, eT i (c2 i) := by
    intro c1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c2 _
    ring
  simp only [show ∀ (c1 : (i : Fin (n + 1)) → GhostChoice (bf i) (af i)) (c2 : (i : Fin n) → EdgeChoice A (af i.castSucc)), (if (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid then ‖(⟨bf, af, c1, c2⟩ : MemoryHistory A n).Weight rho theta‖ * localFactorR A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) = X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 by
      intro c1 c2
      by_cases h0 : ∀ g, (bf 0).2.2 g = 0
      · by_cases hn : ∀ g, (af (Fin.last n)).2.2 g = 0
        · by_cases hg : ∀ i, (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧
              ghostChoiceValid (c1 i)
          · by_cases he : ∀ i, edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) (c2 i)
            · rw [ite_eq_left ⟨h0, hn, hg, he⟩, hX0, hY0, ite_eq_left h0, ite_eq_left hn, norm_weight_eq]
              simp only [show ∀ i, gT i (c1 i) = |ghostChoiceWeight F n rho i (c1 i)| * φG i _ _ (c1 i) by grind, show ∀ i, eT i _ = edgeSymmetryFactor P (J + F.ell) * ‖edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) (c2 i)‖ * φE i _ (bf i.succ) _ from fun i => ite_eq_left (he i), localFactorR, Finset.prod_mul_distrib]
              ring
            · obtain ⟨i, hi⟩ := not_forall.mp he
              rw [ite_eq_right (fun hV => he hV.2.2.2), Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
              ring
          · obtain ⟨i, hi⟩ := not_forall.mp hg
            rw [ite_eq_right (fun hV => hg hV.2.2.1), Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
            ring
        · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => hn hV.2.1
          grind
      · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => h0 hV.1
        grind, hsplit]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Fintype.prod_sum gT,
    ← Fintype.prod_sum eT]
  simp only [show ∀ i, ∑ c, gT i c = ghostK F J n rho i (φG i) (bf i) (af i) by
      intro i
      unfold ghostK
      by_cases hag : (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1
      · grind
      · rw [ite_eq_right hag]
        apply Finset.sum_eq_zero
        grind, show ∀ i, ∑ c, eT i c = edgeK A n rho theta i (φE i) (af i.castSucc) (bf i.succ) by
      intro i
      unfold edgeK
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c
      · grind
      grind]
  ring

variable (B : ℕ)

theorem tsum_truncR (f : MemoryHistory A n → ℝ)
    (hf : ∀ H, ¬ H.Truncated B → f H = 0) :
    ∑' H, f H = ∑ d : BoundedHistoryData A n B, f (mkH d) := by
  rw [← tsum_subtype_eq_of_support_subset (show Function.support f ⊆ {H : MemoryHistory A n | H.Truncated B} by
      intro H hH
      by_contra h
      exact hH (hf H h)), ← (truncEquiv A n B).tsum_eq, tsum_fintype]
  rfl

/-- The bounded history sum is the real path sum of the multiplied absolute kernels. -/
theorem history_sum_eq (rho theta)
    (Φ0)
    (φG)
    (φE) :
    ∑ d : BoundedHistoryData A n B,
      (if (mkH d).Valid then ‖(mkH d).Weight rho theta‖ * localFactorR A n Φ0 φG φE (mkH d)
        else 0) =
      pathSumR n (fun i (s t) =>
          ghostK F J n rho i (φG i) s.val t.val)
        (fun i (s t : BoundedMemoryState P (J + F.ell) B) =>
          edgeK A n rho theta i (φE i) s.val t.val)
        (fun s => if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0)
        (fun s => if ∀ g, s.val.2.2 g = 0 then 1 else 0) := by
  unfold pathSumR
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  exact abs_choice_sum A n rho theta Φ0 φG φE _ _
