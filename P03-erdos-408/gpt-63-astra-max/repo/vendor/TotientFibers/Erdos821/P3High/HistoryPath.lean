module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Erdos821.P3LowRank.LowRank

/-! Real nonnegative alternating path sums controlled by per-operation weighted row bounds. -/

@[expose] public noncomputable section

namespace Erdos821.P3High

section
variable {β : Type*} [Fintype β]

/-- Ghost kernels on `(b i, a i)`, edges on `(a i, b (i+1))`. -/
def pathSumR (n : ℕ) (G : Fin (n + 1) → β → β → ℝ) (E : Fin n → β → β → ℝ)
    (u v : β → ℝ) : ℝ :=
  ∑ b : Fin (n + 1) → β, ∑ a : Fin (n + 1) → β,
    u (b 0) * (∏ i, G i (b i) (a i)) * (∏ i : Fin n, E i (a i.castSucc) (b i.succ)) *
      v (a <| Fin.last n)

def applyR (K : β → β → ℝ) (h : β → ℝ) : β → ℝ := fun s => ∑ t, K s t * h t

/-- The function produced by everything after the first ghost kernel. -/
def tailR : (n : ℕ) → (Fin (n + 1) → β → β → ℝ) → (Fin n → β → β → ℝ) → (β → ℝ) → β → ℝ
  | 0, _, _, v => v
  | n + 1, G, E, v =>
      applyR (E 0) (applyR (G <| Fin.succ 0) <| tailR n (fun i => G i.succ) (fun i => E i.succ) v)

theorem sum_fin_consR {M : Type*} [AddCommMonoid M] (n : ℕ) (f : (Fin (n + 1) → β) → M) :
    ∑ b : Fin (n + 1) → β, f b = ∑ b0 : β, ∑ b' : Fin n → β, f (Fin.cons b0 b') := by
  rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
  rfl

theorem pathSumR_eq : ∀ (n : ℕ) (G : Fin (n + 1) → β → β → ℝ) (E : Fin n → β → β → ℝ)
    (u v : β → ℝ), pathSumR n G E u v = ∑ s, ∑ t, u s * G 0 s t * tailR n G E v t := by
  intro n
  induction n with
  | zero =>
      intro G E u v
      unfold pathSumR
      rw [sum_fin_consR]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_unique, sum_fin_consR]
      apply Finset.sum_congr rfl
      intro t _
      simp [tailR, Fin.last]
  | succ n ih =>
      intro G E u v
      unfold pathSumR
      rw [sum_fin_consR]
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [sum_fin_consR (n := n + 1)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      have hih := ih (fun i => G i.succ) (fun i => E i.succ) (E 0 t) v
      simp only [pathSumR] at hih
      have hc : ∀ i : Fin n, (i.succ.castSucc : Fin (n + 2)) = i.castSucc.succ :=
        fun i => Fin.ext rfl
      have hrw : ∀ (b' a' : Fin (n + 1) → β),
          u ((Fin.cons s b' : Fin (n + 2) → β) 0) *
            (∏ i, G i ((Fin.cons s b' : Fin (n + 2) → β) i)
              ((Fin.cons t a' : Fin (n + 2) → β) i)) *
            (∏ i : Fin (n + 1), E i ((Fin.cons t a' : Fin (n + 2) → β) i.castSucc)
              ((Fin.cons s b' : Fin (n + 2) → β) i.succ)) *
            v ((Fin.cons t a' : Fin (n + 2) → β) <| Fin.last <| n + 1) =
          u s * G 0 s t * (E 0 t (b' 0) * (∏ i, G i.succ (b' i) (a' i)) *
            (∏ i : Fin n, E i.succ (a' i.castSucc) (b' i.succ)) * v (a' <| Fin.last n)) := by
        intro b' a'
        rw [Fin.prod_univ_succ (n := n), Fin.prod_univ_succ (n := n + 1)]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, hc]
        rw [← Fin.succ_last, Fin.cons_succ]
        ring
      simp_rw [hrw, ← Finset.mul_sum]
      rw [hih]
      congr 1
      simp only [tailR, applyR, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      apply Finset.sum_congr rfl
      intro t' _
      ring

variable (w : β → ℝ)

theorem tailR_bound :
    ∀ (n : ℕ) (G : Fin (n + 1) → β → β → ℝ) (E : Fin n → β → β → ℝ)
      (cG : Fin (n + 1) → ℝ) (cE : Fin n → ℝ),
      (∀ i s t, 0 ≤ G i s t) → (∀ i s t, 0 ≤ E i s t) →
      (∀ i, 0 ≤ cG i) → (∀ i, 0 ≤ cE i) →
      (∀ i s, ∑ t, G i s t * w t ≤ cG i * w s) →
      (∀ i s, ∑ t, E i s t * w t ≤ cE i * w s) →
      ∀ v : β → ℝ, (∀ t, 0 ≤ v t) → (∀ t, v t ≤ w t) →
      ∀ t, 0 ≤ tailR n G E v t ∧
        tailR n G E v t ≤ (∏ i : Fin n, cG i.succ) * (∏ i, cE i) * w t := by
  intro n
  induction n with
  | zero =>
      intro G E cG cE _ _ _ _ _ _ v hv0 hvw t
      simpa [tailR] using And.intro (hv0 t) <| hvw t
  | succ n ih =>
      intro G E cG cE hG hE hcG hcE hGr hEr v hv0 hvw
      have IH := ih (fun i => G i.succ) (fun i => E i.succ) (fun i => cG i.succ)
        (fun i => cE i.succ) (fun i => hG i.succ) (fun i => hE i.succ)
        (fun i => hcG i.succ) (fun i => hcE i.succ) (fun i => hGr i.succ)
        (fun i => hEr i.succ) v hv0 hvw
      set T := tailR n (fun i => G i.succ) (fun i => E i.succ) v with hT
      set K : ℝ := (∏ i : Fin n, cG i.succ.succ) * (∏ i : Fin n, cE i.succ) with hK
      have hK0 : 0 ≤ K := mul_nonneg (Finset.prod_nonneg fun i _ => hcG _)
        <| Finset.prod_nonneg fun i _ => hcE _
      have hinner : ∀ t', 0 ≤ applyR (G <| Fin.succ 0) T t' ∧
          applyR (G <| Fin.succ 0) T t' ≤ K * cG (Fin.succ 0) * w t' := by
        intro t'
        constructor
        · exact Finset.sum_nonneg fun t'' _ => mul_nonneg (hG _ _ _) (IH t'').1
        · calc _ = _ := rfl
            _ ≤ K * ∑ t'', G (Fin.succ 0) t' t'' * w t'' :=
              le_of_le_of_eq (Finset.sum_le_sum fun t'' _ => mul_le_mul_of_nonneg_left (IH t'').2 <| hG _ _ _) <| by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ K * cG (Fin.succ 0) * w t' := le_of_le_of_eq (mul_le_mul_of_nonneg_left (hGr _ t') hK0) <| by ring
      intro t
      have hprod : (∏ i : Fin (n + 1), cG i.succ) * (∏ i, cE i) =
          K * cG (Fin.succ 0) * cE 0 := by
        rw [Fin.prod_univ_succ (f := fun i : Fin <| n + 1 => cG i.succ),
          Fin.prod_univ_succ (f := cE)]
        simp only [hK]
        ring
      constructor
      · exact Finset.sum_nonneg fun t' _ => mul_nonneg (hE _ _ _) (hinner t').1
      · change ∑ t', E 0 t t' * applyR (G <| Fin.succ 0) T t' ≤ _
        rw [hprod]
        exact le_trans
          (le_of_le_of_eq
            (Finset.sum_le_sum fun t' _ => mul_le_mul_of_nonneg_left (hinner t').2 <| hE _ _ _)
            <| by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring)
          <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (hEr 0 t) <| mul_nonneg hK0 <| hcG _) <| by ring

/-- The path sum is at most the product of the row constants times the weighted start mass. -/
theorem pathSumR_le (n : ℕ)
    (G : Fin (n + 1) → β → β → ℝ) (E : Fin n → β → β → ℝ)
    (cG : Fin (n + 1) → ℝ) (cE : Fin n → ℝ)
    (hG : ∀ i s t, 0 ≤ G i s t) (hE : ∀ i s t, 0 ≤ E i s t)
    (hcG : ∀ i, 0 ≤ cG i) (hcE : ∀ i, 0 ≤ cE i)
    (hGr : ∀ i s, ∑ t, G i s t * w t ≤ cG i * w s)
    (hEr : ∀ i s, ∑ t, E i s t * w t ≤ cE i * w s)
    (u v : β → ℝ) (hu : ∀ s, 0 ≤ u s) (hv0 : ∀ t, 0 ≤ v t) (hvw : ∀ t, v t ≤ w t) :
    pathSumR n G E u v ≤ (∏ i, cG i) * (∏ i, cE i) * ∑ s, u s * w s := by
  rw [pathSumR_eq]
  have hT := tailR_bound w n G E cG cE hG hE hcG hcE hGr hEr v hv0 hvw
  set K : ℝ := (∏ i : Fin n, cG i.succ) * (∏ i, cE i) with hK
  have hK0 : 0 ≤ K := mul_nonneg (Finset.prod_nonneg fun i _ => hcG _)
    <| Finset.prod_nonneg fun i _ => hcE _
  rw [show (∏ i, cG i) * (∏ i, cE i) = cG 0 * K by
    rw [Fin.prod_univ_succ (f := cG)]
    simp only [hK]
    ring, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  exact le_trans
    (le_of_le_of_eq
      (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hT t).2
          <| mul_nonneg (hu s) <| hG _ _ _)
      <| by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (hGr 0 s) <| mul_nonneg (hu s) hK0) <| by ring

end

/-! Absolute truncated history sums with real local multipliers are finite real path sums. -/

open Erdos821.Blueprint.Graph hiding permuteActive
open Erdos821.S2Core Erdos821.P3Lowrank
attribute [local instance] Classical.propDecidable
attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Absolute ghost kernel with a real multiplier on each local choice. -/
def ghostK (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin <| n + 1)
    (φ : (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℝ)
    (s t : P.MemoryState <| J + F.ell) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * φ s t c
      else 0
  else 0

section
variable (A : Model F P J m) (n : ℕ)

/-- Absolute edge kernel with a real multiplier on each local choice. -/
def edgeK (rho theta : ℝ) (i : Fin n)
    (φ : (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℝ)
    (s t : P.MemoryState <| J + F.ell) : ℝ :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A .all i s t c then
      ‖edgeChoiceCoefficient A n rho theta i s t c‖ * φ s t c else 0

def localFactorR (Φ0 : P.MemoryState (J + F.ell) → ℝ)
    (φG : Fin (n + 1) → (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℝ)
    (φE : Fin n → (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℝ)
    (H : MemoryHistory A n) : ℝ :=
  Φ0 (H.before 0) * (∏ i, φG i (H.before i) (H.after i) (H.ghost i)) *
    ∏ i, φE i (H.after i.castSucc) (H.before i.succ) (H.edge i)

end

theorem norm_weight_eq {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n) (rho theta : ℝ) :
    ‖H.Weight rho theta‖ = |P.memoryMass F J n <| H.before 0| *
      (∏ i, |ghostChoiceWeight F n rho i <| H.ghost i|) *
      ∏ i, (edgeSymmetryFactor P (J + F.ell) *
        ‖edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ)
          <| H.edge i‖) := by
  simp only [S2Core.MemoryHistory.Weight, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| edgeSymmetryFactor_nonneg P <| J + F.ell]

section
variable (A : Model F P J m)

/-- Exact absolute choice expansion for one fixed state path. -/
theorem abs_choice_sum (n : ℕ) (rho theta : ℝ)
    (Φ0 : P.MemoryState (J + F.ell) → ℝ)
    (φG : Fin (n + 1) → (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℝ)
    (φE : Fin n → (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℝ)
    (bf af : Fin (n + 1) → P.MemoryState (J + F.ell)) :
    ∑ c1 : (i : Fin <| n + 1) → GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        (if (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid then
          ‖(⟨bf, af, c1, c2⟩ : MemoryHistory A n).Weight rho theta‖ *
            localFactorR A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
      (if ∀ g, (bf 0).2.2 g = 0 then |P.memoryMass F J n <| bf 0| * Φ0 (bf 0) else 0) *
        (∏ i, ghostK F J n rho i (φG i) (bf i) (af i)) *
        (∏ i : Fin n, edgeK A n rho theta i (φE i) (af i.castSucc) (bf i.succ)) *
        (if ∀ g, (af <| Fin.last n).2.2 g = 0 then (1 : ℝ) else 0) := by
  set X0 : ℝ := if ∀ g, (bf 0).2.2 g = 0 then |P.memoryMass F J n <| bf 0| * Φ0 (bf 0) else 0
    with hX0
  set Y0 : ℝ := if ∀ g, (af <| Fin.last n).2.2 g = 0 then (1 : ℝ) else 0 with hY0
  let gT : (i : Fin <| n + 1) → GhostChoice (bf i) (af i) → ℝ := fun i c =>
    if (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧ ghostChoiceValid c then
      |ghostChoiceWeight F n rho i c| * φG i (bf i) (af i) c else 0
  let eT : (i : Fin n) → EdgeChoice A (af i.castSucc) → ℝ := fun i c =>
    if edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c then
      edgeSymmetryFactor P (J + F.ell) *
        ‖edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) c‖ *
          φE i (af i.castSucc) (bf i.succ) c else 0
  have hpt : ∀ (c1 : (i : Fin <| n + 1) → GhostChoice (bf i) (af i))
      (c2 : (i : Fin n) → EdgeChoice A (af i.castSucc)),
      (if (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid then
          ‖(⟨bf, af, c1, c2⟩ : MemoryHistory A n).Weight rho theta‖ *
            localFactorR A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
        X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 := by
    intro c1 c2
    by_cases h0 : ∀ g, (bf 0).2.2 g = 0
    · by_cases hn : ∀ g, (af <| Fin.last n).2.2 g = 0
      · by_cases hg : ∀ i, (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧
            ghostChoiceValid (c1 i)
        · by_cases he : ∀ i, edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) <| c2 i
          · have hV : (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := ⟨h0, hn, hg, he⟩
            rw [ite_eq_left hV, hX0, hY0, ite_eq_left h0, ite_eq_left hn]
            have hgT : ∀ i, gT i (c1 i) =
                |ghostChoiceWeight F n rho i <| c1 i| * φG i (bf i) (af i) (c1 i) :=
              fun i => ite_eq_left <| hg i
            have heT : ∀ i, eT i (c2 i) = edgeSymmetryFactor P (J + F.ell) *
                ‖edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) <| c2 i‖ *
                  φE i (af i.castSucc) (bf i.succ) (c2 i) :=
              fun i => ite_eq_left <| he i
            rw [norm_weight_eq]
            simp only [hgT, heT, localFactorR, Finset.prod_mul_distrib]
            ring
          · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => he hV.2.2.2
            obtain ⟨i, hi⟩ := not_forall.mp he
            rw [ite_eq_right hV, Finset.prod_eq_zero (Finset.mem_univ i) <| ite_eq_right hi]
            ring
        · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => hg hV.2.2.1
          obtain ⟨i, hi⟩ := not_forall.mp hg
          rw [ite_eq_right hV, Finset.prod_eq_zero (Finset.mem_univ i) <| ite_eq_right hi]
          ring
      · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => hn hV.2.1
        rw [ite_eq_right hV, hY0, ite_eq_right hn]
        ring
    · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => h0 hV.1
      rw [ite_eq_right hV, hX0, ite_eq_right h0]
      ring
  have hG : ∀ i, ∑ c, gT i c = ghostK F J n rho i (φG i) (bf i) (af i) := by
    intro i
    unfold ghostK
    by_cases hag : (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1
    · rw [ite_eq_left hag]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : ghostChoiceValid c
      · rw [ite_eq_left hc]
        exact ite_eq_left ⟨hag.1, hag.2, hc⟩
      · rw [ite_eq_right hc]
        exact ite_eq_right fun h => hc h.2.2
    · rw [ite_eq_right hag]
      apply Finset.sum_eq_zero
      intro c _
      exact ite_eq_right fun h => hag ⟨h.1, h.2.1⟩
  have hE : ∀ i, ∑ c, eT i c = edgeK A n rho theta i (φE i) (af i.castSucc) (bf i.succ) := by
    intro i
    unfold edgeK
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c
    · rw [ite_eq_left hc]
      simp only [eT, ite_eq_left hc]
      ring
    · rw [ite_eq_right hc]
      simp only [eT, ite_eq_right hc, mul_zero]
  have hsplit : ∀ c1 : (i : Fin <| n + 1) → GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 =
      X0 * (∏ i, gT i (c1 i)) * Y0 * ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        ∏ i, eT i (c2 i) := by
    intro c1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c2 _
    ring
  simp only [hpt, hsplit]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Fintype.prod_sum gT,
    ← Fintype.prod_sum eT]
  simp only [hG, hE]
  ring

theorem tsum_truncR (n B : ℕ) (f : MemoryHistory A n → ℝ)
    (hf : ∀ H, ¬ H.Truncated B → f H = 0) :
    ∑' H, f H = ∑ d : BoundedHistoryData A n B, f (mkH d) := by
  have hs : Function.support f ⊆ {H : MemoryHistory A n | H.Truncated B} := by
    intro H hH
    by_contra h
    exact hH <| hf H h
  rw [← tsum_subtype_eq_of_support_subset hs, ← truncEquiv A n B |>.tsum_eq, tsum_fintype]
  rfl

/-- The bounded history sum is the real path sum of the multiplied absolute kernels. -/
theorem history_sum_eq (n B : ℕ) (rho theta : ℝ)
    (Φ0 : P.MemoryState (J + F.ell) → ℝ)
    (φG : Fin (n + 1) → (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℝ)
    (φE : Fin n → (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℝ) :
    (∑ d : BoundedHistoryData A n B,
      (if mkH d |>.Valid then ‖mkH d |>.Weight rho theta‖ * localFactorR A n Φ0 φG φE (mkH d)
        else 0)) =
      pathSumR n (fun i (s t : BoundedMemoryState P (J + F.ell) B) =>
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
  exact abs_choice_sum A n rho theta Φ0 φG φE (fun i => b i |>.val) fun i => a i |>.val

end

theorem ghostK_nonneg (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin <| n + 1)
    (φ : (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℝ)
    (hφ : ∀ s t c, 0 ≤ φ s t c) (s t : P.MemoryState <| J + F.ell) :
    0 ≤ ghostK F J n rho i φ s t := by
  unfold ghostK
  split_ifs
  · exact Finset.sum_nonneg fun c _ => by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) <| hφ s t c
      · exact le_rfl
  · exact le_rfl

theorem edgeK_nonneg (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (φ : (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℝ)
    (hφ : ∀ s t c, 0 ≤ φ s t c) (s t : P.MemoryState <| J + F.ell) :
    0 ≤ edgeK A n rho theta i φ s t := by
  unfold edgeK
  apply mul_nonneg <| edgeSymmetryFactor_nonneg P <| J + F.ell
  exact Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact mul_nonneg (norm_nonneg _) <| hφ s t c
    · exact le_rfl

end Erdos821.P3High
