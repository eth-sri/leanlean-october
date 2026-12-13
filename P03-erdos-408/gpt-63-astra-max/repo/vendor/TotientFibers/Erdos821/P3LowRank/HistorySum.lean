module

public import Mathlib.Analysis.Complex.Basic
public import Erdos821.P3Tail.MemoryTail

/-! Finite alternating kernel chains: path sums and weighted operator-norm composition. -/

@[expose] public noncomputable section

namespace Erdos821.P3Lowrank

section
variable {β : Type*} [Fintype β]

/-- Weighted `ℓ²` norm on a finite type. -/
def wnorm (mass : β → ℝ) (h : β → ℂ) : ℝ := Real.sqrt <| ∑ s, mass s * ‖h s‖ ^ 2

/-- Kernel application; the kernel already contains the target integration. -/
def applyK (K : β → β → ℂ) (h : β → ℂ) : β → ℂ := fun s => ∑ t, K s t * h t

section
variable (mass : β → ℝ)

/-- Bilinear operator-norm bound on the whole finite type. -/
def FinNormBound (K : β → β → ℂ) (C : ℝ) : Prop :=
  ∀ f g : β → ℂ, ‖∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
    C * wnorm mass f * wnorm mass g

theorem wnorm_nonneg (h : β → ℂ) : 0 ≤ wnorm mass h := Real.sqrt_nonneg _

variable (hm : ∀ s, 0 ≤ mass s)
include hm

theorem wnorm_sq (h : β → ℂ) :
    wnorm mass h ^ 2 = ∑ s, mass s * ‖h s‖ ^ 2 := by
  unfold wnorm
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hm s) <| sq_nonneg _

theorem applyK_bound (K : β → β → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hK : FinNormBound mass K C) (h : β → ℂ) :
    wnorm mass (applyK K h) ≤ C * wnorm mass h := by
  set x := applyK K h with hx
  have heq : ((∑ s, mass s * ‖x s‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, (mass a : ℂ) * star (x a) * K a b * h b := by
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    have hxa : x a = ∑ b, K a b * h b := rfl
    calc _ = (mass a : ℂ) * star (x a) * x a := by
          rw [mul_assoc, Complex.star_def, Complex.conj_mul']
      _ = _ := by
          rw [hxa, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
  have hle : wnorm mass x ^ 2 ≤ C * wnorm mass x * wnorm mass h := by
    rw [wnorm_sq mass hm x]
    calc _ = ‖((∑ s, mass s * ‖x s‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg <| Finset.sum_nonneg fun s _ => mul_nonneg (hm s) <| sq_nonneg _]
      _ = _ := by rw [heq]
      _ ≤ _ := hK x h
  have hw := wnorm_nonneg mass x
  have hh := wnorm_nonneg mass h
  rcases hw.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_left (by
        nlinarith) hpos

end

/-- Sum over alternating state paths: ghost kernels on `(b i, a i)`, edges on `(a i, b (i+1))`. -/
def pathSum (n : ℕ) (G : Fin (n + 1) → β → β → ℂ) (E : Fin n → β → β → ℂ) (u v : β → ℂ) : ℂ :=
  ∑ b : Fin (n + 1) → β, ∑ a : Fin (n + 1) → β,
    u (b 0) * (∏ i, G i (b i) (a i)) * (∏ i : Fin n, E i (a i.castSucc) (b i.succ)) *
      v (a <| Fin.last n)

/-- The vector produced by everything after the first ghost kernel. -/
def tailVec : (n : ℕ) → (Fin (n + 1) → β → β → ℂ) → (Fin n → β → β → ℂ) → (β → ℂ) → β → ℂ
  | 0, _, _, v => v
  | n + 1, G, E, v =>
      applyK (E 0) (applyK (G <| Fin.succ 0) <| tailVec n (fun i => G i.succ) (fun i => E i.succ) v)

theorem sum_fin_cons {M : Type*} [AddCommMonoid M] (n : ℕ) (f : (Fin (n + 1) → β) → M) :
    ∑ b : Fin (n + 1) → β, f b = ∑ b0 : β, ∑ b' : Fin n → β, f (Fin.cons b0 b') := by
  rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
  rfl

theorem pathSum_eq : ∀ (n : ℕ) (G : Fin (n + 1) → β → β → ℂ) (E : Fin n → β → β → ℂ)
    (u v : β → ℂ), pathSum n G E u v = ∑ s, ∑ t, u s * G 0 s t * tailVec n G E v t := by
  intro n
  induction n with
  | zero =>
      intro G E u v
      unfold pathSum
      rw [sum_fin_cons]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_unique, sum_fin_cons]
      apply Finset.sum_congr rfl
      intro t _
      simp [tailVec, Fin.last]
  | succ n ih =>
      intro G E u v
      unfold pathSum
      rw [sum_fin_cons]
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [sum_fin_cons (n := n + 1)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      have hih := ih (fun i => G i.succ) (fun i => E i.succ) (E 0 t) v
      simp only [pathSum] at hih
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
      simp only [tailVec, applyK, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      apply Finset.sum_congr rfl
      intro t' _
      ring

variable (mass : β → ℝ) (hm : ∀ s, 0 ≤ mass s) (CG : ℝ) (hCG : 0 ≤ CG)
include hm hCG

theorem tailVec_bound :
    ∀ (n : ℕ) (G : Fin (n + 1) → β → β → ℂ) (E : Fin n → β → β → ℂ) (c : Fin n → ℝ),
      (∀ i, 0 ≤ c i) → (∀ i, FinNormBound mass (G i) CG) →
      (∀ i, FinNormBound mass (E i) <| c i) → ∀ v : β → ℂ,
      wnorm mass (tailVec n G E v) ≤ CG ^ n * (∏ i, c i) * wnorm mass v := by
  intro n
  induction n with
  | zero =>
      simp [tailVec]
  | succ n ih =>
      intro G E c hc hG hE v
      have h1 := ih (fun i => G i.succ) (fun i => E i.succ) (fun i => c i.succ)
        (fun i => hc i.succ) (fun i => hG i.succ) (fun i => hE i.succ) v
      set w := tailVec n (fun i => G i.succ) (fun i => E i.succ) v
      have h2 := applyK_bound mass hm (G <| Fin.succ 0) CG hCG (hG _) w
      have h3 := applyK_bound mass hm (E 0) (c 0) (hc 0) (hE 0) <| applyK (G <| Fin.succ 0) w
      change wnorm mass (applyK (E 0) <| applyK (G <| Fin.succ 0) w) ≤ _
      rw [Fin.prod_univ_succ]
      exact le_trans (le_trans h3 <| mul_le_mul_of_nonneg_left h2 <| hc 0) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCG) <| hc 0) <| by ring

theorem pathSum_bound
    (n : ℕ) (G : Fin (n + 1) → β → β → ℂ) (E : Fin n → β → β → ℂ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hG : ∀ i, FinNormBound mass (G i) CG)
    (hE : ∀ i, FinNormBound mass (E i) <| c i) (f v : β → ℂ) :
    ‖pathSum n G E (fun s => (mass s : ℂ) * star (f s)) v‖ ≤
      CG ^ (n + 1) * (∏ i, c i) * wnorm mass f * wnorm mass v := by
  rw [pathSum_eq]
  have h1 := hG 0 f <| tailVec n G E v
  have h2 := tailVec_bound mass hm CG hCG n G E c hc hG hE v
  exact le_trans h1 <| le_of_le_of_eq (mul_le_mul_of_nonneg_left h2 <| mul_nonneg hCG <| wnorm_nonneg mass f) <| by ring

end

/-! Truncated valid histories with local multipliers form an exact finite kernel chain.

Fixing the bounded state path, the local ghost and edge choices factor into the literal
memory kernels with the inserted multipliers; the state paths then form a path sum on the
finite bounded state type, which the finite operator-norm composition controls. -/

open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- The finite bounded state type. -/
abbrev bmsFintype (P : PrimeGroups) (M B : ℕ) : Fintype <| BoundedMemoryState P M B :=
  @Fintype.ofFinite _ <| bounded_memoryState_finite P M B

abbrev ghostChoiceFintype {M : ℕ} (s t : P.MemoryState M) : Fintype <| GhostChoice s t :=
  inferInstance

abbrev edgeChoiceFintype (A : Model F P J m) (s : P.MemoryState <| J + F.ell) :
    Fintype <| EdgeChoice A s :=
  inferInstance

attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype

section
variable {A : Model F P J m} {n B : ℕ} (d : BoundedHistoryData A n B)

/-- The history determined by bounded states and local choices. -/
def mkH : MemoryHistory A n :=
  ⟨fun i => d.1 i |>.val, fun i => d.2.1 i |>.val, d.2.2.1, d.2.2.2⟩

theorem mkH_truncated :
    mkH d |>.Truncated B := fun i => ⟨d.1 i |>.property, d.2.1 i |>.property⟩

end

section
variable (A : Model F P J m)

def truncEquiv (n B : ℕ) :
    BoundedHistoryData A n B ≃ ↥{H : MemoryHistory A n | H.Truncated B} where
  toFun d := ⟨mkH d, mkH_truncated d⟩
  invFun H := ⟨fun i => ⟨H.val.before i, (show H.val.Truncated B from H.property) i |>.1⟩,
    fun i => ⟨H.val.after i, (show H.val.Truncated B from H.property) i |>.2⟩,
    H.val.ghost, H.val.edge⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tsum_trunc (n B : ℕ) (f : MemoryHistory A n → ℂ)
    (hf : ∀ H, ¬ H.Truncated B → f H = 0) :
    ∑' H, f H = ∑ d : BoundedHistoryData A n B, f (mkH d) := by
  have hs : Function.support f ⊆ {H : MemoryHistory A n | H.Truncated B} := by
    intro H hH
    by_contra h
    exact hH <| hf H h
  rw [← tsum_subtype_eq_of_support_subset hs, ← truncEquiv A n B |>.tsum_eq, tsum_fintype]
  rfl

variable (n : ℕ) (rho theta : ℝ) (Φ0 : P.MemoryState (J + F.ell) → ℂ)
  (φG : Fin (n + 1) → (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℂ)
  (φE : Fin n → (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℂ)

/-- Product of the local multipliers along a history. -/
def localFactor (H : MemoryHistory A n) : ℂ :=
  Φ0 (H.before 0) * (∏ i, φG i (H.before i) (H.after i) (H.ghost i)) *
    ∏ i, φE i (H.after i.castSucc) (H.before i.succ) (H.edge i)

/-- Exact choice expansion for one fixed state path. -/
theorem choice_sum (bf af : Fin (n + 1) → P.MemoryState (J + F.ell)) :
    ∑ c1 : (i : Fin <| n + 1) → GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        (if (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid then
          (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Weight rho theta *
            localFactor A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
      (if ∀ g, (bf 0).2.2 g = 0 then (P.memoryMass F J n <| bf 0 : ℂ) * Φ0 (bf 0) else 0) *
        (∏ i, memoryGhostKernel F J n rho i (φG i) (bf i) (af i)) *
        (∏ i : Fin n, memoryEdgeKernel A n rho theta i .all (φE i) (af i.castSucc) (bf i.succ)) *
        (if ∀ g, (af <| Fin.last n).2.2 g = 0 then (1 : ℂ) else 0) := by
  set X0 : ℂ := if ∀ g, (bf 0).2.2 g = 0 then (P.memoryMass F J n <| bf 0 : ℂ) * Φ0 (bf 0) else 0
    with hX0
  set Y0 : ℂ := if ∀ g, (af <| Fin.last n).2.2 g = 0 then (1 : ℂ) else 0 with hY0
  let gT := fun i c =>
    if (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧ ghostChoiceValid c then
      (ghostChoiceWeight F n rho i c : ℂ) * φG i (bf i) (af i) c else 0
  let eT := fun i c =>
    if edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c then
      (edgeSymmetryFactor P <| J + F.ell : ℂ) *
        edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) c *
          φE i (af i.castSucc) (bf i.succ) c else 0
  have hpt : ∀ (c1 : (i : Fin <| n + 1) → GhostChoice (bf i) (af i))
      (c2 : (i : Fin n) → EdgeChoice A (af i.castSucc)),
      (if (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid then
          (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Weight rho theta *
            localFactor A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
        X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 := by
    intro c1 c2
    by_cases h0 : ∀ g, (bf 0).2.2 g = 0
    · by_cases hn : ∀ g, (af <| Fin.last n).2.2 g = 0
      · by_cases hg : ∀ i, (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧
            ghostChoiceValid (c1 i)
        · by_cases he : ∀ i, edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) <| c2 i
          · rw [ite_eq_left ⟨h0, hn, hg, he⟩, hX0, hY0, ite_eq_left h0, ite_eq_left hn]
            have hgT : ∀ i, gT i (c1 i) =
                (ghostChoiceWeight F n rho i <| c1 i : ℂ) * φG i (bf i) (af i) (c1 i) :=
              fun i => ite_eq_left <| hg i
            have heT : ∀ i, eT i (c2 i) = (edgeSymmetryFactor P <| J + F.ell : ℂ) *
                edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) (c2 i) *
                  φE i (af i.castSucc) (bf i.succ) (c2 i) :=
              fun i => ite_eq_left <| he i
            simp only [hgT, heT, MemoryHistory.Weight, localFactor, Finset.prod_mul_distrib]
            ring
          · obtain ⟨i, hi⟩ := not_forall.mp he
            rw [ite_eq_right fun hV => he hV.2.2.2, Finset.prod_eq_zero (Finset.mem_univ i) <| ite_eq_right hi]
            ring
        · obtain ⟨i, hi⟩ := not_forall.mp hg
          rw [ite_eq_right fun hV => hg hV.2.2.1, Finset.prod_eq_zero (Finset.mem_univ i) <| ite_eq_right hi]
          ring
      · rw [ite_eq_right fun hV => hn hV.2.1, hY0, ite_eq_right hn]
        ring
    · rw [ite_eq_right fun hV => h0 hV.1, hX0, ite_eq_right h0]
      ring
  have hG : ∀ i, ∑ c, gT i c = memoryGhostKernel F J n rho i (φG i) (bf i) (af i) := by
    intro i
    unfold memoryGhostKernel
    by_cases hag : (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1
    · grind
    · rw [ite_eq_right hag]
      apply Finset.sum_eq_zero
      intro c _
      exact ite_eq_right fun h => hag ⟨h.1, h.2.1⟩
  have hE : ∀ i, ∑ c, eT i c =
      memoryEdgeKernel A n rho theta i .all (φE i) (af i.castSucc) (bf i.succ) := by
    intro i
    unfold memoryEdgeKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c
    · rw [ite_eq_left hc]
      simp only [eT, ite_eq_left hc]
      ring
    · simp only [eT, ite_eq_right hc, mul_zero]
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

end

/-- Bilinear bounds on the full state type restrict to the finite kept subtype. -/
theorem finNormBound_of_normBound {α : Type*} (keep : α → Prop) [Fintype {x // keep x}]
    (mass : α → ℝ) (K : α → α → ℂ) (C : ℝ) (h : NormBound mass (projectKernel keep K) C) :
    FinNormBound (fun s : {x // keep x} => mass s.val) (fun s t => K s.val t.val) C := by
  intro f g
  let S := Finset.univ.map <| Function.Embedding.subtype keep
  let f' := fun x => if hx : keep x then f ⟨x, hx⟩ else 0
  let g' := fun x => if hx : keep x then g ⟨x, hx⟩ else 0
  have h1 := h S S f' g'
  have hf' : ∀ s : {x // keep x}, f' s.val = f s := fun s => dite_eq_left s.property
  have hg' : ∀ s : {x // keep x}, g' s.val = g s := fun s => dite_eq_left s.property
  have hp : ∀ s t : {x // keep x}, projectKernel keep K s.val t.val = K s.val t.val :=
    fun s t => ite_eq_left ⟨s.property, t.property⟩
  simp only [S, Finset.sum_map, Function.Embedding.coe_subtype, hf', hg', hp] at h1
  exact h1

theorem boundary_sum_le (A : Model F P J m) (n B : ℕ) :
    ∑ s : BoundedMemoryState P (J + F.ell) B,
      (if ∀ g, s.val.2.2 g = 0 then P.memoryMass F J n s.val else 0) ≤
        initialMemoryBoundaryMass A n := by
  rw [← Finset.sum_filter]
  let T := Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
    ∀ g, s.val.2.2 g = 0) |>.map <| Function.Embedding.subtype _
  calc _
      = ∑ x ∈ T, P.memoryMass F J n x := by
        simp only [T, Finset.sum_map, Function.Embedding.coe_subtype]
    _ ≤ _ :=
      le_trans (Finset.sum_le_sum fun x _ => le_abs_self _) <| by
        apply Erdos821.P3Tail.start_sum_le A n T
        intro x hx
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        exact hs

theorem star_ite_mul (p : Prop) [Decidable p] (x : ℝ) (z : ℂ) :
    (x : ℂ) * star (if p then star z else 0) = if p then (x : ℂ) * z else 0 := by
  split_ifs <;> simp

/-- The literal truncated-history sum with arbitrary local multipliers. -/
theorem local_history_bound (A : Model F P J m) (n B : ℕ) (rho theta CG : ℝ) (c : Fin n → ℝ)
    (Φ0 : P.MemoryState (J + F.ell) → ℂ)
    (φG : Fin (n + 1) → (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℂ)
    (φE : Fin n → (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℂ)
    (hmass : ∀ s, 0 ≤ P.memoryMass F J n s) (hCG : 0 ≤ CG) (hc : ∀ i, 0 ≤ c i)
    (hΦ0 : ∀ s, ‖Φ0 s‖ ≤ 1)
    (hG : ∀ i, NormBound (P.memoryMass F J n)
      (projectKernel (P.memorySize · ≤ B) <| memoryGhostKernel F J n rho i <| φG i) CG)
    (hE : ∀ i, NormBound (P.memoryMass F J n)
      (projectKernel (P.memorySize · ≤ B)
        <| memoryEdgeKernel A n rho theta i .all <| φE i) <| c i) :
    ‖∑ d : BoundedHistoryData A n B,
        (if mkH d |>.Valid then (mkH d).Weight rho theta * localFactor A n Φ0 φG φE (mkH d)
          else 0)‖ ≤
      initialMemoryBoundaryMass A n * CG ^ (n + 1) * ∏ i, c i := by
  let mass' : BoundedMemoryState P (J + F.ell) B → ℝ := fun s => P.memoryMass F J n s.val
  let Gk : Fin (n + 1) → BoundedMemoryState P (J + F.ell) B →
      BoundedMemoryState P (J + F.ell) B → ℂ :=
    fun i s t => memoryGhostKernel F J n rho i (φG i) s.val t.val
  let Ek : Fin n → BoundedMemoryState P (J + F.ell) B →
      BoundedMemoryState P (J + F.ell) B → ℂ :=
    fun i s t => memoryEdgeKernel A n rho theta i .all (φE i) s.val t.val
  let f : BoundedMemoryState P (J + F.ell) B → ℂ :=
    fun s => if ∀ g, s.val.2.2 g = 0 then star <| Φ0 s.val else 0
  let v : BoundedMemoryState P (J + F.ell) B → ℂ :=
    fun s => if ∀ g, s.val.2.2 g = 0 then 1 else 0
  have hsum : (∑ d : BoundedHistoryData A n B,
      (if mkH d |>.Valid then (mkH d).Weight rho theta * localFactor A n Φ0 φG φE (mkH d)
        else 0)) = pathSum n Gk Ek (fun s => (mass' s : ℂ) * star (f s)) v := by
    unfold pathSum
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    refine choice_sum A n rho theta Φ0 φG φE (fun i => b i |>.val) (fun i => a i |>.val) |>.trans ?_
    simp only [mass', f, star_ite_mul]
    rfl
  rw [hsum]
  have hmass' : ∀ s, 0 ≤ mass' s := fun s => hmass s.val
  have hfin := pathSum_bound mass' hmass' CG hCG n Gk Ek c hc
    (fun i => finNormBound_of_normBound (P.memorySize · ≤ B) _ _ CG <| hG i)
    (fun i => finNormBound_of_normBound (P.memorySize · ≤ B) _ _ (c i) <| hE i) f v
  set M := initialMemoryBoundaryMass A n with hMdef
  have hbd := boundary_sum_le A n B
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf : wnorm mass' f ≤ Real.sqrt M := by
    apply Real.sqrt_le_sqrt
    refine le_trans (Finset.sum_le_sum fun s _ => ?_) hbd
    show mass' s * ‖f s‖ ^ 2 ≤ if ∀ g, s.val.2.2 g = 0 then P.memoryMass F J n s.val else 0
    by_cases hs : ∀ g, s.val.2.2 g = 0
    · simp only [f, ite_eq_left hs, norm_star]
      have h1 : ‖Φ0 s.val‖ ^ 2 ≤ 1 := by
        have := hΦ0 s.val
        have h0 := norm_nonneg <| Φ0 s.val
        nlinarith
      bound
    · simp only [f, ite_eq_right hs, norm_zero]
      simp
  have hv : wnorm mass' v ≤ Real.sqrt M := by
    apply Real.sqrt_le_sqrt
    refine le_trans (le_of_eq <| Finset.sum_congr rfl fun s _ => ?_) hbd
    by_cases hs : ∀ g, s.val.2.2 g = 0
    · simp only [v, ite_eq_left hs, norm_one]
      simp [mass']
    · simp only [v, ite_eq_right hs, norm_zero]
      simp
  have hK : 0 ≤ CG ^ (n + 1) * ∏ i, c i :=
    mul_nonneg (pow_nonneg hCG _) <| Finset.prod_nonneg fun i _ => hc i
  calc _ ≤ CG ^ (n + 1) * (∏ i, c i) * Real.sqrt M * Real.sqrt M :=
      le_trans hfin <| by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hf hK) hv <| wnorm_nonneg _ _
        exact mul_nonneg hK <| Real.sqrt_nonneg _
    _ = _ := by
        grind

end Erdos821.P3Lowrank
