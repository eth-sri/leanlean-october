module

public import ADR11.Computation.Codes
public import ADR11.MSC.Basic

@[expose] public section

namespace ADR11.Computation

open Finset

private theorem kingmanTransition_eq_sum_range {L : Type*} [Fintype L] [DecidableEq L]
    {F : Finset (Finset L)} (hF : IsForest F) (hk : 1 ≤ #(roots F)) (t : ℝ)
    (G : Finset (Finset L)) :
    kingmanTransition t F G =
      ∑ j ∈ range #(roots F), deathProb #(roots F) (#(roots F) - j) t * (jumpMatrix ^ j) F G := by
  rw [kingmanTransition_apply hF]
  have hz j (hj : j ∈ range #(roots F)) (hne : #(roots F) - j ≠ #(roots G)) : (jumpMatrix ^ j) F G = 0 :=
    by_contra fun h => hne (by have := (jumpMatrix_pow_support hF h).2.2.2; rw [ite_eq_left (mem_range.1 hj)] at this; exact this.symm)
  by_cases hr : 1 ≤ #(roots G) ∧ #(roots G) ≤ #(roots F)
  · rw [sum_eq_single (#(roots F) - #(roots G)) (fun j hj hne => by rw [hz j hj (by omega), mul_zero])
      (by rw [mem_range]; omega)]; congr 2; omega
  · rw [sum_eq_zero fun j hj => by rw [hz j hj (by rw [mem_range] at hj; omega), mul_zero]]
    rcases lt_or_ge (#(roots F)) (#(roots G)) with hgt | hle
    · rw [deathProb_eq_zero_of_lt hgt, zero_mul]
    · rw [show (jumpMatrix ^ (#(roots F) - #(roots G))) F G = 0 from by_contra fun h => by
        have := (jumpMatrix_pow_support hF h).2.2.2; split_ifs at this <;> omega, mul_zero]

def gPoly : ℕ → ℕ → List (ℚ × ℕ)
  | 2, 1 => [(1, 0), (-1, 1)]
  | 2, 2 => [(1, 1)]
  | 3, 1 => [(1, 0), (-3/2, 1), (1/2, 3)]
  | 3, 2 => [(3/2, 1), (-3/2, 3)]
  | 3, 3 => [(1, 3)]
  | 4, 1 => [(1, 0), (-9/5, 1), (1, 3), (-1/5, 6)]
  | 4, 2 => [(9/5, 1), (-3, 3), (6/5, 6)]
  | 4, 3 => [(2, 3), (-2, 6)]
  | 4, 4 => [(1, 6)]
  | _, _ => []

private theorem deathPow_eq_gPoly (m : ℕ) : ∀ {k j : ℕ}, 2 ≤ k → k ≤ 4 → 1 ≤ j → j ≤ k →
    deathPow m k j = ((gPoly k j).map fun ce => (ce.1 : ℝ) * (-(ce.2 : ℝ)) ^ m).sum := by
  induction m with
  | zero => intro k j hk2 hk4 hj1 hjk; interval_cases k <;> interval_cases j <;> simp [deathPow, gPoly] <;> norm_num
  | succ m ih =>
    intro k j hk2 hk4 hj1 hjk; rw [deathPow_succ]
    interval_cases k <;> interval_cases j <;>
      simp (discharger := decide) only [Nat.reduceSub, deathPow_self, deathPow_eq_zero_of_lt, ih,
        show Nat.choose 1 2 = 0 from rfl, show Nat.choose 2 2 = 1 from rfl,
        show Nat.choose 3 2 = 3 from rfl, show Nat.choose 4 2 = 6 from rfl,
        gPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> push_cast <;> ring

private theorem deathProb_eq_gPoly {k j : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (t : ℝ) : deathProb k j t = ((gPoly k j).map fun ce => (ce.1 : ℝ) * Real.exp (-t) ^ ce.2).sum := by
  have hsum (l : List (ℚ × ℕ)) :
      HasSum (fun m : ℕ => t ^ m / (m.factorial : ℝ) * (l.map fun ce => (ce.1 : ℝ) * (-(ce.2 : ℝ)) ^ m).sum)
        ((l.map fun ce => (ce.1 : ℝ) * Real.exp (-t) ^ ce.2).sum) := by
    induction l with
    | nil => simp [hasSum_zero]
    | cons ce l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine HasSum.add ?_ ih
      convert (hasSum_exp_mul (-(ce.2 : ℝ)) t).mul_left (ce.1 : ℝ) using 1
      · funext m; ring
      · rw [← Real.exp_nat_mul]; congr 2; ring
  exact ((hsum (gPoly k j)).congr_fun fun m => by rw [deathPow_eq_gPoly m hk2 hk4 hj1 hjk]).tsum_eq

structure CTerm where
  coef : ℚ
  key : List (ℕ × ℕ)
  forest : List ℕ

noncomputable def monoVal {n : ℕ} (len : Finset (Fin n) → ℝ) (k : List (ℕ × ℕ)) : ℝ :=
  (k.map fun ae => Real.exp (-len (decC n ae.1)) ^ ae.2).prod

noncomputable def CTerm.val {n : ℕ} (len : Finset (Fin n) → ℝ) (τ : CTerm) : ℝ :=
  τ.coef * monoVal len τ.key

@[simp] theorem monoVal_nil {n : ℕ} (len : Finset (Fin n) → ℝ) : monoVal len [] = 1 := rfl
@[simp] theorem monoVal_cons {n : ℕ} (len : Finset (Fin n) → ℝ) (ae : ℕ × ℕ) (k : List (ℕ × ℕ)) :
    monoVal len (ae :: k) = Real.exp (-len (decC n ae.1)) ^ ae.2 * monoVal len k := by simp [monoVal]

private theorem monoVal_append {n : ℕ} (len : Finset (Fin n) → ℝ) (k₁ k₂ : List (ℕ × ℕ)) :
    monoVal len (k₁ ++ k₂) = monoVal len k₁ * monoVal len k₂ := by simp [monoVal, List.prod_append]

def kernelL (a : ℕ) (τ : CTerm) : List CTerm :=
  let k := (rootsL τ.forest).length
  if k ≤ 1 then [⟨τ.coef, τ.key ++ [(a, 0)], τ.forest⟩]
  else (List.range k).flatMap fun j => (gPoly k (k - j)).flatMap fun ce =>
    (jumpL j τ.forest).map fun q => ⟨τ.coef * ce.1 * q.1, τ.key ++ [(a, ce.2)], q.2⟩

private theorem kernelL_spec {n a : ℕ} (len : Finset (Fin n) → ℝ) {τ : CTerm}
    (hc : checkF n τ.forest = true) (h4 : (rootsL τ.forest).length ≤ 4) (G : Finset (Finset (Fin n))) :
    τ.val len * kingmanTransition (len (decC n a)) (decF n τ.forest) G =
      ((kernelL a τ).map fun τ' => if decF n τ'.forest = G then τ'.val len else 0).sum := by
  obtain ⟨hv, hnd, hF⟩ := of_checkF hc; have hk := card_roots_decF hv hnd
  unfold kernelL; dsimp only; split_ifs with h1
  · rw [kingmanTransition_of_card_roots_le_one hF (by omega)]
    rcases eq_or_ne (decF n τ.forest) G with rfl | hG <;> simp_all [CTerm.val, monoVal_append, Ne.symm]
  · rw [kingmanTransition_eq_sum_range hF (by omega), hk, sum_range_eq_list,
      ← List.sum_map_mul_left, sum_map_flatMap]
    congr 1; refine List.map_congr_left fun j hj => ?_; rw [List.mem_range] at hj
    rw [sum_map_flatMap, deathProb_eq_gPoly (by omega) h4 (by omega) (by omega),
      jumpMatrix_pow_decF j _ hv hnd hF G, sum_mul_sum_list, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun ce _ => ?_
    rw [← List.sum_map_mul_left, List.map_map]; congr 1; refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, CTerm.val, monoVal_append, monoVal_cons, monoVal_nil]
    split_ifs <;> push_cast <;> ring

private theorem sum_collapse {β γ : Type*} [Fintype γ] [DecidableEq γ] (M : List β) (key : β → γ)
    (v : β → ℝ) (ψ : γ → ℝ) :
    ∑ x, (M.map fun b => if key b = x then v b else 0).sum * ψ x = (M.map fun b => v b * ψ (key b)).sum := by
  induction M with
  | nil => simp
  | cons b M ih => simp [add_mul, sum_add_distrib, ih]

inductive BTree where
  | leaf (x : ℕ)
  | node (a : ℕ) (l r : BTree)

def BTree.code : BTree → ℕ
  | leaf x => 2 ^ x
  | node a _ _ => a

def combineL (M₁ M₂ : List CTerm) : List CTerm :=
  M₁.flatMap fun τ₁ => M₂.map fun τ₂ => ⟨τ₁.coef * τ₂.coef, τ₁.key ++ τ₂.key, τ₁.forest ++ τ₂.forest⟩

def BTree.out (n : ℕ) : BTree → Option (List CTerm)
  | .leaf x => some [⟨1, [], [2 ^ x]⟩]
  | .node a l r => match l.out n, r.out n with
    | some M₁, some M₂ =>
      let C := combineL M₁ M₂
      if C.all fun τ => checkF n τ.forest && decide ((rootsL τ.forest).length ≤ 4) then some (C.flatMap (kernelL a)) else none
    | _, _ => none

def BTree.wfB (n : ℕ) (H : Finset (Finset (Fin n))) : BTree → Bool
  | .leaf x => decide (x < n)
  | .node a l r =>
    (a == (l.code ||| r.code)) &&
      decide (childClusters H (decC n a) = {decC n l.code, decC n r.code}) &&
      (l.code != r.code) && (l.code != 2 ^ n - 1) && (r.code != 2 ^ n - 1) &&
      l.wfB n H && r.wfB n H

private theorem BTree.code_lt {n : ℕ} {H : Finset (Finset (Fin n))} :
    ∀ {T : BTree}, T.wfB n H = true → T.code < 2 ^ n
  | .leaf x, h => Nat.pow_lt_pow_right (by norm_num) (by simpa [BTree.wfB] using h)
  | .node a l r, h => by
    simp only [BTree.wfB, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1 ▸ Nat.or_lt_two_pow (l.code_lt h.1.2) (r.code_lt h.2)

def BTree.unrootedL (n : ℕ) : BTree → Option (List CTerm)
  | .node _ l r => match l.out n, r.out n with
    | some M₁, some M₂ =>
      let C := combineL M₁ M₂
      if C.all fun τ => checkF n τ.forest && coversB n τ.forest && (rootsL τ.forest).length != 0 then
        some (C.flatMap fun τ => (jumpL ((rootsL τ.forest).length - 3) τ.forest).map fun q => ⟨τ.coef * q.1, τ.key, unrootL n q.2⟩)
      else none
    | _, _ => none
  | .leaf _ => none

private theorem entering_spec {n : ℕ} {H : Finset (Finset (Fin n))} (hH : IsHierarchy H)
    (len : Finset (Fin n) → ℝ) {A B₁ B₂ : Finset (Fin n)} (hA : A = B₁ ∪ B₂)
    (hch : childClusters H A = {B₁, B₂}) {M₁ M₂ : List CTerm}
    (h₁ : ∀ F, forestDist H len id B₁ F = (M₁.map fun τ => if decF n τ.forest = F then τ.val len else 0).sum)
    (h₂ : ∀ F, forestDist H len id B₂ F = (M₂.map fun τ => if decF n τ.forest = F then τ.val len else 0).sum)
    (ψ : Finset (Finset (Fin n)) → ℝ) :
    ∑ F₁, ∑ F₂, forestDist H len id B₁ F₁ * forestDist H len id B₂ F₂ *
      ψ (F₁ ∪ F₂ ∪ sampledForest id A) =
      ((combineL M₁ M₂).map fun τ => τ.val len * ψ (decF n τ.forest)).sum := by
  have hB₁ : B₁ ∈ H := (mem_childClusters.1 (hch ▸ mem_insert_self B₁ {B₂})).1
  have hB₂ : B₂ ∈ H := (mem_childClusters.1 (hch ▸ mem_insert_of_mem (mem_singleton_self B₂))).1
  have hsf : sampledForest id A = sampledForest id B₁ ∪ sampledForest id B₂ := by
    ext C; simp [sampledForest, hA, mem_union, or_and_right, exists_or]
  have hdrop F₁ F₂ : forestDist H len id B₁ F₁ * forestDist H len id B₂ F₂ *
      ψ (F₁ ∪ F₂ ∪ sampledForest id A) =
      forestDist H len id B₁ F₁ * (forestDist H len id B₂ F₂ * ψ (F₁ ∪ F₂)) := by
    by_cases hf₁ : forestDist H len id B₁ F₁ = 0; · simp [hf₁]
    by_cases hf₂ : forestDist H len id B₂ F₂ = 0; · simp [hf₂]
    rw [hsf, union_eq_left.2 (union_subset_union (forestDist_support hH len id hB₁ hf₁).2.1
      (forestDist_support hH len id hB₂ hf₂).2.1), mul_assoc]
  simp_rw [hdrop, ← mul_sum, h₁, sum_collapse, combineL, sum_map_flatMap]
  congr 1; refine List.map_congr_left fun τ₁ _ => ?_
  simp_rw [h₂, sum_collapse]; rw [← List.sum_map_mul_left, List.map_map]
  congr 1; refine List.map_congr_left fun τ₂ _ => ?_
  simp only [Function.comp_apply, CTerm.val, monoVal_append, decF_append]; push_cast; ring

private theorem BTree.out_spec {n : ℕ} {H : Finset (Finset (Fin n))} (hH : IsHierarchy H)
    (len : Finset (Fin n) → ℝ) : ∀ (T : BTree), T.wfB n H = true →
    T.code ≠ 2 ^ n - 1 → ∀ M, T.out n = some M → ∀ G,
    forestDist H len id (decC n T.code) G = (M.map fun τ => if decF n τ.forest = G then τ.val len else 0).sum
  | .leaf x, hwf, _, M, hM, G => by
    have hx : x < n := by simpa [BTree.wfB] using hwf
    cases hM; simp only [BTree.code, decC_two_pow hx, forestDist_id_singleton hH, CTerm.val, decF]
    rcases eq_or_ne G {{⟨x, hx⟩}} with rfl | hG <;> simp_all [decC_two_pow hx, Ne.symm]
  | .node a l r, hwf, hne, M, hM, G => by
    have hlt := BTree.code_lt hwf
    simp only [BTree.wfB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hwf
    obtain ⟨⟨⟨⟨⟨⟨haeq, hch⟩, hlr⟩, hlne⟩, hrne⟩, hwfl⟩, hwfr⟩ := hwf
    simp only [BTree.out] at hM; split at hM
    · rename_i M₁ M₂ h₁ h₂
      split_ifs at hM with hall; cases hM
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hBne : decC n l.code ≠ decC n r.code := fun h => hlr ((decC_inj (l.code_lt hwfl) (r.code_lt hwfr)).1 h)
      simp only [BTree.code] at hlt hne ⊢
      rw [forestDist_of_childClusters_eq_pair hch hBne G, populationKernel,
        ite_eq_right (fun h => hne ((decC_eq_univ_iff hlt).1 h)),
        entering_spec hH len (by rw [haeq, decC_or]) hch
          (l.out_spec hH len hwfl hlne M₁ h₁) (r.out_spec hH len hwfr hrne M₂ h₂)
          (fun F => kingmanTransition (len (decC n a)) F G), sum_map_flatMap]
      congr 1; exact List.map_congr_left fun τ hτ => kernelL_spec len (hall τ hτ).1 (hall τ hτ).2 G
    · simp at hM

theorem BTree.unrootedL_spec {n : ℕ} {H : Finset (Finset (Fin n))} (hH : IsHierarchy H)
    (len : Finset (Fin n) → ℝ) (T : BTree) (hwf : T.wfB n H = true) (htop : T.code = 2 ^ n - 1)
    (M : List CTerm) (hM : T.unrootedL n = some M) (U : Finset (Finset (Fin n))) :
    unrootedDistOf H len id U = (M.map fun τ => if decF n τ.forest = U then τ.val len else 0).sum := by
  cases T with
  | leaf x => simp [BTree.unrootedL] at hM
  | node a l r =>
    simp only [BTree.code] at htop; subst htop
    simp only [BTree.wfB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hwf
    obtain ⟨⟨⟨⟨⟨⟨haeq, hch⟩, hlr⟩, hlne⟩, hrne⟩, hwfl⟩, hwfr⟩ := hwf
    simp only [BTree.unrootedL] at hM; split at hM
    · rename_i M₁ M₂ h₁ h₂
      split_ifs at hM with hall; cases hM
      simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hall
      have hBne : decC n l.code ≠ decC n r.code := fun h => hlr ((decC_inj (l.code_lt hwfl) (r.code_lt hwfr)).1 h)
      rw [decC_full] at hch
      have hsw : unrootedDistOf H len id U = ∑ F₁, ∑ F₂, forestDist H len id (decC n l.code) F₁ *
          forestDist H len id (decC n r.code) F₂ * unrootedOutcome (F₁ ∪ F₂ ∪ sampledForest id univ) U := by
        rw [unrootedDistOf, ← sum_filter]
        simp_rw [forestDist_of_childClusters_eq_pair hch hBne,
          show ∀ F G : Finset (Finset (Fin n)), populationKernel len univ F G = kingmanAbsorption F G from fun _ _ => by simp [populationKernel]]
        rw [sum_comm]; refine sum_congr rfl fun F₁ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun F₂ _ => ?_
        rw [← mul_sum, unrootedOutcome, sum_filter]
      rw [hsw, entering_spec hH len (by rw [← decC_full n, haeq, decC_or]) hch
        (l.out_spec hH len hwfl hlne M₁ h₁) (r.out_spec hH len hwfr hrne M₂ h₂) (fun F => unrootedOutcome F U),
        sum_map_flatMap]
      congr 1; refine List.map_congr_left fun τ hτ => ?_
      obtain ⟨⟨hc, hcov⟩, hne0⟩ := hall τ hτ
      obtain ⟨hv, hnd, hF⟩ := of_checkF hc
      rw [unrootedOutcome_eq_jump hF (lineages_eq_univ_of_coversB hcov) (by rw [card_roots_decF hv hnd]; omega) U,
        card_roots_decF hv hnd]
      simp_rw [jumpMatrix_pow_decF _ _ hv hnd hF]
      rw [sum_collapse, ← List.sum_map_mul_left, List.map_map]
      congr 1; refine List.map_congr_left fun q hq => ?_
      simp only [Function.comp_apply, CTerm.val, decF_unrootL (valid_jumpL _ hv hnd hF q hq)]
      split_ifs <;> push_cast <;> ring
    · simp at hM

end ADR11.Computation
