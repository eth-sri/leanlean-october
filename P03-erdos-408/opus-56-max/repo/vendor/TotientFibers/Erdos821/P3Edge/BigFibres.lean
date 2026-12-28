module

public import Erdos821.P3Edge.SmallFibres
public import Erdos821.P3Edge.PromoBound
public import Erdos821.P3Edge.LargeX
public import Erdos821.S2.MemoryIndices

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable {g : P.BigGroup}

/-- Translated-zero indices in one big group (source memory with `+delta = 0`). -/
def transZeroSet (z : P.Memory g.val) (delta : ℤ)  :=
  Finset.univ.filter (fun i => (memoryEntry z i).2 + delta = 0)

/-- Target zero-memory damping is bounded by `rho ^ ((transZeroSet z delta).card - A_g.card)`
for any retrieval map `f_g : {idx // idx ∈ A_g} → Fin z.card`. -/
lemma target_rho_pow_le (r : MemoryParameters F)
    (z : P.Memory g.val) (delta : ℤ) (A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z.card) (w : P.Memory g.val) :
    r.rho ^ (zeroMemoryIndices (translateMemory delta
      (deleteMemoryIndices z (Finset.univ.image f_g) + w))).card ≤
      r.rho ^ ((transZeroSet z delta).card - A_g.card) := by
  have hcard_img : (Finset.univ.image f_g).card ≤ A_g.card := by
    calc _
        ≤ _ :=
          Finset.card_image_le
      _ = A_g.card := by simp
  exact pow_le_pow_of_le_one r.rho_pos.le r.rho_lt.le (by
      have h1 := show (transZeroSet z delta).card - (Finset.univ.image f_g).card ≤ (zeroMemoryIndices (translateMemory delta (deleteMemoryIndices z (Finset.univ.image f_g) + w))).card by
          classical
          rw [show translateMemory delta (deleteMemoryIndices z (Finset.univ.image f_g) + w) = translateMemory delta (deleteMemoryIndices z (Finset.univ.image f_g)) + translateMemory delta w by
              unfold translateMemory
              simp, zeroMemoryIndices_add_card]
          have hdel : (zeroMemoryIndices (translateMemory delta (deleteMemoryIndices z (Finset.univ.image f_g)))).card =
              (transZeroSet z delta \ Finset.univ.image f_g).card := by
            rw [zeroMemoryIndices_card]
            unfold translateMemory
            rw [deleteMemoryIndices_eq_map, Multiset.map_map, Multiset.filter_map, Multiset.card_map]
            have hfilt : (Finset.univ \ Finset.univ.image f_g).filter
                (fun i => (translateParticle delta (memoryEntry z i)).2 = 0) =
                transZeroSet z delta \ Finset.univ.image f_g := by
              ext i
              unfold transZeroSet translateParticle
              grind
            change ((Finset.univ \ Finset.univ.image f_g).filter
              (fun i => (translateParticle delta (memoryEntry z i)).2 = 0)).card = _
            grind
          grind
      omega)

end

/-- Fresh sums over arbitrary finite index. -/
lemma fresh_sum_eq_card {α } [Fintype α] [DecidableEq α]
    (ι) [Fintype ι] [DecidableEq ι] (w : α → ℝ) :
    ∑ a : ι → α, ∏ i, w (a i) = (∑ a, w a) ^ Fintype.card ι := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset α))
    (fun _ : ι => w)
  have lhs : ∏ _i : ι, ∑ _j : α, w _j = (∑ a, w a) ^ Fintype.card ι := by
    simp
  have rhs : ∑ x ∈ Fintype.piFinset (fun _ : ι => (Finset.univ : Finset α)), ∏ i, w (x i)
      = ∑ a : ι → α, ∏ i, w (a i) := by
    rw [Fintype.piFinset_univ]
  grind

section
variable (F : FixedData) (r : MemoryParameters F) (m : ℕ) (Cprom : ℝ)

/-- Per-big-group constant (≥1, J-independent) combining transfer counts,
promo sup, V powers, Schur weight, fresh mass. -/
def bigGroupConst  :=
  max 1 (4 ^ (F.ell + m) * max 1 Cprom *
    max 1 (max (F.vMax ^ (F.ell + m)) (F.vMin⁻¹ ^ (F.ell + m))) *
    r.v ^ (F.ell + m) * 2 ^ (F.ell + m))

lemma bigGroupConst_ge_one : 1 ≤ bigGroupConst F r m Cprom := le_max_left _ _

lemma bigGroupConst_pos : 0 < bigGroupConst F r m Cprom :=
  lt_of_lt_of_le zero_lt_one (bigGroupConst_ge_one F r m Cprom)

end

/-- Relaxed per-big-group validity predicate for row summation. -/
def bigGroupValid (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g : Fin (J + F.ell) → P.Prime g.val)  :=
  (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
  (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
  (∀ j, j ∉ ν.changed g.val → b_g (ν.slot j) = a_g (ν.slot j)) ∧
  ∀ idx,
    (memoryEntry z_g (f_g idx)).1 = b_g idx.val ∧
    (memoryEntry z_g (f_g idx)).2 + delta = 0

variable (F : FixedData) (r : MemoryParameters F) (n : ℕ)

section
variable (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)

/-- Per-big-group weight factor in the row sum. -/
def bigGroupWeight
    (a_g) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g : Fin (J + F.ell) → P.Prime g.val)  :=
  (∏ idx : Fin (J + F.ell),
    if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) *
  P.V g.val ^ (-(A_g.card : ℤ)) *
  r.rho ^ (zeroMemoryIndices (translateMemory delta
    (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
  (r.v ^ B_g.card / r.v ^ A_g.card)

lemma bigGroupWeight_nonneg
    (hV : 0 < P.V g.val) (htilted : ∀ p, 0 ≤ tiltedMu F P n g.val p)
    (a_g) (z_g)
    (B_g A_g)
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g) :
    0 ≤ bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g := by
  unfold bigGroupWeight
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · apply Finset.prod_nonneg
        grind
      positivity
    · exact pow_nonneg r.rho_pos.le _
  positivity

end

/-- Full single-big-group sum bound over `(B_g, A_g, f_g, b_g)`. -/
lemma bigGroup_sum_le
    (Cprom) (hCprom : ∀ Z' a, a ≤ F.ell + m → Z' ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (ν : Pattern P J F.ell m) (delta) (g)
    (hVlo : F.vMin ≤ P.V g.val)
    (htilted_nn : ∀ p, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (a_g) (z_g) :
    (∑ B_g : Finset (Fin (J + F.ell)),
      ∑ A_g : Finset (Fin (J + F.ell)),
        ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
          ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
            if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
              bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
            else 0) ≤
      bigGroupConst F r m Cprom := by
  classical
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  let CV : ℝ := max 1 (max (F.vMax ^ (F.ell + m)) (F.vMin⁻¹ ^ (F.ell + m)))
  have hCV_pos : 0 < CV := by positivity
  -- Step 1: For fixed B_g, A_g, bound the inner sum over f_g and b_g.
  let S_non := (Finset.univ.filter (fun idx => ¬ ν.shared g.val idx)).powerset
  let C_inner := max 1 Cprom * CV * r.v ^ (F.ell + m) * 2 ^ (F.ell + m)
  calc _
      ≤ _ :=
        Finset.sum_le_sum (fun B_g _ => Finset.sum_le_sum (fun A_g _ => (show ∀ B_g A_g : Finset (Fin (J + F.ell)), (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g else 0) ≤ if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ ∀ idx ∈ A_g, ¬ ν.shared g.val idx then max 1 Cprom * CV * r.v ^ (F.ell + m) * (2 : ℝ) ^ (F.ell + m) else 0 by
            intro B_g A_g
            by_cases hBA : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ ∀ idx ∈ A_g, ¬ ν.shared g.val idx
            · rw [ite_eq_left hBA]
              obtain ⟨hB, hA⟩ := hBA
              have hA_card : A_g.card ≤ F.ell + m := prom_card_le ν g A_g hA
              have hV_le : P.V g.val ^ (-(A_g.card : ℤ)) ≤ CV := by
                calc _
                    ≤ _ :=
                      Vinv_pow_le F.vMin_pos (P.V g.val) hVlo A_g.card hA_card
                  _ ≤ CV := by
                      grind
              have hw_le : r.v ^ B_g.card / r.v ^ A_g.card ≤ r.v ^ (F.ell + m) :=
                by
                    have hv := r.v_gt
                    calc _ ≤ _ := by
                          rw [div_le_iff₀ (by positivity)]
                          have h1 : r.v ^ B_g.card ≤ r.v ^ B_g.card * r.v ^ A_g.card := by
                            calc _ = _ := (mul_one _).symm
                              _ ≤ _ :=
                                mul_le_mul_of_nonneg_left (one_le_pow₀ hv.le) (pow_nonneg (le_of_lt (lt_trans zero_lt_one hv)) _)
                          omega
                      _ ≤ _ := pow_le_pow_right₀ hv.le (prom_card_le ν g B_g hB)
              calc _
                  ≤ _ :=
                    Finset.sum_le_sum (fun f_g _ => (show ∀ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card, (∑ b_g : Fin (J + F.ell) → P.Prime g.val, if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g else 0) ≤ (if ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta then r.rho ^ (zeroMemoryIndices (translateMemory delta (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card else 0) * (CV * r.v ^ (F.ell + m) * 2 ^ (F.ell + m)) by
                        intro f_g
                        have hpull : (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
                            if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                              bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
                            else 0) =
                            (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
                              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                                ∏ idx : Fin (J + F.ell),
                                  if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)
                              else 0) *
                            (P.V g.val ^ (-(A_g.card : ℤ)) *
                              r.rho ^ (zeroMemoryIndices (translateMemory delta
                                (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
                              (r.v ^ B_g.card / r.v ^ A_g.card)) := by
                          rw [Finset.sum_mul]
                          apply Finset.sum_congr rfl
                          intro b_g _
                          split_ifs
                          · unfold bigGroupWeight
                            ring
                          · ring
                        rw [hpull]
                        have hbl := show (∑ b_g : Fin (J + F.ell) → P.Prime g.val, if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then ∏ idx : Fin (J + F.ell), if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx) else 0) ≤ if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧ ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta then (2 : ℝ) ^ (F.ell + m) else 0 by
                            classical
                            by_cases hcond : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
                                (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
                                ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta
                            · rw [ite_eq_left hcond]
                              obtain ⟨hB, hA, hzero⟩ := hcond
                              let Q : Fin (J + F.ell) → Prop := fun idx => ν.shared g.val idx ∨ idx ∈ A_g
                              let b₀ : Fin (J + F.ell) → P.Prime g.val :=
                                fun idx => if h : idx ∈ A_g then (memoryEntry z_g (f_g ⟨idx, h⟩)).1 else a_g idx
                              have hle : (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
                                  if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                                    ∏ idx : Fin (J + F.ell),
                                      if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)
                                  else 0) ≤
                                  ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
                                    if ∀ idx, Q idx → b_g idx = b₀ idx then
                                      ∏ idx : Fin (J + F.ell),
                                        if Q idx then 1 else tiltedMu F P n g.val (b_g idx)
                                    else 0 := by
                                apply Finset.sum_le_sum
                                intro b_g _
                                by_cases hval : bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g
                                · have hfix : ∀ idx, Q idx → b_g idx = b₀ idx := by
                                    intro idx hQ
                                    rcases hQ with hsh | hmem
                                    · simp only [b₀, dite_eq_right (show idx ∉ A_g by grind)]
                                      obtain ⟨j, rfl, hj⟩ := hsh
                                      exact hval.2.2.1 j hj
                                    · simp only [b₀, dite_eq_left hmem]
                                      exact (hval.2.2.2 ⟨idx, hmem⟩).1.symm
                                  grind
                                · rw [ite_eq_right hval]
                                  split_ifs
                                  · apply Finset.prod_nonneg
                                    grind
                                  positivity
                              have heq := show (∑ b : Fin (J + F.ell) → P.Prime ↑g, if ∀ i, Q i → b i = b₀ i then ∏ i : Fin (J + F.ell), if Q i then 1 else (tiltedMu F P n g.val) (b i) else 0) = (∑ a : P.Prime ↑g, (tiltedMu F P n g.val) a) ^ Fintype.card {i : Fin (J + F.ell) // ¬ Q i} by
                                  classical
                                  rw [← fresh_sum_eq_card _ (tiltedMu F P n g.val), ← Finset.sum_filter]
                                  symm
                                  apply Finset.sum_bij (fun φ _ =>
                                    fun i => if h : Q i then b₀ i else φ ⟨i, h⟩)
                                  · grind
                                  · intro φ₁ _ φ₂ _ h
                                    funext j
                                    have hj := congrArg (fun f : Fin (J + F.ell) → P.Prime ↑g => f j.val) h
                                    grind
                                  · intro b hb
                                    refine ⟨fun j => b j.val, Finset.mem_univ _, ?_⟩
                                    grind
                                  · intro φ _
                                    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
                                    apply Finset.prod_bij (fun j _ => j.val)
                                    · simp
                                    · simp
                                    · simp
                                    grind
                              calc _
                                  ≤ _ := by
                                    grind
                                _ ≤ _ :=
                                    pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => htilted_nn p)) htilted_sum _
                                _ ≤ _ :=
                                    pow_le_pow_right₀ (by norm_num) (show Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx} ≤ F.ell + m by
                                        have h1 : Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx} =
                                            (Finset.univ.filter (fun idx => ¬ Q idx)).card :=
                                          Fintype.card_subtype _
                                        have h2 := Finset.card_le_card (show Finset.univ.filter (fun idx => ¬ Q idx) ⊆ Finset.univ.filter (fun idx => ¬ ν.shared g.val idx) by grind)
                                        have h3 := nonshared_card_le ν g.val
                                        have h4 : (ν.changed g.val).card ≤ m := ν.bound g.val
                                        unfold Pattern.t at h3
                                        omega)
                            · rw [ite_eq_right hcond]
                              apply le_of_eq
                              apply Finset.sum_eq_zero
                              intro b_g _
                              rw [ite_eq_right]
                              intro hval
                              apply hcond
                              refine ⟨hval.1, hval.2.1, fun idx => ?_⟩
                              simp only [transZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
                              exact (hval.2.2.2 idx).2
                        by_cases hf : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta
                        · have hcond_pos : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
                              (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
                              ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta :=
                            by grind
                          rw [ite_eq_left hcond_pos] at hbl
                          rw [ite_eq_left hf]
                          have hrho_nn : 0 ≤ r.rho ^ (zeroMemoryIndices (translateMemory delta
                              (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card :=
                            pow_nonneg r.rho_pos.le _
                          have hV_nn : 0 ≤ P.V g.val ^ (-(A_g.card : ℤ)) := zpow_nonneg hVpos.le _
                          have hw_nn : 0 ≤ r.v ^ B_g.card / r.v ^ A_g.card :=
                            by positivity
                          calc (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
                                if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                                  ∏ idx : Fin (J + F.ell),
                                    if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)
                                else 0) *
                              (P.V g.val ^ (-(A_g.card : ℤ)) *
                                r.rho ^ (zeroMemoryIndices (translateMemory delta
                                  (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
                                (r.v ^ B_g.card / r.v ^ A_g.card))
                              ≤ (2 : ℝ) ^ (F.ell + m) *
                                (CV *
                                  r.rho ^ (zeroMemoryIndices (translateMemory delta
                                    (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
                                  r.v ^ (F.ell + m)) := by
                                apply mul_le_mul hbl
                                · apply mul_le_mul
                                  · nlinarith
                                  · exact hw_le
                                  · exact hw_nn
                                  nlinarith
                                · exact mul_nonneg (mul_nonneg hV_nn hrho_nn) hw_nn
                                · positivity
                            _ = r.rho ^ (zeroMemoryIndices (translateMemory delta
                                  (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
                                (CV * r.v ^ (F.ell + m) * (2 : ℝ) ^ (F.ell + m)) := by ring
                        · have hcond_neg : ¬ ((∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
                              (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
                              ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) :=
                            by grind
                          rw [ite_eq_right hcond_neg] at hbl
                          rw [ite_eq_right hf, zero_mul]
                          have hsum_nn : 0 ≤ ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
                              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                                ∏ idx : Fin (J + F.ell),
                                  if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)
                              else 0 := by
                            apply Finset.sum_nonneg
                            intro b_g _
                            split_ifs
                            · apply Finset.prod_nonneg
                              grind
                            positivity
                          grind) f_g)
                _ = _ := by
                    rw [← Finset.sum_mul]
                _ ≤ _ := by
                    apply mul_le_mul_of_nonneg_right
                      (show (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card, if ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta then r.rho ^ (zeroMemoryIndices (translateMemory delta (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card else 0) ≤ max 1 Cprom by
                          classical
                          set Z' := (transZeroSet z_g delta).card
                          have hle_const : (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
                              if ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta then
                                r.rho ^ (zeroMemoryIndices (translateMemory delta
                                  (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card
                              else 0) ≤
                              ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
                                if f_g ∈ Fintype.piFinset (fun _ =>
                                    transZeroSet z_g delta) then
                                  r.rho ^ (Z' - A_g.card)
                                else 0 := by
                            apply Finset.sum_le_sum
                            grind [target_rho_pow_le]
                          have hsum_const : (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
                              if f_g ∈ Fintype.piFinset (fun _ =>
                                  transZeroSet z_g delta) then
                                r.rho ^ (Z' - A_g.card)
                              else 0) = Z' ^ A_g.card * r.rho ^ (Z' - A_g.card) := by
                            rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, show (Fintype.piFinset (fun _ => transZeroSet z_g delta)).card = Z' ^ A_g.card by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe], nsmul_eq_mul]
                            push_cast
                            rfl
                          have hA_card : A_g.card ≤ F.ell + m := prom_card_le ν g A_g hA
                          grind)
                    positivity
                _ = _ := by ring
            · rw [ite_eq_right hBA]
              apply le_of_eq
              apply Finset.sum_eq_zero
              intro f_g _
              apply Finset.sum_eq_zero
              intro b_g _
              rw [ite_eq_right]
              intro hval
              exact hBA ⟨hval.1, hval.2.1⟩) B_g A_g))
    _ = _ := by
        rw [← Finset.sum_product', ← Finset.sum_filter, show (Finset.univ ×ˢ Finset.univ).filter (fun p => (∀ idx ∈ p.1, ¬ ν.shared g.val idx) ∧ ∀ idx ∈ p.2, ¬ ν.shared g.val idx) = S_non ×ˢ S_non by grind, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ :=
        mul_le_mul_of_nonneg_right (show (S_non ×ˢ S_non).card ≤ (4 : ℝ) ^ (F.ell + m) by
            exact_mod_cast show ((Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset ×ˢ (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset).card ≤ 4 ^ (F.ell + m) by
                have htg : (Finset.univ.filter
                    (fun i => ¬ ν.shared g.val i)).card ≤ F.ell + m := by
                  have h2 := nonshared_card_le ν g.val
                  have h3 : (ν.changed g.val).card ≤ m := ν.bound g.val
                  unfold Pattern.t at h2
                  omega
                calc _
                    = 2 ^ (Finset.univ.filter _).card * 2 ^ (Finset.univ.filter _).card := by
                      simp
                  _ ≤ 2 ^ (F.ell + m) * 2 ^ (F.ell + m) :=
                      Nat.mul_le_mul (pow_le_pow_right₀ (by norm_num) htg)
                        (pow_le_pow_right₀ (by norm_num) htg)
                  _ = _ := by
                      calc _
                          = _ := (mul_pow 2 2 (F.ell+m)).symm
                        _ = _ := by
                            simp) (by positivity)
    _ = (4 : ℝ) ^ (F.ell + m) * max 1 Cprom * CV *
          r.v ^ (F.ell + m) * (2 : ℝ) ^ (F.ell + m) := by
        ring
    _ ≤ _ := le_max_right _ _
