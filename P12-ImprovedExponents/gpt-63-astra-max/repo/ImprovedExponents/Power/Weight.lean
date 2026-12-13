module
public import ImprovedExponents.Power.Alphabet

/-! Two evaluations of one generating function will pay for the two sides
of the cut in a tensor power: large degrees with `z > 1`, small ones with `z < 1`. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Power
open ThreeSumApsp Finset

def weight (z : ℝ) (l : Term) := if l = .P0 then 1 else z

theorem sum_w (z : ℝ) : ∑ l, weight z l = 1+9*z := by
  have h (l) : weight z l = (if l = .P0 then 1-z else 0) + z := by unfold weight;split <;> ring
  simp [h,sum_add_distrib,show Fintype.card Term = 10 from rfl];ring

variable {L m : ℕ}

theorem prod_w (z : ℝ) (w : OutStr L) (h : (innerSetO w).card = m) :
    ∑ l : Leaf L with Leaf.Contributes l w, ∏ i, weight z (l i) = (1+9*z)^m * z^(L-m) := by
  have hg (i) : (∑ l : Term with l.Contributes (w i), weight z l) =
      (if i ∈ innerSetO w then 1+9*z else 1) * (if i ∈ (innerSetO w)ᶜ then z else 1) := by
    have hi : i ∈ innerSetO w ↔ (w i).IsInner := (mem_filter.trans (and_iff_right (mem_univ _)))
    cases hw : w i with
    | z a b =>
      have hh : ∀ a b (l : Term), l.Contributes (.z a b) ↔ l = .P a b := by decide
      simp [sum_filter,hh,hi,hw,OutVar.IsInner,weight]
    | z0 =>
      have hh (l : Term) : l.Contributes .z0 := by decide +revert
      simp [hh,sum_w,hi,hw,OutVar.IsInner]
  rw [Leaf.filter_contributes_eq_piFinset, ← prod_univ_sum _ (fun _ => weight z)]
  simp only [hg,prod_mul_distrib]
  rw [prod_ite_mem _ _ (fun _ => 1+9*z), prod_ite_mem _ _ (fun _ => z)]
  simp [h,card_compl]

def F (L m : ℕ) (y : ℝ) := (1+9*y)^L/y^(L-m)

variable (b : Layout L m) (t : ℕ) (z : ℝ)

theorem letter_mass (i : ℕ) (hi : i < (fromLayout b t).r) :
    z^(fromLayout b t).deg i * z^(L-m) = ∏ j, weight z (letter L m i j) := by
  have hm := b.hmL
  have h : (P0Levels (letter L m i)).card ≤ m := by
    have hi' : i < (alphabet L m).card := hi
    rw [letter,dif_pos hi']
    exact (mem_filter.mp ((alphabet L m).equivFin.symm ⟨i,hi'⟩).property).2
  let l := letter L m i
  have he : (fromLayout b t).deg i + (L-m) = ((P0Levels l)ᶜ).card := by
    simp [l,card_compl,fromLayout]; omega
  rw [← pow_add,he,← prod_const,← univ_inter (P0Levels l)ᶜ,← prod_ite_mem]
  apply prod_congr rfl
  intro j _
  simp [l,P0Levels,weight]

variable {z}
theorem mass (hz : 0 < z) :
    ∑ i ∈ range (fromLayout b t).r, z^(fromLayout b t).deg i ≤ F L m z := by
  rw [F,le_div_iff₀ (by positivity),sum_mul]
  calc _ = ∑ l ∈ alphabet L m, ∏ j, weight z (l j) :=
         (sum_congr rfl fun _ hi => letter_mass b t z _ (mem_range.mp hi)).trans
           (sum_letters L m (fun l => ∏ j, weight z (l j)))
       _ ≤ ∑ l : Leaf L, ∏ j, weight z (l j) := by
         exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
           prod_nonneg fun _ _ => by unfold weight;split <;> positivity
       _ = _ := by rw [← Fintype.prod_sum (fun _ : Fin L => weight z)];simp [sum_w]

theorem query_mass (hz : 0 < z) (u v : ℕ) :
    ∑ i ∈ (fromLayout b t).terms u v, z^(fromLayout b t).deg i = (1+9*z)^m := by
  apply mul_right_cancel₀ (show z^(L-m) ≠ 0 by positivity)
  rw [sum_mul]
  refine (sum_congr rfl fun _ hi => letter_mass b t z _ (mem_range.mp (mem_filter.mp hi).1)).trans ?_
  exact (sum_active b u v (fun l => ∏ j, weight z (l j))).trans
    (prod_w _ _ (card_innerSetO_outStrOfPos ..))
end ImprovedExponents.Power
