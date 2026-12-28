module

public import OAI.NumberTheory.DirichletL.Detector.LocalSeries
public import OAI.NumberTheory.DirichletL.Detector.Euler

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

section
variable (f : ℕ → ℂ)

lemma hasSum_geometric_tail (a) (B V) (hV : ‖V‖<1)
    (hz : ∀ m, m<a → f m=0) (hf : ∀ n, f (n+a)=B*V^n) :
    HasSum f (B/(1-V)) := by
  simpa only [Finset.sum_eq_zero (fun i hi => hz i (Finset.mem_range.mp hi)), zero_add] using (show HasSum (fun n => f (n+a)) (B/(1-V)) by simpa only [hf, div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hV).mul_left B).sum_range_add

lemma tsum_two_of_rest_zero (hf : ∀ k, f (k+2)=0) :
    ∑' k, f k = f 0+f 1 := by
  rw [tsum_eq_sum (s := {0,1})]
  · simp
  · intro k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by grind)
    grind

end

variable (p : O) (hp : Prime p) [(Ideal.span {p} : Ideal O).IsMaximal]
  (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)

def principalInner (eta a X W V) (e l)  :=
  ∑' k : ℕ, ∑' m : ℕ, principalMarkedTerm p hp hg eta a X W V e l k m

include hc

variable (eta a X W V : ℂ)

omit hc in
lemma principalInner_two (e l) :
    principalInner p hp hg eta a X W V e l =
      ∑' m, principalMarkedTerm p hp hg eta a X W V e l 0 m +
      ∑' m, principalMarkedTerm p hp hg eta a X W V e l 1 m := by
  apply tsum_two_of_rest_zero
  intro k
  simp only [markedTerm_higher_outer p hp hg, tsum_zero]

section
variable (hV : ‖V‖<1) (r : ℕ)
include hV

lemma principalInner_squarefree :
    principalInner p hp hg eta a X W V 1 (2*r) =
      evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r *
        (-eta*X - eta*(Ideal.absNorm (Ideal.span {p}) -1)*X*W*V/(1-V)) := by
  rw [principalInner_two p hp hg, (show HasSum (fun m => principalMarkedTerm p hp hg eta a X W V 1 (2*r) 0 m) (evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r * (-eta*X)) by
      apply (hasSum_ite_eq r _).congr
      intro s
      apply Finset.sum_congr rfl
      intro m hmS
      dsimp only
      by_cases hm : m=r
      · subst m
        rw [ite_eq_left rfl, markedTerm_squarefree_boundary p hp hg hc]
      · rw [ite_eq_right hm, markedTerm_squarefree_boundary_off p hp hg hc _ _ _ _ _ _ _ hm]).tsum_eq,
    (show HasSum (fun m => principalMarkedTerm p hp hg eta a X W V 1 (2*r) 1 m) (evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r * (-eta*((Ideal.absNorm (Ideal.span {p}):ℂ)-1)*X*W*V) / (1-V)) by
        apply hasSum_geometric_tail _ _ _ V hV
        · exact markedTerm_squarefree_bulk_off p hp hg hc eta a X W V r
        · intro n
          rw [Nat.add_comm n (r+1), markedTerm_squarefree_bulk p hp hg hc, pow_succ]
          ring).tsum_eq]
  ring

lemma principalInner_even :
    principalInner p hp hg eta a X W V 0 (2*r+2) =
      evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r *
        (evenRatio (Ideal.absNorm (Ideal.span {p})) a X V *
          (1-(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)/(1-V) +
          W*evenRatio (Ideal.absNorm (Ideal.span {p})) a X V) := by
  rw [principalInner_two p hp hg, (show HasSum (fun m => principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 0 m) (evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r * (evenRatio (Ideal.absNorm (Ideal.span {p})) a X V * (1-(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)) / (1-V)) by
      apply hasSum_geometric_tail _ _ _ V hV
      · exact markedTerm_even_bulk_off p hp hg hc eta a X W V r
      · intro n
        rw [Nat.add_comm n (r+1), markedTerm_even_bulk p hp hg hc]
        ring).tsum_eq,
    (show HasSum (fun m => principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 1 m) (evenRatio (Ideal.absNorm (Ideal.span {p})) a X V ^ r * (W*evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) by
        apply (hasSum_ite_eq (r+1) _).congr
        intro s
        apply Finset.sum_congr rfl
        intro m hmS
        dsimp only
        by_cases hm : m=r+1
        · subst m
          rw [ite_eq_left rfl, markedTerm_even_kone p hp hg hc]
        · rw [ite_eq_right hm, markedTerm_even_kone_off p hp hg hc _ _ _ _ _ _ _ hm]).tsum_eq]
  ring

end

lemma principalInner_odd (e r) (he : e≤1) :
    principalInner p hp hg eta a X W V e (2*r+1) = 0 := by
  simp only [principalInner, markedTerm_odd p hp hg hc _ _ _ _ _ e r _ _ he, tsum_zero]

omit hc in
@[simp] lemma principalInner_zero :
    principalInner p hp hg eta a X W V 0 0 = 0 := by
  simp only [principalInner, markedTerm_zero_index p hp hg, tsum_zero]

lemma principalInner_even_hasSum (hV : ‖V‖<1)
    (hR : ‖evenRatio (Ideal.absNorm (Ideal.span {p})) a X V‖<1) :
    HasSum (fun l => principalInner p hp hg eta a X W V 0 l)
      ((evenRatio (Ideal.absNorm (Ideal.span {p})) a X V *
          (1-(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)/(1-V) +
          W*evenRatio (Ideal.absNorm (Ideal.span {p})) a X V) /
        (1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) := by
  let B := evenRatio (Ideal.absNorm (Ideal.span {p})) a X V *
          (1-(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)/(1-V) +
          W*evenRatio (Ideal.absNorm (Ideal.span {p})) a X V
  have he : HasSum (fun r => principalInner p hp hg eta a X W V 0 (2*r))
      (B/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) := by
    apply hasSum_geometric_tail _ 1 B _ hR
    · simp
    grind [principalInner_even]
  have ho : HasSum (fun r => principalInner p hp hg eta a X W V 0 (2*r+1)) 0 := by
    simp only [principalInner_odd p hp hg hc eta a X W V 0 _ (by omega)]
    exact hasSum_zero
  simpa only [add_zero, B] using he.even_add_odd ho

def principalMarkedSeries  :=
  ∑ e : Fin 2, ∑' l : ℕ, principalInner p hp hg eta a X W V e.val l

theorem principalMarkedSeries_eq (hV : ‖V‖<1)
    (hR : ‖evenRatio (Ideal.absNorm (Ideal.span {p})) a X V‖<1) :
    principalMarkedSeries p hp hg eta a X W V =
      markedFactor (evenRatio (Ideal.absNorm (Ideal.span {p})) a X V) V
        (Ideal.absNorm (Ideal.span {p}))⁻¹
        (eta*(Ideal.absNorm (Ideal.span {p}) -1)*X*W)
        (-eta*X+W*evenRatio (Ideal.absNorm (Ideal.span {p})) a X V) 1 := by
  unfold principalMarkedSeries
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  rw [(principalInner_even_hasSum p hp hg hc eta a X W V hV hR).tsum_eq,
    (show HasSum (fun l => principalInner p hp hg eta a X W V 1 l) ((-eta*X-eta*((Ideal.absNorm (Ideal.span {p}):ℂ)-1)*X*W*V/(1-V)) / (1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) by
        let B := -eta*X-eta*(Ideal.absNorm (Ideal.span {p}) -1)*X*W*V/(1-V)
        convert (show HasSum (fun r => principalInner p hp hg eta a X W V 1 (2*r)) ((1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)⁻¹ * B) by
            simpa only [principalInner_squarefree p hp hg hc eta a X W V hV, B] using
              (hasSum_geometric_of_norm_lt_one hR).mul_right B).even_add_odd (by
            simp only [principalInner_odd p hp hg hc eta a X W V 1 _ (by omega)]
            exact hasSum_zero) using 1
        ring).tsum_eq]
  unfold markedFactor
  ring
