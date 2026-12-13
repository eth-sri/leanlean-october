module
public import DiscreteEnergyReproduction
public import MathCollab.Density.LargeValueDefinitions

/-! A separated-sampling estimate lifts to arbitrary differences. Where
there are too many copies of one difference we charge additive energy. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 2500000
open MathCollab.Density
open Filter MeasureTheory
open scoped ContDiff ComplexConjugate
namespace Montgomery.RationalMoment.RightDetector
open Finset

private theorem pack {ι : Type*} (S : Finset ι) (g : ι → ℝ) (f : ℝ → ℝ) {K : ℝ}
    (hc : ∀ s ∈ S, ((S.filter fun i => |g s-g i| ≤ 1).card:ℝ) ≤ K) :
    ∃ U : Finset ℝ, oneSeparated U ∧ (∀ u ∈ U, ∃ i ∈ S, g i = u) ∧
      (∑ s ∈ S, f (g s)) ≤ K*∑ u ∈ U, f u := by
  classical
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ s ∈ S, f (g s) ≤ 0
    · exact ⟨∅,by simp [oneSeparated],by simp,by simpa using sum_nonpos h⟩
    push Not at h
    obtain ⟨s,hs,hpos⟩ := h
    obtain ⟨a,ha,hm⟩ := S.exists_max_image (fun i => f (g i)) ⟨s,hs⟩
    let P i := |g a - g i| ≤ 1
    let R := S.filter fun i => ¬ P i
    have hr : R ⊆ S := filter_subset _ _
    have he : R ⊂ S := ⟨hr,fun he => (mem_filter.mp (he ha)).2 (by simp [P])⟩
    obtain ⟨U,hu,hg,hb⟩ := ih R he fun i hi => le_trans
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hr))) (hc i (hr hi))
    have hd (u) (h : u ∈ U) : 1 < |g a-u| := by
      obtain ⟨i,hi,rfl⟩ := hg u h
      exact lt_of_not_ge (mem_filter.mp hi).2
    refine ⟨insert (g a) U, ?_, ?_, ?_⟩
    · intro x hx y hy hne
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
      · contradiction
      · exact (hd y hy).le
      · rw [abs_sub_comm]; exact (hd x hx).le
      · exact hu x hx y hy hne
    · intro u h
      rcases mem_insert.mp h with rfl | hu
      · exact ⟨a,ha,rfl⟩
      obtain ⟨i,hi,hi'⟩ := hg u hu
      exact ⟨i,hr hi,hi'⟩
    · have ha' : g a ∉ U := fun h => (hd _ h).not_ge (by simp)
      rw [sum_insert ha',mul_add,← sum_filter_add_sum_filter_not S P]
      refine add_le_add ?_ hb
      apply (sum_le_sum (fun i hi => hm i (mem_filter.mp hi).1)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc a ha) (hpos.le.trans (hm s hs))

theorem pair_sample (W : Finset ℝ) {f : ℝ → ℝ} {L : ℝ}
    (hW : oneSeparated W) (hf : ∀ U : Finset ℝ, oneSeparated U → (∑ u ∈ U, f u) ≤ L) :
    (∑ t ∈ W, ∑ u ∈ W, f (t-u)) ≤ W.card*L := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  have h := hf (W.image (t - ·)) (by
    intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [show t-a-(t-b) = b-a by ring]
    exact hW b hb a ha (by rintro rfl; contradiction))
  rwa [sum_image (by intro x _ y _ hh; exact sub_right_inj.mp hh)] at h

theorem energy_sample (W : Finset ℝ) {f : ℝ → ℝ} {H K L : ℝ} (hk : 0 < K) (hh : 0 ≤ H)
    (hH : ∀ u, f u ≤ H) (hf : ∀ U : Finset ℝ, oneSeparated U → (∑ u ∈ U, f u) ≤ L) :
    (∑ t ∈ W, ∑ u ∈ W, f (t-u)) ≤ K*L+H/K*discreteAdditiveEnergy W := by
  let S := W ×ˢ W
  let g := fun i : ℝ × ℝ => i.1-i.2
  let D := fun s => ((S.filter fun i => |g s-g i| ≤ 1).card:ℝ)
  let P := fun s => D s ≤ K
  have he : (discreteAdditiveEnergy W:ℝ) = ∑ s ∈ S, D s := by
    rw [discrete_energy_fibers]
    simp only [S,D,g,card_eq_sum_ones,Nat.cast_sum,sum_filter,sum_product]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    conv_rhs => arg 2; ext; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => by ring_nf
  change (∑ t ∈ W, ∑ u ∈ W, f (g (t,u))) ≤ _
  rw [← sum_product',← sum_filter_add_sum_filter_not _ P,he]
  apply add_le_add
  · obtain ⟨U,hu,_,hb⟩ := pack (S.filter P) g f (K := K) fun s hs =>
      le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _))))
        (mem_filter.mp hs).2
    exact hb.trans (mul_le_mul_of_nonneg_left (hf U hu) hk.le)
  · rw [mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (by positivity) (Nat.cast_nonneg _)))
    intro i hi
    apply (hH _).trans
    simpa [hk.ne'] using mul_le_mul_of_nonneg_left (le_of_not_ge (mem_filter.mp hi).2)
      (show 0 ≤ H/K by positivity)

end Montgomery.RationalMoment.RightDetector
