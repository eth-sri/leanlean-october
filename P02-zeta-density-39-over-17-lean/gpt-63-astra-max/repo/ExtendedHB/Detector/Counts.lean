module
public import ExtendedHB.Detector.Cover
public import ExtendedHB.Detector.Sampling
public import GuthMaynard.Improvement.RealIntegerSource

@[expose] public section
noncomputable section
open MathCollab.Density MathCollab.Density.Stronger GuthMaynard.Improvement
open Filter Finset
namespace Montgomery.RationalMoment.RightDetector

/-- The only polynomial input needed to count actual short-detected zeros. -/
def PolyBound (σ a η p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, T^a ≤ (N:ℝ) → (N:ℝ) ≤ T^(3*a/2+η) →
    ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 1) → ∀ W : Finset ℝ, (∀ t ∈ W, t ∈ Set.Icc T (T+T)) →
    oneSeparated W → (∀ t ∈ W, (N:ℝ)^σ*T^(-2*η) ≤ ‖detectingPolynomial N b t‖) →
    (W.card:ℝ) ≤ C*T^p

theorem poly_of_bounded {σ a η p C : ℝ} (hC : 0 < C)
    (f : ∀ᶠ T : ℝ in atTop, ∀ N : ℝ, T^a ≤ N → N ≤ T^(3*a/2+η) →
      ∀ b : ℕ → ℂ, (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc T (T+T)) → oneSeparated W →
      (∀ t ∈ W, N^σ*T^(-2*η) ≤ ‖boundedPolynomial N b t‖) → (W.card:ℝ) ≤ C*T^p) :
    PolyBound σ a η p := by
  refine ⟨C,hC,?_⟩
  filter_upwards [f] with T h
  intro N hl hu b hb W hW hw hg
  apply h N hl hu b (fun n _ => hb n) W hW hw
  simpa only [← detectingPolynomial_eq_boundedPolynomial] using hg
def MeanBound (q p : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ W : Finset ℝ, (∀ t ∈ W, t ∈ Set.Icc T (T+T)) → oneSeparated W →
    (∀ t ∈ W, T^q ≤ weightedCriticalMean 128 t) → (W.card:ℝ) ≤ T^p

/-- Assemble the critical mean and polynomial estimates without dropping any
multiplicities. A power of T of arbitrarily small exponent pays for each of
the family size and passage to separated ordinates. -/
theorem density {σ a y δ η p q P : ℝ} (hs : 1/2 < σ) (hu : σ < 1) (ha : 0 < a) (ha' : a < 1)
    (hy : 0 < y) (hy' : y ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < η)
    (hw : Blocks σ a δ y) (poly : PolyBound σ a η p) (measure : MeanBound (y*(σ-1/2)-δ) q)
    (hp : p+2*η ≤ P) (hq : q+η ≤ P) (hP : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^P := by
  classical
  obtain ⟨C,hC,hpoly⟩ := poly
  apply zetaDensity_bound_of_eventual_slabs hP (by positivity : 0 < 1+C)
  filter_upwards [representatives hs.le he,cover hs hu ha ha' hy hy' hd hd' he hw,
    measure,hpoly,eventually_ge_atTop (1:ℝ)] with T h hc hm hf hT
  obtain ⟨W,hW,hw,hr,hcW⟩ := h
  obtain ⟨J,N,b,hJ,hh⟩ := hc
  let S := W.filter fun t => T^(y*(σ-1/2)-δ) ≤ weightedCriticalMean 128 t
  let U := fun i => W.filter (Detected σ a η T (N i) (b i))
  have ht : 0 < T := by linarith
  have hsep (V : Finset ℝ) (h : V ⊆ W) : oneSeparated V := fun t ht u hu => hW t (h ht) u (h hu)
  have hcover : W ⊆ S ∪ J.biUnion U := by
    intro t h
    obtain ⟨ρ,hρ,rfl⟩ := hr t h
    rcases hh ρ hρ with h'|⟨i,hi,h'⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨h,h'⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨h,h'⟩⟩)
  have hb (i) : ((U i).card:ℝ) ≤ C*T^p := by
    rcases (U i).eq_empty_or_nonempty with h|⟨t,h⟩
    · rw [h,card_empty,Nat.cast_zero]; positivity
    obtain ⟨hl,hu,hb,_⟩ := (mem_filter.mp h).2
    exact hf _ hl hu _ hb (U i) (fun t h => hw t (mem_filter.mp h).1)
      (hsep _ (filter_subset _ _)) (fun t h => (mem_filter.mp h).2.2.2.2)
  have hS := hm S (fun t h => hw t (mem_filter.mp h).1) (hsep _ (filter_subset _ _))
    (fun t h => (mem_filter.mp h).2)
  have hb' : (W.card:ℝ) ≤ T^q+T^η*(C*T^p) := calc
    _ ≤ (S.card:ℝ)+∑ i ∈ J, ((U i).card:ℝ) := by
      exact_mod_cast (card_le_card hcover).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    _ ≤ T^q+∑ _i ∈ J, C*T^p := add_le_add hS (sum_le_sum fun i _ => hb i)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
  calc
    _ ≤ T^η*(T^q+T^η*(C*T^p)) := hcW.trans (by gcongr)
    _ = T^(q+η)+C*T^(p+2*η) := by rw [two_mul,Real.rpow_add ht q,Real.rpow_add ht p,Real.rpow_add ht]; ring
    _ ≤ _ := by rw [add_mul,one_mul]; gcongr
end Montgomery.RationalMoment.RightDetector
