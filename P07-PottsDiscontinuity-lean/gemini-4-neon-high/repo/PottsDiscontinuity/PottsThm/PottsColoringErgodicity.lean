module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import PottsDiscontinuity.CorrLength.ConnectionEvents
public import PottsDiscontinuity.Duality.PercolationErgodicity
public import PottsDiscontinuity.Potts.ESCylinderLaw
public import PottsDiscontinuity.RCInfinite.Mixing

@[expose] public section

namespace PottsDiscontinuity.PottsThm

open Classical MeasureTheory Filter Topology Set
open PottsDiscontinuity PottsDiscontinuity.FK PottsDiscontinuity.Potts PottsDiscontinuity.RCInfinite
open scoped ENNReal symmDiff

noncomputable section

private abbrev spinShift {q : ℕ} (a : ℤ × ℤ) (σ : SpinSpace q) : SpinSpace q := fun x => σ (x + a)

private lemma measurable_spinShift {q : ℕ} (a : ℤ × ℤ) : Measurable (spinShift (q := q) a) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x + a)

private lemma spinCylinder_preimage_shift {q : ℕ} (a : ℤ × ℤ) (B : Finset (ℤ × ℤ)) (η : SpinSpace q) :
    spinShift a ⁻¹' spinCylinder q B η = spinCylinder q (B.image (· + a)) (fun x => η (x - a)) := by
  ext σ; simp only [mem_preimage, spinCylinder, mem_ofPred_eq, Finset.mem_image]
  exact ⟨by rintro h _ ⟨y, hy, rfl⟩; simpa [spinShift] using h y hy,
    fun h y hy => by simpa [spinShift] using h (y + a) ⟨y, hy, rfl⟩⟩

private lemma spinCylinder_inter_disjoint {q : ℕ} {A B : Finset (ℤ × ℤ)} (hdisj : Disjoint A B)
    (ξ η : SpinSpace q) :
    spinCylinder q A ξ ∩ spinCylinder q B η =
      spinCylinder q (A ∪ B) (fun x => if x ∈ A then ξ x else η x) := by
  ext σ; simp only [mem_inter_iff, spinCylinder, mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨hA, hB⟩ x (hx | hx)
    · simp [hx, hA x hx]
    · simp [Finset.disjoint_right.mp hdisj hx, hB x hx]
  · intro h
    exact ⟨fun x hx => by simpa [hx] using h x (Or.inl hx),
      fun x hx => by simpa [Finset.disjoint_right.mp hdisj hx] using h x (Or.inr hx)⟩

private lemma spinCylinder_measurable {q : ℕ} (A : Finset (ℤ × ℤ)) (ξ : SpinSpace q) :
    MeasurableSet (spinCylinder q A ξ) := (spinCylinder_isClopen q A ξ).isOpen.measurableSet

private lemma eventually_disjoint_translate (A B : Finset (ℤ × ℤ)) :
    ∀ᶠ a : ℤ × ℤ in cofinite, Disjoint A (B.image (· + a)) := by
  refine Filter.mem_cofinite.mpr (((A.product B).finite_toSet.image (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1 - p.2)).subset ?_)
  intro a ha; simp only [mem_compl_iff, mem_ofPred_eq, Finset.not_disjoint_iff, Finset.mem_image] at ha
  obtain ⟨x, hxA, y, hyB, hxy⟩ := ha
  refine ⟨(x, y), Finset.mem_product.mpr ⟨hxA, hyB⟩, ?_⟩
  have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
  exact Prod.ext (by dsimp at h1 ⊢; omega) (by dsimp at h2 ⊢; omega)

private def shiftFinsetEquiv (A : Finset (ℤ × ℤ)) (a : ℤ × ℤ) : ↥A ≃ ↥(A.image (· + a)) where
  toFun x := ⟨x.1 + a, Finset.mem_image_of_mem _ x.2⟩
  invFun y := ⟨y.1 - a, by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.1 a)
  right_inv y := Subtype.ext (sub_add_cancel y.1 a)

private def sumEquivUnion {A B : Finset (ℤ × ℤ)} {a : ℤ × ℤ} (ha : Disjoint A (B.image (· + a))) :
    ↥A ⊕ ↥B ≃ ↥(A ∪ B.image (· + a)) where
  toFun := Sum.elim (fun x => ⟨x.1, Finset.mem_union_left _ x.2⟩)
    (fun y => ⟨y.1 + a, Finset.mem_union_right _ (Finset.mem_image_of_mem _ y.2)⟩)
  invFun z := if hz : z.1 ∈ A then Sum.inl ⟨z.1, hz⟩ else
    Sum.inr ⟨z.1 - a, by
      obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp ((Finset.mem_union.mp z.2).resolve_left hz)
      simpa [← hyz] using hy⟩
  left_inv := fun
    | Sum.inl x => by simp [x.2]
    | Sum.inr y => by simp [Finset.disjoint_right.mp ha (Finset.mem_image_of_mem _ y.2)]
  right_inv z := by
    by_cases hz : z.1 ∈ A <;> [simp [hz]; (simp only [hz, dite_false, Sum.elim_inr]; exact Subtype.ext (sub_add_cancel z.1 a))]

/-! ### Part 1: Mixing on finite spin cylinders implies translation ergodicity -/

private lemma mixing_cylinders_implies_ergodic {q : ℕ} (hq : 2 ≤ q) (μ : Measure (SpinSpace q))
    [IsProbabilityMeasure μ]
    (hinv : ∀ a : ℤ × ℤ, μ.map (spinShift a) = μ)
    (hmix : ∀ (A B : Finset (ℤ × ℤ)) (ξ η : SpinSpace q),
      Tendsto (fun a : ℤ × ℤ => μ.real (spinCylinder q A ξ ∩ spinShift a ⁻¹' spinCylinder q B η))
        cofinite (𝓝 (μ.real (spinCylinder q A ξ) * μ.real (spinCylinder q B η)))) :
    IsTranslationErgodic μ := by
  refine ⟨hinv, fun E hE hEinv => ?_⟩
  have : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  let c₀ : Set.Icc 1 q := Classical.arbitrary _
  let cylRing : Set (Set (SpinSpace q)) :=
    {S | ∃ F : Finset (ℤ × ℤ), ∀ σ τ : SpinSpace q, (∀ x ∈ F, σ x = τ x) → (σ ∈ S ↔ τ ∈ S)}
  have hRing : IsSetRing cylRing :=
    { empty_mem := ⟨∅, fun _ _ _ => Iff.rfl⟩
      union_mem := fun _ _ ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F ∪ G, fun σ τ h =>
        or_congr (hF σ τ fun x hx => h x (Finset.mem_union_left _ hx))
          (hG σ τ fun x hx => h x (Finset.mem_union_right _ hx))⟩
      sdiff_mem := fun _ _ ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F ∪ G, fun σ τ h =>
        and_congr (hF σ τ fun x hx => h x (Finset.mem_union_left _ hx))
          (not_congr (hG σ τ fun x hx => h x (Finset.mem_union_right _ hx)))⟩ }
  have hCyl_decomp : ∀ {S : Set (SpinSpace q)} {F : Finset (ℤ × ℤ)},
      (∀ σ τ, (∀ x ∈ F, σ x = τ x) → (σ ∈ S ↔ τ ∈ S)) →
      ∃ T : Finset (↥F → Set.Icc 1 q),
        S = ⋃ f ∈ T, spinCylinder q F (fun x => if hx : x ∈ F then f ⟨x, hx⟩ else c₀) := by
    intro S F hF
    let extF : (↥F → Set.Icc 1 q) → SpinSpace q := fun f x => if hx : x ∈ F then f ⟨x, hx⟩ else c₀
    refine ⟨Finset.univ.filter (fun f => extF f ∈ S), ?_⟩
    ext σ; simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, spinCylinder, mem_ofPred_eq]
    exact ⟨fun hσ => ⟨fun x => σ x.1, (hF σ (extF fun x => σ x.1) fun x hx => by simp [extF, hx]).mp hσ,
        fun x hx => by simp [hx]⟩,
      fun ⟨f, hfS, hσ⟩ => (hF (extF f) σ fun x hx => (hσ x hx).symm).mp hfS⟩
  have hCyl_meas : ∀ S ∈ cylRing, MeasurableSet S := fun S ⟨F, hF⟩ =>
    let ⟨T, hT⟩ := hCyl_decomp hF; hT ▸ Finset.measurableSet_biUnion T fun _ _ => spinCylinder_measurable F _
  have hGen : (inferInstance : MeasurableSpace (SpinSpace q)) = MeasurableSpace.generateFrom cylRing :=
    le_antisymm (iSup_le fun x => MeasurableSpace.comap_le_iff_le_map.2 fun _ _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨{x}, fun σ τ h => by simp [mem_preimage, h x (Finset.mem_singleton_self x)]⟩)
      (MeasurableSpace.generateFrom_le hCyl_meas)
  have hRing_mix : ∀ S ∈ cylRing,
      Tendsto (fun a : ℤ × ℤ => μ.real (S ∩ spinShift a ⁻¹' S)) cofinite (𝓝 (μ.real S * μ.real S)) := by
    rintro S ⟨F, hF⟩; obtain ⟨T, hS⟩ := hCyl_decomp hF
    let cyl : (↥F → Set.Icc 1 q) → Set (SpinSpace q) :=
      fun f => spinCylinder q F (fun x => if hx : x ∈ F then f ⟨x, hx⟩ else c₀)
    have hdisj : PairwiseDisjoint (T : Set _) cyl := fun f _ g _ hfg => Set.disjoint_left.mpr fun σ hf hg =>
      hfg (funext fun x => by have := (hf x.1 x.2).symm.trans (hg x.1 x.2); simpa [x.2] using this)
    have hμS : μ.real S = ∑ f ∈ T, μ.real (cyl f) := by
      rw [hS, measureReal_biUnion_finset hdisj fun f _ => spinCylinder_measurable F _]
    have hμinter : ∀ a : ℤ × ℤ, μ.real (S ∩ spinShift a ⁻¹' S) =
        ∑ f ∈ T, ∑ g ∈ T, μ.real (cyl f ∩ spinShift a ⁻¹' cyl g) := fun a => by
      have h1 : S ∩ spinShift a ⁻¹' S = ⋃ f ∈ T, ⋃ g ∈ T, (cyl f ∩ spinShift a ⁻¹' cyl g) := by
        rw [hS]; ext σ; simp only [cyl, mem_inter_iff, mem_preimage, mem_iUnion]; tauto
      rw [h1, measureReal_biUnion_finset (fun f hf g hg hfg => (hdisj hf hg hfg).mono
            (iUnion₂_subset fun _ _ => inter_subset_left) (iUnion₂_subset fun _ _ => inter_subset_left))
          (fun f _ => Finset.measurableSet_biUnion T fun g _ =>
            (spinCylinder_measurable F _).inter (measurable_spinShift a (spinCylinder_measurable F _)))
          (fun _ _ => measure_ne_top μ _)]
      exact Finset.sum_congr rfl fun f _ => measureReal_biUnion_finset
        (fun g hg h hh hgh => ((hdisj hg hh hgh).preimage (spinShift a)).mono inter_subset_right inter_subset_right)
        (fun g _ => (spinCylinder_measurable F _).inter (measurable_spinShift a (spinCylinder_measurable F _)))
        (fun _ _ => measure_ne_top μ _)
    simp_rw [hμinter, hμS, Finset.sum_mul, Finset.mul_sum]
    exact tendsto_finsetSum T fun f _ => tendsto_finsetSum T fun g _ => hmix F F _ _
  have hEq : μ.real E = μ.real E * μ.real E := by
    by_contra hne
    set ε : ℝ := |μ.real E - μ.real E * μ.real E| / 8
    have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    obtain ⟨C, hCmem, hCerr⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ) hRing
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr ⟨∅, fun _ _ _ => Iff.rfl⟩, by simp⟩
      hGen hE (ENNReal.ofReal_pos.mpr hε)
    have hCerrR : μ.real (E ∆ C) < ε := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (symmDiff_comm C E ▸ hCerr)
      rwa [ENNReal.toReal_ofReal hε.le] at h1
    have habs : ∀ A B : Set (SpinSpace q), |μ.real A - μ.real B| ≤ μ.real (A ∆ B) := fun A B => by
      have h1 : μ.real A ≤ μ.real B + μ.real (A ∆ B) := (measureReal_mono fun x hx => by
        by_cases h : x ∈ B <;> [exact Or.inl h; exact Or.inr (Or.inl ⟨hx, h⟩)]).trans (measureReal_union_le _ _)
      have h2 : μ.real B ≤ μ.real A + μ.real (A ∆ B) := (measureReal_mono fun x hx => by
        by_cases h : x ∈ A <;> [exact Or.inl h; exact Or.inr (Or.inr ⟨hx, h⟩)]).trans (measureReal_union_le _ _)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hdiff : ∀ a : ℤ × ℤ, |μ.real E - μ.real (C ∩ spinShift a ⁻¹' C)| ≤ 2 * μ.real (E ∆ C) := fun a => by
      have h1 : E ∩ spinShift a ⁻¹' E = E := by rw [hEinv a, Set.inter_self]
      have hshift : μ.real (spinShift a ⁻¹' (E ∆ C)) = μ.real (E ∆ C) := by
        simp only [Measure.real]; rw [← Measure.map_apply (measurable_spinShift a) (hE.symmDiff (hCyl_meas C hCmem)), hinv a]
      have hsub : (E ∩ spinShift a ⁻¹' E) ∆ (C ∩ spinShift a ⁻¹' C) ⊆ (E ∆ C) ∪ spinShift a ⁻¹' (E ∆ C) := fun σ hσ => by
        simp only [mem_symmDiff, mem_inter_iff, mem_union, mem_preimage] at hσ ⊢; tauto
      have h0 := habs (E ∩ spinShift a ⁻¹' E) (C ∩ spinShift a ⁻¹' C)
      rw [h1] at h0 hsub
      linarith [h0, measureReal_mono hsub (measure_ne_top μ _),
        measureReal_union_le (μ := μ) (E ∆ C) (spinShift a ⁻¹' (E ∆ C))]
    have hlim : |μ.real E - μ.real C * μ.real C| ≤ 2 * μ.real (E ∆ C) :=
      le_of_tendsto ((tendsto_const_nhds.sub (hRing_mix C hCmem)).abs) (Eventually.of_forall hdiff)
    have hle1 : ∀ S : Set (SpinSpace q), μ.real S ≤ 1 := fun S =>
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := S))
    have hsq : |μ.real C * μ.real C - μ.real E * μ.real E| ≤ 2 * μ.real (E ∆ C) := by
      have h2 : |μ.real C + μ.real E| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]; linarith [hle1 C, hle1 E]
      calc |μ.real C * μ.real C - μ.real E * μ.real E|
          = |μ.real C + μ.real E| * |μ.real E - μ.real C| := by
            rw [← abs_mul, show μ.real C * μ.real C - μ.real E * μ.real E =
              -((μ.real C + μ.real E) * (μ.real E - μ.real C)) by ring, abs_neg]
        _ ≤ 2 * μ.real (E ∆ C) := mul_le_mul h2 (habs E C) (abs_nonneg _) (by norm_num)
    dsimp [ε] at hε hCerrR
    linarith [abs_sub_le (μ.real E) (μ.real C * μ.real C) (μ.real E * μ.real E)]
  rcases mul_eq_zero.mp (show μ.real E * (1 - μ.real E) = 0 by linarith) with h0 | h1
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top μ E))
  · right
    have hμE : μ E = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), show (μ E).toReal = 1 by change μ.real E = 1; linarith, ENNReal.ofReal_one]
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa [hμE] using measure_add_measure_compl (μ := μ) hE)

/-! ### Part 2: Graph translation, finite-partition integrals & partition mixing -/

private lemma reachable_edgeTranslate_iff (a x y : ℤ × ℤ) (ω : LatticeConfiguration) :
    (rcInfiniteOpenGraph (edgeTranslate (-a) ω)).Reachable x y ↔
      (rcInfiniteOpenGraph ω).Reachable (x + a) (y + a) := by
  have h := (CorrLength.rcInfiniteOpenGraphTranslationIso (-a) ω).reachable_iff (u := x + a) (v := y + a)
  have h1 : ∀ z : ℤ × ℤ, (CorrLength.rcInfiniteOpenGraphTranslationIso (-a) ω) (z + a) = z := fun z =>
    Prod.ext (by change z.1 + a.1 + -a.1 = z.1; omega) (by change z.2 + a.2 + -a.2 = z.2; omega)
  rwa [h1 x, h1 y] at h

private lemma clusterIsInfinite_edgeTranslate_iff (a x : ℤ × ℤ) (ω : LatticeConfiguration) :
    clusterIsInfinite (rcInfiniteOpenGraph (edgeTranslate (-a) ω)) x ↔
      clusterIsInfinite (rcInfiniteOpenGraph ω) (x + a) := by
  unfold clusterIsInfinite
  have heq : {y | (rcInfiniteOpenGraph ω).Reachable (x + a) y} =
      (fun y => y + a) '' {y | (rcInfiniteOpenGraph (edgeTranslate (-a) ω)).Reachable x y} := by
    ext z; simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun hz => ⟨z - a, by rwa [reachable_edgeTranslate_iff, sub_add_cancel], sub_add_cancel z a⟩,
      fun ⟨y, hy, hyz⟩ => hyz ▸ (reachable_edgeTranslate_iff a x y ω).mp hy⟩
  rw [heq]; exact (Set.infinite_image_iff fun _ _ _ _ h => add_right_cancel h).symm

private lemma indicator_sum_eq {α β : Type*} [Fintype α] (P : β → α) (K : α → ℝ) (x : β) :
    K (P x) = ∑ a : α, Set.indicator {y | P y = a} (fun _ => K a) x := by
  rw [Finset.sum_eq_single (P x)]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma integrable_of_partition {α : Type*} [Finite α]
    (φ : Measure LatticeConfiguration) [IsProbabilityMeasure φ]
    (P : LatticeConfiguration → α) (hP : ∀ a, MeasurableSet {ω | P ω = a}) (K : α → ℝ) :
    Integrable (fun ω => K (P ω)) φ := by
  let _ := Fintype.ofFinite α
  rw [show (fun ω => K (P ω)) = _ from funext (indicator_sum_eq P K)]
  exact integrable_finsetSum _ fun a _ => (integrable_const _).indicator (hP a)

private lemma partitionExpectation_eq_integral {ι : Type*} [Fintype ι]
    (φ : Measure LatticeConfiguration) [IsProbabilityMeasure φ]
    (P : LatticeConfiguration → Setoid ι) (hP : ∀ R, MeasurableSet {ω | P ω = R}) (K : Setoid ι → ℝ) :
    partitionExpectation φ P K = ∫ ω, K (P ω) ∂φ := by
  let _ : Fintype (Setoid ι) := Fintype.ofFinite _
  rw [show (fun ω => K (P ω)) = _ from funext (indicator_sum_eq P K),
    integral_finsetSum _ fun R _ => (integrable_const _).indicator (hP R)]
  exact Finset.sum_congr rfl fun R _ => by rw [integral_indicator_const _ (hP R), smul_eq_mul]

private lemma partitionExpectation_comp_edgeTranslate {ι : Type*} [Fintype ι]
    (φ : Measure LatticeConfiguration) [IsProbabilityMeasure φ]
    (hφ : ∀ a, φ.map (edgeTranslate a) = φ) (a : ℤ × ℤ)
    (P : LatticeConfiguration → Setoid ι) (hP : ∀ R, MeasurableSet {ω | P ω = R}) (K : Setoid ι → ℝ) :
    ∫ ω, K (P (edgeTranslate (-a) ω)) ∂φ = partitionExpectation φ P K := by
  let _ : Fintype (Setoid ι) := Fintype.ofFinite _
  rw [show (fun ω => K (P (edgeTranslate (-a) ω))) = _ from
      funext (indicator_sum_eq (fun ω => P (edgeTranslate (-a) ω)) K),
    integral_finsetSum _ fun R _ => (integrable_const _).indicator (edgeTranslate_measurable (-a) (hP R))]
  exact Finset.sum_congr rfl fun R _ => by
    rw [show {y | P (edgeTranslate (-a) y) = R} = edgeTranslate (-a) ⁻¹' {y | P y = R} from rfl,
      integral_indicator_const _ (edgeTranslate_measurable (-a) (hP R)), smul_eq_mul, Measure.real,
      ← Measure.map_apply (edgeTranslate_measurable (-a)) (hP R), hφ (-a), ← Measure.real]

private lemma measurableSet_infiniteFreePartition_eq {ι : Type*} [Fintype ι] (v : ι → ℤ × ℤ) (R : Setoid ι) :
    MeasurableSet {ω | infiniteFreePartition v ω = R} := by
  rw [partition_eq_event]
  refine booleanEventPattern_measurable _ (fun z => ?_) _ _
  rw [show {ω | infiniteFreePartition v ω z.1 z.2} = infiniteFreeDataEvent {(v z.1, v z.2)} from by
      ext ω; simp [infiniteFreeDataEvent]; rfl, ← iUnion_freeDataEvent]
  exact MeasurableSet.iUnion fun n => (freeDataEvent_isClopen n _).isOpen.measurableSet

private lemma measurableSet_infiniteWiredPartition_eq {ι : Type*} [Fintype ι]
    (v : ι → Option (ℤ × ℤ)) (R : Setoid ι) :
    MeasurableSet {ω | infiniteWiredPartition v ω = R} := by
  rw [partition_eq_event]
  refine booleanEventPattern_measurable _ (fun z => ?_) _ _
  rw [show {ω | infiniteWiredPartition v ω z.1 z.2} = infiniteMergedDataEvent {(v z.1, v z.2)} from by
      ext ω; simp [infiniteMergedDataEvent]; rfl, ← iInter_wiredDataEvent]
  exact MeasurableSet.iInter fun n => (wiredDataEvent_isClopen n _).isOpen.measurableSet

private lemma tendsto_finite_bridge_zero (φ : Measure LatticeConfiguration) [IsProbabilityMeasure φ]
    (x y : ℤ × ℤ) :
    Tendsto (fun a : ℤ × ℤ => φ.real {ω | ¬ clusterIsInfinite (rcInfiniteOpenGraph ω) x ∧
        (rcInfiniteOpenGraph ω).Reachable x (y + a)}) cofinite (𝓝 0) := by
  have hE_meas : ∀ n : ℕ, MeasurableSet {ω | clusterEscapesBox (rcInfiniteOpenGraph ω) n x} := fun n => by
    rw [show {ω | clusterEscapesBox (rcInfiniteOpenGraph ω) n x} =
        ⋃ z : {z : ℤ × ℤ // z ∉ box n}, infiniteFreeDataEvent {(x, z.1)} from by
      ext ω; simp [clusterEscapesBox, infiniteFreeDataEvent]]
    exact MeasurableSet.iUnion fun z => by
      rw [← iUnion_freeDataEvent]
      exact MeasurableSet.iUnion fun m => (freeDataEvent_isClopen m _).isOpen.measurableSet
  have hI_meas : MeasurableSet {ω | clusterIsInfinite (rcInfiniteOpenGraph ω) x} := by
    rw [show {ω | clusterIsInfinite (rcInfiniteOpenGraph ω) x} =
        ⋂ n : ℕ, {ω | clusterEscapesBox (rcInfiniteOpenGraph ω) n x} from by
      ext ω; simp [clusterIsInfinite_iff_escapes]]
    exact MeasurableSet.iInter hE_meas
  let D : ℕ → Set LatticeConfiguration := fun n =>
    {ω | ¬ clusterIsInfinite (rcInfiniteOpenGraph ω) x ∧ clusterEscapesBox (rcInfiniteOpenGraph ω) n x}
  have hD_anti : Antitone D := fun m n hmn ω ⟨hfin, z, hz, hxz⟩ =>
    ⟨hfin, z, fun hm => hz (by simp only [box, Finset.mem_product, Finset.mem_Icc] at hm ⊢; omega), hxz⟩
  have hD_empty : (⋂ n, D n) = ∅ := by
    ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, D, mem_ofPred_eq]
    by_cases h : clusterIsInfinite (rcInfiniteOpenGraph ω) x
    · exact ⟨0, fun h' => h'.1 h⟩
    · rw [clusterIsInfinite_iff_escapes] at h; push Not at h
      obtain ⟨n, hn⟩ := h; exact ⟨n, fun h' => hn h'.2⟩
  have hD_lim : Tendsto (fun n => φ.real (D n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := φ) (s := D)
      (fun n => (hI_meas.compl.inter (hE_meas n)).nullMeasurableSet) hD_anti ⟨0, measure_ne_top φ _⟩
    rw [hD_empty, measure_empty] at h
    simpa [Measure.real, Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hD_lim ε hε
  have hfin : {a : ℤ × ℤ | y + a ∉ box n}ᶜ.Finite := by
    rw [show {a : ℤ × ℤ | y + a ∉ box n}ᶜ = (fun a => y + a) ⁻¹' (box n : Set (ℤ × ℤ)) by ext; simp]
    exact (box n).finite_toSet.preimage fun _ _ _ _ h => add_left_cancel h
  filter_upwards [Filter.mem_cofinite.mpr hfin] with a ha
  have hDn := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hDn ⊢
  have hsub : {ω | ¬ clusterIsInfinite (rcInfiniteOpenGraph ω) x ∧ (rcInfiniteOpenGraph ω).Reachable x (y + a)} ⊆ D n :=
    fun ω ⟨hfin, hxy⟩ => ⟨hfin, y + a, ha, hxy⟩
  exact (measureReal_mono hsub (measure_ne_top φ _)).trans_lt hDn

private lemma partition_mixing_step {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (φ : Measure LatticeConfiguration) [IsProbabilityMeasure φ] (hφ : IsEdgeTranslationMixing φ)
    (P₁ : LatticeConfiguration → Setoid ι₁) (P₂ : LatticeConfiguration → Setoid ι₂)
    (hP₁ : ∀ R, MeasurableSet {ω | P₁ ω = R}) (hP₂ : ∀ R, MeasurableSet {ω | P₂ ω = R})
    (K₁ : Setoid ι₁ → ℝ) (K₂ : Setoid ι₂ → ℝ)
    (hK₁ : ∀ R, 0 ≤ K₁ R ∧ K₁ R ≤ 1) (hK₂ : ∀ R, 0 ≤ K₂ R ∧ K₂ R ≤ 1)
    (F : ℤ × ℤ → LatticeConfiguration → ℝ)
    (hF_int : ∀ᶠ a in cofinite, Integrable (F a) φ)
    (hF_bd : ∀ᶠ a in cofinite, ∀ ω, 0 ≤ F a ω ∧ F a ω ≤ 1)
    (Good : ℤ × ℤ → Set LatticeConfiguration)
    (hGood_lim : Tendsto (fun a => φ.real (Good a)ᶜ) cofinite (𝓝 0))
    (hGood_eq : ∀ᶠ a in cofinite, ∀ ω ∈ Good a, F a ω = K₁ (P₁ ω) * K₂ (P₂ (edgeTranslate (-a) ω))) :
    Tendsto (fun a => ∫ ω, F a ω ∂φ) cofinite
      (𝓝 (partitionExpectation φ P₁ K₁ * partitionExpectation φ P₂ K₂)) := by
  let _ : Fintype (Setoid ι₁) := Fintype.ofFinite _
  let _ : Fintype (Setoid ι₂) := Fintype.ofFinite _
  let G : ℤ × ℤ → LatticeConfiguration → ℝ := fun a ω => K₁ (P₁ ω) * K₂ (P₂ (edgeTranslate (-a) ω))
  have hP12 : ∀ a (p : Setoid ι₁ × Setoid ι₂),
      MeasurableSet {ω | (P₁ ω, P₂ (edgeTranslate (-a) ω)) = p} := fun a ⟨R₁, R₂⟩ => by
    simpa [Prod.ext_iff, Set.ofPred_and] using (hP₁ R₁).inter (edgeTranslate_measurable (-a) (hP₂ R₂))
  have hG_int : ∀ a, Integrable (G a) φ := fun a =>
    integrable_of_partition φ (fun ω => (P₁ ω, P₂ (edgeTranslate (-a) ω))) (hP12 a) (fun p => K₁ p.1 * K₂ p.2)
  have hG_val : ∀ a, ∫ ω, G a ω ∂φ = ∑ p : Setoid ι₁ × Setoid ι₂,
      φ.real ({ω | P₁ ω = p.1} ∩ edgeTranslate (-a) ⁻¹' {ω | P₂ ω = p.2}) * (K₁ p.1 * K₂ p.2) := fun a => by
    rw [show G a = _ from funext (indicator_sum_eq (fun ω => (P₁ ω, P₂ (edgeTranslate (-a) ω))) (fun p => K₁ p.1 * K₂ p.2)),
      integral_finsetSum _ fun p _ => (integrable_const _).indicator (hP12 a p)]
    refine Finset.sum_congr rfl fun ⟨R₁, R₂⟩ _ => ?_
    rw [integral_indicator_const _ (hP12 a (R₁, R₂)), smul_eq_mul]
    congr 2; ext ω; simp [Prod.ext_iff]
  have hG_lim : Tendsto (fun a => ∫ ω, G a ω ∂φ) cofinite
      (𝓝 (partitionExpectation φ P₁ K₁ * partitionExpectation φ P₂ K₂)) := by
    simp_rw [hG_val]
    have hprod : partitionExpectation φ P₁ K₁ * partitionExpectation φ P₂ K₂ =
        ∑ p : Setoid ι₁ × Setoid ι₂, (φ.real {ω | P₁ ω = p.1} * φ.real {ω | P₂ ω = p.2}) * (K₁ p.1 * K₂ p.2) := by
      rw [Fintype.sum_prod_type]; unfold partitionExpectation; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun R₁ _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun R₂ _ => by ring
    rw [hprod]
    exact tendsto_finsetSum _ fun p _ =>
      ((hφ.2 _ _ (hP₁ p.1) (hP₂ p.2)).comp (Equiv.neg (ℤ × ℤ)).injective.tendsto_cofinite).mul_const _
  have hdiff_lim : Tendsto (fun a => (∫ ω, F a ω ∂φ) - ∫ ω, G a ω ∂φ) cofinite (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hGood_lim.const_mul (2 : ℝ))
    filter_upwards [hF_int, hF_bd, hGood_eq] with a hFi hFb hGe
    rw [← integral_sub hFi (hG_int a)]
    have hmeas_c := measurableSet_toMeasurable φ (Good a)ᶜ
    have hle : ‖∫ ω, (F a ω - G a ω) ∂φ‖ ≤ ∫ ω, Set.indicator (toMeasurable φ (Good a)ᶜ) (fun _ => (2 : ℝ)) ω ∂φ :=
      (norm_integral_le_integral_norm _).trans <|
        integral_mono (hFi.sub (hG_int a)).norm ((integrable_const 2).indicator hmeas_c) fun ω => by
          by_cases h : ω ∈ Good a
          · rw [hGe ω h, sub_self, norm_zero]; exact Set.indicator_nonneg (fun _ _ => by norm_num) _
          · rw [Set.indicator_of_mem (subset_toMeasurable φ _ h), Real.norm_eq_abs, abs_le]
            have hG0 : 0 ≤ G a ω := mul_nonneg (hK₁ _).1 (hK₂ _).1
            have hG1 : G a ω ≤ 1 := by nlinarith [(hK₁ (P₁ ω)).1, (hK₁ (P₁ ω)).2, (hK₂ (P₂ (edgeTranslate (-a) ω))).1, (hK₂ (P₂ (edgeTranslate (-a) ω))).2]
            constructor <;> linarith [(hFb ω).1, (hFb ω).2]
    rwa [integral_indicator_const _ hmeas_c, smul_eq_mul, Measure.real, measure_toMeasurable, mul_comm] at hle
  simpa using hdiff_lim.add hG_lim

/-! ### Part 3: Combinatorial congruence & factorization for cluster probabilities -/

private lemma inv_pow_bounds {C : Type*} [Finite C] (n : ℕ) :
    0 ≤ ((Nat.card C : ℝ) ^ n)⁻¹ ∧ ((Nat.card C : ℝ) ^ n)⁻¹ ≤ 1 := by
  by_cases hC : Nat.card C = 0
  · cases Nat.eq_zero_or_pos n with
    | inl h => simp [h]
    | inr h => simp [hC, zero_pow h.ne']
  · exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hC))⟩

private lemma clusterCylinderProbability_bounds {V A C : Type*} [Finite V] [Finite C]
    (R : Setoid V) (v : A → V) (ξ : A → C) :
    0 ≤ clusterCylinderProbability R v ξ ∧ clusterCylinderProbability R v ξ ≤ 1 := by
  unfold clusterCylinderProbability; split_ifs <;> [exact inv_pow_bounds _; exact ⟨le_rfl, zero_le_one⟩]

private lemma pinnedClusterCylinderProbability_bounds {V A C : Type*} [Finite V] [Finite C]
    (R : Setoid V) (v : A → V) (ξ : A → C) (g : V) (i : C) :
    0 ≤ pinnedClusterCylinderProbability R v ξ g i ∧ pinnedClusterCylinderProbability R v ξ g i ≤ 1 := by
  unfold pinnedClusterCylinderProbability; split_ifs <;> [exact inv_pow_bounds _; exact ⟨le_rfl, zero_le_one⟩]

private lemma clusterCylinderProbability_congr {α β C : Type} [Finite α] [Finite β] [Finite C]
    (e : α ≃ β) (R : Setoid α) (S : Setoid β) (hrel : ∀ x y, S (e x) (e y) ↔ R x y)
    (ξ : α → C) (η : β → C) (hξη : ∀ x, η (e x) = ξ x) :
    clusterCylinderProbability S id η = clusterCylinderProbability R id ξ := by
  have hcard : observedClassCount S id = observedClassCount R id :=
    Nat.card_congr (Quotient.congr e.symm fun u v => by simpa [Setoid.comap] using hrel (e.symm u) (e.symm v))
  have hker : (S.comap id ≤ Setoid.ker η) ↔ (R.comap id ≤ Setoid.ker ξ) :=
    ⟨fun h x y hxy => by simpa [Setoid.ker, hξη] using h ((hrel x y).mpr hxy),
     fun h u v huv => by
       have := h ((hrel (e.symm u) (e.symm v)).mp (by simpa using huv))
       have h1 := hξη (e.symm u); have h2 := hξη (e.symm v); simp at h1 h2; simpa [Setoid.ker, h1, h2] using this⟩
  simp only [clusterCylinderProbability, hker, hcard]

private lemma markedMap_some_none_id {α : Type} (u : Option α) : markedMap some none u = u := by
  cases u <;> rfl

private lemma comap_markedMap_id {α : Type} (R : Setoid (Option α)) :
    R.comap (markedMap some none) = R :=
  Setoid.ext fun u v => by change R (markedMap some none u) (markedMap some none v) ↔ R u v; simp [markedMap_some_none_id]

private lemma pinnedClusterCylinderProbability_congr {α β C : Type} [Finite α] [Finite β] [Finite C]
    (e : α ≃ β) (R : Setoid (Option α)) (S : Setoid (Option β))
    (hrel : ∀ u v, S (Equiv.optionCongr e u) (Equiv.optionCongr e v) ↔ R u v)
    (ξ : α → C) (η : β → C) (hξη : ∀ x, η (e x) = ξ x) (c₀ : C) :
    pinnedClusterCylinderProbability S some η none c₀ = pinnedClusterCylinderProbability R some ξ none c₀ := by
  let eO := Equiv.optionCongr e
  have hval : ∀ u, markedMap η c₀ (eO u) = markedMap ξ c₀ u := fun u => by cases u <;> simp [eO, markedMap, hξη]
  have hcard : observedClassCount S (markedMap some none) = observedClassCount R (markedMap some none) := by
    unfold observedClassCount; rw [comap_markedMap_id, comap_markedMap_id]
    exact Nat.card_congr (Quotient.congr eO.symm fun u v => by
      have h := hrel (eO.symm u) (eO.symm v); rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h)
  have hker : (S ≤ Setoid.ker (markedMap η c₀)) ↔ (R ≤ Setoid.ker (markedMap ξ c₀)) :=
    ⟨fun h u v huv => by have := h ((hrel u v).mpr huv); change markedMap η c₀ (eO u) = markedMap η c₀ (eO v) at this; rwa [hval, hval] at this,
     fun h u v huv => by
       have huv' : S (eO (eO.symm u)) (eO (eO.symm v)) := by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
       have := h ((hrel (eO.symm u) (eO.symm v)).mp huv')
       change markedMap ξ c₀ (eO.symm u) = markedMap ξ c₀ (eO.symm v) at this
       rw [← hval, ← hval, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this; exact this⟩
  simp only [pinnedClusterCylinderProbability, comap_markedMap_id, hker, hcard]

private lemma clusterCylinderProbability_sum_prod {α β C : Type} [Finite α] [Finite β] [Finite C]
    (RU : Setoid (α ⊕ β)) (RA : Setoid α) (RB : Setoid β)
    (hAA : ∀ x x', RU (Sum.inl x) (Sum.inl x') ↔ RA x x')
    (hBB : ∀ y y', RU (Sum.inr y) (Sum.inr y') ↔ RB y y')
    (hAB : ∀ x y, ¬ RU (Sum.inl x) (Sum.inr y))
    (ξ : α → C) (η : β → C) :
    clusterCylinderProbability RU id (Sum.elim ξ η) =
      clusterCylinderProbability RA id ξ * clusterCylinderProbability RB id η := by
  have hBA : ∀ y x, ¬ RU (Sum.inr y) (Sum.inl x) := fun y x h => hAB x y (RU.symm h)
  have hker : (RU ≤ Setoid.ker (Sum.elim ξ η)) ↔ (RA ≤ Setoid.ker ξ ∧ RB ≤ Setoid.ker η) :=
    ⟨fun h => ⟨fun x x' hxx => h ((hAA x x').mpr hxx), fun y y' hyy => h ((hBB y y').mpr hyy)⟩,
     fun ⟨hA, hB⟩ u v huv => by
       cases u <;> cases v
       · exact hA ((hAA _ _).mp huv)
       · exact (hAB _ _ huv).elim
       · exact (hBA _ _ huv).elim
       · exact hB ((hBB _ _).mp huv)⟩
  let f : α ⊕ β → Quotient RA ⊕ Quotient RB := Sum.map (Quotient.mk RA) (Quotient.mk RB)
  have hf_iff : ∀ u v, f u = f v ↔ RU u v := fun u v => by
    cases u <;> cases v <;> simp [f, Quotient.eq, hAA, hBB, hAB, hBA]
  have hq : Quotient RU ≃ Quotient RA ⊕ Quotient RB :=
    Equiv.ofBijective (Quotient.lift f fun _ _ h => (hf_iff _ _).mpr h)
      ⟨fun a b hab => Quotient.inductionOn₂ a b (fun _ _ h => Quotient.sound ((hf_iff _ _).mp h)) hab,
       fun | Sum.inl qx => let ⟨x, hx⟩ := Quotient.exists_rep qx; ⟨⟦Sum.inl x⟧, by simp [f, hx]⟩
           | Sum.inr qy => let ⟨y, hy⟩ := Quotient.exists_rep qy; ⟨⟦Sum.inr y⟧, by simp [f, hy]⟩⟩
  have hcard : observedClassCount RU id = observedClassCount RA id + observedClassCount RB id := by
    have hid : ∀ {γ : Type} (R : Setoid γ), R.comap id = R := fun _ => rfl
    unfold observedClassCount; rw [hid, hid, hid, Nat.card_congr hq, Nat.card_sum]
  rw [clusterCylinderProbability, clusterCylinderProbability, clusterCylinderProbability]
  change (if RU ≤ Setoid.ker (Sum.elim ξ η) then _ else 0) =
    (if RA ≤ Setoid.ker ξ then _ else 0) * (if RB ≤ Setoid.ker η then _ else 0)
  rw [hker, hcard]
  by_cases h1 : RA ≤ Setoid.ker ξ <;> by_cases h2 : RB ≤ Setoid.ker η <;> simp [h1, h2, pow_add, mul_comm]

private lemma pinnedClusterCylinderProbability_sum_prod {α β C : Type} [Finite α] [Finite β] [Finite C]
    (RU : Setoid (Option (α ⊕ β))) (RA : Setoid (Option α)) (RB : Setoid (Option β))
    (hnoneA : ∀ x, RU (some (Sum.inl x)) none ↔ RA (some x) none)
    (hnoneB : ∀ y, RU (some (Sum.inr y)) none ↔ RB (some y) none)
    (hAA : ∀ x x', RU (some (Sum.inl x)) (some (Sum.inl x')) ↔ RA (some x) (some x'))
    (hBB : ∀ y y', RU (some (Sum.inr y)) (some (Sum.inr y')) ↔ RB (some y) (some y'))
    (hAB : ∀ x y, RU (some (Sum.inl x)) (some (Sum.inr y)) ↔ RA (some x) none ∧ RB (some y) none)
    (ξ : α → C) (η : β → C) (c₀ : C) :
    pinnedClusterCylinderProbability RU some (Sum.elim ξ η) none c₀ =
      pinnedClusterCylinderProbability RA some ξ none c₀ * pinnedClusterCylinderProbability RB some η none c₀ := by
  have hker : (RU ≤ Setoid.ker (markedMap (Sum.elim ξ η) c₀)) ↔
      (RA ≤ Setoid.ker (markedMap ξ c₀) ∧ RB ≤ Setoid.ker (markedMap η c₀)) := by
    refine ⟨fun h => ⟨fun u v huv => ?_, fun u v huv => ?_⟩, fun ⟨hA, hB⟩ u v huv => ?_⟩
    · cases u <;> cases v
      · rfl
      · exact h (RU.symm ((hnoneA _).mpr (RA.symm huv)))
      · exact h ((hnoneA _).mpr huv)
      · exact h ((hAA _ _).mpr huv)
    · cases u <;> cases v
      · rfl
      · exact h (RU.symm ((hnoneB _).mpr (RB.symm huv)))
      · exact h ((hnoneB _).mpr huv)
      · exact h ((hBB _ _).mpr huv)
    · rcases u with _ | x | y <;> rcases v with _ | x' | y'
      · rfl
      · exact hA (RA.symm ((hnoneA _).mp (RU.symm huv)))
      · exact hB (RB.symm ((hnoneB _).mp (RU.symm huv)))
      · exact hA ((hnoneA _).mp huv)
      · exact hA ((hAA _ _).mp huv)
      · obtain ⟨ha', hb'⟩ := (hAB _ _).mp huv; exact (hA ha').trans (hB hb').symm
      · exact hB ((hnoneB _).mp huv)
      · obtain ⟨ha', hb'⟩ := (hAB _ _).mp (RU.symm huv); exact (hB hb').trans (hA ha').symm
      · exact hB ((hBB _ _).mp huv)
  let QA' := {q : Quotient RA // q ≠ Quotient.mk RA none}
  let QB' := {q : Quotient RB // q ≠ Quotient.mk RB none}
  let f : Option (α ⊕ β) → Option (QA' ⊕ QB')
    | none => none
    | some (Sum.inl x) => if h : RA (some x) none then none else some (Sum.inl ⟨⟦some x⟧, fun h' => h (Quotient.exact h')⟩)
    | some (Sum.inr y) => if h : RB (some y) none then none else some (Sum.inr ⟨⟦some y⟧, fun h' => h (Quotient.exact h')⟩)
  have hf_iff : ∀ u v, f u = f v ↔ RU u v := fun u v => by
    rcases u with _ | x | y <;> rcases v with _ | x' | y'
    · simp [f]
    · rw [Setoid.comm', hnoneA]; by_cases h : RA (some x') none <;> simp [f, h]
    · rw [Setoid.comm', hnoneB]; by_cases h : RB (some y') none <;> simp [f, h]
    · rw [hnoneA]; by_cases h : RA (some x) none <;> simp [f, h]
    · rw [hAA]; by_cases hx : RA (some x) none <;> by_cases hx' : RA (some x') none <;> simp [f, hx, hx']
      · exact RA.trans hx (RA.symm hx')
      · exact fun h => hx' (RA.trans (RA.symm h) hx)
      · exact fun h => hx (RA.trans h hx')
      · exact Subtype.ext_iff.trans Quotient.eq
    · rw [hAB]; by_cases hx : RA (some x) none <;> by_cases hy : RB (some y') none <;> simp [f, hx, hy]
    · rw [hnoneB]; by_cases h : RB (some y) none <;> simp [f, h]
    · rw [Setoid.comm', hAB]; by_cases hy : RB (some y) none <;> by_cases hx : RA (some x') none <;> simp [f, hx, hy]
    · rw [hBB]; by_cases hy : RB (some y) none <;> by_cases hy' : RB (some y') none <;> simp [f, hy, hy']
      · exact RB.trans hy (RB.symm hy')
      · exact fun h => hy' (RB.trans (RB.symm h) hy)
      · exact fun h => hy (RB.trans h hy')
      · exact Subtype.ext_iff.trans Quotient.eq
  have hf_surj : Function.Surjective f := fun
    | none => ⟨none, rfl⟩
    | some (Sum.inl p) => by
        obtain ⟨u, hu⟩ := Quotient.exists_rep p.1
        cases u with
        | none => exact absurd hu.symm p.2
        | some x => exact ⟨some (Sum.inl x), by simp [f, show ¬ RA (some x) none from fun h => p.2 (hu ▸ Quotient.sound h), hu]⟩
    | some (Sum.inr p) => by
        obtain ⟨u, hu⟩ := Quotient.exists_rep p.1
        cases u with
        | none => exact absurd hu.symm p.2
        | some y => exact ⟨some (Sum.inr y), by simp [f, show ¬ RB (some y) none from fun h => p.2 (hu ▸ Quotient.sound h), hu]⟩
  have hq : Quotient RU ≃ Option (QA' ⊕ QB') :=
    Equiv.ofBijective (Quotient.lift f fun _ _ h => (hf_iff _ _).mpr h)
      ⟨fun a b hab => Quotient.inductionOn₂ a b (fun _ _ h => Quotient.sound ((hf_iff _ _).mp h)) hab,
       fun t => let ⟨u, hu⟩ := hf_surj t; ⟨⟦u⟧, hu⟩⟩
  have hcard_sub : ∀ {γ : Type} [Finite γ] (R : Setoid (Option γ)),
      Nat.card {q : Quotient R // q ≠ Quotient.mk R none} = Nat.card (Quotient R) - 1 := fun R => by
    let _ := Fintype.ofFinite (Quotient R); simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hcard : observedClassCount RU (markedMap some none) - 1 =
      (observedClassCount RA (markedMap some none) - 1) + (observedClassCount RB (markedMap some none) - 1) := by
    let _ := Fintype.ofFinite (QA' ⊕ QB')
    unfold observedClassCount
    rw [comap_markedMap_id, comap_markedMap_id, comap_markedMap_id, Nat.card_congr hq,
      show Nat.card (Option (QA' ⊕ QB')) = Nat.card (QA' ⊕ QB') + 1 by simp [Nat.card_eq_fintype_card],
      Nat.card_sum, Nat.add_sub_cancel, hcard_sub RA, hcard_sub RB]
  simp only [pinnedClusterCylinderProbability, comap_markedMap_id, hker, hcard]
  by_cases h1 : RA ≤ Setoid.ker (markedMap ξ c₀) <;> by_cases h2 : RB ≤ Setoid.ker (markedMap η c₀) <;>
    simp [h1, h2, pow_add, mul_comm]

/-! ### Part 4: Free and Wired Potts translation ergodicity -/

private lemma shift_invariant_of_cyl {q : ℕ} (hq : 2 ≤ q) (μ : Measure (SpinSpace q)) [IsProbabilityMeasure μ]
    (h : ∀ a A ξ, μ.real (spinCylinder q (A.image (· + a)) (fun x => ξ (x - a))) = μ.real (spinCylinder q A ξ))
    (a : ℤ × ℤ) : μ.map (spinShift a) = μ := by
  have : IsProbabilityMeasure (μ.map (spinShift a)) :=
    ⟨by rw [Measure.map_apply (measurable_spinShift a) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hpm : (⟨μ.map (spinShift a), inferInstance⟩ : ProbabilityMeasure (SpinSpace q)) = ⟨μ, inferInstance⟩ := by
    apply spinCylinderCoordinates_injective q hq; funext ⟨A, ξ⟩; apply NNReal.coe_injective
    change (μ.map (spinShift a)).real (spinCylinder q A ξ) = μ.real (spinCylinder q A ξ)
    rw [Measure.real, Measure.map_apply (measurable_spinShift a) (spinCylinder_measurable A ξ),
      ← Measure.real, spinCylinder_preimage_shift, h]
  exact congrArg ProbabilityMeasure.toMeasure hpm

theorem freeESC_translationErgodic {q : ℕ} (hq : 2 ≤ q) (θ : FK.Parameters)
    (φ : Measure LatticeConfiguration) (hφ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 φ)
    (hno : φ Duality.existsInfiniteCluster = 0)
    (μ : Measure (SpinSpace q)) (hES : IsFreeEdwardsSokalColouring q φ μ) :
    IsTranslationErgodic μ := by
  have : IsProbabilityMeasure φ := hφ.1
  have : IsProbabilityMeasure μ := hES.1
  have hRCmix := isRCInfiniteVolumeLimit_interior_edge_mixing θ 0 φ hφ
  have hinv := shift_invariant_of_cyl hq μ fun a A ξ => by
    rw [hES.2, hES.2, freeESCylinder, freeESCylinder,
      partitionExpectation_eq_integral _ _ (measurableSet_infiniteFreePartition_eq _),
      ← partitionExpectation_comp_edgeTranslate φ hRCmix.1 a _ (measurableSet_infiniteFreePartition_eq _)]
    congr 1; ext ω
    exact clusterCylinderProbability_congr (shiftFinsetEquiv A a) _ _
      (fun x y => (reachable_edgeTranslate_iff a x.1 y.1 ω).symm) _ _ (fun x => by simp [shiftFinsetEquiv])
  refine mixing_cylinders_implies_ergodic hq μ hinv fun A B ξ η => ?_
  have hdisj := eventually_disjoint_translate A B
  let Good : ℤ × ℤ → Set LatticeConfiguration := fun a =>
    {ω | ∀ x ∈ A, ∀ y ∈ B, ¬ (rcInfiniteOpenGraph ω).Reachable x (y + a)}
  have hGood_lim : Tendsto (fun a => φ.real (Good a)ᶜ) cofinite (𝓝 0) := by
    have hsub : ∀ a, (Good a)ᶜ ⊆ Duality.existsInfiniteCluster ∪
        ⋃ x ∈ A, ⋃ y ∈ B, {ω | ¬ clusterIsInfinite (rcInfiniteOpenGraph ω) x ∧ (rcInfiniteOpenGraph ω).Reachable x (y + a)} := by
      intro a ω hω; simp only [Good, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hω
      obtain ⟨x, hx, y, hy, hxy⟩ := hω
      by_cases hi : clusterIsInfinite (rcInfiniteOpenGraph ω) x
      · exact Or.inl ⟨x, hi⟩
      · exact Or.inr (mem_biUnion hx (mem_biUnion hy ⟨hi, hxy⟩))
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun a => (measureReal_mono (hsub a) (measure_ne_top φ _)).trans <|
      (measureReal_union_le _ _).trans (add_le_add_right
        ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _)) _)) ?_
    simp_rw [show φ.real Duality.existsInfiniteCluster = 0 by simp [Measure.real, hno], zero_add]
    simpa using tendsto_finsetSum A fun x _ => tendsto_finsetSum B fun y _ => tendsto_finite_bridge_zero φ x y
  let F : ℤ × ℤ → LatticeConfiguration → ℝ := fun a ω =>
    clusterCylinderProbability (infiniteFreePartition (fun z : ↥(A ∪ B.image (· + a)) => z.1) ω) id
      (fun z => if z.1 ∈ A then ξ z.1 else η (z.1 - a))
  have hEq : ∀ᶠ a in cofinite, μ.real (spinCylinder q A ξ ∩ spinShift a ⁻¹' spinCylinder q B η) = ∫ ω, F a ω ∂φ := by
    filter_upwards [hdisj] with a ha
    rw [spinCylinder_preimage_shift, spinCylinder_inter_disjoint ha, hES.2, freeESCylinder,
      partitionExpectation_eq_integral _ _ (measurableSet_infiniteFreePartition_eq _)]
  rw [hES.2, hES.2, freeESCylinder, freeESCylinder]
  refine (partition_mixing_step φ hRCmix (infiniteFreePartition (fun x : ↥A => x.1))
    (infiniteFreePartition (fun y : ↥B => y.1)) (measurableSet_infiniteFreePartition_eq _)
    (measurableSet_infiniteFreePartition_eq _) _ _
    (fun R => clusterCylinderProbability_bounds R _ _) (fun R => clusterCylinderProbability_bounds R _ _)
    F (Eventually.of_forall fun a => integrable_of_partition φ
      (infiniteFreePartition (fun z : ↥(A ∪ B.image (· + a)) => z.1)) (measurableSet_infiniteFreePartition_eq _)
      (fun R => clusterCylinderProbability R id (fun z => if z.1 ∈ A then ξ z.1 else η (z.1 - a))))
    (Eventually.of_forall fun _ _ => clusterCylinderProbability_bounds _ _ _) Good hGood_lim ?_).congr'
    (hEq.mono fun _ h => h.symm)
  filter_upwards [hdisj] with a ha ω hω
  dsimp only [F]
  let e := sumEquivUnion ha
  rw [clusterCylinderProbability_congr e ((infiniteFreePartition (fun z : ↥(A ∪ B.image (· + a)) => z.1) ω).comap e) _
    (fun _ _ => Iff.rfl) (Sum.elim (fun x : ↥A => ξ x.1) (fun y : ↥B => η y.1)) _
    (fun | Sum.inl x => by simp [e, sumEquivUnion, x.2]
         | Sum.inr y => by simp [e, sumEquivUnion, Finset.disjoint_right.mp ha (Finset.mem_image_of_mem _ y.2)])]
  exact clusterCylinderProbability_sum_prod _ _ _ (fun _ _ => Iff.rfl)
    (fun y y' => (reachable_edgeTranslate_iff a y.1 y'.1 ω).symm) (fun x y => hω x.1 x.2 y.1 y.2) _ _

private lemma wiredRel_shift {a : ℤ × ℤ} {ω : LatticeConfiguration} {α β : Type} (v : α → ℤ × ℤ) (w : β → ℤ × ℤ)
    (e : α ≃ β) (he : ∀ x, w (e x) = v x + a) (u u' : Option α) :
    infiniteWiredPartition (Option.map w) ω (Equiv.optionCongr e u) (Equiv.optionCongr e u') ↔
      infiniteWiredPartition (Option.map v) (edgeTranslate (-a) ω) u u' := by
  cases u with
  | none => cases u' with
    | none => simp
    | some y =>
      change infiniteMergedSetoid (rcInfiniteOpenGraph ω) none (some (w (e y))) ↔
        infiniteMergedSetoid (rcInfiniteOpenGraph (edgeTranslate (-a) ω)) none (some (v y))
      rw [he, Setoid.comm' (s := infiniteMergedSetoid (rcInfiniteOpenGraph ω)),
        Setoid.comm' (s := infiniteMergedSetoid (rcInfiniteOpenGraph (edgeTranslate (-a) ω))),
        infiniteMergedSetoid_some_none, infiniteMergedSetoid_some_none]
      exact (clusterIsInfinite_edgeTranslate_iff a (v y) ω).symm
  | some x => cases u' with
    | none =>
      change infiniteMergedSetoid (rcInfiniteOpenGraph ω) (some (w (e x))) none ↔
        infiniteMergedSetoid (rcInfiniteOpenGraph (edgeTranslate (-a) ω)) (some (v x)) none
      rw [he, infiniteMergedSetoid_some_none, infiniteMergedSetoid_some_none]
      exact (clusterIsInfinite_edgeTranslate_iff a (v x) ω).symm
    | some y =>
      change infiniteMergedSetoid (rcInfiniteOpenGraph ω) (some (w (e x))) (some (w (e y))) ↔
        infiniteMergedSetoid (rcInfiniteOpenGraph (edgeTranslate (-a) ω)) (some (v x)) (some (v y))
      rw [he, he, infiniteMergedSetoid_some_some, infiniteMergedSetoid_some_some,
        reachable_edgeTranslate_iff, clusterIsInfinite_edgeTranslate_iff, clusterIsInfinite_edgeTranslate_iff]

theorem wiredESC_translationErgodic {q : ℕ} (hq : 2 ≤ q) (θ : FK.Parameters)
    (φ : Measure LatticeConfiguration) (hφ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 1 φ)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (μ : Measure (SpinSpace q)) (hES : IsWiredEdwardsSokalColouring q φ i hi μ) :
    IsTranslationErgodic μ := by
  have : IsProbabilityMeasure φ := hφ.1
  have : IsProbabilityMeasure μ := hES.1
  have hRCmix := isRCInfiniteVolumeLimit_interior_edge_mixing θ 1 φ hφ
  have hinv := shift_invariant_of_cyl hq μ fun a A ξ => by
    rw [hES.2, hES.2, wiredESCylinder, wiredESCylinder,
      partitionExpectation_eq_integral _ _ (measurableSet_infiniteWiredPartition_eq _),
      ← partitionExpectation_comp_edgeTranslate φ hRCmix.1 a _ (measurableSet_infiniteWiredPartition_eq _)]
    congr 1; ext ω
    exact pinnedClusterCylinderProbability_congr (shiftFinsetEquiv A a) _ _
      (wiredRel_shift _ _ (shiftFinsetEquiv A a) fun _ => rfl) _ _ (fun x => by simp [shiftFinsetEquiv]) _
  refine mixing_cylinders_implies_ergodic hq μ hinv fun A B ξ η => ?_
  have hdisj := eventually_disjoint_translate A B
  let Good : ℤ × ℤ → Set LatticeConfiguration := fun a =>
    {ω | ∀ x ∈ A, ∀ y ∈ B, (rcInfiniteOpenGraph ω).Reachable x (y + a) → clusterIsInfinite (rcInfiniteOpenGraph ω) x}
  have hGood_lim : Tendsto (fun a => φ.real (Good a)ᶜ) cofinite (𝓝 0) := by
    have hsub : ∀ a, (Good a)ᶜ ⊆
        ⋃ x ∈ A, ⋃ y ∈ B, {ω | ¬ clusterIsInfinite (rcInfiniteOpenGraph ω) x ∧ (rcInfiniteOpenGraph ω).Reachable x (y + a)} := by
      intro a ω hω; simp only [Good, mem_compl_iff, mem_ofPred_eq, not_forall] at hω
      obtain ⟨x, hx, y, hy, hxy, hfin⟩ := hω
      exact mem_biUnion hx (mem_biUnion hy ⟨hfin, hxy⟩)
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun a => (measureReal_mono (hsub a) (measure_ne_top φ _)).trans
        ((measureReal_biUnion_finset_le A _).trans (Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le B _))) ?_
    simpa using tendsto_finsetSum A fun x _ => tendsto_finsetSum B fun y _ => tendsto_finite_bridge_zero φ x y
  let c₀ := boundaryColor q i hi
  let F : ℤ × ℤ → LatticeConfiguration → ℝ := fun a ω =>
    pinnedClusterCylinderProbability (infiniteWiredPartition (Option.map (fun z : ↥(A ∪ B.image (· + a)) => z.1)) ω)
      some (fun z => if z.1 ∈ A then ξ z.1 else η (z.1 - a)) none c₀
  have hEq : ∀ᶠ a in cofinite, μ.real (spinCylinder q A ξ ∩ spinShift a ⁻¹' spinCylinder q B η) = ∫ ω, F a ω ∂φ := by
    filter_upwards [hdisj] with a ha
    rw [spinCylinder_preimage_shift, spinCylinder_inter_disjoint ha, hES.2, wiredESCylinder,
      partitionExpectation_eq_integral _ _ (measurableSet_infiniteWiredPartition_eq _)]
  rw [hES.2, hES.2, wiredESCylinder, wiredESCylinder]
  refine (partition_mixing_step φ hRCmix (infiniteWiredPartition (Option.map (fun x : ↥A => x.1)))
    (infiniteWiredPartition (Option.map (fun y : ↥B => y.1))) (measurableSet_infiniteWiredPartition_eq _)
    (measurableSet_infiniteWiredPartition_eq _) _ _
    (fun R => pinnedClusterCylinderProbability_bounds R _ _ _ _)
    (fun R => pinnedClusterCylinderProbability_bounds R _ _ _ _)
    F (Eventually.of_forall fun a => integrable_of_partition φ
      (infiniteWiredPartition (Option.map (fun z : ↥(A ∪ B.image (· + a)) => z.1))) (measurableSet_infiniteWiredPartition_eq _)
      (fun R => pinnedClusterCylinderProbability R some (fun z => if z.1 ∈ A then ξ z.1 else η (z.1 - a)) none c₀))
    (Eventually.of_forall fun _ _ => pinnedClusterCylinderProbability_bounds _ _ _ _ _) Good hGood_lim ?_).congr'
    (hEq.mono fun _ h => h.symm)
  filter_upwards [hdisj] with a ha ω hω
  dsimp only [F]
  let e := sumEquivUnion ha
  rw [pinnedClusterCylinderProbability_congr e
    ((infiniteWiredPartition (Option.map (fun z : ↥(A ∪ B.image (· + a)) => z.1)) ω).comap (Equiv.optionCongr e)) _
    (fun _ _ => Iff.rfl) (Sum.elim (fun x : ↥A => ξ x.1) (fun y : ↥B => η y.1)) _
    (fun | Sum.inl x => by simp [e, sumEquivUnion, x.2]
         | Sum.inr y => by simp [e, sumEquivUnion, Finset.disjoint_right.mp ha (Finset.mem_image_of_mem _ y.2)]) c₀]
  refine pinnedClusterCylinderProbability_sum_prod _ _ _ (fun _ => Iff.rfl)
    (fun y => by
      change infiniteMergedSetoid (rcInfiniteOpenGraph ω) (some (y.1 + a)) none ↔
        infiniteMergedSetoid (rcInfiniteOpenGraph (edgeTranslate (-a) ω)) (some y.1) none
      rw [infiniteMergedSetoid_some_none, infiniteMergedSetoid_some_none]
      exact (clusterIsInfinite_edgeTranslate_iff a y.1 ω).symm)
    (fun _ _ => Iff.rfl)
    (fun y y' => by
      change infiniteMergedSetoid (rcInfiniteOpenGraph ω) (some (y.1 + a)) (some (y'.1 + a)) ↔
        infiniteMergedSetoid (rcInfiniteOpenGraph (edgeTranslate (-a) ω)) (some y.1) (some y'.1)
      rw [infiniteMergedSetoid_some_some, infiniteMergedSetoid_some_some,
        reachable_edgeTranslate_iff, clusterIsInfinite_edgeTranslate_iff, clusterIsInfinite_edgeTranslate_iff])
    (fun x y => by
      change infiniteMergedSetoid (rcInfiniteOpenGraph ω) (some x.1) (some (y.1 + a)) ↔
        infiniteMergedSetoid (rcInfiniteOpenGraph ω) (some x.1) none ∧
        infiniteMergedSetoid (rcInfiniteOpenGraph (edgeTranslate (-a) ω)) (some y.1) none
      rw [infiniteMergedSetoid_some_some, infiniteMergedSetoid_some_none, infiniteMergedSetoid_some_none,
        clusterIsInfinite_edgeTranslate_iff]
      exact ⟨fun h => h.elim (fun hxy => let hx := hω x.1 x.2 y.1 y.2 hxy; ⟨hx, (clusterIsInfinite_saturated _ _ _ hxy).mp hx⟩) id, Or.inr⟩)
    _ _ c₀

end
end PottsDiscontinuity.PottsThm
