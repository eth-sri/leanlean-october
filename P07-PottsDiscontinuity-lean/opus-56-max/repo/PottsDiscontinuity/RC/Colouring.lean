module

public import PottsDiscontinuity.RC.Kernel
public import PottsDiscontinuity.RC.Bridge

/-! # The coloured states are mixing -/

@[expose] public section

open Finset Function MeasureTheory Filter Topology
open scoped Classical

namespace PottsDiscontinuity.RC

/-- Translation of the lattice. -/
def transl (a : ℤ × ℤ) : squareLattice ≃g squareLattice := ⟨Equiv.addRight a, by simp [squareLattice]⟩

def shift (a : ℤ × ℤ) : Bond ≃ Bond := (transl a).mapEdgeSet

theorem lat_shift (a : ℤ × ℤ) (e : Bond) : lat (shift a e) = (lat e).map (Equiv.addRight a) := rfl

theorem finite_incident (x : ℤ × ℤ) : {e | x ∈ lat e}.Finite := by
  refine Set.Finite.of_finite_image (f := lat) (((Set.finite_Icc (x.1 - 1, x.2 - 1) (x.1 + 1, x.2 + 1)).image fun y => s(x, y)).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨⟨e, he⟩, hx, rfl⟩
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
  have he : |x.1 - y.1| + |x.2 - y.2| = 1 := he
  have h₁ := abs_le.1 (show |x.1 - y.1| ≤ 1 by linarith [abs_nonneg (x.2 - y.2)])
  have h₂ := abs_le.1 (show |x.2 - y.2| ≤ 1 by linarith [abs_nonneg (x.1 - y.1)])
  exact ⟨y, by simp only [Set.mem_Icc, Prod.le_def]; omega, rfl⟩

variable {P : Param} {b : Bool} {q : ℕ} {c : Set.Icc 1 q} {A B : Finset (ℤ × ℤ)} {ξ η : ℤ × ℤ → Set.Icc 1 q}

theorem mixing_bond : Mixing (state P lat b).toMeasure (fun (a : ℤ × ℤ) ω => ω ∘ shift a) cofinite := by
  refine mixing_state (t := fun a => Equiv.addRight a) lat_shift fun e e' => ?_
  obtain ⟨x, y, h⟩ : ∃ x y, lat e = s(x, y) := (lat e).ind fun x y => ⟨x, y, rfl⟩
  refine ((lat e').toFinset.image (· - x)).finite_toSet.subset fun a ha => ?_
  obtain rfl : shift a e = e' := ha
  exact mem_coe.2 (mem_image.2 ⟨x + a, Sym2.mem_toFinset.2 (by rw [lat_shift, h]; simp), by simp⟩)

theorem kernel_shift (ω : Bond → Bool) (a : ℤ × ℤ) : kernel c lat A ξ (ω ∘ shift a) = kernel c lat (A.map (addRightEmbedding a)) (fun x => ξ (x - a)) ω :=
  kernel_congr (addRightEmbedding a) (fun x _ => by simp) (fun x _ y _ => label_symm (lat_shift a) ω x y) fun x _ => by
    rw [label_eq_none, label_eq_none]; exact infinite_symm (lat_shift a) ω x

theorem kernel_agree {ω : Bond → Bool} (h : ∀ x ∈ A, ξ x = η x) : kernel c lat A ξ ω = kernel c lat A η ω := by
  simpa using kernel_congr (s' := lat) (ω' := ω) (.refl _) h (fun _ _ _ _ => .rfl) fun _ _ => .rfl

theorem kernel_union {ω : Bond → Bool} (h : ∀ x ∈ A, ∀ y ∈ B, label lat ω x = label lat ω y → label lat ω x = none) :
    kernel c lat (A ∪ B) ξ ω = kernel c lat A ξ ω * kernel c lat B ξ ω := by
  have hd : Disjoint (finite lat ω A) (finite lat ω B) := by
    simp only [finite, Finset.disjoint_left, mem_erase, mem_image]
    rintro _ ⟨hz, x, hx, rfl⟩ ⟨-, y, hy, hxy⟩
    exact hz (h x hx y hy hxy.symm)
  have hc : (finite lat ω (A ∪ B)).card = (finite lat ω A).card + (finite lat ω B).card := by
    rw [finite, image_union, erase_union_distrib]
    exact card_union_of_disjoint hd
  unfold kernel
  rw [hc, pow_add, mul_inv, ite_zero_mul_ite_zero]
  refine if_congr ⟨fun h' => ?_, fun ⟨hA, hB⟩ => ?_⟩ rfl rfl
  · simp only [mem_union, or_imp, forall_and] at h'
    exact ⟨⟨h'.1.1.1, h'.2.1⟩, h'.1.2.2, h'.2.2⟩
  · have key x (hx : x ∈ A) y (hy : y ∈ B) (hxy : label lat ω x = label lat ω y) : ξ x = ξ y :=
      (hA.2 x hx (h x hx y hy hxy)).trans (hB.2 y hy (hxy ▸ h x hx y hy hxy)).symm
    simp only [mem_union, or_imp, forall_and]
    exact ⟨⟨⟨hA.1, fun x hx y hy hxy => (key y hy x hx hxy.symm).symm⟩, key, hB.1⟩, hA.2, hB.2⟩

theorem tendsto_finite_connection (x : ℤ × ℤ) :
    Tendsto (fun z => (state P lat b).toMeasure.real {ω | label lat ω x ≠ none ∧ label lat ω x = label lat ω z}) cofinite (𝓝 0) := by
  have : (cofinite : Filter (ℤ × ℤ)).IsCountablyGenerated :=
    Filter.HasCountableBasis.isCountablyGenerated ⟨Filter.hasBasis_cofinite, Set.Countable.ofPred_finite⟩
  have hm z : MeasurableSet {ω | label lat ω x ≠ none ∧ label lat ω x = label lat ω z} :=
    (isClosed_lab finite_incident (some x) none).measurableSet.compl.inter (isClosed_lab finite_incident (some x) (some z)).measurableSet
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := (state P lat b).toMeasure) cofinite MeasurableSet.empty hm (.of_forall fun ω => by
    by_cases hx : label lat ω x = none
    · exact .of_forall fun z => iff_of_false (fun h => h.1 hx) id
    · filter_upwards [(Set.not_infinite.1 (mt label_eq_none.2 hx)).eventually_cofinite_notMem] with z hz
      exact iff_of_false (fun h => hz ((label_eq_iff.1 h.2).resolve_right fun h' => hx (label_eq_none.2 h'.1))) id)
  rw [measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The cylinder of the colours `ξ` on `A`. -/
def cyl (A : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → Set.Icc 1 q) : Set (ℤ × ℤ → Set.Icc 1 q) := {σ | ∀ x ∈ A, σ x = ξ x}

theorem measurableSet_cyl : MeasurableSet (cyl A ξ) := (isClopen_agree A ξ).isOpen.measurableSet

variable (P c b) in
/-- `μ` is obtained from a state by colouring the infinite clusters with `c` and the finite ones uniformly. -/
def IsColouring (μ : Measure (ℤ × ℤ → Set.Icc 1 q)) : Prop := ∀ A ξ, μ.real (cyl A ξ) = ∫ ω, kernel c lat A ξ ω ∂(state P lat b).toMeasure

variable {μ : Measure (ℤ × ℤ → Set.Icc 1 q)} (h : IsColouring P b c μ)
include h

/-- Asymptotic independence of the spins under translations. -/
theorem IsColouring.mixing_cyl : Tendsto (fun a => μ.real (cyl A ξ ∩ (fun σ x => σ (x + a)) ⁻¹' cyl B η)) cofinite (𝓝 (μ.real (cyl A ξ) * μ.real (cyl B η))) := by
  let φ := (state P lat b).toMeasure
  have hm (A ξ) := measurable_kernel (c := c) (A := A) (ξ := ξ) finite_incident
  have hs (a : ℤ × ℤ) : Measurable fun ω : Bond → Bool => ω ∘ shift a := measurable_pi_iff.2 fun e => measurable_pi_apply _
  have h₁ : Tendsto (fun a : ℤ × ℤ => ∫ ω, kernel c lat A ξ ω * kernel c lat B η (ω ∘ shift a) ∂φ) cofinite
      (𝓝 ((∫ ω, kernel c lat A ξ ω ∂φ) * ∫ ω, kernel c lat B η ω ∂φ)) := by
    obtain ⟨K, hK⟩ := exists_kernel lat c A ξ
    obtain ⟨L, hL⟩ := exists_kernel lat c B η
    have hE {A : Finset (ℤ × ℤ)} (f : Option A × Option A → Bool) : MeasurableSet (pattern lat A ⁻¹' {f}) := measurable_pattern finite_incident (measurableSet_singleton f)
    have hK' ω : kernel c lat A ξ ω = ∑ f, (pattern lat A ⁻¹' {f}).indicator (fun _ => K f) ω := by simp [hK, Set.indicator_apply]
    have hL' ω : kernel c lat B η ω = ∑ f, (pattern lat B ⁻¹' {f}).indicator (fun _ => L f) ω := by simp [hL, Set.indicator_apply]
    have e a : ∫ ω, kernel c lat A ξ ω * kernel c lat B η (ω ∘ shift a) ∂φ =
        ∑ f, ∑ g, φ.real (pattern lat A ⁻¹' {f} ∩ (fun ω => ω ∘ shift a) ⁻¹' (pattern lat B ⁻¹' {g})) * (K f * L g) := by
      have hi f g := (hE (A := A) f).inter (hs a (hE (A := B) g))
      have h ω : kernel c lat A ξ ω * kernel c lat B η (ω ∘ shift a) =
          ∑ f, ∑ g, (pattern lat A ⁻¹' {f} ∩ (fun ω => ω ∘ shift a) ⁻¹' (pattern lat B ⁻¹' {g})).indicator (fun _ => K f * L g) ω := by
        simp only [hK', hL', sum_mul_sum, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, ite_zero_mul_ite_zero]
      simp only [h]
      rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => (integrable_const _).indicator (hi f g)]
      refine sum_congr rfl fun f _ => ?_
      rw [integral_finsetSum _ fun g _ => (integrable_const _).indicator (hi f g)]
      exact sum_congr rfl fun g _ => (integral_indicator_const _ (hi f g)).trans (smul_eq_mul ..)
    have e' : (∫ ω, kernel c lat A ξ ω ∂φ) * ∫ ω, kernel c lat B η ω ∂φ =
        ∑ f, ∑ g, φ.real (pattern lat A ⁻¹' {f}) * φ.real (pattern lat B ⁻¹' {g}) * (K f * L g) := by
      simp only [hK', hL']
      rw [integral_finsetSum _ fun f _ => (integrable_const _).indicator (hE f), integral_finsetSum _ fun g _ => (integrable_const _).indicator (hE g), sum_mul_sum]
      simp only [integral_indicator_const _ (hE _), smul_eq_mul]
      exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by ring
    simp only [e, e']
    exact tendsto_finsetSum _ fun f _ => tendsto_finsetSum _ fun g _ => (mixing_bond (hE f) (hE g)).mul_const _
  have h₂ : Tendsto (fun a : ℤ × ℤ => ∑ x ∈ A, ∑ y ∈ B, φ.real {ω | label lat ω x ≠ none ∧ label lat ω x = label lat ω (y + a)}) cofinite (𝓝 0) := by
    have := tendsto_finsetSum A fun x _ => tendsto_finsetSum B fun y _ => (tendsto_finite_connection (P := P) (b := b) x).comp (add_right_injective y).tendsto_cofinite
    simp only [sum_const_zero] at this
    exact this
  rw [h, h]
  refine tendsto_of_tendsto_of_dist h₁ (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h₂)
  have hd : ∀ᶠ a : ℤ × ℤ in cofinite, ∀ x ∈ A, ∀ y ∈ B, x ≠ y + a := (eventually_all_finset A).2 fun x _ => (eventually_all_finset B).2 fun y _ =>
    (eventually_cofinite_ne (x - y)).mono fun a h h' => h (by rw [h']; simp)
  filter_upwards [hd] with a ha
  let ζ (x : ℤ × ℤ) := if x ∈ A then ξ x else η (x - a)
  have hB y (hy : y ∈ B) : y + a ∉ A := fun h => ha _ h y hy rfl
  have hc : cyl A ξ ∩ (fun σ x => σ (x + a)) ⁻¹' cyl B η = cyl (A ∪ B.map (addRightEmbedding a)) ζ := by
    ext σ
    simp only [cyl, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, mem_union, or_imp, forall_and, forall_mem_map, addRightEmbedding_apply]
    exact and_congr (forall₂_congr fun x hx => by simp [ζ, hx]) (forall₂_congr fun y hy => by simp [ζ, hB y hy])
  have hk ω (hω : ∀ x ∈ A, ∀ y ∈ B, label lat ω x = label lat ω (y + a) → label lat ω x = none) :
      kernel c lat (A ∪ B.map (addRightEmbedding a)) ζ ω = kernel c lat A ξ ω * kernel c lat B η (ω ∘ shift a) := by
    rw [kernel_union fun x hx y hy => ?_, kernel_shift]
    · congr 1
      · exact kernel_agree fun x hx => by simp [ζ, hx]
      · refine kernel_agree fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
        simp [ζ, hB y hy]
    · obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
      exact hω x hx z hz
  have hb {A ξ} ω : ‖kernel c lat A ξ ω‖ ≤ 1 := by rw [Real.norm_of_nonneg kernel_mem.1]; exact kernel_mem.2
  have hi' : Integrable (fun ω => kernel c lat A ξ ω * kernel c lat B η (ω ∘ shift a)) φ :=
    (integrable_kernel finite_incident φ).mul_bdd (c := 1) ((hm B η).comp (hs a)).aestronglyMeasurable (.of_forall fun ω => hb _)
  have hm' x y : MeasurableSet {ω | label lat ω x ≠ none ∧ label lat ω x = label lat ω y} :=
    (isClosed_lab finite_incident (some x) none).measurableSet.compl.inter (isClosed_lab finite_incident (some x) (some y)).measurableSet
  have e : ∑ x ∈ A, ∑ y ∈ B, φ.real {ω | label lat ω x ≠ none ∧ label lat ω x = label lat ω (y + a)} =
      ∫ ω, ∑ x ∈ A, ∑ y ∈ B, {ω | label lat ω x ≠ none ∧ label lat ω x = label lat ω (y + a)}.indicator (fun _ => (1 : ℝ)) ω ∂φ := by
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (integrable_const _).indicator (hm' x _)]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => (integrable_const _).indicator (hm' x _)]
    exact sum_congr rfl fun y _ => by simp [integral_indicator_const _ (hm' x (y + a))]
  rw [hc, h, dist_eq_norm, ← integral_sub hi' (integrable_kernel finite_incident φ), e]
  refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (integrable_const _).indicator (hm' x _)) (.of_forall fun ω => ?_)
  have h0 x y : 0 ≤ {ω | label lat ω x ≠ none ∧ label lat ω x = label lat ω (y + a)}.indicator (fun _ => (1 : ℝ)) ω :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  by_cases hω : ∀ x ∈ A, ∀ y ∈ B, label lat ω x = label lat ω (y + a) → label lat ω x = none
  · rw [hk ω hω, sub_self, norm_zero]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => h0 x y
  · push Not at hω
    obtain ⟨x, hx, y, hy, hxy, hx'⟩ := hω
    refine .trans ?_ ((single_le_sum (fun y _ => h0 x y) hy).trans (single_le_sum (f := fun x => ∑ y ∈ B, _) (fun x _ => sum_nonneg fun y _ => h0 x y) hx))
    rw [Set.indicator_apply, ite_eq_left ⟨hx', hxy⟩]
    have h₁ := kernel_mem (c := c) (s := lat) (A := A) (ξ := ξ) (ω := ω)
    have h₂ := kernel_mem (c := c) (s := lat) (A := B) (ξ := η) (ω := ω ∘ shift a)
    have h₃ := kernel_mem (c := c) (s := lat) (A := A ∪ B.map (addRightEmbedding a)) (ξ := ζ) (ω := ω)
    exact abs_sub_le_iff.2 ⟨by nlinarith [mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one], by nlinarith [mul_nonneg h₁.1 h₂.1]⟩

theorem IsColouring.mixing [IsProbabilityMeasure μ] : (∀ a : ℤ × ℤ, μ.map (fun σ x => σ (x + a)) = μ) ∧
    Mixing μ (fun (a : ℤ × ℤ) σ x => σ (x + a)) cofinite := by
  have hm (a : ℤ × ℤ) : Measurable fun (σ : ℤ × ℤ → Set.Icc 1 q) x => σ (x + a) := measurable_pi_iff.2 fun x => measurable_pi_apply _
  have hi a : μ.map (fun σ x => σ (x + a)) = μ := by
    refine ext_of_cylinders _ _ (fun _ => c) fun A ξ => (measureReal_eq_measureReal_iff).1 ?_
    have e : (fun (σ : ℤ × ℤ → Set.Icc 1 q) x => σ (x + a)) ⁻¹' cyl A ξ = cyl (A.map (addRightEmbedding a)) fun x => ξ (x - a) := by
      ext σ
      simp only [cyl, Set.mem_preimage, Set.mem_ofPred_eq, forall_mem_map, addRightEmbedding_apply, add_sub_cancel_right]
    have hs : Measurable fun ω : Bond → Bool => ω ∘ shift a := measurable_pi_iff.2 fun e => measurable_pi_apply _
    refine (map_measureReal_apply (hm a) measurableSet_cyl).trans ((congrArg μ.real e).trans ((h ..).trans (.trans ?_ (h A ξ).symm)))
    conv_rhs => rw [← map_state (T := shift a) (lat_shift a), integral_map hs.aemeasurable (measurable_kernel finite_incident).aestronglyMeasurable]
    simp only [kernel_shift]
  refine ⟨hi, .of_piSystem (fun a => ⟨hm a, hi a⟩) (generateFrom_cylinders _ _) (isPiSystem_cylinders _ _) ?_⟩
  rintro _ ⟨A, ξ, rfl⟩ _ ⟨B, η, rfl⟩
  exact h.mixing_cyl

theorem IsColouring.one_site (x : ℤ × ℤ) (d : Set.Icc 1 q) :
    μ.real {σ | σ x = d} = (q : ℝ)⁻¹ + (state P lat b).toMeasure.real {ω | label lat ω x = none} * ((if d = c then 1 else 0) - (q : ℝ)⁻¹) := by
  have hm : MeasurableSet {ω | label lat ω x = none} := (isClosed_lab finite_incident (some x) none).measurableSet
  have e ω : kernel c lat {x} (fun _ => d) ω = (q : ℝ)⁻¹ + {ω | label lat ω x = none}.indicator (fun _ => (if d = c then 1 else 0) - (q : ℝ)⁻¹) ω := by
    by_cases hx : label lat ω x = none
    · simp [kernel, finite, hx]
    · simp [kernel, finite, hx, erase_eq_of_notMem, Ne.symm hx]
  have h' := h {x} fun _ => d
  simp only [e] at h'
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm), integral_indicator_const _ hm] at h'
  simpa [cyl] using h'

theorem IsColouring.two_point [IsProbabilityMeasure μ] (hφ : (state P lat b).toMeasure {ω | ∃ x, label lat ω x = none} = 0) (x y : ℤ × ℤ) :
    μ.real {σ | σ x = σ y} = (q : ℝ)⁻¹ + (1 - (q : ℝ)⁻¹) * (state P lat b).toMeasure.real {ω | (graph lat ω).Reachable x y} := by
  have hq : (q : ℝ) ≠ 0 := by have := c.2.1.trans c.2.2; positivity
  have hr := (isOpen_reachable (s := lat) x y).measurableSet
  have e d : ∀ᵐ ω ∂(state P lat b).toMeasure, kernel c lat {x, y} (fun _ => d) ω =
      (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ + {ω | (graph lat ω).Reachable x y}.indicator (fun _ => 1 - (q : ℝ)⁻¹) ω) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hφ] with ω hω
    have hf x : label lat ω x ≠ none := fun h => hω ⟨x, h⟩
    have hl : label lat ω x = label lat ω y ↔ ω ∈ {ω | (graph lat ω).Reachable x y} :=
      label_eq_iff.trans (or_iff_left fun h => hf x (label_eq_none.2 h.1))
    by_cases hxy : label lat ω x = label lat ω y
    · simp [kernel, finite, hf, Set.indicator_of_mem (hl.1 hxy), hxy, erase_eq_of_notMem, (hf y).symm]
    · simp [kernel, finite, hf, Set.indicator_of_notMem (hxy ∘ hl.2), erase_eq_of_notMem, (hf _).symm, card_pair hxy, sq]
  have hs : {σ : ℤ × ℤ → Set.Icc 1 q | σ x = σ y} = ⋃ d ∈ univ, cyl {x, y} fun _ => d := by
    ext σ
    simp only [Set.mem_iUnion, mem_univ, exists_true_left]
    exact ⟨fun h => ⟨σ x, by simpa [cyl] using h.symm⟩, fun ⟨d, h⟩ => (h x (by simp)).trans (h y (by simp)).symm⟩
  rw [hs, measureReal_biUnion_finset (fun a _ b _ hab => Set.disjoint_left.2 fun σ h h' => hab ((h x (by simp)).symm.trans (h' x (by simp))))
    fun d _ => measurableSet_cyl]
  simp only [h _ _, integral_congr_ae (e _), integral_const_mul]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hr), integral_indicator_const _ hr]
  simp [mul_comm, hq]

end PottsDiscontinuity.RC
