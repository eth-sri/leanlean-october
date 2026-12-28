module

public import PottsDiscontinuity.RC.Colouring

/-! # Existence of the Potts limits

The boundary term of the Hamiltonian is an edge from a boundary site to one of its neighbours outside the box. -/

@[expose] public section

open Finset Function MeasureTheory Filter Topology
open scoped Classical

namespace PottsDiscontinuity.RC

variable {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) {n : ℕ} (i : Fin (q + 1))

noncomputable def pottsParam : Param where
  p := 1 - Real.exp (-β)
  q := q
  pos := by simpa using hβ
  lt := by linarith [Real.exp_pos (-β)]
  one_le := by exact_mod_cast hq

/-- The colour of the infinite clusters. -/
def col : Set.Icc 1 q := if h : 1 ≤ (i : ℕ) then ⟨i, h, by omega⟩ else ⟨1, le_rfl, hq⟩

/-- A neighbour outside the box. -/
def out (n : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
  if x.1 = n then (x.1 + 1, x.2) else if x.1 = -n then (x.1 - 1, x.2) else if x.2 = n then (x.1, x.2 + 1) else (x.1, x.2 - 1)

theorem out_spec {x : ℤ × ℤ} (hx : x ∈ vertexBoundary (box n)) : squareLattice.Adj x (out n x) ∧ out n x ∉ box n := by
  obtain ⟨hx, y, h, hy⟩ := hx
  have h : |x.1 - y.1| + |x.2 - y.2| = 1 := h
  have h₁ := abs_le.1 (show |x.1 - y.1| ≤ 1 by linarith [abs_nonneg (x.2 - y.2)])
  have h₂ := abs_le.1 (show |x.2 - y.2| ≤ 1 by linarith [abs_nonneg (x.1 - y.1)])
  have h₃ : x.1 = y.1 ∨ x.2 = y.2 := by
    by_contra h'
    push Not at h'
    have := Int.one_le_abs (sub_ne_zero.2 h'.1)
    have := Int.one_le_abs (sub_ne_zero.2 h'.2)
    omega
  simp only [box, mem_product, mem_Icc] at hx hy ⊢
  unfold out
  change |_ - _| + |_ - _| = (1 : ℤ) ∧ _
  split_ifs <;> simp <;> omega

/-- The boundary sites which interact with the exterior. -/
abbrev Ghost (n : ℕ) (i : Fin (q + 1)) := {x : ↥(box n : Set (ℤ × ℤ)) // i ≠ 0 ∧ x.1 ∈ vertexBoundary (box n)}

abbrev Edges (n : ℕ) (i : Fin (q + 1)) := (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet ⊕ Ghost n i

/-- The edges which carry the interaction: those of the box and one for each boundary site when `i ≠ 0`. -/
def edge (n : ℕ) (i : Fin (q + 1)) : Edges n i → Bond :=
  Sum.elim (boxEdge (box n)) fun x => ⟨s(x.1.1, out n x.1.1), (out_spec x.2.2).1⟩

theorem edge_injective : Injective (edge n i) := by
  refine (boxEdge (box n)).injective.sumElim (fun x y h => Subtype.ext (Subtype.ext ?_)) fun e x h => ?_
  · rcases Sym2.eq_iff.1 (Subtype.ext_iff.1 h) with h | h
    · exact h.1
    · exact ((out_spec y.2.2).2 (h.1 ▸ x.1.2)).elim
  · exact (out_spec x.2.2).2 (mem_range_boxEdge.1 ⟨e, h⟩).2

/-- The boundary configuration, which is open outside the box when `i ≠ 0`. -/
noncomputable def bdry (n : ℕ) (i : Fin (q + 1)) (e : Bond) : Bool := i ≠ 0 ∧ ∀ x ∈ lat e, x ∉ box n

noncomputable abbrev conf (n : ℕ) (i : Fin (q + 1)) (τ : Edges n i → Bool) : Bond → Bool := extend (edge n i) τ (bdry n i)

theorem label_out (τ) {x : ℤ × ℤ} (hx : x ∉ box n) (hi : i ≠ 0) : label lat (conf n i τ) x = none := by
  refine label_eq_none.2 (infinite_cluster_of_notMem hx fun e he => ?_)
  rw [conf, extend_apply']
  · simpa [bdry, hi] using he
  · rintro ⟨e | x, rfl⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ lat (boxEdge (box n) e) := ⟨_, Sym2.out_fst_mem _⟩
      obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx
      exact he _ hx y.2
    · exact he x.1.1 (Sym2.mem_mk_left _ _) x.1.2

theorem finite_cluster {ω : Bond → Bool} (h : {e | ω e = true}.Finite) (x : ℤ × ℤ) : (cluster lat ω x).Finite := by
  refine ((h.biUnion fun e _ => (lat e).toFinset.finite_toSet).insert x).subset fun y hy => ?_
  rcases (SimpleGraph.reachable_iff_reflTransGen _ _).1 hy with _ | ⟨_, h⟩
  · exact .inl rfl
  · obtain ⟨⟨e, he, h'⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
    exact .inr (Set.mem_biUnion he (by simp [h']))

theorem label_ne_none (τ) (x : ℤ × ℤ) (hi : i = 0) : label lat (conf n i τ) x ≠ none := by
  refine fun h => label_eq_none.1 h (finite_cluster ((Set.finite_range (edge n i)).subset fun e he => by_contra fun h' => ?_) x)
  rw [Set.mem_ofPred_eq, conf, extend_apply' _ _ _ h'] at he
  simp [bdry, hi] at he

theorem coe_box_card (n : ℕ) : ((n : ℤ), (0 : ℤ)) ∈ vertexBoundary (box n) := by
  refine ⟨by simp [box], (n + 1, 0), ?_, by simp [box]⟩
  change |_ - _| + |_ - _| = (1 : ℤ)
  simp

theorem exp_hamiltonian (σ : ↥(box n : Set (ℤ × ℤ)) → Set.Icc 1 q) : Real.exp (-β * pottsHamiltonian q (box n) i σ) =
    Real.exp β ^ Fintype.card (Edges n i) * ∏ k, (if Agree (col hq i) σ (lat (edge n i k)) then 1 else 1 - (pottsParam hq hβ).p) := by
  have h₁ (e : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet) : Agree (col hq i) σ (lat (edge n i (.inl e))) ↔ ∀ x ∈ e.1, ∀ y ∈ e.1, σ x = σ y := by
    change (∀ x ∈ e.1.map Subtype.val, ∀ y ∈ e.1.map Subtype.val, _) ↔ _
    simp only [Sym2.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, outer_coe]
  have h₂ (x : Ghost n i) : Agree (col hq i) σ (lat (edge n i (.inr x))) ↔ σ x.1 = col hq i := by
    change (∀ y ∈ s(x.1.1, out n x.1.1), ∀ z ∈ s(x.1.1, out n x.1.1), _) ↔ _
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, outer_coe, outer_notMem σ (out_spec x.2.2).2, true_and, and_true]
    exact ⟨And.left, fun h => ⟨h, h.symm⟩⟩
  have h₃ (x : ↥(box n : Set (ℤ × ℤ))) : (x.1 ∈ vertexBoundary (box n) ∧ (σ x : ℕ) = (i : ℕ)) ↔ (i ≠ 0 ∧ x.1 ∈ vertexBoundary (box n)) ∧ σ x = col hq i := by
    have h := (σ x).2.1
    by_cases hi : i = 0
    · simp [hi]; omega
    · have h' : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hi (Fin.ext h)
      simp [hi, col, h', Subtype.ext_iff]
  have h : -β * pottsHamiltonian q (box n) i σ = ∑ k, if Agree (col hq i) σ (lat (edge n i k)) then β else 0 := by
    rw [Fintype.sum_sum_type, pottsHamiltonian]
    simp only [h₁, h₂, h₃]
    rw [← Finset.sum_subtype (univ.filter fun x : ↥(box n : Set (ℤ × ℤ)) => i ≠ 0 ∧ x.1 ∈ vertexBoundary (box n)) (by simp) fun x => if σ x = col hq i then β else 0, sum_filter]
    rw [show ∀ a b : ℝ, -β * (-a - b) = β * a + β * b from fun a b => by ring]
    simp only [← ite_and, mul_sum, mul_ite, mul_one, mul_zero]
  rw [h, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  split_ifs <;> simp [pottsParam, ← Real.exp_add]

theorem count_conf (τ : Edges n i → Bool) : count lat (box n ∪ ends lat (edge n i)) (conf n i τ) = (finite lat (conf n i τ) (box n)).card + if i = 0 then 0 else 1 := by
  split_ifs with hi
  · have h : ends lat (edge n i) ⊆ box n := fun x hx => by
      obtain ⟨k | k, hk⟩ := mem_ends_iff.1 hx
      · obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hk
        exact y.2
      · exact (k.2.1 hi).elim
    rw [union_eq_left.2 h, finite, erase_eq_of_notMem fun h => ?_]
    · rfl
    · obtain ⟨x, -, hx⟩ := mem_image.1 h
      exact label_ne_none i τ x hi hx
  · rw [finite, ← card_insert_of_notMem (notMem_erase none _), insert_erase_eq_insert, count]
    congr 1
    ext z
    simp only [image_union, mem_union, mem_image, mem_insert]
    constructor
    · rintro (h | ⟨x, -, rfl⟩)
      · exact .inr h
      · by_cases hx : x ∈ box n
        exacts [.inr ⟨x, hx, rfl⟩, .inl (label_out i τ hx hi)]
    · rintro (rfl | h)
      · let x : Ghost n i := ⟨⟨_, (coe_box_card n).1⟩, hi, coe_box_card n⟩
        exact .inr ⟨out n x.1.1, mem_ends (.inr x) (Sym2.mem_mk_right _ _), label_out i τ (out_spec x.2.2).2 hi⟩
      · exact .inl h

theorem weight_conf (τ : Edges n i → Bool) : weight (pottsParam hq hβ) lat (edge n i) (box n ∪ ends lat (edge n i)) (conf n i τ) = (q : ℝ) ^ (if i = 0 then 0 else 1) *
    ((∏ k, if τ k then (pottsParam hq hβ).p else 1 - (pottsParam hq hβ).p) * (q : ℝ) ^ (finite lat (conf n i τ) (box n)).card) := by
  rw [weight, count_conf, pow_add]
  simp only [conf, (edge_injective i).extend_apply]
  change _ * ((q : ℝ) ^ _ * (q : ℝ) ^ _) = _
  ring

theorem potts_cylinder {A : Finset (ℤ × ℤ)} (hA : A ⊆ box n) (ξ : ℤ × ℤ → Set.Icc 1 q) :
    (∑ σ : ↥(box n : Set (ℤ × ℤ)) → Set.Icc 1 q, if ∀ x ∈ A, ∃ h : x ∈ box n, σ ⟨x, h⟩ = ξ x then pottsProb q (box n) β i σ else 0) =
      ∫ ω, kernel (col hq i) lat A ξ ω ∂(law (pottsParam hq hβ) lat (edge n i) (bdry n i)).toMeasure := by
  have hes {A : Finset (ℤ × ℤ)} (hA : A ⊆ box n) := edwards_sokal (P := pottsParam hq hβ) (c := col hq i) (ξ := ξ) (s := lat) (Λ := box n) (j := edge n i) (η := bdry n i) (edge_injective i)
    (fun e _ he x hx => by simp only [bdry, decide_eq_true_eq] at he; exact he.2 x hx) (fun τ k _ x hx hx' => by
      rcases k with e | ⟨y, hi, -⟩
      · obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx
        exact (hx' y.2).elim
      · exact label_out i τ hx' hi) hA
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₀ := hes (empty_subset _)
  simp only [show ∀ σ, Matches ∅ ξ σ from fun _ _ h => absurd h (notMem_empty _), ite_true, kernel_empty, mul_one] at h₀
  have h₁ := hes hA
  rw [integral_law (edge_injective i) (U := box n ∪ ends lat (edge n i)) subset_union_right]
  simp only [weight_conf, mul_assoc, ← mul_sum]
  rw [mul_div_mul_left _ _ (pow_pos hq' _).ne', ← h₁, ← h₀, sum_div]
  refine sum_congr (by ext; simp) fun σ _ => ?_
  have hc : (∀ x ∈ A, ∃ h : x ∈ box n, σ ⟨x, h⟩ = ξ x) ↔ Matches A ξ σ :=
    ⟨fun h x hx => (h x hx).2, fun h x hx => ⟨hA hx, h ⟨x, hA hx⟩ hx⟩⟩
  simp only [hc]
  split_ifs
  · simp only [pottsProb, exp_hamiltonian hq hβ, ← mul_sum]
    rw [mul_div_mul_left _ _ (pow_pos (Real.exp_pos β) _).ne']
    exact congrArg _ (sum_congr (by ext; simp) fun _ _ => rfl)
  · rw [zero_div]

include hq in
/-- A family of cylinder limits is realised by a measure. -/
theorem exists_potts_limit {m : Finset (ℤ × ℤ) → (ℤ × ℤ → Set.Icc 1 q) → ℝ} (h : ∀ A ξ, Tendsto (fun n =>
    ∑ σ : ↥(box n : Set (ℤ × ℤ)) → Set.Icc 1 q, if ∀ x ∈ A, ∃ h : x ∈ box n, σ ⟨x, h⟩ = ξ x then pottsProb q (box n) β i σ else 0) atTop (𝓝 (m A ξ))) :
    ∃ μ : Measure (ℤ × ℤ → Set.Icc 1 q), IsPottsInfiniteVolumeLimit q β i μ ∧ ∀ A ξ, μ.real (cyl A ξ) = m A ξ := by
  have : Nonempty (Set.Icc 1 q) := ⟨col hq i⟩
  let ν (n : ℕ) : ProbabilityMeasure (ℤ × ℤ → Set.Icc 1 q) := finLaw (fun σ : ↥(box n : Set (ℤ × ℤ)) → Set.Icc 1 q => Real.exp (-β * pottsHamiltonian q (box n) i σ))
    (fun _ => Real.exp_pos _) (outer (col hq i))
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq ν
  have hA (A : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → Set.Icc 1 q) : μ.toMeasure.real (cyl A ξ) = m A ξ := by
    have hc : IsClopen (cyl A ξ) := isClopen_agree A ξ
    refine tendsto_nhds_unique ((NNReal.continuous_coe.tendsto _).comp (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ hc))
      (((h A ξ).comp hφ.tendsto_atTop).congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually ((eventually_all_finset A).2 fun x _ => eventually_mem_box x)] with n hn
    refine .trans ?_ (finLaw_real _ (fun _ => Real.exp_pos _) _ hc.isOpen.measurableSet).symm
    rw [comp_apply, sum_div]
    refine sum_congr (by ext; simp) fun σ _ => ?_
    have hc : (∀ x ∈ A, ∃ h : x ∈ box (φ n), σ ⟨x, h⟩ = ξ x) ↔ outer (col hq i) σ ∈ cyl A ξ :=
      forall₂_congr fun x hx => by simp [outer, hn x hx]
    simp only [hc]
    split_ifs
    · rw [pottsProb]
    · rw [zero_div]
  exact ⟨μ, ⟨inferInstance, fun A ξ => by have := hA A ξ; exact this ▸ h A ξ⟩, hA⟩

/-- The Potts limits are obtained by colouring the clusters of the free or the wired state. -/
theorem exists_potts (h : ∀ T : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ)), Tendsto (fun n => (law (pottsParam hq hβ) lat (edge n i) (bdry n i)).toMeasure.real
      {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2}) atTop (𝓝 ((state (pottsParam hq hβ) lat (decide (i ≠ 0))).toMeasure.real {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2}))) :
    ∃ μ : Measure (ℤ × ℤ → Set.Icc 1 q), IsPottsInfiniteVolumeLimit q β i μ ∧ IsColouring (pottsParam hq hβ) (decide (i ≠ 0)) (col hq i) μ :=
  exists_potts_limit hq i fun A ξ => (tendsto_kernel finite_incident h).congr' (by
    filter_upwards [(eventually_all_finset A).2 fun x _ => eventually_mem_box x] with n hn
    exact (potts_cylinder hq hβ i hn ξ).symm)

/-! ### Convergence of the box laws -/

variable {P : Param}

def Conn (ω : Bond → Bool) : Option (ℤ × ℤ) × Option (ℤ × ℤ) → Prop
  | (some x, some y) => (graph lat ω).Reachable x y
  | (none, none) => True
  | _ => False

theorem lab_eq_iff {ω : Bond → Bool} (h : ∀ x, label lat ω x ≠ none) : ∀ i, lab lat ω i.1 = lab lat ω i.2 ↔ Conn ω i
  | (some x, some y) => label_eq_iff.trans (or_iff_left fun h' => h x (label_eq_none.2 h'.1))
  | (none, none) => iff_of_true rfl trivial
  | (some x, none) => iff_of_false (h x) id
  | (none, some x) => iff_of_false (fun h' => h x h'.symm) id

theorem tendsto_free (h : (state P lat false).toMeasure {ω | ∃ x, label lat ω x = none} = 0) (hi : i = 0) (T : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    Tendsto (fun n => (law P lat (edge n i) (bdry n i)).toMeasure.real {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2}) atTop
      (𝓝 ((state P lat false).toMeasure.real {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2})) := by
  have hm : MeasurableSet {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2} := by
    simp only [Set.ofPred_forall]
    exact T.measurableSet_biInter fun i _ => (isClosed_lab finite_incident i.1 i.2).measurableSet
  have hu : IsUpperSet {ω | ∀ i ∈ T, Conn ω i} := fun ω ω' h hω i hi => by
    have := hω i hi
    rcases i with ⟨_ | x, _ | y⟩
    exacts [this, this, this, SimpleGraph.Reachable.mono (graph_mono h) this]
  have ho : IsOpen {ω | ∀ i ∈ T, Conn ω i} := by
    simp only [Set.ofPred_forall]
    refine isOpen_biInter_finset fun i _ => ?_
    rcases i with ⟨_ | x, _ | y⟩
    exacts [isOpen_univ, isOpen_empty, isOpen_empty, isOpen_reachable x y]
  have h₁ : (state P lat false).toMeasure.real {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2} = (state P lat false).toMeasure.real {ω | ∀ i ∈ T, Conn ω i} := by
    refine measureReal_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω
    exact propext (forall₂_congr fun i _ => lab_eq_iff (fun x hx => hω ⟨x, hx⟩) i)
  rw [h₁]
  refine ((tendsto_open hu ho).comp tendsto_boxEdge).congr fun n => ?_
  have hb : bdry n i = fun _ => false := by ext; simp [bdry, hi]
  have hr : Set.range (boxEdge (box n)) = Set.range (edge n i) := by
    ext e
    exact ⟨fun ⟨a, h⟩ => ⟨.inl a, h⟩, fun ⟨a, h⟩ => a.casesOn (fun a h => ⟨a, h⟩) (fun a _ => (a.2.1 hi).elim) h⟩
  have h₂ : (law P lat (edge n i) (bdry n i)).toMeasure.real {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2} = prob P lat (boxEdge (box n)) (fun _ => false) {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2} := by
    rw [law_real hm, hb]
    exact prob_range (edge_injective i) (boxEdge _).injective hr _
  rw [comp_apply, show (⊥ : Bond → Bool) = fun _ => false from rfl, vol_box ho.measurableSet, h₂]
  refine prob_congr fun σ => forall₂_congr fun k _ => (lab_eq_iff (fun x hx => label_eq_none.1 hx (finite_cluster ((Set.finite_range (boxEdge (box n))).subset fun e he => by_contra fun h' => ?_) x)) k).symm
  rw [Set.mem_ofPred_eq, extend_apply' _ _ _ h'] at he
  simp at he

/-- The edges which touch a box. -/
noncomputable def touch (n : ℕ) : Finset Bond := ((box n).finite_toSet.biUnion fun x _ => finite_incident x).toFinset

theorem mem_touch {e : Bond} : e ∈ touch n ↔ ∃ x ∈ lat e, x ∈ box n := by simp [touch, and_comm]

theorem card_corners (hn : 0 < n) (hi : i ≠ 0) (K : Finset Bond) (hK : ∀ e ∈ K, e ∈ touch n ∧ e ∉ Set.range (edge n i)) : K.card ≤ 4 := by
  let S : Finset ℤ := {(n : ℤ), (-n : ℤ)}
  have hS : (S ×ˢ S).card ≤ 4 := by
    rw [card_product]
    exact Nat.mul_le_mul (card_le_two (a := (n : ℤ))) (card_le_two (a := (n : ℤ)))
  rw [← card_image_of_injective K (f := lat) Subtype.val_injective]
  let T : Finset (Sym2 (ℤ × ℤ)) := (S ×ˢ S).image fun c => s(c, (c.1, if c.2 = n then c.2 + 1 else c.2 - 1))
  have hT : T.card ≤ 4 := card_image_le.trans hS
  refine (card_le_card (t := T) fun e he => ?_).trans hT
  obtain ⟨⟨e, he'⟩, he₁, rfl⟩ := mem_image.1 he
  obtain ⟨h, hr⟩ := hK _ he₁
  obtain ⟨x, hx, hxb⟩ := mem_touch.1 h
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
  have hy : y ∉ box n := fun hy => hr (by
    obtain ⟨a, ha⟩ := mem_range_boxEdge.2 ⟨hxb, hy⟩
    exact ⟨.inl a, ha⟩)
  have hy' : y ≠ out n x := by
    rintro rfl
    exact hr ⟨.inr ⟨⟨x, hxb⟩, hi, hxb, _, he', hy⟩, rfl⟩
  have h : |x.1 - y.1| + |x.2 - y.2| = 1 := he'
  have h₁ := abs_le.1 (show |x.1 - y.1| ≤ 1 by linarith [abs_nonneg (x.2 - y.2)])
  have h₂ := abs_le.1 (show |x.2 - y.2| ≤ 1 by linarith [abs_nonneg (x.1 - y.1)])
  have h₃ : x.1 = y.1 ∨ x.2 = y.2 := by
    by_contra h'
    push Not at h'
    have := Int.one_le_abs (sub_ne_zero.2 h'.1)
    have := Int.one_le_abs (sub_ne_zero.2 h'.2)
    omega
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only [box, mem_product, mem_Icc] at hxb hy
  refine mem_image.2 ⟨(x₁, x₂), ?_, congrArg _ ?_⟩
  · simp only [out, S, mem_product, mem_insert, mem_singleton, ne_eq] at hy' ⊢
    split_ifs at hy' <;> simp only [Prod.mk.injEq] at hy' <;> omega
  · simp only [out, ne_eq] at hy' ⊢
    split_ifs at hy' ⊢ <;> simp only [Prod.mk.injEq] at hy' ⊢ <;> omega

theorem tendsto_wired (hi : i ≠ 0) (T : Finset (Option (ℤ × ℤ) × Option (ℤ × ℤ))) :
    Tendsto (fun n => (law P lat (edge n i) (bdry n i)).toMeasure.real {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2}) atTop
      (𝓝 ((state P lat true).toMeasure.real {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2})) := by
  have hu : IsUpperSet {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2} := fun ω ω' h hω i hi => lab_mono h _ _ (hω i hi)
  have hc : IsClosed {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun i _ => isClosed_lab finite_incident i.1 i.2
  let B n : Set (Bond → Bool) := {ω | ∀ e ∉ Set.range (edge n i), ω e = bdry n i e}
  have hB n : MeasurableSet (B n) := by
    refine IsClosed.measurableSet ?_
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_eq (continuous_apply e) continuous_const
  have hr {n e} (h : e ∈ Set.range (boxEdge (box n))) : e ∈ Set.range (edge n i) := h.imp' .inl fun _ h => h
  have ht {n} : Set.range (edge n i) ⊆ Set.range (Subtype.val : touch n → Bond) := by
    rintro _ ⟨e | x, rfl⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ lat (boxEdge (box n) e) := ⟨_, Sym2.out_fst_mem _⟩
      obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx
      exact ⟨⟨_, mem_touch.2 ⟨_, hx, y.2⟩⟩, rfl⟩
    · exact ⟨⟨_, mem_touch.2 ⟨x.1.1, Sym2.mem_mk_left _ _, x.1.2⟩⟩, rfl⟩
  have hb {n e} (h : e ∉ Set.range (Subtype.val : touch n → Bond)) : bdry n i e = (⊤ : Bond → Bool) e := by
    have : ∀ x ∈ lat e, x ∉ box n := fun x hx hx' => h ⟨⟨e, mem_touch.2 ⟨x, hx, hx'⟩⟩, rfl⟩
    simpa [bdry, hi] using this
  have hp := P.lt
  refine (tendsto_cond (P := P) (s := lat) hu hc (F := touch) (B := B) (β := (1 - P.p) ^ 4) ?_ (fun G => ?_) hB (pow_pos (by linarith) 4) ?_).congr fun n => ?_
  · refine tendsto_atTop_mono (fun n e he => ?_) tendsto_boxEdge
    obtain ⟨⟨e, he'⟩, h⟩ := ht (hr (n := n) (by simpa using he))
    exact h ▸ he'
  · filter_upwards [tendsto_boxEdge.eventually_ge_atTop G] with n hn ω ω' h hω e he
    exact (h e fun h' => he (hr (by simpa using hn h'))).symm.trans (hω e he)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [law_real (hB n)]
    let K : Finset (touch n) := univ.filter fun e => e.1 ∉ Set.range (edge n i)
    have hK : K.card ≤ 4 := by
      rw [← card_map (.subtype _)]
      refine card_corners i hn hi _ fun e he => ?_
      obtain ⟨e, he₁, rfl⟩ := mem_map.1 he
      exact ⟨e.2, (mem_filter.1 he₁).2⟩
    have h := prob_close_all (P := P) (s := lat) (η := ⊤) (Subtype.val_injective (p := (· ∈ touch n))) K .univ
    simp only [Set.mem_univ, Set.ofPred_true, prob_univ, mul_one, true_and] at h
    refine (pow_le_pow_of_le_one (by linarith) (by linarith [P.pos]) hK).trans (h.trans (prob_mono fun σ hσ e he => ?_))
    by_cases h' : e ∈ touch n
    · rw [show bdry n i e = false by simpa [bdry, hi] using mem_touch.1 h']
      exact hσ ⟨e, h'⟩ (by simpa [K] using he)
    · have h' : e ∉ Set.range (Subtype.val : touch n → Bond) := by simpa using h'
      rw [extend_apply' _ _ _ h', hb h']
  · have h := prob_inter (P := P) (s := lat) (η := ⊤) (ζ := bdry n i) (Subtype.val_injective (p := (· ∈ touch n))) (edge_injective i) ht (fun e he => hb he) {ω | ∀ i ∈ T, lab lat ω i.1 = lab lat ω i.2}
    rw [law_real hc.measurableSet, law_real (hc.measurableSet.inter (hB n)), law_real (hB n)]
    exact (div_eq_iff (prob_agree_pos fun e he => hb he).ne').2 h

/-- All Potts limits are colourings of the free or the wired state, if the free state does not percolate. -/
theorem exists_potts' (h : (state (pottsParam hq hβ) lat false).toMeasure {ω | ∃ x, label lat ω x = none} = 0) :
    ∃ μ : Measure (ℤ × ℤ → Set.Icc 1 q), IsPottsInfiniteVolumeLimit q β i μ ∧ IsColouring (pottsParam hq hβ) (decide (i ≠ 0)) (col hq i) μ := by
  refine exists_potts hq hβ i fun T => ?_
  by_cases hi : i = 0
  · simpa [hi] using tendsto_free i h hi T
  · simpa [hi] using tendsto_wired i hi T

end PottsDiscontinuity.RC
