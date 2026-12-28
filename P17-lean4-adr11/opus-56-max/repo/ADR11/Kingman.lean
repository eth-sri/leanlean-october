module

public import ADR11.Forest

/-! # Kingman's coalescent on forests -/

@[expose] public section

namespace ADR11

open Finset NormedSpace Filter Topology Matrix
open scoped Matrix.Norms.Operator
variable {L K : Type*} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]

theorem expEntry {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (F G : n) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (Q ^ k) F G) (exp Q F G) :=
  (exp_series_hasSum_exp' (𝕂 := ℝ) Q).map (entryAddMonoidHom ℝ F G) (continuous_id.matrix_elem F G)

/-- `good` is closed under the transitions of Kingman's coalescent. -/
def Clo (good : St L → Prop) : Prop := ∀ F, good F → ∀ G, kingmanGenerator F G ≠ 0 → good G

/-- If `Q` acts on the functions `U w` at good states through `w ↦ R w`, then so does its exponential. -/
theorem expU {W : Type*} {good : St L → Prop} (hg : Clo good) {U : W → St L → ℝ} {R : W → W}
    (h : ∀ F, good F → ∀ w, (kingmanGenerator *ᵥ U w) F = U (R w) F) (t : ℝ) (w) {F} (hF : good F) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (t ^ k * U (R^[k] w) F)) ((kingmanTransition t *ᵥ U w) F) := by
  convert hasSum_sum fun G _ => (expEntry (t • kingmanGenerator) F G).mul_right (U w G) using 2 with k
  simp_rw [smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  congr
  change _ = (kingmanGenerator ^ k *ᵥ U w) F
  induction k generalizing F with
  | zero => simp
  | succ =>
    rw [pow_succ', ← mulVec_mulVec, Function.iterate_succ_apply', ← h F hF]
    refine sum_congr rfl fun G => ?_
    by_cases h1 : kingmanGenerator F G = 0
    · simp [h1]
    · exact by aesop
  rfl

theorem eig {good : St L → Prop} (hg : Clo good) {v : St L → ℝ} {c : ℝ}
    (h : ∀ F, good F → (kingmanGenerator *ᵥ v) F = c * v F) (t : ℝ) {F} (hF : good F) :
    (kingmanTransition t *ᵥ v) F = Real.exp (t * c) * v F := by
  have := expU hg (U := fun a : ℝ => a • v) (R := (c * ·)) fun F hF a => by simp [mulVec_smul, h F hF]; ring t 1 hF
  rw [one_smul] at this
  refine this.unique ?_
  rw [Real.exp_eq_exp_ℝ]
  convert (expSeries_div_hasSum_exp _).mul_right (v F) using 2 with
  simp
  ring

/-- The exponential of a matrix with nonnegative off-diagonal entries. -/
theorem exp_pos {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (h : ∀ F G, F ≠ G → 0 ≤ M F G) (F G) :
    0 ≤ exp M F G ∧ (F ≠ G → 0 < M F G → 0 < exp M F G) := by
  let c := ∑ F, |M F F|
  let N := M + diagonal fun _ => c
  have h1 (F G) : N F G = M F G + if F = G then c else 0 := rfl
  have h2 (F G) : 0 ≤ N F G := by
    rw [h1]
    split_ifs with h3
    · subst h3; linarith [neg_abs_le (M F F), single_le_sum (fun F _ => abs_nonneg (M F F)) (mem_univ F)]
    · simpa using h F G h3
  have h3 (k : ℕ) : ∀ F G, 0 ≤ (N ^ k) F G := by
    induction k with
    | zero => exact fun F G => by rw [pow_zero, one_apply]; positivity
    | succ k ih => exact fun F G => pow_succ N k ▸ sum_nonneg fun H _ => mul_nonneg (ih _ _) (h2 _ _)
  have h4 := le_hasSum (expEntry N F G) 1 fun k _ => mul_nonneg (by positivity) (h3 k F G)
  rw [Matrix.exp_add_of_commute _ _ (by rw [← smul_one_eq_diagonal]; exact (Commute.one_right _).smul_right c), Matrix.exp_diagonal, mul_diagonal,
    Pi.coe_exp, ← Real.exp_eq_exp_ℝ] at h4
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul] at h4
  exact ⟨nonneg_of_mul_nonneg_left ((h2 F G).trans h4) (Real.exp_pos c), fun h5 h6 =>
    pos_of_mul_pos_left ((by simpa [h1, h5] using h6 : 0 < N F G).trans_le h4) (Real.exp_pos c).le⟩

/-- Every cluster of `F` is nonempty, and contained in every root that it meets. -/
def Rd (F : St L) : Prop := ∀ A ∈ F, A.Nonempty ∧ ∀ B ∈ roots F, ∀ l ∈ A, l ∈ B → A ⊆ B

theorem gen_eq {F : St L} (h : Rd F) (v : St L → ℝ) : (kingmanGenerator *ᵥ v) F = flow F v / 2 := by
  have h1 A (hA : A ∈ roots F) := h A (mem_filter.1 hA).1
  have key (G) : 2 * kingmanGenerator F G = ∑ A ∈ roots F, ∑ B ∈ roots F, ((if G = insert (A ∪ B) F then 1 else 0) - if G = F then 1 else 0) := by
    have e {A B} (hA : A ∈ roots F) (hB : B ∈ roots F) : A ∪ B ∈ F ↔ A = B := by grind [roots]
    rw [kingmanGenerator]
    split_ifs with h2 h3
    · subst h2
      rw [sum_congr rfl fun A hA => sum_congr rfl fun B hB => show _ = (if A = B then (1:ℝ) else 0) - 1 by grind]
      simp [Nat.cast_choose_two, sum_sub_distrib]
      ring
    · obtain ⟨A₀, hA, B₀, hB, hn, rfl⟩ := h3
      rw [sum_congr rfl fun A hA' => sum_congr rfl fun B hB' => show _ = (if A = A₀ then if B = B₀ then (1:ℝ) else 0 else 0) + (if A = B₀ then if B = A₀ then 1 else 0 else 0) by
        have h3 : A₀ ∪ B₀ = A ∪ B ↔ A = A₀ ∧ B = B₀ ∨ A = B₀ ∧ B = A₀ := by
          simp only [Finset.ext_iff, mem_union]
          have := And.intro (h1 A hA') (h1 B hB')
          have := And.intro (h1 A₀ hA) (h1 B₀ hB)
          simp only [Finset.Nonempty] at *
          grind
        have := mem_insert_self (A₀ ∪ B₀) F
        grind]
      simp [sum_add_distrib, hA, hB]
      norm_num
    · rw [mul_zero, sum_eq_zero fun A hA => sum_eq_zero fun B hB => by grind]
  rw [eq_div_iff two_ne_zero, mul_comm, mulVec, dotProduct, mul_sum]
  simp_rw [← mul_assoc, key, sum_mul, flow]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  simp [sub_mul, sum_sub_distrib]

theorem Rd.next : Clo (Rd (L := L)) := by
  intro F h G hG
  simp only [kingmanGenerator, Rd] at *
  split_ifs at hG with h1 h2
  · rwa [h1]
  · obtain ⟨A, hA, B, hB, hn, rfl⟩ := h2
    have := h A (mem_filter.1 hA).1
    have := h B (mem_filter.1 hB).1
    simp only [roots, mem_filter] at *
    grind
  · simp at hG

/-- The trace of a set along `ι`. -/
abbrev pl (ι : K → L) (A : Finset L) : Finset K := {k | ι k ∈ A}

/-- The restriction of a forest to the lineages `ι k`. -/
def res (ι : K → L) (F : St L) : St K := (F.image (pl ι)).erase ∅

theorem exists_root {F : St L} {A} (hA : A ∈ F) : ∃ R ∈ roots F, A ⊆ R :=
  let ⟨R, h, hR⟩ := F.exists_le_maximal hA
  ⟨R, mem_filter.2 ⟨hR.1, fun _ hB h' => (hR.2 hB h').antisymm h'⟩, h⟩

theorem roots_res (ι : K → L) {F : St L} (h : Rd F) : roots (res ι F) = ((roots F).image (pl ι)).erase ∅ := by
  have := @exists_root _ _ _ F
  ext
  simp only [Rd, res, roots, mem_filter, mem_erase, mem_image] at *
  constructor
  · rintro ⟨⟨h1, B, hB, rfl⟩, h2⟩
    obtain ⟨R, hR, h3⟩ := this hB
    exact ⟨h1, R, hR, h2 _ ⟨by grind, R, hR.1, rfl⟩ (by grind)⟩
  · grind

theorem rd_res (ι : K → L) {F : St L} (h : Rd F) : Rd (res ι F) := by
  intro A hA
  rw [roots_res ι h]
  simp only [Rd, res, roots, mem_filter, mem_erase, mem_image, nonempty_iff_ne_empty] at *
  grind

theorem gen_res (ι : K → L) {F : St L} (h : Rd F) (u : St K → ℝ) : (kingmanGenerator *ᵥ (u ∘ res ι)) F = (kingmanGenerator *ᵥ u) (res ι F) := by
  have h2 (A B : Finset L) : res ι (insert (A ∪ B) F) = (insert (pl ι A ∪ pl ι B) (res ι F)).erase ∅ := by
    ext; simp [res]; grind
  have h4 (g : Finset K → ℝ) (hg : g ∅ = 0) : ∑ A ∈ roots (res ι F), g A = ∑ A ∈ roots F, g (pl ι A) := by
    rw [roots_res ι h, sum_erase _ hg, sum_image_of_disjoint hg]
    intro A hA B hB hn
    have := h A (mem_filter.1 hA).1
    have := h B (mem_filter.1 hB).1
    simp only [Function.onFun, disjoint_left, roots, SetLike.mem_coe, mem_filter] at *
    grind
  have h6 {A} (hA : A ∈ roots F) : pl ι A = ∅ ∨ pl ι A ∈ res ι F := by
    simp only [res, mem_erase, mem_image]
    grind [roots]
  have h5 : ∅ ∉ res ι F := by simp [res]
  rw [gen_eq h, gen_eq (rd_res ι h), flow, flow, sum_congr rfl fun A hA => sum_congr rfl fun B hB => show _ = u ((insert (A ∪ B) (res ι F)).erase ∅) - u (res ι F) by
    rw [erase_eq_of_notMem]; grind [roots], h4]
  · refine congrArg (· / 2) (sum_congr rfl fun A hA => ?_)
    rw [h4]
    · simp [h2]
    · rcases h6 hA with h | h <;> simp [h, h5]
  · refine sum_eq_zero fun B hB => ?_
    simp [(mem_filter.1 hB).1, h5]

theorem trans_res (ι : K → L) {F : St L} (h : Rd F) (u : St K → ℝ) (t : ℝ) :
    (kingmanTransition t *ᵥ (u ∘ res ι)) F = (kingmanTransition t *ᵥ u) (res ι F) :=
  (expU Rd.next (U := (· ∘ res ι)) (R := (kingmanGenerator *ᵥ ·)) (fun _ h u => gen_res ι h u) t u h).unique
    (expU (good := fun _ => True) (fun _ _ _ _ => trivial) (U := id) (R := (kingmanGenerator *ᵥ ·)) (fun _ _ _ => rfl) t u trivial)

theorem gen0 {F : St L} (h : Rd F) (T : Finset L) :
    kingmanGenerator F (T.image singleton) = if F = T.image singleton then -((#T).choose 2 : ℝ) else 0 := by
  grind [roots, filter_eq_self, kingmanGenerator, card_image_of_injective, singleton_injective]

theorem trans_gen0 {F : St L} (h : Rd F) (T : Finset L) (t : ℝ) :
    kingmanTransition t F (T.image singleton) = if F = T.image singleton then Real.exp (-(t * (#T).choose 2)) else 0 := by
  have := eig Rd.next (v := Pi.single (T.image singleton) 1) (c := -(#T).choose 2) (fun F h => by simp [gen0 h, Pi.single_apply]) t h
  simpa [Pi.single_apply] using this

theorem supp {good : St L → Prop} (hg : Clo good) {F G : St L} {t : ℝ} (h : good F) (hG : kingmanTransition t F G ≠ 0) : good G := by
  by_contra h1
  have h2 {F} (h : good F) : F ≠ G := by rintro rfl; exact h1 h
  have := eig hg (v := Pi.single G 1) (c := 0) (fun F h => by simpa using not_not.1 (mt (hg F h G) h1)) t h
  exact hG (by simpa [Pi.single_apply, h2 h] using this)

theorem trans_nonneg {t : ℝ} (ht : 0 ≤ t) (F G : St L) : 0 ≤ kingmanTransition t F G ∧ (0 < t → 0 < kingmanGenerator F G → 0 < kingmanTransition t F G) := by
  have h {F G : St L} (h : F ≠ G) : 0 ≤ kingmanGenerator F G := by rw [kingmanGenerator, ite_eq_right h.symm]; positivity
  have := exp_pos (M := t • kingmanGenerator) (fun F G h1 => mul_nonneg ht (h h1)) F G
  refine ⟨this.1, fun h1 h2 => this.2 ?_ (mul_pos h1 h2)⟩
  rintro rfl
  simp [kingmanGenerator] at h2
  linarith

theorem dec {F G : St L} (h : Rd F) (hG : Rd G) (h1 : 1 < #(roots G)) {t : ℝ} (ht : 0 ≤ t) : kingmanTransition t F G ≤ Real.exp (-t) := by
  obtain ⟨A, hA, B, hB, hn⟩ := one_lt_card.1 h1
  obtain ⟨a, ha⟩ := (hG A (mem_filter.1 hA).1).1
  obtain ⟨b, hb⟩ := (hG B (mem_filter.1 hB).1).1
  have h4 : res ![a, b] G = univ.image singleton := by
    have h4 : b ∉ A ∧ a ∉ B ∧ ∀ C ∈ G, a ∈ C → b ∉ C := by grind [Rd, roots]
    ext C
    have : C = ∅ ↔ 0 ∉ C ∧ 1 ∉ C := by simp [Finset.ext_iff, Fin.forall_fin_two]
    simp only [res, mem_erase, mem_image, mem_univ, true_and, Finset.ext_iff, mem_filter, mem_singleton, Fin.forall_fin_two, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    grind [roots]
  have h5 := trans_res ![a, b] h (Pi.single (univ.image singleton) 1) t
  have h6 := single_le_sum (f := fun H => kingmanTransition t F H * (Pi.single (univ.image singleton) 1 ∘ res ![a, b]) H)
    (fun H _ => mul_nonneg (trans_nonneg ht _ _).1 (by simp [Pi.single_apply]; positivity)) (mem_univ G)
  change _ ≤ (_ *ᵥ _) F at h6
  rw [h5, mulVec_single_one, col_apply, trans_gen0 (rd_res _ h)] at h6
  simp [h4] at h6
  split_ifs at h6 <;> linarith [Real.exp_pos (-t)]

theorem lim {F G : St L} (h : Rd F) : Tendsto (kingmanTransition · F G) atTop (𝓝 (kingmanAbsorption F G)) := by
  refine MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (f' := fun t => ∑ H, kingmanTransition t F H * kingmanGenerator H G)
    (fun t _ => (entryLinearMap ℝ ℝ F G).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) kingmanGenerator t))
    (integrable_of_isBigO_exp_neg one_pos (Continuous.continuousOn (continuous_finsetSum _ fun H _ => .mul_const (.matrix_elem
      ((NormedSpace.exp_continuous (𝔸 := Matrix (St L) (St L) ℝ)).comp (by fun_prop)) _ _) _)) (.fun_sum fun H _ => ?_))
  by_cases h1 : Rd H ∧ 1 < #(roots H)
  · refine .of_bound |kingmanGenerator H G| ((eventually_ge_atTop 0).mono fun t ht => ?_)
    rw [norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (trans_nonneg ht F H).1]
    gcongr
    simpa using dec h h1.1 h1.2 ht
  · convert Asymptotics.isBigO_zero _ _ with t
    by_cases h2 : kingmanTransition t F H = 0
    · simp [h2]
    have h3 := supp Rd.next h h2
    rw [kingmanGenerator]
    split_ifs with h3 h4
    · simp [Nat.choose_eq_zero_of_lt (show #(roots H) < 2 by grind)]
    · obtain ⟨A, hA, B, hB, hn, -⟩ := h4
      exact absurd ⟨‹_›, one_lt_card.2 ⟨A, hA, B, hB, hn⟩⟩ h1
    · simp
