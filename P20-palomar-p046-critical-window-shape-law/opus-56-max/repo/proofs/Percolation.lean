import proofs.Defs

/-!
All segments of a fixed infinite word are generated from its short segments, unless some row of segments with a common
end splits into two classes without an open mark between them. A geometric series bounds the probability of this.
-/

open Finset MeasureTheory ProbabilityTheory unitInterval HordijkSteelThreshold Classical RAFCriticalWindowQuantitative

abbrev Mark := List Bool × ℕ

instance : IsProbabilityMeasure (ambientCoordLaw a) := ⟨by simp [ambientCoordLaw]⟩
instance : IsProbabilityMeasure (infiniteSplitPi a) := inferInstanceAs (IsProbabilityMeasure (.infinitePi _))

lemma law_true : ambientCoordLaw a {True} = .ofReal a := by simp [ambientCoordLaw]; exact (ENNReal.ofReal_eq_coe_nnreal _).symm
lemma law_false : ambientCoordLaw a {False} = .ofReal (1 - a) := by simp [ambientCoordLaw]; exact (ENNReal.ofReal_eq_coe_nnreal _).symm

lemma marks a (K : Finset J) s :
    (Measure.infinitePi fun _ : J => ambientCoordLaw a) {ω | ∀ z ∈ K, ω z ∈ s} = ambientCoordLaw a s ^ #K := by
  rw [← prod_const]
  exact Measure.infinitePi_pi _ fun _ _ => .of_discrete

/-- the marks of `η` on words of length at most `n` -/
@[grind] def cut n (η : SplitField) z := η z ∧ max z.1.length z.2 ≤ n

/-- generation from all words of length at most `L`, using marks on words of length at most `n` -/
abbrev Gen (c : Mark → Mark) L n ω := InfiniteReversibleGenerated L (currySplitField (cut n (ω ∘ c)))

attribute [grind] currySplitField
attribute [grind intro] InfiniteReversibleGenerated

/-- the segment of the infinite word `x` between `s` and `t` -/
def seg (x : ℕ → Bool) s t := (List.Ico s t).map x

/-- in some row `seg x s (L + n)`, `s < L + n`, there is no open mark between the words with `s ∈ T` and the others -/
def Bad (c : Mark → Mark) x L := ⋃ n, ⋃ T ∈ (range n).powerset, {ω : SplitField | T.Nonempty ∧
  ∀ z ∈ (T ×ˢ (range (L + n) \ T)).image fun p => (seg x (min p.1 p.2) (L + n), max p.1 p.2 - min p.1 p.2), ¬ ω (c z)}

@[grind =] lemma seg_len : (seg x s t).length = t - s := by simp [seg]

lemma seg_add (h : s ≤ t) (h' : t ≤ u) : seg x s t ++ seg x t u = seg x s u := by
  rw [seg, seg, ← List.map_append, List.Ico.append_consecutive h h', seg]

lemma segs (hω : ω ∉ Bad c x L) (h : ∀ s t, s < t → t ≤ L + s → Gen c M n ω (seg x s t)) t (ht : t ≤ n) s (hs : s < t) : Gen c M n ω (seg x s t) := by
  by_contra hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by grind : L ≤ t)
  have e {i j} (h' : i < j) (hj : j < L + m) (ho : ω (c (seg x i (L + m), j - i))) : Gen c M n ω (seg x i (L + m)) ↔ Gen c M n ω (seg x j (L + m)) := by
    rw [← seg_len (x := x), ← seg_add h'.le hj.le] at *
    exact ⟨fun g => .right (by grind) (by grind) g ⟨ho, by grind⟩, fun g => .ligate (segs hω h j (by omega) i h') g ⟨ho, by grind⟩⟩
  refine hω (Set.mem_iUnion.2 ⟨m, Set.mem_iUnion₂.2 ⟨{s ∈ range m | ¬ Gen c M n ω (seg x s (L + m))}, by simp, ⟨s, by grind⟩, forall_mem_image.2 ?_⟩⟩)
  rintro ⟨i, j⟩ hp ho
  have := h j (L + m)
  have := @e i j
  have := @e j i
  clear hω hn h e
  grind

lemma dense (hw : w ≠ []) (h : w.length ≤ n) : {ω | ¬ Gen c L n ω w} ⊆ Bad c w.getI L := fun ω h' => by
  by_contra hω
  have e : seg w.getI 0 w.length = w := List.ext_getElem (by grind) (by simp +contextual [seg, List.Ico.zero_bot, List.getI_eq_getElem])
  exact h' (e ▸ segs hω (fun s t _ _ => .food (by simp [seg, *]) (by grind)) _ h _ (List.length_pos_iff.2 hw))

lemma bad {P : Measure SplitField} {b : ℚ} (hb : 0 < b) (hb1 : b ≤ 1) (hm : ∀ K : Finset Mark, P {ω | ∀ z ∈ K, ¬ ω (c z)} ≤ .ofReal (1 - b) ^ #K) m x :
    0 < seedIndex b hb hb1 m ∧ m * P (Bad c x (2 * seedIndex b hb hb1 m)) ≤ .ofReal (1 / m) := by
  obtain ⟨hk, H⟩ : seedTest b m (seedIndex b hb hb1 m) := Nat.find_spec _
  generalize seedIndex b hb hb1 m = k at *
  have h0 := sub_nonneg.2 hb1
  have hy := pow_nonneg h0 k
  have h1 : (m ^ 2 + 1) * (1 - b) ^ k ≤ b := by
    have h2 := one_add_mul_le_pow (a := -b ^ 2) (by nlinarith) k
    have h3 := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := b) (by linarith) k) hy
    rw [← mul_pow, show (1 - b) * (1 + b) = 1 - b ^ 2 by ring] at h3
    norm_num [molecularContourConstant, ← sub_eq_add_neg] at H h2
    have h5 : (0 : ℚ) ≤ m * (m + 1) := by positivity
    have h6 : (1 - b ^ 2) ^ k ≤ 1 / 2 := by nlinarith
    have h7 : (1 - b) ^ k ≤ 2 * (1 - b ^ 2) ^ k * b := by nlinarith
    nlinarith
  rify at h0 h1 hy
  refine ⟨hk, (mul_le_mul_right ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (g := fun n => .ofReal (1 - b) ^ k * (.ofReal (1 - b) ^ k + .ofReal (1 - b)) ^ n) fun n => ?_)) _).trans ?_⟩
  · rw [← card_range n, ← sum_pow_mul_eq_add_pow, mul_sum, card_range]
    refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun T hT => ?_)
    obtain rfl | hT' := T.eq_empty_or_nonempty
    · simp
    rw [← pow_mul, ← pow_add, ← pow_add]
    refine (measure_mono fun ω h => h.2).trans ((hm _).trans (pow_le_pow_right_of_le_one' (by simpa using hb.le) ?_))
    rw [card_image_of_injOn, card_product, card_sdiff_of_subset (by grind)]
    · have := hT'.card_pos
      have := card_le_card (mem_powerset.1 hT)
      simp only [card_range] at *
      zify [this, (by omega : #T ≤ 2 * k + n)]
      nlinarith
    · rintro ⟨i, j⟩ hi ⟨i', j'⟩ hi' h
      have := congrArg (List.length ∘ Prod.fst) h
      simp at hi hi' h this
      grind
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← mul_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_add hy h0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  field_simp
  linarith

/-- `c` keeps the word of a mark and does not move the position outside the word -/
def Local (c : Mark → Mark) := ∀ z, (c z).1 = z.1 ∧ (c z).2 ≤ max z.1.length z.2

lemma gen_mono {η η' : SplitField} (h : ∀ z, η z → η' z) (hw : InfiniteReversibleGenerated L (currySplitField η) w) :
    InfiniteReversibleGenerated L (currySplitField η') w := by
  induction hw with grind

/-- an infinite closure -/
def unb (c : Mark → Mark) := {ω : SplitField | ReversibleUnbounded 2 (currySplitField (ω ∘ c))}

/-- a word longer than `B` -/
def esc (c : Mark → Mark) B := {ω : SplitField | ∃ w, B < w.length ∧ InfiniteReversibleGenerated 2 (currySplitField (ω ∘ c)) w}

lemma esc_iff (_ : 2 ≤ B) : ω ∈ esc c B ↔ ∃ w, B < w.length ∧ Gen c 2 (2 * B) ω w := by
  refine ⟨fun ⟨w, hw, h⟩ => ?_, fun ⟨w, hw, h⟩ => ⟨w, hw, gen_mono (fun _ h => h.1) h⟩⟩
  by_contra! hn
  refine hn w hw ?_
  clear hw
  induction h with grind

/-- a word longer than `B`, but not every word `1^i`, `i ≤ 2 k`, is generated by the marks on words of length at most `2 B` -/
def E (c : Mark → Mark) k B := esc c B \ {ω | ∀ i ∈ Icc 1 (2 * k), Gen c 2 (2 * B) ω (List.replicate i true)}

lemma two_le_cap r : 2 ≤ recordCap L r := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih.trans (by simp only [recordCap]; omega)

/-- The marks `(1^j w w, p)` with `j ≤ 2 k` and `p ∈ {1, j, |w|}` turn a word `w` into all words `1^i`, `i ≤ 2 k`.
If `w` is a word longer than `B`, they are independent of the marks on words of length at most `2 B`. -/
lemma contract (hc : Local c) (hk : 0 < k) r : infiniteSplitPi a (E c k (recordCap (10 * k) r)) ≤ (1 - .ofReal a ^ (10 * k + 1)) ^ r := by
  induction r with
  | zero => exact prob_le_one
  | succ r ih =>
  refine le_trans ?_ ((mul_le_mul_left ih _).trans_eq (pow_succ _ _).symm)
  have hB := two_le_cap (L := 10 * k) r
  change infiniteSplitPi a (E c k (2 * recordCap _ r + 10 * k)) ≤ _
  clear ih
  generalize recordCap (10 * k) r = B at *
  generalize hM : 2 * B + 10 * k = M
  let F := ((List.finite_length_le Bool (2 * B)).prod (Set.finite_Iic (2 * B))).toFinset
  let r (ω : SplitField) (z : F) := ω z
  let e (x : F → Prop) : SplitField := fun z => ∃ h, x ⟨z, h⟩
  have hG ω : cut (2 * B) (e (r ω) ∘ c) = cut (2 * B) (ω ∘ c) := funext fun z => by simp [e, r, F]; grind [hc z]
  choose! W hW using fun x (h : e x ∈ E c k B) => (esc_iff hB).1 h.1
  let K w := univ.image fun z : Fin (2 * k + 1) × Fin 3 => c (List.replicate z.1 true ++ (w ++ w), ![1, z.1.val, w.length] z.2)
  have hE : r ⁻¹' (e ⁻¹' E c k B) = E c k B := Set.ext fun ω => by simp [E, esc_iff hB, Gen, hG]
  rw [← hE, ← tsum_measure_preimage_singleton (Set.to_countable _) fun _ _ => (by fun_prop : Measurable r) .of_discrete, ← ENNReal.tsum_mul_right]
  refine (measure_mono fun ω h => ?_).trans ((measure_iUnion_le fun x : e ⁻¹' E c k B => r ⁻¹' {x.1} ∩ {ω | ¬ ∀ z ∈ K (W x), ω z}).trans (ENNReal.tsum_le_tsum fun ⟨x, hx⟩ => ?_))
  · have h3 := hE.ge ⟨h.1.imp fun w h => ⟨by omega, h.2⟩, fun h4 => h.2 fun i hi => gen_mono (by grind) (h4 i hi)⟩
    refine Set.mem_iUnion.2 ⟨⟨r ω, h3⟩, rfl, fun ho => h.2 ?_⟩
    obtain ⟨hw, h⟩ := hW _ h3
    generalize W _ = w at *
    rw [Gen, hG] at h
    have : w.length ≤ 2 * B := by cases h with grind
    have h : Gen c 2 (2 * M) ω w := gen_mono (by grind) h
    have o (j : Fin (2 * k + 1)) i : cut (2 * M) (ω ∘ c) (List.replicate j true ++ (w ++ w), ![1, j.val, w.length] i) :=
      ⟨ho _ (mem_image_of_mem _ (mem_univ (j, i))), by fin_cases i <;> simp <;> omega⟩
    have h0 j (hj : j < 2 * k + 1) : Gen c 2 (2 * M) ω (List.replicate j true ++ (w ++ w)) := by
      induction j with
      | zero => exact .ligate (a := w) h h (o 0 2)
      | succ j ih => exact .ligate (a := [true]) (.food (by simp) (by simp)) (ih (by omega)) (o ⟨_, hj⟩ 0)
    exact fun i hi => .left (by grind) (by grind) (h0 i (by grind)) (List.length_replicate ▸ o ⟨i, by grind⟩ 1)
  refine (((iIndepFun_infinitePi (P := fun _ : Mark => ambientCoordLaw a) (X := fun _ x => x) (by fun_prop)).indepFun_finset F (K (W x)) (disjoint_right.2 ?_)
    (by fun_prop)).measure_inter_preimage_eq_mul {x} {y | ¬ ∀ z h, y ⟨z, h⟩} .of_discrete .of_discrete).trans_le (mul_le_mul_right ?_ _)
  · refine forall_mem_image.2 fun y _ hz => ?_
    have := (hW x hx).1
    simp [F, hc _] at hz
    omega
  refine (prob_compl_eq_one_sub (s := {ω : SplitField | ∀ z ∈ K (W x), ω z}) (by measurability)).trans_le (tsub_le_tsub_left ?_ _)
  refine (pow_le_pow_right_of_le_one' (by simpa using a.2.2) ?_).trans_eq (by simpa [law_true] using (marks a (K (W x)) {True}).symm)
  exact card_image_le.trans (by simp; omega)
