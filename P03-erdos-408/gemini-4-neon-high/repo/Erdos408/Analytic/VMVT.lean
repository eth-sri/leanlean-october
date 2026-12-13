module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Bertrand

/-!
# Vinogradov's Mean Value Theorem (Karatsuba's p-adic proof)

For `k ≥ 2`, `r : ℕ`, `s = k^2 + k * r`, and `P ≥ 1`, we prove

  `(J s k P : ℝ) ≤ vmvtConst k r * (P : ℝ) ^ (2 * s - k * (k + 1) / 2 + delta k r)`

where `delta k r = (k * (k + 1) / 2) * (1 - 1 / k) ^ r` and
`vmvtConst k r ≤ exp (20 * (r + 1) * (k^2 * (r + 1) + k^3 * log k))`.
-/

@[expose] public section

namespace Erdos408.Analytic.VMVT

open Finset BigOperators

/-- Moment vector `(∑ x_i^1, ..., ∑ x_i^k)` of a tuple `x : Fin s → ℤ`. -/
def momentVec (k : ℕ) {s : ℕ} (x : Fin s → ℤ) : Fin k → ℤ :=
  fun j => ∑ i, x i ^ (j.1 + 1)

/-- Number of pairs `(x, y) ∈ S × S` with equal moment vectors of degree `k`. -/
def Jcount (k : ℕ) {s : ℕ} (S : Finset (Fin s → ℤ)) : ℕ :=
  ((S ×ˢ S).filter fun p => momentVec k p.1 = momentVec k p.2).card

/-- Standard Vinogradov mean value `J(s, k, P)` on `{1, ..., P}`. -/
def J (s k P : ℕ) : ℕ :=
  Jcount k (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) P)

lemma Jcount_eq_sum_sq (k : ℕ) {s : ℕ} (S : Finset (Fin s → ℤ)) :
    Jcount k S = ∑ v ∈ S.image (momentVec k), (S.filter fun x => momentVec k x = v).card ^ 2 := by
  unfold Jcount
  have h1 : (S ×ˢ S).filter (fun p => momentVec k p.1 = momentVec k p.2) =
      (S.image (momentVec k)).biUnion fun v =>
        (S.filter fun x => momentVec k x = v) ×ˢ (S.filter fun y => momentVec k y = v) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨momentVec k x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
    · rintro ⟨v, -, ⟨hx, rfl⟩, ⟨hy, hy'⟩⟩
      exact ⟨⟨hx, hy⟩, hy'.symm⟩
  rw [h1, card_biUnion]
  · refine sum_congr rfl fun v _ => by rw [card_product, sq]
  · intro v _ w _ hvw
    exact Finset.disjoint_left.mpr fun ⟨x, y⟩ hxv hxw => by
      simp only [mem_product, mem_filter] at hxv hxw
      exact hvw (hxv.1.2.symm.trans hxw.1.2)

lemma Jcount_mono (k : ℕ) {s : ℕ} {S T : Finset (Fin s → ℤ)} (h : S ⊆ T) :
    Jcount k S ≤ Jcount k T :=
  card_le_card (filter_subset_filter _ (product_subset_product h h))

lemma Jcount_le_card_sq (k : ℕ) {s : ℕ} (S : Finset (Fin s → ℤ)) :
    Jcount k S ≤ S.card ^ 2 := by
  rw [sq, ← card_product]
  exact card_le_card (filter_subset _ _)

lemma J_le_pow (s k P : ℕ) : J s k P ≤ P ^ (2 * s) := by
  have hcard : (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) P).card = P ^ s := by
    simp [Fintype.card_piFinset]
  calc J s k P ≤ (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) P).card ^ 2 :=
        Jcount_le_card_sq _ _
    _ = (P ^ s) ^ 2 := by rw [hcard]
    _ = P ^ (2 * s) := by rw [← pow_mul, mul_comm]

private lemma sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (I : Finset ι) (f : ι → ℕ) :
    (∑ t ∈ I, f t) ^ 2 ≤ I.card * ∑ t ∈ I, f t ^ 2 := by
  have h : (∑ t ∈ I, (f t : ℝ)) ^ 2 ≤ (I.card : ℝ) * ∑ t ∈ I, (f t : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun t => (f t : ℝ))
    simpa using hcs
  exact_mod_cast h

lemma Jcount_biUnion_le {ι : Type*} (k : ℕ) {s : ℕ} (I : Finset ι)
    (F : ι → Finset (Fin s → ℤ)) :
    Jcount k (I.biUnion F) ≤ I.card * ∑ t ∈ I, Jcount k (F t) := by
  set U := I.biUnion F
  set V := U.image (momentVec k)
  rw [Jcount_eq_sum_sq]
  have hr : ∀ v ∈ V, (U.filter fun x => momentVec k x = v).card ≤
      ∑ t ∈ I, (F t |>.filter fun x => momentVec k x = v).card := fun v _ => by
    have hsub : U.filter (fun x => momentVec k x = v) ⊆
        I.biUnion fun t => (F t).filter fun x => momentVec k x = v := by
      intro x hx
      simp only [mem_filter, mem_biUnion, U] at hx ⊢
      obtain ⟨⟨t, ht, hxt⟩, hxv⟩ := hx
      exact ⟨t, ht, hxt, hxv⟩
    exact (card_le_card hsub).trans card_biUnion_le
  calc ∑ v ∈ V, (U.filter fun x => momentVec k x = v).card ^ 2
      ≤ ∑ v ∈ V, I.card * ∑ t ∈ I, ((F t).filter fun x => momentVec k x = v).card ^ 2 :=
        sum_le_sum fun v hv => (Nat.pow_le_pow_left (hr v hv) 2).trans
          (sq_sum_le_card_mul_sum_sq_nat I fun t => ((F t).filter fun x => momentVec k x = v).card)
    _ = I.card * ∑ t ∈ I, ∑ v ∈ V, ((F t).filter fun x => momentVec k x = v).card ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ = I.card * ∑ t ∈ I, Jcount k (F t) := by
        congr 1
        refine sum_congr rfl fun t ht => ?_
        rw [Jcount_eq_sum_sq]
        refine (sum_subset (image_subset_image (subset_biUnion_of_mem F ht)) ?_).symm
        intro v _ hv
        simp only [mem_image, not_exists, not_and] at hv
        have : ((F t).filter fun x => momentVec k x = v) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
          exact fun hx => hv x hx
        simp [this]

lemma Jcount_union_le (k : ℕ) {s : ℕ} (S₁ S₂ : Finset (Fin s → ℤ)) :
    Jcount k (S₁ ∪ S₂) ≤ 2 * (Jcount k S₁ + Jcount k S₂) := by
  have h := Jcount_biUnion_le k (Finset.univ : Finset (Fin 2)) (fun i => if i = 0 then S₁ else S₂)
  have hu : (Finset.univ : Finset (Fin 2)).biUnion (fun i => if i = 0 then S₁ else S₂) = S₁ ∪ S₂ := by
    ext x; simp [Fin.exists_fin_two]
  rw [hu] at h
  simpa [Fin.sum_univ_two] using h

lemma momentVec_add_const_iff (k : ℕ) {s : ℕ} (x y : Fin s → ℤ) (a : ℤ) :
    momentVec k (fun i => x i + a) = momentVec k (fun i => y i + a) ↔
      momentVec k x = momentVec k y := by
  suffices h : ∀ (x y : Fin s → ℤ) (a : ℤ),
      momentVec k x = momentVec k y →
      momentVec k (fun i => x i + a) = momentVec k (fun i => y i + a) by
    refine ⟨fun hxy => ?_, h x y a⟩
    have := h (fun i => x i + a) (fun i => y i + a) (-a) hxy
    simpa [add_neg_cancel_right] using this
  intro x y a hxy
  ext ⟨j, hj⟩
  simp only [momentVec, add_pow, sum_comm (s := Finset.univ) (t := range (j + 1 + 1)), ← sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rcases m with _ | m
  · simp
  · have hm' : m < k := by rw [mem_range] at hm; omega
    have := congrFun hxy ⟨m, hm'⟩
    simp only [momentVec] at this
    rw [this]

lemma Jcount_shift (k : ℕ) {s : ℕ} (S : Finset (Fin s → ℤ)) (a : ℤ) :
    Jcount k (S.image fun x i => x i + a) = Jcount k S := by
  unfold Jcount
  refine card_bij (fun p _ => (fun i => p.1 i - a, fun i => p.2 i - a)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, mem_image] at hp ⊢
    obtain ⟨⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩, hxy⟩ := hp
    refine ⟨⟨by simpa using hx', by simpa using hy'⟩, ?_⟩
    simpa [add_sub_cancel_right] using (momentVec_add_const_iff k x' y' a).mp hxy
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨funext fun i => sub_left_inj.mp (congrFun h.1 i),
      funext fun i => sub_left_inj.mp (congrFun h.2 i)⟩
  · intro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, mem_image] at hp ⊢
    refine ⟨(fun i => x i + a, fun i => y i + a), ⟨⟨⟨x, hp.1.1, rfl⟩, ⟨y, hp.1.2, rfl⟩⟩,
      (momentVec_add_const_iff k x y a).mpr hp.2⟩, by simp⟩

lemma momentVec_mul_const_iff (k : ℕ) {s : ℕ} (x y : Fin s → ℤ) {d : ℤ} (hd : d ≠ 0) :
    momentVec k (fun i => d * x i) = momentVec k (fun i => d * y i) ↔
      momentVec k x = momentVec k y := by
  simp only [funext_iff, momentVec, mul_pow, ← mul_sum]
  exact forall_congr' fun j => mul_right_inj' (pow_ne_zero _ hd)

lemma Jcount_scale (k : ℕ) {s : ℕ} (S : Finset (Fin s → ℤ)) {d : ℤ} (hd : d ≠ 0) :
    Jcount k (S.image fun x i => d * x i) = Jcount k S := by
  unfold Jcount
  refine card_bij (fun p _ => (fun i => p.1 i / d, fun i => p.2 i / d)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, mem_image] at hp ⊢
    obtain ⟨⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩, hxy⟩ := hp
    refine ⟨⟨by simpa [Int.mul_ediv_cancel_left _ hd] using hx',
      by simpa [Int.mul_ediv_cancel_left _ hd] using hy'⟩, ?_⟩
    simpa [Int.mul_ediv_cancel_left _ hd] using (momentVec_mul_const_iff k x' y' hd).mp hxy
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
    simp only [mem_filter, mem_product, mem_image] at hp₁ hp₂
    obtain ⟨⟨⟨x₁', _, rfl⟩, ⟨y₁', _, rfl⟩⟩, _⟩ := hp₁
    obtain ⟨⟨⟨x₂', _, rfl⟩, ⟨y₂', _, rfl⟩⟩, _⟩ := hp₂
    simp only [Prod.mk.injEq, Int.mul_ediv_cancel_left _ hd] at h ⊢
    exact ⟨funext fun i => by rw [congrFun h.1 i], funext fun i => by rw [congrFun h.2 i]⟩
  · intro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, mem_image] at hp ⊢
    exact ⟨(fun i => d * x i, fun i => d * y i), ⟨⟨⟨x, hp.1.1, rfl⟩, ⟨y, hp.1.2, rfl⟩⟩,
      (momentVec_mul_const_iff k x y hd).mpr hp.2⟩, by simp [Int.mul_ediv_cancel_left _ hd]⟩

/-! ### Discrete Fourier representation and Hölder inequality -/

noncomputable def eM (M : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ))

private lemma eM_add (M : ℕ) (a b : ℤ) : eM M (a + b) = eM M a * eM M b := by
  simp only [eM, Int.cast_add, mul_add, add_div, Complex.exp_add]

private lemma eM_sub (M : ℕ) (a b : ℤ) : eM M (a - b) = eM M a * starRingEnd ℂ (eM M b) := by
  rw [eM, eM, eM, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_natCast,
    Int.cast_sub, map_intCast]
  rw [← Complex.exp_add]
  congr 1; ring

private lemma eM_sum {ι : Type*} (M : ℕ) (I : Finset ι) (f : ι → ℤ) :
    eM M (∑ i ∈ I, f i) = ∏ i ∈ I, eM M (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [eM]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, eM_add, ih]

private lemma sum_eM_eq (M : ℕ) (hM : 0 < M) (z : ℤ) :
    ∑ c : Fin M, eM M ((c.1 : ℤ) * z) = if (M : ℤ) ∣ z then (M : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  set ζ : ℂ := eM M z with hζ_def
  have hpow : ∀ c : ℕ, eM M ((c : ℤ) * z) = ζ ^ c := fun c => by
    simp only [hζ_def, eM, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsum : ∑ c : Fin M, eM M ((c.1 : ℤ) * z) = ∑ c ∈ range M, ζ ^ c := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun c _ => hpow c.1
  rw [hsum]
  by_cases hdvd : (M : ℤ) ∣ z
  · rw [if_pos hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      simp only [hζ_def, eM, Int.cast_mul, Int.cast_natCast]
      rw [show 2 * ↑Real.pi * Complex.I * (↑M * ↑m) / ↑M = (m : ℂ) * (2 * Real.pi * Complex.I) by
        field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hζ]
  · rw [if_neg hdvd]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, eM, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hz : (z : ℂ) = (m : ℂ) * (M : ℂ) := by
        have := congrArg (· * (M : ℂ)) hm
        simp only [div_mul_cancel₀ _ hM0] at this
        exact mul_left_cancel₀ h2pi (by linear_combination this)
      have hz' : z = m * M := by exact_mod_cast hz
      exact hdvd ⟨m, by linarith⟩
    rw [geom_sum_eq hζ1]
    have hζM : ζ ^ M = 1 := by
      rw [← hpow M, eM]
      simp only [Int.cast_mul, Int.cast_natCast]
      rw [show 2 * ↑Real.pi * Complex.I * (↑M * ↑z) / ↑M = (z : ℂ) * (2 * Real.pi * Complex.I) by
        field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I z
    simp [hζM]

private lemma sum_prod_eM_eq (k M : ℕ) (hM : 0 < M) (v w : Fin k → ℤ) :
    ∑ c : Fin k → Fin M, eM M (∑ j : Fin k, ((c j).1 : ℤ) * (v j - w j)) =
      if ∀ j, (M : ℤ) ∣ v j - w j then (M ^ k : ℂ) else 0 := by
  have h1 : ∀ c : Fin k → Fin M, eM M (∑ j : Fin k, ((c j).1 : ℤ) * (v j - w j)) =
      ∏ j : Fin k, eM M (((c j).1 : ℤ) * (v j - w j)) := fun c => eM_sum M _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j (c : Fin M) => eM M ((c.1 : ℤ) * (v j - w j)))]
  simp_rw [sum_eM_eq M hM]
  by_cases h : ∀ j : Fin k, (M : ℤ) ∣ v j - w j
  · simp [h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j₀, hj₀⟩ := h
    exact prod_eq_zero (mem_univ j₀) (if_neg hj₀)

private noncomputable def expSum (k M : ℕ) {s : ℕ} (S : Finset (Fin s → ℤ))
    (c : Fin k → Fin M) : ℂ :=
  ∑ x ∈ S, eM M (∑ j : Fin k, ((c j).1 : ℤ) * momentVec k x j)

private lemma Jcount_eq_fourier (k M : ℕ) (hM : 0 < M) {s : ℕ} (S : Finset (Fin s → ℤ))
    (hbound : ∀ x ∈ S, ∀ y ∈ S, ∀ j : Fin k, |momentVec k x j - momentVec k y j| < M) :
    (M ^ k : ℝ) * (Jcount k S : ℝ) = ∑ c : Fin k → Fin M, ‖expSum k M S c‖ ^ 2 := by
  have hC : ((M ^ k : ℝ) * (Jcount k S : ℝ) : ℂ) =
      ∑ c : Fin k → Fin M, (‖expSum k M S c‖ ^ 2 : ℂ) := by
    have hnorm : ∀ c : Fin k → Fin M,
        ((‖expSum k M S c‖ ^ 2 : ℝ) : ℂ) =
          ∑ x ∈ S, ∑ y ∈ S,
            eM M (∑ j, ((c j).1 : ℤ) * momentVec k x j) *
              starRingEnd ℂ (eM M (∑ j, ((c j).1 : ℤ) * momentVec k y j)) := fun c => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, expSum, map_sum, sum_mul_sum]
    simp only [Complex.ofReal_pow] at hnorm
    simp_rw [hnorm]
    have hinner : ∀ x ∈ S, ∀ y ∈ S,
        ∑ c : Fin k → Fin M,
          eM M (∑ j, ((c j).1 : ℤ) * momentVec k x j) *
            starRingEnd ℂ (eM M (∑ j, ((c j).1 : ℤ) * momentVec k y j)) =
          if momentVec k x = momentVec k y then (M ^ k : ℂ) else 0 := by
      intro x hx y hy
      have hsub : ∀ c : Fin k → Fin M,
          eM M (∑ j, ((c j).1 : ℤ) * momentVec k x j) *
            starRingEnd ℂ (eM M (∑ j, ((c j).1 : ℤ) * momentVec k y j)) =
          eM M (∑ j, ((c j).1 : ℤ) * (momentVec k x j - momentVec k y j)) := fun c => by
        rw [← eM_sub, ← sum_sub_distrib]
        congr 1; refine sum_congr rfl fun j _ => by ring
      simp_rw [hsub]
      rw [sum_prod_eM_eq k M hM]
      congr 1
      refine propext ⟨fun hdvd => funext fun j => ?_, fun heq j => by rw [heq, sub_self]; exact dvd_zero _⟩
      have habs := hbound x hx y hy j
      obtain ⟨q, hq⟩ := hdvd j
      have hq0 : q = 0 := by
        by_contra hq0
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
        have h2 : (M : ℤ) ≤ |(M : ℤ) * q| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hM)]; nlinarith
        rw [← hq] at h2; linarith
      linarith [show momentVec k x j - momentVec k y j = 0 by rw [hq, hq0, mul_zero]]
    calc ((M ^ k : ℝ) * (Jcount k S : ℝ) : ℂ)
        = ∑ p ∈ S ×ˢ S, if momentVec k p.1 = momentVec k p.2 then (M ^ k : ℂ) else 0 := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; push_cast; rfl
      _ = ∑ x ∈ S, ∑ y ∈ S, if momentVec k x = momentVec k y then (M ^ k : ℂ) else 0 :=
            sum_product ..
      _ = ∑ x ∈ S, ∑ y ∈ S, ∑ c : Fin k → Fin M,
            eM M (∑ j, ((c j).1 : ℤ) * momentVec k x j) *
              starRingEnd ℂ (eM M (∑ j, ((c j).1 : ℤ) * momentVec k y j)) :=
            sum_congr rfl fun x hx => sum_congr rfl fun y hy => (hinner x hx y hy).symm
      _ = ∑ c : Fin k → Fin M, ∑ x ∈ S, ∑ y ∈ S,
            eM M (∑ j, ((c j).1 : ℤ) * momentVec k x j) *
              starRingEnd ℂ (eM M (∑ j, ((c j).1 : ℤ) * momentVec k y j)) := by
            calc ∑ x ∈ S, ∑ y ∈ S, ∑ c : Fin k → Fin M,
                  eM M (∑ j, ((c j).1 : ℤ) * momentVec k x j) *
                    starRingEnd ℂ (eM M (∑ j, ((c j).1 : ℤ) * momentVec k y j))
                = ∑ x ∈ S, ∑ c : Fin k → Fin M, ∑ y ∈ S,
                    eM M (∑ j, ((c j).1 : ℤ) * momentVec k x j) *
                      starRingEnd ℂ (eM M (∑ j, ((c j).1 : ℤ) * momentVec k y j)) :=
                  sum_congr rfl fun x _ => sum_comm
              _ = _ := sum_comm
  exact_mod_cast hC

private lemma exists_modulus (k : ℕ) {s : ℕ} (S : Finset (Fin s → ℤ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ j : Fin k, |momentVec k x j - momentVec k y j| < M := by
  let B : ℕ := ∑ x ∈ S, ∑ j : Fin k, (momentVec k x j).natAbs
  refine ⟨2 * B + 1, Nat.succ_pos _, fun x hx y hy j => ?_⟩
  have hle : ∀ z ∈ S, (momentVec k z j).natAbs ≤ B := fun z hz =>
    (single_le_sum (f := fun j' : Fin k => (momentVec k z j').natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f := fun z' => ∑ j' : Fin k, (momentVec k z' j').natAbs)
        (fun _ _ => Nat.zero_le _) hz)
  have hx' : |momentVec k x j| ≤ (B : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hle x hx
  have hy' : |momentVec k y j| ≤ (B : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hle y hy
  have htri : |momentVec k x j - momentVec k y j| ≤ |momentVec k x j| + |momentVec k y j| :=
    abs_sub _ _
  push_cast; linarith

/-- Product of `U ⊆ (Fin s₁ → ℤ)` and `V ⊆ (Fin s₂ → ℤ)` embedded into `Fin (s₁ + s₂) → ℤ`. -/
def tupleProd {s₁ s₂ : ℕ} (U : Finset (Fin s₁ → ℤ)) (V : Finset (Fin s₂ → ℤ)) :
    Finset (Fin (s₁ + s₂) → ℤ) :=
  (U ×ˢ V).image fun p => Fin.append p.1 p.2

private lemma momentVec_append (k : ℕ) {s₁ s₂ : ℕ} (u : Fin s₁ → ℤ) (v : Fin s₂ → ℤ) :
    momentVec k (Fin.append u v) = momentVec k u + momentVec k v := by
  ext j
  simp only [momentVec, Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma expSum_tupleProd (k M : ℕ) {s₁ s₂ : ℕ} (U : Finset (Fin s₁ → ℤ))
    (V : Finset (Fin s₂ → ℤ)) (c : Fin k → Fin M) :
    expSum k M (tupleProd U V) c = expSum k M U c * expSum k M V c := by
  unfold expSum tupleProd
  rw [sum_image]
  · rw [sum_product, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [momentVec_append]
    simp only [Pi.add_apply, mul_add, sum_add_distrib, eM_add]
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd s₂ i),
      funext fun i => by simpa using congrFun h (Fin.natAdd s₁ i)⟩

private lemma expSum_piFinset (k M s : ℕ) (A : Finset ℤ) (c : Fin k → Fin M) :
    expSum k M (Fintype.piFinset fun _ : Fin s => A) c =
      (∑ a ∈ A, eM M (∑ j : Fin k, ((c j).1 : ℤ) * a ^ (j.1 + 1))) ^ s := by
  unfold expSum
  have h1 : ∀ x : Fin s → ℤ, eM M (∑ j : Fin k, ((c j).1 : ℤ) * momentVec k x j) =
      ∏ i : Fin s, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x i ^ (j.1 + 1)) := fun x => by
    rw [← eM_sum]; congr 1; simp only [momentVec, mul_sum]; rw [sum_comm]
  simp_rw [h1]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin s => A)
    (f := fun _ a => eM M (∑ j : Fin k, ((c j).1 : ℤ) * a ^ (j.1 + 1))),
    prod_const, card_univ, Fintype.card_fin]

private lemma norm_sum_pow_le {ι : Type*} (I : Finset ι) (f : ι → ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ‖∑ a ∈ I, f a‖ ^ m ≤ (I.card : ℝ) ^ (m - 1) * ∑ a ∈ I, ‖f a‖ ^ m := by
  rcases m with _ | m
  · omega
  · rcases I.eq_empty_or_nonempty with rfl | hne
    · simp
    · calc ‖∑ a ∈ I, f a‖ ^ (m + 1)
          ≤ (∑ a ∈ I, ‖f a‖) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
        _ ≤ (I.card : ℝ) ^ m * ∑ a ∈ I, ‖f a‖ ^ (m + 1) := by
            have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (m + 1)) := convexOn_pow (m + 1)
            have hcard : (0 : ℝ) < I.card := Nat.cast_pos.mpr hne.card_pos
            have h := hconv.map_sum_le (t := I) (w := fun _ => (I.card : ℝ)⁻¹)
              (p := fun a => ‖f a‖) (fun _ _ => by positivity) (by simp [hcard.ne'])
              (fun a _ => norm_nonneg _)
            simp only [smul_eq_mul, ← mul_sum] at h
            rw [mul_pow, inv_pow] at h
            have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hcard.le (m + 1))
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hcard.ne'), one_mul] at h'
            calc (∑ a ∈ I, ‖f a‖) ^ (m + 1)
                ≤ (I.card : ℝ) ^ (m + 1) * ((I.card : ℝ)⁻¹ * ∑ a ∈ I, ‖f a‖ ^ (m + 1)) := h'
              _ = (I.card : ℝ) ^ m * ∑ a ∈ I, ‖f a‖ ^ (m + 1) := by
                  rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hcard.ne']

lemma Jcount_tupleProd_biUnion_le {ι : Type*} (k s₁ m : ℕ) (hm : 1 ≤ m) (U : Finset (Fin s₁ → ℤ))
    (I : Finset ι) (A : ι → Finset ℤ) (hdisj : (I : Set ι).PairwiseDisjoint A) :
    (Jcount k (tupleProd U (Fintype.piFinset fun _ : Fin m => I.biUnion A)) : ℝ) ≤
      (I.card : ℝ) ^ (2 * m - 1) *
        ∑ a ∈ I, (Jcount k (tupleProd U (Fintype.piFinset fun _ : Fin m => A a)) : ℝ) := by
  set S := tupleProd U (Fintype.piFinset fun _ : Fin m => I.biUnion A)
  obtain ⟨M, hM, hbound⟩ := exists_modulus k S
  have hMk : (0 : ℝ) < M ^ k := by positivity
  have hsub : ∀ a ∈ I, tupleProd U (Fintype.piFinset fun _ : Fin m => A a) ⊆ S := fun a ha => by
    refine image_subset_image (product_subset_product Subset.rfl ?_)
    intro x hx; simp only [Fintype.mem_piFinset] at hx ⊢
    exact fun i => mem_biUnion.mpr ⟨a, ha, hx i⟩
  have hLHS := Jcount_eq_fourier k M hM S hbound
  have hRHS : ∀ a ∈ I, (M ^ k : ℝ) *
      (Jcount k (tupleProd U (Fintype.piFinset fun _ : Fin m => A a)) : ℝ) =
      ∑ c : Fin k → Fin M, ‖expSum k M U c‖ ^ 2 *
        ‖∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * m) := fun a ha => by
    rw [Jcount_eq_fourier k M hM _ (fun x hx y hy j => hbound x (hsub a ha hx) y (hsub a ha hy) j)]
    refine sum_congr rfl fun c _ => ?_
    rw [expSum_tupleProd, expSum_piFinset, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm m 2]
  have hL : (M ^ k : ℝ) * (Jcount k S : ℝ) =
      ∑ c : Fin k → Fin M, ‖expSum k M U c‖ ^ 2 *
        ‖∑ a ∈ I, ∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * m) := by
    rw [hLHS]
    refine sum_congr rfl fun c _ => ?_
    rw [expSum_tupleProd, expSum_piFinset, sum_biUnion hdisj, norm_mul, norm_pow, mul_pow,
      ← pow_mul, mul_comm m 2]
  refine le_of_mul_le_mul_left ?_ hMk
  rw [hL, mul_left_comm, mul_sum]
  have hR_sum : ∑ a ∈ I, (M ^ k : ℝ) *
      (Jcount k (tupleProd U (Fintype.piFinset fun _ : Fin m => A a)) : ℝ) =
      ∑ c : Fin k → Fin M, ∑ a ∈ I, ‖expSum k M U c‖ ^ 2 *
        ‖∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * m) := by
    rw [sum_congr rfl hRHS, sum_comm]
  rw [hR_sum, mul_sum]
  refine sum_le_sum fun c _ => ?_
  have hH := norm_sum_pow_le I
    (fun a => ∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))) (2 * m) (by omega)
  calc ‖expSum k M U c‖ ^ 2 *
        ‖∑ a ∈ I, ∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * m)
      ≤ ‖expSum k M U c‖ ^ 2 * ((I.card : ℝ) ^ (2 * m - 1) *
        ∑ a ∈ I, ‖∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left hH (sq_nonneg _)
    _ = (I.card : ℝ) ^ (2 * m - 1) * ∑ a ∈ I, ‖expSum k M U c‖ ^ 2 *
        ‖∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * m) := by
        rw [← mul_assoc, mul_comm (‖expSum k M U c‖ ^ 2), mul_assoc, mul_sum]

lemma Jcount_piFinset_biUnion_le {ι : Type*} (k m : ℕ) (hm : 1 ≤ m) (I : Finset ι) (A : ι → Finset ℤ)
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    (Jcount k (Fintype.piFinset fun _ : Fin m => I.biUnion A) : ℝ) ≤
      (I.card : ℝ) ^ (2 * m - 1) *
        ∑ a ∈ I, (Jcount k (Fintype.piFinset fun _ : Fin m => A a) : ℝ) := by
  set S := Fintype.piFinset fun _ : Fin m => I.biUnion A
  obtain ⟨M, hM, hbound⟩ := exists_modulus k S
  have hMk : (0 : ℝ) < M ^ k := by positivity
  have hsub : ∀ a ∈ I, (Fintype.piFinset fun _ : Fin m => A a) ⊆ S := fun a ha x hx =>
    Fintype.mem_piFinset.mpr fun i => mem_biUnion.mpr ⟨a, ha, Fintype.mem_piFinset.mp hx i⟩
  have hLHS := Jcount_eq_fourier k M hM S hbound
  have hRHS : ∀ a ∈ I, (M ^ k : ℝ) * (Jcount k (Fintype.piFinset fun _ : Fin m => A a) : ℝ) =
      ∑ c : Fin k → Fin M,
        ‖∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * m) := fun a ha => by
    rw [Jcount_eq_fourier k M hM _ (fun x hx y hy j => hbound x (hsub a ha hx) y (hsub a ha hy) j)]
    refine sum_congr rfl fun c _ => by rw [expSum_piFinset, norm_pow, ← pow_mul, mul_comm m 2]
  have hL : (M ^ k : ℝ) * (Jcount k S : ℝ) =
      ∑ c : Fin k → Fin M,
        ‖∑ a ∈ I, ∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * m) := by
    rw [hLHS]
    refine sum_congr rfl fun c _ => by
      rw [expSum_piFinset, sum_biUnion hdisj, norm_pow, ← pow_mul, mul_comm m 2]
  refine le_of_mul_le_mul_left ?_ hMk
  rw [hL, mul_left_comm, mul_sum, sum_congr rfl hRHS, sum_comm, mul_sum]
  exact sum_le_sum fun c _ => norm_sum_pow_le I
    (fun a => ∑ x ∈ A a, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))) (2 * m) (by omega)

/-! ### Newton's identities and Hensel lifting mod `p^j` -/

section Hensel

open Polynomial Matrix

private lemma prod_X_sub_eq_of_momentVec_eq {p k : ℕ} [Fact p.Prime] (hkp : k < p)
    (u v : Fin k → ZMod p)
    (h : ∀ j : Fin k, ∑ i, u i ^ (j.1 + 1) = ∑ i, v i ^ (j.1 + 1)) :
    (∏ i : Fin k, (X - C (u i)) : (ZMod p)[X]) = ∏ i : Fin k, (X - C (v i)) := by
  let f (w : Fin k → ZMod p) : (ZMod p)[X] := ∏ i : Fin k, (1 - C (w i) * X)
  have hrec : ∀ (w : Fin k → ZMod p) (m : ℕ), 1 ≤ m → m ≤ k →
      (m : ZMod p) * (f w).coeff m =
        - ∑ r ∈ range m, (f w).coeff r * (∑ i, w i ^ (m - r)) := by
    intro w m hm1 hmk
    have hderiv : derivative (f w) =
        - ∑ i : Fin k, C (w i) * ∏ l ∈ univ.erase i, (1 - C (w l) * X) := by
      suffices ∀ s : Finset (Fin k),
          derivative (∏ i ∈ s, (1 - C (w i) * X)) =
            - ∑ i ∈ s, C (w i) * ∏ l ∈ s.erase i, (1 - C (w l) * X) from this univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [prod_insert ha, derivative_mul, ih, derivative_sub, derivative_one, derivative_mul,
          derivative_C, zero_mul, derivative_X, mul_one, zero_add, zero_sub, sum_insert ha,
          erase_insert ha, neg_add, neg_mul, mul_neg, mul_sum]
        congr 1; congr 1
        refine sum_congr rfl fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        rw [erase_insert_of_ne hne, prod_insert (fun h => ha (mem_of_mem_erase h))]; ring
    have hgi : ∀ (i : Fin k) (n : ℕ),
        (∏ l ∈ univ.erase i, (1 - C (w l) * X)).coeff n =
          ∑ r ∈ range (n + 1), (f w).coeff r * w i ^ (n - r) := by
      intro i n
      have hfac : (1 - C (w i) * X) * ∏ l ∈ univ.erase i, (1 - C (w l) * X) = f w :=
        mul_prod_erase univ (fun l => 1 - C (w l) * X) (mem_univ i)
      induction n with
      | zero =>
        have := congrArg (fun q => q.coeff 0) hfac
        simp [coeff_one_zero, coeff_X_zero] at this ⊢
        exact this
      | succ n ih =>
        have hstep := congrArg (fun q => q.coeff (n + 1)) hfac
        simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul] at hstep
        rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hsum : ∑ r ∈ range (n + 1), (f w).coeff r * w i ^ (n + 1 - r) =
            w i * ∑ r ∈ range (n + 1), (f w).coeff r * w i ^ (n - r) := by
          rw [mul_sum]
          refine sum_congr rfl fun r hr => ?_
          have hr' : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
          rw [show n + 1 - r = (n - r) + 1 by omega, pow_succ]; ring
        rw [hsum, ← ih]
        linear_combination hstep
    have hcoeff : (m : ZMod p) * (f w).coeff m = (derivative (f w)).coeff (m - 1) := by
      rw [coeff_derivative]
      rcases m with _ | m
      · omega
      · simp [mul_comm]
    rw [hcoeff, hderiv, coeff_neg, finset_sum_coeff]
    congr 1
    simp_rw [coeff_C_mul, hgi _ (m - 1), mul_sum]
    rw [sum_comm, Nat.sub_add_cancel hm1]
    refine sum_congr rfl fun r hr => ?_
    have hrm : r < m := mem_range.mp hr
    refine sum_congr rfl fun i _ => ?_
    rw [show m - r = (m - 1 - r) + 1 by omega, pow_succ]; ring
  have hfeq : ∀ m ≤ k, (f u).coeff m = (f v).coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmk
      rcases m with _ | m
      · simp [f, coeff_zero_eq_eval_zero, eval_prod]
      · have hmp : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) (lt_of_le_of_lt hmk hkp)
        have hu := hrec u (m + 1) (Nat.succ_pos m) hmk
        have hv := hrec v (m + 1) (Nat.succ_pos m) hmk
        have hsum_eq : ∑ r ∈ range (m + 1), (f u).coeff r * (∑ i, u i ^ (m + 1 - r)) =
            ∑ r ∈ range (m + 1), (f v).coeff r * (∑ i, v i ^ (m + 1 - r)) := by
          refine sum_congr rfl fun r hr => ?_
          have hrm : r < m + 1 := mem_range.mp hr
          rw [ih r hrm (le_trans hrm.le hmk)]
          have hidx : m - r < k := by omega
          have := h ⟨m - r, hidx⟩
          rw [show m + 1 - r = (m - r) + 1 by omega, this]
        exact mul_left_cancel₀ hmp (by rw [hu, hv, hsum_eq])
  have hdeg : ∀ w : Fin k → ZMod p, (∏ i : Fin k, (X - C (w i))).natDegree ≤ k := fun w =>
    (natDegree_prod_le _ _).trans ((sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans (by simp))
  have hrev : ∀ (w : Fin k → ZMod p) (m : ℕ), m ≤ k →
      (∏ i : Fin k, (X - C (w i))).coeff (k - m) = (f w).coeff m := by
    intro w m hmk
    suffices ∀ (s : Finset (Fin k)) (m : ℕ), m ≤ s.card →
        (∏ i ∈ s, (X - C (w i))).coeff (s.card - m) = (∏ i ∈ s, (1 - C (w i) * X)).coeff m by
      simpa using this univ m (by simpa using hmk)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; simp
    | @insert a s ha ih =>
      intro m hm
      rw [card_insert_of_notMem ha, prod_insert ha, prod_insert ha]
      have hdegP : (∏ i ∈ s, (X - C (w i))).natDegree ≤ s.card :=
        (natDegree_prod_le _ _).trans ((sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans (by simp))
      have hdegQ : (∏ i ∈ s, (1 - C (w i) * X)).natDegree ≤ s.card := by
        refine (natDegree_prod_le _ _).trans ?_
        calc ∑ i ∈ s, (1 - C (w i) * X).natDegree
            ≤ ∑ _i ∈ s, 1 := sum_le_sum (f := fun i => (1 - C (w i) * X).natDegree) fun i _ =>
              (natDegree_sub_le _ _).trans (max_le (natDegree_one.le.trans (Nat.zero_le 1))
                ((natDegree_C_mul_le _ _).trans natDegree_X_le))
          _ = s.card := by rw [sum_const, smul_eq_mul, mul_one]
      rcases m with _ | m
      · simp only [Nat.sub_zero, sub_mul, one_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
          coeff_zero_eq_eval_zero, eval_mul, eval_X, mul_zero, sub_zero]
        have hP0 : (∏ i ∈ s, (X - C (w i))).coeff (s.card + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegP)
        rw [hP0, mul_zero, sub_zero]
        simpa [coeff_zero_eq_eval_zero] using ih 0 (Nat.zero_le _)
      · rw [Nat.succ_sub_succ_eq_sub, sub_mul, sub_mul, one_mul, coeff_sub, coeff_sub,
          coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
        have hms : m ≤ s.card := by rw [card_insert_of_notMem ha] at hm; omega
        rw [← ih m hms]
        by_cases hm1 : m + 1 ≤ s.card
        · have hsub : s.card - m = (s.card - (m + 1)) + 1 := by omega
          rw [hsub, coeff_X_mul, ← hsub, ← ih (m + 1) hm1]
        · have hmeq : m = s.card := by omega
          subst hmeq
          have hQ0 : (∏ i ∈ s, (1 - C (w i) * X)).coeff (s.card + 1) = 0 :=
            coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegQ)
          rw [Nat.sub_self, coeff_X_mul_zero, hQ0]
  ext n
  by_cases hn : n ≤ k
  · rw [← Nat.sub_sub_self hn, hrev u (k - n) (Nat.sub_le k n), hrev v (k - n) (Nat.sub_le k n)]
    exact hfeq (k - n) (Nat.sub_le k n)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg u) (not_le.mp hn)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg v) (not_le.mp hn))]

private lemma card_mod_p_le_factorial {p k : ℕ} [Fact p.Prime] (hkp : k < p) (b : Fin k → ZMod p) :
    (univ.filter fun u : Fin k → ZMod p => ∀ j : Fin k, ∑ i, u i ^ (j.1 + 1) = b j).card ≤
      k.factorial := by
  set S := univ.filter fun u : Fin k → ZMod p => ∀ j : Fin k, ∑ i, u i ^ (j.1 + 1) = b j
  rcases S.eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · simp [h]
  · have hmem : ∀ u ∈ S, ∃ σ : Equiv.Perm (Fin k), u = u₀ ∘ σ := by
      intro u hu
      have heq : (∏ i : Fin k, (X - C (u i)) : (ZMod p)[X]) = ∏ i : Fin k, (X - C (u₀ i)) :=
        prod_X_sub_eq_of_momentVec_eq hkp u u₀ fun j =>
          ((mem_filter.mp hu).2 j).trans ((mem_filter.mp hu₀).2 j).symm
      have hroots : Multiset.map u univ.val = Multiset.map u₀ univ.val := by
        have hr : ∀ w : Fin k → ZMod p, (∏ i : Fin k, (X - C (w i)) : (ZMod p)[X]).roots =
            Multiset.map w univ.val := fun w => by
          rw [Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
          simp [Polynomial.roots_X_sub_C]
        rw [← hr u, ← hr u₀, heq]
      have hcard_fib : ∀ a : ZMod p, (univ.filter (u · = a)).card = (univ.filter (u₀ · = a)).card := fun a => by
        have hcnt : ∀ w : Fin k → ZMod p,
            (univ.filter (w · = a)).card = Multiset.count a (Multiset.map w univ.val) := fun w => by
          rw [Multiset.count_map]
          change (Multiset.filter (fun i => w i = a) univ.val).card =
            (Multiset.filter (fun i => a = w i) univ.val).card
          congr 1; exact Multiset.filter_congr fun _ _ => eq_comm
        rw [hcnt u, hcnt u₀, hroots]
      classical
      have hequiv : ∀ a : ZMod p, {i : Fin k // u i = a} ≃ {i : Fin k // u₀ i = a} := fun a =>
        Fintype.equivOfCardEq (by simp only [Fintype.card_subtype]; exact hcard_fib a)
      let σ : Equiv.Perm (Fin k) :=
        (Equiv.sigmaFiberEquiv u).symm.trans ((Equiv.sigmaCongrRight hequiv).trans (Equiv.sigmaFiberEquiv u₀))
      refine ⟨σ, funext fun i => ?_⟩
      change u i = u₀ (hequiv (u i) ⟨i, rfl⟩).1
      exact (hequiv (u i) ⟨i, rfl⟩).2.symm
    have hsub : S ⊆ (univ : Finset (Equiv.Perm (Fin k))).image (fun σ : Equiv.Perm (Fin k) => fun i => u₀ (σ i)) := fun u hu => by
      obtain ⟨σ, rfl⟩ := hmem u hu
      exact mem_image.mpr ⟨σ, mem_univ _, rfl⟩
    calc S.card ≤ ((univ : Finset (Equiv.Perm (Fin k))).image (fun σ : Equiv.Perm (Fin k) => fun i => u₀ (σ i))).card :=
          card_le_card hsub
      _ ≤ (univ : Finset (Equiv.Perm (Fin k))).card := card_image_le
      _ = k.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma card_hensel_step {p k t : ℕ} [Fact p.Prime] (ht1 : 1 ≤ t) (htk : t < k)
    (v : Fin k → ZMod p) (hv : Function.Injective v) (c : Fin (k - t) → ZMod p) :
    (univ.filter fun z : Fin k → ZMod p =>
      ∀ r : Fin (k - t), ∑ i : Fin k, v i ^ (t + r.1) * z i = c r).card ≤ p ^ t := by
  classical
  set nz : Finset (Fin k) := univ.filter fun i => v i ≠ 0
  have hnz_card : k - t ≤ nz.card := by
    have hzero : (univ.filter fun i => v i = 0).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      exact hv ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun i => v i = 0)
    simp only [card_univ, Fintype.card_fin] at htot
    change (univ.filter fun i => v i = 0).card + nz.card = k at htot
    omega
  obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hnz_card
  set Sol := univ.filter fun z : Fin k → ZMod p =>
    ∀ r : Fin (k - t), ∑ i : Fin k, v i ^ (t + r.1) * z i = c r
  let proj : (Fin k → ZMod p) → (↥(Iᶜ) → ZMod p) := fun z i => z i.1
  have hinj : Set.InjOn proj Sol := by
    intro z₁ hz₁ z₂ hz₂ hproj
    have hcomp : ∀ i ∈ Iᶜ, z₁ i = z₂ i := fun i hi => congrFun hproj ⟨i, hi⟩
    let e : Fin (k - t) ≃ ↥I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
    let w : Fin (k - t) → ZMod p := fun a => v (e a).1
    let d : Fin (k - t) → ZMod p := fun a => w a ^ t * (z₁ (e a).1 - z₂ (e a).1)
    let M : Matrix (Fin (k - t)) (Fin (k - t)) (ZMod p) := (Matrix.vandermonde w)ᵀ
    have hmul : M.mulVec d = 0 := by
      ext r
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply, d, w]
      have h1 := (mem_filter.mp hz₁).2 r
      have h2 := (mem_filter.mp hz₂).2 r
      have hdiff : ∑ i : Fin k, v i ^ (t + r.1) * (z₁ i - z₂ i) = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, h1, h2, sub_self]
      have hsplit : ∑ i : Fin k, v i ^ (t + r.1) * (z₁ i - z₂ i) =
          ∑ i ∈ I, v i ^ (t + r.1) * (z₁ i - z₂ i) := by
        rw [← sum_add_sum_compl I]
        have h0 : ∑ i ∈ Iᶜ, v i ^ (t + r.1) * (z₁ i - z₂ i) = 0 :=
          sum_eq_zero fun i hi => by rw [hcomp i hi, sub_self, mul_zero]
        rw [h0, add_zero]
      rw [hsplit] at hdiff
      rw [← hdiff, ← sum_coe_sort I, ← Equiv.sum_comp e]
      refine sum_congr rfl fun a _ => by rw [pow_add]; ring
    have hw_inj : Function.Injective w := fun a b hab => e.injective (Subtype.ext (hv hab))
    have hdet : M.det ≠ 0 := by
      simp only [M, Matrix.det_transpose, Matrix.det_vandermonde]
      refine prod_ne_zero_iff.mpr fun a _ => prod_ne_zero_iff.mpr fun b hb => ?_
      rw [mem_Ioi] at hb
      exact sub_ne_zero.mpr fun h => hb.ne' (hw_inj h)
    have hd0 : d = 0 := by
      have hinv := isUnit_iff_ne_zero.mpr hdet
      have := congrArg (M⁻¹.mulVec) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    ext i
    by_cases hi : i ∈ I
    · have hnz : v i ≠ 0 := (mem_filter.mp (hIsub hi)).2
      have hda := congrFun hd0 (e.symm ⟨i, hi⟩)
      simp only [d, w, Equiv.apply_symm_apply, Pi.zero_apply] at hda
      exact sub_eq_zero.mp ((mul_eq_zero.mp hda).resolve_left (pow_ne_zero t hnz))
    · exact hcomp i (mem_compl.mpr hi)
  calc Sol.card = (Sol.image proj).card := (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (↥(Iᶜ) → ZMod p)).card := card_le_card (subset_univ _)
    _ = p ^ t := by
        rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, card_compl,
          Fintype.card_fin, hIcard, Nat.sub_sub_self htk.le]

private lemma card_hensel_fin_le {p k : ℕ} [Fact p.Prime] (hkp : k < p) (b : Fin k → ℤ) :
    ∀ t : ℕ, 1 ≤ t → t ≤ k →
      (univ.filter fun u : Fin k → Fin (p ^ t) =>
        Function.Injective (fun i => ((u i).1 : ZMod p)) ∧
        ∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) t) ∣ (∑ i, ((u i).1 : ℤ) ^ (j.1 + 1) - b j)).card ≤
        k.factorial * p ^ (t * (t - 1) / 2) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  intro t ht1
  induction t with
  | zero => omega
  | succ t ih =>
    intro htk
    rcases t with _ | t
    · simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, mul_one]
      let toZMod : (Fin k → Fin (p ^ 1)) → (Fin k → ZMod p) := fun u i => ((u i).1 : ZMod p)
      set S := univ.filter fun u : Fin k → Fin (p ^ 1) =>
        Function.Injective (fun i => ((u i).1 : ZMod p)) ∧
        ∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) 1) ∣ (∑ i, ((u i).1 : ℤ) ^ (j.1 + 1) - b j)
      have hinj : Function.Injective toZMod := fun u₁ u₂ h => funext fun i => by
        have hi := congrFun h i
        have h1 : (u₁ i).1 < p := by simpa using (u₁ i).2
        have h2 : (u₂ i).1 < p := by simpa using (u₂ i).2
        have hv : (u₁ i).1 % p = (u₂ i).1 % p := by
          have := congrArg ZMod.val hi; rwa [ZMod.val_natCast, ZMod.val_natCast] at this
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
        exact Fin.ext hv
      have hsub : S.image toZMod ⊆
          univ.filter fun u : Fin k → ZMod p => ∀ j : Fin k, ∑ i, u i ^ (j.1 + 1) = (b j : ZMod p) := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
        refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
        have hdvd : (p : ℤ) ∣ (∑ i, ((u i).1 : ℤ) ^ (j.1 + 1) - b j) := by
          have h := (mem_filter.mp hu).2.2 j
          rwa [show min (j.1 + 1) 1 = 1 by omega, pow_one] at h
        have h0 : ((∑ i, ((u i).1 : ℤ) ^ (j.1 + 1) - b j : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0
        exact sub_eq_zero.mp h0
      calc S.card = (S.image toZMod).card := (card_image_of_injective S hinj).symm
        _ ≤ _ := card_le_card hsub
        _ ≤ k.factorial := card_mod_p_le_factorial hkp (fun j => (b j : ZMod p))
    · set t' := t + 1
      have ht'1 : 1 ≤ t' := Nat.succ_pos t
      have ht'k : t' < k := by omega
      have hprev := ih ht'1 ht'k.le
      set Snext := univ.filter fun u : Fin k → Fin (p ^ (t' + 1)) =>
        Function.Injective (fun i => ((u i).1 : ZMod p)) ∧
        ∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) (t' + 1)) ∣ (∑ i, ((u i).1 : ℤ) ^ (j.1 + 1) - b j)
      set Sprev := univ.filter fun v : Fin k → Fin (p ^ t') =>
        Function.Injective (fun i => ((v i).1 : ZMod p)) ∧
        ∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) t') ∣ (∑ i, ((v i).1 : ℤ) ^ (j.1 + 1) - b j)
      let red : (Fin k → Fin (p ^ (t' + 1))) → (Fin k → Fin (p ^ t')) :=
        fun u i => ⟨(u i).1 % p ^ t', Nat.mod_lt _ (pow_pos hp0 t')⟩
      have hred_mem : ∀ u ∈ Snext, red u ∈ Sprev := by
        intro u hu
        obtain ⟨hinj, hcond⟩ := (mem_filter.mp hu).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · have hmod : ∀ i, (((red u i).1 : ℕ) : ZMod p) = ((u i).1 : ZMod p) := fun i => by
            rw [ZMod.natCast_eq_natCast_iff]
            exact Nat.ModEq.of_dvd (dvd_pow_self p (by omega)) (Nat.mod_modEq (u i).1 (p ^ t'))
          intro i₁ i₂ h; exact hinj (by simp only [← hmod]; exact h)
        · intro j
          set e := min (j.1 + 1) t'
          have he_le : e ≤ t' := min_le_right _ _
          have hu_e : ((p : ℤ) ^ e) ∣ (∑ i, ((u i).1 : ℤ) ^ (j.1 + 1) - b j) :=
            dvd_trans (pow_dvd_pow (p : ℤ) (min_le_min_left _ (Nat.le_succ t'))) (hcond j)
          have hsub_e : ((p : ℤ) ^ e) ∣ (∑ i, ((u i).1 : ℤ) ^ (j.1 + 1) - ∑ i, ((red u i).1 : ℤ) ^ (j.1 + 1)) := by
            rw [← sum_sub_distrib]
            refine dvd_sum fun i _ => ?_
            have hd1 : ((p : ℤ) ^ t') ∣ ((u i).1 : ℤ) - ((red u i).1 : ℤ) := by
              refine ⟨((u i).1 / p ^ t' : ℕ), ?_⟩
              have hdiv : ((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ) + (((u i).1 % p ^ t' : ℕ) : ℤ) =
                  ((u i).1 : ℤ) := by exact_mod_cast Nat.div_add_mod (u i).1 (p ^ t')
              change ((u i).1 : ℤ) - (((u i).1 % p ^ t' : ℕ) : ℤ) = ((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ)
              linarith
            exact dvd_trans (dvd_trans (pow_dvd_pow (p : ℤ) he_le) hd1) (sub_dvd_pow_sub_pow _ _ _)
          have := dvd_sub hu_e hsub_e
          convert this using 1; ring
      have hfib : ∀ v ∈ Sprev, (Snext.filter fun u => red u = v).card ≤ p ^ t' := by
        intro v hv
        obtain ⟨hvinj, hvcond⟩ := (mem_filter.mp hv).2
        let quotMap : (Fin k → Fin (p ^ (t' + 1))) → (Fin k → ZMod p) :=
          fun u i => (((u i).1 / p ^ t' : ℕ) : ZMod p)
        have hqinj : Set.InjOn quotMap (Snext.filter fun u => red u = v) := by
          intro u₁ hu₁ u₂ hu₂ hq
          have hr₁ := (mem_filter.mp hu₁).2
          have hr₂ := (mem_filter.mp hu₂).2
          ext i
          have hdiv₁ := Nat.div_add_mod (u₁ i).1 (p ^ t')
          have hdiv₂ := Nat.div_add_mod (u₂ i).1 (p ^ t')
          have hm₁ : (u₁ i).1 % p ^ t' = (v i).1 := congrArg Fin.val (congrFun hr₁ i)
          have hm₂ : (u₂ i).1 % p ^ t' = (v i).1 := congrArg Fin.val (congrFun hr₂ i)
          have hlt₁ : (u₁ i).1 / p ^ t' < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp0 t'), mul_comm, ← pow_succ]; exact (u₁ i).2
          have hlt₂ : (u₂ i).1 / p ^ t' < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp0 t'), mul_comm, ← pow_succ]; exact (u₂ i).2
          have hqeq : (u₁ i).1 / p ^ t' = (u₂ i).1 / p ^ t' := by
            have := congrArg ZMod.val (congrFun hq i)
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at this
            exact this
          calc (u₁ i).1
              = p ^ t' * ((u₁ i).1 / p ^ t') + (u₁ i).1 % p ^ t' := hdiv₁.symm
            _ = p ^ t' * ((u₂ i).1 / p ^ t') + (u₂ i).1 % p ^ t' := by rw [hqeq, hm₁, hm₂]
            _ = (u₂ i).1 := hdiv₂
        let c : Fin (k - t') → ZMod p := fun r =>
          (((t' + r.1 + 1 : ℕ) : ZMod p))⁻¹ *
            (((-(∑ i, ((v i).1 : ℤ) ^ (t' + r.1 + 1) - b ⟨t' + r.1, by omega⟩) / ((p : ℤ) ^ t') : ℤ)) : ZMod p)
        have hqsub : (Snext.filter fun u => red u = v).image quotMap ⊆
            univ.filter fun z : Fin k → ZMod p =>
              ∀ r : Fin (k - t'), ∑ i : Fin k, ((v i).1 : ZMod p) ^ (t' + r.1) * z i = c r := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
          obtain ⟨huS, hruv⟩ := mem_filter.mp hu
          refine mem_filter.mpr ⟨mem_univ _, fun r => ?_⟩
          set j : Fin k := ⟨t' + r.1, by omega⟩
          have hj_val : j.1 = t' + r.1 := rfl
          have hju : ((p : ℤ) ^ (t' + 1)) ∣ (∑ i, ((u i).1 : ℤ) ^ (j.1 + 1) - b j) := by
            have h := (mem_filter.mp huS).2.2 j
            rwa [show min (j.1 + 1) (t' + 1) = t' + 1 by omega] at h
          have hbin : ∀ i : Fin k, ((p : ℤ) ^ (t' + 1)) ∣
              (((u i).1 : ℤ) ^ (j.1 + 1) - ((v i).1 : ℤ) ^ (j.1 + 1) -
                ((j.1 + 1 : ℕ) : ℤ) * ((v i).1 : ℤ) ^ j.1 * ((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ)) := by
            intro i
            have hueq : ((u i).1 : ℤ) = ((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ) + ((v i).1 : ℤ) := by
              have hdiv := Nat.div_add_mod (u i).1 (p ^ t')
              have hm : (u i).1 % p ^ t' = (v i).1 := congrArg Fin.val (congrFun hruv i)
              rw [hm] at hdiv; exact_mod_cast hdiv.symm
            rw [hueq, add_pow]
            set term : ℕ → ℤ := fun m =>
              (((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ)) ^ m *
                ((v i).1 : ℤ) ^ (j.1 + 1 - m) * ((j.1 + 1).choose m : ℤ)
            have h01 : ∑ m ∈ (range (j.1 + 1 + 1)).filter (· < 2), term m =
                ((v i).1 : ℤ) ^ (j.1 + 1) +
                ((j.1 + 1 : ℕ) : ℤ) * ((v i).1 : ℤ) ^ j.1 * ((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ) := by
              have hf : (range (j.1 + 1 + 1)).filter (· < 2) = {0, 1} := by
                ext m; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; omega
              rw [hf, sum_pair (by norm_num)]
              simp only [term, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
                mul_one, pow_one, Nat.add_sub_cancel, Nat.choose_one_right]; ring
            have hpart := (sum_filter_add_sum_filter_not (range (j.1 + 1 + 1)) (· < 2) term).symm
            have hsub_eq : (∑ m ∈ range (j.1 + 1 + 1), term m) -
                ((v i).1 : ℤ) ^ (j.1 + 1) -
                ((j.1 + 1 : ℕ) : ℤ) * ((v i).1 : ℤ) ^ j.1 * ((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ) =
                ∑ m ∈ (range (j.1 + 1 + 1)).filter (fun m => ¬ m < 2), term m := by
              rw [hpart, h01]; ring
            change ((p : ℤ) ^ (t' + 1)) ∣
              ((∑ m ∈ range (j.1 + 1 + 1), term m) - ((v i).1 : ℤ) ^ (j.1 + 1) -
                ((j.1 + 1 : ℕ) : ℤ) * ((v i).1 : ℤ) ^ j.1 * ((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ))
            rw [hsub_eq]
            refine dvd_sum fun m hm => ?_
            have hm2 : 2 ≤ m := not_lt.mp (mem_filter.mp hm).2
            simp only [term, mul_pow, ← pow_mul]
            refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _) _
            exact pow_dvd_pow (p : ℤ) (by nlinarith)
          have hcomb := dvd_sub hju (dvd_sum fun i (_ : i ∈ univ) => hbin i)
          have hcomb_eq : (∑ i : Fin k, ((u i).1 : ℤ) ^ (j.1 + 1) - b j) -
              ∑ i : Fin k, (((u i).1 : ℤ) ^ (j.1 + 1) - ((v i).1 : ℤ) ^ (j.1 + 1) -
                ((j.1 + 1 : ℕ) : ℤ) * ((v i).1 : ℤ) ^ j.1 * ((p : ℤ) ^ t') * (((u i).1 / p ^ t' : ℕ) : ℤ)) =
              (∑ i : Fin k, ((v i).1 : ℤ) ^ (j.1 + 1) - b j) +
                ((p : ℤ) ^ t') * (((j.1 + 1 : ℕ) : ℤ) *
                  ∑ i : Fin k, ((v i).1 : ℤ) ^ j.1 * (((u i).1 / p ^ t' : ℕ) : ℤ)) := by
            simp only [sum_sub_distrib, mul_sum]
            have hterm : ∑ i : Fin k, ((j.1 + 1 : ℕ) : ℤ) * ((v i).1 : ℤ) ^ j.1 * ((p : ℤ) ^ t') *
                (((u i).1 / p ^ t' : ℕ) : ℤ) =
                ∑ i : Fin k, ((p : ℤ) ^ t') * (((j.1 + 1 : ℕ) : ℤ) *
                  (((v i).1 : ℤ) ^ j.1 * (((u i).1 / p ^ t' : ℕ) : ℤ))) :=
              sum_congr rfl fun i _ => by ring
            rw [hterm]; ring
          rw [hcomb_eq] at hcomb
          have hv_dvd : ((p : ℤ) ^ t') ∣ (∑ i : Fin k, ((v i).1 : ℤ) ^ (j.1 + 1) - b j) := by
            have h := hvcond j
            rwa [show min (j.1 + 1) t' = t' by omega] at h
          set D : ℤ := (∑ i : Fin k, ((v i).1 : ℤ) ^ (j.1 + 1) - b j) / ((p : ℤ) ^ t')
          have hD : ∑ i : Fin k, ((v i).1 : ℤ) ^ (j.1 + 1) - b j = ((p : ℤ) ^ t') * D :=
            (Int.mul_ediv_cancel' hv_dvd).symm
          have hpt0 : ((p : ℤ) ^ t') ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp0.ne')
          rw [hD, pow_succ, ← mul_add, mul_dvd_mul_iff_left hpt0] at hcomb
          have hmod0 : ((D + ((j.1 + 1 : ℕ) : ℤ) *
              ∑ i : Fin k, ((v i).1 : ℤ) ^ j.1 * (((u i).1 / p ^ t' : ℕ) : ℤ) : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hcomb
          have hjp : (((t' + r.1 + 1 : ℕ) : ZMod p)) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]
            exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          have hnegD : ((-(∑ i : Fin k, ((v i).1 : ℤ) ^ (t' + r.1 + 1) - b ⟨t' + r.1, by omega⟩) / ((p : ℤ) ^ t') : ℤ)) = -D := by
            change (-(∑ i : Fin k, ((v i).1 : ℤ) ^ (j.1 + 1) - b j) / ((p : ℤ) ^ t') : ℤ) = -D
            rw [hD, ← mul_neg, Int.mul_ediv_cancel_left _ hpt0]
          simp only [c, hnegD, Int.cast_neg]
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow] at hmod0
          have hsum_eq : (((t' + r.1 + 1 : ℕ) : ZMod p)) *
              ∑ i : Fin k, ((v i).1 : ZMod p) ^ (t' + r.1) * quotMap u i = -(D : ZMod p) := by
            have hmod0' : (D : ZMod p) + (((t' + r.1 + 1 : ℕ) : ZMod p)) *
                ∑ i : Fin k, ((v i).1 : ZMod p) ^ (t' + r.1) * quotMap u i = 0 := by
              simpa only [quotMap, hj_val] using hmod0
            linear_combination hmod0'
          rw [← hsum_eq, inv_mul_cancel_left₀ hjp]
        calc (Snext.filter fun u => red u = v).card
            = ((Snext.filter fun u => red u = v).image quotMap).card := (card_image_of_injOn hqinj).symm
          _ ≤ _ := card_le_card hqsub
          _ ≤ p ^ t' := card_hensel_step ht'1 ht'k (fun i => ((v i).1 : ZMod p)) hvinj c
      have hcard_next : Snext.card = ∑ v ∈ Sprev, (Snext.filter fun u => red u = v).card := by
        rw [← card_biUnion]
        · congr 1; ext u; simp only [mem_biUnion, mem_filter]
          exact ⟨fun hu => ⟨red u, hred_mem u hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
        · intro v₁ _ v₂ _ hne
          exact Finset.disjoint_left.mpr fun u h₁ h₂ =>
            hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
      have hexp : t' * (t' - 1) / 2 + t' = (t' + 1) * t' / 2 := by
        have h1 : t' * (t' - 1) + 2 * t' = (t' + 1) * t' := by
          cases t' with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
        have h2 : Even (t' * (t' - 1)) := by
          cases t' with
          | zero => exact ⟨0, rfl⟩
          | succ m => simpa [Nat.mul_comm] using Nat.even_mul_succ_self m
        obtain ⟨q, hq⟩ := h2; omega
      calc Snext.card = ∑ v ∈ Sprev, (Snext.filter fun u => red u = v).card := hcard_next
        _ ≤ ∑ _v ∈ Sprev, p ^ t' := sum_le_sum hfib
        _ = Sprev.card * p ^ t' := by rw [sum_const, smul_eq_mul]
        _ ≤ (k.factorial * p ^ (t' * (t' - 1) / 2)) * p ^ t' := Nat.mul_le_mul_right _ hprev
        _ = k.factorial * p ^ ((t' + 1) * t' / 2) := by rw [mul_assoc, ← pow_add, hexp]

lemma card_hensel_Icc_le {p k : ℕ} [Fact p.Prime] (hk1 : 1 ≤ k) (hkp : k < p) (lo : ℤ) (P : ℕ)
    (hP : P ≤ p ^ k) (b : Fin k → ℤ) :
    ((Fintype.piFinset fun _ : Fin k => Icc lo (lo + P - 1)).filter fun u =>
        Function.Injective (fun i => (u i : ZMod p)) ∧
        ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k u j - b j)).card ≤
      k.factorial * p ^ (k * (k - 1) / 2) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set S := (Fintype.piFinset fun _ : Fin k => Icc lo (lo + P - 1)).filter fun u =>
    Function.Injective (fun i => (u i : ZMod p)) ∧
    ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k u j - b j)
  let red : (Fin k → ℤ) → (Fin k → Fin (p ^ k)) :=
    fun u i => ⟨(u i).emod ((p : ℤ) ^ k) |>.toNat, by
      have hpos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp0) k
      have hlt := Int.emod_lt_of_pos (u i) hpos
      have hnn := Int.emod_nonneg (u i) hpos.ne'
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm ▸ hlt⟩
  have hred_eq : ∀ (u : Fin k → ℤ) (i : Fin k),
      ((p : ℤ) ^ k) ∣ (u i - ((red u i).1 : ℤ)) := fun u i => by
    have hpos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp0) k
    have hnn := Int.emod_nonneg (u i) hpos.ne'
    have hcast : ((red u i).1 : ℤ) = u i % ((p : ℤ) ^ k) := Int.toNat_of_nonneg hnn
    rw [hcast]
    refine ⟨u i / ((p : ℤ) ^ k), ?_⟩
    have hdiv := Int.ediv_mul_add_emod (u i) ((p : ℤ) ^ k)
    rw [mul_comm] at hdiv; linarith
  have hinj : Set.InjOn red S := by
    intro u₁ hu₁ u₂ hu₂ h
    ext i
    have h1 := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hu₁).1 i)
    have h2 := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hu₂).1 i)
    have hd1 := hred_eq u₁ i
    have hd2 := hred_eq u₂ i
    have hred_i : ((red u₁ i).1 : ℤ) = ((red u₂ i).1 : ℤ) := by
      exact_mod_cast congrArg Fin.val (congrFun h i)
    have hd : ((p : ℤ) ^ k) ∣ (u₁ i - u₂ i) := by
      have := dvd_sub hd1 hd2
      rwa [hred_i, sub_sub_sub_cancel_right] at this
    obtain ⟨q, hq⟩ := hd
    have hq0 : q = 0 := by
      by_contra hq0
      have habs : |u₁ i - u₂ i| < (p : ℤ) ^ k := by
        rw [abs_lt]; constructor <;> linarith [show (P : ℤ) ≤ (p : ℤ) ^ k by exact_mod_cast hP]
      have h1q : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
      have h2q : (p : ℤ) ^ k ≤ |((p : ℤ) ^ k) * q| := by
        rw [abs_mul, abs_of_pos (pow_pos (by exact_mod_cast hp0) k)]; nlinarith
      rw [← hq] at h2q; linarith
    linarith [show u₁ i - u₂ i = 0 by rw [hq, hq0, mul_zero]]
  have hsub : S.image red ⊆
      univ.filter fun w : Fin k → Fin (p ^ k) =>
        Function.Injective (fun i => ((w i).1 : ZMod p)) ∧
        ∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) k) ∣ (∑ i, ((w i).1 : ℤ) ^ (j.1 + 1) - b j) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    obtain ⟨huinj, hudvd⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun j => ?_⟩
    · have hmod : ∀ i, (((red u i).1 : ℕ) : ZMod p) = (u i : ZMod p) := fun i => by
        have hd : (p : ℤ) ∣ (u i - ((red u i).1 : ℤ)) :=
          dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (hred_eq u i)
        have h0 : ((u i - ((red u i).1 : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        push_cast at h0; exact (sub_eq_zero.mp h0).symm
      intro i₁ i₂ h; exact huinj (by simp only [← hmod]; exact h)
    · rw [show min (j.1 + 1) k = j.1 + 1 by omega]
      have hsub_pow : ((p : ℤ) ^ (j.1 + 1)) ∣
          (momentVec k u j - ∑ i, ((red u i).1 : ℤ) ^ (j.1 + 1)) := by
        unfold momentVec; rw [← sum_sub_distrib]
        refine dvd_sum fun i _ => ?_
        exact dvd_trans (dvd_trans (pow_dvd_pow (p : ℤ) j.2) (hred_eq u i)) (sub_dvd_pow_sub_pow _ _ _)
      have := dvd_sub (hudvd j) hsub_pow
      convert this using 1; ring
  calc S.card = (S.image red).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ k.factorial * p ^ (k * (k - 1) / 2) := card_hensel_fin_le hkp b k hk1 le_rfl

end Hensel

/-! ### Karatsuba's p-adic recursion -/

private lemma Jcount_tupleProd_scale_le {k s₂ : ℕ} (p : ℕ) (hp : 0 < p)
    (U : Finset (Fin k → ℤ)) (W : Finset (Fin s₂ → ℤ)) :
    Jcount k (tupleProd U (W.image fun w i => (p : ℤ) * w i)) ≤
      ((U ×ˢ U).filter fun q =>
        ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k q.1 j - momentVec k q.2 j)).card *
      Jcount k W := by
  set pW := W.image fun w i => (p : ℤ) * w i
  set C := (U ×ˢ U).filter fun q =>
    ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k q.1 j - momentVec k q.2 j)
  have hshift : ∀ δ : Fin k → ℤ,
      ((W ×ˢ W).filter fun r => momentVec k r.2 - momentVec k r.1 = δ).card ≤ Jcount k W := by
    intro δ
    set V := W.image (momentVec k)
    let cnt (v : Fin k → ℤ) : ℕ := (W.filter fun w => momentVec k w = v).card
    have hcard : ((W ×ˢ W).filter fun r => momentVec k r.2 - momentVec k r.1 = δ).card =
        ∑ v ∈ V, cnt v * cnt (v + δ) := by
      have hbi : (W ×ˢ W).filter (fun r => momentVec k r.2 - momentVec k r.1 = δ) =
          V.biUnion fun v =>
            (W.filter fun w => momentVec k w = v) ×ˢ (W.filter fun w' => momentVec k w' = v + δ) := by
        ext ⟨w, w'⟩
        simp only [mem_filter, mem_product, mem_biUnion, mem_image, V]
        constructor
        · rintro ⟨⟨hw, hw'⟩, hδ⟩
          exact ⟨momentVec k w, ⟨w, hw, rfl⟩, ⟨hw, rfl⟩, ⟨hw', by rw [← hδ]; abel⟩⟩
        · rintro ⟨v, -, ⟨hw, rfl⟩, ⟨hw', h'⟩⟩
          exact ⟨⟨hw, hw'⟩, by rw [h']; abel⟩
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun v _ => by rw [card_product]
      · intro v₁ _ v₂ _ hne
        exact Finset.disjoint_left.mpr fun ⟨w, w'⟩ h₁ h₂ => by
          simp only [mem_product, mem_filter] at h₁ h₂
          exact hne (h₁.1.2.symm.trans h₂.1.2)
    rw [hcard, Jcount_eq_sum_sq]
    have h2 : 2 * ∑ v ∈ V, cnt v * cnt (v + δ) ≤ ∑ v ∈ V, cnt v ^ 2 + ∑ v ∈ V, cnt (v + δ) ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      have hsq : (0 : ℤ) ≤ ((cnt v : ℤ) - cnt (v + δ)) ^ 2 := sq_nonneg _
      have : (2 * (cnt v * cnt (v + δ)) : ℤ) ≤ (cnt v : ℤ) ^ 2 + (cnt (v + δ) : ℤ) ^ 2 := by nlinarith
      exact_mod_cast this
    have hsum_shift : ∑ v ∈ V, cnt (v + δ) ^ 2 ≤ ∑ v ∈ V, cnt v ^ 2 := by
      have h1 : ∑ v ∈ V, cnt (v + δ) ^ 2 = ∑ v ∈ V.image (· + δ), cnt v ^ 2 :=
        (sum_image (f := fun v => cnt v ^ 2) fun a _ b _ h => add_right_cancel h).symm
      rw [h1]
      have hsub : (V.image (· + δ)).filter (· ∈ V) ⊆ V := fun v hv => (mem_filter.mp hv).2
      have hzero : ∀ v ∈ V.image (· + δ), v ∉ V → cnt v ^ 2 = 0 := fun v _ hv => by
        have he : W.filter (fun w => momentVec k w = v) = ∅ := by
          ext w; simp only [mem_filter, notMem_empty, iff_false, not_and]
          exact fun hw h => hv (mem_image.mpr ⟨w, hw, h⟩)
        simp [cnt, he]
      rw [← sum_filter_add_sum_filter_not (V.image (· + δ)) (· ∈ V),
        sum_eq_zero (fun v hv => hzero v (mem_filter.mp hv).1 (mem_filter.mp hv).2), add_zero]
      exact sum_le_sum_of_subset hsub
    have h2' : 2 * ∑ v ∈ V, cnt v * cnt (v + δ) ≤ 2 * ∑ v ∈ V, cnt v ^ 2 := by omega
    exact Nat.le_of_mul_le_mul_left h2' (by norm_num)
  set Sol := ((tupleProd U pW) ×ˢ (tupleProd U pW)).filter fun q => momentVec k q.1 = momentVec k q.2
  let f : ((Fin k → ℤ) × (Fin k → ℤ)) → Finset ((Fin s₂ → ℤ) × (Fin s₂ → ℤ)) :=
    fun q => (W ×ˢ W).filter fun r =>
      momentVec k r.2 - momentVec k r.1 = fun j => (momentVec k q.1 j - momentVec k q.2 j) / ((p : ℤ) ^ (j.1 + 1))
  let toPair : ((Fin k → ℤ) × (Fin k → ℤ)) × ((Fin s₂ → ℤ) × (Fin s₂ → ℤ)) →
      (Fin (k + s₂) → ℤ) × (Fin (k + s₂) → ℤ) :=
    fun x => (Fin.append x.1.1 (fun i => (p : ℤ) * x.2.1 i),
              Fin.append x.1.2 (fun i => (p : ℤ) * x.2.2 i))
  have hcover : Sol ⊆ (C.sigma f).image (fun x => toPair (x.1, x.2)) := by
    intro ⟨a, b⟩ hab
    simp only [Sol, mem_filter, mem_product, tupleProd, mem_image, pW] at hab
    obtain ⟨⟨⟨⟨u₁, v₁⟩, ⟨hu₁, ⟨w₁, hw₁, rfl⟩⟩, rfl⟩, ⟨⟨u₂, v₂⟩, ⟨hu₂, ⟨w₂, hw₂, rfl⟩⟩, rfl⟩⟩, hmom⟩ := hab
    have hmom_j : ∀ j : Fin k, momentVec k u₁ j - momentVec k u₂ j =
        ((p : ℤ) ^ (j.1 + 1)) * (momentVec k w₂ j - momentVec k w₁ j) := fun j => by
      have h := congrFun hmom j
      simp only [momentVec_append, Pi.add_apply] at h
      have hsc : ∀ w : Fin s₂ → ℤ, momentVec k (fun i => (p : ℤ) * w i) j =
          ((p : ℤ) ^ (j.1 + 1)) * momentVec k w j := fun w => by
        simp only [momentVec, mul_pow, ← mul_sum]
      rw [hsc w₁, hsc w₂] at h; linarith
    have hCmem : (u₁, u₂) ∈ C :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hu₁, hu₂⟩, fun j => ⟨_, hmom_j j⟩⟩
    have hfmem : (w₁, w₂) ∈ f (u₁, u₂) := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hw₁, hw₂⟩, funext fun j => ?_⟩
      simp only [Pi.sub_apply]
      rw [hmom_j j, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.ne'))]
    exact mem_image.mpr ⟨⟨(u₁, u₂), (w₁, w₂)⟩, mem_sigma.mpr ⟨hCmem, hfmem⟩, rfl⟩
  calc Jcount k (tupleProd U pW) = Sol.card := rfl
    _ ≤ ((C.sigma f).image (fun x => toPair (x.1, x.2))).card := card_le_card hcover
    _ ≤ (C.sigma f).card := card_image_le
    _ = ∑ q ∈ C, (f q).card := card_sigma ..
    _ ≤ ∑ _q ∈ C, Jcount k W := sum_le_sum fun q _ => hshift _
    _ = C.card * Jcount k W := by rw [sum_const, smul_eq_mul]

/-- The p-adic exponent decay `Δ(k, r) = (k(k+1)/2) * (1 - 1/k)^r`. -/
noncomputable def delta (k r : ℕ) : ℝ :=
  ((k * (k + 1) : ℕ) / 2 : ℝ) * (1 - (1 : ℝ) / k) ^ r

/-- The step constant in Karatsuba's recursion. -/
noncomputable def stepConst (k r : ℕ) : ℝ :=
  let s : ℕ := k ^ 2 + k * (r + 1)
  4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s + k ^ 2) * (3 : ℝ) ^ (k ^ 2)

/-- The overall constant `C(k, r)` in Karatsuba's VMVT bound. -/
noncomputable def vmvtConst (k r : ℕ) : ℝ :=
  ((16 * (k : ℝ) ^ 2) ^ (k ^ 3)) * ∏ t ∈ range r, stepConst k t

private lemma stepConst_ge_one {k r : ℕ} (hk : 2 ≤ k) : 1 ≤ stepConst k r := by
  unfold stepConst
  set s : ℕ := k ^ 2 + k * (r + 1)
  have hs : (1 : ℝ) ≤ (s : ℝ) := by
    have : 1 ≤ k ^ 2 + k * (r + 1) := by nlinarith
    exact_mod_cast this
  have h1 : (1 : ℝ) ≤ (s : ℝ) ^ (2 * k) := one_le_pow₀ hs
  have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s + k ^ 2) := one_le_pow₀ (by norm_num)
  have h4 : (1 : ℝ) ≤ (3 : ℝ) ^ (k ^ 2) := one_le_pow₀ (by norm_num)
  have h12 : (1 : ℝ) ≤ (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) := one_le_mul_of_one_le_of_one_le h1 h2
  have h34 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s + k ^ 2) * (3 : ℝ) ^ (k ^ 2) := one_le_mul_of_one_le_of_one_le h3 h4
  have h1234 := one_le_mul_of_one_le_of_one_le h12 h34
  linarith

private lemma vmvtConst_ge_base {k r : ℕ} (hk : 2 ≤ k) :
    (16 * (k : ℝ) ^ 2) ^ (k ^ 3) ≤ vmvtConst k r := by
  unfold vmvtConst
  have hprod : (1 : ℝ) ≤ ∏ t ∈ range r, stepConst k t := by
    induction r with
    | zero => simp
    | succ r ih => rw [prod_range_succ]; exact one_le_mul_of_one_le_of_one_le ih (stepConst_ge_one hk)
  nlinarith [show (0 : ℝ) ≤ (16 * (k : ℝ) ^ 2) ^ (k ^ 3) by positivity]

private lemma vmvtConst_succ (k r : ℕ) :
    vmvtConst k (r + 1) = stepConst k r * vmvtConst k r := by
  unfold vmvtConst
  rw [prod_range_succ]; ring

private lemma delta_nonneg {k r : ℕ} (hk : 2 ≤ k) : 0 ≤ delta k r := by
  unfold delta
  have hk' : (1 : ℝ) / k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
  exact mul_nonneg (by positivity) (pow_nonneg (by linarith) r)

private lemma delta_le_tri {k r : ℕ} (hk : 2 ≤ k) : delta k r ≤ (k * (k + 1) : ℕ) / 2 := by
  unfold delta
  have hk0 : (0 : ℝ) ≤ 1 - (1 : ℝ) / k := by
    have : (1 : ℝ) / k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
    linarith
  have hk1 : 1 - (1 : ℝ) / k ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / k := by positivity
    linarith
  have hpow : (1 - (1 : ℝ) / k) ^ r ≤ 1 := pow_le_one₀ hk0 hk1
  have htri : (0 : ℝ) ≤ ((k * (k + 1) : ℕ) / 2 : ℝ) := by positivity
  nlinarith

/-- Residue-class containment: `{x ∈ Icc 1 P | x ≡ a [MOD p]} ⊆ p * Icc 1 (P/p + 1) + (a.val - p)`. -/
private lemma resClass_subset {p P : ℕ} [Fact p.Prime] (a : ZMod p) :
    (Finset.Icc (1 : ℤ) (P : ℤ)).filter (fun x : ℤ => (x : ZMod p) = a) ⊆
      (Finset.Icc (1 : ℤ) ((P / p + 1 : ℕ) : ℤ)).image (fun z : ℤ => (p : ℤ) * z + ((a.val : ℤ) - p)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  intro x hx
  obtain ⟨hxI, hxa⟩ := mem_filter.mp hx
  obtain ⟨hx1, hxP⟩ := mem_Icc.mp hxI
  have hdvd : (p : ℤ) ∣ (x - a.val) := by
    have h0 : ((x - a.val : ℤ) : ZMod p) = 0 := by
      push_cast; rw [hxa, ZMod.natCast_zmod_val, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  obtain ⟨q, hq⟩ := hdvd
  refine mem_image.mpr ⟨q + 1, mem_Icc.mpr ⟨?_, ?_⟩, by linarith⟩
  · have ha_lt : (a.val : ℤ) < p := by exact_mod_cast a.val_lt
    have : (0 : ℤ) < (p : ℤ) * (q + 1) := by linarith
    nlinarith
  · have hqle : q ≤ (P / p : ℕ) := by
      have hdiv : q ≤ (P : ℤ) / (p : ℤ) :=
        Int.le_ediv_of_mul_le (by exact_mod_cast hp_pos) (by linarith [show (0 : ℤ) ≤ a.val from Nat.cast_nonneg _])
      simpa [Int.natCast_ediv] using hdiv
    simp only [Nat.cast_add, Nat.cast_one]; linarith

/-- Degenerate tuple bound: tuples in `{1..P}^s` using `< k` residues mod `p`. -/
private lemma Jcount_degenerate_le {p k s P : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hs1 : 1 ≤ s) (hkp : k < p) :
    (Jcount k ((Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P).filter
        fun x => (univ.image fun i => (x i : ZMod p)).card < k) : ℝ) ≤
      (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (J s k (P / p + 1) : ℝ) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set Q := P / p + 1
  set Box := Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P
  set S₂ := Box.filter fun x => (univ.image fun i => (x i : ZMod p)).card < k
  let A : ZMod p → Finset ℤ := fun a => (Icc (1 : ℤ) P).filter fun x => (x : ZMod p) = a
  have hA_disj : ∀ (I : Finset (ZMod p)), (I : Set (ZMod p)).PairwiseDisjoint A := fun _ a _ b _ hab =>
    Finset.disjoint_left.mpr fun x ha hb => hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hJ_A : ∀ a : ZMod p, Jcount k (Fintype.piFinset fun _ : Fin s => A a) ≤ J s k Q := fun a => by
    have hsub : (Fintype.piFinset fun _ : Fin s => A a) ⊆
        ((Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) Q).image (fun z i => (p : ℤ) * z i)).image
          (fun y i => y i + ((a.val : ℤ) - p)) := by
      intro x hx
      have hxi : ∀ i, ∃ z ∈ Icc (1 : ℤ) Q, (p : ℤ) * z + ((a.val : ℤ) - p) = x i := fun i =>
        mem_image.mp (resClass_subset a (Fintype.mem_piFinset.mp hx i))
      choose z hz hzeq using hxi
      exact mem_image.mpr ⟨fun i => (p : ℤ) * z i,
        mem_image.mpr ⟨z, Fintype.mem_piFinset.mpr hz, rfl⟩, funext hzeq⟩
    calc Jcount k (Fintype.piFinset fun _ : Fin s => A a)
        ≤ Jcount k (((Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) Q).image (fun z i => (p : ℤ) * z i)).image
            (fun y i => y i + ((a.val : ℤ) - p))) := Jcount_mono k hsub
      _ = Jcount k ((Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) Q).image (fun z i => (p : ℤ) * z i)) :=
          Jcount_shift k _ _
      _ = J s k Q := Jcount_scale k _ (by exact_mod_cast hp_pos.ne')
  set ℛ := (univ : Finset (ZMod p)).powersetCard (k - 1)
  have hS2_cov : S₂ ⊆ ℛ.biUnion fun R => Fintype.piFinset fun _ : Fin s => R.biUnion A := by
    intro x hx
    obtain ⟨hxB, hcard⟩ := mem_filter.mp hx
    set img := univ.image fun i => (x i : ZMod p)
    have himg_le : img.card ≤ k - 1 := by omega
    have hk1_le_p : k - 1 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
    obtain ⟨R, himgR, hRcard⟩ := exists_superset_card_eq himg_le hk1_le_p
    refine mem_biUnion.mpr ⟨R, mem_powersetCard.mpr ⟨subset_univ _, hRcard⟩, Fintype.mem_piFinset.mpr fun i => ?_⟩
    exact mem_biUnion.mpr ⟨(x i : ZMod p), himgR (mem_image.mpr ⟨i, mem_univ _, rfl⟩),
      mem_filter.mpr ⟨Fintype.mem_piFinset.mp hxB i, rfl⟩⟩
  have hS2_1 : (Jcount k S₂ : ℝ) ≤
      (ℛ.card : ℝ) * ∑ R ∈ ℛ, (Jcount k (Fintype.piFinset fun _ : Fin s => R.biUnion A) : ℝ) := by
    exact_mod_cast (Jcount_mono k hS2_cov).trans (Jcount_biUnion_le k ℛ _)
  have hS2_R : ∀ R ∈ ℛ, (Jcount k (Fintype.piFinset fun _ : Fin s => R.biUnion A) : ℝ) ≤
      (k : ℝ) ^ (2 * s) * (J s k Q : ℝ) := fun R hR => by
    have hRcard : R.card = k - 1 := (mem_powersetCard.mp hR).2
    have h1 := Jcount_piFinset_biUnion_le k s hs1 R A (hA_disj R)
    have hsum : ∑ a ∈ R, (Jcount k (Fintype.piFinset fun _ : Fin s => A a) : ℝ) ≤
        (R.card : ℝ) * (J s k Q : ℝ) := by
      calc _ ≤ ∑ _a ∈ R, (J s k Q : ℝ) := sum_le_sum fun a _ => by exact_mod_cast hJ_A a
        _ = (R.card : ℝ) * (J s k Q : ℝ) := by rw [sum_const, nsmul_eq_mul]
    have hRle : (R.card : ℝ) ≤ k := by rw [hRcard]; exact_mod_cast Nat.sub_le k 1
    calc (Jcount k (Fintype.piFinset fun _ : Fin s => R.biUnion A) : ℝ)
        ≤ (R.card : ℝ) ^ (2 * s - 1) * ((R.card : ℝ) * (J s k Q : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = (R.card : ℝ) ^ (2 * s) * (J s k Q : ℝ) := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * s)]
      _ ≤ (k : ℝ) ^ (2 * s) * (J s k Q : ℝ) := by gcongr
  have hRcard_le : (ℛ.card : ℝ) ≤ (p : ℝ) ^ (k - 1) := by
    have h1 : ℛ.card = p.choose (k - 1) := by rw [card_powersetCard, card_univ, ZMod.card]
    rw [h1]
    have h2 : p.choose (k - 1) ≤ p ^ (k - 1) := Nat.choose_le_pow p (k - 1)
    exact_mod_cast h2
  calc (Jcount k S₂ : ℝ)
      ≤ (ℛ.card : ℝ) * ∑ _R ∈ ℛ, ((k : ℝ) ^ (2 * s) * (J s k Q : ℝ)) :=
        hS2_1.trans (mul_le_mul_of_nonneg_left (sum_le_sum hS2_R) (by positivity))
    _ = ((ℛ.card : ℝ) ^ 2) * (k : ℝ) ^ (2 * s) * (J s k Q : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ((p : ℝ) ^ (k - 1)) ^ 2 * (k : ℝ) ^ (2 * s) * (J s k Q : ℝ) := by gcongr
    _ = (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (J s k Q : ℝ) := by rw [← pow_mul, mul_comm (k - 1) 2]

/-- Regular tuple bound: tuples in `{1..P}^(k + s0)` using `≥ k` distinct residues mod `p`. -/
private lemma Jcount_regular_le {p k s0 P : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hs0 : 1 ≤ s0)
    (hkp : k < p) (hP : P ≤ p ^ k) :
    (Jcount k ((Fintype.piFinset fun _ : Fin (k + s0) => Icc (1 : ℤ) P).filter
        fun x => k ≤ (univ.image fun i => (x i : ZMod p)).card) : ℝ) ≤
      ((k + s0 : ℕ) : ℝ) ^ (2 * k) * (p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) *
        (P : ℝ) ^ k * (k.factorial : ℝ) * (J s0 k (P / p + 1) : ℝ) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set s := k + s0
  set Q := P / p + 1
  set Box := Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P
  set S₁ := Box.filter fun x => k ≤ (univ.image fun i => (x i : ZMod p)).card
  let A : ZMod p → Finset ℤ := fun a => (Icc (1 : ℤ) P).filter fun x => (x : ZMod p) = a
  have hA_disj : ((univ : Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint A := fun a _ b _ hab =>
    Finset.disjoint_left.mpr fun x ha hb => hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  set ℐ := (univ : Finset (Fin s)).powersetCard k
  set U : Finset (Fin k → ℤ) := (Fintype.piFinset fun _ : Fin k => Icc (1 : ℤ) P).filter
    fun u => Function.Injective (fun i => (u i : ZMod p))
  set T0 : Finset (Fin (k + s0) → ℤ) := tupleProd U (Fintype.piFinset fun _ : Fin s0 => Icc (1 : ℤ) P)
  have hS1_cov : S₁ ⊆ ℐ.biUnion fun I => Box.filter fun x => Set.InjOn (fun i => (x i : ZMod p)) I := by
    intro x hx
    obtain ⟨hxB, hcard⟩ := mem_filter.mp hx
    obtain ⟨Img, hImgsub, hImgcard⟩ := exists_subset_card_eq hcard
    have hex : ∀ r ∈ Img, ∃ i : Fin s, (x i : ZMod p) = r := fun r hr => by
      obtain ⟨i, _, hi⟩ := mem_image.mp (hImgsub hr); exact ⟨i, hi⟩
    choose f hf using fun r : ↥Img => hex r.1 r.2
    set I := (univ : Finset ↥Img).image f
    have hfinj : Function.Injective f := fun r₁ r₂ h => Subtype.ext (by rw [← hf r₁, ← hf r₂, h])
    have hIcard : I.card = k := by
      rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe, hImgcard]
    refine mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨subset_univ _, hIcard⟩, mem_filter.mpr ⟨hxB, ?_⟩⟩
    intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨r₁, _, rfl⟩ := mem_image.mp hi₁
    obtain ⟨r₂, _, rfl⟩ := mem_image.mp hi₂
    have heq' : (x (f r₁) : ZMod p) = (x (f r₂) : ZMod p) := heq
    rw [hf r₁, hf r₂] at heq'
    exact congrArg f (Subtype.ext heq')
  have hS1_I : ∀ I ∈ ℐ, Jcount k (Box.filter fun x => Set.InjOn (fun i => (x i : ZMod p)) I) ≤
      Jcount k T0 := fun I hI => by
    have hIcard : I.card = k := (mem_powersetCard.mp hI).2
    have hIccard : (univ.filter fun i : Fin s => i ∉ I).card = s0 := by
      have : (univ.filter fun i : Fin s => i ∉ I) = Iᶜ := by ext i; simp
      rw [this, card_compl, Fintype.card_fin, hIcard]; omega
    let eI : Fin k ≃ {i : Fin s // i ∈ I} := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
    let eIc : Fin s0 ≃ {i : Fin s // ¬ i ∈ I} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hIccard)).symm
    let e : Fin s ≃ Fin s :=
      (finSumFinEquiv.symm.trans (Equiv.sumCongr eI eIc)).trans (Equiv.sumCompl (· ∈ I))
    have he_left : ∀ i : Fin k, e (Fin.castAdd s0 i) = (eI i).1 := fun i => by
      have h1 : finSumFinEquiv.symm (Fin.castAdd s0 i) = Sum.inl i :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      simp [e, h1]
    have hperm : Jcount k (Box.filter fun x => Set.InjOn (fun i => (x i : ZMod p)) I) =
        Jcount k ((Box.filter fun x => Set.InjOn (fun i => (x i : ZMod p)) I).image (fun x => x ∘ e)) := by
      unfold Jcount
      refine (card_bij (fun p _ => (p.1 ∘ e.symm, p.2 ∘ e.symm)) ?_ ?_ ?_).symm
      · rintro ⟨a, b⟩ hp
        simp only [mem_filter, mem_product, mem_image] at hp ⊢
        obtain ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hxy⟩ := hp
        have hc : ∀ z : Fin s → ℤ, (z ∘ e) ∘ e.symm = z := fun z => by ext i; simp
        refine ⟨⟨by simpa [hc] using hx, by simpa [hc] using hy⟩, ?_⟩
        ext j; have h := congrFun hxy j
        simp only [momentVec, Function.comp_apply] at h ⊢
        rw [Equiv.sum_comp e (fun i => x i ^ (j.1 + 1)),
          Equiv.sum_comp e (fun i => y i ^ (j.1 + 1))] at h
        simpa only [Equiv.apply_symm_apply] using h
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨funext fun i => by simpa using congrFun h.1 (e i),
          funext fun i => by simpa using congrFun h.2 (e i)⟩
      · rintro ⟨x, y⟩ hp
        simp only [mem_filter, mem_product, mem_image] at hp ⊢
        refine ⟨(x ∘ e, y ∘ e), ⟨⟨⟨x, hp.1.1, rfl⟩, ⟨y, hp.1.2, rfl⟩⟩, ?_⟩, by ext i <;> simp⟩
        ext j; have h := congrFun hp.2 j
        simp only [momentVec, Function.comp_apply] at h ⊢
        rwa [Equiv.sum_comp e (fun i => x i ^ (j.1 + 1)),
          Equiv.sum_comp e (fun i => y i ^ (j.1 + 1))]
    rw [hperm]
    refine Jcount_mono k ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxB, hxinj⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨(fun i => x (e (Fin.castAdd s0 i)), fun i => x (e (Fin.natAdd k i))),
      mem_product.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hxB _, ?_⟩,
        Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hxB _⟩, ?_⟩
    · intro i₁ i₂ h
      have := hxinj (by rw [he_left]; exact (eI i₁).2) (by rw [he_left]; exact (eI i₂).2) h
      exact eI.injective (Subtype.ext (by rwa [he_left, he_left] at this))
    · ext j; refine Fin.addCases (fun i => by simp) (fun i => by simp) j
  have hIcc_biUnion : Icc (1 : ℤ) P = (univ : Finset (ZMod p)).biUnion A := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, A, mem_filter]
    exact ⟨fun hx => ⟨(x : ZMod p), hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  have hT0_holder : (Jcount k T0 : ℝ) ≤
      (p : ℝ) ^ (2 * s0 - 1) * ∑ a : ZMod p,
        (Jcount k (tupleProd U (Fintype.piFinset fun _ : Fin s0 => A a)) : ℝ) := by
    have h := Jcount_tupleProd_biUnion_le k k s0 hs0 U (univ : Finset (ZMod p)) A (by simpa using hA_disj)
    rw [← hIcc_biUnion, card_univ, ZMod.card] at h
    exact h
  have hT0_a : ∀ a : ZMod p,
      Jcount k (tupleProd U (Fintype.piFinset fun _ : Fin s0 => A a)) ≤
        P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J s0 k Q := fun a => by
    set shift : ℤ := (p : ℤ) - a.val
    set Ua := U.image (fun u i => u i + shift)
    set W := Fintype.piFinset fun _ : Fin s0 => Icc (1 : ℤ) Q
    have hsub_a : (tupleProd U (Fintype.piFinset fun _ : Fin s0 => A a)).image (fun x i => x i + shift) ⊆
        tupleProd Ua (W.image fun w i => (p : ℤ) * w i) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hx
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      have hvi : ∀ i, ∃ w ∈ Icc (1 : ℤ) Q, (p : ℤ) * w + ((a.val : ℤ) - p) = v i := fun i =>
        mem_image.mp (resClass_subset a (Fintype.mem_piFinset.mp hv i))
      choose w hw hweq using hvi
      refine mem_image.mpr ⟨(fun i => u i + shift, fun i => (p : ℤ) * w i),
        mem_product.mpr ⟨mem_image.mpr ⟨u, hu, rfl⟩, mem_image.mpr ⟨w, Fintype.mem_piFinset.mpr hw, rfl⟩⟩, ?_⟩
      ext j
      refine Fin.addCases (fun i => by simp) (fun i => by
        simp only [Fin.append_right, ← hweq i, shift]; ring) j
    have hJstep : Jcount k (tupleProd U (Fintype.piFinset fun _ : Fin s0 => A a)) ≤
        ((Ua ×ˢ Ua).filter fun q =>
          ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k q.1 j - momentVec k q.2 j)).card *
        J s0 k Q := by
      calc _ = Jcount k ((tupleProd U (Fintype.piFinset fun _ : Fin s0 => A a)).image (fun x i => x i + shift)) :=
              (Jcount_shift k _ shift).symm
        _ ≤ Jcount k (tupleProd Ua (W.image fun w i => (p : ℤ) * w i)) := Jcount_mono k hsub_a
        _ ≤ _ := Jcount_tupleProd_scale_le p hp_pos Ua W
    have hUa_sub : Ua ⊆ (Fintype.piFinset fun _ : Fin k => Icc (1 + shift) ((1 + shift) + P - 1)).filter
        fun u => Function.Injective (fun i => (u i : ZMod p)) := by
      intro u' hu'
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
      obtain ⟨huB, huinj⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp huB i)
        exact mem_Icc.mpr ⟨by linarith, by linarith⟩
      · intro i₁ i₂ h
        have h' : (u i₁ : ZMod p) + (shift : ZMod p) = (u i₂ : ZMod p) + (shift : ZMod p) := by simpa using h
        exact huinj (add_right_cancel h')
    have hUa_card : Ua.card ≤ P ^ k :=
      card_image_le.trans ((card_le_card (filter_subset _ _)).trans (by simp [Fintype.card_piFinset]))
    have hcong_card : ((Ua ×ˢ Ua).filter fun q =>
        ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k q.1 j - momentVec k q.2 j)).card ≤
        P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := by
      have hfib : ∀ u₂ ∈ Ua,
          (Ua.filter fun u₁ => ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k u₁ j - momentVec k u₂ j)).card ≤
            k.factorial * p ^ (k * (k - 1) / 2) := fun u₂ _ =>
        (card_le_card fun u₁ hu₁ => by
          obtain ⟨hu₁a, hd⟩ := mem_filter.mp hu₁
          obtain ⟨hB, hinj⟩ := mem_filter.mp (hUa_sub hu₁a)
          exact mem_filter.mpr ⟨hB, hinj, hd⟩).trans
          (card_hensel_Icc_le (by omega) hkp (1 + shift) P hP (momentVec k u₂))
      have hcard_eq : ((Ua ×ˢ Ua).filter fun q =>
          ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k q.1 j - momentVec k q.2 j)).card =
          ∑ u₂ ∈ Ua, (Ua.filter fun u₁ =>
            ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣ (momentVec k u₁ j - momentVec k u₂ j)).card := by
        rw [card_filter, sum_product_right]
        exact sum_congr rfl fun u₂ _ => by rw [card_filter]
      rw [hcard_eq]
      calc _ ≤ ∑ _u₂ ∈ Ua, (k.factorial * p ^ (k * (k - 1) / 2)) := sum_le_sum hfib
        _ = Ua.card * (k.factorial * p ^ (k * (k - 1) / 2)) := by rw [sum_const, smul_eq_mul]
        _ ≤ P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := Nat.mul_le_mul_right _ hUa_card
    exact hJstep.trans (Nat.mul_le_mul_right _ hcong_card)
  have hℐ_card : (ℐ.card : ℝ) ≤ (s : ℝ) ^ k := by
    have h1 : ℐ.card = s.choose k := by rw [card_powersetCard, card_univ, Fintype.card_fin]
    rw [h1]; exact_mod_cast Nat.choose_le_pow s k
  have hS1_1 : (Jcount k S₁ : ℝ) ≤ (s : ℝ) ^ (2 * k) * (Jcount k T0 : ℝ) := by
    have h1 : (Jcount k S₁ : ℝ) ≤ (ℐ.card : ℝ) * ∑ I ∈ ℐ,
        (Jcount k (Box.filter fun x => Set.InjOn (fun i => (x i : ZMod p)) I) : ℝ) := by
      exact_mod_cast (Jcount_mono k hS1_cov).trans (Jcount_biUnion_le k ℐ _)
    calc (Jcount k S₁ : ℝ)
        ≤ (ℐ.card : ℝ) * ∑ _I ∈ ℐ, (Jcount k T0 : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun I hI => by exact_mod_cast hS1_I I hI) (Nat.cast_nonneg _))
      _ = ((ℐ.card : ℝ) ^ 2) * (Jcount k T0 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ((s : ℝ) ^ k) ^ 2 * (Jcount k T0 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hℐ_card 2) (Nat.cast_nonneg _)
      _ = (s : ℝ) ^ (2 * k) * (Jcount k T0 : ℝ) := by rw [← pow_mul, mul_comm k 2]
  have hT0_bound : (Jcount k T0 : ℝ) ≤
      (p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) * (P : ℝ) ^ k * (k.factorial : ℝ) * (J s0 k Q : ℝ) := by
    have hsum : ∑ a : ZMod p, (Jcount k (tupleProd U (Fintype.piFinset fun _ : Fin s0 => A a)) : ℝ) ≤
        (p : ℝ) * ((P : ℝ) ^ k * ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2)) * (J s0 k Q : ℝ)) := by
      calc _ ≤ ∑ _a : ZMod p, ((P : ℝ) ^ k * ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2)) * (J s0 k Q : ℝ)) :=
            sum_le_sum fun a _ => by exact_mod_cast hT0_a a
        _ = (p : ℝ) * _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hpow : (p : ℝ) ^ (2 * s0 - 1) * (p : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) =
        (p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * s0), ← pow_add]
    calc (Jcount k T0 : ℝ)
        ≤ (p : ℝ) ^ (2 * s0 - 1) * ((p : ℝ) * ((P : ℝ) ^ k * ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2)) * (J s0 k Q : ℝ))) :=
          hT0_holder.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = ((p : ℝ) ^ (2 * s0 - 1) * (p : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2)) *
            (P : ℝ) ^ k * (k.factorial : ℝ) * (J s0 k Q : ℝ) := by ring
      _ = _ := by rw [hpow]
  calc (Jcount k S₁ : ℝ)
      ≤ (s : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) * (P : ℝ) ^ k * (k.factorial : ℝ) * (J s0 k Q : ℝ)) :=
        hS1_1.trans (mul_le_mul_of_nonneg_left hT0_bound (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **Vinogradov's Mean Value Theorem (Karatsuba's p-adic bound)**. -/
theorem J_le_vmvt (k : ℕ) (hk : 2 ≤ k) : ∀ (r P : ℕ), 1 ≤ P →
    (J (k ^ 2 + k * r) k P : ℝ) ≤
      vmvtConst k r * (P : ℝ) ^ ((2 * ((k ^ 2 + k * r : ℕ) : ℝ)) - ((k * (k + 1) : ℕ) / 2 : ℝ) + delta k r) := by
  intro r
  induction r with
  | zero =>
    intro P hP
    have hexp : (2 * ((k ^ 2 + k * 0 : ℕ) : ℝ)) - ((k * (k + 1) : ℕ) / 2 : ℝ) + delta k 0 =
        ((2 * (k ^ 2 + k * 0) : ℕ) : ℝ) := by
      simp [delta]
    rw [hexp, Real.rpow_natCast]
    have h1 : (J (k ^ 2 + k * 0) k P : ℝ) ≤ (P : ℝ) ^ (2 * (k ^ 2 + k * 0)) := by
      exact_mod_cast J_le_pow (k ^ 2 + k * 0) k P
    have hC : 1 ≤ vmvtConst k 0 := by
      have h1 : (1 : ℝ) ≤ 16 * (k : ℝ) ^ 2 := by
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      exact (one_le_pow₀ h1).trans (vmvtConst_ge_base hk)
    exact h1.trans (le_mul_of_one_le_left (by positivity) hC)
  | succ r ihr =>
    set s0 := k ^ 2 + k * r with hs0_def
    set s := k ^ 2 + k * (r + 1) with hs_def
    have hs_eq : s = k + s0 := by simp only [s, s0]; ring
    set Δ := delta k (r + 1)
    set Δ0 := delta k r
    set tri : ℝ := ((k * (k + 1) : ℕ) / 2 : ℝ)
    have hΔ_rec : Δ = Δ0 * (1 - (1 : ℝ) / k) := by simp only [Δ, Δ0, delta, pow_succ]; ring
    have hΔ0_nn : 0 ≤ Δ0 := delta_nonneg hk
    have hΔ_nn : 0 ≤ Δ := delta_nonneg hk
    have hΔ0_le : Δ0 ≤ tri := delta_le_tri hk
    have hΔ_le : Δ ≤ tri := delta_le_tri hk
    have htri_le : tri ≤ k ^ 2 := by
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have htri_eq : tri = (k : ℝ) * ((k : ℝ) + 1) / 2 := by simp only [tri]; push_cast; rfl
      rw [htri_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hC0_nn : 0 ≤ vmvtConst k r :=
      (by positivity : (0 : ℝ) ≤ (16 * (k : ℝ) ^ 2) ^ (k ^ 3)).trans (vmvtConst_ge_base hk)
    have hC1_nn : 0 ≤ vmvtConst k (r + 1) :=
      (by positivity : (0 : ℝ) ≤ (16 * (k : ℝ) ^ 2) ^ (k ^ 3)).trans (vmvtConst_ge_base hk)
    intro P
    induction P using Nat.strong_induction_on with
    | h P ihP =>
      intro hP1
      have hPpos : (0 : ℝ) < P := by exact_mod_cast hP1
      have hPge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP1
      set P0 : ℕ := (16 * k ^ 2) ^ k
      by_cases hsmall : P ≤ P0
      · have hJ : (J s k P : ℝ) ≤ (P : ℝ) ^ (2 * s) := by exact_mod_cast J_le_pow s k P
        have hsplit : (P : ℝ) ^ (2 * s) = (P : ℝ) ^ (tri - Δ) * (P : ℝ) ^ ((2 * (s : ℝ)) - tri + Δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hPpos]; congr 1; push_cast; ring
        have hPtri : (P : ℝ) ^ (tri - Δ) ≤ (16 * (k : ℝ) ^ 2) ^ (k ^ 3) := by
          calc (P : ℝ) ^ (tri - Δ) ≤ (P : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hPge1 (by push_cast; linarith)
            _ ≤ (P0 : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) :=
                Real.rpow_le_rpow hPpos.le (by exact_mod_cast hsmall) (by positivity)
            _ = (16 * (k : ℝ) ^ 2) ^ (k ^ 3) := by
                rw [Real.rpow_natCast]; simp only [P0]; push_cast
                rw [← pow_mul, show k * k ^ 2 = k ^ 3 by ring]
        rw [hsplit] at hJ
        exact hJ.trans (mul_le_mul_of_nonneg_right (hPtri.trans (vmvtConst_ge_base hk))
          (Real.rpow_nonneg hPpos.le _))
      · push_neg at hsmall
        set m : ℕ := ⌈(P : ℝ) ^ (1 / (k : ℝ))⌉₊
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hP_gt : (16 * (k : ℝ) ^ 2) < (P : ℝ) ^ (1 / (k : ℝ)) := by
          have h1 : ((16 * (k : ℝ) ^ 2) ^ (k : ℝ)) < (P : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast hsmall
          calc (16 * (k : ℝ) ^ 2) = ((16 * (k : ℝ) ^ 2) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hkpos.ne', Real.rpow_one]
            _ < (P : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_lt_rpow (by positivity) h1 (by positivity)
        have hm_ge : 16 * k ^ 2 ≤ m := by exact_mod_cast hP_gt.le.trans (Nat.le_ceil _)
        obtain ⟨p, hp_prime, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by nlinarith)
        haveI : Fact p.Prime := ⟨hp_prime⟩
        have hp_gt16 : 16 * k ^ 2 < p := lt_of_le_of_lt hm_ge hm_lt_p
        have hkp : k < p := by nlinarith
        have hp_pos : 0 < p := hp_prime.pos
        have hp_rpos : (0 : ℝ) < p := by exact_mod_cast hp_pos
        have hP_le_pk : P ≤ p ^ k := by
          have h1 : (P : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm_lt_p)
          have h2 : (P : ℝ) < (p : ℝ) ^ k := by
            calc (P : ℝ) = ((P : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
                  rw [← Real.rpow_mul hPpos.le, one_div_mul_cancel hkpos.ne', Real.rpow_one]
              _ < (p : ℝ) ^ (k : ℝ) := Real.rpow_lt_rpow (by positivity) h1 hkpos
              _ = (p : ℝ) ^ k := Real.rpow_natCast _ _
          exact_mod_cast h2.le
        have hp_le_3P : (p : ℝ) ≤ 3 * (P : ℝ) ^ (1 / (k : ℝ)) := by
          have hm_le : (m : ℝ) < (P : ℝ) ^ (1 / (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
          have hp2 : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp_le_2m
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
          have hP2 : (2 : ℝ) ≤ (P : ℝ) ^ (1 / (k : ℝ)) := by nlinarith
          linarith
        set Q : ℕ := P / p + 1
        have hQ1 : 1 ≤ Q := Nat.succ_pos _
        have hQ_lt_P : Q < P := by
          have hp4 : 4 ≤ p := by nlinarith
          have hP16 : 16 ≤ P := by
            have : 16 ≤ P0 := (by nlinarith : 16 ≤ 16 * k ^ 2).trans
              (by simpa using Nat.pow_le_pow_right (by positivity : 0 < 16 * k ^ 2) (by omega : 1 ≤ k))
            omega
          have hdiv_lt : P / p + 1 < P := by
            have : P / p ≤ P / 4 := Nat.div_le_div_left hp4 (by norm_num)
            omega
          exact hdiv_lt
        have hQ_le : (Q : ℝ) ≤ 2 * (P : ℝ) / p := by
          have hPdiv : (1 : ℝ) ≤ (P : ℝ) / p := by
            rw [one_le_div hp_rpos]
            have h2 : (P : ℝ) ^ (1 / (k : ℝ)) * (P : ℝ) ^ (1 - 1 / (k : ℝ)) = (P : ℝ) := by
              rw [← Real.rpow_add hPpos]; simp
            have h3 : (3 : ℝ) ≤ (P : ℝ) ^ (1 - 1 / (k : ℝ)) := by
              have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
                have : (1 : ℝ) / k ≤ 1 / 2 := by rw [div_le_div_iff₀ hkpos (by norm_num)]; linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
                linarith
              have hP9 : (9 : ℝ) ≤ P := by
                have : 9 ≤ P0 := (by nlinarith : 9 ≤ 16 * k ^ 2).trans
                  (by simpa using Nat.pow_le_pow_right (by positivity : 0 < 16 * k ^ 2) (by omega : 1 ≤ k))
                exact_mod_cast (by omega : 9 ≤ P)
              calc (3 : ℝ) = (9 : ℝ) ^ (1 / 2 : ℝ) := by
                    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                _ ≤ (P : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hP9 (by norm_num)
                _ ≤ (P : ℝ) ^ (1 - 1 / (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hPge1 hhalf
            nlinarith [Real.rpow_pos_of_pos hPpos (1 / (k : ℝ))]
          have hdiv : ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / p := Nat.cast_div_le
          have hQeq : (Q : ℝ) = ((P / p : ℕ) : ℝ) + 1 := by simp [Q]
          rw [hQeq, mul_div_assoc]; linarith
        -- Split `{1..P}^s = S₁ ∪ S₂`.
        set Box := Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P
        set S₁ := Box.filter fun x => k ≤ (univ.image fun i => (x i : ZMod p)).card
        set S₂ := Box.filter fun x => (univ.image fun i => (x i : ZMod p)).card < k
        have hBox_eq : Box = S₁ ∪ S₂ := by
          ext x; simp only [S₁, S₂, mem_union, mem_filter]
          exact ⟨fun hx => by by_cases h : k ≤ (univ.image fun i => (x i : ZMod p)).card; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩,
            fun h => h.elim (·.1) (·.1)⟩
        have hsplit : (J s k P : ℝ) ≤ 2 * (Jcount k S₁ : ℝ) + 2 * (Jcount k S₂ : ℝ) := by
          have h := Jcount_union_le k S₁ S₂
          rw [← hBox_eq] at h
          have : (J s k P : ℝ) ≤ (2 * (Jcount k S₁ + Jcount k S₂) : ℕ) := by exact_mod_cast h
          push_cast at this; linarith
        set E : ℝ := (2 * (s : ℝ)) - tri + Δ
        -- Bound 2 * Jcount k S₂ ≤ (1/2) * vmvtConst k (r+1) * P^E
        have hS2 : 2 * (Jcount k S₂ : ℝ) ≤ (1 / 2) * vmvtConst k (r + 1) * (P : ℝ) ^ E := by
          have hdeg := Jcount_degenerate_le (p := p) (k := k) (s := s) (P := P) hk (by nlinarith) hkp
          have hIHQ := ihP Q hQ_lt_P hQ1
          have hE_ge : (s : ℝ) + (2 * (k - 1) : ℕ) ≤ E := by
            have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
            have hs_ge : (k : ℝ) ^ 2 + k ≤ s := by
              have : k ^ 2 + k ≤ s := by rw [hs_def]; nlinarith
              exact_mod_cast this
            have h2k : ((2 * (k - 1) : ℕ) : ℝ) = 2 * k - 2 := by
              rw [show 2 * (k - 1) = 2 * k - 2 by omega, Nat.cast_sub (by omega)]; push_cast; rfl
            have htri_eq : tri = (k : ℝ) * (k + 1) / 2 := by simp only [tri]; push_cast; rfl
            nlinarith only [hk', hs_ge, h2k, htri_eq, hΔ_nn]
          have hE_le_2s : E ≤ 2 * (s : ℝ) := by linarith only [hΔ_le]
          have hE_nn : 0 ≤ E := le_trans (by positivity : (0 : ℝ) ≤ (s : ℝ) + ((2 * (k - 1) : ℕ) : ℝ)) hE_ge
          have hQ_rpow : (Q : ℝ) ^ E ≤ (2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by
            have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
            have h2E : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (2 * s) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hE_le_2s)
            calc (Q : ℝ) ^ E ≤ (2 * (P : ℝ) / p) ^ E :=
                  Real.rpow_le_rpow hQpos.le hQ_le hE_nn
              _ = (2 : ℝ) ^ E * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by
                  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) hPpos.le, Real.inv_rpow hp_rpos.le, ← Real.rpow_neg hp_rpos.le]
              _ ≤ (2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E * (p : ℝ) ^ (-E) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h2E (Real.rpow_nonneg hPpos.le _))
                    (Real.rpow_nonneg hp_rpos.le _)
          have hfac : 2 * (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) * (p : ℝ) ^ (-E) ≤ 1 / 2 := by
            have hp_comb : (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-E) ≤ ((p : ℝ) ^ s)⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hp_rpos, ← Real.rpow_natCast, ← Real.rpow_neg hp_rpos.le]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by linarith only [hE_ge])
            have h4 : 4 * ((2 * (k : ℝ)) ^ (2 * s)) ≤ (p : ℝ) ^ s := by
              have h16 : (16 * (k : ℝ) ^ 2) ≤ (p : ℝ) := by exact_mod_cast hp_gt16.le
              have hs1 : 1 ≤ s := by rw [hs_def]; nlinarith
              have h4s : (4 : ℝ) ≤ 4 ^ s := le_self_pow₀ (by norm_num) (by omega)
              calc 4 * ((2 * (k : ℝ)) ^ (2 * s)) = 4 * (4 * (k : ℝ) ^ 2) ^ s := by rw [pow_mul, mul_pow]; norm_num
                _ ≤ 4 ^ s * (4 * (k : ℝ) ^ 2) ^ s :=
                    mul_le_mul_of_nonneg_right h4s (pow_nonneg (by positivity) s)
                _ = (16 * (k : ℝ) ^ 2) ^ s := by rw [← mul_pow]; ring_nf
                _ ≤ (p : ℝ) ^ s := pow_le_pow_left₀ (by positivity) h16 s
            have h2k_nn : 0 ≤ 2 * ((2 * (k : ℝ)) ^ (2 * s)) := by positivity
            calc 2 * (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) * (p : ℝ) ^ (-E)
                = 2 * ((2 * (k : ℝ)) ^ (2 * s)) * ((p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-E)) := by rw [mul_pow]; ring
              _ ≤ 2 * ((2 * (k : ℝ)) ^ (2 * s)) * ((p : ℝ) ^ s)⁻¹ :=
                  mul_le_mul_of_nonneg_left hp_comb h2k_nn
              _ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ (pow_pos hp_rpos s)]; linarith only [h4]
          have hstep1 : (Jcount k S₂ : ℝ) ≤ (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) *
              (vmvtConst k (r + 1) * ((2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E * (p : ℝ) ^ (-E))) :=
            hdeg.trans (mul_le_mul_of_nonneg_left (hIHQ.trans (mul_le_mul_of_nonneg_left hQ_rpow hC1_nn))
              (mul_nonneg (pow_nonneg hp_rpos.le _) (pow_nonneg (Nat.cast_nonneg k) _)))
          have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 2)
          have hrw : 2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) *
              (vmvtConst k (r + 1) * ((2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E * (p : ℝ) ^ (-E)))) =
              (2 * (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) * (p : ℝ) ^ (-E)) *
              (vmvtConst k (r + 1) * (P : ℝ) ^ E) := by ring
          rw [hrw] at hstep2
          exact hstep2.trans ((mul_le_mul_of_nonneg_right hfac (mul_nonneg hC1_nn (Real.rpow_nonneg hPpos.le _))).trans_eq (by ring))
        -- Bound 2 * Jcount k S₁ ≤ (1/2) * vmvtConst k (r+1) * P^E
        have hS1 : 2 * (Jcount k S₁ : ℝ) ≤ (1 / 2) * vmvtConst k (r + 1) * (P : ℝ) ^ E := by
          have hreg : (Jcount k S₁ : ℝ) ≤ (s : ℝ) ^ (2 * k) * (p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) *
              (P : ℝ) ^ k * (k.factorial : ℝ) * (J s0 k Q : ℝ) := by
            have hs0_1 : 1 ≤ s0 := by rw [hs0_def]; nlinarith
            have h := Jcount_regular_le (p := p) (k := k) (s0 := s0) (P := P) hk hs0_1 hkp hP_le_pk
            rw [← hs_eq] at h; exact h
          have hIHr := ihr Q hQ1
          set E0 : ℝ := (2 * (s0 : ℝ)) - tri + Δ0
          have hE0_nn : 0 ≤ E0 := by
            have : (k : ℝ) ^ 2 ≤ s0 := by
              have : k ^ 2 ≤ s0 := by rw [hs0_def]; omega
              exact_mod_cast this
            linarith only [this, htri_le, hΔ0_nn]
          have hE0_le : E0 ≤ 2 * (s : ℝ) := by
            have : (s0 : ℝ) ≤ s := by exact_mod_cast (by omega : s0 ≤ s)
            linarith only [this, hΔ0_le]
          have hQ_rpow0 : (Q : ℝ) ^ E0 ≤ (2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E0 * (p : ℝ) ^ (-E0) := by
            have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
            have h2E0 : (2 : ℝ) ^ E0 ≤ (2 : ℝ) ^ (2 * s) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hE0_le)
            calc (Q : ℝ) ^ E0 ≤ (2 * (P : ℝ) / p) ^ E0 := Real.rpow_le_rpow hQpos.le hQ_le hE0_nn
              _ = (2 : ℝ) ^ E0 * (P : ℝ) ^ E0 * (p : ℝ) ^ (-E0) := by
                  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) hPpos.le, Real.inv_rpow hp_rpos.le, ← Real.rpow_neg hp_rpos.le]
              _ ≤ (2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E0 * (p : ℝ) ^ (-E0) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h2E0 (Real.rpow_nonneg hPpos.le _))
                    (Real.rpow_nonneg hp_rpos.le _)
          have hp_exp_eq : ((2 * s0 + k * (k - 1) / 2 : ℕ) : ℝ) + (-E0) = (k : ℝ) ^ 2 - Δ0 := by
            have h1 : (k * (k - 1) / 2 : ℕ) * 2 = k * (k - 1) := by
              have heven : Even (k * (k - 1)) := by
                rcases k with _ | k'
                · exact ⟨0, rfl⟩
                · simpa [Nat.mul_comm] using Nat.even_mul_succ_self k'
              obtain ⟨q, hq⟩ := heven; omega
            have h1r : ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k : ℝ) * ((k : ℝ) - 1)) / 2 := by
              have h' : ((k * (k - 1) / 2 : ℕ) : ℝ) * 2 = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
              rw [Nat.cast_sub (by omega : 1 ≤ k)] at h'; push_cast at h'; linarith only [h']
            have htri_r : tri = (k : ℝ) * ((k : ℝ) + 1) / 2 := by simp only [tri]; push_cast; rfl
            push_cast [E0]; rw [h1r, htri_r]; ring
          have hp_pow_le : (p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) * (p : ℝ) ^ (-E0) ≤
              (3 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - Δ0 / k) := by
            have hk2_nn : 0 ≤ (k : ℝ) ^ 2 - Δ0 := by linarith only [htri_le, hΔ0_le]
            have h3 : (3 : ℝ) ^ ((k : ℝ) ^ 2 - Δ0) ≤ (3 : ℝ) ^ (k ^ 2) := by
              rw [← Real.rpow_natCast (3 : ℝ) (k ^ 2)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hΔ0_nn])
            have hP_exp : ((P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - Δ0) = (P : ℝ) ^ ((k : ℝ) - Δ0 / k) := by
              rw [← Real.rpow_mul hPpos.le]; congr 1; field_simp
            calc (p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) * (p : ℝ) ^ (-E0)
                = (p : ℝ) ^ ((k : ℝ) ^ 2 - Δ0) := by rw [← Real.rpow_natCast, ← Real.rpow_add hp_rpos, hp_exp_eq]
              _ ≤ (3 * (P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - Δ0) := Real.rpow_le_rpow hp_rpos.le hp_le_3P hk2_nn
              _ = (3 : ℝ) ^ ((k : ℝ) ^ 2 - Δ0) * ((P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - Δ0) :=
                    Real.mul_rpow (by positivity) (by positivity)
              _ ≤ (3 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - Δ0 / k) := by
                    rw [hP_exp]; exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hPpos.le _)
          have hP_comb : (P : ℝ) ^ k * (P : ℝ) ^ E0 * (P : ℝ) ^ ((k : ℝ) - Δ0 / k) = (P : ℝ) ^ E := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hPpos, ← Real.rpow_add hPpos]
            congr 1
            have hs_r : (s : ℝ) = (k : ℝ) + (s0 : ℝ) := by exact_mod_cast hs_eq
            simp only [E, E0]; rw [hs_r, hΔ_rec]; ring
          have hstep_le : 2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s) * (3 : ℝ) ^ (k ^ 2) ≤
              (1 / 2) * stepConst k r := by
            unfold stepConst
            have h2_le : (2 : ℝ) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s + k ^ 2) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
            change 2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s) * (3 : ℝ) ^ (k ^ 2) ≤
              (1 / 2) * (4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s + k ^ 2) * (3 : ℝ) ^ (k ^ 2))
            rw [show (1 / 2 : ℝ) * (4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s + k ^ 2) * (3 : ℝ) ^ (k ^ 2)) =
                2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s + k ^ 2) * (3 : ℝ) ^ (k ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2_le (by positivity)) (by positivity)
          have h1step : (Jcount k S₁ : ℝ) ≤ (s : ℝ) ^ (2 * k) * (p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) *
              (P : ℝ) ^ k * (k.factorial : ℝ) * (vmvtConst k r * ((2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E0 * (p : ℝ) ^ (-E0))) :=
            hreg.trans (mul_le_mul_of_nonneg_left (hIHr.trans (mul_le_mul_of_nonneg_left hQ_rpow0 hC0_nn)) (by positivity))
          have h2step : 2 * (Jcount k S₁ : ℝ) ≤
              (2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s)) *
              ((p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) * (p : ℝ) ^ (-E0)) *
              ((P : ℝ) ^ k * (P : ℝ) ^ E0) * vmvtConst k r :=
            (mul_le_mul_of_nonneg_left h1step (by norm_num)).trans_eq (by ring)
          have h3step : (2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s)) *
              ((p : ℝ) ^ (2 * s0 + k * (k - 1) / 2) * (p : ℝ) ^ (-E0)) *
              ((P : ℝ) ^ k * (P : ℝ) ^ E0) * vmvtConst k r ≤
              (2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s) * (3 : ℝ) ^ (k ^ 2)) *
              vmvtConst k r * ((P : ℝ) ^ k * (P : ℝ) ^ E0 * (P : ℝ) ^ ((k : ℝ) - Δ0 / k)) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp_pow_le (by positivity : 0 ≤ 2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s)))
                (mul_nonneg (pow_nonneg hPpos.le k) (Real.rpow_nonneg hPpos.le E0)))
              hC0_nn
            exact this.trans_eq (by ring)
          have h4step : (2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * s) * (3 : ℝ) ^ (k ^ 2)) *
              vmvtConst k r * (P : ℝ) ^ E ≤ (1 / 2) * vmvtConst k (r + 1) * (P : ℝ) ^ E := by
            rw [vmvtConst_succ]
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep_le hC0_nn) (Real.rpow_nonneg hPpos.le E)
            exact this.trans_eq (by ring)
          rw [hP_comb] at h3step
          exact (h2step.trans h3step).trans h4step
        exact hsplit.trans (add_le_add hS1 hS2 |>.trans_eq (by ring))

/-- Explicit exponential upper bound on `vmvtConst k r`. -/
lemma vmvtConst_le_exp {k r : ℕ} (hk : 2 ≤ k) :
    vmvtConst k r ≤ Real.exp (20 * ((r : ℝ) + 1) * ((k : ℝ) ^ 2 * ((r : ℝ) + 1) + (k : ℝ) ^ 3 * Real.log k)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlogk : 1 / 2 ≤ Real.log k :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hk2)
  have hbase : (16 * (k : ℝ) ^ 2) ^ (k ^ 3) ≤ Real.exp (6 * (k : ℝ) ^ 3 * Real.log k) := by
    have h16 : (16 * (k : ℝ) ^ 2) ≤ (k : ℝ) ^ 6 := by
      calc 16 * (k : ℝ) ^ 2 = 2 ^ 4 * (k : ℝ) ^ 2 := by norm_num
        _ ≤ (k : ℝ) ^ 4 * (k : ℝ) ^ 2 := by gcongr
        _ = (k : ℝ) ^ 6 := by ring
    calc (16 * (k : ℝ) ^ 2) ^ (k ^ 3)
        ≤ ((k : ℝ) ^ 6) ^ (k ^ 3) := pow_le_pow_left₀ (by positivity) h16 _
      _ = (k : ℝ) ^ (6 * k ^ 3) := by rw [← pow_mul]
      _ = Real.exp ((6 * (k : ℝ) ^ 3) * Real.log k) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; push_cast; ring
  have hstep : ∀ t ∈ range r, stepConst k t ≤
      Real.exp (14 * ((k : ℝ) ^ 2 * ((r : ℝ) + 1) + (k : ℝ) ^ 3 * Real.log k)) := fun t ht => by
    have htr : ((t + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ht)
    set st : ℕ := k ^ 2 + k * (t + 1)
    have hst_le : (st : ℝ) ≤ (k : ℝ) ^ 2 + k * r := by
      simp only [st]; push_cast at htr ⊢; nlinarith
    have hst_pos : (0 : ℝ) < st := by simp only [st]; positivity
    have hst_bound : (st : ℝ) ≤ (k : ℝ) ^ 2 * ((r : ℝ) + 1) := by
      have : (k : ℝ) * r ≤ (k : ℝ) ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr_nn
      linarith
    have hlog_st : Real.log st ≤ 2 * Real.log k + Real.log ((r : ℝ) + 1) := by
      calc Real.log st ≤ Real.log ((k : ℝ) ^ 2 * ((r : ℝ) + 1)) := Real.log_le_log hst_pos hst_bound
        _ = 2 * Real.log k + Real.log ((r : ℝ) + 1) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have hlog_r : Real.log ((r : ℝ) + 1) ≤ (r : ℝ) + 1 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3e : (3 : ℝ) ≤ Real.exp 2 := by linarith [h4]
    have h1 : (st : ℝ) ^ (2 * k) ≤ Real.exp (2 * k * (2 * Real.log k + ((r : ℝ) + 1))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hst_pos]
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
    have h2 : (k.factorial : ℝ) ≤ Real.exp ((k : ℝ) * Real.log k) :=
      hfac.trans (by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; ring_nf; rfl)
    have h3 : (2 : ℝ) ^ (2 * st + k ^ 2) ≤ Real.exp (2 * (st : ℝ) + (k : ℝ) ^ 2) :=
      (pow_le_pow_left₀ (by norm_num) h2e _).trans_eq (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)
    have h5 : (3 : ℝ) ^ (k ^ 2) ≤ Real.exp (2 * (k : ℝ) ^ 2) :=
      (pow_le_pow_left₀ (by norm_num) h3e _).trans_eq (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)
    unfold stepConst
    change 4 * (st : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * st + k ^ 2) * (3 : ℝ) ^ (k ^ 2) ≤ _
    calc 4 * (st : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (2 : ℝ) ^ (2 * st + k ^ 2) * (3 : ℝ) ^ (k ^ 2)
        ≤ Real.exp 2 * Real.exp (2 * k * (2 * Real.log k + ((r : ℝ) + 1))) *
            Real.exp ((k : ℝ) * Real.log k) * Real.exp (2 * (st : ℝ) + (k : ℝ) ^ 2) *
            Real.exp (2 * (k : ℝ) ^ 2) := by gcongr
      _ = Real.exp (2 + 2 * k * (2 * Real.log k + ((r : ℝ) + 1)) + (k : ℝ) * Real.log k +
            (2 * (st : ℝ) + (k : ℝ) ^ 2) + 2 * (k : ℝ) ^ 2) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (14 * ((k : ℝ) ^ 2 * ((r : ℝ) + 1) + (k : ℝ) ^ 3 * Real.log k)) := by
          refine Real.exp_le_exp.mpr ?_
          have hk_sq_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * ((r : ℝ) + 1) := by nlinarith
          have hk_r_le : (k : ℝ) * ((r : ℝ) + 1) ≤ (k : ℝ) ^ 2 * ((r : ℝ) + 1) := by nlinarith
          have hk_log_le : (k : ℝ) * Real.log k ≤ (k : ℝ) ^ 3 * Real.log k :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
          nlinarith
  unfold vmvtConst
  have hprod_nn : 0 ≤ ∏ t ∈ range r, stepConst k t :=
    Finset.prod_nonneg fun t _ => (by norm_num : (0 : ℝ) ≤ 1).trans (stepConst_ge_one hk)
  have hprod_le : ∏ t ∈ range r, stepConst k t ≤
      ∏ _t ∈ range r, Real.exp (14 * ((k : ℝ) ^ 2 * ((r : ℝ) + 1) + (k : ℝ) ^ 3 * Real.log k)) :=
    Finset.prod_le_prod₀ (fun t _ => (by norm_num : (0 : ℝ) ≤ 1).trans (stepConst_ge_one hk))
      fun t ht => hstep t ht
  calc ((16 * (k : ℝ) ^ 2) ^ (k ^ 3)) * ∏ t ∈ range r, stepConst k t
      ≤ Real.exp (6 * (k : ℝ) ^ 3 * Real.log k) *
          ∏ _t ∈ range r, Real.exp (14 * ((k : ℝ) ^ 2 * ((r : ℝ) + 1) + (k : ℝ) ^ 3 * Real.log k)) :=
        mul_le_mul hbase hprod_le hprod_nn (by positivity)
    _ = Real.exp (6 * (k : ℝ) ^ 3 * Real.log k +
          (r : ℝ) * (14 * ((k : ℝ) ^ 2 * ((r : ℝ) + 1) + (k : ℝ) ^ 3 * Real.log k))) := by
        rw [prod_const, card_range, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (20 * ((r : ℝ) + 1) * ((k : ℝ) ^ 2 * ((r : ℝ) + 1) + (k : ℝ) ^ 3 * Real.log k)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos_term : 0 ≤ (k : ℝ) ^ 2 * ((r : ℝ) + 1) + (k : ℝ) ^ 3 * Real.log k := by positivity
        nlinarith

/-- Discrete Fourier identity for `J s k P`: for any `M > 2 * s * P^k`,
`(M^k : ℝ) * J s k P = ∑ c : Fin k → Fin M, ‖∑ x ∈ Icc 1 P, eM M (∑ j, c j * x^(j+1))‖^(2s)`. -/
theorem fourier_J_eq (s k P M : ℕ) (hM : 2 * s * P ^ k < M) :
    (M ^ k : ℝ) * (J s k P : ℝ) =
      ∑ c : Fin k → Fin M,
        ‖∑ x ∈ Icc (1 : ℤ) P, eM M (∑ j : Fin k, ((c j).1 : ℤ) * x ^ (j.1 + 1))‖ ^ (2 * s) := by
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hM
  have hbound : ∀ x ∈ (Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P),
      ∀ y ∈ (Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P),
      ∀ j : Fin k, |momentVec k x j - momentVec k y j| < M := by
    intro x hx y hy j
    have hmom : ∀ z ∈ (Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P),
        0 ≤ momentVec k z j ∧ momentVec k z j ≤ (s : ℤ) * (P : ℤ) ^ k := fun z hz => by
      have hzi : ∀ i : Fin s, 1 ≤ z i ∧ z i ≤ (P : ℤ) := fun i => mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
      refine ⟨sum_nonneg fun i _ => pow_nonneg (by linarith [(hzi i).1]) _, ?_⟩
      calc ∑ i : Fin s, z i ^ (j.1 + 1)
          ≤ ∑ _i : Fin s, (P : ℤ) ^ k := sum_le_sum fun i _ => by
            have hP1 : (1 : ℤ) ≤ P := by linarith [(hzi i).1, (hzi i).2]
            exact (pow_le_pow_left₀ (by linarith [(hzi i).1]) (hzi i).2 _).trans
              (pow_le_pow_right₀ hP1 j.2)
        _ = (s : ℤ) * (P : ℤ) ^ k := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := hmom x hx
    have h2 := hmom y hy
    have hM' : (2 * s * P ^ k : ℤ) < M := by exact_mod_cast hM
    rw [abs_lt]; constructor <;> linarith
  have h := Jcount_eq_fourier k M hMpos (Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P) hbound
  rw [show J s k P = Jcount k (Fintype.piFinset fun _ : Fin s => Icc (1 : ℤ) P) from rfl, h]
  refine sum_congr rfl fun c _ => ?_
  rw [expSum_piFinset, norm_pow, ← pow_mul, mul_comm s 2]

end Erdos408.Analytic.VMVT
