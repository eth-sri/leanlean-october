module

public import PottsDiscontinuity.Bethe.AsymptoticQuadrature
public import PottsDiscontinuity.Bethe.Prop21Regularity
public import PottsDiscontinuity.Bethe.Prop21Tau

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology BigOperators UniformConvergence BoundedContinuousFunction

namespace PottsDiscontinuity.Bethe

-- Section 1: Aligned roots, block splits, and offset regularity

noncomputable def alignedRoot (N r : ℕ) (hr : r ≤ N / 2) (p : Fin (N / 2) → ℝ) (j : Fin (N / 2 - r)) : ℝ :=
  if r % 2 = 0 then p ⟨j.val + r / 2, by omega⟩
  else (p ⟨j.val + (r - 1) / 2, by omega⟩ + p ⟨j.val + (r + 1) / 2, by omega⟩) / 2

lemma offsetDisplacement_eq_alignedRoot (N r : ℕ) (hN : 4 ∣ N) (hr : r ≤ N / 2)
    (p : Fin (N / 2) → ℝ) (q : Fin (N / 2 - r) → ℝ) (j : Fin (N / 2 - r)) :
    offsetDisplacement N r hN hr p q j = (N : ℝ) * (q j - alignedRoot N r hr p j) := by
  simp only [offsetDisplacement, alignedRoot]; split <;> rfl

lemma alignedRoot_rev {N r : ℕ} (hr : r ≤ N / 2) {p : Fin (N / 2) → ℝ} (hp : p ∈ S_n (N / 2)) (j : Fin (N / 2 - r)) :
    alignedRoot N r hr p (Fin.rev j) = -alignedRoot N r hr p j := by
  unfold alignedRoot; split
  · have hi : (⟨(Fin.rev j).val + r / 2, by omega⟩ : Fin (N / 2)) = Fin.rev ⟨j.val + r / 2, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hi, hp.2.2]
  · have hi : (⟨(Fin.rev j).val + (r - 1) / 2, by omega⟩ : Fin (N / 2)) = Fin.rev ⟨j.val + (r + 1) / 2, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hi' : (⟨(Fin.rev j).val + (r + 1) / 2, by omega⟩ : Fin (N / 2)) = Fin.rev ⟨j.val + (r - 1) / 2, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hi, hi', hp.2.2, hp.2.2]; ring

lemma offsetDisplacement_rev {N r : ℕ} (hN : 4 ∣ N) (hr : r ≤ N / 2) {p : Fin (N / 2) → ℝ} {q : Fin (N / 2 - r) → ℝ}
    (hp : p ∈ S_n (N / 2)) (hq : q ∈ S_n (N / 2 - r)) (j : Fin (N / 2 - r)) :
    offsetDisplacement N r hN hr p q (Fin.rev j) = -offsetDisplacement N r hN hr p q j := by
  rw [offsetDisplacement_eq_alignedRoot, offsetDisplacement_eq_alignedRoot, alignedRoot_rev hr hp, hq.2.2 j]; ring

lemma sum_fin_split_block {m a n b : ℕ} (hcount : a + n + b = m) (f : Fin m → ℝ) :
    (∑ j, f j) = (∑ j : Fin n, f ⟨j.val + a, by omega⟩) + (∑ j : Fin a, f ⟨j.val, by omega⟩) +
      ∑ j : Fin b, f ⟨a + n + j.val, by omega⟩ := by
  subst m
  have h : (∑ j, f j) = (∑ j : Fin a, f ⟨j.val, by omega⟩) + (∑ j : Fin n, f ⟨a + j.val, by omega⟩) +
      ∑ j : Fin b, f ⟨a + n + j.val, by omega⟩ := by rw [Fin.sum_univ_add, Fin.sum_univ_add]; rfl
  have hm : (∑ j : Fin n, f ⟨a + j.val, by omega⟩) = ∑ j : Fin n, f ⟨j.val + a, by omega⟩ :=
    Finset.sum_congr rfl fun j _ => by congr 1; exact Fin.ext (Nat.add_comm _ _)
  rw [hm] at h; linarith

lemma exists_interior_root_cell {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ)
    {x : ℝ} (hleft : q ⟨0, hn⟩ ≤ x) (hright : x < q ⟨n - 1, by omega⟩) :
    ∃ j : Fin n, ∃ hj : j.val + 1 < n, q j ≤ x ∧ x < q ⟨j.val + 1, hj⟩ := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun j => q j ≤ x)
  have hs : s.Nonempty := ⟨⟨0, hn⟩, by simpa [s] using hleft⟩
  let j := s.max' hs
  have hjx : q j ≤ x := (Finset.mem_filter.1 (s.max'_mem hs)).2
  have hjnext : j.val + 1 < n := by
    by_contra h
    have he : j = ⟨n - 1, by omega⟩ := Fin.ext (by change j.val = n - 1; have := j.isLt; omega)
    rw [he] at hjx; linarith
  refine ⟨j, hjnext, hjx, ?_⟩
  by_contra h
  have hb := s.le_max' ⟨j.val + 1, hjnext⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_not_gt h⟩)
  change j.val + 1 ≤ j.val at hb; omega

lemma offsetFunction_on_cell {N r : ℕ} (h4 : 4 ∣ N) (hr : r ≤ N / 2) {p : Fin (N / 2) → ℝ} {q : Fin (N / 2 - r) → ℝ}
    (hn : 0 < N / 2 - r) (hq : StrictMono q) (j : Fin (N / 2 - r)) (hj : j.val + 1 < N / 2 - r)
    {x : ℝ} (hx : q j ≤ x ∧ x < q ⟨j.val + 1, hj⟩) :
    offsetFunction N r h4 hr p q hn x = offsetDisplacement N r h4 hr p q j := by
  have hl : ¬x < q ⟨0, hn⟩ := by linarith [hq.monotone (show (⟨0, hn⟩ : Fin (N / 2 - r)) ≤ j from Nat.zero_le _), hx.1]
  have hu : ¬q ⟨N / 2 - r - 1, by omega⟩ ≤ x := by linarith [hq.monotone (show (⟨j.val + 1, hj⟩ : Fin (N / 2 - r)) ≤ ⟨N / 2 - r - 1, by omega⟩ by change j.val + 1 ≤ N / 2 - r - 1; omega), hx.2]
  classical
  unfold offsetFunction; dsimp only
  rw [ite_eq_right hl, ite_eq_right hu, Finset.sum_eq_single j]
  · simp only [dite_eq_left hj, ite_eq_left hx]
  · intro k _ hkj
    by_cases hk : k.val + 1 < N / 2 - r
    · rw [dite_eq_left hk]; refine ite_eq_right fun hkx => ?_
      rcases lt_or_gt_of_ne hkj with h | h
      · linarith [hq.monotone (show (⟨k.val + 1, hk⟩ : Fin (N / 2 - r)) ≤ j by change k.val + 1 ≤ j.val; exact h), hx.1, hkx.2]
      · linarith [hq.monotone (show (⟨j.val + 1, hj⟩ : Fin (N / 2 - r)) ≤ k by change j.val + 1 ≤ k.val; exact h), hx.2, hkx.1]
    · simp only [dite_eq_right hk]
  · simp

lemma root_spacing_lower_at {N n : ℕ} {p : Fin n → ℝ} (hp : p ∈ S_n n) (hn : 0 < n) (hs : 2 * n ≤ N) {M : ℝ}
    (hupper : ∀ x ∈ Icc (-Real.pi) Real.pi, rootStepDensity N n p hp hn hs x ≤ M) (j : ℕ) (hj : j + 1 < n) :
    1 ≤ M * ((N : ℝ) * (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hg : p (⟨j, by omega⟩ : Fin k).castSucc < p (⟨j, by omega⟩ : Fin k).succ := hp.2.1 (by change j < j + 1; omega)
  have he := hupper _ (Ioo_subset_Icc_self (hp.1 (⟨j, by omega⟩ : Fin k).castSucc))
  rw [rootStepDensity_interior hp hs ⟨j, by omega⟩ ⟨le_rfl, hg⟩] at he
  exact (div_le_iff₀ (mul_pos (by exact_mod_cast (show 0 < N by omega)) (sub_pos.2 hg))).1 he

lemma root_interior_gap_of_mesh {n : ℕ} (p : Fin n → ℝ) (hn : 0 < n) {d : ℝ}
    (hmesh : ∀ j : Fin (n + 1), rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc ≤ d)
    (j : ℕ) (hj : j + 1 < n) : p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ d := by
  have hi := hmesh ⟨j + 1, by omega⟩
  change rootPartitionPoint n p hn ⟨j + 1 + 1, by omega⟩ - rootPartitionPoint n p hn ⟨j + 1, by omega⟩ ≤ d at hi
  rwa [rootPartitionPoint_root p hn ⟨j + 1, hj⟩, rootPartitionPoint_root p hn ⟨j, by omega⟩] at hi

-- Section 2: Theta derivatives, Taylor remainder, and Gronwall alignment

private lemma fderiv_theta_apply {Δ : ℝ} (hΔ : Δ < -1) (x y a b : ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => theta Δ z.1 z.2) (x, y) (a, b) = d1Theta Δ x y * a + d2Theta Δ x y * b := by
  let F : ℝ × ℝ → ℝ := fun z => theta Δ z.1 z.2
  have hf : DifferentiableAt ℝ F (x, y) := (analyticAt_theta_xy hΔ x y).differentiableAt
  have h₁ : fderiv ℝ F (x, y) (1, 0) = d1Theta Δ x y := by
    simpa only [d1Theta, F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Function.comp_def] using
      ((hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)).hasDerivAt.deriv).symm
  have h₂ : fderiv ℝ F (x, y) (0, 1) = d2Theta Δ x y := by
    simpa only [d2Theta, F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Function.comp_def] using
      ((hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).hasDerivAt.deriv).symm
  have he : (a, b) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  change fderiv ℝ F (x, y) (a, b) = _; rw [he, map_add, map_smul, map_smul, h₁, h₂]; simp only [smul_eq_mul]; ring

lemma continuous_d1Theta_pair {Δ : ℝ} (hΔ : Δ < -1) : Continuous (fun z : ℝ × ℝ => d1Theta Δ z.1 z.2) := by
  have h : ContDiff ℝ 1 (fun z : ℝ × ℝ => theta Δ z.1 z.2) := contDiff_iff_contDiffAt.2 fun z => (analyticAt_theta_xy hΔ z.1 z.2).contDiffAt
  have he : (fun z : ℝ × ℝ => d1Theta Δ z.1 z.2) = fun z => fderiv ℝ (fun w : ℝ × ℝ => theta Δ w.1 w.2) z (1, 0) :=
    funext fun z => by simpa only [mul_one, mul_zero, add_zero] using (fderiv_theta_apply hΔ z.1 z.2 1 0).symm
  rw [he]; exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_d2Theta_pair {Δ : ℝ} (hΔ : Δ < -1) : Continuous (fun z : ℝ × ℝ => d2Theta Δ z.1 z.2) := by
  have h : ContDiff ℝ 1 (fun z : ℝ × ℝ => theta Δ z.1 z.2) := contDiff_iff_contDiffAt.2 fun z => (analyticAt_theta_xy hΔ z.1 z.2).contDiffAt
  have he : (fun z : ℝ × ℝ => d2Theta Δ z.1 z.2) = fun z => fderiv ℝ (fun w : ℝ × ℝ => theta Δ w.1 w.2) z (0, 1) :=
    funext fun z => by simpa only [mul_one, mul_zero, zero_add] using (fderiv_theta_apply hΔ z.1 z.2 0 1).symm
  rw [he]; exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

noncomputable def offsetLowerRoot (N r : ℕ) (hr : r ≤ N / 2) (p : Fin (N / 2) → ℝ) (j : Fin (N / 2 - r)) : ℝ :=
  p ⟨j.val + r / 2, by omega⟩

noncomputable def offsetUpperRoot (N r : ℕ) (hr : r ≤ N / 2) (p : Fin (N / 2) → ℝ) (j : Fin (N / 2 - r)) : ℝ :=
  p ⟨j.val + (r - r / 2), by omega⟩

private lemma alignedRoot_eq_mean {N r : ℕ} (hr : r ≤ N / 2) (p : Fin (N / 2) → ℝ) (j : Fin (N / 2 - r)) :
    alignedRoot N r hr p j = (offsetLowerRoot N r hr p j + offsetUpperRoot N r hr p j) / 2 := by
  unfold alignedRoot offsetLowerRoot offsetUpperRoot; split
  · rw [show (⟨j.val + (r - r / 2), by omega⟩ : Fin (N / 2)) = ⟨j.val + r / 2, by omega⟩ from Fin.ext (by change j.val + (r - r / 2) = j.val + r / 2; omega)]; ring
  · rw [show (⟨j.val + (r - 1) / 2, by omega⟩ : Fin (N / 2)) = ⟨j.val + r / 2, by omega⟩ from Fin.ext (by change j.val + (r - 1) / 2 = j.val + r / 2; omega),
      show (⟨j.val + (r + 1) / 2, by omega⟩ : Fin (N / 2)) = ⟨j.val + (r - r / 2), by omega⟩ from Fin.ext (by change j.val + (r + 1) / 2 = j.val + (r - r / 2); omega)]

private noncomputable def offsetBoundarySum (Δ : ℝ) (N r : ℕ) (hr : r ≤ N / 2) (p : Fin (N / 2) → ℝ) (x : ℝ) : ℝ :=
  ((∑ k : Fin (r / 2), theta Δ x (p ⟨k.val, by omega⟩)) +
    (∑ k : Fin (r - r / 2), theta Δ x (p ⟨r / 2 + (N / 2 - r) + k.val, by omega⟩)) +
    (∑ k : Fin (r - r / 2), theta Δ x (p ⟨k.val, by omega⟩)) +
    (∑ k : Fin (r / 2), theta Δ x (p ⟨(r - r / 2) + (N / 2 - r) + k.val, by omega⟩))) / 2

structure OffsetEstimatesAt (N r : ℕ) (h4 : 4 ∣ N) (hr : r ≤ N / 2)
    (hn : 0 < N / 2 - r) (p : Fin (N / 2) → ℝ) (q : Fin (N / 2 - r) → ℝ)
    (B R DP DQ : ℝ) (K : NNReal) : Prop where
  bound : ∀ j, |offsetDisplacement N r h4 hr p q j| ≤ B
  pair : ∀ j k, |offsetDisplacement N r h4 hr p q j - offsetDisplacement N r h4 hr p q k| ≤ (K : ℝ) * |q j - q k|
  near : ∀ j, |offsetLowerRoot N r hr p j - q j| ≤ R / N ∧ |offsetUpperRoot N r hr p j - q j| ≤ R / N
  meshP : ∀ j : Fin (N / 2 + 1), rootPartitionPoint (N / 2) p (by omega) j.succ - rootPartitionPoint (N / 2) p (by omega) j.castSucc ≤ DP / N
  meshQ : ∀ j : Fin (N / 2 - r + 1), rootPartitionPoint (N / 2 - r) q hn j.succ - rootPartitionPoint (N / 2 - r) q hn j.castSucc ≤ DQ / N

private lemma centered_discrete_gronwall {n N : ℕ} {C : ℝ} {u : ℕ → ℝ}
    (hN : 0 < N) (hn : n ≤ N) (hC : 0 ≤ C) (hsmall : C ≤ N)
    (hsym : ∀ j ≤ n, u (n - j) = -u j) (hstep : ∀ j < n, |u (j + 1) - u j| ≤ C / N * (|u j| + 1)) :
    (∀ j ≤ n, |u j| ≤ 2 * Real.exp C) ∧ (∀ j < n, |u (j + 1) - u j| ≤ C * (2 * Real.exp C + 1) / N) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hq : 0 ≤ C / N := div_nonneg hC hNp.le
  have hq1 : C / N ≤ 1 := (div_le_one hNp).2 hsmall
  have hanchor : |u (n / 2)| ≤ 1 := by
    have hs := hsym (n / 2) (Nat.div_le_self _ _)
    by_cases he : n % 2 = 0
    · rw [show n - n / 2 = n / 2 by omega] at hs
      have hz : u (n / 2) = 0 := by linarith
      rw [hz, abs_zero]; exact zero_le_one
    · rw [show n - n / 2 = n / 2 + 1 by omega] at hs
      have hd := hstep (n / 2) (by omega)
      rw [hs, show -u (n / 2) - u (n / 2) = -(2 * u (n / 2)) by ring, abs_neg, abs_mul, abs_two] at hd
      nlinarith [mul_le_mul_of_nonneg_right hq1 (show 0 ≤ |u (n / 2)| + 1 by positivity)]
  have hgrow : ∀ t, n / 2 + t ≤ n → |u (n / 2 + t)| + 1 ≤ 2 * (1 + C / N) ^ t := fun t => by
    induction t with
    | zero => intro _; simpa using (show |u (n / 2)| + 1 ≤ 2 by linarith)
    | succ t ih =>
      intro ht
      have hi := ih (by omega); have hd := hstep (n / 2 + t) (by omega)
      have ha := abs_add_le (u (n / 2 + t + 1) - u (n / 2 + t)) (u (n / 2 + t)); simp only [sub_add_cancel] at ha
      have hn1 : |u (n / 2 + t + 1)| + 1 ≤ (1 + C / N) * (|u (n / 2 + t)| + 1) := by nlinarith only [ha, hd]
      calc |u (n / 2 + (t + 1))| + 1 = |u (n / 2 + t + 1)| + 1 := by rw [Nat.add_assoc]
        _ ≤ (1 + C / N) * (2 * (1 + C / N) ^ t) := hn1.trans (mul_le_mul_of_nonneg_left hi (by positivity))
        _ = 2 * (1 + C / N) ^ (t + 1) := by rw [pow_succ]; ring
  have hright : ∀ j ≤ n, n / 2 ≤ j → |u j| ≤ 2 * Real.exp C := fun j hj hc => by
    have hi := hgrow (j - n / 2) (by omega); rw [Nat.add_sub_of_le hc] at hi
    have hexp : (1 + C / N) ^ (j - n / 2) ≤ Real.exp C := by
      have h1 : (1 + C / N) ^ (j - n / 2) ≤ (Real.exp (C / N)) ^ (j - n / 2) :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (C / N)) _
      rw [← Real.exp_nat_mul] at h1
      exact h1.trans (Real.exp_le_exp.2 (by
        have htc : ((j - n / 2 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (by omega)
        have := mul_le_mul_of_nonneg_right htc hq
        simpa [mul_div_cancel₀ C hNp.ne', mul_div_assoc, mul_comm (N : ℝ) C] using this))
    linarith
  have hbound : ∀ j ≤ n, |u j| ≤ 2 * Real.exp C := fun j hj => by
    by_cases hc : n / 2 ≤ j
    · exact hright j hj hc
    · simpa [hsym j hj] using hright (n - j) (by omega) (by omega)
  refine ⟨hbound, fun j hj => (hstep j hj).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (show |u j| + 1 ≤ 2 * Real.exp C + 1 by linarith [hbound j (by omega)]) hq).trans_eq (by ring)

lemma eventually_offset_estimates_of_density_rate {ι : Type*} {l : Filter ι} {Δ : ℝ}
    (hΔ : Δ < -1) (r : ℕ) (N : ι → ℕ) (h4 : ∀ i, 4 ∣ N i) (hr : ∀ i, r ≤ N i / 2)
    (hN : ∀ i, 0 < N i) (hn : ∀ i, 0 < N i / 2 - r)
    (p : ∀ i, Fin (N i / 2) → ℝ) (q : ∀ i, Fin (N i / 2 - r) → ℝ)
    (hp : ∀ i, p i ∈ S_n (N i / 2)) (hq : ∀ i, q i ∈ S_n (N i / 2 - r))
    (hNlim : Tendsto (fun i => (N i : ℝ)) l atTop) {E : ℝ} (hE : 0 ≤ E)
    (herror : ∀ᶠ i in l, ∀ x ∈ Icc (-Real.pi) Real.pi,
      |rootStepDensity (N i) (N i / 2) (p i) (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) x - rho Δ x| ≤ E / N i ∧
      |rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i) x - rho Δ x| ≤ E / N i) :
    ∃ B R DP DQ : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ 0 ≤ DP ∧ 0 ≤ DQ ∧ ∃ K : NNReal,
      ∀ᶠ i in l, OffsetEstimatesAt (N i) r (h4 i) (hr i) (hn i) (p i) (q i) B R DP DQ K := by
  obtain ⟨m, hm, hmρ⟩ := rho_uniform_lower_bound hΔ
  have hlower : ∀ x ∈ Icc (-Real.pi) Real.pi, m ≤ rho Δ x := hmρ Δ le_rfl
  obtain ⟨L, hL⟩ : ∃ K, LipschitzOnWith K (fun x => (rho Δ x)⁻¹) (Icc (-Real.pi) Real.pi) :=
    (contDiff_iff_contDiffAt.2 fun x => ((analyticAt_rho hΔ x).inv (rho_pos hΔ x).ne').contDiffAt).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn (continuous_rho hΔ).continuousOn
  let A := 2 * E / m ^ 2; let D := 1 / m + A; let C := A + (L : ℝ) * D + A + L
  let M := max M₀ 1 + 1; let B := 2 * Real.exp C; let H := C * (B + 1)
  let DP := 2 / m; let DQ := 2 * (2 * r + 1 : ℝ) / m
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 ≤ M := by dsimp [M]; linarith [le_max_right M₀ 1]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hDP : 0 ≤ DP := by dsimp [DP]; positivity
  have hDQ : 0 ≤ DQ := by dsimp [DQ]; positivity
  refine ⟨B, B + DP, DP, DQ, hB, add_nonneg hB hDP, hDP, hDQ, ⟨H * M, mul_nonneg hH hM⟩, ?_⟩
  have hElim : Tendsto (fun i => E / (N i : ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop hNlim
  filter_upwards [herror, hNlim.eventually (eventually_ge_atTop C),
    hElim.eventually (gt_mem_nhds (half_pos hm)), hElim.eventually (gt_mem_nhds one_pos)] with i hi hlarge hsmall hsmall1
  have hNp : (0 : ℝ) < N i := Nat.cast_pos.2 (hN i)
  have hN1 : (1 : ℝ) ≤ N i := by exact_mod_cast (hN i)
  have hSpacing : ∀ {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ S_n n) (hnp : 0 < n) (hs : 2 * n ≤ N i),
      (∀ x ∈ Icc (-Real.pi) Real.pi, |rootStepDensity (N i) n u hu hnp hs x - rho Δ x| ≤ E / N i) →
      ∀ j (hj : j + 1 < n), |(N i : ℝ) * (u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩) - (rho Δ (u ⟨j, by omega⟩))⁻¹| ≤ A / N i := by
    intro n u hu hnp hs herr j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnp.ne'
    have hg : u (⟨j, by omega⟩ : Fin k).castSucc < u (⟨j, by omega⟩ : Fin k).succ := hu.2.1 (by change j < j + 1; omega)
    have hx := Ioo_subset_Icc_self (hu.1 (⟨j, by omega⟩ : Fin k).castSucc)
    have he := herr _ hx; rw [rootStepDensity_interior hu hs ⟨j, by omega⟩ ⟨le_rfl, hg⟩] at he
    have ha : m / 2 ≤ 1 / ((N i : ℝ) * (u (⟨j, by omega⟩ : Fin k).succ - u (⟨j, by omega⟩ : Fin k).castSucc)) := by linarith [(abs_le.1 he).1, hlower _ hx]
    have hap : 0 < 1 / ((N i : ℝ) * (u (⟨j, by omega⟩ : Fin k).succ - u (⟨j, by omega⟩ : Fin k).castSucc)) := by linarith
    have hbp : 0 < rho Δ (u (⟨j, by omega⟩ : Fin k).castSucc) := hm.trans_le (hlower _ hx)
    have hden : m / 2 * m ≤ (1 / ((N i : ℝ) * (u (⟨j, by omega⟩ : Fin k).succ - u (⟨j, by omega⟩ : Fin k).castSucc))) * rho Δ (u (⟨j, by omega⟩ : Fin k).castSucc) :=
      mul_le_mul ha (hlower _ hx) hm.le hap.le
    have hinv : |(1 / ((N i : ℝ) * (u (⟨j, by omega⟩ : Fin k).succ - u (⟨j, by omega⟩ : Fin k).castSucc)))⁻¹ - (rho Δ (u (⟨j, by omega⟩ : Fin k).castSucc))⁻¹| ≤ 2 * (E / N i) / m ^ 2 := by
      let a := 1 / ((N i : ℝ) * (u (⟨j, by omega⟩ : Fin k).succ - u (⟨j, by omega⟩ : Fin k).castSucc))
      change |a⁻¹ - (rho Δ (u (⟨j, by omega⟩ : Fin k).castSucc))⁻¹| ≤ _
      rw [inv_sub_inv hap.ne' hbp.ne', abs_div, abs_of_pos (mul_pos hap hbp), abs_sub_comm]
      exact (div_le_iff₀ (mul_pos hap hbp)).2 (he.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hm)]; nlinarith only [mul_le_mul_of_nonneg_left hden (div_nonneg hE hNp.le)]))
    have hc1 : (⟨j, by omega⟩ : Fin k).succ = ⟨j + 1, hj⟩ := Fin.ext rfl
    have hc0 : (⟨j, by omega⟩ : Fin k).castSucc = ⟨j, by omega⟩ := Fin.ext rfl
    rw [hc1, hc0] at hinv
    simpa only [one_div, inv_inv, show 2 * (E / (N i : ℝ)) / m ^ 2 = A / N i by dsimp [A]; ring] using hinv
  have hpSp := hSpacing (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) (fun x hx => (hi x hx).1)
  have hqSp := hSpacing (hq i) (hn i) (two_mul_half_sub_le N r i) (fun x hx => (hi x hx).2)
  have hpGap (j : ℕ) (hj : j + 1 < N i / 2) : p i ⟨j + 1, hj⟩ - p i ⟨j, by omega⟩ ≤ D / N i := by
    have he := (abs_le.1 (hpSp j hj)).2
    have hρi : (rho Δ (p i ⟨j, by omega⟩))⁻¹ ≤ 1 / m := by simpa only [one_div] using one_div_le_one_div_of_le hm (hlower _ (Ioo_subset_Icc_self ((hp i).1 _)))
    have hAdiv : A / N i ≤ A := (div_le_iff₀ hNp).2 (by nlinarith)
    exact (le_div_iff₀ hNp).2 (by dsimp [D]; nlinarith only [he, hρi, hAdiv])
  have hstep : ∀ j (hj : j + 1 < N i / 2 - r),
      |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j + 1, hj⟩ - offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j, by omega⟩| ≤
        C / N i * (|offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j, by omega⟩| + 1) := fun j hj => by
    have hAlSp : |(N i : ℝ) * (alignedRoot (N i) r (hr i) (p i) ⟨j + 1, hj⟩ - alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩) -
        (rho Δ (alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩))⁻¹| ≤ (A + (L : ℝ) * D) / N i := by
      unfold alignedRoot; split
      · have h1 := hpSp (j + r / 2) (by omega)
        simp only [show j + 1 + r / 2 = j + r / 2 + 1 by omega]
        exact h1.trans ((div_le_div_iff_of_pos_right hNp).2 (by nlinarith [mul_nonneg L.coe_nonneg hD]))
      · have h0 := hpSp (j + (r - 1) / 2) (by omega); have h1 := hpSp (j + (r + 1) / 2) (by omega)
        have hg := hpGap (j + (r - 1) / 2) (by omega)
        have hidx : (⟨j + (r - 1) / 2 + 1, by omega⟩ : Fin (N i / 2)) = ⟨j + (r + 1) / 2, by omega⟩ := Fin.ext (by change j + (r - 1) / 2 + 1 = j + (r + 1) / 2; omega)
        rw [hidx] at hg
        let x₀ := p i ⟨j + (r - 1) / 2, by omega⟩; let x₁ := p i ⟨j + (r + 1) / 2, by omega⟩; let z := (x₀ + x₁) / 2
        have hx₀ := Ioo_subset_Icc_self ((hp i).1 ⟨j + (r - 1) / 2, by omega⟩)
        have hx₁ := Ioo_subset_Icc_self ((hp i).1 ⟨j + (r + 1) / 2, by omega⟩)
        have hord : x₀ ≤ x₁ := ((hp i).2.1 (by change j + (r - 1) / 2 < j + (r + 1) / 2; omega)).le
        have hz : z ∈ Icc (-Real.pi) Real.pi := ⟨by dsimp [z]; linarith [hx₀.1, hx₁.1], by dsimp [z]; linarith [hx₀.2, hx₁.2]⟩
        have hl₀ : |(rho Δ x₀)⁻¹ - (rho Δ z)⁻¹| ≤ (L : ℝ) * (D / N i) :=
          (show |(rho Δ x₀)⁻¹ - (rho Δ z)⁻¹| ≤ (L : ℝ) * |x₀ - z| by simpa only [Real.dist_eq] using hL.dist_le_mul x₀ hx₀ z hz).trans
            (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by dsimp [z]; linarith)]; dsimp [z]; linarith) L.coe_nonneg)
        have hl₁ : |(rho Δ x₁)⁻¹ - (rho Δ z)⁻¹| ≤ (L : ℝ) * (D / N i) :=
          (show |(rho Δ x₁)⁻¹ - (rho Δ z)⁻¹| ≤ (L : ℝ) * |x₁ - z| by simpa only [Real.dist_eq] using hL.dist_le_mul x₁ hx₁ z hz).trans
            (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by dsimp [z]; linarith)]; dsimp [z]; linarith) L.coe_nonneg)
        have hb₀ := abs_add_le ((N i : ℝ) * (p i ⟨j + (r - 1) / 2 + 1, by omega⟩ - x₀) - (rho Δ x₀)⁻¹) ((rho Δ x₀)⁻¹ - (rho Δ z)⁻¹); simp only [sub_add_sub_cancel] at hb₀
        have hb₁ := abs_add_le ((N i : ℝ) * (p i ⟨j + (r + 1) / 2 + 1, by omega⟩ - x₁) - (rho Δ x₁)⁻¹) ((rho Δ x₁)⁻¹ - (rho Δ z)⁻¹); simp only [sub_add_sub_cancel] at hb₁
        have hb := abs_add_le ((N i : ℝ) * (p i ⟨j + (r - 1) / 2 + 1, by omega⟩ - x₀) - (rho Δ z)⁻¹) ((N i : ℝ) * (p i ⟨j + (r + 1) / 2 + 1, by omega⟩ - x₁) - (rho Δ z)⁻¹)
        have heq1 : (⟨j + 1 + (r - 1) / 2, by omega⟩ : Fin (N i / 2)) = ⟨j + (r - 1) / 2 + 1, by omega⟩ := Fin.ext (by change j + 1 + (r - 1) / 2 = j + (r - 1) / 2 + 1; omega)
        have heq2 : (⟨j + 1 + (r + 1) / 2, by omega⟩ : Fin (N i / 2)) = ⟨j + (r + 1) / 2 + 1, by omega⟩ := Fin.ext (by change j + 1 + (r + 1) / 2 = j + (r + 1) / 2 + 1; omega)
        rw [heq1, heq2]
        have halg : (N i : ℝ) * ((p i ⟨j + (r - 1) / 2 + 1, by omega⟩ + p i ⟨j + (r + 1) / 2 + 1, by omega⟩) / 2 - z) - (rho Δ z)⁻¹ =
            (((N i : ℝ) * (p i ⟨j + (r - 1) / 2 + 1, by omega⟩ - x₀) - (rho Δ z)⁻¹) + ((N i : ℝ) * (p i ⟨j + (r + 1) / 2 + 1, by omega⟩ - x₁) - (rho Δ z)⁻¹)) / 2 := by dsimp [z]; ring
        change |(N i : ℝ) * ((p i ⟨j + (r - 1) / 2 + 1, by omega⟩ + p i ⟨j + (r + 1) / 2 + 1, by omega⟩) / 2 - z) - (rho Δ z)⁻¹| ≤ _
        rw [halg, abs_div, abs_two, add_div, mul_div_assoc]; linarith
    have halMem : alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩ ∈ Icc (-Real.pi) Real.pi := by
      unfold alignedRoot; split
      · exact Ioo_subset_Icc_self ((hp i).1 ⟨j + r / 2, by omega⟩)
      · exact ⟨by linarith [((hp i).1 ⟨j + (r - 1) / 2, by omega⟩).1, ((hp i).1 ⟨j + (r + 1) / 2, by omega⟩).1],
          by linarith [((hp i).1 ⟨j + (r - 1) / 2, by omega⟩).2, ((hp i).1 ⟨j + (r + 1) / 2, by omega⟩).2]⟩
    have hlip := hL.dist_le_mul (q i ⟨j, by omega⟩) (Ioo_subset_Icc_self ((hq i).1 _)) _ halMem
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hinc : |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j + 1, hj⟩ - offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j, by omega⟩| ≤
        (A + (L : ℝ) * D + A) / N i + (L : ℝ) / N i * |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j, by omega⟩| := by
      rw [offsetDisplacement_eq_alignedRoot, offsetDisplacement_eq_alignedRoot]
      have heq : (N i : ℝ) * (q i ⟨j + 1, hj⟩ - alignedRoot (N i) r (hr i) (p i) ⟨j + 1, hj⟩) - (N i : ℝ) * (q i ⟨j, by omega⟩ - alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩) =
          ((N i : ℝ) * (q i ⟨j + 1, hj⟩ - q i ⟨j, by omega⟩) - (rho Δ (q i ⟨j, by omega⟩))⁻¹) -
          ((N i : ℝ) * (alignedRoot (N i) r (hr i) (p i) ⟨j + 1, hj⟩ - alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩) - (rho Δ (alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩))⁻¹) +
          ((rho Δ (q i ⟨j, by omega⟩))⁻¹ - (rho Δ (alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩))⁻¹) := by ring
      rw [heq]
      have htri : |((N i : ℝ) * (q i ⟨j + 1, hj⟩ - q i ⟨j, by omega⟩) - (rho Δ (q i ⟨j, by omega⟩))⁻¹) -
          ((N i : ℝ) * (alignedRoot (N i) r (hr i) (p i) ⟨j + 1, hj⟩ - alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩) - (rho Δ (alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩))⁻¹) +
          ((rho Δ (q i ⟨j, by omega⟩))⁻¹ - (rho Δ (alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩))⁻¹)| ≤
          A / N i + (A + (L : ℝ) * D) / N i + (L : ℝ) * |q i ⟨j, by omega⟩ - alignedRoot (N i) r (hr i) (p i) ⟨j, by omega⟩| :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hqSp j hj) hAlSp)) hlip)
      refine htri.trans_eq ?_; rw [abs_mul, abs_of_pos hNp]; field_simp [hNp.ne']; ring
    refine hinc.trans ?_
    have h1 : A + (L : ℝ) * D + A ≤ C := by dsimp [C]; linarith [L.coe_nonneg]
    have h2 : (L : ℝ) ≤ C := by dsimp [C]; linarith [mul_nonneg L.coe_nonneg hD]
    have he := mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hNp).2 h2) (abs_nonneg (offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j, by omega⟩))
    have hd := (div_le_div_iff_of_pos_right hNp).2 h1
    dsimp [C] at *; nlinarith only [he, hd]
  let u : ℕ → ℝ := fun j => offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨min j (N i / 2 - r - 1), by have := hn i; omega⟩
  have hu (j : ℕ) (hj : j < N i / 2 - r) : u j = offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j, hj⟩ := by
    dsimp [u]; congr 1; exact Fin.ext (min_eq_left (by omega))
  obtain ⟨hgrB, hgrI⟩ := centered_discrete_gronwall (u := u) (hN i) (show N i / 2 - r - 1 ≤ N i by omega) hC hlarge
    (fun j hj => by
      have := hn i
      rw [hu _ (by omega), hu _ (by omega)]
      convert offsetDisplacement_rev (h4 i) (hr i) (hp i) (hq i) ⟨j, by omega⟩ using 1
      congr 1; exact Fin.ext (by simp only [Fin.val_rev]; omega))
    (fun j hj => by simpa only [hu _ (by omega : j + 1 < N i / 2 - r), hu _ (by omega : j < N i / 2 - r)] using hstep j (by omega))
  have hbnd : ∀ j, |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) j| ≤ B := fun j => by
    simpa only [hu j.val j.isLt] using hgrB j.val (by omega)
  have hincB : ∀ j (hj : j + 1 < N i / 2 - r), |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j + 1, hj⟩ -
      offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) ⟨j, by omega⟩| ≤ H / N i := fun j hj => by
    simpa only [hu _ hj, hu _ (by omega : j < N i / 2 - r)] using hgrI j (by omega)
  have hlowp : ∀ x ∈ Icc (-Real.pi) Real.pi, m / 2 ≤ rootStepDensity (N i) (N i / 2) (p i) (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) x :=
    fun x hx => by linarith [(abs_le.1 (hi x hx).1).1, hlower x hx]
  have hlowq : ∀ x ∈ Icc (-Real.pi) Real.pi, m / 2 ≤ rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i) x :=
    fun x hx => by linarith [(abs_le.1 (hi x hx).2).1, hlower x hx]
  have hmeshp : ∀ j : Fin (N i / 2 + 1), rootPartitionPoint (N i / 2) (p i) (by have := hn i; omega) j.succ -
      rootPartitionPoint (N i / 2) (p i) (by have := hn i; omega) j.castSucc ≤ DP / N i := fun j => by
    have hcountp : N i = 2 * (N i / 2 + 0) := by obtain ⟨z, hz⟩ := h4 i; omega
    refine (rootPartition_gap_le_of_density_lower (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) hm hlowp j).trans ?_
    rw [show DP / N i = 2 * (1 : ℝ) / (m * N i) by dsimp [DP]; ring]
    exact (div_le_div_iff_of_pos_right (mul_pos hm hNp)).2 (by linarith [rootGapMultiplicity_le_offset (two_mul_half_le N i) hcountp j])
  have hmeshq : ∀ j : Fin (N i / 2 - r + 1), rootPartitionPoint (N i / 2 - r) (q i) (hn i) j.succ -
      rootPartitionPoint (N i / 2 - r) (q i) (hn i) j.castSucc ≤ DQ / N i := fun j => by
    have hcountq : N i = 2 * (N i / 2 - r + r) := by obtain ⟨z, hz⟩ := h4 i; have := hr i; omega
    refine (rootPartition_gap_le_of_density_lower (hq i) (hn i) (two_mul_half_sub_le N r i) hm hlowq j).trans ?_
    rw [show DQ / N i = 2 * (2 * r + 1 : ℝ) / (m * N i) by dsimp [DQ]; ring]
    exact (div_le_div_iff_of_pos_right (mul_pos hm hNp)).2 (by linarith [rootGapMultiplicity_le_offset (two_mul_half_sub_le N r i) hcountq j])
  have hupper : ∀ x ∈ Icc (-Real.pi) Real.pi, rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i) x ≤ M := fun x hx => by
    have hρ : rho Δ x ≤ M₀ := (le_abs_self _).trans (by simpa using hM₀ x hx)
    dsimp [M]; linarith [(abs_le.1 (hi x hx).2).2, le_max_left M₀ 1]
  refine ⟨hbnd, ?_, ?_, hmeshp, hmeshq⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hn i).ne'
    let q' : Fin (k + 1) → ℝ := fun j => q i (Fin.cast hk.symm j)
    let u' : Fin (k + 1) → ℝ := fun j => offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) (Fin.cast hk.symm j)
    have hloc (j : Fin k) : |u' j.succ - u' j.castSucc| ≤ (H * M) * (q' j.succ - q' j.castSucc) := by
      have h1 := hincB j.val (by omega)
      have h2 := root_spacing_lower_at (hq i) (hn i) (by omega) hupper j.val (by omega)
      have hc1 : Fin.cast hk.symm j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
      have hc0 : Fin.cast hk.symm j.castSucc = ⟨j.val, by omega⟩ := Fin.ext rfl
      dsimp only [u', q']; rw [hc1, hc0]
      exact h1.trans ((div_le_iff₀ hNp).2 (by nlinarith only [mul_le_mul_of_nonneg_left h2 hH]))
    have hplus : Monotone (fun j => (H * M) * q' j + u' j) := Fin.monotone_iff_le_succ.2 fun j => by linarith [(abs_le.1 (hloc j)).1]
    have hminus : Monotone (fun j => (H * M) * q' j - u' j) := Fin.monotone_iff_le_succ.2 fun j => by linarith [(abs_le.1 (hloc j)).2]
    have hdir (a b : Fin (k + 1)) (hab : a ≤ b) : |u' b - u' a| ≤ (H * M) * (q' b - q' a) := abs_le.2 ⟨by linarith [hplus hab], by linarith [hminus hab]⟩
    have hq'm : Monotone q' := fun x y hxy => (hq i).2.1.monotone hxy
    intro a b
    let a' : Fin (k + 1) := Fin.cast hk a; let b' : Fin (k + 1) := Fin.cast hk b
    change |u' a' - u' b'| ≤ (H * M) * |q' a' - q' b'|
    rcases le_total a' b' with hab | hba
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.2 (hq'm hab))]; simpa only [neg_sub] using hdir a' b' hab
    · simpa only [abs_of_nonneg (sub_nonneg.2 (hq'm hba))] using hdir b' a' hba
  · intro j
    have hg1 : offsetLowerRoot (N i) r (hr i) (p i) j ≤ offsetUpperRoot (N i) r (hr i) (p i) j :=
      (hp i).2.1.monotone (by change j.val + r / 2 ≤ j.val + (r - r / 2); omega)
    have hg2 : offsetUpperRoot (N i) r (hr i) (p i) j - offsetLowerRoot (N i) r (hr i) (p i) j ≤ DP / N i := by
      rcases (show r - r / 2 = r / 2 ∨ r - r / 2 = r / 2 + 1 by omega) with he | ho
      · simp only [offsetLowerRoot, offsetUpperRoot, show (⟨j.val + (r - r / 2), by omega⟩ : Fin (N i / 2)) = ⟨j.val + r / 2, by omega⟩ from Fin.ext (by change j.val + (r - r / 2) = j.val + r / 2; omega), sub_self]; positivity
      · simpa only [offsetLowerRoot, offsetUpperRoot, show (⟨j.val + (r - r / 2), by omega⟩ : Fin (N i / 2)) = ⟨j.val + r / 2 + 1, by omega⟩ from Fin.ext (by change j.val + (r - r / 2) = j.val + r / 2 + 1; omega)] using
          root_interior_gap_of_mesh (p i) (by have := hn i; omega) hmeshp (j.val + r / 2) (by omega)
    have he := hbnd j; rw [offsetDisplacement_eq_alignedRoot, abs_mul, abs_of_pos hNp] at he
    have hm' : |q i j - alignedRoot (N i) r (hr i) (p i) j| ≤ B / N i := (le_div_iff₀ hNp).2 (by simpa only [mul_comm] using he)
    rw [alignedRoot_eq_mean (hr i)] at hm'; rcases abs_le.1 hm' with ⟨hm1, hm2⟩
    rw [add_div]; exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

-- Section 3: Compactness, Taylor expansion, and Theorem 2.9

private lemma offsetFunction_near_root {N r : ℕ} (h4 : 4 ∣ N) (hr : r ≤ N / 2) {p : Fin (N / 2) → ℝ} {q : Fin (N / 2 - r) → ℝ}
    (hn : 0 < N / 2 - r) (hq : q ∈ S_n (N / 2 - r)) {d x : ℝ}
    (hmesh : ∀ j : Fin (N / 2 - r + 1), rootPartitionPoint (N / 2 - r) q hn j.succ - rootPartitionPoint (N / 2 - r) q hn j.castSucc ≤ d)
    (hx : x ∈ Icc (-Real.pi) Real.pi) :
    ∃ j, offsetFunction N r h4 hr p q hn x = offsetDisplacement N r h4 hr p q j ∧ |x - q j| ≤ d := by
  have hfirst : q ⟨0, hn⟩ + Real.pi ≤ d := by
    have hm := hmesh ⟨0, by omega⟩
    change rootPartitionPoint (N / 2 - r) q hn ⟨1, by omega⟩ - rootPartitionPoint (N / 2 - r) q hn ⟨0, by omega⟩ ≤ d at hm
    rw [rootPartitionPoint_zero, rootPartitionPoint_root q hn ⟨0, hn⟩] at hm; linarith [(hq.1 ⟨N / 2 - r - 1, by omega⟩).2]
  have hlast : Real.pi - q ⟨N / 2 - r - 1, by omega⟩ ≤ d := by
    have hm := hmesh ⟨N / 2 - r, by omega⟩
    have he1 : (⟨N / 2 - r, by omega⟩ : Fin (N / 2 - r + 1)).succ = ⟨N / 2 - r + 1, by omega⟩ := rfl
    have he2 : (⟨N / 2 - r, by omega⟩ : Fin (N / 2 - r + 1)).castSucc = ⟨(N / 2 - r - 1) + 1, by omega⟩ := Fin.ext (by change N / 2 - r = (N / 2 - r - 1) + 1; omega)
    rw [he1, he2, rootPartitionPoint_end, rootPartitionPoint_root q hn ⟨N / 2 - r - 1, by omega⟩] at hm; linarith [(hq.1 ⟨0, hn⟩).1]
  by_cases hl : x < q ⟨0, hn⟩
  · exact ⟨⟨0, hn⟩, by simp only [offsetFunction, hl, ite_eq_left], by rw [abs_of_nonpos (by linarith)]; linarith [hx.1]⟩
  by_cases hu : q ⟨N / 2 - r - 1, by omega⟩ ≤ x
  · exact ⟨⟨N / 2 - r - 1, by omega⟩, by simp [offsetFunction, hl, hu], by rw [abs_of_nonneg (by linarith)]; linarith [hx.2]⟩
  obtain ⟨j, hj, hjx⟩ := exists_interior_root_cell hn q (le_of_not_gt hl) (lt_of_not_ge hu)
  refine ⟨j, offsetFunction_on_cell h4 hr hn hq.2.1 j hj hjx, ?_⟩
  have hm := root_interior_gap_of_mesh q hn hmesh j.val hj
  rw [abs_of_nonneg (sub_nonneg.2 hjx.1)]; linarith [hjx.2]

private lemma tendstoUniformlyOn_mul_of_bounds {ι : Type*} {l : Filter ι} {F G : ι → ℝ → ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hF : TendstoUniformlyOn F f l s) (hG : TendstoUniformlyOn G g l s) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hboundF : ∀ i, ∀ x ∈ s, |F i x| ≤ M) (hboundg : ∀ x ∈ s, |g x| ≤ B) :
    TendstoUniformlyOn (fun i x => F i x * G i x) (fun x => f x * g x) l s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  let δ := ε / (M + B + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hid : (M + B + 1) * δ = ε := by dsimp [δ]; field_simp
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hF δ hδ, Metric.tendstoUniformlyOn_iff.1 hG δ hδ] with i hiF hiG x hx
  have h1 : |F i x - f x| ≤ δ := by simpa only [Real.dist_eq, abs_sub_comm] using (hiF x hx).le
  have h2 : |G i x - g x| ≤ δ := by simpa only [Real.dist_eq, abs_sub_comm] using (hiG x hx).le
  have hbd : |F i x * G i x - f x * g x| ≤ M * δ + δ * B := by
    rw [show F i x * G i x - f x * g x = F i x * (G i x - g x) + (F i x - f x) * g x by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul (hboundF i x hx) h2 (abs_nonneg _) hM) (mul_le_mul h1 (hboundg x hx) (abs_nonneg _) hδ.le))
  rw [Real.dist_eq, abs_sub_comm]; nlinarith only [hbd, hid, hδ]

private lemma tendsto_of_abs_sub_le {ι : Type*} {l : Filter ι} {u v E : ι → ℝ} {a : ℝ}
    (hv : Tendsto v l (𝓝 a)) (hE : Tendsto E l (𝓝 0)) (hb : ∀ i, |u i - v i| ≤ E i) : Tendsto u l (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 hv (ε / 2) (half_pos hε), hE.eventually (gt_mem_nhds (half_pos hε))] with i hi hEi
  have hd := dist_triangle (u i) (v i) a; have he := hb i; simp only [Real.dist_eq] at hd hi ⊢; linarith only [hd, hi, he, hEi]

private lemma offset_bethe_taylor {Δ : ℝ} (hΔ : Δ < -1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N r : ℕ) (h4 : 4 ∣ N) (hr : r ≤ N / 2), 0 < N →
      ∀ (p : Fin (N / 2) → ℝ) (q : Fin (N / 2 - r) → ℝ), p ∈ S_n (N / 2) → q ∈ S_n (N / 2 - r) →
      DiscreteBetheEquation Δ N (N / 2) p → DiscreteBetheEquation Δ N (N / 2 - r) q →
      ∀ B : ℝ, 0 ≤ B → (∀ k, |offsetLowerRoot N r hr p k - q k| ≤ B / N ∧ |offsetUpperRoot N r hr p k - q k| ≤ B / N) →
      ∀ j, |offsetDisplacement N r h4 hr p q j -
        (offsetBoundarySum Δ N r hr p (offsetLowerRoot N r hr p j) + offsetBoundarySum Δ N r hr p (offsetUpperRoot N r hr p j)) / 2 +
        ((∑ k, d1Theta Δ (q j) (q k)) / N) * offsetDisplacement N r h4 hr p q j +
        (∑ k, d2Theta Δ (q j) (q k) * offsetDisplacement N r h4 hr p q k) / N| ≤ K * B ^ 2 / N := by
  have hCD : ContDiff ℝ 2 (fun z : ℝ × ℝ => theta Δ z.1 z.2) := contDiff_iff_contDiffAt.2 fun z => (analyticAt_theta_xy hΔ z.1 z.2).contDiffAt
  obtain ⟨K, hK⟩ := (hCD.fderiv_right (by norm_num)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  have hQuad : ∀ x ∈ Icc (-Real.pi) Real.pi, ∀ y ∈ Icc (-Real.pi) Real.pi, ∀ u ∈ Icc (-Real.pi) Real.pi, ∀ v ∈ Icc (-Real.pi) Real.pi,
      |theta Δ u v - theta Δ x y - d1Theta Δ x y * (u - x) - d2Theta Δ x y * (v - y)| ≤ (K : ℝ) * (max |u - x| |v - y|) ^ 2 := by
    intro x hx y hy u hu v hv
    let F : ℝ × ℝ → ℝ := fun z => theta Δ z.1 z.2
    have hconv : Convex ℝ ((Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)) := (convex_Icc _ _).prod (convex_Icc _ _)
    have hseg := hconv.segment_subset (show (x, y) ∈ _ from ⟨hx, hy⟩) (show (u, v) ∈ _ from ⟨hu, hv⟩)
    have hb := (convex_segment (x, y) (u, v)).norm_image_sub_le_of_norm_fderiv_le' (f := F)
      (fun z _ => (analyticAt_theta_xy hΔ z.1 z.2).differentiableAt)
      (fun z hz => by
        have h1 := hK.dist_le_mul z (hseg hz) (x, y) ⟨hx, hy⟩; rw [dist_eq_norm, dist_eq_norm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) K.coe_nonneg))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [show (u, v) - (x, y) = (u - x, v - y) from rfl, fderiv_theta_apply hΔ] at hb
    simpa only [F, Real.norm_eq_abs, Prod.norm_def, pow_two, mul_assoc, sub_add_eq_sub_sub] using hb
  refine ⟨K, K.coe_nonneg, fun N r h4 hr hN p q hp hq hpBE hqBE B hB hnear j => ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hSum (x u : ℝ) (y v : Fin (N / 2 - r) → ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi) (hu : u ∈ Icc (-Real.pi) Real.pi)
      (hy : ∀ k, y k ∈ Icc (-Real.pi) Real.pi) (hv : ∀ k, v k ∈ Icc (-Real.pi) Real.pi)
      (hux : |u - x| ≤ B / N) (hvy : ∀ k, |v k - y k| ≤ B / N) :
      |(∑ k, (theta Δ u (v k) - theta Δ x (y k))) - (∑ k, d1Theta Δ x (y k)) * (u - x) -
        ∑ k, d2Theta Δ x (y k) * (v k - y k)| ≤ (K : ℝ) * B ^ 2 / N := by
    rw [show (∑ k, (theta Δ u (v k) - theta Δ x (y k))) - (∑ k, d1Theta Δ x (y k)) * (u - x) - ∑ k, d2Theta Δ x (y k) * (v k - y k) =
        ∑ k, (theta Δ u (v k) - theta Δ x (y k) - d1Theta Δ x (y k) * (u - x) - d2Theta Δ x (y k) * (v k - y k)) by
      simp only [Finset.sum_sub_distrib, Finset.sum_mul]]
    calc _ ≤ ∑ k, |theta Δ u (v k) - theta Δ x (y k) - d1Theta Δ x (y k) * (u - x) - d2Theta Δ x (y k) * (v k - y k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (N / 2 - r), (K : ℝ) * (B / N) ^ 2 := Finset.sum_le_sum fun k _ =>
          (hQuad x hx (y k) (hy k) u hu (v k) (hv k)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (max_le hux (hvy k)) 2) K.coe_nonneg)
      _ = ((N / 2 - r : ℕ) : ℝ) * ((K : ℝ) * (B / N) ^ 2) := by simp
      _ ≤ (N : ℝ) * ((K : ℝ) * (B / N) ^ 2) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
      _ = (K : ℝ) * B ^ 2 / N := by field_simp [hNp.ne']
  have hmem (k : Fin (N / 2)) : p k ∈ Icc (-Real.pi) Real.pi := Ioo_subset_Icc_self (hp.1 k)
  have hqmem (k : Fin (N / 2 - r)) : q k ∈ Icc (-Real.pi) Real.pi := Ioo_subset_Icc_self (hq.1 k)
  let Lr := offsetLowerRoot N r hr p; let Ur := offsetUpperRoot N r hr p
  have h00 := hSum (q j) (Lr j) q Lr (hqmem j) (hmem _) hqmem (fun _ => hmem _) (hnear j).1 (fun k => (hnear k).1)
  have h01 := hSum (q j) (Lr j) q Ur (hqmem j) (hmem _) hqmem (fun _ => hmem _) (hnear j).1 (fun k => (hnear k).2)
  have h10 := hSum (q j) (Ur j) q Lr (hqmem j) (hmem _) hqmem (fun _ => hmem _) (hnear j).2 (fun k => (hnear k).1)
  have h11 := hSum (q j) (Ur j) q Ur (hqmem j) (hmem _) hqmem (fun _ => hmem _) (hnear j).2 (fun k => (hnear k).2)
  have havg : ∀ a b c d R : ℝ, |a| ≤ R → |b| ≤ R → |c| ≤ R → |d| ≤ R → |(a + b + c + d) / 4| ≤ R := fun a b c d R ha hb hc hd => by
    rcases abs_le.1 ha with ⟨_, _⟩; rcases abs_le.1 hb with ⟨_, _⟩; rcases abs_le.1 hc with ⟨_, _⟩; rcases abs_le.1 hd with ⟨_, _⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4b := havg _ _ _ _ _ h00 h01 h10 h11
  have hsplit (x : ℝ) : (∑ k, theta Δ x (p k)) = ((∑ k, theta Δ x (Lr k)) + ∑ k, theta Δ x (Ur k)) / 2 + offsetBoundarySum Δ N r hr p x := by
    have ha := sum_fin_split_block (show r / 2 + (N / 2 - r) + (r - r / 2) = N / 2 by omega) (fun k => theta Δ x (p k))
    have hb := sum_fin_split_block (show (r - r / 2) + (N / 2 - r) + r / 2 = N / 2 by omega) (fun k => theta Δ x (p k))
    dsimp only [offsetBoundarySum, Lr, Ur, offsetLowerRoot, offsetUpperRoot]; linarith only [ha, hb]
  have hBE : offsetDisplacement N r h4 hr p q j = ((∑ k, theta Δ (Lr j) (p k)) + ∑ k, theta Δ (Ur j) (p k)) / 2 - ∑ k, theta Δ (q j) (q k) := by
    have hp0 := hpBE ⟨j.val + r / 2, by omega⟩; have hp1 := hpBE ⟨j.val + (r - r / 2), by omega⟩; have hqj := hqBE j
    have hi : (discreteBetheIndex (N / 2) ⟨j.val + r / 2, by omega⟩ + discreteBetheIndex (N / 2) ⟨j.val + (r - r / 2), by omega⟩) / 2 =
        discreteBetheIndex (N / 2 - r) j := by
      have hr' : (r : ℝ) = ((r / 2 : ℕ) : ℝ) + ((r - r / 2 : ℕ) : ℝ) := by exact_mod_cast (show r = r / 2 + (r - r / 2) by omega)
      simp only [discreteBetheIndex, Nat.cast_add, Nat.cast_sub hr]; linarith
    have hi' := congrArg (fun z : ℝ => 2 * Real.pi * z) hi
    rw [offsetDisplacement_eq_alignedRoot, alignedRoot_eq_mean hr]; dsimp only [Lr, Ur, offsetLowerRoot, offsetUpperRoot]; nlinarith only [hp0, hp1, hqj, hi']
  rw [hsplit (Lr j), hsplit (Ur j)] at hBE
  have heps (k : Fin (N / 2 - r)) : (Lr k + Ur k) / 2 - q k = -offsetDisplacement N r h4 hr p q k / (N : ℝ) := by
    rw [offsetDisplacement_eq_alignedRoot, alignedRoot_eq_mean hr]; dsimp only [Lr, Ur]; field_simp [hNp.ne']; ring
  have hmean : (∑ k, d2Theta Δ (q j) (q k) * ((Lr k + Ur k) / 2 - q k)) =
      ((∑ k, d2Theta Δ (q j) (q k) * (Lr k - q k)) + ∑ k, d2Theta Δ (q j) (q k) * (Ur k - q k)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have hbulk : (∑ k, ((theta Δ (Lr j) (Lr k) + theta Δ (Lr j) (Ur k) + theta Δ (Ur j) (Lr k) + theta Δ (Ur j) (Ur k)) / 4 - theta Δ (q j) (q k))) =
      offsetDisplacement N r h4 hr p q j - (offsetBoundarySum Δ N r hr p (Lr j) + offsetBoundarySum Δ N r hr p (Ur j)) / 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]; linarith only [hBE]
  have hEq : offsetDisplacement N r h4 hr p q j - (offsetBoundarySum Δ N r hr p (Lr j) + offsetBoundarySum Δ N r hr p (Ur j)) / 2 +
      ((∑ k, d1Theta Δ (q j) (q k)) / N) * offsetDisplacement N r h4 hr p q j +
      (∑ k, d2Theta Δ (q j) (q k) * offsetDisplacement N r h4 hr p q k) / N =
      (((∑ k, (theta Δ (Lr j) (Lr k) - theta Δ (q j) (q k))) - (∑ k, d1Theta Δ (q j) (q k)) * (Lr j - q j) - ∑ k, d2Theta Δ (q j) (q k) * (Lr k - q k)) +
       ((∑ k, (theta Δ (Lr j) (Ur k) - theta Δ (q j) (q k))) - (∑ k, d1Theta Δ (q j) (q k)) * (Lr j - q j) - ∑ k, d2Theta Δ (q j) (q k) * (Ur k - q k)) +
       ((∑ k, (theta Δ (Ur j) (Lr k) - theta Δ (q j) (q k))) - (∑ k, d1Theta Δ (q j) (q k)) * (Ur j - q j) - ∑ k, d2Theta Δ (q j) (q k) * (Lr k - q k)) +
       ((∑ k, (theta Δ (Ur j) (Ur k) - theta Δ (q j) (q k))) - (∑ k, d1Theta Δ (q j) (q k)) * (Ur j - q j) - ∑ k, d2Theta Δ (q j) (q k) * (Ur k - q k))) / 4 := by
    simp_rw [heps, mul_div, mul_neg, neg_div] at hmean
    rw [Finset.sum_neg_distrib, ← Finset.sum_div] at hmean
    have hej := heps j
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib] at hbulk ⊢
    linarith only [hbulk, hmean, show (∑ k, d1Theta Δ (q j) (q k)) * ((Lr j + Ur j) / 2 - q j) =
      -((∑ k, d1Theta Δ (q j) (q k)) / (N : ℝ)) * offsetDisplacement N r h4 hr p q j by rw [hej]; ring]
  rwa [hEq]

private lemma offset_limit_identification {Δ : ℝ} (hΔ : Δ < -1) (r : ℕ) (N : ℕ → ℕ)
    (h4 : ∀ i, 4 ∣ N i) (hr : ∀ i, r ≤ N i / 2) (hN : ∀ i, 0 < N i) (hn : ∀ i, 0 < N i / 2 - r)
    (p : ∀ i, Fin (N i / 2) → ℝ) (q : ∀ i, Fin (N i / 2 - r) → ℝ)
    (hp : ∀ i, p i ∈ S_n (N i / 2)) (hq : ∀ i, q i ∈ S_n (N i / 2 - r))
    (hpBE : ∀ i, DiscreteBetheEquation Δ (N i) (N i / 2) (p i))
    (hqBE : ∀ i, DiscreteBetheEquation Δ (N i) (N i / 2 - r) (q i))
    (hNlim : Tendsto (fun i => (N i : ℝ)) atTop atTop) {B R DP DQ : ℝ} (hR : 0 ≤ R) (hDP : 0 ≤ DP) {L : NNReal}
    (hgt : ∀ i, OffsetEstimatesAt (N i) r (h4 i) (hr i) (hn i) (p i) (q i) B R DP DQ L)
    (hweak : ∀ g : ℝ → ℝ, Continuous g → Tendsto (fun i => (∑ j, g (q i j)) / (N i : ℝ)) atTop (𝓝 (∫ y in (-Real.pi)..Real.pi, g y * rho Δ y)))
    {f : ℝ → ℝ} (hf : Continuous f)
    (hF : TendstoUniformlyOn (fun i x => offsetFunction (N i) r (h4 i) (hr i) (p i) (q i) (hn i) x) f atTop (Icc (-Real.pi) Real.pi)) :
    ∀ x ∈ Icc (-Real.pi) Real.pi, rho Δ x * f x = (r : ℝ) * tauCont Δ x := by
  let X := Icc (-Real.pi) Real.pi
  have hdPt : Tendsto (fun i => DP / (N i : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNlim
  have hdQt : Tendsto (fun i => DQ / (N i : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNlim
  have hEmp : ∀ (g : ℝ → ℝ) (Gg : ℕ → ℝ → ℝ) {I : ℝ}, Tendsto (fun i => (∑ k, g (q i k)) / (N i : ℝ)) atTop (𝓝 I) →
      TendstoUniformlyOn Gg g atTop X → Tendsto (fun i => (∑ k, Gg i (q i k)) / (N i : ℝ)) atTop (𝓝 I) := by
    intro g Gg I hbase hGu
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 hbase (ε / 2) (half_pos hε), Metric.tendstoUniformlyOn_iff.1 hGu (ε / 2) (half_pos hε)] with i hi hGi
    have hNp : (0 : ℝ) < N i := Nat.cast_pos.2 (hN i)
    have hs : |(∑ k, Gg i (q i k)) - ∑ k, g (q i k)| ≤ (N i : ℝ) * (ε / 2) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => by
        simpa only [Real.dist_eq, abs_sub_comm] using (hGi (q i k) (Ioo_subset_Icc_self ((hq i).1 k))).le).trans ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (half_pos hε).le
    have hd : dist ((∑ k, Gg i (q i k)) / (N i : ℝ)) ((∑ k, g (q i k)) / (N i : ℝ)) ≤ ε / 2 := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hNp]; exact (div_le_iff₀ hNp).2 (by simpa only [mul_comm] using hs)
    exact (dist_triangle _ _ I).trans_lt (by linarith)
  have hSlice : ∀ (Fk : ℝ → ℝ → ℝ), Continuous (fun z : ℝ × ℝ => Fk z.1 z.2) → ∀ {a : ℕ → ℝ} {x : ℝ},
      Tendsto a atTop (𝓝 x) → (∀ i, a i ∈ X) → x ∈ X → TendstoUniformlyOn (fun i y => Fk (a i) y) (Fk x) atTop X := by
    intro Fk hFk a x ha hai hx
    have hU := ((isCompact_Icc : IsCompact X).prod (isCompact_Icc : IsCompact X)).uniformContinuousOn_of_continuous hFk.continuousOn
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1 hU ε hε
    filter_upwards [Metric.tendsto_nhds.1 ha δ hδ] with i hdi y hy
    exact hmod (x, y) ⟨hx, hy⟩ (a i, y) ⟨hai i, hy⟩ (by simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] using hdi)
  have hBndLim : ∀ {a : ℕ → ℝ} {x : ℝ}, Tendsto a atTop (𝓝 x) →
      Tendsto (fun i => offsetBoundarySum Δ (N i) r (hr i) (p i) (a i)) atTop (𝓝 ((r : ℝ) / 2 * (theta Δ x (-Real.pi) + theta Δ x Real.pi))) := by
    intro a x ha
    have hleft (s : ℕ) (hs : s ≤ r) (k : Fin s) : Tendsto (fun i => p i ⟨k.val, by have := hr i; omega⟩) atTop (𝓝 (-Real.pi)) := by
      have hbd : Tendsto (fun i => ((r : ℝ) + 1) * (DP / (N i : ℝ))) atTop (𝓝 0) := by simpa only [mul_zero] using hdPt.const_mul ((r : ℝ) + 1)
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hbd.eventually (gt_mem_nhds hε)] with i hi
      rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith [((hp i).1 ⟨k.val, by have := hr i; omega⟩).1])]
      have hr' : ((k.val : ℝ) + 1) ≤ (r : ℝ) + 1 := by exact_mod_cast (show k.val + 1 ≤ r + 1 by omega)
      exact (root_distance_from_boundary (hp i) (by have := hn i; omega) (hgt i).meshP _).1.trans_lt
        ((mul_le_mul_of_nonneg_right hr' (div_nonneg hDP (Nat.cast_nonneg _))).trans_lt hi)
    have hright (s s' : ℕ) (hst : s + s' = r) (k : Fin s') : Tendsto (fun i => p i ⟨s + (N i / 2 - r) + k.val, by have := hr i; omega⟩) atTop (𝓝 Real.pi) := by
      have hbd : Tendsto (fun i => ((r : ℝ) + 1) * (DP / (N i : ℝ))) atTop (𝓝 0) := by simpa only [mul_zero] using hdPt.const_mul ((r : ℝ) + 1)
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hbd.eventually (gt_mem_nhds hε)] with i hi
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ((hp i).1 _).2.le)]
      have hr' : ((N i / 2 - (s + (N i / 2 - r) + k.val) : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (show N i / 2 - (s + (N i / 2 - r) + k.val) ≤ r + 1 by have := hr i; omega)
      have hb := (root_distance_from_boundary (hp i) (by have := hn i; omega) (hgt i).meshP ⟨s + (N i / 2 - r) + k.val, by have := hr i; omega⟩).2
      have := hb.trans_lt ((mul_le_mul_of_nonneg_right hr' (div_nonneg hDP (Nat.cast_nonneg _))).trans_lt hi); linarith
    have hθL (s : ℕ) (hs : s ≤ r) (k : Fin s) : Tendsto (fun i => theta Δ (a i) (p i ⟨k.val, by have := hr i; omega⟩)) atTop (𝓝 (theta Δ x (-Real.pi))) := by
      simpa only [Function.comp_def] using (continuous_theta hΔ).continuousAt.tendsto.comp (ha.prodMk_nhds (hleft s hs k))
    have hθR (s s' : ℕ) (hst : s + s' = r) (k : Fin s') : Tendsto (fun i => theta Δ (a i) (p i ⟨s + (N i / 2 - r) + k.val, by have := hr i; omega⟩)) atTop (𝓝 (theta Δ x Real.pi)) := by
      simpa only [Function.comp_def] using (continuous_theta hΔ).continuousAt.tendsto.comp (ha.prodMk_nhds (hright s s' hst k))
    have hsum := (((tendsto_finsetSum Finset.univ fun k _ => hθL (r / 2) (by omega) k).add
      (tendsto_finsetSum Finset.univ fun k _ => hθR (r / 2) (r - r / 2) (by omega) k)).add
      (tendsto_finsetSum Finset.univ fun k _ => hθL (r - r / 2) (by omega) k)).add
      (tendsto_finsetSum Finset.univ fun k _ => hθR (r - r / 2) (r / 2) (by omega) k)
    refine (hsum.div_const 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr' : ((r / 2 : ℕ) : ℝ) + ((r - r / 2 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (show r / 2 + (r - r / 2) = r by omega)
    congr 1; linarith [show ((r / 2 : ℕ) : ℝ) * theta Δ x (-Real.pi) + ((r - r / 2 : ℕ) : ℝ) * theta Δ x Real.pi +
      ((r - r / 2 : ℕ) : ℝ) * theta Δ x (-Real.pi) + ((r / 2 : ℕ) : ℝ) * theta Δ x Real.pi =
      (((r / 2 : ℕ) : ℝ) + ((r - r / 2 : ℕ) : ℝ)) * (theta Δ x (-Real.pi) + theta Δ x Real.pi) by ring,
      congrArg (· * (theta Δ x (-Real.pi) + theta Δ x Real.pi)) hr']
  obtain ⟨KT, hKT, hTaylor⟩ := offset_bethe_taylor hΔ
  have hcOE : ∀ x ∈ X, 2 * Real.pi * (rho Δ x * f x) = (r : ℝ) * (theta Δ x (-Real.pi) + theta Δ x Real.pi) / 2 -
      ∫ y in (-Real.pi)..Real.pi, d2Theta Δ x y * (rho Δ y * f y) := fun x hx => by
    choose j hj hdist using fun i => offsetFunction_near_root (h4 i) (hr i) (hn i) (hq i) (hgt i).meshQ hx
    let a : ℕ → ℝ := fun i => q i (j i)
    have ha : Tendsto a atTop (𝓝 x) := tendsto_of_abs_sub_le tendsto_const_nhds hdQt fun i => by simpa only [abs_sub_comm] using hdist i
    have hL : Tendsto (fun i => offsetLowerRoot (N i) r (hr i) (p i) (j i)) atTop (𝓝 x) :=
      tendsto_of_abs_sub_le ha (tendsto_const_nhds.div_atTop hNlim) fun i => ((hgt i).near (j i)).1
    have hU' : Tendsto (fun i => offsetUpperRoot (N i) r (hr i) (p i) (j i)) atTop (𝓝 x) :=
      tendsto_of_abs_sub_le ha (tendsto_const_nhds.div_atTop hNlim) fun i => ((hgt i).near (j i)).2
    have hε : Tendsto (fun i => offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) (j i)) atTop (𝓝 (f x)) :=
      (hF.tendsto_at hx).congr fun i => hj i
    have hbdry : Tendsto (fun i => (offsetBoundarySum Δ (N i) r (hr i) (p i) (offsetLowerRoot (N i) r (hr i) (p i) (j i)) +
        offsetBoundarySum Δ (N i) r (hr i) (p i) (offsetUpperRoot (N i) r (hr i) (p i) (j i))) / 2) atTop
        (𝓝 ((r : ℝ) / 2 * (theta Δ x (-Real.pi) + theta Δ x Real.pi))) := by
      refine (((hBndLim hL).add (hBndLim hU')).div_const 2).trans_eq ?_; congr 1; ring
    have hS1 := hEmp _ _ (hweak _ ((continuous_d1Theta_pair hΔ).comp (continuous_const.prodMk continuous_id)))
      (hSlice (d1Theta Δ) (continuous_d1Theta_pair hΔ) ha (fun i => Ioo_subset_Icc_self ((hq i).1 _)) hx)
    obtain ⟨M2, hM2⟩ := ((isCompact_Icc : IsCompact X).prod (isCompact_Icc : IsCompact X)).exists_bound_of_continuousOn (continuous_d2Theta_pair hΔ).continuousOn
    obtain ⟨Cf, hCf⟩ := (isCompact_Icc : IsCompact X).exists_bound_of_continuousOn hf.continuousOn
    have hprod2 := tendstoUniformlyOn_mul_of_bounds
      (hSlice (d2Theta Δ) (continuous_d2Theta_pair hΔ) ha (fun i => Ioo_subset_Icc_self ((hq i).1 _)) hx) hF
      (show 0 ≤ max M2 1 by linarith [le_max_right M2 1]) (show 0 ≤ max Cf 1 by linarith [le_max_right Cf 1])
      (fun i y hy => (show |d2Theta Δ (a i) y| ≤ M2 by simpa only [Real.norm_eq_abs] using hM2 (a i, y) ⟨Ioo_subset_Icc_self ((hq i).1 _), hy⟩).trans (le_max_left _ _))
      (fun y hy => (show |f y| ≤ Cf by simpa only [Real.norm_eq_abs] using hCf y hy).trans (le_max_left _ _))
    have hS2 : Tendsto (fun i => (∑ k, d2Theta Δ (a i) (q i k) * offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) k) / (N i : ℝ))
        atTop (𝓝 (∫ y in (-Real.pi)..Real.pi, (d2Theta Δ x y * f y) * rho Δ y)) := by
      refine (hEmp _ _ (hweak _ (((continuous_d2Theta_pair hΔ).comp (continuous_const.prodMk continuous_id)).mul hf)) hprod2).congr fun i => ?_
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_; congr 1
      by_cases hk : k.val + 1 < N i / 2 - r
      · exact offsetFunction_on_cell (h4 i) (hr i) (hn i) (hq i).2.1 k hk ⟨le_rfl, (hq i).2.1 (by change k.val < k.val + 1; omega)⟩
      · have hlast : k = ⟨N i / 2 - r - 1, by omega⟩ := Fin.ext (by change k.val = N i / 2 - r - 1; omega)
        have hnf : ¬q i k < q i ⟨0, hn i⟩ := by linarith [(hq i).2.1.monotone (show (⟨0, hn i⟩ : Fin _) ≤ k from Nat.zero_le _)]
        rw [hlast] at hnf ⊢; simp [offsetFunction, hnf]
    have hzero : Tendsto (fun i => offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) (j i) -
        (offsetBoundarySum Δ (N i) r (hr i) (p i) (offsetLowerRoot (N i) r (hr i) (p i) (j i)) +
          offsetBoundarySum Δ (N i) r (hr i) (p i) (offsetUpperRoot (N i) r (hr i) (p i) (j i))) / 2 +
        ((∑ k, d1Theta Δ (a i) (q i k)) / N i) * offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) (j i) +
        (∑ k, d2Theta Δ (a i) (q i k) * offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) k) / N i) atTop (𝓝 0) :=
      tendsto_of_abs_sub_le tendsto_const_nhds (tendsto_const_nhds.div_atTop hNlim) fun i => by
        simpa only [sub_zero] using hTaylor (N i) r (h4 i) (hr i) (hN i) (p i) (q i) (hp i) (hq i) (hpBE i) (hqBE i) R hR (hgt i).near (j i)
    have hident := tendsto_nhds_unique (((hε.sub hbdry).add (hS1.mul hε)).add hS2) hzero
    have hcbe := congrArg (· * f x) (rho_isCBESolution hΔ x hx)
    have hInt : (∫ y in (-Real.pi)..Real.pi, d2Theta Δ x y * (rho Δ y * f y)) = ∫ y in (-Real.pi)..Real.pi, (d2Theta Δ x y * f y) * rho Δ y :=
      intervalIntegral.integral_congr fun y _ => by ring
    unfold cBEop at hcbe; dsimp only [Function.comp_def, id_eq] at hident; rw [hInt]; nlinarith only [hident, hcbe]
  let h : ℝ → ℝ := fun x => rho Δ x * f x + (1 - (r : ℝ)) * tauCont Δ x
  have hh : Continuous h := ((continuous_rho hΔ).mul hf).add ((continuous_tauCont hΔ).const_mul _)
  have hsol : IsCOESolution Δ h := fun x hx => by
    have hθ : Continuous (fun y => d2Theta Δ x y) := (continuous_d2Theta_pair hΔ).comp (continuous_const.prodMk continuous_id)
    have hτ := congrArg ((1 - (r : ℝ)) * ·) (tauCont_isCOESolution hΔ x hx)
    unfold cOEop at hτ ⊢
    have hfun : (fun y => d2Theta Δ x y * h y) = fun y => d2Theta Δ x y * (rho Δ y * f y) + (1 - (r : ℝ)) * (d2Theta Δ x y * tauCont Δ y) := funext fun y => by dsimp [h]; ring
    have hgi : IntervalIntegrable (fun y => d2Theta Δ x y * (rho Δ y * f y)) volume (-Real.pi) Real.pi := (hθ.mul ((continuous_rho hΔ).mul hf)).intervalIntegrable _ _
    have hτi : IntervalIntegrable (fun y => d2Theta Δ x y * tauCont Δ y) volume (-Real.pi) Real.pi := (hθ.mul (continuous_tauCont hΔ)).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add hgi (hτi.const_mul _), intervalIntegral.integral_const_mul]
    dsimp [h]; nlinarith only [hcOE x hx, hτ]
  intro x hx; have := eq_tauCont_of_isCOESolution_of_integrableOn hΔ (integrableOn_Icc_of_continuous hh) hsol x hx; dsimp [h] at this; nlinarith only [this]

section

variable {Δ : ℝ} (hΔ : Δ < -1) (r : ℕ) (N : ℕ → ℕ) (h4 : ∀ i, 4 ∣ N i)
    (hr : ∀ i, r ≤ N i / 2) (hN : ∀ i, 0 < N i) (hn : ∀ i, 0 < N i / 2 - r)
    (p : ∀ i, Fin (N i / 2) → ℝ) (q : ∀ i, Fin (N i / 2 - r) → ℝ)
    (hp : ∀ i, p i ∈ S_n (N i / 2)) (hq : ∀ i, q i ∈ S_n (N i / 2 - r))
    (hpBE : ∀ i, DiscreteBetheEquation Δ (N i) (N i / 2) (p i))
    (hqBE : ∀ i, DiscreteBetheEquation Δ (N i) (N i / 2 - r) (q i))
    (hNlim : Tendsto (fun i => (N i : ℝ)) atTop atTop)
    (hbp : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (N i / 2) (p i) (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i)
        (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hbq : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i)
        (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    {K : ℝ} (hK : 0 ≤ K)
    (hrate : ∀ᶠ i in atTop,
      densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2) (p i) (hp i)
        (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) x - rho Δ x) (hbp i) ≤ K / N i ∧
      densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2 - r) (q i) (hq i)
        (hn i) (two_mul_half_sub_le N r i) x - rho Δ x) (hbq i) ≤ K / N i)

include hΔ hN hp hq hpBE hqBE hNlim hbp hbq hK hrate

theorem theorem29_convergence :
    TendstoUniformlyOn (fun i x => rho Δ x * offsetFunction (N i) r (h4 i) (hr i) (p i) (q i) (hn i) x)
      (fun x => (r : ℝ) * tauCont Δ x) atTop (Icc (-Real.pi) Real.pi) := by
  let w := Real.sinh (lamOf Δ) / (Real.cosh (lamOf Δ) + 1)
  have hw : 0 < w := density_weight_lower_pos hΔ
  have herror : ∀ᶠ i in atTop, ∀ x ∈ Icc (-Real.pi) Real.pi,
      |rootStepDensity (N i) (N i / 2) (p i) (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) x - rho Δ x| ≤ (K / w) / N i ∧
      |rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i) x - rho Δ x| ≤ (K / w) / N i := by
    filter_upwards [hrate] with i hi x hx
    exact ⟨((abs_le_densityNorm_div hΔ _ (hbp i) hx).trans (div_le_div_of_nonneg_right hi.1 hw.le)).trans_eq (by ring),
           ((abs_le_densityNorm_div hΔ _ (hbq i) hx).trans (div_le_div_of_nonneg_right hi.2 hw.le)).trans_eq (by ring)⟩
  obtain ⟨B, R, DP, DQ, hB, hR, hDP, hDQ, L, hgeom⟩ :=
    eventually_offset_estimates_of_density_rate hΔ r N h4 hr hN hn p q hp hq hNlim (div_nonneg hK hw.le) herror
  have hnormlim : Tendsto (fun i => densityNorm Δ hΔ
      (fun x => rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i) x - rho Δ x) (hbq i)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hrate, (tendsto_const_nhds.div_atTop hNlim : Tendsto (fun i => K / (N i : ℝ)) atTop (𝓝 0)).eventually (gt_mem_nhds hε)] with i hi hKi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityNorm_nonneg hΔ _ (hbq i))]; exact hi.2.trans_lt hKi
  have hweak (g : ℝ → ℝ) (hg : Continuous g) : Tendsto (fun i => (∑ j, g (q i j)) / (N i : ℝ)) atTop (𝓝 (∫ y in (-Real.pi)..Real.pi, g y * rho Δ y)) :=
    theorem26_sums_of_pos hΔ r N (fun i => N i / 2 - r) q hq hn (fun i => by omega) (fun i => by obtain ⟨z, hz⟩ := h4 i; have := hr i; omega) hNlim hbq hnormlim g hg
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hgeom
  let X := Icc (-Real.pi) Real.pi
  let U : ℕ → X →ᵤ ℝ := fun i => UniformFun.ofFun (fun x => rho Δ x * offsetFunction (N i) r (h4 i) (hr i) (p i) (q i) (hn i) x)
  let V : X →ᵤ ℝ := UniformFun.ofFun (fun x => (r : ℝ) * tauCont Δ x)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  change TendstoUniformly (UniformFun.toFun ∘ U) (UniformFun.toFun V) atTop
  rw [← UniformFun.tendsto_iff_tendstoUniformly]
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hns.eventually (eventually_ge_atTop i₀))
  let ns' := fun i => ns (i + j₀)
  have hns' : Tendsto ns' atTop atTop := hns.comp (tendsto_add_atTop_nat j₀)
  have hgt (i : ℕ) := hi₀ (ns' i) (hj₀ (i + j₀) (by omega))
  -- Arzelà-Ascoli via McShane envelope
  let G : ℕ → ℝ → ℝ := fun i x => Finset.univ.inf' ⟨⟨0, hn (ns' i)⟩, Finset.mem_univ _⟩
    (fun j => offsetDisplacement (N (ns' i)) r (h4 (ns' i)) (hr (ns' i)) (p (ns' i)) (q (ns' i)) j + L * |x - q (ns' i) j|)
  have hGLip (i : ℕ) : LipschitzWith L (G i) := by
    classical
    refine LipschitzWith.of_le_add_mul L fun x y => ?_
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn (ns' i)⟩, Finset.mem_univ _⟩
      (fun j => offsetDisplacement (N (ns' i)) r (h4 (ns' i)) (hr (ns' i)) (p (ns' i)) (q (ns' i)) j + L * |y - q (ns' i) j|)
    have hup : G i x ≤ offsetDisplacement (N (ns' i)) r (h4 (ns' i)) (hr (ns' i)) (p (ns' i)) (q (ns' i)) j + L * |x - q (ns' i) j| := Finset.inf'_le _ hj
    change G i y = _ at he; rw [he, Real.dist_eq]
    have htri : |x - q (ns' i) j| ≤ |y - q (ns' i) j| + |x - y| := by
      have := abs_add_le (x - y) (y - q (ns' i) j); rw [sub_add_sub_cancel] at this; linarith
    linarith [mul_le_mul_of_nonneg_left htri L.coe_nonneg]
  have hGBnd : ∀ i, ∀ x ∈ X, |G i x| ≤ B + (L : ℝ) * (2 * Real.pi) := fun i x hx => by
    refine abs_le.2 ⟨Finset.le_inf' _ _ fun j _ => ?_, ?_⟩
    · linarith [(abs_le.1 ((hgt i).bound j)).1, mul_nonneg L.coe_nonneg (abs_nonneg (x - q (ns' i) j)), mul_nonneg L.coe_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    · have h0 : G i x ≤ offsetDisplacement (N (ns' i)) r (h4 (ns' i)) (hr (ns' i)) (p (ns' i)) (q (ns' i)) ⟨0, hn (ns' i)⟩ + L * |x - q (ns' i) ⟨0, hn (ns' i)⟩| := Finset.inf'_le _ (Finset.mem_univ _)
      have hd : |x - q (ns' i) ⟨0, hn (ns' i)⟩| ≤ 2 * Real.pi := abs_le.2 ⟨by linarith [((hq (ns' i)).1 ⟨0, hn (ns' i)⟩).2, hx.1], by linarith [((hq (ns' i)).1 ⟨0, hn (ns' i)⟩).1, hx.2]⟩
      linarith [mul_le_mul_of_nonneg_left hd L.coe_nonneg, (abs_le.1 ((hgt i).bound ⟨0, hn (ns' i)⟩)).2]
  let A : Set (X →ᵇ ℝ) := range fun i => BoundedContinuousFunction.mkOfCompact ⟨fun x => G i x, (hGLip i).continuous.comp continuous_subtype_val⟩
  have hComp : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli (Icc (-(B + (L : ℝ) * (2 * Real.pi))) (B + (L : ℝ) * (2 * Real.pi))) isCompact_Icc A
    (fun g x hg => by obtain ⟨i, rfl⟩ := hg; exact abs_le.1 (hGBnd i x x.2))
    (LipschitzWith.uniformEquicontinuous _ L fun g => by obtain ⟨i, hi⟩ := g.2; rw [← hi]; change LipschitzWith L (fun x : X => G i x); simpa only [mul_one, Function.comp_def] using (hGLip i).comp (LipschitzWith.subtype_val X)).equicontinuous
  obtain ⟨f₀, _, φ₀, hφ₀, htG⟩ := hComp.tendsto_subseq fun i => subset_closure ⟨i, rfl⟩
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℝ := IccExtend hpi fun x => f₀ x
  have hf : Continuous f := continuous_IccExtend_iff.2 f₀.continuous
  let φ : ℕ → ℕ := fun i => φ₀ i + j₀
  have hφ : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hφ₀ hab) j₀
  let t : ℕ → ℕ := fun i => ns' (φ₀ i)
  have ht : Tendsto t atTop atTop := hns'.comp hφ₀.tendsto_atTop
  have hNt : Tendsto (fun i => (N (t i) : ℝ)) atTop atTop := hNlim.comp ht
  have hinvt : Tendsto (fun i => (N (t i) : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNt
  have hdPt : Tendsto (fun i => DP / (N (t i) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNt
  have hdQt : Tendsto (fun i => DQ / (N (t i) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNt
  have hF : TendstoUniformlyOn (fun i x => offsetFunction (N (t i)) r (h4 (t i)) (hr (t i)) (p (t i)) (q (t i)) (hn (t i)) x) f atTop X := by
    have huG := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 htG
    have hE : Tendsto (fun i => (L : ℝ) * (DQ / (N (t i) : ℝ))) atTop (𝓝 0) := by simpa only [mul_zero] using hdQt.const_mul (L : ℝ)
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 huG (ε / 2) (half_pos hε), hE.eventually (gt_mem_nhds (half_pos hε))] with i hi hEi x hx
    obtain ⟨j, hj, hdist⟩ := offsetFunction_near_root (h4 (t i)) (hr (t i)) (hn (t i)) (hq (t i)) (hgt (φ₀ i)).meshQ hx
    have hGat : G (φ₀ i) (q (t i) j) = offsetDisplacement (N (t i)) r (h4 (t i)) (hr (t i)) (p (t i)) (q (t i)) j :=
      le_antisymm (by
        have hle : G (φ₀ i) (q (t i) j) ≤ offsetDisplacement (N (t i)) r (h4 (t i)) (hr (t i)) (p (t i)) (q (t i)) j + L * |q (t i) j - q (t i) j| :=
          Finset.inf'_le _ (Finset.mem_univ j)
        simpa only [sub_self, abs_zero, mul_zero, add_zero] using hle)
        (Finset.le_inf' _ _ fun k _ => by
          have := (abs_le.1 ((hgt (φ₀ i)).pair j k)).2
          change offsetDisplacement (N (t i)) r (h4 (t i)) (hr (t i)) (p (t i)) (q (t i)) j ≤
            offsetDisplacement (N (t i)) r (h4 (t i)) (hr (t i)) (p (t i)) (q (t i)) k + (L : ℝ) * |q (t i) j - q (t i) k|
          linarith)
    have hclose : |offsetFunction (N (t i)) r (h4 (t i)) (hr (t i)) (p (t i)) (q (t i)) (hn (t i)) x - G (φ₀ i) x| ≤ (L : ℝ) * (DQ / N (t i)) := by
      rw [hj, ← hGat]
      have hl := (hGLip (φ₀ i)).dist_le_mul (q (t i) j) x; rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (q (t i) j) x] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
    have htri := dist_triangle (f x) (G (φ₀ i) x) (offsetFunction (N (t i)) r (h4 (t i)) (hr (t i)) (p (t i)) (q (t i)) (hn (t i)) x)
    have hnear : |f₀ ⟨x, hx⟩ - G (φ₀ i) x| < ε / 2 := by rw [← Real.dist_eq]; exact hi ⟨x, hx⟩
    have hfx : f x = f₀ ⟨x, hx⟩ := IccExtend_of_mem hpi _ hx
    rw [hfx] at htri ⊢
    simp only [Real.dist_eq] at htri ⊢; rw [abs_sub_comm _ (G (φ₀ i) x)] at hclose; linarith only [htri, hnear, hclose, hEi]
  have hid : ∀ x ∈ X, rho Δ x * f x = (r : ℝ) * tauCont Δ x :=
    offset_limit_identification hΔ r (fun i => N (t i)) (fun i => h4 (t i)) (fun i => hr (t i)) (fun i => hN (t i)) (fun i => hn (t i))
      (fun i => p (t i)) (fun i => q (t i)) (fun i => hp (t i)) (fun i => hq (t i)) (fun i => hpBE (t i)) (fun i => hqBE (t i))
      hNt hR hDP (fun i => hgt (φ₀ i)) (fun g hg => (hweak g hg).comp ht) hf hF
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn (continuous_rho hΔ).continuousOn
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc : IsCompact X).exists_bound_of_continuousOn hf.continuousOn
  have hρU : TendstoUniformlyOn (fun _ : ℕ => rho Δ) (rho Δ) atTop X :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε
  have hprod := tendstoUniformlyOn_mul_of_bounds hρU hF
    (show 0 ≤ max M₀ 1 by linarith [le_max_right M₀ 1]) (show 0 ≤ max C₀ 1 by linarith [le_max_right C₀ 1])
    (fun _ x hx => (show |rho Δ x| ≤ M₀ by simpa only [Real.norm_eq_abs] using hM₀ x hx).trans (le_max_left _ _))
    (fun x hx => (show |f x| ≤ C₀ by simpa only [Real.norm_eq_abs] using hC₀ x hx).trans (le_max_left _ _))
  refine ⟨φ, UniformFun.tendsto_iff_tendstoUniformly.2 (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 (hprod.congr_right hid))⟩

end

end PottsDiscontinuity.Bethe
