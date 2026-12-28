module

public import PottsDiscontinuity.Torus.OrientedLoopWeight
public import PottsDiscontinuity.Torus.WindingReorientation
public import PottsDiscontinuity.TorusTopology.PositiveLoops

/-! # Comparison of six-vertex sectors with random-cluster events on the torus -/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex PottsDiscontinuity.TorusLoops Classical

namespace PottsDiscontinuity.Torus

variable {N M : ℕ} (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val)
  (A : RCConfig N M)

/-- Winding loops contribute the number of directions allowed to them, the others a factor `√q`. -/
theorem sum_piFinset_chosenLoopWeight {lam x : ℝ} (hLam : Real.exp lam + Real.exp (-lam) = √x)
    (t : Loop hN hM (rcSmoothing A) → Finset Bool) (k : ℕ)
    (ht : ∀ l, if l ∈ windingLoopSet hN hM i j A then (t l).card = k else t l = univ) :
    ∑ F ∈ Fintype.piFinset t, chosenLoopWeight lam hN hM A F =
      k ^ windingLoopCount hN hM i j A * √x ^ (rcLoopCount hN hM A - windingLoopCount hN hM i j A) := by
  unfold chosenLoopWeight
  rw [← prod_univ_sum t fun l b => Real.exp (lam * (if b then _ else _ : ℤ)),
    prod_congr rfl (g := fun l => if l ∈ windingLoopSet hN hM i j A then (k : ℝ) else √x)]
  · rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
      card_sdiff_of_subset (subset_univ _)]
    rfl
  · intro l _
    have h₁ := ht l
    have h₂ := TorusTopology.loopRotationNumber_classification hN hM i j A l
    split_ifs at h₁ h₂ ⊢
    · simp [h₂, h₁]
    · rcases h₂ with h | h <;> simp [h₁, h, hLam, add_comm]

/-- The part of the six-vertex sector of deficit `r` whose smoothing is that of `A`. -/
noncomputable def sectorWeight (r : ℕ) : ℝ :=
  ∑ ω : ArrowConfig N M with ω.absUp + r = N / 2, smoothingWeight (Real.arcosh (√q.val / 2)) ω (rcSmoothing A)

include hq in
theorem sum_sectorWeight (r : ℕ) :
    ∑ A : RCConfig N M, sectorWeight q A r = Z6Vr (√(2 + √q.val)) N M r := by
  rw [← sum_smoothingWeight_eq_Z6Vr_sqrt q.val hq r, sum_comm]
  exact Fintype.sum_equiv (rcSmoothingEquiv N M) _ _ fun _ => rfl

theorem chosenLoopWeight_eq_smoothingWeight (lam : ℝ) (F : Loop hN hM (rcSmoothing A) → Bool) :
    chosenLoopWeight lam hN hM A F = smoothingWeight lam (orientArrows _ _ (checkerArrows_compatible hN hM _) F)
      (rcSmoothing A) := by
  rw [← orientedLoopWeight_eq_smoothingWeight lam _ _ (orientArrows_compatible _ _ _ F),
    orientedLoopWeight_eq_chosenLoopWeight, loopOrientation_orientArrows]

include i hq

/-- Sector `r` only sees configurations with `r ≤ U`, and is dominated by the random-cluster weight. -/
theorem sectorWeight_le (r : ℕ) :
    torusNormalization q N M * sectorWeight q A r ≤
      if r ≤ rcVerticalWinding hN hM j A then torusRCWeight hN hM q A else 0 := by
  have hs : 2 ≤ √q.val := Real.le_sqrt_of_sq_le (by linarith)
  split_ifs with hr
  · have h := sum_piFinset_chosenLoopWeight hN hM i j A (exp_add_exp_neg_arcosh q.val hq) (fun _ => univ) 2
      fun l => by split_ifs <;> simp
    rw [torusRCWeight_eq_loopWeight]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ =>
      smoothingWeight_nonneg _ ω _).trans ?_) (torusNormalization_pos q N M).le
    rw [← sum_compatibleOrientedLoopWeight_eq_sum_smoothingWeight,
      Fintype.sum_equiv (orientationEquiv _ _ (checkerArrows_compatible hN hM _)) _ _
        fun x => orientedLoopWeight_eq_chosenLoopWeight _ hN hM A x.1 x.2, ← Fintype.piFinset_univ, h]
    push_cast
    grw [hs]
    · rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by have := windingLoopCount_le_rcLoopCount hN hM i j A; omega)
  · refine (mul_eq_zero_of_right _ (sum_eq_zero fun ω hω => ?_)).le
    by_contra h
    exact hr (sector_le_rcVerticalWinding hN hM j A ω
      (by_contra fun h' => h (smoothingWeight_eq_zero_of_not_compatible _ _ _ h')) (mem_filter.1 hω).2)

/-- If `r` loops of `A` wind once, reversing them maps `A` into the sector of deficit `r`. -/
theorem le_sectorWeight (T : Finset (Loop hN hM (rcSmoothing A)))
    (hT : ∀ l ∈ T, loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j l = 1) :
    torusRCWeight hN hM q A ≤ √q.val ^ (N + M + 2) * (torusNormalization q N M * sectorWeight q A T.card) := by
  have hs : 1 ≤ √q.val := Real.le_sqrt_of_sq_le (by linarith)
  have h := sum_piFinset_chosenLoopWeight hN hM i j A (exp_add_exp_neg_arcosh q.val hq)
    (fun l => if l ∈ windingLoopSet hN hM i j A then {decide (l ∉ T)} else univ) 1 fun l => by split_ifs <;> simp
  have h₁ : √q.val ^ (rcLoopCount hN hM A - windingLoopCount hN hM i j A) ≤ sectorWeight q A T.card := by
    simp only [Nat.cast_one, one_pow, one_mul] at h
    rw [← h]
    simp_rw [chosenLoopWeight_eq_smoothingWeight]
    refine (sum_map _ ⟨_, Subtype.val_injective.comp (orientationEquiv _ _ (checkerArrows_compatible hN hM _)).symm.injective⟩
      fun ω => smoothingWeight _ ω _).ge.trans
      (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => smoothingWeight_nonneg _ ω _)
    obtain ⟨F, hF, rfl⟩ := mem_map.1 hω
    have h₁ := sum_loopVertical _ _ (orientArrows_compatible _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) F) j
    rw [← (loopReorientEquiv _ _ _ (checkerArrows_compatible hN hM _) _).sum_comp] at h₁
    have h₂ := TorusTopology.sum_vertical_winding_zero hN hM j A
    have h₃ : ∑ l, (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j l - 2 * if l ∈ T then 1 else 0) =
      2 * ((orientArrows _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) F).absUp : ℤ) - N := by
      rw [← h₁]
      refine sum_congr rfl fun l _ => ?_
      rw [loopVertical_reorient, loopOrientation_orientArrows]
      have h₄ := hT l
      have h₅ := Fintype.mem_piFinset.1 hF l
      simp only [windingLoopSet, mem_filter, mem_univ, true_and] at h₅
      split_ifs at h₅ ⊢ <;> simp_all <;> omega
    rw [sum_sub_distrib, h₂, ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_one] at h₃
    simp only [mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, Function.comp_apply]
    change (orientArrows _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) F).absUp + _ = _
    push_cast at h₃
    omega
  rw [torusRCWeight_eq_loopWeight, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (torusNormalization_pos q N M).le
  grw [← h₁]
  rw [← pow_add]
  refine pow_le_pow_right₀ hs ?_
  have := windingLoopCount_le hN hM i j A
  have := ribbonHandleCount_le_one hN hM A
  omega

end PottsDiscontinuity.Torus
