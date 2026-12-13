module

public import PottsDiscontinuity.BetheAnsatz.Regular

@[expose] public section

open Finset Complex Matrix Classical Filter Topology

namespace PottsDiscontinuity.BetheAnsatz

open Bethe

private def TwistedBE (N : ℕ) (Δ : ℝ) (ω : ℂ) {n : ℕ} (p : Fin n → ℝ) : Prop :=
  ∀ j, Complex.exp (I * (N : ℂ) * (p j : ℂ)) =
    ω * (-1 : ℂ) ^ (n - 1) * Complex.exp (-(I * ((∑ k, theta Δ (p j) (p k) : ℝ) : ℂ)))

private lemma amplitude_planeWave_rotate_tw {N n : ℕ} {Δ : ℝ} (hΔ : Δ < -1) {ω : ℂ}
    (p : Fin (n + 1) → ℝ) (hBE : TwistedBE N Δ ω p) (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℤ) :
    amplitude Δ p (σ * finRotate (n + 1)) * planeWave p (σ * finRotate (n + 1)) x =
      ω * (amplitude Δ p σ * planeWave p σ (cyclicPredecessorPositions N x)) := by
  have hp : z (p (σ 0)) ^ N = ω * (-1 : ℂ) ^ n *
      Complex.exp (-(I * ((∑ k, theta Δ (p (σ 0)) (p k) : ℝ) : ℂ))) := by
    rw [z, ← Complex.exp_nat_mul, show (N : ℂ) * (I * (p (σ 0) : ℂ)) = I * (N : ℂ) * (p (σ 0) : ℂ) by ring]
    simpa only [Nat.add_sub_cancel] using hBE (σ 0)
  have hz : z (p (σ 0)) ^ N ≠ 0 := pow_ne_zero _ (z_ne_zero _)
  have he : (-1 : ℂ) ^ n * Complex.exp (I * ((∑ k, theta Δ (p (σ 0)) (p k) : ℝ) : ℂ)) =
      ω * (z (p (σ 0)) ^ N)⁻¹ := by
    apply mul_right_cancel₀ hz
    rw [mul_assoc (ω : ℂ), inv_mul_cancel₀ hz, mul_one, hp]
    have hs : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← pow_add, ← two_mul]; simp
    have hx : Complex.exp (I * ((∑ k, theta Δ (p (σ 0)) (p k) : ℝ) : ℂ)) *
        Complex.exp (-(I * ((∑ k, theta Δ (p (σ 0)) (p k) : ℝ) : ℂ))) = 1 := by rw [← Complex.exp_add]; simp
    calc _ = ω * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            (Complex.exp (I * ((∑ k, theta Δ (p (σ 0)) (p k) : ℝ) : ℂ)) *
             Complex.exp (-(I * ((∑ k, theta Δ (p (σ 0)) (p k) : ℝ) : ℂ)))) := by ring
      _ = ω := by rw [hs, hx]; ring
  rw [amplitude_rotate_phase hΔ p σ, he, planeWave_cyclicPredecessorPositions]; ring

private lemma sum_amplitude_cyclicGapSum_tw {N n : ℕ} {c : ℝ} (hc : 2 < c)
    {ω : ℂ} (hω : ω ≠ 0) (x : Fin (n + 2) → ℤ) (hx : StrictMono x)
    (hspan : x (Fin.last (n + 1)) - x 0 < (N : ℤ))
    (p : Fin (n + 2) → ℝ) (hp : ∀ j, z (p j) ≠ 1) (hBE : TwistedBE N (anisotropy c) ω p) :
    (∑ σ, amplitude (anisotropy c) p σ * cyclicGapSum c N x p σ) =
      (ω⁻¹ * (∏ j, L c (z (p j))) + ∏ j, M c (z (p j))) * coordinateWave (anisotropy c) p x := by
  have hΔ := anisotropy_lt_neg_one hc
  simp_rw [cyclicGapSum_eq_sum_words c x p _ hx hspan hp, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [← mul_assoc]
  change (∑ w, ∑ σ, wordTerm (N := N) c x p σ w) = _
  have hrot : ∀ w : Fin (n + 2) → Bool,
      (∑ σ, wordTerm (N := N) c (cyclicSuccessorPositions N x) p σ (fun k => w (finRotate (n + 2) k))) =
        ω * ∑ σ, wordTerm (N := N) c x p σ w := fun w => by
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 2)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h := amplitude_planeWave_rotate_tw hΔ p hBE σ
      (wordPositions N (cyclicSuccessorPositions N x) (fun k => w (finRotate (n + 2) k)))
    rw [wordPositions_rotate, cyclicPredecessor_successor] at h
    unfold wordTerm; simp only [Equiv.coe_mulRight]; rw [wordCoefficient_rotate]
    change _ * _ * planeWave p (σ * finRotate (n + 2))
        (wordPositions N (cyclicSuccessorPositions N x) (fun k => w (finRotate (n + 2) k))) =
      ω * (_ * _ * planeWave p σ (wordPositions N x w))
    rw [wordPositions_rotate]
    linear_combination wordCoefficient c p σ w * h
  have hnonconst : ∀ w : Fin (n + 2) → Bool, w ≠ (fun _ => true) → w ≠ (fun _ => false) →
      (∑ σ, wordTerm (N := N) c x p σ w) = 0 := fun w hL hM => by
    rcases nonconstant_word_has_ML w hL hM with ⟨a, ha, hb⟩ | ⟨ha, hb⟩
    · exact sum_wordTerm_eq_zero_of_adjacentML hc x p hp w a ha hb
    · have h0 : (∑ σ, wordTerm (N := N) c (cyclicSuccessorPositions N x) p σ
          (fun k => w (finRotate (n + 2) k))) = 0 :=
        sum_wordTerm_eq_zero_of_adjacentML hc (cyclicSuccessorPositions N x) p hp _ (Fin.last n)
          (by simpa [finRotate_of_lt (Fin.last n).isLt, Fin.succ_last] using ha)
          (by simpa [Fin.succ_last, finRotate_last] using hb)
      exact (mul_eq_zero.mp ((hrot w).symm.trans h0)).resolve_left hω
  have hsplit : (∑ w : Fin (n + 2) → Bool, ∑ σ, wordTerm (N := N) c x p σ w) =
      (∑ σ, wordTerm (N := N) c x p σ (fun _ => true)) +
      (∑ σ, wordTerm (N := N) c x p σ (fun _ => false)) := by
    rw [← Finset.sum_subset (show ({(fun _ => true), (fun _ => false)} : Finset _) ⊆ univ by simp),
      Finset.sum_pair (fun h => by have := congrFun h 0; contradiction)]
    exact fun w _ hw => hnonconst w (fun h => hw (by simp [h])) (fun h => hw (by simp [h]))
  have hcw : coordinateWave (anisotropy c) p x = ω * coordinateWave (anisotropy c) p (cyclicPredecessorPositions N x) := by
    unfold coordinateWave
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 2)))]
    exact Finset.sum_congr rfl fun σ _ => amplitude_planeWave_rotate_tw hΔ p hBE σ x
  rw [hsplit, sum_wordTerm_false]
  have htrue : (∑ σ, wordTerm (N := N) c x p σ (fun _ => true)) =
      ω⁻¹ * (∏ j, L c (z (p j))) * coordinateWave (anisotropy c) p x := by
    simp only [wordTerm, wordCoefficient_true, wordPhase_true]
    have hcw' : coordinateWave (anisotropy c) p (cyclicPredecessorPositions N x) =
        ω⁻¹ * coordinateWave (anisotropy c) p x := by rw [hcw, inv_mul_cancel_left₀ hω]
    calc _ = (∏ j, L c (z (p j))) * coordinateWave (anisotropy c) p (cyclicPredecessorPositions N x) := by
            rw [coordinateWave, Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
      _ = _ := by rw [hcw']; ring
  rw [htrue, add_mul]

private noncomputable def gPhase (Δ x y : ℝ) : ℝ :=
  2 * Real.arctan ((Real.sin x - Real.sin y) / (Real.cos x + Real.cos y - 2 * Δ))

private lemma gPhase_deriv1 {Δ : ℝ} (hΔ : Δ < -2) (x y : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s => gPhase Δ s y) d x ∧ |d| ≤ 2 / (-Δ - 1) := by
  let D : ℝ := Real.cos x + Real.cos y - 2 * Δ
  let S : ℝ := Real.sin x - Real.sin y
  have hD_ge : 2 * (-Δ - 1) ≤ D := by dsimp [D]; linarith [Real.neg_one_le_cos x, Real.neg_one_le_cos y]
  have hD_pos : 0 < D := by linarith
  have hS_le : |S| ≤ 2 := (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one y])
  have h1 : HasDerivAt (fun s => (Real.sin s - Real.sin y) / (Real.cos s + Real.cos y - 2 * Δ))
      ((Real.cos x * D + S * Real.sin x) / D ^ 2) x := by
    convert ((Real.hasDerivAt_sin x).sub_const (Real.sin y)).div
      (((Real.hasDerivAt_cos x).add_const (Real.cos y)).sub_const (2 * Δ)) hD_pos.ne' using 1
    dsimp [D, S]; ring
  refine ⟨2 * ((1 + (S / D) ^ 2)⁻¹ * ((Real.cos x * D + S * Real.sin x) / D ^ 2)), ?_, ?_⟩
  · convert ((Real.hasDerivAt_arctan (S / D)).comp x h1).const_mul 2 using 1
    · funext s; rfl
    · rw [one_div]
  · have hnum : |Real.cos x * D + S * Real.sin x| ≤ 2 * D := by
      calc |Real.cos x * D + S * Real.sin x| ≤ |Real.cos x * D| + |S * Real.sin x| := abs_add_le _ _
        _ = |Real.cos x| * D + |S| * |Real.sin x| := by rw [abs_mul, abs_mul, abs_of_pos hD_pos]
        _ ≤ 1 * D + 2 * 1 := add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one x) hD_pos.le)
            (mul_le_mul hS_le (Real.abs_sin_le_one x) (abs_nonneg _) (by norm_num))
        _ ≤ 2 * D := by linarith
    have hinv : (1 + (S / D) ^ 2)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith [sq_nonneg (S / D)]
    have hden2 : 0 < 2 * (-Δ - 1) := by linarith
    calc |2 * ((1 + (S / D) ^ 2)⁻¹ * ((Real.cos x * D + S * Real.sin x) / D ^ 2))|
        = 2 * ((1 + (S / D) ^ 2)⁻¹ * (|Real.cos x * D + S * Real.sin x| / D ^ 2)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
            abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + (S / D) ^ 2)),
            abs_div, abs_of_pos (sq_pos_of_pos hD_pos)]
      _ ≤ 2 * (1 * (2 * D / D ^ 2)) := by gcongr
      _ = 4 / D := by field_simp; ring
      _ ≤ 4 / (2 * (-Δ - 1)) := by gcongr
      _ = 2 / (-Δ - 1) := by field_simp; ring

private lemma exists_twisted_curve {N n : ℕ} {Δ : ℝ} (hn : 0 < n) (hbound : 2 * n ≤ N)
    (hΔ_large : Δ < -1 - 32 * (n : ℝ) ^ 2) (p : Fin n → ℝ) (hBE : BetheEquations N Δ p) (l : Fin n) :
    ∃ q : ℝ → (Fin n → ℝ), ∃ v : Fin n → ℝ,
      q 0 = p ∧ HasDerivAt q v 0 ∧ 0 < v l ∧
      (∀ᶠ α : ℝ in 𝓝 (0 : ℝ), TwistedBE N Δ (Complex.exp (I * (α : ℂ))) (q α)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΔ2 : Δ < -2 := by nlinarith
  have hΔ1 : Δ < -1 := by linarith
  let P : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) := fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x j => (N : ℝ) * x j + ∑ k, theta Δ (x j) (x k)
  let d₁ : Fin n → Fin n → ℝ := fun j k => deriv (fun s => theta Δ s (p k)) (p j)
  let d₂ : Fin n → Fin n → ℝ := fun j k => deriv (fun t => theta Δ (p j) t) (p k)
  let DΦ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => (N : ℝ) • P j + ∑ k, (d₁ j k • P j + d₂ j k • P k)
  have hΦ_strict : HasStrictFDerivAt Φ DΦ p := by
    rw [hasStrictFDerivAt_pi]; intro j
    refine ((P j).hasStrictFDerivAt.const_mul (N : ℝ)).add ?_
    have hth : ∀ k : Fin n, HasStrictFDerivAt (fun x : Fin n → ℝ => theta Δ (x j) (x k))
        (d₁ j k • P j + d₂ j k • P k) p := fun k => by
      let F : ℝ × ℝ → ℝ := fun z => theta Δ z.1 z.2
      have hF : HasStrictFDerivAt F (fderiv ℝ F (p j, p k)) (p j, p k) :=
        ((analyticAt_theta_xy hΔ1 (p j) (p k)).contDiffAt (n := 1)).hasStrictFDerivAt one_ne_zero
      have hd1 : fderiv ℝ F (p j, p k) (1, 0) = d₁ j k := by
        have h1 := (analyticAt_theta_left hΔ1 (p j) (p k)).differentiableAt.hasDerivAt
        have h2 := hF.hasFDerivAt.comp_hasDerivAt (p j) ((hasDerivAt_id (p j)).prodMk (hasDerivAt_const (p j) (p k)))
        exact (h1.unique h2).symm
      have hd2 : fderiv ℝ F (p j, p k) (0, 1) = d₂ j k := by
        have h1 := (analyticAt_theta_right hΔ1 (p j) (p k)).differentiableAt.hasDerivAt
        have h2 := hF.hasFDerivAt.comp_hasDerivAt (p k) ((hasDerivAt_const (p k) (p j)).prodMk (hasDerivAt_id (p k)))
        exact (h1.unique h2).symm
      convert hF.comp p ((P j).hasStrictFDerivAt.prodMk (P k).hasStrictFDerivAt) using 1
      · ext x; rfl
      · ext v
        have hv : (v j, v k) = v j • ((1 : ℝ), (0 : ℝ)) + v k • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [hv, map_add, map_smul, map_smul, hd1, hd2, smul_eq_mul, smul_eq_mul]; ring
    convert HasStrictFDerivAt.sum (u := univ) (fun k _ => hth k) using 1
    ext x; simp
  let B : ℝ := 2 / (-Δ - 1)
  have hB_pos : 0 < B := div_pos (by norm_num) (by linarith)
  have hg_bounds : ∀ j k : Fin n, |d₁ j k + 1| ≤ B ∧ |d₂ j k - 1| ≤ B := fun j k => by
    obtain ⟨g1, hg1, hb1⟩ := gPhase_deriv1 hΔ2 (p j) (p k)
    obtain ⟨g2, hg2, hb2⟩ := gPhase_deriv1 hΔ2 (p k) (p j)
    have hanti : (fun t => gPhase Δ (p j) t) = fun t => -gPhase Δ t (p j) := by
      ext t; unfold gPhase; rw [← mul_neg, ← Real.arctan_neg, ← neg_div, neg_sub, add_comm (Real.cos (p j))]
    have hth1 : HasDerivAt (fun s => theta Δ s (p k)) (-1 + g1) (p j) :=
      ((hasDerivAt_id (p j)).const_sub (p k)).add hg1
    have hth2 : HasDerivAt (fun t => theta Δ (p j) t) (1 + -g2) (p k) :=
      ((hasDerivAt_id (p k)).sub_const (p j)).add (hanti ▸ hg2.neg)
    rw [show d₁ j k = -1 + g1 from hth1.deriv, show d₂ j k = 1 + -g2 from hth2.deriv]
    exact ⟨by simpa using hb1, by simpa using hb2⟩
  have hcoerc : ∀ u : Fin n → ℝ, (1 / 2 : ℝ) * (∑ j, u j ^ 2) ≤ ∑ j, u j * DΦ u j := fun u => by
    have hDΦ_u : ∀ j, DΦ u j = ((N : ℝ) - (n : ℝ)) * u j + (∑ k, u k) +
        ∑ k, ((d₁ j k + 1) * u j + (d₂ j k - 1) * u k) := fun j => by
      simp only [DΦ, P, ContinuousLinearMap.pi_apply, _root_.add_apply, _root_.smul_apply,
        _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have h1 : ∑ k : Fin n, ((d₁ j k + 1) * u j + (d₂ j k - 1) * u k) =
          (∑ k, (d₁ j k * u j + d₂ j k * u k)) + (n : ℝ) * u j - ∑ k, u k := by
        simp_rw [show ∀ k : Fin n, (d₁ j k + 1) * u j + (d₂ j k - 1) * u k =
            (d₁ j k * u j + d₂ j k * u k) + u j - u k from fun _ => by ring,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    have herr : |∑ j, u j * ∑ k, ((d₁ j k + 1) * u j + (d₂ j k - 1) * u k)| ≤ 2 * (n : ℝ) * B * ∑ j, u j ^ 2 := by
      calc |∑ j, u j * ∑ k, ((d₁ j k + 1) * u j + (d₂ j k - 1) * u k)|
          ≤ ∑ j, |u j * ∑ k, ((d₁ j k + 1) * u j + (d₂ j k - 1) * u k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, ∑ k, (B * u j ^ 2 + B * ((u j ^ 2 + u k ^ 2) / 2)) := Finset.sum_le_sum fun j _ => by
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            have h1 : |u j * ((d₁ j k + 1) * u j)| ≤ B * u j ^ 2 := by
              rw [show u j * ((d₁ j k + 1) * u j) = (d₁ j k + 1) * u j ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg (u j))]
              exact mul_le_mul_of_nonneg_right (hg_bounds j k).1 (sq_nonneg _)
            have h2 : |u j * ((d₂ j k - 1) * u k)| ≤ B * ((u j ^ 2 + u k ^ 2) / 2) := by
              rw [show u j * ((d₂ j k - 1) * u k) = (d₂ j k - 1) * (u j * u k) by ring, abs_mul]
              refine mul_le_mul (hg_bounds j k).2 ?_ (abs_nonneg _) hB_pos.le
              rw [abs_mul]; nlinarith [sq_nonneg (|u j| - |u k|), sq_abs (u j), sq_abs (u k)]
            calc |u j * ((d₁ j k + 1) * u j + (d₂ j k - 1) * u k)|
                = |u j * ((d₁ j k + 1) * u j) + u j * ((d₂ j k - 1) * u k)| := by ring_nf
              _ ≤ |u j * ((d₁ j k + 1) * u j)| + |u j * ((d₂ j k - 1) * u k)| := abs_add_le _ _
              _ ≤ _ := add_le_add h1 h2
        _ = 2 * (n : ℝ) * B * ∑ j, u j ^ 2 := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hNn : (1 : ℝ) ≤ (N : ℝ) - (n : ℝ) := by
      have : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N)
      linarith
    have h2nB : 2 * (n : ℝ) * B ≤ 1 / 2 := by
      rw [show 2 * (n : ℝ) * B = 4 * (n : ℝ) / (-Δ - 1) by dsimp [B]; ring, div_le_iff₀ (by linarith)]; nlinarith
    have hsplit : ∑ j, u j * DΦ u j = ((N : ℝ) - (n : ℝ)) * (∑ j, u j ^ 2) + (∑ j, u j) ^ 2 +
        ∑ j, u j * ∑ k, ((d₁ j k + 1) * u j + (d₂ j k - 1) * u k) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hDΦ_u j]; ring
    rw [hsplit]
    have hsq : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 := (abs_le.mp herr).1
    nlinarith [sq_nonneg (∑ j, u j)]
  have hDΦ_inj : Function.Injective DΦ.toLinearMap := fun u₁ u₂ hu => by
    have h0 : DΦ (u₁ - u₂) = 0 := by change DΦ.toLinearMap (u₁ - u₂) = 0; rw [map_sub, hu, sub_self]
    have hc := hcoerc (u₁ - u₂); rw [h0] at hc; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hc
    have hsq0 : ∑ j, ((u₁ - u₂) j) ^ 2 = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    funext j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsq0 j (mem_univ j)))
  let DΦ_eq : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofBijective DΦ.toLinearMap ⟨hDΦ_inj, LinearMap.injective_iff_surjective.mp hDΦ_inj⟩).toContinuousLinearEquiv
  have hΦ_strict' : HasStrictFDerivAt Φ (DΦ_eq : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) p := hΦ_strict
  let q : ℝ → (Fin n → ℝ) := fun α => hΦ_strict'.localInverse Φ DΦ_eq p (Φ p + fun _ => α)
  let v : Fin n → ℝ := DΦ_eq.symm (fun _ => 1)
  have h0' : Φ p + (fun _ : Fin n => (0 : ℝ)) = Φ p := by ext; simp
  refine ⟨q, v, ?_, ?_, ?_, ?_⟩
  · simp only [q, h0']; exact hΦ_strict'.localInverse_apply_image
  · have hinv := hΦ_strict'.to_localInverse.hasFDerivAt; rw [← h0'] at hinv
    exact hinv.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun j => (hasDerivAt_id (0 : ℝ)).const_add (Φ p j))
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let w : Fin n → ℝ := v - fun _ => (1 / (N : ℝ))
    have hDΦ_w : ∀ j, |DΦ w j| ≤ 2 * (n : ℝ) * B / (N : ℝ) := fun j => by
      have hwj : DΦ w j = -(1 / (N : ℝ)) * ∑ k, ((d₁ j k + 1) + (d₂ j k - 1)) := by
        have h1 : DΦ w j = DΦ v j - DΦ (fun _ => (1 / (N : ℝ))) j := by rw [show w = v - _ from rfl, map_sub]; rfl
        rw [h1, show DΦ v = fun _ => 1 from DΦ_eq.apply_symm_apply _]
        simp only [DΦ, P, ContinuousLinearMap.pi_apply, _root_.add_apply, _root_.smul_apply,
          _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [show ∑ k : Fin n, ((d₁ j k + 1) + (d₂ j k - 1)) = ∑ k, (d₁ j k + d₂ j k) from Finset.sum_congr rfl fun _ _ => by ring,
          mul_one_div_cancel hNpos.ne',
          show ∑ x : Fin n, (d₁ j x * (1 / (N : ℝ)) + d₂ j x * (1 / (N : ℝ))) = (1 / (N : ℝ)) * ∑ x, (d₁ j x + d₂ j x) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]; ring
      rw [hwj, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hNpos)]
      calc (1 / (N : ℝ)) * |∑ k, ((d₁ j k + 1) + (d₂ j k - 1))|
          ≤ (1 / (N : ℝ)) * ∑ k, |(d₁ j k + 1) + (d₂ j k - 1)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_pos.mpr hNpos).le
        _ ≤ (1 / (N : ℝ)) * ∑ _k : Fin n, (2 * B) := by
            gcongr with k; exact (abs_add_le _ _).trans (by linarith [(hg_bounds j k).1, (hg_bounds j k).2])
        _ = 2 * (n : ℝ) * B / (N : ℝ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcs : ∑ j, w j * DΦ w j ≤ (1 / 4 : ℝ) * (∑ j, w j ^ 2) + ∑ j, (DΦ w j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (w j / 2 - DΦ w j)]
    have hnorm : ∑ j, (DΦ w j) ^ 2 ≤ (n : ℝ) * (2 * (n : ℝ) * B / (N : ℝ)) ^ 2 := by
      calc ∑ j, (DΦ w j) ^ 2 ≤ ∑ _j : Fin n, (2 * (n : ℝ) * B / (N : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun j _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hDΦ_w j) 2
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hwl_sq : (w l) ^ 2 ≤ 4 * (n : ℝ) * (2 * (n : ℝ) * B / (N : ℝ)) ^ 2 := by
      have h2 := hcoerc w; have h1 := Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (mem_univ l); linarith
    have hsmall : 4 * (n : ℝ) * (2 * (n : ℝ) * B / (N : ℝ)) ^ 2 < (1 / (2 * (N : ℝ))) ^ 2 := by
      have hden_pos : 0 < -Δ - 1 := by linarith
      have h64 : 64 * (n : ℝ) ^ 3 < (1 / 4 : ℝ) * (-Δ - 1) ^ 2 := by
        have : (32 * (n : ℝ) ^ 2) ^ 2 < (-Δ - 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
      rw [show 4 * (n : ℝ) * (2 * (n : ℝ) * B / (N : ℝ)) ^ 2 = (64 * (n : ℝ) ^ 3 / (-Δ - 1) ^ 2) / (N : ℝ) ^ 2 by dsimp [B]; field_simp; ring,
        show (1 / (2 * (N : ℝ))) ^ 2 = (1 / 4 : ℝ) / (N : ℝ) ^ 2 by ring]
      exact div_lt_div_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hden_pos)).mpr h64) (sq_pos_of_pos hNpos)
    have hwl_abs : |w l| < 1 / (2 * (N : ℝ)) := by
      have h1 : (|w l|) ^ 2 < (1 / (2 * (N : ℝ))) ^ 2 := by rw [sq_abs]; exact hwl_sq.trans_lt hsmall
      nlinarith [abs_nonneg (w l), show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
    have hhalf : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by ring
    linarith [(abs_lt.mp hwl_abs).1, show w l = v l - 1 / (N : ℝ) from rfl, show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  · have hcont : ContinuousAt (fun α : ℝ => Φ p + fun _ : Fin n => α) 0 :=
      continuousAt_pi.mpr fun _ => continuousAt_const.add continuousAt_id
    have hev := hΦ_strict'.eventually_right_inverse; rw [← h0'] at hev
    filter_upwards [hcont.eventually hev] with α hα j
    have hΦ_exp : ∀ x : Fin n → ℝ, Complex.exp (I * ((Φ x j : ℝ) : ℂ)) =
        Complex.exp (I * (N : ℂ) * (x j : ℂ)) * Complex.exp (I * ((∑ k, theta Δ (x j) (x k) : ℝ) : ℂ)) := fun x => by
      rw [← Complex.exp_add]; congr 1; dsimp [Φ]; push_cast; ring
    have hstep : Complex.exp (I * ((Φ (q α) j : ℝ) : ℂ)) =
        Complex.exp (I * (α : ℂ)) * Complex.exp (I * ((Φ p j : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [congrFun hα j]; dsimp [Pi.add_apply]; push_cast; ring
    have hBEj : Complex.exp (I * ((Φ p j : ℝ) : ℂ)) = (-1 : ℂ) ^ (n - 1) := by
      rw [hΦ_exp p, hBE j, mul_assoc, ← Complex.exp_add]; simp
    rw [hΦ_exp (q α), hBEj] at hstep
    simpa [mul_assoc, ← Complex.exp_add] using
      congrArg (· * Complex.exp (-(I * ((∑ k, theta Δ (q α j) (q α k) : ℝ) : ℂ)))) hstep

theorem betheAnsatz_zeroRoot {N m : ℕ} {c : ℝ} (hc : 2 < c)
    (hbound : 2 * (m + 2) ≤ N) (hΔ_large : anisotropy c < -1 - 32 * ((m + 2 : ℕ) : ℝ) ^ 2)
    (p : Fin (m + 2) → ℝ) (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi)
    (hinj : Function.Injective p) (l : Fin (m + 2)) (hpl : p l = 0)
    (hBE : BetheEquations N (anisotropy c) p) :
    (SixVertex.transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ betheVector (anisotropy c) p =
      eigenvalueZero N c p l • betheVector (anisotropy c) p := by
  have hΔ := anisotropy_lt_neg_one hc
  obtain ⟨q, v, hq0, hq_deriv, hvl_pos, hBE_tw⟩ :=
    exists_twisted_curve (by omega : 0 < m + 2) hbound hΔ_large p hBE l
  have hqj_deriv : ∀ j, HasDerivAt (fun α => q α j) (v j) 0 := hasDerivAt_pi.mp hq_deriv
  have hql_deriv := hqj_deriv l
  have hq_z_ne_one : ∀ᶠ α in 𝓝[≠] (0 : ℝ), ∀ j, z (q α j) ≠ 1 := by
    have hIoo : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ j, q α j ∈ Set.Ioo (-Real.pi) Real.pi :=
      eventually_all.mpr fun j => (hqj_deriv j).continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa [hq0] using hp j))
    have hne : ∀ᶠ α in 𝓝[≠] (0 : ℝ), ∀ j, q α j ≠ 0 := eventually_all.mpr fun j => by
      by_cases hjl : j = l
      · subst j
        filter_upwards [hql_deriv.tendsto_slope_zero.eventually (Ioi_mem_nhds hvl_pos)] with α hα h0
        simp only [zero_add, hq0, hpl, sub_zero, smul_eq_mul, h0, mul_zero] at hα; exact lt_irrefl 0 hα
      · exact ((hqj_deriv j).continuousAt.eventually
          (isOpen_ne.mem_nhds (by simpa [hq0] using fun h => hjl (hinj (h.trans hpl.symm))))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hIoo.filter_mono nhdsWithin_le_nhds, hne] with α h1 h2 j; exact z_ne_one (h1 j) (h2 j)
  let E : ℝ → ℂ := fun α => -(I * (N : ℂ) * (q α l : ℂ)) +
    I * ∑ j ∈ univ.erase l, ((theta (anisotropy c) 0 (q α j) - theta (anisotropy c) (q α l) (q α j) : ℝ) : ℂ)
  let R : ℝ → ℂ := fun α => Complex.exp (E α)
  have hR_eq : ∀ᶠ α : ℝ in 𝓝[≠] (0 : ℝ),
      (Complex.exp (I * (α : ℂ)))⁻¹ * (∏ j, L c (z (q α j))) + (∏ j, M c (z (q α j))) =
      ((1 + R α) + (c : ℂ) ^ 2 * ((z (q α l) * R α - 1) / (1 - z (q α l)))) *
        (∏ j ∈ univ.erase l, M c (z (q α j))) := by
    filter_upwards [hBE_tw.filter_mono nhdsWithin_le_nhds, hq_z_ne_one] with α hBEα hzα
    have hprod_M : (∏ j ∈ univ.erase l, M c (z (q α j))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => M_ne_zero hc (hzα j)
    have hLM : ∏ j ∈ univ.erase l, (L c (z (q α j)) / M c (z (q α j))) =
        (-1 : ℂ) ^ (m + 1) * Complex.exp (I * ∑ j ∈ univ.erase l, (theta (anisotropy c) 0 (q α j) : ℂ)) := by
      have ht : ∀ j ∈ univ.erase l, L c (z (q α j)) / M c (z (q α j)) =
          (-1 : ℂ) * Complex.exp (I * (theta (anisotropy c) 0 (q α j) : ℂ)) := fun j _ => by
        rw [exp_I_theta_zero_eq_neg_L_div_M hc (hzα j)]; ring
      rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (mem_univ l),
        Finset.card_univ, Fintype.card_fin, show m + 2 - 1 = m + 1 by omega, Finset.mul_sum, Complex.exp_sum]
    have hBE_l : Complex.exp (I * (α : ℂ)) * (-1 : ℂ) ^ (m + 1) *
        Complex.exp (-(I * ∑ j ∈ univ.erase l, (theta (anisotropy c) (q α l) (q α j) : ℂ))) =
        Complex.exp (I * (N : ℂ) * (q α l : ℂ)) := by
      have h := hBEα l
      rw [← Finset.add_sum_erase _ _ (mem_univ l), theta_self, zero_add, show m + 2 - 1 = m + 1 by omega] at h
      simpa [Complex.ofReal_sum] using h.symm
    have hω_inv : (Complex.exp (I * (α : ℂ)))⁻¹ = Complex.exp (-(I * (N : ℂ) * (q α l : ℂ))) * (-1 : ℂ) ^ (m + 1) *
        Complex.exp (-(I * ∑ j ∈ univ.erase l, (theta (anisotropy c) (q α l) (q α j) : ℂ))) :=
      (eq_inv_of_mul_eq_one_right <| by
        calc _ = Complex.exp (-(I * (N : ℂ) * (q α l : ℂ))) * (Complex.exp (I * (α : ℂ)) * (-1 : ℂ) ^ (m + 1) *
              Complex.exp (-(I * ∑ j ∈ univ.erase l, (theta (anisotropy c) (q α l) (q α j) : ℂ)))) := by ring
          _ = 1 := by rw [hBE_l, ← Complex.exp_add]; simp).symm
    have hR_val : (Complex.exp (I * (α : ℂ)))⁻¹ * ∏ j ∈ univ.erase l, (L c (z (q α j)) / M c (z (q α j))) = R α := by
      rw [hω_inv, hLM]
      have hsq : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by rw [← pow_add, ← two_mul]; simp
      calc _ = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) * (Complex.exp (-(I * (N : ℂ) * (q α l : ℂ))) *
            Complex.exp (I * ∑ j ∈ univ.erase l, (theta (anisotropy c) 0 (q α j) : ℂ)) *
            Complex.exp (-(I * ∑ j ∈ univ.erase l, (theta (anisotropy c) (q α l) (q α j) : ℂ)))) := by ring
        _ = R α := by rw [hsq, one_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [E, Complex.ofReal_sub, Finset.sum_sub_distrib]; ring
    rw [← Finset.mul_prod_erase univ (fun j => L c (z (q α j))) (mem_univ l),
      ← Finset.mul_prod_erase univ (fun j => M c (z (q α j))) (mem_univ l),
      show ∏ j ∈ univ.erase l, L c (z (q α j)) = (∏ j ∈ univ.erase l, (L c (z (q α j)) / M c (z (q α j)))) *
        ∏ j ∈ univ.erase l, M c (z (q α j)) by rw [Finset.prod_div_distrib, div_mul_cancel₀ _ hprod_M]]
    calc _ = (L c (z (q α l)) * ((Complex.exp (I * (α : ℂ)))⁻¹ * ∏ j ∈ univ.erase l, (L c (z (q α j)) / M c (z (q α j)))) +
          M c (z (q α l))) * ∏ j ∈ univ.erase l, M c (z (q α j)) := by ring
      _ = _ := by rw [hR_val]; congr 1; unfold L M; ring
  have hE0 : E 0 = 0 := by simp [E, hq0, hpl]
  have hE_deriv : HasDerivAt E (-(I * (v l : ℂ) * ((N : ℂ) + ∑ j ∈ univ.erase l,
      deriv (fun t => (theta (anisotropy c) t (p j) : ℂ)) 0))) 0 := by
    have h1 : HasDerivAt (fun α : ℝ => -(I * (N : ℂ) * (q α l : ℂ))) (-(I * (N : ℂ) * (v l : ℂ))) 0 :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hql_deriv).const_mul (I * (N : ℂ))).neg
    have hterm : ∀ j ∈ univ.erase l,
        HasDerivAt (fun α : ℝ => ((theta (anisotropy c) 0 (q α j) - theta (anisotropy c) (q α l) (q α j) : ℝ) : ℂ))
          (-((deriv (fun t => (theta (anisotropy c) t (p j) : ℂ)) 0) * (v l : ℂ))) 0 := fun j _ => by
      let F : ℝ × ℝ → ℝ := fun z => theta (anisotropy c) z.1 z.2
      have hF : HasFDerivAt F (fderiv ℝ F (0, p j)) (0, p j) :=
        (analyticAt_theta_xy hΔ 0 (p j)).differentiableAt.hasFDerivAt
      have hd1 : fderiv ℝ F (0, p j) (1, 0) = deriv (fun t => theta (anisotropy c) t (p j)) 0 := by
        have ha := (analyticAt_theta_left hΔ 0 (p j)).differentiableAt.hasDerivAt
        have hb := hF.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (p j)))
        exact (ha.unique hb).symm
      have hsub := ((by simpa [hq0] using hF : HasFDerivAt F _ (0, q 0 j)).comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hqj_deriv j))).sub
        ((by simpa [hq0, hpl] using hF : HasFDerivAt F _ (q 0 l, q 0 j)).comp_hasDerivAt (0 : ℝ)
          (hql_deriv.prodMk (hqj_deriv j)))
      have hval : fderiv ℝ F (0, p j) (0, v j) - fderiv ℝ F (0, p j) (v l, v j) =
          -(deriv (fun t => theta (anisotropy c) t (p j)) 0 * v l) := by
        have hv : ((0 : ℝ), v j) - (v l, v j) = (-v l) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        rw [← map_sub, hv, map_smul, hd1, smul_eq_mul]; ring
      rw [hval] at hsub
      convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsub using 1
      · funext α; simp [F]
      · rw [((analyticAt_theta_left hΔ 0 (p j)).differentiableAt.hasDerivAt.ofReal_comp).deriv]
        simp [Complex.ofReal_neg, Complex.ofReal_mul]
    convert h1.add ((HasDerivAt.sum hterm).const_mul I) using 1
    · funext α; simp [E]
    · simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  have hz_d : HasDerivAt (fun α : ℝ => z (q α l)) (I * (v l : ℂ)) 0 := by
    simpa [z, hq0, hpl] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hql_deriv).const_mul I).cexp
  have hnum_d : HasDerivAt (fun α : ℝ => z (q α l) * R α - 1)
      (-(I * (v l : ℂ) * (((N : ℂ) - 1) + ∑ j ∈ univ.erase l,
        deriv (fun t => (theta (anisotropy c) t (p j) : ℂ)) 0))) 0 := by
    have hR_d : HasDerivAt R (-(I * (v l : ℂ) * ((N : ℂ) + ∑ j ∈ univ.erase l,
        deriv (fun t => (theta (anisotropy c) t (p j) : ℂ)) 0))) 0 := by simpa [R, hE0] using hE_deriv.cexp
    convert (hz_d.mul hR_d).sub_const 1 using 1
    simp only [z, R, hq0, hpl, hE0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
  have hden_d : HasDerivAt (fun α : ℝ => 1 - z (q α l)) (-(I * (v l : ℂ))) 0 := by simpa using hz_d.const_sub 1
  have hvl_ne : (v l : ℂ) ≠ 0 := by exact_mod_cast hvl_pos.ne'
  have hden_ne : -(I * (v l : ℂ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero I_ne_zero hvl_ne)
  have hfrac_lim : Tendsto (fun α : ℝ => (z (q α l) * R α - 1) / (1 - z (q α l))) (𝓝[≠] (0 : ℝ))
      (𝓝 (((N : ℂ) - 1) + ∑ j ∈ univ.erase l, deriv (fun t => (theta (anisotropy c) t (p j) : ℂ)) 0)) := by
    have hdiv := hnum_d.tendsto_slope_zero.div hden_d.tendsto_slope_zero hden_ne
    rw [show _ / (-(I * (v l : ℂ))) = ((N : ℂ) - 1) + ∑ j ∈ univ.erase l,
        deriv (fun t => (theta (anisotropy c) t (p j) : ℂ)) 0 by field_simp [hden_ne, hvl_ne]] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα
    simp only [Pi.div_apply, zero_add, hq0, hpl, hE0, z_zero, R, Complex.exp_zero, mul_one,
      sub_self, sub_zero, Complex.real_smul, Complex.ofReal_inv]
    field_simp [hαc]
  have hz_cont : ∀ j, ContinuousAt (fun α => z (q α j)) 0 := fun j =>
    Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hqj_deriv j).continuousAt))
  have hM_lim : Tendsto (fun α : ℝ => ∏ j ∈ univ.erase l, M c (z (q α j)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (∏ j ∈ univ.erase l, M c (z (p j)))) :=
    tendsto_finsetProd _ fun j hj => by
      have h1z : 1 - z (p j) ≠ 0 := sub_ne_zero.mpr (z_ne_one (hp j) (fun h => (mem_erase.mp hj).1 (hinj (h.trans hpl.symm)))).symm
      have hMc : ContinuousAt (fun α => M c (z (q α j))) 0 :=
        continuousAt_const.sub (continuousAt_const.div (continuousAt_const.sub (hz_cont j)) (by simpa [hq0] using h1z))
      simpa [hq0] using hMc.tendsto.mono_left nhdsWithin_le_nhds
  have hLam_lim : Tendsto (fun α : ℝ =>
      (Complex.exp (I * (α : ℂ)))⁻¹ * (∏ j, L c (z (q α j))) + (∏ j, M c (z (q α j))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (eigenvalueZero N c p l)) := by
    have hR_lim : Tendsto R (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      simpa [R, hE0] using hE_deriv.continuousAt.cexp.tendsto.mono_left nhdsWithin_le_nhds
    have h1 := (((tendsto_const_nhds (x := (1 : ℂ))).add hR_lim).add
      ((tendsto_const_nhds (x := (c : ℂ) ^ 2)).mul hfrac_lim)).mul hM_lim
    rw [show (1 + 1 + (c : ℂ) ^ 2 * (((N : ℂ) - 1) +
        ∑ j ∈ univ.erase l, deriv (fun t => (theta (anisotropy c) t (p j) : ℂ)) 0)) *
        ∏ j ∈ univ.erase l, M c (z (p j)) = eigenvalueZero N c p l by unfold eigenvalueZero; ring] at h1
    exact h1.congr' (hR_eq.mono fun _ h => h.symm)
  funext x
  by_cases hx : x.card = m + 2
  · let s : SixVertex.State N (m + 2) := ⟨x, hx⟩
    have hamp_cont : ∀ σ, ContinuousAt (fun α => amplitude (anisotropy c) (q α) σ) 0 := fun σ =>
      continuousAt_const.mul (tendsto_finsetProd _ fun k _ => tendsto_finsetProd _ fun k' _ =>
        (hz_cont (σ k)).mul (((Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hqj_deriv (σ k)).continuousAt)).neg).add
          (hz_cont (σ k'))).sub continuousAt_const))
    have hpw_cont : ∀ σ y, ContinuousAt (fun α => planeWave (q α) σ y) 0 := fun σ y =>
      tendsto_finsetProd _ fun k _ => Complex.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hqj_deriv (σ k)).continuousAt)).mul continuousAt_const)
    have hLHS : Tendsto (fun α : ℝ => ∑ σ, amplitude (anisotropy c) (q α) σ * cyclicGapSum c N (positions s) (q α) σ)
        (𝓝[≠] (0 : ℝ)) (𝓝 (∑ σ, amplitude (anisotropy c) p σ * cyclicGapSum c N (positions s) p σ)) := by
      have hc : ContinuousAt (fun α : ℝ => ∑ σ, amplitude (anisotropy c) (q α) σ * cyclicGapSum c N (positions s) (q α) σ) 0 :=
        tendsto_finsetSum _ fun σ _ => (hamp_cont σ).mul (tendsto_finsetSum _ fun y _ => continuousAt_const.mul (hpw_cont σ y))
      simpa [hq0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hCW : Tendsto (fun α : ℝ => coordinateWave (anisotropy c) (q α) (positions s))
        (𝓝[≠] (0 : ℝ)) (𝓝 (coordinateWave (anisotropy c) p (positions s))) := by
      have hc : ContinuousAt (fun α : ℝ => coordinateWave (anisotropy c) (q α) (positions s)) 0 :=
        tendsto_finsetSum _ fun σ _ => (hamp_cont σ).mul (hpw_cont σ (positions s))
      simpa [hq0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hRHS : Tendsto (fun α : ℝ => ∑ σ, amplitude (anisotropy c) (q α) σ * cyclicGapSum c N (positions s) (q α) σ)
        (𝓝[≠] (0 : ℝ)) (𝓝 (eigenvalueZero N c p l * coordinateWave (anisotropy c) p (positions s))) :=
      (hLam_lim.mul hCW).congr' <| by
        filter_upwards [hBE_tw.filter_mono nhdsWithin_le_nhds, hq_z_ne_one] with α hBEα hzα
        exact (sum_amplitude_cyclicGapSum_tw hc (Complex.exp_ne_zero _) (positions s)
          (positions_strictMono s) (positions_span_lt s) (q α) hzα hBEα).symm
    have hact := (transfer_betheVector_eq_cyclicGapSum c hΔ p hBE s).trans (tendsto_nhds_unique hLHS hRHS)
    change ((SixVertex.transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ betheVector (anisotropy c) p) s.1 =
      eigenvalueZero N c p l * extendByZero (blockWave (anisotropy c) p) s.1
    rw [extendByZero_coe]; simpa [blockWave] using hact
  · rw [complex_transfer_mulVec_supported c (m + 2) _ (fun y hy => betheVector_eq_zero _ _ hy) x hx]
    simp only [Pi.smul_apply, smul_eq_mul, betheVector_eq_zero _ _ hx, mul_zero]

theorem betheAnsatz_all {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (hbound : 2 * n ≤ N) (hΔ_large : anisotropy c < -1 - 32 * (n : ℝ) ^ 2)
    (p : Fin n → ℝ) (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi)
    (hinj : Function.Injective p) (hBE : BetheEquations N (anisotropy c) p) :
    ((∀ j, p j ≠ 0) ∧ (SixVertex.transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ
        betheVector (anisotropy c) p = eigenvalueRegular c p • betheVector (anisotropy c) p) ∨
    (∃ l, p l = 0 ∧ (SixVertex.transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ
        betheVector (anisotropy c) p = eigenvalueZero N c p l • betheVector (anisotropy c) p) := by
  rcases n with _ | _ | m
  · exact Or.inl ⟨fun j => Fin.elim0 j, betheAnsatz_zero N c p⟩
  · by_cases h0 : p 0 = 0
    · exact Or.inr ⟨0, h0, betheAnsatz_one_zero N c p 0 h0⟩
    · exact Or.inl ⟨fun j => by fin_cases j; exact h0, betheAnsatz_one_regular N c p hp hBE (fun j => by fin_cases j; exact h0)⟩
  · by_cases hnz : ∀ j, p j ≠ 0
    · exact Or.inl ⟨hnz, betheAnsatz_regular hc p hp hnz hBE⟩
    · push Not at hnz; rcases hnz with ⟨l, hl⟩
      exact Or.inr ⟨l, hl, betheAnsatz_zeroRoot hc hbound hΔ_large p hp hinj l hl hBE⟩

end PottsDiscontinuity.BetheAnsatz
