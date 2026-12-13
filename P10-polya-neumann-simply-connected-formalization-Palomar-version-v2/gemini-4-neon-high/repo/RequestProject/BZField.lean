module

public import RequestProject.BZDist

/-!
# A transversal vector field (towards External theorem BZ)
-/

@[expose] public section

open Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

/-- **Transversal vector field.** A bounded Lipschitz domain carries a bounded Lipschitz vector
field `X` such that, near the boundary, the signed distance increases along `X` at a definite
rate. -/
theorem exists_transversalField {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hΩne : Ω.Nonempty) (hΩu : Ωᶜ.Nonempty) :
    ∃ (X : ℂ → ℂ) (LX : NNReal) (M r₀ τ κ : ℝ), LipschitzWith LX X ∧ (∀ z, ‖X z‖ ≤ M) ∧
      0 < r₀ ∧ 0 < τ ∧ 0 < κ ∧
      ∀ z, |signedDist Ω z| < r₀ → ∀ t, 0 ≤ t → t ≤ τ →
        signedDist Ω z + κ * t ≤ signedDist Ω (z + t * X z) := by
  classical
  have hΩo := hL.1.1
  obtain ⟨ρ, H, K, hρ, hH, -, hch⟩ := exists_uniform_charts hb hL
  choose! c f hcf using hch
  set R : ℝ := min ρ H / 10; have hR0 : 0 < R := by positivity
  obtain ⟨T, hTsub, hTfin, hTcov⟩ := finite_cover_balls_of_compact (frontier_isCompact hb) (show 0 < R / 16 by positivity)
  set F := hTfin.toFinset
  have hFsub {p : ℂ} (hp : p ∈ F) : p ∈ frontier Ω := hTsub (by simpa [F] using hp)
  let n (p : ℂ) : ℂ := conj (c p) * Complex.I
  have hn1 {p : ℂ} (hp : p ∈ F) : ‖n p‖ = 1 := by simp [n, (hcf p (hFsub hp)).1]
  let ψ (p z : ℂ) : ℝ := max 0 (1 - ‖z - p‖ / (R / 2))
  have hψ0 (p z : ℂ) : 0 ≤ ψ p z := le_max_left _ _
  have hψ1 (p z : ℂ) : ψ p z ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
  let X (z : ℂ) : ℂ := ∑ p ∈ F, (ψ p z : ℂ) * n p
  set m : ℝ := (F.card : ℝ); have hR2 : 0 < R / 2 := by positivity
  have hXb (z : ℂ) : ‖X z‖ ≤ m := (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun p hp => by
    rw [norm_mul, hn1 hp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 p z)]; exact hψ1 p z).trans_eq (by simp [m]))
  have hXl : LipschitzWith (Real.toNNReal (m * (1 / (R / 2)))) X := LipschitzWith.of_dist_le_mul fun z y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
      show X z - X y = ∑ p ∈ F, ((ψ p z - ψ p y : ℝ) : ℂ) * n p by simp only [X, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 / (R / 2)) * ‖z - y‖) fun p hp => ?_).trans_eq (by simp [m]; ring))
    rw [norm_mul, hn1 hp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [show (1 - ‖z - p‖ / (R / 2)) - (1 - ‖y - p‖ / (R / 2)) = (‖y - p‖ - ‖z - p‖) / (R / 2) by ring, abs_div, abs_of_pos hR2, div_eq_mul_inv, one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa [show y - p - (z - p) = y - z by ring, norm_sub_rev y z] using abs_norm_sub_norm_le (y - p) (z - p)) (by positivity)
  set κ : ℝ := 1 / (2 * (K + 1)); have hK0 : (0 : ℝ) ≤ K := K.2; have hκ0 : 0 < κ := by positivity
  set τ : ℝ := R / (2 * m + 2); have hτ0 : 0 < τ := by positivity
  refine ⟨X, _, m, R / 16, τ, κ / 2, hXl, hXb, by positivity, hτ0, by positivity, fun z hz t ht0 htτ => ?_⟩
  -- Find a boundary point `q` within `R/16` of `z`
  have hseg {a b : ℂ} (ha : a ∈ Ω) (hb : b ∉ Ω) : ∃ q ∈ frontier Ω, q ∈ segment ℝ a b := by
    by_contra hno; push_neg at hno
    rcases (convex_segment a b).isPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset_closure) (fun q hq => by by_cases h1 : q ∈ interior Ω; exacts [Or.inl h1, Or.inr fun h2 => hno q ⟨h2, h1⟩ hq]) with h | h
    · exact hb (interior_subset (h (right_mem_segment ℝ a b)))
    · exact h (left_mem_segment ℝ a b) (subset_closure ha)
  obtain ⟨q, hq, hzq⟩ : ∃ q ∈ frontier Ω, ‖z - q‖ < R / 16 := by
    by_cases hzΩ : z ∈ Ω
    · rw [signedDist_of_mem hzΩ, abs_of_nonneg infDist_nonneg] at hz
      obtain ⟨y, hy, hzy⟩ := (infDist_lt_iff hΩu).mp hz; obtain ⟨q, hq, hqs⟩ := hseg hzΩ hy
      have := segment_subset_closedBall_left z y hqs; rw [mem_closedBall, dist_comm] at this; exact ⟨q, hq, by rw [← dist_eq_norm]; linarith⟩
    · rw [signedDist_of_notMem hzΩ, abs_neg, abs_of_nonneg infDist_nonneg] at hz
      obtain ⟨y, hy, hzy⟩ := (infDist_lt_iff hΩne).mp hz; obtain ⟨q, hq, hqs⟩ := hseg hy hzΩ
      have := segment_subset_closedBall_right y z hqs; rw [mem_closedBall, dist_comm y z, dist_comm q z] at this; exact ⟨q, hq, by rw [← dist_eq_norm]; linarith⟩
  obtain ⟨p₀, hp₀T, hqp₀⟩ := mem_iUnion₂.mp (hTcov hq)
  have hp₀F : p₀ ∈ F := by simpa [F] using hp₀T
  have hzp₀ : ‖z - p₀‖ < R / 4 := by
    rw [mem_ball, dist_eq_norm] at hqp₀
    linarith [show ‖z - p₀‖ ≤ ‖z - q‖ + ‖q - p₀‖ by rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _]
  have hsum : 1 / 2 ≤ ∑ p ∈ F, ψ p z := by
    have hψ₀ : 1 / 2 < ψ p₀ z := lt_max_of_lt_right (by have : ‖z - p₀‖ / (R / 2) < 1 / 2 := (div_lt_iff₀ hR2).mpr (by linarith); linarith)
    linarith [Finset.single_le_sum (f := fun p => ψ p z) (fun p _ => hψ0 p z) hp₀F]
  have hτm : t * m ≤ R / 2 := by nlinarith [show τ * m ≤ R / 2 by dsimp [τ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith]
  -- Inductively chain the signed-distance gain over `G ⊆ F`
  have hchain : ∀ G ⊆ F, signedDist Ω z + κ * t * ∑ p ∈ G, ψ p z ≤ signedDist Ω (z + (t : ℂ) * ∑ p ∈ G, (ψ p z : ℂ) * n p) := by
    intro G; induction G using Finset.induction_on with
    | empty => intro _; simp
    | insert a G ha ih =>
      intro hGF; have haF : a ∈ F := hGF (Finset.mem_insert_self a G); have hG : G ⊆ F := fun _ hx => hGF (Finset.mem_insert_of_mem hx)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rcases (hψ0 a z).eq_or_lt with h0 | hpos
      · rw [← h0]; simpa using ih hG
      set y := z + (t : ℂ) * ∑ i ∈ G, (ψ i z : ℂ) * n i
      have hyz : ‖y - z‖ ≤ R / 2 := by
        simp only [y, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        refine ((mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i hi => by
          rw [norm_mul, hn1 (hG hi), mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 i z)]; exact hψ1 i z).trans
          (by simpa [m] using Finset.card_le_card hG : ∑ _i ∈ G, (1 : ℝ) ≤ m))) ht0)).trans hτm
      have hza : ‖z - a‖ < R / 2 := by
        rcases lt_max_iff.mp hpos with h | h
        · exact absurd h (lt_irrefl 0)
        · exact (div_lt_one hR2).mp (by linarith)
      have hR_eq : R = min ρ H / 10 := rfl
      have hya : ‖y - a‖ < min ρ H / 10 := by
        have := dist_triangle y z a; simp only [dist_eq_norm] at this; rw [← hR_eq]; linarith
      have htw : t * ψ a z ≤ min ρ H / 10 := by
        have h1 : t * ψ a z ≤ t := mul_le_of_le_one_right ht0 (hψ1 a z)
        have h2 : τ ≤ R := by dsimp [τ]; rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) F.card]
        rw [← hR_eq]; linarith
      have hst := signedDist_add_le_of_chart hΩo hΩne hΩu (hcf a (hFsub haF)) (hFsub haF) hya (mul_nonneg ht0 (hψ0 a z)) htw
      have heq : y + ((t * ψ a z : ℝ) : ℂ) * n a = z + (t : ℂ) * ((ψ a z : ℂ) * n a + ∑ i ∈ G, (ψ i z : ℂ) * n i) := by dsimp [y]; push_cast; ring
      rw [heq] at hst; nlinarith [ih hG, show κ * (t * ψ a z) = t * ψ a z / (2 * (K + 1)) by dsimp [κ]; ring]
  have := hchain F Subset.rfl
  nlinarith [mul_nonneg (mul_nonneg hκ0.le ht0) (sub_nonneg.mpr hsum)]

end PolyaNeumann

end
