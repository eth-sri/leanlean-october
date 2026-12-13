module

public import ImprovedExponents.Cost8X.Dominated
public import ImprovedExponents.Optimum.PerCBasic
public import ImprovedExponents.Pipeline.Fits
import all ThreeSumApsp.Sec4.Corollary31

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Real Finset

open private levelsOf_le from ThreeSumApsp.Sec4.Corollary31

noncomputable def cost8P (L m t N : ℕ) : ℝ :=
  (L : ℝ) * (m : ℝ) * tailX L m t * (N : ℝ) ^ 2
    + (N : ℝ) * (L : ℝ) * (27 / 2 * (M L m : ℝ) / (1 - rho L m)) / sqrtKN0 L m

theorem encodingP_eq {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    (N : ℝ) * (L : ℝ) * (27 / 2 * (M L m : ℝ) / (1 - rho L m)) / sqrtKN0 L m
      = 27 / 2 * (N : ℝ) * ((L : ℝ) * sqrtKN0 L m) / (1 - rho L m) := by
  have hs := (sqrtKN0_pos hmL).ne'
  rw [← sqrtKN0_sq]; field_simp

theorem eq_10P {c γ ε : ℝ} (hc : 10 < c) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε : ε < RcP c γ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ D₀ N : ℕ, 4 ^ (m - 1) < D₀ → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
      (D m : ℝ) ^ γ * ((levelsOf c m : ℝ) * sqrtKN0 (levelsOf c m) m) ≤ (N : ℝ) := by
  have hlog4 := log_four_pos
  have hden := thinR_den_pos (basePruned_pos (c := c) (by linarith)) hγ
  set G : ℝ := log 4 / ε with hGdef
  have hG : basePruned c + γ * log 4 < G := by
    rw [hGdef, lt_div_iff₀ hε0]; linarith [(lt_div_iff₀ hden).1 hε]
  set B : ℝ := (basePruned c + (G - γ * log 4)) / 2 with hB
  set η : ℝ := G - γ * log 4 - B with hηdef
  have hB1 : basePruned c < B := by rw [hB]; linarith
  have hη : 0 < η := by rw [hηdef, hB]; linarith
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.eventually_nhds_iff.1
    ((basePruned_continuousOn.continuousAt (Ioi_mem_nhds hc)).eventually (gt_mem_nhds hB1))
  refine ⟨max 1 (max ⌈1 / δ₀⌉₊ ⌈2 * (c + 1) * exp G / η ^ 2⌉₊), fun m hm D₀ N hgt hthin => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmδ : 1 / δ₀ ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hmη : 2 * (c + 1) * exp G / η ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hLge : c * m ≤ (levelsOf c m : ℝ) := Nat.le_ceil _
  have hLlt : (levelsOf c m : ℝ) < c * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmL : m < levelsOf c m := by exact_mod_cast (by nlinarith : (m : ℝ) < levelsOf c m)
  have hbase : basePruned ((levelsOf c m : ℝ) / m) < B := by
    refine hnear (by rw [Real.dist_eq, abs_lt]; constructor <;>
      [skip; rw [sub_lt_iff_lt_add, div_lt_iff₀ hm0]] <;>
      nlinarith [(div_le_iff₀ hδ₀).1 hmδ, (le_div_iff₀ hm0).2 hLge])
  have hsqrt : sqrtKN0 (levelsOf c m) m ≤ exp ((m : ℝ) * B) :=
    (sqrtKN0_le_exp hm1 hmL).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hbase.le hm0.le))
  have hN : exp (((m : ℝ) - 1) * G) ≤ (N : ℝ) := by
    have h := Corollary31.hypothesis hm1 hε0 hgt hthin
    rwa [rpow_def_of_pos (by norm_num),
      show log 4 * (((m : ℝ) - 1) / ε) = ((m : ℝ) - 1) * (log 4 / ε) by ring] at h
  have hexp : (c + 1) * m * exp G ≤ exp ((m : ℝ) * η) := by
    have hq := quadratic_le_exp_of_nonneg (mul_nonneg hm0.le hη.le)
    nlinarith [(div_le_iff₀ (pow_pos hη 2)).1 hmη, mul_nonneg hm0.le hη.le]
  calc (D m : ℝ) ^ γ * ((levelsOf c m : ℝ) * sqrtKN0 (levelsOf c m) m)
      ≤ exp (γ * ((m : ℝ) * log 4)) * ((c + 1) * m * exp ((m : ℝ) * B)) := by
        rw [cast_D_rpow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (levelsOf_le hc hm1) hsqrt (sqrtKN0_pos hmL.le).le (by positivity))
          (exp_pos _).le
    _ = (c + 1) * m * exp G * exp ((m : ℝ) * (B + γ * log 4) - G) := by
        rw [show exp (γ * ((m : ℝ) * log 4)) * ((c + 1) * m * exp ((m : ℝ) * B)) =
          (c + 1) * m * (exp (γ * ((m : ℝ) * log 4)) * exp ((m : ℝ) * B)) by ring,
          mul_assoc ((c + 1) * m), ← exp_add, ← exp_add]
        congr 2; ring
    _ ≤ exp ((m : ℝ) * η) * exp ((m : ℝ) * (B + γ * log 4) - G) :=
        mul_le_mul_of_nonneg_right hexp (exp_pos _).le
    _ = exp (((m : ℝ) - 1) * G) := by rw [← exp_add]; congr 1; ring
    _ ≤ (N : ℝ) := hN

theorem costsP {c θ γ ε : ℝ} (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) (hγ0 : 0 ≤ γ)
    (hγ : γ < gammaX c θ) (hε0 : 0 < ε) (hε : ε < RcP c γ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ D₀ N m : ℕ, 2 ≤ D₀ → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
      m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊ → m₀ ≤ m →
      sqrtKN0 (levelsOf c m) m ≤ N ∧
      cost8P (levelsOf c m) m (switchOf θ m) N
        ≤ C * ((N : ℝ) ^ 2 * Real.log (D₀ : ℝ) ^ 2 / (D₀ : ℝ) ^ γ) ∧
      costQuery (levelsOf c m) m (switchOf θ m) ≤ C * ((D₀ : ℝ) ^ qOf θ * Real.log (D₀ : ℝ)) := by
  obtain ⟨m₀, heq10⟩ := eq_10P hc hγ0 hε0 hε
  have h10 (p : Sizes) (hp : p.Corollary31 ε m₀) :
      (D p.m : ℝ) ^ γ * ((levelsOf c p.m : ℝ) * sqrtKN0 (levelsOf c p.m) p.m) ≤ p.N :=
    heq10 p.m hp.large p.D₀ p.N hp.setUp.gt hp.thin
  have hρ := rhoC_lt_one hc
  have hboxes : Dominated (Sizes.Corollary31 ε m₀)
      (fun p => (levelsOf c p.m : ℝ) * p.m * tailX (levelsOf c p.m) p.m (switchOf θ p.m)
        * (p.N : ℝ) ^ 2)
      fun p => (D p.m : ℝ) ^ (-γ) * Real.log (D p.m) ^ 2 * (p.N : ℝ) ^ 2 :=
    ((first_termX hc hθ0.le (by linarith) hγ).comp Sizes.m fun _ hp => hp.setUp.m_pos).mul_right
      fun _ _ => sq_nonneg _
  have henc : Dominated (Sizes.Corollary31 ε m₀)
      (fun p => (p.N : ℝ) * (levelsOf c p.m : ℝ)
        * (27 / 2 * (M (levelsOf c p.m) p.m : ℝ) / (1 - rho (levelsOf c p.m) p.m))
        / sqrtKN0 (levelsOf c p.m) p.m)
      fun p => (D p.m : ℝ) ^ (-γ) * Real.log (D p.m) ^ 2 * (p.N : ℝ) ^ 2 := by
    refine .of_le_const_mul (C := 27 / 2 / (1 - rhoC c))
      (div_nonneg (by norm_num) (sub_pos.2 hρ).le) fun p hp => ?_
    have hm1 := hp.setUp.m_pos
    have hmL : p.m ≤ levelsOf c p.m := by have := ten_mul_le_levelsOf hc p.m; omega
    have hrho := Corollary31.rho_lt hc p.m
    have hLs : (levelsOf c p.m : ℝ) * sqrtKN0 (levelsOf c p.m) p.m ≤ (D p.m : ℝ) ^ (-γ) * p.N := by
      rw [rpow_neg (cast_D_pos p.m).le, inv_mul_eq_div,
        le_div_iff₀ (rpow_pos_of_pos (cast_D_pos p.m) γ), mul_comm]
      exact h10 p hp
    have hlog : (1 : ℝ) ≤ Real.log (D p.m) ^ 2 :=
      one_le_pow₀ ((Nat.one_le_cast.2 hm1).trans (cast_le_log_cast_D p.m))
    rw [encodingP_eq hmL]
    refine (div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (sqrtKN0_pos hmL).le))
      (sub_pos.2 hρ) (by linarith)).trans <|
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLs (by positivity))
        (sub_pos.2 hρ).le).trans ?_
    rw [show 27 / 2 * (p.N : ℝ) * ((D p.m : ℝ) ^ (-γ) * p.N) / (1 - rhoC c) =
      27 / 2 / (1 - rhoC c) * ((D p.m : ℝ) ^ (-γ) * 1 * (p.N : ℝ) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _))
      (div_nonneg (by norm_num) (sub_pos.2 hρ).le)
  have hpre : Dominated (Sizes.Corollary31 ε m₀)
      (fun p => cost8P (levelsOf c p.m) p.m (switchOf θ p.m) p.N)
      fun p => (p.N : ℝ) ^ 2 * Real.log p.D₀ ^ 2 / (p.D₀ : ℝ) ^ γ :=
    ((hboxes.add henc).trans (((padded_le (-γ) 2).mono_dom fun _ hp => hp.setUp).mul_right
      fun _ _ => sq_nonneg _)).congr (fun _ _ => rfl) fun _ _ => by
      rw [Real.rpow_neg (Nat.cast_nonneg _)]; ring
  have hquery : Dominated (Sizes.Corollary31 ε m₀)
      (fun p => costQuery (levelsOf c p.m) p.m (switchOf θ p.m))
      fun p => (p.D₀ : ℝ) ^ qOf θ * Real.log p.D₀ :=
    (((Corollary31.query_cost hc hθ0 hθ1).comp Sizes.m fun _ hp => hp.m_pos).trans
      (by simpa only [pow_one] using padded_le (qOf θ) 1)).mono_dom fun _ hp => hp.setUp
  obtain ⟨C, hC, hboth⟩ := hpre.exists_const_and hquery
    (fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    fun p hp => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (Nat.one_le_cast.2 (one_le_two.trans hp.setUp.two_le)))
  refine ⟨C, m₀, hC, fun D₀ N m hD hDN hm hm₀ => ?_⟩
  have hp : Sizes.Corollary31 ε m₀ ⟨D₀, N, m⟩ := ⟨⟨hD, hm⟩, hDN, hm₀⟩
  have hm1 : 1 ≤ m := hp.setUp.m_pos; have hL10 := ten_mul_le_levelsOf hc m
  have hs := (sqrtKN0_pos (by omega : m ≤ levelsOf c m)).le
  have hL1 : (1 : ℝ) ≤ (levelsOf c m : ℝ) := by exact_mod_cast (by omega : 1 ≤ levelsOf c m)
  exact ⟨(le_mul_of_one_le_left hs hL1).trans <|
    (le_mul_of_one_le_left (mul_nonneg (by positivity) hs)
      (Real.one_le_rpow (one_le_cast_D m) hγ0)).trans (h10 ⟨D₀, N, m⟩ hp),
    hboth ⟨D₀, N, m⟩ hp⟩

end ImprovedExponents
