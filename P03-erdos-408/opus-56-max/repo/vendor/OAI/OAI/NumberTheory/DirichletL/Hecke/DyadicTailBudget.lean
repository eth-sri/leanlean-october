module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicReflectedPointwise

public section

namespace OAI.SevenEighths.HeckeDyadic

theorem exists_external_tail_order (τ B p : ℝ) (hτ : 0<τ) :
    ∃ n : ℕ, ∀ Z : ℝ, 1≤Z → Z^B/(1+Z^τ)^n≤Z^p := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-p)/τ)
  refine ⟨n,?_⟩
  intro Z hZ
  have hZp := lt_of_lt_of_le zero_lt_one hZ
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (show B≤p+τ*n by
        nlinarith [(div_lt_iff₀ hτ).mp hn])
    _ = Z^p*(Z^τ)^n := by
      rw [Real.rpow_add hZp,Real.rpow_mul hZp.le,Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hZp.le _) (by linarith) n)
      (Real.rpow_nonneg hZp.le _)

theorem constant_absorbed_eventually (C ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Z : ℝ in Filter.atTop, C≤Z^ε := (tendsto_rpow_atTop hε).eventually (Filter.eventually_ge_atTop C)

theorem uniform_external_tail_order (τ dmax B R : ℝ)
    (hτ : 0<τ) (_hdmax : 0≤dmax) (hB : 0≤B) (hR : 0≤R) :
    ∃ n, ∀ Z d p, 1≤Z → 0≤d → d≤dmax → -R≤p →
      (Z^d)^B/(1+Z^τ/2)^n≤(2 : ℝ)^n*(Z^d)^p := by
  obtain ⟨n,hn⟩ := exists_external_tail_order τ _ _ hτ
  refine ⟨n,?_⟩
  intro Z d p hZ hd hd' hp
  have hZp := lt_of_lt_of_le zero_lt_one hZ
  calc
    _ ≤ _ :=
      div_le_div₀ (by positivity) (show (Z^d)^B≤Z^(dmax*B) by
          rw [←Real.rpow_mul hZp.le]
          gcongr) (by positivity) (show ((1+Z^τ)/2)^n≤(1+Z^τ/2)^n from pow_le_pow_left₀ (by positivity) (by linarith) n)
    _ = _ := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hn Z hZ) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (show Z^(-dmax*R)≤(Z^d)^p by
        rw [←Real.rpow_mul hZp.le]
        apply Real.rpow_le_rpow_of_exponent_le hZ
        nlinarith) (by positivity)
