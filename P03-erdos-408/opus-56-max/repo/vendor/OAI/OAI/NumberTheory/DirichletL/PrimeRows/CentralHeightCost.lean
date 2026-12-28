module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralTargetCost
public import OAI.NumberTheory.DirichletL.PrimeRows.CubeScale

public section

namespace OAI

open Filter

namespace SevenEighths.ProbeHighRowFamily

theorem cube_height_power_eventually (n) (τ p loss : ℝ)
    (hτ : 0<τ) (hp : 0≤p) (hgap : τ*p<loss) :
    ∀ᶠ Z : ℝ in atTop,∀i,i≤n → (3+(3*i+2:ℕ)*Z^τ)^p≤Z^loss := by
  filter_upwards [HeckeDyadic.constant_absorbed_eventually ((3*n+5)^p)
        (loss-τ*p) (by linarith),eventually_ge_atTop 1] with Z hC hZ
  intro i hi
  have hZp := zero_lt_one.trans_le hZ
  have hpow : 1≤Z^τ := Real.one_le_rpow hZ hτ.le
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi
  have hx : 3+(3*i+2:ℕ)*Z^τ≤(3*(n:ℝ)+5)*Z^τ := by push_cast;nlinarith
  calc
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hx hp
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hZp.le _),←Real.rpow_mul hZp.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hZp.le _)
    _ = Z^loss := by rw [←Real.rpow_add hZp];simp
