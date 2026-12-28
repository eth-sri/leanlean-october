module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorSaturation

public section

namespace OAI

open Filter

namespace SevenEighths.HeckeDetectorDyadicGeometry

open HeckeDyadic

lemma uniform_power_allowance (C p dmin α : ℝ) (hα : 0≤α) (hgap : p<dmin*α) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin≤d → C*Z^p≤(Z^d)^α := by
  filter_upwards [constant_absorbed_eventually C (dmin*α-p) (by linarith),eventually_ge_atTop 1] with Z hC hZ d hd
  have hZp : 0<Z := by linarith
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hZp.le _)
    _ = _ := by rw [←Real.rpow_add hZp]; simp
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (mul_le_mul_of_nonneg_right hd hα)
    _ = _ := Real.rpow_mul hZp.le _ _

lemma uniform_scale_threshold (dmin A : ℝ) (hd : 0<dmin) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin≤d → A≤Z^d := by
  filter_upwards [constant_absorbed_eventually A dmin hd,eventually_ge_atTop 1] with Z hA hZ d hd'
  exact hA.trans (Real.rpow_le_rpow_of_exponent_le hZ hd')

lemma uniform_zero_height (dmin τ) (I) (hgap : τ<dmin/2) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin≤d →
      ∀ i : ℕ, i≤I → (3*i : ℕ)*Z^τ≤(Z^d)^(1/2 : ℝ) := by
  have hh := uniform_power_allowance (3*I) τ dmin (1/2) (by norm_num) (by linarith)
  filter_upwards [hh,eventually_ge_atTop 1] with Z hZ hZ1 d hd i hi
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast by omega) (Real.rpow_nonneg (by linarith) _)).trans (hZ d hd)

lemma uniform_height_budget (dmin τ η) (I) (hτ : 0≤τ)
    (hη : 0≤η) (hgap : 4*τ<dmin*η) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin≤d →
      ∀ i : ℕ, i≤I → (3+(3*i+2 : ℕ)*Z^τ)^4≤(Z^d)^η := by
  filter_upwards [uniform_power_allowance ((3*I+5)^4*16) _ dmin η hη hgap,eventually_ge_atTop 1] with Z hZ hZ1 d hd i hi
  have hT : 1≤Z^τ := Real.one_le_rpow hZ1 hτ
  calc
    _ ≤ _ := by
        have hi' : (i : ℝ)≤I := by exact_mod_cast hi
        have hlin : 3+(3*i+2 : ℕ)* Z^τ ≤(3*(I : ℝ)+5)*(1+ Z^τ) := by
          push_cast
          nlinarith
        calc
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hlin 4
          _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (show (1+Z^τ)^4≤16*Z^(4*τ) by
        calc
          _ ≤ (2*Z^τ)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = _ := by
            have he : (Z^τ)^4=Z^(4*τ) := by
              rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤Z)]
              ring
            grind) (by positivity)
    _ = _ := by ring
    _ ≤ _ := hZ d hd

lemma uniform_fourier_allowance (dmax τ : ℝ) (hdmax : 0<dmax) (hτ : 0<τ) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0≤d → d≤dmax →
      2*Real.pi*(Z^d)^(τ/(2*dmax))≤Z^τ/2 := by
  have hh := constant_absorbed_eventually (4*Real.pi) (τ/2) (by linarith)
  filter_upwards [hh,eventually_ge_atTop (1 : ℝ)] with Z hC hZ d hd hd'
  have hZp : 0<Z := by linarith
  have hh := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hZp.le (τ/2))
  rw [show Z^(τ/2)*Z^(τ/2)=Z^τ by
      rw [←Real.rpow_add hZp]
      simp] at hh
  have hpi := mul_le_mul_of_nonneg_left (show (Z^d)^(τ/(2*dmax))≤Z^(τ/2) by
      rw [←Real.rpow_mul hZp.le]
      apply Real.rpow_le_rpow_of_exponent_le hZ
      have hm := mul_le_mul_of_nonneg_right hd' (show 0≤τ/(2*dmax) by positivity)
      have he : dmax*(τ/(2*dmax))=τ/2 := by field_simp
      rwa [he] at hm) (show 0≤2*Real.pi by positivity)
  nlinarith
