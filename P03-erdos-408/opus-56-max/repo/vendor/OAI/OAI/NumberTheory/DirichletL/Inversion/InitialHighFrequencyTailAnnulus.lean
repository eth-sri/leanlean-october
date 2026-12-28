module

public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailGeometry

public section

namespace OAI.SevenEighths.InverseInitialHighFrequencyTail

open InverseInitialProfile

theorem actual_annulus_high_gate
    (Z D m B θ H η τ b C d v n₁ n₂ hnorm : ℝ)
    (hZ : 1≤Z) (hη : 0≤η) (hb : 0<b) (hd : 0<d) (hv : 0<v)
    (hn₁ : 0<n₁) (hn₂ : 0<n₂)
    (hC : Z^B/4≤C) (hdiv : d≤Z^θ) (hfreq : Z^H/4≤hnorm)
    (h₁ : C*v*n₁≤b*Z^D) (h₂ : C*v*n₂≤b*Z^D)
    (hfixed : 64*b^2≤Z^η) (hhigh : 4*η+τ≤radialCenter m H θ D B) :
    Z^τ≤ Z^m/(d*v^2*n₁*n₂) *hnorm := by
  have hz := zero_lt_one.trans_le hZ
  apply le_trans _ (show Z^ radialCenter m H θ D B /(64*b^2) ≤ Z^m/(d*v^2*n₁*n₂) *hnorm by
      have hh : 0≤hnorm := (show 0≤Z^H/4 by positivity).trans hfreq
      have he : Z^m*(Z^B)^2*Z^H/(Z^θ*(Z^D)^2)=Z^ radialCenter m H θ D B := by
        simp only [pow_two]
        rw [←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz,
          ←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_sub hz]
        congr 1
        unfold radialCenter
        ring
      calc
        _ = Z^m*(Z^B/4)^2*(Z^H/4)/(Z^θ*(b*Z^D)^2) := by
          grind
        _ ≤ Z^m*C^2*hnorm/(d*(b*Z^D)^2) := by gcongr
        _ = Z^m*C^2/(d*(b*Z^D)^2) *hnorm := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (correlated_scale_lower (Z^m) C d v n₁ n₂ (b*Z^D)
              (by positivity) ((show 0<Z^B/4 by positivity).trans_le hC) hd hv hn₁ hn₂ (by positivity) h₁ h₂) hh)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _≤_ := mul_le_mul_of_nonneg_left hfixed (by positivity)
    _ = _ := (Real.rpow_add hz τ η).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
