module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeAmplitudeScale
public import OAI.NumberTheory.DirichletL.Hecke.PrimeScale

@[expose] public noncomputable section

namespace OAI

open Filter Set

open scoped ContDiff

namespace SevenEighths.HeckePrimeAmplitudeActual

open HeckeFamily HeckePrimeRay HeckePrimeAmplitudeBins

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem ray_amplitude_bins (W) (A B) (hA : 0<A)
    (hWs : Function.support W⊆Icc A B) (hW : ContDiff ℝ ∞ W)
    (R dmin dmax rmin τ ε e κ η mesh σmin σmax : ℝ)
    (hR : 0≤R) (hdmin : 0<dmin) (hdmax : 0≤dmax) (hrmin : 0<rmin)
    (hτ : 0<τ) (hε : 0<ε) (he : 0<e) (he' : e<1/1000)
    (hκ : 0<κ) (hη : 0≤η) (hmesh : 0<mesh)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε<rmin*mesh) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin≤d → d≤dmax → 2≤Z^d → 2<Z^τ →
    ∀ (χ : Character) (hχ : ∀ θ : RayQuotient.Characters M H,
      (twistedFamily M H hH χ θ).residue≠1) (a : ℝ) (i : ℕ),
      51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum (twistedFamily M H hH χ) hχ (3*(i+1 : ℕ)*Z^τ)<a+2*e →
    ∀ r σ freq : ℝ, rmin≤r → r≤R → σmin≤σ → σ≤σmax →
      (∀ θ : RayQuotient.Characters M H,(twistedFamily M H hH χ θ).modulus.absNorm≤Z^d) →
      |freq|+Z^τ/2≤(3*i+2 : ℕ)*Z^τ → (3+(3*i+2 : ℕ)*Z^τ)^2≤(Z^d)^η →
    let Q := rayPrimePolynomial M H χ W B ((Z^d)^r) σ freq
    let g := amplitude ((Z^d)^r) (a-1/2) mesh Q
    0≤g ∧ g≤a-1/2 ∧ g∈labels (a-1/2) mesh ∧
      ‖Q‖≤((Z^d)^r)^(g+mesh) ∧ (0<g → (Z^d)^(2*r*g)≤‖Q‖^2) := by
  obtain ⟨C,hC,hbound⟩ := ray_prime_bin_bound M H hH W A B hA hWs hW
    R dmax τ ε e κ η σmin σmax hR hdmax hτ hε he he' hκ hη hbudget
  filter_upwards [show ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin≤d → ∀ r cap : ℝ, rmin≤r → 0≤cap → ∀ Q : ℂ, ‖Q‖≤C*(Z^d)^(cap*r+ε) → 0≤amplitude ((Z^d)^r) cap mesh Q ∧ amplitude ((Z^d)^r) cap mesh Q≤cap ∧ amplitude ((Z^d)^r) cap mesh Q∈labels cap mesh ∧ ‖Q‖≤((Z^d)^r)^(amplitude ((Z^d)^r) cap mesh Q+mesh) ∧ (0<amplitude ((Z^d)^r) cap mesh Q → (Z^d)^(2*r*amplitude ((Z^d)^r) cap mesh Q)≤‖Q‖^2) by
      filter_upwards [show ∀ᶠ Z : ℝ in atTop, ∀ d r cap : ℝ, dmin≤d → rmin≤r → C*(Z^d)^(cap*r+ε)≤((Z^d)^r)^(cap+mesh) by
          have hh := HeckeDyadic.constant_absorbed_eventually C (dmin*(rmin*mesh-ε))
            (mul_pos hdmin (by linarith))
          filter_upwards [hh,eventually_ge_atTop (1 : ℝ)] with Z hC hZ
          intro d r cap hd' hr'
          have hZp : 0<Z := by linarith
          have hU : 0<Z^d := Real.rpow_pos_of_pos hZp _
          have hgr : rmin*mesh-ε≤r*mesh-ε := by nlinarith
          have hexp : dmin*(rmin*mesh-ε)≤d*(r*mesh-ε) :=
            by nlinarith
          calc
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (show C≤(Z^d)^(r*mesh-ε) by
                  apply hC.trans
                  rw [←Real.rpow_mul hZp.le]
                  gcongr) (Real.rpow_nonneg hU.le _)
            _ = _ := by
              rw [←Real.rpow_add hU,←Real.rpow_mul hU.le]
              congr 1
              ring,
        eventually_gt_atTop 1] with Z hallow hZ
      intro d hd' r cap hr' hcap Q hQ
      have hU := Real.one_lt_rpow hZ (hdmin.trans_le hd')
      have hb := amplitude_bounds ((Z^d)^r) cap mesh Q hcap
      exact ⟨hb.1,hb.2,amplitude_mem_labels _ cap mesh Q hmesh,
        by
            have hP := (Real.one_lt_rpow hU (hrmin.trans_le hr'))
            have hbound := (hQ.trans (hallow d r cap hd' hr'))
            by_cases hQ : Q=0
            · subst Q
              simp only [norm_zero,amplitude,ite_true,zero_add]
              positivity
            have hl := Real.log_pos hP
            let n : ℤ := ⌊Real.log ‖Q‖/(mesh*Real.log ((Z ^ d) ^ r))⌋
            by_cases hc : cap≤max 0 (mesh*n)
            · simpa [amplitude,hQ,n,min_eq_left hc] using hbound
            · rw [show amplitude ((Z ^ d) ^ r) cap mesh Q=max 0 (mesh*n) by
                  simp only [amplitude,ite_eq_right hQ]
                  grind]
              apply (Real.le_rpow_iff_log_le (norm_pos_iff.mpr hQ) (by linarith)).mpr
              nlinarith [(div_lt_iff₀ (mul_pos hmesh hl)).mp (show Real.log ‖Q‖/(mesh*Real.log ((Z ^ d) ^ r))<n+1 from Int.lt_floor_add_one _), mul_le_mul_of_nonneg_right (le_max_right 0 (mesh*n)) hl.le],
        squared_spike (Z^d) r cap mesh Q hU (hrmin.trans_le hr') hmesh⟩, HeckePrimeScale.log_scale_eventually dmin rmin
        (2*(|Real.log A|+|Real.log B|)+1) hdmin hrmin,eventually_ge_atTop 1] with Z hb hl hZ
  intro d hd hd' hU hT χ hχ a i ha ha' hmax r σ freq hr hr' hσ hσ' hQ hf ht
  exact hb d hd r _ hr (by linarith) _ (hbound Z d hZ (hdmin.trans_le hd).le hd' hU hT χ hχ a i
        ha ha' hmax r σ freq (hrmin.trans_le hr).le hr' hσ hσ' (hl d r hd hr) hQ hf ht)
