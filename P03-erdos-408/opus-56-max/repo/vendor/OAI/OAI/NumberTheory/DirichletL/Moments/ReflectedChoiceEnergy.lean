module

public import OAI.NumberTheory.DirichletL.Moments.OneReflectionScaleEnergy
public import OAI.NumberTheory.DirichletL.Moments.ReflectionWeightedEnergy
public import OAI.NumberTheory.DirichletL.Moments.ReflectionRetainedLength
public import OAI.NumberTheory.DirichletL.Moments.ReflectionTailMass

public section

namespace OAI.SevenEighths.CenteredMomentReflectedChoiceEnergy

open HeckeFamily CenteredMomentSectorLocalization CenteredMomentReflectionWeightedEnergy CenteredMomentReflectedTruncation CenteredMomentReflectionDeletion CenteredMomentReflectionTailMass CenteredMomentNaturalPrimitive Filter

theorem eventually_natural_choice_geometry (C xi : ℝ) (hC : 0<C) (hxi : 0<xi) :
    ∀ᶠ Z : ℝ in atTop,1<Z ∧ ∀(χ ψ : Character)(M a : ℝ),
      ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm →
      (χ.modulus.absNorm:ℝ)≤C*Z^M →
      let S := redundantSet χ.modulus ψ.modulus
      ∀u : Index S,
      let Y := (ψ.modulus.absNorm:ℝ)*(Ideal.absNorm (∏P∈u.1.1.val,P):ℝ)/(Z^a*CenteredMomentReflectionDeletion.norm u.1.2.val)
      ∀hY : 0<Y,u.2∈retainedAnnuli (Z^(xi/4)) Y hY →
      1≤dyadicScale u.2*Y ∧
      0≤Real.log (dyadicScale u.2*Y) ∧
      Real.log (dyadicScale u.2*Y)≤(M-a+xi)*Real.log Z := by
  filter_upwards [show ∀ᶠ Z : ℝ in atTop,1<Z ∧ ∀(M a Q R d h : ℝ), 0<Q → 0<d → Q*R≤C*Z^M → d≤R → 1≤h → ∀n : ℤ,∀hY : 0<Q*d/(Z^a*h), n∈retainedAnnuli (Z^(xi/4)) (Q*d/(Z^a*h)) hY → 1≤dyadicScale n*(Q*d/(Z^a*h)) ∧ 0≤Real.logb Z (1*(dyadicScale n*(Q*d/(Z^a*h)))) ∧ Real.logb Z (1*(dyadicScale n*(Q*d/(Z^a*h))))≤M-a+xi by
      filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_rpow_atTop (show 0<xi/2 by linarith)).eventually
            (eventually_ge_atTop (1*C)), (tendsto_rpow_atTop (show 0<xi/4 by linarith)).eventually
            (eventually_ge_atTop (4:ℝ))] with Z hZ hconst h4
      refine ⟨hZ,?_⟩
      intro M a Q R d h hQ hd hcap hdR hh n hY hn
      have hz : 0<Z := zero_lt_one.trans hZ
      have hlo := show 1≤dyadicScale n*(Q * d / (Z ^ a * h)) by
          obtain ⟨hr,q,hq,hne⟩ := (retainedAnnuli_mem (Z ^ (xi / 4)) (Q * d / (Z ^ a * h)) hY n).mp hn
          have hh := mul_le_mul_of_nonneg_right (hq.trans ((dyadicWeight_support n hne).2.le)) hY.le
          grind
      have hb : 1≤1*(dyadicScale n*(Q*d/(Z^a*h))) := by
        nlinarith
      refine ⟨hlo,Real.logb_nonneg hZ hb,?_⟩
      apply (Real.logb_le_iff_le_rpow hZ (zero_lt_one.trans_le hb)).mpr
      calc
        _≤1*(C*Z^(M-a+xi/2)) := mul_le_mul_of_nonneg_left (show dyadicScale n *(Q*d/(Z^a*h))≤C*Z^(M-a+xi/2) by
            have _hC := hC.le
            have hQ := hQ.le
            have hd := hd.le
            have _hs := (dyadicScale_pos n).le
            have hsmax : dyadicScale n ≤Z^(xi/2) := (by
                  calc
                    _≤4*Z^(xi/4) := retained_scale_le _ n ((retainedAnnuli_mem _ _ hY n).mp hn).1
                    _≤Z^(xi/4)*Z^(xi/4) := mul_le_mul_of_nonneg_right h4 (by positivity)
                    _=Z^(xi/2) := by rw [←Real.rpow_add hz];ring)
            have hz : 0<Z := zero_lt_one.trans hZ
            have hn : 0<Z^a := Real.rpow_pos_of_pos hz _
            calc
              _≤_ := mul_le_mul hsmax (by
                  calc
                    _≤_ := div_le_div_of_nonneg_left (mul_nonneg hQ hd) hn (by nlinarith)
                    _≤_ := div_le_div_of_nonneg_right (show Q*d≤C*Z^M by nlinarith) hn.le) (by positivity) (by positivity)
              _=_ := by
                rw [Real.rpow_add hz,Real.rpow_sub hz]
                ring) (by linarith)
        _= 1*C *Z^(M-a+xi/2) :=by ring
        _≤Z^(xi/2)*Z^(M-a+xi/2) :=mul_le_mul_of_nonneg_right hconst (by positivity)
        _=Z^(M-a+xi) :=by rw [←Real.rpow_add hz];ring] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro χ ψ M a hcap hmod
  dsimp only
  intro u hY hu
  have hS := redundantSet_prime χ.modulus ψ.modulus
  have hh := hZ.2 M a _ _ _ _ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ψ.modulus_ne_bot)) (subset_product_norm_pos u.1.1.val
        (fun P hP=>hS P ((Finset.mem_powerset.mp u.1.1.property) hP))) (by
      exact (show (ψ.modulus.absNorm:ℝ)*(Ideal.absNorm (redundantIdeal χ.modulus ψ.modulus):ℝ)≤(χ.modulus.absNorm:ℝ) by exact_mod_cast hcap).trans hmod)
    (subset_norm_le _ _ hS (Finset.mem_powerset.mp u.1.1.property))
    (restoration_norm_one _ u.1.2) u.2 hY hu
  simp only [one_mul] at hh
  refine ⟨hh.1,Real.log_nonneg hh.1,?_⟩
  have hlog := hh.2.2
  rw [Real.logb] at hlog
  exact (div_le_iff₀ (Real.log_pos hZ.1)).mp hlog
