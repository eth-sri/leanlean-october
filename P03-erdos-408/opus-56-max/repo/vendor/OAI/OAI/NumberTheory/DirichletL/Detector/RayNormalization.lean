module

public import OAI.NumberTheory.DirichletL.Detector.RaySlots
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

namespace OAI

open Filter

open scoped ContDiff

namespace SevenEighths.ProbeRayNormalization

open ProbeRaySlots

local notation "Id" => Ideal HeckeFamily.O

theorem principalScalar_inverse_of_slot_bounds {ι } (J)
    (ell mass : ι→ℝ) (Z d eps : ℝ) (hZ : 1≤Z) (_hd : 0≤d)
    (hbudget : d*J.card≤eps) (hm : ∀i∈J,Z^(ell i/6-d)≤mass i) :
    |(Probe.principalScalar J Z (∑i∈J,ell i) mass)⁻¹|≤Z^eps := by
  have hZ0 : 0<Z := by linarith
  have hprod : Z^ ∑i∈J,(ell i/6-d) ≤∏i∈J,mass i := by
    rw [Real.rpow_sum_of_pos hZ0]
    exact Finset.prod_le_prod₀ (fun i _=>Real.rpow_nonneg hZ0.le _) hm
  have hpow : Z^(-(∑i∈J,ell i)/6)*Z^ ∑i∈J,(ell i/6-d) =Z^(-d*J.card) := by
    rw [←Real.rpow_add hZ0]
    congr 1
    rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul]
    ring
  have hl : Z^(-eps)≤|Probe.principalScalar J Z (∑i∈J,ell i) mass| := by
    calc
      _ ≤ Z^(-d*J.card) := Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
      _ = Z^(-(∑i∈J,ell i)/6)*Z^ ∑i∈J,(ell i/6-d) := hpow.symm
      _ ≤ _ := by rw [show |Probe.principalScalar J Z (∑i∈J,ell i) mass|= Z^(-(∑i∈J,ell i)/6)* ∏i∈J,mass i by
          unfold Probe.principalScalar
          rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
            abs_of_pos (Real.rpow_pos_of_pos hZ0 _),abs_of_nonneg (Finset.prod_nonneg (fun i hi=>(Real.rpow_nonneg hZ0.le _).trans (hm i hi)))]];gcongr
  rw [abs_inv]
  have hi := (inv_le_inv₀ ((Real.rpow_pos_of_pos hZ0 (-eps)).trans_le hl)
    (Real.rpow_pos_of_pos hZ0 (-eps))).mpr hl
  simpa only [Real.rpow_neg hZ0.le,inv_inv] using hi

variable (M : Id) [NeZero M]

variable (H : Subgroup (HeckeFamily.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

include hH

theorem ray_principalScalar_inverse_subpower {ι } (J)
    (S) (W : ι→ℝ→ℝ) (a b ell : ι→ℝ)
    (ha : ∀i∈J,0<a i) (hab : ∀i∈J,a i≤b i)
    (hsupp : ∀i∈J,Function.support (W i)⊆Set.Ioo (a i) (b i))
    (hW : ∀i∈J,ContDiff ℝ ∞ (W i)) (hc : ∀i∈J,HasCompactSupport (W i))
    (hp : ∀i∈J,tsupport (W i)⊆Set.Ioi 0)
    (hW0 : ∀i∈J,∀y,0≤W i y) (hWne : ∀i∈J,W i≠0) (hell : ∀i∈J,0<ell i)
    (eps : ℝ) (heps : 0<eps) :
    ∀ᶠZ : ℝ in atTop,
      |(Probe.principalScalar J Z (∑i∈J,ell i) (fun i=>
        ∑P∈pool (RayQuotient.identityClass M H) S (a i) (b i) (Z^ ell i),
          W i ((Ideal.absNorm P.val:ℝ)/ Z^ ell i)* Ideal.absNorm P.val ^(-(5/6:ℝ))))⁻¹|≤Z^eps := by
  let d : ℝ := eps/(J.card+1)
  have hd : 0<d := by positivity
  filter_upwards [by
      apply (Filter.eventually_all_finset J).mpr
      intro i hi
      have hell := (hell i hi)
      obtain ⟨c,hc0,hbound⟩ := show ∃c : ℝ,0<c ∧ ∀ᶠx : ℝ in atTop,c*x^(1/6:ℝ)/Real.log x≤ ∑P∈pool (RayQuotient.identityClass M H) S (a i) (b i) x, (W i) ((Ideal.absNorm P.val:ℝ)/x)*(Ideal.absNorm P.val:ℝ)^(-(5/6:ℝ)) by
          obtain ⟨c,hc0,hbound⟩ := RayPrimeNormalizer.eventually_lower_bound M H hH S (W i) (hW i hi) (hc i hi) (hp i hi) (hW0 i hi) (hWne i hi)
          refine ⟨c,hc0,?_⟩
          filter_upwards [hbound,eventually_gt_atTop 0] with x hx hx0
          rwa [pool_mass_eq_deleted _ _ _ (ha i hi) (hab i hi) (hsupp i hi) hx0]
      filter_upwards [(tendsto_rpow_atTop hell).eventually hbound, show ∀ᶠZ : ℝ in atTop,Z^(ell i /6-d)≤c*(Z^ ell i)^(1/6:ℝ)/Real.log (Z^ ell i) by
          filter_upwards [(isLittleO_log_rpow_atTop hd).bound (div_pos hc0 hell),eventually_gt_atTop 1] with Z hZ hZ1
          have hZ0 : 0<Z := by linarith
          have hlog := Real.log_pos hZ1
          have hzd : 0<Z^d := Real.rpow_pos_of_pos hZ0 _
          rw [Real.log_rpow hZ0,←Real.rpow_mul hZ0.le]
          apply (le_div_iff₀ (mul_pos hell hlog)).mpr
          calc
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (show ell i *Real.log Z≤c*Z^d by
                  calc
                    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hzd] using hZ) hell.le
                    _ = _ := by field_simp) (Real.rpow_nonneg hZ0.le _)
            _ = _ := by
              rw [mul_left_comm,←Real.rpow_add hZ0]
              congr 1
              ring_nf]
        with Z hZ hlog
      exact hlog.trans hZ,eventually_ge_atTop 1] with Z hmass hZ
  exact principalScalar_inverse_of_slot_bounds J ell _ Z d eps hZ hd.le (show d*J.card≤eps by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith) hmass
