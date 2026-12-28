module

public import OAI.NumberTheory.DirichletL.Moments.FirstAnnularEnergy
public import OAI.NumberTheory.DirichletL.Moments.AmplifiedRetainedRadius

public section

namespace OAI.SevenEighths.CenteredMomentFirstAnnularGeometry

open CenteredMomentSectorLocalization CenteredMomentFirstAnnularMajorant CenteredMomentGaussEnergy CanonicalQuadraticSieve

local notation "O"=>HeckeFamily.O

lemma bands_log_cap (H Z A)(hH:0<H)(hZ:1<Z)(hcap:8*H≤Z^A)
    (j)(hj:j∈bands H):Real.logb Z (dyadicScale j)≤A :=by
  rw [←show Real.logb Z (Z^A)=A from Real.logb_rpow (by positivity) (ne_of_gt hZ)]
  exact Real.logb_le_logb_of_le hZ (dyadicScale_pos j) ((bands_scale H hH j hj).2.trans hcap)

theorem common_bound_auto {α }(S)(a:α→O)
    (ha:∀i,Supported (Ideal.span {a i}))(c:α→ℂ)(H B)(hH:0<H)
    (hb:∀j∈bands H, ∑' z : O, dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2 ≤B):
    (gaussEnergy S a ha c profile H).re≤7*B :=by
  obtain ⟨j,hj⟩:=show (bands H).Nonempty by
      by_contra hn
      have hp:=weighted_partition H (H/2) hH
      rw [show H/2 /H= 1/2 by field_simp,profile_one _ (by norm_num) (by norm_num),Finset.not_nonempty_iff_eq_empty.mp hn] at hp
      norm_num at hp
  apply (show (gaussEnergy S a ha c profile H).re≤ ∑j∈bands H,∑'z:O,dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2 by
      rw [show (gaussEnergy S a ha c profile H).re= ∑j∈bands H,∑'z:O,dyadicWeight j (normValue z)* (‖gaussPolynomial S a ha c z‖^2*(profile (normValue z/H)).re) by
          have hj (j:ℤ):Summable (fun z=>dyadicWeight j (normValue z)*
              (‖gaussPolynomial S a ha c z‖^2*(profile (normValue z/H)).re)):=by
            apply (show Summable (fun z:O=>‖gaussPolynomial S a ha c z‖^2*(profile (normValue z/H)).re) by simpa only [normValue_eq_embedding] using (OAI.SevenEighths.CenteredMomentSmoothedWindowEnergy.gaussEnergy_hasSum_re S a ha c profile H hH).summable).of_nonneg_of_le
            · intro z
              exact mul_nonneg (dyadicWeight_bounds j _).1 (mul_nonneg (sq_nonneg _) (profile_nonneg _))
            · intro z
              exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (profile_nonneg _)) (dyadicWeight_bounds j _).2
          have he (z:O):‖gaussPolynomial S a ha c z‖^2*(profile (normValue z/H)).re=
              ∑j∈bands H,dyadicWeight j (normValue z)*
                (‖gaussPolynomial S a ha c z‖^2*(profile (normValue z/H)).re):=by
            rw [←Finset.sum_mul]
            calc
              _=‖gaussPolynomial S a ha c z‖^2*
                  ((∑j∈bands H,dyadicWeight j (normValue z))*(profile (normValue z/H)).re):=by
                rw [←weighted_partition H (normValue z) hH]
              _=_:=by ring
          rw [←(OAI.SevenEighths.CenteredMomentSmoothedWindowEnergy.gaussEnergy_hasSum_re S a ha c profile H hH).tsum_eq]
          simp_rw [←normValue_eq_embedding]
          calc
            _ = _ :=
              tsum_congr he
            _ = _ := Summable.tsum_finsetSum (fun j _=>hj j)]
      apply Finset.sum_le_sum
      intro j hj
      have hs:=show Summable (fun z:O=>dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2) by
          have hs:=OAI.SevenEighths.CenteredMomentSmoothedWindowEnergy.gaussEnergy_hasSum_re S a ha c CenteredMomentEnergyProfiles.annulusTemplate.profile
            (dyadicScale j) (dyadicScale_pos j)
          simpa only [CenteredMomentEnergyProfiles.annulusTemplate_apply,Complex.ofReal_re,
            dyadicWeight,normValue_eq_embedding,mul_comm] using hs.summable
      have hdom (z:O):dyadicWeight j (normValue z)*
          (‖gaussPolynomial S a ha c z‖^2*(profile (normValue z/H)).re)≤
          dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2:=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (profile_le_one _))
          (dyadicWeight_bounds j _).1
      exact (hs.of_nonneg_of_le (fun z=>mul_nonneg (dyadicWeight_bounds j _).1
            (mul_nonneg (sq_nonneg _) (profile_nonneg _))) hdom).tsum_le_tsum hdom hs).trans
  calc
    _≤_:=Finset.sum_le_sum hb
    _=_:=by simp
    _≤_:=mul_le_mul_of_nonneg_right (bands_card H hH) ((tsum_nonneg (fun z=>mul_nonneg (dyadicWeight_bounds j _).1 (sq_nonneg _))).trans (hb j hj))
