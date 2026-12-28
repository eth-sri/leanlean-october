module

public import OAI.NumberTheory.DirichletL.Moments.SourceBlockWindows

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondPhysicalLedger

open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentSecondPhysicalBlock CenteredMomentSecondCanonicalScalar CenteredMomentSecondCanonical CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit CenteredMomentSecondWholeKernel CenteredMomentSectorLocalization CenteredMomentSourceBlockWindows CenteredMomentSecondPhysicalCost CenteredMomentSupport CenteredMomentSecondCanonicalLedger CenteredMomentForcing CenteredMomentSecondSectorFrequency CenteredMomentSmooth

local notation "O" => ActualEisensteinCubic.O

lemma logb_one_add_sixth (Z x) (hZ:1<Z) (hx:0<x) :
    Real.logb Z x/6≤Real.logb Z (1+x) := by
  have hp:0≤Real.logb Z (1+x):=Real.logb_nonneg hZ (by linarith)
  have hm:=Real.logb_le_logb_of_le hZ hx (show x≤1+x by linarith)
  linarith

theorem scalar_log_ledger (Z c d g u v f p K H a k₀ h₀ A B)
    (hZ:1<Z) (hc:0<c) (hd:0<d) (hg:0<g) (hu:0<u) (hv:0<v)
    (hf:0<f) (hp:0<p) (hK:0<K) (hH:0<H) (ha:0<a)
    (hk₀:0<k₀) (hh₀:0<h₀) (hA:0<A) (hB:0<B)
    (hk:K*g*v/(c*d)≤k₀) (hleft:a*H/c≤A) (hright:a*H/d≤B) :
    Real.logb Z (K*g/(Real.sqrt c*Real.sqrt d*u*Real.sqrt A*Real.sqrt B)*
      h₀^(1/6:ℝ)/(1+k₀*h₀/(A*B))*H/(c*d)*p/f^(1/3:ℝ))≤
      Real.logb Z H/3+5*Real.logb Z K/6-2*Real.logb Z a/3-
      (Real.logb Z c+Real.logb Z d-5*Real.logb Z g/6-Real.logb Z p+
        Real.logb Z u+Real.logb Z v/6+Real.logb Z f/3) := by
  have hklog:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos (mul_pos hK hg) hv) (mul_pos hc hd)) hk
  have hl:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos ha hH) hc) hleft
  have hr:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos ha hH) hd) hright
  have hdec:=logb_one_add_sixth Z (k₀*h₀/(A*B)) hZ (by positivity)
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) hv.ne',Real.logb_mul hK.ne' hg.ne',
    Real.logb_mul hc.ne' hd.ne'] at hklog
  rw [Real.logb_div (by positivity) hc.ne',Real.logb_mul ha.ne' hH.ne'] at hl
  rw [Real.logb_div (by positivity) hd.ne',Real.logb_mul ha.ne' hH.ne'] at hr
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul hk₀.ne' hh₀.ne',Real.logb_mul hA.ne' hB.ne'] at hdec
  simp (disch := positivity) only [Real.logb_div,
    Real.logb_mul,
    Real.logb_rpow_eq_mul_logb_of_pos hh₀,
    Real.logb_rpow_eq_mul_logb_of_pos hf,
    logb_sqrt Z c hc,logb_sqrt Z d hd,logb_sqrt Z A hA,logb_sqrt Z B hB]
  linarith

section
variable (C D : Ideal O)

section
variable (U : Finset (CommonIndex C D))

def forcingNorm : ℝ :=
  Ideal.absNorm (forcingIdeal (fun P =>P.val)
    (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U))

def saving (Z)  :=
  Real.logb Z C.absNorm +Real.logb Z D.absNorm -
    5*Real.logb Z (Ideal.absNorm (Ideal.span {commonFrequencyGenerator C D}))/6-
    Real.logb Z (Ideal.absNorm (∏ P:CommonIndex C D,P.val))+
    Real.logb Z (Ideal.absNorm (∏ P∈U,P.val))+
    Real.logb Z (Ideal.absNorm (Ideal.span {nonunitFrequencyGenerator C D U}))/6+
    Real.logb Z (forcingNorm C D U)/3

def centralPhysicalCost
    (K H) (n)  :=
  1/H *outerScalar C D K n*normalizer C D U*
    dyadicScale (n 1) ^(1/6:ℝ)/
      (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))*
    (H^2/(C.absNorm *D.absNorm))* Ideal.absNorm (∏ P:CommonIndex C D,P.val) /
    forcingNorm C D U ^(1/3:ℝ)

end

lemma common_product_pos (hC:Supported C) (V:Finset (CommonIndex C D)) :
    (0:ℝ)<Ideal.absNorm (∏P∈V,P.val) := by
  rw [map_prod,Nat.cast_prod]
  apply Finset.prod_pos
  intro P hP
  rw [←commonPrime_span C D hC P]
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (commonPrime_supported C D hC P).1)

end

variable (η : Character) (t : ℝ) (S : Finset (Ideal O)) (β : Ideal O→ℂ) (C D : Ideal O) (hC : Supported C) (hD : Supported D) (hCD : primeSupport C=primeSupport D) (U : Finset (CommonIndex C D))
include hCD

theorem actual_canonical_physical_cost
    (w) (hpart:canonicalPartition C D U w)
    (hcorr:idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0)
    (R) (rows) (W) (K) (n)
    (hK:0<K) (H a Z:ℝ) (hH:0<H) (ha:0<a) (hZ:1<Z)
    (hlower:∀I,β I≠0→a*H≤(Ideal.absNorm I:ℝ))
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    centralPhysicalCost C D U K H n≤
      H^(1/3:ℝ)*K^(5/6:ℝ)*a^(-2/3:ℝ)*
        Z^(-(Real.logb Z C.absNorm +Real.logb Z D.absNorm)/3) := by
  have hs:=by
      have hh := by
          let (P : CommonIndex C D) : (Ideal.span {commonPrime C D P}).IsMaximal := by
            rw [commonPrime_span C D hC P]
            infer_instance
          have hg (P : CommonIndex C D) : OAI.ConcretePrimeRowBridge.goodLambda∉Ideal.span {commonPrime C D P} := by
            rw [commonPrime_span C D hC P]
            exact common_good C D hC P
          have hc (P : CommonIndex C D) : ringChar (O⧸Ideal.span {commonPrime C D P})≠2 := by
            rw [commonPrime_span C D hC P]
            exact common_odd C D hC P
          have hh := show (Real.logb Z (Ideal.absNorm (∏ i, Ideal.span {(commonPrime C D) i}^(leftExponent C D) i) : ℝ) + Real.logb Z (Ideal.absNorm (∏ i, Ideal.span {(commonPrime C D) i}^(rightExponent C D) i) : ℝ))/3 ≤ OAI.SevenEighths.CenteredMomentSecondLedger.secondSaving (commonPrime C D) (leftExponent C D) (rightExponent C D) w Z by
              have hp := (commonPrime_supported C D hC)
              calc
                _ = ∑ i, Real.logb Z (Ideal.absNorm (Ideal.span {(commonPrime C D) i}))*(((leftExponent C D) i +(rightExponent C D) i)/3) := by
                  rw [OAI.SevenEighths.CenteredMomentSecondLedger.log_norm_power_product (commonPrime C D) hp (leftExponent C D),OAI.SevenEighths.CenteredMomentSecondLedger.log_norm_power_product (commonPrime C D) hp (rightExponent C D),
                    ← Finset.sum_add_distrib,Finset.sum_div]
                  grind
                _ ≤ _ := by
                  apply Finset.sum_le_sum
                  intro i hi
                  apply mul_le_mul_of_nonneg_left
                    (OAI.SevenEighths.CenteredMomentSecondLedger.actual_localSaving_lower ((commonPrime C D) i) (hp i) (hg i) (hc i) ((leftExponent C D) i) ((rightExponent C D) i) ((leftExponent_pos C D) i) ((rightExponent_pos C D) i)
                      (OAI.SevenEighths.CenteredMomentPartition.dividedFrequency (commonPrime C D) (leftExponent C D) (rightExponent C D) w i) (OAI.SevenEighths.CenteredMomentSecondLedger.local_nonzero_of_global (commonPrime C D) hp (commonPrime_coprime C D hC) (leftExponent C D) (rightExponent C D) w (show OAI.SevenEighths.CenteredMomentSupportedCorrelation.actualCorrelation (∏ P : CommonIndex C D,commonPrime C D P^leftExponent C D P) (∏ P : CommonIndex C D,commonPrime C D P^rightExponent C D P) (OAI.SevenEighths.CenteredMomentPartition.supported_product _ (fun P=>OAI.SevenEighths.CenteredMomentUnequal.supported_power _ (commonPrime_supported C D hC P) _)) (OAI.SevenEighths.CenteredMomentPartition.supported_product _ (fun P=>OAI.SevenEighths.CenteredMomentUnequal.supported_power _ (commonPrime_supported C D hC P) _)) (commonFrequencyGenerator C D*w)≠0 by
                            simpa only [left_generator_product C D hC hCD,right_generator_product C D hC hD hCD,
                              idealCorrelation] using hcorr) i))
                  apply Real.logb_nonneg hZ
                  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1)
          rwa [left_ideal_product C D hC hCD,right_ideal_product C D hC hD hCD] at hh
      rw [OAI.SevenEighths.CenteredMomentSecondLedger.secondSaving_eq_norm_ledger _ (commonPrime_supported C D hC)] at hh
      rw [left_ideal_product C D hC hCD,right_ideal_product C D hC hD hCD,
        ←commonFrequencyGenerator_span C D hC] at hh
      rw [hpart,←nonunitPartitionSet_eq_actual C D U w hpart,
        ←nonunitFrequencyGenerator_span C D U] at hh
      simpa only [OAI.SevenEighths.CenteredMomentPartitionNorm.unitIdeal,commonPrime_span C D hC,forcingIdeal] using hh
  change (Real.logb Z C.absNorm+Real.logb Z D.absNorm)/3≤saving C D U Z at hs
  exact (show centralPhysicalCost C D U K H n≤ H^(1/3:ℝ)*K^(5/6:ℝ)*a^(-2/3:ℝ)*Z^(-saving C D U Z) by
      apply (Real.logb_le_logb hZ (by
          have hc:0<C.absNorm:=by
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC.1)
          have hd:0<D.absNorm:=by
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD.1)
          have hf:0<forcingNorm C D U:=common_product_pos C D hC _
          have hp:=common_product_pos C D hC Finset.univ
          have hu:=normalizer_pos C D hC U
          have hn0:=dyadicScale_pos (n 0)
          have hn1:=dyadicScale_pos (n 1)
          have hn2:=dyadicScale_pos (n 2)
          have hn3:=dyadicScale_pos (n 3)
          unfold centralPhysicalCost outerScalar
          positivity)
        (by positivity)).mp
      simp (disch := positivity) only [Real.logb_mul,
        Real.logb_rpow_eq_mul_logb_of_pos hH,Real.logb_rpow_eq_mul_logb_of_pos hK,
        Real.logb_rpow_eq_mul_logb_of_pos ha,Real.logb_rpow (by linarith) hZ.ne']
      linarith [show Real.logb Z (centralPhysicalCost C D U K H n)≤ Real.logb Z H/3+5*Real.logb Z K/6-2*Real.logb Z a/3-saving C D U Z by
          have hc:(0:ℝ)<C.absNorm:=by
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC.1)
          have hd:(0:ℝ)<D.absNorm:=by
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD.1)
          have hg:(0:ℝ)<Ideal.absNorm (Ideal.span {commonFrequencyGenerator C D}):=by
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
              (by simpa only [Ideal.span_singleton_eq_bot] using commonFrequencyGenerator_ne_zero C D hC))
          have hw:=physicalBlock_scale_lower η t S β C D hC hD U R rows W K n a H ha hlower hne
          have hk:=show secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K <dyadicScale (n 0) by
              obtain ⟨z,hzr,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
              split_ifs at hz with hpart
              · obtain ⟨I,hI,hIs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
                obtain ⟨J,hJ,hterm⟩:=Finset.exists_ne_zero_of_sum_ne_zero hIs
                exact (dyadicWeight_support (n 0)
                  (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp hterm).2)).2)).1).1).1).2
              grind
          have he:secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K=
              K*(Ideal.absNorm (Ideal.span {commonFrequencyGenerator C D}):ℝ)*
                Ideal.absNorm (Ideal.span {nonunitFrequencyGenerator C D U})/(C.absNorm*D.absNorm):=by
            simp only [secondEffectiveScale,map_mul,norm_mul,mul_pow,
              ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
            ring
          rw [he] at hk
          have hb:=scalar_log_ledger Z _ _
            _
            _
            _
            (forcingNorm C D U) _
            K H a _ (dyadicScale (n 1)) _ _
            hZ hc hd hg (common_product_pos C D hC U) (by
                exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                  (by simpa only [Ideal.span_singleton_eq_bot] using nonunitFrequencyGenerator_ne_zero C D hC U))) (common_product_pos C D hC _) (common_product_pos C D hC Finset.univ) hK hH ha (dyadicScale_pos _) (dyadicScale_pos _)
            (dyadicScale_pos _) (dyadicScale_pos _) hk.le (show a*H/C.absNorm≤dyadicScale (n 2) by
                have hh: H/C.absNorm*a≤dyadicScale (n 2):=(le_div_iff₀ ha).mp hw.1
                grind) (show a*H/D.absNorm≤dyadicScale (n 3) by
                have hh: H/D.absNorm*a≤dyadicScale (n 3):=(le_div_iff₀ ha).mp hw.2
                grind)
          change _≤Real.logb Z H/3+5*Real.logb Z K/6-2*Real.logb Z a/3-saving C D U Z at hb
          convert hb using 1
          congr 1
          rw [centralPhysicalCost,normalizer,actual_partitionNormalizer C D hC,outerScalar]
          field_simp]).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)) (by positivity))

theorem original_block_physical_cost
    (R) (rows) (hrows:∀z∈rows,z≠0) (W) (K) (n)
    (hK:0<K) (H a Z:ℝ) (hH:0<H) (ha:0<a) (hZ:1<Z)
    (hlower:∀I,β I≠0→a*H≤(Ideal.absNorm I:ℝ))
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    centralPhysicalCost C D U K H n≤
      H^(1/3:ℝ)*K^(5/6:ℝ)*a^(-2/3:ℝ)*
        Z^(-(Real.logb Z C.absNorm +Real.logb Z D.absNorm)/3) := by
  obtain ⟨z,hz,hpart,hcorr⟩:=show ∃z∈rows,canonicalPartition C D U (nonunitFrequencyGenerator C D U*z) ∧ idealCorrelation C D hC hD (commonFrequencyGenerator C D*(nonunitFrequencyGenerator C D U*z))≠0 by
      rw [physicalBlock_eq η t S β C D hC hD U R rows hrows W K hK n] at hne
      have hn:=right_ne_zero_of_mul hne
      obtain ⟨z,hzr,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
      have hr:=left_ne_zero_of_mul hz
      have hpart:canonicalPartition C D U (nonunitFrequencyGenerator C D U*z):=by
        by_contra hp
        simp only [retainedScalar,canonicalPartitionScalar,hp,ite_false,zero_mul] at hr
        exact hr rfl
      refine ⟨z,hzr,hpart,?_⟩
      intro hc
      let F:O→Ideal O→Ideal O→ℂ:=fun _ I J=>
        wholeKernel W (fun _=>CenteredMomentLogDyadic.logAnnulus)
          (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
          (Real.log (secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K/
            dyadicScale (n 0))) (Real.log (normValue z/dyadicScale (n 1)))
          (Real.log ((Ideal.absNorm I:ℝ)/dyadicScale (n 2)))
          (Real.log ((Ideal.absNorm J:ℝ)/dyadicScale (n 3)))
      exact (right_ne_zero_of_mul hz) (by simpa only [sectorFrequency,F] using (sectorFrequency_zero_of_common η t S β C D hC hD hCD F
            (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *z)
            (by simpa only [mul_assoc] using hc)))
  grind [actual_canonical_physical_cost]
