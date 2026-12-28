module

public import OAI.NumberTheory.DirichletL.Detector.GaussianPhysicalTail
public import OAI.NumberTheory.DirichletL.Detector.PhysicalCrudeMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

def gaussianPhysicalScaleMass {α ι } [Fintype ι]
    (C) (F) (a : α→ℂ) (X Y : α→ℝ)
    (W : ι→ℝ→ℂ) (q : α→ι→ℝ)  :=
  ∑k∈F,‖a k‖*(∏i,‖W i (q k i)‖)*lowPhysicalScale C (X k) (Y k)

theorem gaussianPhysicalFamily_mass_bound (a0 b0 a1 b1 B0 B1)
    (ha0 : 0<a0) (ha1 : 0<a1) (hB0 : 0≤B0) (hB1 : 0≤B1) :
    ∃K : ℝ,0<K ∧ ∀{α ι : Type*} [Fintype ι],
      ∀S : Finset Id,∀hS : ∀P∈S,P.IsMaximal,
      ∀W0 W1 : ℝ→ℂ,∀_hW1c : HasCompactSupport W1,
      Function.support W0⊆Set.Icc a0 b0 → Function.support W1⊆Set.Icc a1 b1 →
      (∀x,‖W0 x‖≤B0) → (∀x,‖W1 x‖≤B1) →
      ∀F : Finset α,∀a : α→ℂ,∀X Y : α→ℝ,
      (∀k∈F,1≤X k)→(∀k∈F,1≤Y k)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      gaussianPhysicalFamilyMass (calibrationForSet S hS) W0 W1 F a X Y W q≤
        K*gaussianPhysicalScaleMass (calibrationForSet S hS) F a X Y W q := by
  obtain ⟨K,hK,hb⟩ := show ∃K : ℝ,0<K ∧ ∀S : Finset Id,∀hS : ∀P∈S,P.IsMaximal, ∀W0 W1 : ℝ→ℂ,∀_hW1c : HasCompactSupport W1, Function.support W0⊆Set.Icc a0 b0 → Function.support W1⊆Set.Icc a1 b1 → (∀x,‖W0 x‖≤B0) → (∀x,‖W1 x‖≤B1) → ∀X Y : ℝ,1≤X → 1≤Y → ∑'r : PhysicalRowIndex,‖physicalRowWeight (calibrationForSet S hS) W0 W1 X Y r‖ ≤ K*lowPhysicalScale (calibrationForSet S hS) X Y by
      let K := 32768*max 1 b1*max 1 (b0*b1)*B0*B1+1
      refine ⟨K,by positivity,?_⟩
      intro S hS W0 W1 hW1c hW0 hW1 hWB0 hWB1 X Y hX hY
      let C := calibrationForSet S hS
      have hx := lt_of_lt_of_le zero_lt_one hX
      have hy := lt_of_lt_of_le zero_lt_one hY
      let Q := lowPhysicalScale C X Y
      have hQ : 1≤Q := one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (calibration_elementNorm_ge_one C) hX) hY
      let F := lowGaussColumns W1 hW1c Y hy
      let R := lowNumeratorRows (a0*a1) (max 1 (b0*b1)) (mul_pos ha0 ha1)
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) Q (lowPhysicalScale_pos C X Y hx hy)
      have hzero (r : PhysicalRowIndex) (hr : r∉F×ˢR) : ‖physicalRowWeight C W0 W1 X Y r‖=0 := by
        rw [show physicalRowWeight C W0 W1 X Y r=0 by
            by_cases hs : r.1∈lowGaussColumns W1 hW1c Y hy
            · have hm : r.2∉lowNumeratorRows (a0*a1) (max 1 (b0*b1)) (mul_pos ha0 ha1)
                  (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (lowPhysicalScale C X Y)
                  (lowPhysicalScale_pos C X Y hx hy) := by grind
              have hz : lowOuterCutoff (a0*a1) (max 1 (b0*b1)) (elementNorm r.2/lowPhysicalScale C X Y)=0 := by
                simpa only [lowNumeratorRows_mem,not_not] using hm
              rw [physicalRowWeight_insert_cutoff C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y hy r]
              change lowOuterCutoff _ _ (elementNorm r.2/lowPhysicalScale C X Y)*_=0
              grind
            · apply physicalRowWeight_outer_zero
              simpa only [lowGaussColumns_mem,not_not] using hs,norm_zero]
      have hpoint (r : PhysicalRowIndex) : ‖physicalRowWeight C W0 W1 X Y r‖≤B0*B1/Y := by
        have h := show ‖physicalRowWeight C W0 W1 X Y r‖≤B0*B1*‖C.tau‖⁻¹/Y by
            have hq : (0:ℝ)<Ideal.absNorm r.1.val := by
              exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1)
            have hb := calibration_elementNorm_ge_one C
            have hrad : (Real.sqrt (elementNorm C.generator*(Ideal.absNorm r.1.val:ℝ)*X))⁻¹*
                (Real.sqrt (Ideal.absNorm r.1.val:ℝ))⁻¹*(Ideal.absNorm r.1.val:ℝ)≤1 := by
              have hspos : 0<Real.sqrt (elementNorm C.generator*(Ideal.absNorm r.1.val:ℝ)*X)*
                Real.sqrt (Ideal.absNorm r.1.val:ℝ) := by positivity
              calc
                _ = (Ideal.absNorm r.1.val:ℝ)/(Real.sqrt (elementNorm C.generator*(Ideal.absNorm r.1.val:ℝ)*X)*
                  Real.sqrt (Ideal.absNorm r.1.val:ℝ)) := by ring
                _ ≤ 1 := (div_le_one hspos).mpr (by nlinarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show (Ideal.absNorm r.1.val:ℝ)≤elementNorm C.generator*(Ideal.absNorm r.1.val:ℝ)*X by
                        nlinarith [one_le_mul_of_one_le_of_one_le hb hX])) (Real.sqrt_nonneg (Ideal.absNorm r.1.val)), Real.sq_sqrt hq.le])
            have hg := sexticGauss_norm_le (OAI.CompletedGauss.primaryGenerator r.1.val) (OAI.CanonicalQuadraticSieve.supported_primaryGenerator_ne_zero r.1.val r.1.property) (-r.2)
            unfold elementNorm at hg
            rw [(OAI.CompletedGauss.primaryGenerator_spec r.1.val (OAI.CanonicalQuadraticSieve.supported_primaryGenerator_ne_zero r.1.val r.1.property)).1] at hg
            rw [physicalRowWeight_arithmetic_form]
            simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            calc
              _ ≤ Y⁻¹*B1*‖C.tau‖⁻¹*(Real.sqrt (elementNorm C.generator*(Ideal.absNorm r.1.val:ℝ)*X))⁻¹*
                1*(Real.sqrt (Ideal.absNorm r.1.val:ℝ))⁻¹*(Ideal.absNorm r.1.val:ℝ)*B0 := by
                gcongr
                · exact hWB1 _
                · exact lowArithmeticCoefficient_norm C r.1
                · exact C.residueMonoid_norm_le_one r.2
                grind
              _ = B0*B1*‖C.tau‖⁻¹/Y *((Real.sqrt (elementNorm C.generator*(Ideal.absNorm r.1.val:ℝ)*X))⁻¹*
                  (Real.sqrt (Ideal.absNorm r.1.val:ℝ))⁻¹*(Ideal.absNorm r.1.val:ℝ)) := by ring
              _ ≤ _ := mul_le_of_le_one_right (by positivity) hrad
        simpa only [C,calibrationForSet_tau_norm,inv_one,mul_one] using h
      have hF : (F.card:ℝ)≤128*max 1 b1*Y := lowGaussColumns_card W1 hW1c Y hY a1 b1 hW1
      have hR : (R.card:ℝ)≤256*max 1 (b0*b1)*Q := by
        grind [lowNumeratorRows_card]
      rw [tsum_eq_sum (s:=F×ˢR) hzero]
      calc
        _ ≤ _ := Finset.sum_le_sum (fun r _=>hpoint r)
        _ = (F.card:ℝ)*(R.card:ℝ)*(B0*B1/Y) := by simp
        _ ≤ 128*max 1 b1*Y *(256*max 1 (b0*b1)*Q)*(B0*B1/Y) := by gcongr
        _ = 32768*max 1 b1*max 1 (b0*b1)*B0*B1 *Q := by field_simp;ring
        _ ≤ K*Q := mul_le_mul_of_nonneg_right (by linarith) (le_trans zero_le_one hQ)
  refine ⟨K,hK,?_⟩
  intro α ι _ S hS W0 W1 hW1c hW0 hW1 hWB0 hWB1 F a X Y hX hY W q
  unfold gaussianPhysicalFamilyMass gaussianPhysicalScaleMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (hb S hS W0 W1 hW1c hW0 hW1 hWB0 hWB1 _ _ (hX k hk) (hY k hk)) (by positivity)
    _ = _ := by ring

theorem gaussianPhysicalFamily_remote_polynomial (V : SchwartzMap ℝ ℂ)
    (hV : HasCompactSupport V) (N)
    (a0 b0 a1 b1 B0 B1) (ha0 : 0<a0) (ha1 : 0<a1) (hB0 : 0≤B0) (hB1 : 0≤B1) :
    ∃K : ℝ,0<K ∧ ∀{α ι : Type*} [Fintype ι],
      ∀η : HeckeFamily.Character,∀S : Finset Id,∀hS : ∀P∈S,P.IsMaximal,
      ∀W0 W1 : ℝ→ℂ,HasCompactSupport W0→HasCompactSupport W1→
      Function.support W0⊆Set.Icc a0 b0 → Function.support W1⊆Set.Icc a1 b1 →
      (∀x,‖W0 x‖≤B0) → (∀x,‖W1 x‖≤B1) →
      ∀F : Finset α,∀a : α→ℂ,∀D : α→Id,∀X Y : α→ℝ,
      (∀k∈F,1≤X k)→(∀k∈F,1≤Y k)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      ∀Z A : ℝ,0<Z→1≤A→
      Summable (fun j : ℕ=>if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianPhysicalFamilyIntegral η (calibrationForSet S hS) W0 W1 F a D X Y W q V hV ((2:ℝ)^j) Z‖ else 0) ∧
      (∑'j : ℕ,if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianPhysicalFamilyIntegral η (calibrationForSet S hS) W0 W1 F a D X Y W q V hV ((2:ℝ)^j) Z‖ else 0)≤
          K*gaussianPhysicalScaleMass (calibrationForSet S hS) F a X Y W q*Z^2/A^N := by
  obtain ⟨C0,hC0,hremote⟩ := gaussianPhysicalFamily_remote V hV N
  obtain ⟨C1,hC1,hmass⟩ := gaussianPhysicalFamily_mass_bound a0 b0 a1 b1 B0 B1 ha0 ha1 hB0 hB1
  refine ⟨C0*C1,mul_pos hC0 hC1,?_⟩
  intro α ι _ η S hS W0 W1 hW0c hW1c hW0 hW1 hWB0 hWB1 F a D X Y hX hY W q Z A hZ hA
  have hh := hremote η (calibrationForSet S hS) W0 W1 hW0c hW1c F a D X Y
    (fun k hk=>lt_of_lt_of_le zero_lt_one (hX k hk)) (fun k hk=>lt_of_lt_of_le zero_lt_one (hY k hk)) W q Z A hZ hA
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hm := hmass S hS W0 W1 hW1c hW0 hW1 hWB0 hWB1 F a X Y hX hY W q
  calc
    _ ≤ C0*(C1*gaussianPhysicalScaleMass (calibrationForSet S hS) F a X Y W q)*Z^2/A^N := by gcongr
    _ = _ := by ring
