module

public import OAI.NumberTheory.DirichletL.Detector.CompensationActual
public import OAI.NumberTheory.DirichletL.PrincipalMellinGrowth
public import OAI.NumberTheory.DirichletL.PrincipalSlotEstimate

@[expose] public noncomputable section

namespace OAI

open Complex Set

namespace SevenEighths.ProbeFiniteProductBounds

open CompletedGauss ProbePhysical ProbeEuler ProbeLocal HeckeFamily PrincipalMellinResidues ProbeMellinBoundary

local notation "Id" => Ideal ActualEisensteinCubic.O

def localMultiplier (η) (P) (x w z)  :=
  let Q : ℝ := Ideal.absNorm P.val
  Q ^(z-1) *
    (compensatedReplacement (coordV Q z) (coordW Q 1 w)
      (coordD Q (idealCoeff η P.val) 1 x) (idealMarkedClosed η P x w z)
      (star (idealCoeff η P.val)* Q ^x) (Q ^(-w)) /
      idealClosedCorrection η P x w z)

def slotMultiplier {ι } (η) (J)
    (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ) (x w z)  :=
  ∏ j ∈ J, ∑ P ∈ T j, b j P * localMultiplier η P x w z

section
variable (η : Character) (S : Finset Id) (hS : CorrectionTail S) (P : PrimeIdeal) (hP : P.val ∉ S) (x w z : ℂ) (hx : 7/8 ≤ x.re) (hw : 9/10 ≤ w.re) (hz : 4/25 ≤ z.re)
include S hS hP hx hw hz

theorem correction_lower_bound :
    1/2 ≤ ‖idealClosedCorrection η P x w z‖ := by
  have hn := norm_sub_norm_le 1 (idealClosedCorrection η P x w z)
  rw [norm_one, norm_sub_rev] at hn
  linarith [(idealClosedCorrection_bound η P (hS.norm_four P hP) x w z hx hw hz).trans (hS.half ⟨P,hP⟩)]

theorem correction_ne_zero :
    idealClosedCorrection η P x w z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ)<1/2).trans_le
    (correction_lower_bound η S hS P hP x w z hx hw hz))

end

lemma marked_bound (Q) (A η x w z) (hQ : 4 ≤ Q)
    (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hx : 7/8 ≤ x.re)
    (hw : 19/20 ≤ w.re) (hz : 33/200 ≤ z.re) :
    ‖PrincipalSlotEstimate.regionMarked Q A η x w z‖ ≤ 16 := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hR : ‖coordR Q A x z‖ ≤ 1/2 :=
    (coordR_norm_le Q hQ0 A x z hA).trans (rpow_le_half Q _ hQ (by linarith))
  have hV : ‖coordV Q z‖ ≤ 1/2 := by
    rw [coordV_norm Q hQ0]; exact rpow_le_half Q _ hQ (by linarith)
  have hW : ‖coordW Q 1 w‖ ≤ 1 := by
    apply (coordW_norm_le Q hQ0 1 w (by simp)).trans
    exact (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)).trans_eq (Real.rpow_zero Q)
  have hD : ‖coordD Q η 1 x‖ ≤ 1/2 :=
    (coordD_norm_le Q hQ0 η 1 x hη (by simp)).trans (rpow_le_half Q _ hQ (by linarith))
  have hK : ‖coordK Q η x w‖ ≤ 1 := by
    apply (coordK_norm_le Q hQ1 η x w hη).trans
    exact (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)).trans_eq (Real.rpow_zero Q)
  have hqi : ‖(Q : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0]
    exact inv_le_one_of_one_le₀ hQ1
  have he := unramified_marked_error_bound (coordR Q A x z) (coordV Q z) Q⁻¹
    (coordK Q η x w) (coordW Q 1 w) (coordD Q η 1 x) hR hV hqi hD
  have h1 : 12*‖coordR Q A x z‖*(1+‖coordW Q 1 w‖) ≤ 12 := by
    calc
      _ ≤ 12*(1/2:ℝ)*(1+1) := by gcongr
      _ = _ := by norm_num
  have h2 : 4*‖coordK Q η x w‖*‖coordV Q z‖ ≤ 2 := by
    calc
      _ ≤ 4*1*(1/2:ℝ) := by gcongr
      _ = _ := by norm_num
  have hn := norm_sub_le (PrincipalSlotEstimate.regionMarked Q A η x w z + coordD Q η 1 x)
    (coordD Q η 1 x)
  rw [add_sub_cancel_right] at hn
  change ‖PrincipalSlotEstimate.regionMarked Q A η x w z + coordD Q η 1 x‖ ≤ _ at he
  linarith

lemma replacement_bound (V W D P B q) (R) (hR : 0 ≤ R)
    (hV : ‖V‖ ≤ 1/2) (hW : ‖W‖ ≤ 1) (hD : ‖D‖ ≤ 1/2)
    (hP : ‖P‖ ≤ 16) (hB : ‖B‖ ≤ R) (hq : ‖q‖ ≤ 1) :
    ‖compensatedReplacement V W D P B q‖ ≤ 200*(1+R) := by
  have hV1 : ‖1-V‖ ≤ 2 := by
    have := norm_sub_le 1 V
    simp only [norm_one] at this
    linarith
  have hW1 : ‖1-W‖ ≤ 2 := by
    have := norm_sub_le 1 W
    simp only [norm_one] at this
    linarith
  have hBq : ‖B-q‖ ≤ R+1 := (norm_sub_le B q).trans (add_le_add hB hq)
  have hVW : ‖1-V*W‖ ≤ 2 := by
    have hn := norm_sub_le 1 (V*W)
    rw [norm_one,norm_mul] at hn
    have hm : ‖V‖*‖W‖ ≤ 1/2 := by
      calc
        _ ≤ (1/2:ℝ)*1 := by gcongr
        _ = _ := by ring
    linarith
  have hi := inv_one_sub_norm_le_two D hD
  unfold compensatedReplacement
  rw [div_eq_mul_inv,norm_mul]
  calc
    _ ≤ (‖B-q‖*‖1-V‖*‖1-W‖*‖P‖ + ‖q‖*‖1-V*W‖)*2 := by
      apply mul_le_mul _ hi (norm_nonneg _) (by positivity)
      simpa only [norm_mul] using norm_sub_le ((B-q)*(1-V)*(1-W)*P) (q*(1-V*W))
    _ ≤ ((R+1)*2*2*16+1*2)*2 := by gcongr
    _ ≤ 200*(1+R) := by linarith

def localBound (Bx Bz : ℝ) (P : PrimeIdeal)  :=
  Ideal.absNorm P.val ^(Bz-1) * (400*(1+(Ideal.absNorm P.val : ℝ)^Bx))

section
variable {ι : Type*} (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ) (Bx Bz : ℝ)

def slotBound  :=
  ∏ j ∈ J, ∑ P ∈ T j, ‖b j P‖ * localBound Bx Bz P

lemma slotBound_nonneg : 0 ≤ slotBound J T b Bx Bz := by
  apply Finset.prod_nonneg
  intro j hj
  exact Finset.sum_nonneg (fun P _ => mul_nonneg (norm_nonneg _) (by
      unfold localBound
      positivity))

end

lemma global_norm_bound (η) (S) (hS : CorrectionTail S)
    (x w z) (hx : 7/8 ≤ x.re) (hw : 9/10 ≤ w.re) (hz : 4/25 ≤ z.re) :
    ‖globalClosedCorrection η S x w z‖ ≤ 3/2 := by
  have hn := norm_add_le (globalClosedCorrection η S x w z-1) 1
  rw [sub_add_cancel,norm_one] at hn
  linarith [globalClosedCorrection_bound η S hS x w z hx hw hz]

section
variable {ι : Type*} (η : Character) (S : Finset Id)

section
variable (hS : CorrectionTail S) (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ) (hT : ∀ j ∈ J, ∀ P ∈ T j, P.val ∉ S) (x : ℂ)
include hS hT

theorem combined_slot_analytic_w (z)
    (hx : 7/8 ≤ x.re) (hz : 4/25 ≤ z.re) :
    AnalyticOnNhd ℂ (fun w => globalClosedCorrection η S x w z * slotMultiplier η J T b x w z)
      {w : ℂ | 9/10 < w.re} :=
  (show AnalyticOnNhd ℂ (fun w=>globalClosedCorrection η S x w z) {w : ℂ|9/10<w.re} by
      apply normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hS.summable
      · intro P
        apply unramifiedClosed_analytic_w
        · exact_mod_cast hS.norm_four P.val P.property
        · exact actualAPhase_norm_le_one η _
        · exact HeckeFamily.idealCoeff_norm_le_one η _
        · simp
        · exact hx
        · exact hz
      · intro P w hw
        exact idealClosedCorrection_bound η P.val (hS.norm_four P.val P.property) x w z hx hw.le hz
      · exact hS.half).mul (by
      apply J.analyticOnNhd_fun_prod
      intro j hj
      apply (T j).analyticOnNhd_fun_sum
      intro P hp
      exact analyticOnNhd_const.mul (by
          have hP := (hT j hj P hp)
          have hQ : 4 ≤ (Ideal.absNorm P.val : ℝ) := by exact_mod_cast hS.norm_four P hP
          have hQ0 : 0 < (Ideal.absNorm P.val : ℝ) := by linarith
          apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
          intro w hw
          have hmc := show DifferentiableAt ℂ (fun w => idealMarkedClosed η P x w z) w by
              have hQ0 : 0 < (Ideal.absNorm P.val : ℝ) := by linarith
              have hd := open_region_denominators (Ideal.absNorm P.val)
                (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 x z hQ
                (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hx hz
              have hw := coordW_differentiable (Ideal.absNorm P.val) hQ0 1
              have hk := coordK_w_differentiable (Ideal.absNorm P.val) hQ0 (idealCoeff η P.val) x
              unfold idealMarkedClosed markedFactor
              fun_prop
          have hcc : DifferentiableAt ℂ (fun w => idealClosedCorrection η P x w z) w :=
            ((unramifiedClosed_analytic_w (Ideal.absNorm P.val)
                  (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 x z hQ
                  (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hx hz) w hw).differentiableAt
          have hh := correction_ne_zero η S hS P hP x w z hx hw.le hz
          have hcw := coordW_differentiable (Ideal.absNorm P.val) hQ0 1
          apply DifferentiableAt.differentiableWithinAt
          unfold localMultiplier compensatedReplacement
          dsimp only
          fun_prop (disch := first | assumption | exact (open_region_denominators (Ideal.absNorm P.val)
                (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 x z hQ
                (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hx hz).2.2 | exact Or.inl (by exact_mod_cast hQ0.ne'))))

theorem combined_slot_analytic_z (w)
    (hx : 7/8 ≤ x.re) (hw : 9/10 ≤ w.re) :
    AnalyticOnNhd ℂ (fun z => globalClosedCorrection η S x w z * slotMultiplier η J T b x w z)
      {z : ℂ | 4/25 < z.re} :=
  (show AnalyticOnNhd ℂ (fun z=>globalClosedCorrection η S x w z) {z : ℂ|4/25<z.re} by
      apply normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hS.summable
      · intro P
        apply unramifiedClosed_analytic_z
        · exact_mod_cast hS.norm_four P.val P.property
        · exact actualAPhase_norm_le_one η _
        · exact HeckeFamily.idealCoeff_norm_le_one η _
        · simp
        · exact hx
      · intro P z hz
        exact idealClosedCorrection_bound η P.val (hS.norm_four P.val P.property) x w z hx hw hz.le
      · exact hS.half).mul (by
      apply J.analyticOnNhd_fun_prod
      intro j hj
      apply (T j).analyticOnNhd_fun_sum
      intro P hp
      exact analyticOnNhd_const.mul (by
          have hP := (hT j hj P hp)
          have hQ : 4 ≤ (Ideal.absNorm P.val : ℝ) := by exact_mod_cast hS.norm_four P hP
          have hQ0 : 0 < (Ideal.absNorm P.val : ℝ) := by linarith
          have hc := unramifiedClosed_analytic_z (Ideal.absNorm P.val)
            (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 x w hQ
            (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hx
          apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
          intro z hz
          have hmc := show DifferentiableAt ℂ (fun z => idealMarkedClosed η P x w z) z by
              have hQ0 : 0 < (Ideal.absNorm P.val : ℝ) := by linarith
              have hd := open_region_denominators (Ideal.absNorm P.val)
                (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 x z hQ
                (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hx hz.le
              have hv := coordV_differentiable (Ideal.absNorm P.val) hQ0
              have hr := coordR_z_differentiable (Ideal.absNorm P.val) hQ0
                (actualAPhase η (primaryGenerator P.val)) x
              unfold idealMarkedClosed markedFactor
              dsimp only
              fun_prop (disch := aesop)
          have hcc : DifferentiableAt ℂ (idealClosedCorrection η P x w) z :=
            (hc z hz).differentiableAt
          have hh := correction_ne_zero η S hS P hP x w z hx hw hz.le
          have hcv := coordV_differentiable (Ideal.absNorm P.val) hQ0
          apply DifferentiableAt.differentiableWithinAt
          unfold localMultiplier compensatedReplacement
          dsimp only
          fun_prop (disch := first | assumption | exact (open_region_denominators (Ideal.absNorm P.val)
                (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 x z hQ
                (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hx hz.le).2.2 | exact Or.inl (by exact_mod_cast hQ0.ne'))))

theorem combined_slot_bound (w z) (Bx Bz)
    (hx : x.re ∈ Icc (7/8) Bx) (hw : 19/20 ≤ w.re) (hz : z.re ∈ Icc (33/200) Bz) :
    ‖globalClosedCorrection η S x w z * slotMultiplier η J T b x w z‖ ≤
      3/2 *slotBound J T b Bx Bz := by
  rw [norm_mul]
  exact mul_le_mul (global_norm_bound η S hS x w z hx.1 (by linarith) (by grind))
    (by
        simp only [slotMultiplier,slotBound,norm_prod]
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j hj
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro P hp
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (by
              have hP := (hT j hj P hp)
              let Q : ℝ := Ideal.absNorm P.val
              have hQ : 4 ≤ Q := by dsimp [Q]; exact_mod_cast hS.norm_four P hP
              have hQ0 : 0 < Q := by linarith
              have hQ1 : 1 ≤ Q := by linarith
              have hB : ‖star (idealCoeff η P.val)*(Q : ℂ)^x‖ ≤ Q^Bx := by
                rw [norm_mul,norm_star,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
                exact (mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) (idealCoeff_norm_le_one η _)).trans
                  (Real.rpow_le_rpow_of_exponent_le hQ1 hx.2)
              have hq : ‖(Q : ℂ)^(-w)‖ ≤ 1 := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
                exact (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)).trans_eq (Real.rpow_zero Q)
              have hV : ‖coordV Q z‖ ≤ 1/2 := by
                rw [coordV_norm Q hQ0]; exact rpow_le_half Q _ hQ (by grind)
              have hr := replacement_bound _ _ _ _ _ _ _ (Real.rpow_nonneg hQ0.le _) hV (show ‖coordW Q 1 w‖ ≤ 1 by simpa only [coordW,one_mul] using hq) (show ‖coordD Q (idealCoeff η P.val) 1 x‖ ≤ 1/2 from (coordD_norm_le Q hQ0 _ 1 x (idealCoeff_norm_le_one η _) (by simp)).trans
                    (rpow_le_half Q _ hQ (by grind))) (show ‖idealMarkedClosed η P x w z‖ ≤ 16 from marked_bound Q (actualAPhase η (primaryGenerator P.val)) _ x w z hQ
                    (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) hx.1 hw hz.1) hB hq
              have hi := show ‖(idealClosedCorrection η P x w z)⁻¹‖ ≤ 2 by
                  have hh := correction_lower_bound η S hS P hP x w z hx.1 (by linarith) (by linarith [hz.1])
                  rw [norm_inv, inv_eq_one_div]
                  exact (div_le_iff₀ (by linarith)).mpr (by linarith)
              have hp : ‖(Q : ℂ)^(z-1)‖ ≤ Q^(Bz-1) := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
                apply Real.rpow_le_rpow_of_exponent_le hQ1
                simpa  using sub_le_sub_right hz.2 1
              unfold localMultiplier
              dsimp only
              rw [div_eq_mul_inv,norm_mul,norm_mul]
              change _ ≤ Q^(Bz-1)*(400*(1+Q^Bx))
              calc
                _ ≤ Q^(Bz-1)*(200*(1+Q^Bx)*2) := by gcongr
                _ = _ := by ring) (norm_nonneg _)) (norm_nonneg _) (by norm_num)

end

section
variable (hS : SourceExclusions S) (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ) (hT : ∀ j ∈ J, ∀ P ∈ T j, P.val ∉ S) (W0 W1 : SchwartzMap ℝ ℂ)
include hT

theorem source_w_boundary (a1 b1) (ha1 : 0<a1)
    (hW1 : Function.support W1 ⊆ Icc a1 b1)
    (M) [NeZero M] (X Y Z) (hY : 0<Y)
    (s z) (hs : 7/8 ≤ s.re) (hz : 33/200 ≤ z.re)
    (hEta : LFunction (η.excludePrimes S hS.prime) s ≠ 0)
    {cw } (hcw : 1<cw) :
    BoundaryControl (fun w => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s
      (globalClosedCorrection η S s) (slotMultiplier η J T b s) w z *
        LFunction (fixedPrincipal M) w) (19/20) cw := by
  apply PrincipalMellinGrowth.source_w_boundary W0 W1 a1 b1 ha1 hW1 M X Y Z hY
    (η.excludePrimes S hS.prime) s z hEta (globalClosedCorrection η S s) (slotMultiplier η J T b s)
    (AH := 3/2 *slotBound J T b s.re z.re) hcw
    (mul_nonneg (by norm_num) (slotBound_nonneg J T b _ _)) 0
  · exact (combined_slot_analytic_w η S hS.tail J T b hT s z hs (by linarith)).continuousOn.mono
      (by grind)
  · intro x hx t _
    simpa  using combined_slot_bound η S hS.tail J T b hT s
      _ z s.re z.re ⟨hs,le_rfl⟩ (by simpa using hx.1) ⟨hz,le_rfl⟩

theorem source_multiplier_differentiable_z (X Y Z) (hX : 0<X) (hZ : 0<Z)
    (s w) (hs : 7/8 ≤ s.re) (hw : 9/10 ≤ w.re) :
    DifferentiableOn ℂ (fun z => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s
      (globalClosedCorrection η S s) (slotMultiplier η J T b s) w z) {z : ℂ | 4/25 < z.re} := by
  have hM : DifferentiableOn ℂ (mellin (EisensteinSchwartzPoisson.paperRadialFourier W0))
      {z : ℂ | 4/25 < z.re} :=
    (ProbeRadialMellin.radial_mellin_differentiable W0).mono (by grind)
  have hH := (combined_slot_analytic_z η S hS.tail J T b hT s w hs hw).differentiableOn
  rw [show sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s (globalClosedCorrection η S s) (slotMultiplier η J T b s) w = fun z => Y^(w-1)*mellin W1 w / LFunction (η.excludePrimes S hS.prime) s * X^(1/2-z)*Z^(s+z-1)*Complex.exp ((s+z-1)^2)* mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) z * (globalClosedCorrection η S s w z * slotMultiplier η J T b s w z) by
      funext z
      unfold sourceMultiplier
      ring]
  fun_prop (disch := first | assumption | exact Or.inl (Complex.ofReal_ne_zero.mpr hX.ne') | exact Or.inl (Complex.ofReal_ne_zero.mpr hZ.ne'))

end

end

theorem local_eq_regionSlot (η) (P) (s w z) :
    localMultiplier η P s w z = Ideal.absNorm P.val ^(z-1) *
      PrincipalSlotEstimate.regionSlot (Ideal.absNorm P.val)
        (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) s w z := by
  simp only [localMultiplier,PrincipalSlotEstimate.regionSlot,PrincipalSlotEstimate.regionReplacement,
    PrincipalSlotEstimate.regionMarked,idealMarkedClosed,idealClosedCorrection,Complex.ofReal_natCast]

section
variable {ι : Type*} (η : Character)

def windowMultiplier (J) (T)
    (W : ι → ℝ → ℂ) (scale : ι → ℝ) (s w z)  :=
  slotMultiplier η J T (fun j P => W j (Ideal.absNorm P.val /scale j)) s w z

theorem combined_slot_bound_sharp (S) (hS : CorrectionTail S)
    (J) (T) (b : ι → PrimeIdeal → ℝ) (Pmin : ℝ)
    (hPmin : 480 ≤ Pmin) (hb : ∀j∈J,∀P∈T j,0≤b j P)
    (hQ : ∀j∈J,∀P∈T j,Pmin≤(Ideal.absNorm P.val : ℝ))
    (hη : ∀j∈J,∀P∈T j,‖idealCoeff η P.val‖=1) (s w z)
    (hs : 7/8≤s.re) (hw : 19/20≤w.re) (hz : 33/200≤z.re) :
    ‖globalClosedCorrection η S s w z * slotMultiplier η J T (fun j P => (b j P : ℂ)) s w z‖ ≤
      3/2 * ∏ j ∈ J, (1+1440*Pmin^(-(7/8 : ℝ))) *
        ∑ P ∈ T j, b j P* Ideal.absNorm P.val ^(z.re-1) := by
  rw [norm_mul]
  exact mul_le_mul (global_norm_bound η S hS s w z hs (by linarith) (by linarith))
    (by
        simp only [slotMultiplier,local_eq_regionSlot,norm_prod]
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j hj
        simpa only [mul_assoc,Complex.ofReal_natCast] using PrincipalSlotEstimate.weighted_region_slot_norm (T j) (b j)
          (fun P => (Ideal.absNorm P.val)) (fun P => actualAPhase η (primaryGenerator P.val))
          (fun P => idealCoeff η P.val) s w z Pmin hPmin (hb j hj) (hQ j hj)
          (fun P _ => actualAPhase_norm_le_one η _) (hη j hj) hs hw hz) (norm_nonneg _) (by norm_num)

end

lemma boundary_mul_const (F) (a b) (h : BoundaryControl F a b) (c) :
    BoundaryControl (fun z => F z*c) a b := by
  refine ⟨h.left.mul_const c,h.right.mul_const c,?_,?_⟩
  · simpa  using h.lower.mul_const c
  · simpa  using h.upper.mul_const c
