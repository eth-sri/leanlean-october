module

public import OAI.NumberTheory.DirichletL.Energy.LiveClippingDefect
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowDeletedGeometry

public section

namespace OAI.SevenEighths.CenteredMomentEnergyDeletedRobustGeometry

open CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyReferenceState CenteredMomentEnergyReferenceDivisors CenteredMomentEnergyLiveClippingDefect

local notation "O" => HeckeFamily.O

theorem actual_deleted_gates {Z Bmask bΦ }(s:NaturalState Z Bmask bΦ)
    (hZ:1<Z)(hB:0≤Bmask)(Mcap L X₁ X₂ ell z κ xi e)
    (hwidth:s.width≤Mcap)(hL:Mcap+Bmask+xi≤L)
    (hX₁:0<X₁)(hX₂:0<X₂)(hell:0≤ell)(hz:0≤z)(hze:z≤ell)
    (hκ:3/4≤κ)(hxi:0≤xi)(he:0≤e)(hreserve:xi+11*e/7≤s.width/14)
    (hlarge:5*s.width/6-e≤Real.logb Z (X₁*X₂)+ell)
    (hcap:Real.logb Z (X₁*X₂)+ell+(6*κ-1)*ell≤s.width)
    (D₁ D₂:Finset (Ideal O))
    (hD₁:D₁∈(CompletedGauss.primeSupport s.puncture).powerset)
    (hD₂:D₂∈(CompletedGauss.primeSupport s.puncture).powerset):
    let short:=s.width/4-Real.logb Z ((∏P∈D₁,P).absNorm);
    let along:=Real.logb Z (X₁*X₂)-s.width/4-Real.logb Z ((∏P∈D₂,P).absNorm);
    Z^short=comparisonFirst Z s.width/ (∏P∈D₁,P).absNorm ∧
    Z^along=comparisonSecond Z s.width X₁ X₂/ (∏P∈D₂,P).absNorm ∧
    short≤s.width/4 ∧ short≤L ∧ along≤L ∧
    s.width≤ Mcap+Bmask +along ∧ max 0 (s.width-along+xi)≤L ∧
    (length Z (Z^short)+length Z (Z^along)+z≤5*s.width/6 ∧
        length Z (Z^short)+length Z (Z^along)+6*κ*z≤s.width ∨
      max 0 (s.width-along+xi)+length Z (Z^short)+z≤5*s.width/6 ∧
        max 0 (s.width-along+xi)+length Z (Z^short)+6*κ*z≤s.width) := by
  have hbase : 0 < Z := zero_lt_one.trans hZ
  have hf : Real.logb Z (comparisonFirst Z s.width) = s.width/4 :=
    Real.logb_rpow hbase hZ.ne'
  have hl : Real.logb Z (comparisonSecond Z s.width X₁ X₂) = Real.logb Z (X₁*X₂)-s.width/4 := by
    rw [comparison_second_power Z s.width X₁ X₂ hZ hX₁ hX₂, Real.logb_rpow hbase hZ.ne']
  have hd₁ := divisor_reflection_range s hZ Mcap _ hwidth (show 1 ≤ comparisonFirst Z s.width from Real.one_le_rpow hZ.le (by linarith)) D₁ hD₁
  have hd₂ := divisor_reflection_range s hZ Mcap _ hwidth (show 1 ≤ comparisonSecond Z s.width X₁ X₂ by
      rw [comparison_second_power Z s.width X₁ X₂ hZ hX₁ hX₂]
      exact Real.one_le_rpow hZ.le (robust_balanced_long_nonneg s.width (Real.logb Z (X₁*X₂)) ell κ xi e
            s.width_nonneg hell hκ hxi hlarge hcap hreserve).2) D₂ hD₂
  dsimp only at hd₁ hd₂
  rw [hf] at hd₁
  rw [hl] at hd₂
  have hn₁ := (divisor_norm s D₁ hD₁).1
  have hn₂ := (divisor_norm s D₂ hD₂).1
  have hlog₁ := Real.logb_nonneg hZ hn₁
  have hlog₂ := Real.logb_nonneg hZ hn₂
  have hMcap : 0 ≤ Mcap := s.width_nonneg.trans hwidth
  have hLc : 0 ≤ L := by linarith
  have hslot : 0 ≤ (6*κ-1)*ell := mul_nonneg (by linarith) hell
  dsimp only
  refine ⟨hd₁.2.2, hd₂.2.2, by linarith, by linarith,
    by linarith, hd₂.2.1, max_le hLc (by linarith), ?_⟩
  have hp₁ : ∀ I ∈ D₁, Prime I := fun I hi =>
    CenteredMomentNaturalRowSource.support_prime s.puncture I (Finset.mem_powerset.mp hD₁ hi)
  have hp₂ : ∀ I ∈ D₂, Prime I := fun I hi =>
    CenteredMomentNaturalRowSource.support_prime s.puncture I (Finset.mem_powerset.mp hD₂ hi)
  let along := Real.logb Z (X₁*X₂)-s.width/4-Real.logb Z ((∏ P ∈ D₂, P).absNorm : ℝ)
  have halong : Real.logb Z (comparisonSecond Z s.width X₁ X₂/((∏ P ∈ D₂, P).absNorm : ℝ)) = along := by
    rw [← hd₂.2.2]
    exact Real.logb_rpow hbase hZ.ne'
  rcases show let short := length Z (comparisonFirst Z s.width / ((∏ I ∈ D₁, I).absNorm : ℝ)); let long := length Z (comparisonSecond Z s.width X₁ X₂ / ((∏ I ∈ D₂, I).absNorm : ℝ)); short+long+z ≤ 5*s.width/6 ∧ short+long+6*κ*z ≤ s.width ∨ 0 < Real.logb Z (comparisonSecond Z s.width X₁ X₂ / ((∏ I ∈ D₂, I).absNorm : ℝ)) ∧ max 0 (s.width-along+xi) +short+z ≤ 16*s.width/21+xi+4*e/7 ∧ max 0 (s.width-along+xi) +short+6*κ*z ≤ 13*s.width/14+xi+11*e/7 by
      have hM := s.width_nonneg
      dsimp only
      have hpos := comparison_positive Z s.width X₁ X₂ (zero_lt_one.trans hZ) hX₁ hX₂
      have hlog : Real.logb Z (comparisonSecond Z s.width X₁ X₂) = Real.logb Z (X₁*X₂)-s.width/4 := by
        rw [comparison_second_power Z s.width X₁ X₂ hZ hX₁ hX₂,
          Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne']
      have hn₂ := OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionBudget.product_norm_ge_one D₂ hp₂
      have hshort := show length Z (comparisonFirst Z s.width/((∏I∈D₁,I).absNorm:ℝ))≤s.width/4 by
          have hY:1≤comparisonFirst Z s.width:=Real.one_le_rpow hZ.le (by linarith)
          simpa only [length,comparisonFirst,Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne'] using Real.logb_le_logb_of_le hZ
                (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (max_le hY (div_le_self (zero_le_one.trans hY) (OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionBudget.product_norm_ge_one D₁ hp₁)))
      have hlong : length Z (comparisonSecond Z s.width X₁ X₂ / ((∏ I ∈ D₂, I).absNorm : ℝ)) ≤
          Real.logb Z (X₁*X₂)-s.width/4 := by
        rw [← hlog]
        exact Real.logb_le_logb_of_le hZ
          (zero_lt_one.trans_le (le_max_left 1 _)) (max_le (by
              rw [comparison_second_power Z s.width X₁ X₂ hZ hX₁ hX₂]
              exact Real.one_le_rpow hZ.le (robust_balanced_long_nonneg s.width _ ell κ xi e
                    hM hell hκ hxi hlarge hcap hreserve).2) (div_le_self hpos.2.le hn₂))
      by_cases hlo : length Z (comparisonFirst Z s.width / ((∏ I ∈ D₁, I).absNorm : ℝ))+
          length Z (comparisonSecond Z s.width X₁ X₂ / ((∏ I ∈ D₂, I).absNorm : ℝ))+z ≤ 5*s.width/6
      · refine Or.inl ⟨hlo, ?_⟩
        have hkc := mul_le_mul_of_nonneg_left hze (by linarith : 0 ≤ 6*κ)
        nlinarith
      · apply Or.inr
        obtain ⟨hellbound, hslot⟩ := robust_slot_budgets s.width _ ell κ e
          hell hκ hlarge hcap
        apply robust_reflected_low s.width _ _ ell z κ xi e (max 0 (s.width-along+xi)) hM (length_nonneg Z (comparisonFirst Z s.width / ((∏ I ∈ D₁, I).absNorm : ℝ)) hZ) hshort hell hz hze hκ
          hellbound hslot hxi he (by linarith) _ (by grind)
        rw [← CenteredMomentEnergyReferenceLowBranchGeometry.length_eq_max_log Z _ hZ (div_pos hpos.2 (zero_lt_one.trans_le hn₂))]
        exact lt_of_not_ge hlo with hc | hc
  · grind
  grind
