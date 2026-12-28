module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowDeletedGeometry

public section

namespace OAI.SevenEighths.CenteredMomentEnergyOriginalHighReflectionGeometry

open CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyReferenceDivisors CenteredMomentEnergyReferenceLowBranchGeometry

local notation "O"=>HeckeFamily.O

lemma deleted_length_le (Z X N)(hZ:1<Z)(hX:0<X)(hN:1≤N):
    length Z (X/N)≤length Z X :=Real.logb_le_logb_of_le hZ (zero_lt_one.trans_le (le_max_left 1 _))
    (max_le_max_left 1 (div_le_self hX.le hN))

theorem actual_deleted_gates {Z Bmask bΦ }(s:NaturalState Z Bmask bΦ)
    (hZ:1<Z)(hM:0<s.width)(hB:0≤Bmask)(Mcap L X₁ X₂ ell z κ xi)
    (hwidth:s.width≤Mcap)(hL:Mcap+Bmask+xi≤L)
    (hX₁:0<X₁)(hX₂:0<X₂)(hell:0≤ell)(hz:0≤z)(hze:z≤ell)
    (hκ:3/4≤κ)(hxi:0≤xi)(hxiM:xi≤s.width/14)
    (hshort:length Z X₁≤s.width/4)
    (hlarge:5*s.width/6≤length Z X₁+length Z X₂+ell)
    (hcap:length Z X₁+length Z X₂+6*κ*ell≤s.width)
    (D₁ D₂:Finset (Ideal O))
    (hD₁:D₁∈(CompletedGauss.primeSupport s.puncture).powerset)
    (hD₂:D₂∈(CompletedGauss.primeSupport s.puncture).powerset):
    let short:=Real.logb Z (X₁/ (∏P∈D₁,P).absNorm);
    let along:=Real.logb Z (X₂/ (∏P∈D₂,P).absNorm);
    Z^short=X₁/ (∏P∈D₁,P).absNorm ∧
    Z^along=X₂/ (∏P∈D₂,P).absNorm ∧
    short≤s.width/4 ∧ short≤L ∧ along≤L ∧
    s.width≤ Mcap+Bmask +along ∧ max 0 (s.width-along+xi)≤L ∧
    (length Z (Z^short)+length Z (Z^along)+z≤5*s.width/6 ∧
        length Z (Z^short)+length Z (Z^along)+6*κ*z≤s.width ∨
      max 0 (s.width-along+xi)+length Z (Z^short)+z≤5*s.width/6 ∧
        max 0 (s.width-along+xi)+length Z (Z^short)+6*κ*z≤s.width) :=by
  dsimp only
  have hZ0:=zero_lt_one.trans hZ
  obtain ⟨hn₁,hc₁⟩:=divisor_norm s D₁ hD₁
  obtain ⟨hn₂,hc₂⟩:=divisor_norm s D₂ hD₂
  have hp₁:=div_pos hX₁ (zero_lt_one.trans_le hn₁)
  have hp₂:=div_pos hX₂ (zero_lt_one.trans_le hn₂)
  have he₁:=Real.rpow_logb hZ0 hZ.ne' hp₁
  have he₂:=Real.rpow_logb hZ0 hZ.ne' hp₂
  have hd₁:=deleted_length_le Z X₁ _ hZ hX₁ hn₁
  have hd₂:=deleted_length_le Z X₂ _ hZ hX₂ hn₂
  have hraw₁:Real.logb Z (X₁/((∏P∈D₁,P).absNorm:ℝ))≤
      length Z (X₁/((∏P∈D₁,P).absNorm:ℝ)):=by
    rw [length_eq_max_log Z _ hZ hp₁];simp
  have hraw₂:Real.logb Z (X₂/((∏P∈D₂,P).absNorm:ℝ))≤
      length Z (X₂/((∏P∈D₂,P).absNorm:ℝ)):=by
    rw [length_eq_max_log Z _ hZ hp₂];simp
  have hlen₁:=length_nonneg Z X₁ hZ
  have hlen₂:=length_nonneg Z X₂ hZ
  have hslot:0≤6*κ*ell:=by positivity
  have hl:=show 0<Real.logb Z X₂ ∧ length Z X₂=Real.logb Z X₂ ∧ 1≤X₂ by
      have hbudget:=slot_budgets s.width (length Z X₁+length Z X₂) ell κ hM.le hell hκ hlarge (by linarith)
      have hpos:0<length Z X₂:=by linarith
      have he:=length_eq_max_log Z X₂ hZ hX₂
      have hl:0<Real.logb Z X₂:=by
        grind
      refine ⟨hl,he.trans (max_eq_right hl.le),?_⟩
      by_contra hn
      have hh:=Real.logb_le_logb_of_le hZ hX₂ (le_of_not_ge hn)
      rw [Real.logb_one] at hh
      linarith
  have hrange:=divisor_reflection_range s hZ Mcap X₂ hwidth hl.2.2 D₂ hD₂
  dsimp only at hrange
  have hlogdiv:=Real.logb_div (b:=Z) hX₂.ne' (zero_lt_one.trans_le hn₂).ne'
  rw [←hlogdiv] at hrange
  have hL0:0≤L:=by linarith
  refine ⟨he₁,he₂,by linarith,by linarith,by linarith,hrange.2.1,
    max_le hL0 (by linarith),?_⟩
  rw [he₁,he₂]
  by_cases hd:length Z (X₁/((∏P∈D₁,P).absNorm:ℝ))+
      length Z (X₂/((∏P∈D₂,P).absNorm:ℝ))+z≤5*s.width/6
  · refine Or.inl ⟨hd,?_⟩
    have hkz:=mul_le_mul_of_nonneg_left hze (by linarith:0≤6*κ)
    linarith
  · obtain ⟨he,hbudget⟩:=slot_budgets s.width (length Z X₁+length Z X₂) ell κ
      hM.le hell hκ hlarge (by linarith)
    have hlow:=reflected_low s.width (length Z (X₁/ (∏P∈D₁,P).absNorm))
      (Real.logb Z (X₂/ (∏P∈D₂,P).absNorm)) ell z κ xi
      (max 0 (s.width-Real.logb Z (X₂/ (∏P∈D₂,P).absNorm)+xi))
      hM.le (length_nonneg Z _ hZ)
      (hd₁.trans hshort) hell hz hze hκ he hbudget hxi
      (by rw [←length_eq_max_log Z _ hZ hp₂];exact lt_of_not_ge hd) le_rfl
    grind
