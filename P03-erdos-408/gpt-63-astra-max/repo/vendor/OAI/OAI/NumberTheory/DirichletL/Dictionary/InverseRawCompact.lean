module

public import OAI.NumberTheory.DirichletL.Inversion.InitialPhysicalSlots
public import OAI.NumberTheory.DirichletL.Descent.ClippedUniform
public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceAllocatedErrorMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseRawFourier
open scoped Classical SchwartzMap FourierTransform ContDiff
open MeasureTheory HeckeFamily HeckeDyadic HeckeDetectorDyadicBridge InverseInitialRawDictionary
open InverseMoment InverseInitialClippedColumns InverseInitialOverlapFourier FourierBridge
open JointLogSeparation

private theorem child_cover (Wref : ℝ→ℂ) (b D : ℝ) (hD : 0<D)
    (hWref : ∀x,Wref x≠0 → x≤b) (s : ℝ) :
    ∀I : Ideal O,I≠0 → childLogTest Wref s (𝒩 I/D)≠0 →
      I∈ConcretePrimeRowBridge.idealsUpTo ⌈D*b⌉₊ := by
  intro I hI hi
  apply finite_source_cover Wref D b hD hWref I hI
  intro hz
  exact hi <| by simp [childLogTest,hz]

section
variable (χ : Character) (inv : Bool) (g : 𝒮ℂ) (W : ℝ→ℂ) (lo hi : ℝ) (hlo : 0<lo)
  (hs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W) (Wref : ℝ→ℂ) (b c θ D : ℝ)
  (hc : 0<c) (hD : 0<D) (hWref : ∀x,Wref x≠0 → x≤b)
include hD hWref

theorem polynomial_mode_integrable :
    Integrable fun v:ℝ=>density g (Real.log c) v*
      polynomial χ inv (childLogTest Wref <| θ+v) D 0 0 := by
  simp_rw [polynomial_eq_finite χ inv (childLogTest Wref <| θ+_) D 0 0
    (ConcretePrimeRowBridge.idealsUpTo ⌈D*b⌉₊) <| child_cover Wref b D hD hWref _]
  simp only [HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,sub_zero,
    neg_zero,Complex.cpow_zero,mul_one,Finset.mul_sum]
  apply integrable_finsetSum
  intro I hI
  convert fourier_phase_integrable g
    (Real.log c+Real.log (𝒩 I/D))
    <| (D:ℂ)^(-(1/2:ℂ))*coefficient χ inv I*Wref (𝒩 I/D)*
      logPhase θ (Real.log <| 𝒩 I/D) using 1
  funext v
  simp only [density,childLogTest,logPhase_add_frequency,logPhase_add]
  ring

include hc in
theorem polynomial_clipped_fourier (hagree : ∀y,0<y → Wref y*W (c*y)=W (c*y)) :
    polynomial χ inv (clippedTest W c θ) D 0 0=
      ∫v:ℝ,density (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) (Real.log c) v*
        polynomial χ inv (childLogTest Wref <| θ+v) D 0 0 := by
  let S:=ConcretePrimeRowBridge.idealsUpTo ⌈D*b⌉₊
  rw [polynomial_eq_finite χ inv (clippedTest W c θ) D 0 0 S <| by
    intro I hI hi
    have hIp : 0<𝒩 I/D:=div_pos (by exact_mod_cast (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI)) hD
    apply finite_source_cover Wref D b hD hWref I hI
    intro hz
    have he:=hagree _ hIp
    rw [hz,zero_mul] at he
    exact hi <| by simp [clippedTest,childLogTest,←he]]
  simp_rw [polynomial_eq_finite χ inv (childLogTest Wref <| θ+_) D 0 0 S
    <| child_cover Wref b D hD hWref _]
  simp only [HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,sub_zero,
    neg_zero,Complex.cpow_zero,mul_one,Finset.mul_sum]
  have hint (I : Ideal O) : Integrable fun v:ℝ=>
      density (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) (Real.log c) v*
        ((D:ℂ)^(-(1/2:ℂ))*(coefficient χ inv I*childLogTest Wref (θ+v) (𝒩 I/D))) := by
    convert fourier_phase_integrable (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW)
      (Real.log c+Real.log (𝒩 I/D))
      <| (D:ℂ)^(-(1/2:ℂ))*coefficient χ inv I*Wref (𝒩 I/D)*
        logPhase θ (Real.log <| 𝒩 I/D) using 1
    funext v
    simp only [density,childLogTest,logPhase_add_frequency,logPhase_add]
    ring
  rw [integral_finsetSum _ fun I _=>hint I]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hz : I=0
  · subst I
    norm_num
  have hIp : 0<𝒩 I/D:=div_pos (by exact_mod_cast (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hz)) hD
  rw [clipped_test_fourier W lo hi hlo hs hW Wref c θ _ hc hIp <| hagree _ hIp,
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  ring

end
open HeckeInverseAmplification

theorem polynomial_clipped_energy {ι : Type*} (rows : Finset ι)
    (χ : ι→Character) (inv : Bool) (A : ι→ℂ)
    (W : ℝ→ℂ) (lo hi : ℝ) (hlo : 0<lo)
    (hs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (Wref : ℝ→ℂ) (b c θ D E : ℝ) (J : ℕ) (hc : 0<c) (hD : 0<D) (hE : 0≤E)
    (hWref : ∀x,Wref x≠0 → x≤b)
    (hagree : ∀y,0<y → Wref y*W (c*y)=W (c*y))
    (he : ∀s, (∑i∈rows,‖polynomial (χ i) inv (childLogTest Wref s) D 0 0*A i‖^2)
      ≤E*(1+‖s‖)^(2*J)) :
    (∑i∈rows,‖polynomial (χ i) inv (clippedTest W c θ) D 0 0*A i‖^2)≤
      E*(1+‖θ‖)^(2*J)*
        (∫v:ℝ,(1+‖v‖)^J*‖(𝓕 <| CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) v‖)^2 := by
  let g:=CubicReflectionKernel.logSchwartz W lo hi hlo hs hW
  let B:=density g <| Real.log c
  let φ : rows→ℝ→ℂ:=fun i v=>polynomial (χ i) inv (childLogTest Wref <| θ+v) D 0 0*A i
  have hint (i : rows) : Integrable fun v:ℝ=>B v*φ i v := by
    simpa only [B,φ,mul_assoc] using
      (polynomial_mode_integrable (χ i) inv g Wref b c θ D hD hWref).mul_const <| A i
  have hbound (v : ℝ) : (∑i:rows,‖φ i v‖^2)≤
      (E*(1+‖θ‖)^(2*J))*((1+‖v‖)^J)^2 := by
    dsimp only [φ]
    rw [Finset.sum_coe_sort rows fun i=>‖polynomial (χ i) inv (childLogTest Wref <| θ+v) D 0 0*A i‖^2]
    apply (he (θ+v)).trans
    have hh : 1+‖θ+v‖≤(1+‖θ‖)*(1+‖v‖) := by
      have hn:=norm_add_le θ v
      nlinarith [mul_nonneg (norm_nonneg θ) (norm_nonneg v)]
    calc
      _≤_:=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hE
      _= _:=by rw [mul_pow,pow_mul];ring
  have hh:=CenteredMomentHeckeWindowEnergy.finite_weighted_integral_energy B φ
    (fun v =>(1+‖v‖)^J) (by intro v;positivity)
    (E*(1+‖θ‖)^(2*J)) (by positivity) (by
      simpa only [B,density_norm] using AnalyticBridge.schwartz_fourier_one_plus_integrable g J) hint hbound
  have heq (i : rows) : (∫v:ℝ,B v*φ i v)=
      polynomial (χ i) inv (clippedTest W c θ) D 0 0*A i := by
    rw [polynomial_clipped_fourier (χ i) inv W lo hi hlo hs hW Wref b c θ D hc hD hWref hagree,
      ←integral_mul_const]
    apply integral_congr_ae
    filter_upwards with v
    dsimp [B,φ,g]
    ring
  simp_rw [heq] at hh
  rw [Finset.sum_coe_sort rows fun i=>‖polynomial (χ i) inv (clippedTest W c θ) D 0 0*A i‖^2] at hh
  simpa only [B,density_norm,g] using hh

theorem rawMoment_reference (data : RowData)
    (W : ℝ→ℂ) (lo hi : ℝ) (hlo : 0<lo)
    (hs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (Wref : ℝ→ℂ) (b c κ C : ℝ) (J : ℕ) (hC : 0≤C)
    (hWref : ∀x,Wref x≠0 → x≤b)
    (hagree : ∀y,0<y → Wref y*W y=W y)
    (he : ∀s,RawMoment data (childLogTest Wref s) c κ <| C*(1+‖s‖)^(2*J)) :
    RawMoment data W c κ
      <| C*(∫v:ℝ,(1+‖v‖)^J*‖(𝓕 <| CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) v‖)^2 := by
  intro H D hH hD hHD rows hrows
  have hh:=polynomial_clipped_energy rows data.character true (fun _=>1)
    W lo hi hlo hs hW Wref b 1 0 D (C*H*(H*max 1 D)^κ) J (by norm_num) hD
    (by positivity) hWref (by simpa using hagree) <| by
      intro s
      have hb:=he s H D hH hD hHD rows hrows
      grind
  rw [show clippedTest W 1 0=W by
    funext x
    simp [clippedTest,childLogTest,logPhase]] at hh
  simpa only [mul_one,one_mul,norm_zero,add_zero,one_pow,mul_assoc,mul_left_comm,mul_comm] using hh

end OAI.SevenEighths.DetectorDictionaryInverseRawFourier

namespace OAI.SevenEighths.DetectorDictionaryInverseRawCompact
open scoped Classical
open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseMoment FourierBridge
open HeckePrimeAnnular CenteredMomentOriginalReflectionErrorMass CenteredMomentCounting
open ActualEisensteinCubic

section
variable (χ : Character) (W : ℝ→ℂ)

lemma inverse_polynomial_all_ideals (D freq : ℝ) :
    polynomial χ true W D 0 freq =
      (D:ℂ)^(-(1/2:ℂ))*∑'I:HeckeIdeal,coefficient χ true I*annularWeight W D 0 freq I := by
  unfold polynomial
  congr 1
  have he : (∑'I:HeckeDyadic.NonzeroIdeal,coefficient χ true I.val*annularWeight W D 0 freq I.val)=
      ∑'I:HeckeIdeal,coefficient χ true I*annularWeight W D 0 freq I := by
    apply tsum_subtype_eq_of_support_subset (s:={I:HeckeIdeal|I≠0})
      (f:=fun I:HeckeIdeal=>coefficient χ true I*annularWeight W D 0 freq I)
    intro I hI hz
    subst I
    exact hI <| by norm_num
  simpa only [summand,HeckeDyadic.norm,annularWeight,mul_assoc] using he

theorem inverse_polynomial_bound (b B D freq : ℝ)
    (hB : 0≤B) (hD : 0<D) (hW : ∀x,‖W x‖≤B)
    (hs : Function.support W⊆Set.Iic b) :
    ‖polynomial χ true W D 0 freq‖≤128*max 1 b*B*Real.sqrt D := by
  rw [inverse_polynomial_all_ideals]
  apply normalized_linear_bound D _ hD
  have hh:=norm_tsum_ideal_ball (fun I =>coefficient χ true I*annularWeight W D 0 freq I)
    (max 1 b*D) B (by positivity) hB (by
      change coefficient χ true (0:HeckeIdeal)*_ = 0
      rw [coefficient_zero,zero_mul])
    (by
      intro I
      by_cases hI:I=0
      · subst I
        simpa only [coefficient_zero,zero_mul,norm_zero] using hB
      rw [norm_mul,annularWeight_zero_norm W D freq hD I hI]
      exact mul_le_mul (coefficient_norm_le χ true I) (hW _) (norm_nonneg _) zero_le_one |>.trans_eq
        <| one_mul B)
    <| by
      intro I hne
      exact div_le_iff₀ hD |>.mp (hs <| by
        intro hz
        exact hne <| by simp only [annularWeight,hz,zero_mul,mul_zero]) |>.trans
        <| mul_le_mul_of_nonneg_right (le_max_right 1 b) hD.le
  convert hh using 1; ring

end

lemma childLogTest_norm (W : ℝ→ℂ) (s x : ℝ) :
    ‖childLogTest W s x‖=‖W x‖ := by
  simp only [childLogTest,norm_mul,logPhase_norm,mul_one]

theorem inverse_reference_bound (W : 𝒮ℂ) (a b : ℝ) (ha : 0<a)
    (hs : Function.support W⊆Set.Icc a b) :
    ∃A:ℝ,0<A ∧ ∀(χ:Character) (s D:ℝ),0<D →
      ‖polynomial χ true (childLogTest W s) D 0 0‖≤A*Real.sqrt D := by
  obtain ⟨B,hB,hbound⟩:=compact_norm_bound W a b ha hs W.continuous
  refine ⟨128*max 1 b*B,by positivity,?_⟩
  intro χ s D hD
  apply inverse_polynomial_bound χ (childLogTest W s) b B D 0 hB.le hD
  · intro x
    simpa only [childLogTest_norm] using hbound x
  · intro x hx
    exact hs (by
      intro hz
      exact hx <| by simp only [childLogTest,hz,zero_mul]) |>.2

theorem nonzero_element_rows_card (rows : Finset NonzeroElement) (H : ℝ) (hH : 1≤H)
    (hrows : ∀v∈rows,𝒩 ⟮v.val⟯≤H) :
    (rows.card:ℝ)≤128*H := by
  have hh:=DescentFiberCost.finite_element_count_real (rows.image Subtype.val) H hH <| by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    rw [eisEmbedding_norm_sq_eq_absNorm_span]
    exact hrows v hv
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
  exact hh

theorem reference_energy_linear (W : 𝒮ℂ) (a b : ℝ) (ha : 0<a)
    (hs : Function.support W⊆Set.Icc a b) :
    ∃K:ℝ,0<K ∧ ∀(χ:NonzeroElement→Character) (rows:Finset NonzeroElement)
      (s H D:ℝ),1≤H → 0<D →
      (∀v∈rows,𝒩 ⟮v.val⟯≤H) →
      (∑v∈rows,‖polynomial (χ v) true (childLogTest W s) D 0 0‖^2)≤K*H*D := by
  obtain ⟨A,hA,hbound⟩:=inverse_reference_bound W a b ha hs
  refine ⟨128*A^2,by positivity,?_⟩
  intro χ rows s H D hH hD hrows
  calc
    _≤∑v∈rows,A^2*D := by
      apply Finset.sum_le_sum
      intro v _
      simpa only [mul_pow,Real.sq_sqrt hD.le] using (pow_le_pow_left₀ (norm_nonneg _) (hbound (χ v) s D hD) 2)
    _=(rows.card:ℝ)*(A^2*D) := by simp
    _≤_ := mul_le_mul_of_nonneg_right
      (nonzero_element_rows_card rows H hH hrows) <| by positivity
    _=_ := by ring

lemma scale_le_rows (c H D : ℝ) (hc : 0≤c) (hH : 1≤H)
    (_hD : 0<D) (hDH : D^(1+c)≤H) : D≤H := by
  by_cases hD1:D≤1
  · exact hD1.trans hH
  · exact le_of_eq_of_le (Real.rpow_one D).symm <| le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hD1) <| by linarith) hDH

lemma raw_majorant_ge_linear (C C0 H D κ s : ℝ) (J : ℕ)
    (hC : 0≤C) (hC0 : 0≤C0) (hH : 1≤H) (hκ : 0≤κ) :
    C0*H≤(C+C0)*(1+‖s‖)^(2*J)*H*(H*max 1 D)^κ := by
  have hb : 1≤H*max 1 D := hH.trans
    <| le_mul_of_one_le_right (by positivity) <| le_max_left _ _
  exact le_trans
    (mul_le_mul_of_nonneg_right (by linarith) <| by positivity)
    <| le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) <| one_le_pow₀ <| by linarith [norm_nonneg s]) <| by positivity) <| le_mul_of_one_le_right (by positivity) <| Real.one_le_rpow hb hκ

theorem rawMoment_of_large_rows_ge_one (W : 𝒮ℂ) (a b : ℝ) (ha : 0<a)
    (hs : Function.support W⊆Set.Icc a b) (H0 : ℝ) (hH0 : 1≤H0) :
    ∃C0:ℝ,0<C0 ∧ ∀(data:RowData) (c κ C:ℝ) (J:ℕ),
      0≤c → 0≤κ → 0≤C →
      (∀(s H D:ℝ),H0≤H → 1≤D → D^(1+c)≤H →
        ∀rows:Finset NonzeroElement,
          (∀v∈rows,𝒩 ⟮v.val⟯≤H) →
          (∑v∈rows,‖polynomial (data.character v) true (childLogTest W s) D 0 0‖^2)≤
            C*(1+‖s‖)^(2*J)*H*(H*max 1 D)^κ) →
      ∀s:ℝ,RawMoment data (childLogTest W s) c κ <| (C+C0)*(1+‖s‖)^(2*J) := by
  obtain ⟨K,hK,hbound⟩:=reference_energy_linear W a b ha hs
  refine ⟨K*H0,by positivity,?_⟩
  intro data c κ C J hc hκ hC hlarge s H D hH hD hDH rows hrows
  have hsmall (hDH0:D≤H0) :
      (∑v∈rows,‖polynomial (data.character v) true (childLogTest W s) D 0 0‖^2)≤
        (C+K*H0)*(1+‖s‖)^(2*J)*H*(H*max 1 D)^κ := le_trans
      (le_trans (hbound data.character rows s H D hH hD hrows) <| mul_le_mul_of_nonneg_left hDH0 <| by positivity)
      <| le_of_eq_of_le
        (by ring)
        <| raw_majorant_ge_linear C (K*H0) H D κ s J hC (by positivity) hH hκ
  by_cases hHH0:H≤H0
  · exact hsmall <| scale_le_rows c H D hc hH hD hDH |>.trans hHH0
  by_cases hD1:D≤1
  · exact hsmall <| hD1.trans hH0
  · apply hlarge s H D (le_of_not_ge hHH0) (le_of_not_ge hD1) hDH rows hrows |>.trans
    gcongr
    exact le_add_of_nonneg_right <| by positivity

end OAI.SevenEighths.DetectorDictionaryInverseRawCompact
