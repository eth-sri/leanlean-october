module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.UnrestrictedCharacters

@[expose] public noncomputable section

namespace OAI
open scoped Topology SchwartzMap Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace SecondPassIntegration
open FourierBridge

lemma logPhase_conjugate (t x : ℝ) : star (logPhase t x) = logPhase (-t) x := by
  unfold logPhase
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  push_cast
  ring

end SecondPassIntegration

namespace SecondPassArithmetic

section
open FirstCauchyArithmetic (supportMobius)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)
include hinj

theorem secondPreColumn_zero_of_common_overlap
    (Ψ : O →* ℂ) (m c d e k : O) (H : Finset ι → ℂ) (G S : Finset ι)
    (hSG : ¬ Disjoint S G) :
    secondPreColumn p hp hcop hg Ψ (m * ∏ i ∈ G, p i) c d e k H S = 0 := by
  simp only [secondPreColumn, show rowCoprimeMask (spans p) S (m * ∏ i ∈ G, p i) = 0 by
    rw [FirstPassCubeLabels.mask_mul _ hg S,
      commonProduct_mask p hg hinj S G, ite_eq_right hSG, mul_zero], mul_zero, zero_mul]

variable (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (G E : Finset ι) (hEG : E ⊆ G) (F V : Finset ι)
  (Ψ₁ Ψ₂ : O →* ℂ)
include hpr

theorem weighted_secondChildKernelPair_congr_off_common (m c d k₁ k₂ : O)
    (K lengthScale : Finset ι → Finset ι → ℂ)
    (hKL : ∀ S T, Disjoint G S → Disjoint G T → K S T = lengthScale S T) :
    let e := primeSubsetGenerator (spans p) E
    let r := secondMaskQuotient p E G hEG
    secondCommonWeight p hp hcop hg Ψ₁ Ψ₂ m r c d e k₁ k₂ V *
      secondChildKernelPair p hp hcop hg F V Ψ₁ Ψ₂ m r c d e k₁ k₂ K =
    secondCommonWeight p hp hcop hg Ψ₁ Ψ₂ m r c d e k₁ k₂ V *
      secondChildKernelPair p hp hcop hg F V Ψ₁ Ψ₂ m r c d e k₁ k₂ lengthScale := by
  dsimp only
  let e := primeSubsetGenerator (spans p) E
  let r := secondMaskQuotient p E G hEG
  let w := secondCommonWeight p hp hcop hg Ψ₁ Ψ₂ m r c d e k₁ k₂ V
  unfold secondChildKernelPair
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N hN
  apply Finset.sum_congr rfl
  intro M hM
  have hVN := Finset.disjoint_of_subset_right
    (Finset.mem_powerset.mp hN) disjoint_sdiff_self_right
  have hcoeff :
      w * (star (secondChildColumn p hp hcop hg Ψ₁ (m*r) (c*e*∏ i ∈ V, p i)
          (d*e*k₁) (fun _ => 1) N) *
        secondChildColumn p hp hcop hg Ψ₂ (m*r) (c*e*∏ i ∈ V, p i)
          (d*e*k₂) (fun _ => 1) M) =
      supportMobius (spans p) V *
        star (secondPreColumn p hp hcop hg Ψ₁ (m*(e*r)) c d e k₁ (fun _ => 1) <| V∪N) *
        secondPreColumn p hp hcop hg Ψ₂ (m*(e*r)) c d e k₂ (fun _ => 1) (V∪M) := by
    rw [secondPreColumn_union p hp hcop hg hpr Ψ₁ m r c d e k₁ (fun _ => 1) V N hVN,
      secondPreColumn_union p hp hcop hg hpr Ψ₂ m r c d e k₂ (fun _ => 1) V M <| Finset.disjoint_of_subset_right
        (Finset.mem_powerset.mp hM) disjoint_sdiff_self_right]
    simp only [w, secondCommonWeight, star_mul]
    ring
  change w * (_ * K (V∪N) (V∪M)) = w * (_ * lengthScale (V∪N) (V∪M))
  conv_lhs => rw [← mul_assoc w, hcoeff]
  conv_rhs => rw [← mul_assoc w, hcoeff]
  by_cases hGN : Disjoint G (V∪N)
  · by_cases hGM : Disjoint G (V∪M)
    · rw [hKL _ _ hGN hGM]
    · have hz := secondPreColumn_zero_of_common_overlap p hp hcop hg hinj Ψ₂ m c d e k₂
        (fun _ => 1) G (V∪M) fun h => hGM h.symm
      rw [secondMaskQuotient_spec p E G hEG] at hz
      rw [hz]
      ring
  · have hz := secondPreColumn_zero_of_common_overlap p hp hcop hg hinj Ψ₁ m c d e k₁
      (fun _ => 1) G (V∪N) fun h => hGN h.symm
    rw [secondMaskQuotient_spec p E G hEG] at hz
    rw [hz, star_zero]
    ring

theorem weighted_secondRayChild_congr_off_common (m c d k : O) (z : SecondRayIndex)
    (K lengthScale : Finset ι → Finset ι → ℂ)
    (hKL : ∀ S T, Disjoint G S → Disjoint G T → K S T = lengthScale S T) :
    let e := primeSubsetGenerator (spans p) E
    let r := secondMaskQuotient p E G hEG
    secondTotalWeight p hp hcop hg Ψ₁ Ψ₂ m r c d e k (z,V) *
      secondChildKernelPair p hp hcop hg F V (secondRayMinus Ψ₁ z) (secondRayPlus Ψ₂ z)
        m r c d e k (-k) K =
    secondTotalWeight p hp hcop hg Ψ₁ Ψ₂ m r c d e k (z,V) *
      secondChildKernelPair p hp hcop hg F V (secondRayMinus Ψ₁ z) (secondRayPlus Ψ₂ z)
        m r c d e k (-k) lengthScale := by
  dsimp only
  simp only [secondTotalWeight, mul_assoc]
  congr 1
  apply weighted_secondChildKernelPair_congr_off_common <;> assumption

end

section
open FirstPassCubeLabels (columnLog primeProductNorm jLabel)

section
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) [MaximalSpans p]

def secondExpansionQuotient (x : SecondExpansionData ι) : O :=
  if h : x.divisor ⊆ x.sourceCommon then
    secondMaskQuotient p x.divisor x.sourceCommon h else 0

omit [∀ (i : ι), span {p i} |>.IsMaximal] in
@[simp] theorem secondExpansionQuotient_of_subset (x : SecondExpansionData ι)
    (h : x.divisor ⊆ x.sourceCommon) :
    secondExpansionQuotient p x = secondMaskQuotient p x.divisor x.sourceCommon h := by
  simp [secondExpansionQuotient, h]

end
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)

def secondExpansionSource
    (F : Finset ι) (Ψ : O →* ℂ) (m c d : O) (z : SecondRayIndex)
    (s : Finset <| SecondExpansionData ι) (H₁ H₂ : Finset ι → ℂ)
    (W : 𝒮ℂ) (Y : ℝ) : ℂ :=
  ∑ x ∈ s,
    (Y : ℂ) * secondSourceCommonCoefficient p hg Ψ m c d x.sourceCommon x.divisor *
    (secondTotalWeight p hp hcop hg Ψ Ψ m (secondExpansionQuotient p x) c d
      (primeSubsetGenerator (spans p) x.divisor) x.frequency (z,x.overlap) *
    secondChildKernelPair p hp hcop hg F x.overlap (secondRayMinus Ψ z) (secondRayPlus Ψ z)
      m (secondExpansionQuotient p x) c d
      (primeSubsetGenerator (spans p) x.divisor) x.frequency (-x.frequency)
      (secondSourcePairKernel p (primeSubsetGenerator (spans p) x.divisor)
        x.frequency (fun A => H₁ <| x.sourceCommon∪A) (fun A => H₂ <| x.sourceCommon∪A) W Y))

end
open FirstCauchyArithmetic (supportMobius)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)

omit [DecidableEq ι] in
theorem secondInputCoefficient_norm_le (Ψ : O →* ℂ) (m c d : O) (G : Finset ι) :
    ‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ≤ ‖Ψ <| ∏ i ∈ G, p i‖ := by
  have hm : ‖rowCoprimeMask (spans p) G m‖ ≤ 1 := by
    unfold rowCoprimeMask
    split_ifs <;> norm_num
  simp only [secondInputCoefficient, norm_mul, norm_pow,  mul_one]
  calc
    _ ≤ ‖Ψ <| ∏ i ∈ G, p i‖ * 1 * 1 ^ 4 * 1 := by
      gcongr <;> exact finiteSquarefreeRow_norm_le_one _ hg G _
    _ = _ := by ring

end SecondPassArithmetic

namespace CubicEisenstein

lemma isUnit_quotient_span_iff (c d : O) :
    IsUnit (Ideal.Quotient.mk ⟮c⟯ d) ↔ IsCoprime c d := by
  constructor
  · intro hd
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hd
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hdiv : c ∣ d*b-1 := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_sub,map_mul,map_one,sub_eq_zero] using hb
    obtain ⟨k,hk⟩ := hdiv
    exact ⟨-k,b,by linear_combination hk⟩
  · rintro ⟨a,b,hab⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk ⟮c⟯ b, ?_⟩
    have hc : Ideal.Quotient.mk ⟮c⟯ c=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.subset_span <| by simp
    simpa only [map_add,map_mul,map_one,hc,mul_zero,zero_mul,zero_add,mul_comm] using (congrArg (Ideal.Quotient.mk ⟮c⟯) hab)

section
variable (c : O)

abbrev AffineUnitResidue :=
  {u : O ⧸ ⟮c⟯ // IsUnit (1+3*u)}

lemma affine_representative_condition (u : AffineUnitResidue c) :
    denominatorCondition c <| 1+3*GaussianShiftedPartition.representative c u.1 := by
  refine ⟨isUnit_quotient_span_iff c _ |>.mp ?_, ⟨_,by ring⟩⟩
  simpa only [map_add,map_mul,map_one,map_ofNat,
    GaussianShiftedPartition.representative_spec] using u.2

def affineResidueMap (u : AffineUnitResidue c) : AdmissibleResidue c :=
  ⟨Ideal.Quotient.mk ⟮3*c⟯
    <| 1+3*GaussianShiftedPartition.representative c u.1, by
    apply denominatorCondition_congr c _
      (1+3*GaussianShiftedPartition.representative c u.1) ?_ |>.mpr
      <| affine_representative_condition c u
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp
    exact denominatorRep_spec c _⟩

lemma affineResidueMap_bijective : Function.Bijective <| affineResidueMap c := by
  constructor
  · intro u v huv
    have hdiv : 3*c ∣ 1+3*GaussianShiftedPartition.representative c u.1-
        (1+3*GaussianShiftedPartition.representative c v.1) := by
      apply Ideal.mem_span_singleton.mp
      exact Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp <| congrArg Subtype.val huv
    obtain ⟨k,hk⟩ := hdiv
    have hk' : GaussianShiftedPartition.representative c u.1-
        GaussianShiftedPartition.representative c v.1=c*k := by
      have h3 : (3:O) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h3
      linear_combination hk
    apply Subtype.ext
    rw [← GaussianShiftedPartition.representative_spec c u.1,
      ← GaussianShiftedPartition.representative_spec c v.1]
    exact Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr
      <| Ideal.mem_span_singleton.mpr ⟨k,hk'⟩
  · intro r
    obtain ⟨u,hu⟩ := r.2.2
    have hd : denominatorRep c r.1=1+3*u := by linear_combination hu
    let q : AffineUnitResidue c := ⟨Ideal.Quotient.mk ⟮c⟯ u, by
      simpa only [hd,map_add,map_one,map_mul,map_ofNat] using (isUnit_quotient_span_iff c _ |>.mpr r.2.1)⟩
    refine ⟨q,Subtype.ext ?_⟩
    change Ideal.Quotient.mk ⟮3*c⟯
      (1+3*GaussianShiftedPartition.representative c q.1)=r.1
    rw [← denominatorRep_spec c r.1,hd]
    apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr
    apply Ideal.mem_span_singleton.mpr
    have hrep : c ∣ GaussianShiftedPartition.representative c q.1-u := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp
      exact GaussianShiftedPartition.representative_spec c q.1
    obtain ⟨k,hk⟩ := hrep
    exact ⟨k,by linear_combination 3*hk⟩

def affineResidueEquiv : AffineUnitResidue c ≃ AdmissibleResidue c :=
  Equiv.ofBijective (affineResidueMap c) <| affineResidueMap_bijective c

end

def unitsSubtypeEquiv (R : Type*) [Monoid R] : Rˣ ≃ {x : R // IsUnit x} where
  toFun u := ⟨u,u.isUnit⟩
  invFun x := x.2.unit
  left_inv u := Units.ext u.isUnit.unit_spec
  right_inv x := Subtype.ext x.2.unit_spec

section
variable (a b : O) (hab : IsCoprime a b)

def quotientProductEquiv :
    (O ⧸ ⟮a*b⟯) ≃+* (O ⧸ ⟮a⟯) × (O ⧸ ⟮b⟯) :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton a b).symm).trans
    <| Ideal.quotientMulEquivQuotientProd _ _ <| (Ideal.isCoprime_span_singleton_iff a b).mpr hab

def affineCRTEq :
    AffineUnitResidue (a*b) ≃ AffineUnitResidue a × AffineUnitResidue b :=
  quotientProductEquiv a b hab |>.toEquiv.subtypeEquiv (fun q => by
    rw [← MulEquiv.isUnit_map (quotientProductEquiv a b hab) (x := 1+3*q)]
    simp only [map_add,map_one,map_mul,map_ofNat,Prod.isUnit_iff]
    rfl) |>.trans Equiv.subtypeProdEquivProd

end

lemma affine_ramified_unit (n : ℕ) (q : O ⧸ ⟮lambda^n⟯) : IsUnit <| 1+3*q := by
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective q
  have hlam3 :=
    dvd_pow_self lambda (by decide : 2 ≠ 0) |>.trans lambda_sq_dvd_three
  have h := isUnit_quotient_span_iff (lambda^n) (1+3*d) |>.mpr (coprime_of_dvd_sub_one _ _ <| by convert hlam3.mul_right d using 1 ; ring).pow_left
  exact h

def affineRamifiedEquiv (n : ℕ) : AffineUnitResidue (lambda^n) ≃ (O ⧸ ⟮lambda^n⟯) :=
  Equiv.subtypeUnivEquiv <| affine_ramified_unit n

def affineUnramifiedEquiv (m : O) (hm : IsCoprime m (3:O)) :
    AffineUnitResidue m ≃ (O ⧸ ⟮m⟯)ˣ := by
  let h3 : IsUnit (3 : O ⧸ ⟮m⟯) := by
    simpa only [map_ofNat] using isUnit_quotient_span_iff m 3 |>.mpr hm
  let e : (O ⧸ ⟮m⟯) ≃ (O ⧸ ⟮m⟯) :=
    h3.unit.mulLeft.trans <| Equiv.addLeft 1
  refine e.subtypeEquiv (fun q => ?_) |>.trans (unitsSubtypeEquiv _).symm
  change IsUnit (1+3*q) ↔ IsUnit (1+(h3.unit : O ⧸ ⟮m⟯)*q)
  rw [h3.unit_spec]

def idealTotient (I : Ideal O) : ℕ := Nat.card (O ⧸ I)ˣ

lemma card_admissible_ramified_product (n : ℕ) (m : O)
    (hm : IsCoprime m (3:O)) (hlamm : IsCoprime lambda m) :
    Nat.card (AdmissibleResidue <| lambda^n*m) =
      Nat.card (O ⧸ ⟮lambda^n⟯) * idealTotient ⟮m⟯ := Eq.trans
    (Eq.trans (Nat.card_congr (affineResidueEquiv _).symm) <| Nat.card_congr <| affineCRTEq _ _ hlamm.pow_left)
    <| Eq.trans (Nat.card_congr <| Equiv.prodCongr (affineRamifiedEquiv n) <| affineUnramifiedEquiv m hm) <| Nat.card_prod _ _

lemma absNorm_span_lambda : Ideal.absNorm ⟮lambda⟯=3 := by
  let : Fact <| Nat.Prime 3 := ⟨Nat.prime_three⟩
  let : IsCyclotomicExtension {3^(0+1)} ℚ ActualEisensteinCubic.K := (inferInstance : IsCyclotomicExtension {3} ℚ ActualEisensteinCubic.K)
  exact IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one 3 0
    <| IsCyclotomicExtension.zeta_spec 3 ℚ ActualEisensteinCubic.K

lemma card_quotient_lambda_pow (n : ℕ) :
    Nat.card (O ⧸ ⟮lambda^n⟯)=3^n := by
  change Ideal.absNorm ⟮lambda^n⟯=3^n
  rw [← Ideal.span_singleton_pow,map_pow,absNorm_span_lambda]

theorem card_admissible_lambda_pow_mul (n : ℕ) (m : O)
    (hm : IsCoprime m (3:O)) :
    Nat.card (AdmissibleResidue <| lambda^n*m) = 3^n * idealTotient ⟮m⟯ := by
  rw [card_admissible_ramified_product n m hm
    <| hm.symm.of_isCoprime_of_dvd_left <| dvd_pow_self lambda (by decide : 2 ≠ 0) |>.trans lambda_sq_dvd_three,card_quotient_lambda_pow]

end CubicEisenstein

end OAI
