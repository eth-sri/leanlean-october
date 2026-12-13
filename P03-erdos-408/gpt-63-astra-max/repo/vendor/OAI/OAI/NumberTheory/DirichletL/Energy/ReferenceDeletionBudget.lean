module

public import OAI.NumberTheory.DirichletL.Moments.CommonMaskExpansion
public import OAI.NumberTheory.DirichletL.Moments.LiveCapacity

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionBudget
open scoped Classical
open HeckeFamily CenteredMomentCommonMaskExpansion CenteredMomentReflectionMass
open CenteredMomentReflectionDeletion UniqueFactorizationMonoid

lemma product_norm_ge_one (D:HeckeIdeals)(hD:∀I∈D,Prime I):
    (1:ℝ)≤(∏I∈D,I).absNorm:=by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr <| subset_product_nonzero D hD

lemma weighted_inverse_sqrt (I:HeckeIdeal)(hI:I≠0)(t:ℝ)(ht:t≤1/2):
    weight I*𝒩 I^t≤1:=by
  have hn:(1:ℝ)≤I.absNorm:=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hp :=zero_lt_one.trans_le hn
  rw [weight,Real.sqrt_eq_rpow,←Real.rpow_neg hp.le,←Real.rpow_add hp]
  exact Real.rpow_le_one_of_one_le_of_nonpos hn <| by linarith

lemma powerset_square_subpower (eps:ℝ)(heps:0<eps):
    ∃C:ℝ,0<C ∧ ∀(R:HeckeIdeals)(_hR:∀I∈R,Prime I),
      (R.powerset.card:ℝ)^2≤C*𝒩 (∏I∈R,I)^eps:=by
  obtain ⟨C,hC,hb⟩:=HeckeDeletionBounds.constant_pow_primeSupport_bound 4 eps (by norm_num) heps
  refine ⟨C,hC,?_⟩
  intro R hR
  have hs:IdealMobiusDivisorSum.primeSupport (∏I∈R,I)=R:=by
    simp [IdealMobiusDivisorSum.primeSupport,show normalizedFactors (∏I∈R,I)=R.val by
      simpa using normalizedFactors_prod_of_prime (m:=R.val) hR]
  have hh:=hb (∏I∈R,I) <| subset_product_nonzero R hR
  rw [hs] at hh
  convert hh using 1
  rw [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,←pow_mul, mul_comm R.card 2,pow_mul]
  norm_num

variable {α:Type*}

lemma weighted_uniform_term (R D₁ D₂:HeckeIdeals)
    (hR:∀I∈R,Prime I)(hD₁:D₁⊆R)(hD₂:D₂⊆R)(J:Finset α)
    (b M:α→ℝ)(hM:∀i∈J,0≤M i)(t:ℝ)(ht:t≤1/2):
    uniformMajorant R D₁ D₂ J b M*𝒩 (∏I∈D₂,I)^t≤
      ∏i∈J,Real.sqrt (max 1 <| b i)*M i*(∑I∈R,weight I):=by
  have hn₂:=subset_product_nonzero D₂ fun I hi=>hR I <| hD₂ hi
  have hw₁:weight (∏I∈D₁,I)≤1:=by
    simpa using weighted_inverse_sqrt (∏I∈D₁,I)
      (subset_product_nonzero D₁ fun I hi=>hR I <| hD₁ hi) 0 <| by norm_num
  have hw₂:=weighted_inverse_sqrt (∏I∈D₂,I) hn₂ t ht
  have hprod:0≤∏i∈J,Real.sqrt (max 1 <| b i)*M i*(∑I∈R,weight I):=
    Finset.prod_nonneg fun i hi=>mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) <| hM i hi)
      <| Finset.sum_nonneg fun I _=>weight_nonneg I
  unfold uniformMajorant
  exact le_of_eq_of_le
    (by ring)
    <| le_of_le_of_eq
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hw₁ hw₂ (mul_nonneg (weight_nonneg _) <| Real.rpow_nonneg (Nat.cast_nonneg _) t)
          zero_le_one |>.trans_eq <| one_mul 1) hprod)
      <| one_mul _

lemma slot_majorant_mass (R:HeckeIdeals)(hR:∀I∈R,Prime I)
    (F:Finset α)(b M:α→ℝ)(hM:∀i∈F,0≤M i):
    (∑J∈F.powerset,∏i∈J,Real.sqrt (max 1 <| b i)*M i*(∑I∈R,weight I))≤
      (∏i∈F,max 1 (Real.sqrt (max 1 <| b i)*M i))*(∏I∈R,localMass I)^F.card:=by
  rw [←Finset.prod_one_add]
  have he :=
    one_add_sum_weight R |>.trans <| deletion_le_euler R hR
  have hp (i:α)(hi:i∈F):1+Real.sqrt (max 1 <| b i)*M i*(∑I∈R,weight I)≤
      max 1 (Real.sqrt (max 1 <| b i)*M i)*(∏I∈R,localMass I):=by
    have h1:=le_max_left 1 <| Real.sqrt (max 1 <| b i)*M i
    have h2:=le_max_right 1 <| Real.sqrt (max 1 <| b i)*M i
    have hs:0≤∑I∈R,weight I:=Finset.sum_nonneg fun I _=>weight_nonneg I
    nlinarith
  exact le_of_le_of_eq (Finset.prod_le_prod₀ (fun i hi=>add_nonneg zero_le_one
        <| mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) <| hM i hi)
          <| Finset.sum_nonneg fun I _=>weight_nonneg I) hp) <| by rw [Finset.prod_mul_distrib,Finset.prod_const]

theorem weighted_uniform_mass_subpower (F:Finset α)(b M:α→ℝ)(hM:∀i∈F,0≤M i)
    (eps:ℝ)(heps:0<eps):
    ∃C:ℝ,0<C ∧ ∀(R:HeckeIdeals)(_hR:∀I∈R,Prime I),
      ∀t:ℝ,t≤1/2→
      (∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈F.powerset,
        uniformMajorant R D₁ D₂ J b M*𝒩 (∏I∈D₂,I)^t)≤
        C*𝒩 (∏I∈R,I)^eps:=by
  obtain ⟨Cc,hCc,hcard⟩:=powerset_square_subpower (eps/2) <| by linarith
  let delta:=eps/(2*((F.card:ℝ)+1))
  obtain ⟨Ce,hCe,heuler⟩:=euler_mass_subpower delta <| div_pos heps <| by positivity
  let A :=∏i∈F,max 1 (Real.sqrt (max 1 <| b i)*M i)
  have hA:0<A:=Finset.prod_pos fun i _=>lt_of_lt_of_le zero_lt_one <| le_max_left _ _
  refine ⟨Cc*A*Ce^F.card,by positivity,?_⟩
  intro R hR t ht
  have hsum:(∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈F.powerset,
      uniformMajorant R D₁ D₂ J b M*𝒩 (∏I∈D₂,I)^t)≤
      (R.powerset.card:ℝ)^2*(∑J∈F.powerset,
        ∏i∈J,Real.sqrt (max 1 <| b i)*M i*(∑I∈R,weight I)):=by
    calc
      _≤∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈F.powerset,
          ∏i∈J,Real.sqrt (max 1 <| b i)*M i*(∑I∈R,weight I):=by
        apply Finset.sum_le_sum;intro D₁ hD₁
        apply Finset.sum_le_sum;intro D₂ hD₂
        apply Finset.sum_le_sum;intro J hJ
        exact weighted_uniform_term R D₁ D₂ hR (Finset.mem_powerset.mp hD₁)
          (Finset.mem_powerset.mp hD₂) J b M (fun i hi=>hM i <| Finset.mem_powerset.mp hJ hi) t ht
      _=_:=by simp only [Finset.sum_const,nsmul_eq_mul];ring
  let N:ℝ:=(∏I∈R,I).absNorm
  have hN :=product_norm_ge_one R hR
  have hN0 :=zero_lt_one.trans_le hN
  have hpow:(∏I∈R,localMass I)^F.card≤Ce^F.card*N^(eps/2):=le_trans
      (pow_le_pow_left₀
        (Finset.prod_nonneg fun I hi=>localMass_nonneg I <| hR I hi) (heuler R hR) _)
      <| le_of_eq_of_le
        (by rw [mul_pow,←Real.rpow_mul_natCast hN0.le])
        <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN <| by
        dsimp [delta]
        rw [div_mul_eq_mul_div]
        apply div_le_iff₀ (by positivity:0<2*((F.card:ℝ)+1)) |>.mpr
        nlinarith) <| by positivity
  calc
    _≤_:=
      hsum.trans <| mul_le_mul_of_nonneg_left (slot_majorant_mass R hR F b M hM) <| sq_nonneg _
    _ ≤ Cc*A*Ce^F.card*N^eps :=
      le_of_le_of_eq (mul_le_mul (hcard R hR) (mul_le_mul_of_nonneg_left hpow hA.le)
        (mul_nonneg hA.le <| pow_nonneg (Finset.prod_nonneg fun I hi=>localMass_nonneg I <| hR I hi) _)
        <| by positivity) <| by
      rw [show Cc*N^(eps/2)*(A*(Ce^F.card*N^(eps/2)))=
        Cc*A*Ce^F.card*(N^(eps/2)*N^(eps/2)) by ring,←Real.rpow_add hN0]
      congr 2
      ring

end OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionBudget
