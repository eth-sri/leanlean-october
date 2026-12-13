module

public import OAI.NumberTheory.DirichletL.Detector.LowSeparated

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical
open MeasureTheory

variable (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))

section
variable (J : ℕ)

def gaussianJointMoment (R : ℝ) : ℝ :=
  ∫t : ℝ,(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖

lemma gaussianJointMoment_nonneg (R : ℝ) : 0≤gaussianJointMoment V hV J R := by
  apply integral_nonneg
  intro t
  positivity

lemma gaussianJointMoment_power_bound (A : ℝ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→gaussianJointMoment V hV J R≤C*R^(-A) := by
  obtain ⟨L,hL,hbox⟩ := hV.isBounded.exists_pos_norm_le
  exact gaussianLogWindow_fourier_moment V hV L hL.le (by
    intro s hs
    simpa only [Real.norm_eq_abs] using hbox s <| subset_tsupport V hs) A J

end

lemma gaussianJointMoment_polynomial_decay (J N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→gaussianJointMoment V hV J R≤C/(1+R)^N := by
  obtain ⟨B,hB,hzero⟩ := gaussianJointMoment_power_bound V hV J 0
  obtain ⟨C,hC,hdecay⟩ := gaussianJointMoment_power_bound V hV J (N:ℝ)
  refine ⟨(B+C)*(2:ℝ)^N,by positivity,?_⟩
  intro R hR
  have hden : 0<(1+R)^N := pow_pos (by linarith) _
  by_cases hr1 : R≤1
  · have hh := hzero R hR
    simp only [neg_zero,Real.rpow_zero,mul_one] at hh
    apply hh.trans
    apply le_div_iff₀ hden |>.mpr
    have hp : (1+R)^N≤(2:ℝ)^N := pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [mul_nonneg hC.le (pow_nonneg (by norm_num : (0:ℝ)≤2) N)]
  · have hh := hdecay R hR
    rw [Real.rpow_neg hR.le,Real.rpow_natCast] at hh
    apply hh.trans
    apply le_div_iff₀ hden |>.mpr
    have hp : (1+R)^N≤(2*R)^N := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hm := mul_le_mul_of_nonneg_left hp <| show 0≤C*(R^N)⁻¹ by positivity
    rw [mul_pow] at hm
    have hn : R^N≠0 := ne_of_gt <| pow_pos hR _
    rw [show C*(R^N)⁻¹*((2:ℝ)^N*R^N)=C*(2:ℝ)^N by field_simp] at hm
    exact hm.trans <| by nlinarith [mul_nonneg hB.le (pow_nonneg (by norm_num : (0:ℝ)≤2) N)]

section
variable (J : ℕ)

theorem gaussianJointMoment_summed (s : ℝ) (hs : 0<s) :
    ∃C : ℝ,0<C ∧ ∀Z : ℝ,0<Z→
      Summable (fun j : ℕ=>((2:ℝ)^j)^s*gaussianJointMoment V hV J ((2:ℝ)^j/Z)) ∧
      (∑'j : ℕ,((2:ℝ)^j)^s*gaussianJointMoment V hV J ((2:ℝ)^j/Z))≤C*Z^s := by
  obtain ⟨N,hN⟩ := exists_nat_gt s
  obtain ⟨B,hB,hbound⟩ := gaussianJointMoment_polynomial_decay V hV J N
  obtain ⟨C,hC,hkernel⟩ := CompletedDyadic.kernel_sum_bound s (N:ℝ) hs hN
  refine ⟨B*C,by positivity,?_⟩
  intro Z hZ
  obtain ⟨hks,hkt⟩ := hkernel Z⁻¹ <| inv_pos.mpr hZ
  have hb (j : ℕ) : ((2:ℝ)^j)^s*gaussianJointMoment V hV J ((2:ℝ)^j/Z)≤
      B*CompletedDyadic.kernelTerm Z⁻¹ s (N:ℝ) j := by
    simpa only [CompletedDyadic.kernelTerm,Real.rpow_natCast,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using (mul_le_mul_of_nonneg_left (hbound ((2:ℝ)^j/Z) <| div_pos (by positivity) hZ)
      <| Real.rpow_nonneg (by positivity : (0:ℝ)≤2^j) s)
  have hnon (j : ℕ) : 0≤((2:ℝ)^j)^s*gaussianJointMoment V hV J ((2:ℝ)^j/Z) :=
    mul_nonneg (Real.rpow_nonneg (by positivity : (0:ℝ)≤2^j) s) <| gaussianJointMoment_nonneg V hV J _
  have hsum := Summable.of_nonneg_of_le hnon hb <| hks.mul_left B
  refine ⟨hsum,?_⟩
  exact le_trans
    (le_of_le_of_eq (hsum.tsum_le_tsum hb <| hks.mul_left B) tsum_mul_left)
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hkt hB.le) <| by rw [Real.inv_rpow hZ.le,Real.rpow_neg hZ.le,inv_inv]; ring

def gaussianWeightedMoment (k R : ℝ) : ℝ := R^k*gaussianJointMoment V hV J R

lemma gaussianWeightedMoment_nonneg (k R : ℝ) (hR : 0≤R) : 0≤gaussianWeightedMoment V hV J k R := by
  exact mul_nonneg (Real.rpow_nonneg hR _) <| gaussianJointMoment_nonneg V hV J R

lemma gaussianWeightedMoment_power_bound (k A : ℝ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→gaussianWeightedMoment V hV J k R≤C*R^(-A) := by
  obtain ⟨C,hC,hb⟩ := gaussianJointMoment_power_bound V hV J <| A+k
  refine ⟨C,hC,?_⟩
  intro R hR
  have hh := mul_le_mul_of_nonneg_left (hb R hR) <| Real.rpow_nonneg hR.le k
  change R^k*gaussianJointMoment V hV J R≤_
  exact le_of_le_of_eq hh <| by
      rw [←mul_assoc,mul_comm (R^k) C,mul_assoc,←Real.rpow_add hR]
      congr 2
      ring

lemma gaussianWeightedMoment_polynomial_decay (k : ℝ) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→gaussianWeightedMoment V hV J k R≤C/(1+R)^N := by
  obtain ⟨B,hB,hzero⟩ := gaussianWeightedMoment_power_bound V hV J k 0
  obtain ⟨C,hC,hdecay⟩ := gaussianWeightedMoment_power_bound V hV J k (N:ℝ)
  refine ⟨(B+C)*(2:ℝ)^N,by positivity,?_⟩
  intro R hR
  have hden : 0<(1+R)^N := pow_pos (by linarith) _
  by_cases hr1 : R≤1
  · have hh := hzero R hR
    simp only [neg_zero,Real.rpow_zero,mul_one] at hh
    apply hh.trans
    apply le_div_iff₀ hden |>.mpr
    have hp : (1+R)^N≤(2:ℝ)^N := pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [mul_nonneg hC.le (pow_nonneg (by norm_num : (0:ℝ)≤2) N)]
  · have hh := hdecay R hR
    rw [Real.rpow_neg hR.le,Real.rpow_natCast] at hh
    apply hh.trans
    apply le_div_iff₀ hden |>.mpr
    have hp : (1+R)^N≤(2*R)^N := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hm := mul_le_mul_of_nonneg_left hp <| show 0≤C*(R^N)⁻¹ by positivity
    rw [mul_pow] at hm
    have hn : R^N≠0 := ne_of_gt <| pow_pos hR _
    rw [show C*(R^N)⁻¹*((2:ℝ)^N*R^N)=C*(2:ℝ)^N by field_simp] at hm
    exact hm.trans <| by nlinarith [mul_nonneg hB.le (pow_nonneg (by norm_num : (0:ℝ)≤2) N)]

theorem gaussianWeightedMoment_summed (k s : ℝ) (hs : 0<s) :
    ∃C : ℝ,0<C ∧ ∀Z : ℝ,0<Z→
      Summable (fun j : ℕ=>((2:ℝ)^j)^s*gaussianWeightedMoment V hV J k ((2:ℝ)^j/Z)) ∧
      (∑'j : ℕ,((2:ℝ)^j)^s*gaussianWeightedMoment V hV J k ((2:ℝ)^j/Z))≤C*Z^s := by
  obtain ⟨N,hN⟩ := exists_nat_gt s
  obtain ⟨B,hB,hbound⟩ := gaussianWeightedMoment_polynomial_decay V hV J k N
  obtain ⟨C,hC,hkernel⟩ := CompletedDyadic.kernel_sum_bound s (N:ℝ) hs hN
  refine ⟨B*C,by positivity,?_⟩
  intro Z hZ
  obtain ⟨hks,hkt⟩ := hkernel Z⁻¹ <| inv_pos.mpr hZ
  have hb (j : ℕ) : ((2:ℝ)^j)^s*gaussianWeightedMoment V hV J k ((2:ℝ)^j/Z)≤
      B*CompletedDyadic.kernelTerm Z⁻¹ s (N:ℝ) j := by
    simpa only [CompletedDyadic.kernelTerm,Real.rpow_natCast,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using (mul_le_mul_of_nonneg_left (hbound ((2:ℝ)^j/Z) <| div_pos (by positivity) hZ)
      <| Real.rpow_nonneg (by positivity : (0:ℝ)≤2^j) s)
  have hnon (j : ℕ) : 0≤((2:ℝ)^j)^s*gaussianWeightedMoment V hV J k ((2:ℝ)^j/Z) :=
    mul_nonneg (Real.rpow_nonneg (by positivity : (0:ℝ)≤2^j) s) <| gaussianWeightedMoment_nonneg V hV J k _ <| by positivity
  have hsum := Summable.of_nonneg_of_le hnon hb <| hks.mul_left B
  refine ⟨hsum,?_⟩
  exact le_trans
    (le_of_le_of_eq (hsum.tsum_le_tsum hb <| hks.mul_left B) tsum_mul_left)
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hkt hB.le) <| by rw [Real.inv_rpow hZ.le,Real.rpow_neg hZ.le,inv_inv]; ring

def gaussianRemoteMoment (s Z A : ℝ) (j : ℕ) : ℝ :=
  if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
    ((2:ℝ)^j)^s*gaussianJointMoment V hV J ((2:ℝ)^j/Z)
  else 0

end

theorem gaussianRemoteMoment_summed (J N : ℕ) (s : ℝ) (hs : 0<s) :
    ∃C : ℝ,0<C ∧ ∀Z A : ℝ,0<Z→1≤A→
      Summable (gaussianRemoteMoment V hV J s Z A) ∧
      (∑'j : ℕ,gaussianRemoteMoment V hV J s Z A j)≤C*Z^s/A^N := by
  obtain ⟨Cm,hCm,hm⟩ := gaussianWeightedMoment_summed V hV J (-(N:ℝ)) s hs
  obtain ⟨Cp,hCp,hp⟩ := gaussianWeightedMoment_summed V hV J (N:ℝ) s hs
  refine ⟨Cm+Cp,by positivity,?_⟩
  intro Z A hZ hA
  have hAp := lt_of_lt_of_le zero_lt_one hA
  have hAN := pow_pos hAp N
  obtain ⟨hsm,htm⟩ := hm Z hZ
  obtain ⟨hsp,htp⟩ := hp Z hZ
  let U := fun j=>
    (((2:ℝ)^j)^s*gaussianWeightedMoment V hV J (-(N:ℝ)) ((2:ℝ)^j/Z)+
      ((2:ℝ)^j)^s*gaussianWeightedMoment V hV J (N:ℝ) ((2:ℝ)^j/Z))/A^N
  have hU : Summable U := hsm.add hsp |>.div_const _
  have hnon (j : ℕ) : 0≤gaussianRemoteMoment V hV J s Z A j := by
    unfold gaussianRemoteMoment
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) <| gaussianJointMoment_nonneg V hV J _
    · rfl
  have hb (j : ℕ) : gaussianRemoteMoment V hV J s Z A j≤U j := by
    let R := (2:ℝ)^j/Z
    have hR : 0<R := div_pos (by positivity) hZ
    have hM : 0≤gaussianJointMoment V hV J R := gaussianJointMoment_nonneg V hV J R
    unfold gaussianRemoteMoment
    split_ifs with hj
    · have he : A^N≤R^(-(N:ℝ))+R ^ᵣ N := by
        rcases hj with hlo|hhi
        · have hra : R*A≤1 := le_div_iff₀ hAp |>.mp <| by simpa using hlo
          have hh := pow_le_pow_left₀ (by positivity : 0≤R*A) hra N
          rw [mul_pow,one_pow] at hh
          have hi : A^N≤R^(-(N:ℝ)) := by
            rw [Real.rpow_neg hR.le,Real.rpow_natCast, ←one_div]
            exact le_div_iff₀ (pow_pos hR N) |>.mpr <| by simpa only [mul_comm] using hh
          exact hi.trans <| le_add_of_nonneg_right <| Real.rpow_nonneg hR.le _
        · have hi : A^N≤R ^ᵣ N := by
            rw [Real.rpow_natCast]
            exact pow_le_pow_left₀ hAp.le hhi N
          exact hi.trans <| le_add_of_nonneg_left <| Real.rpow_nonneg hR.le _
      dsimp only [U]
      apply le_div_iff₀ hAN |>.mpr
      exact le_of_le_of_eq (mul_le_mul_of_nonneg_left he <| mul_nonneg (Real.rpow_nonneg (by positivity) _) hM) <| by unfold gaussianWeightedMoment;dsimp only [R];ring
    · apply div_nonneg _ hAN.le
      exact add_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) <| gaussianWeightedMoment_nonneg V hV J _ _ hR.le)
        <| mul_nonneg (Real.rpow_nonneg (by positivity) _) <| gaussianWeightedMoment_nonneg V hV J _ _ hR.le
  have hsum := Summable.of_nonneg_of_le hnon hb hU
  refine ⟨hsum,?_⟩
  exact le_trans
    (le_of_le_of_eq (hsum.tsum_le_tsum hb hU) <| by
      rw [tsum_div_const,hsm.tsum_add hsp])
    <| le_of_le_of_eq (div_le_div_of_nonneg_right (add_le_add htm htp) hAN.le) <| by ring

end

section
open scoped Classical
open MeasureTheory FourierBridge CompletedGauss ProbeCompleted

lemma physicalRows_common_finset {α : Type*} (C : CalibrationData) (W0 W1 : ℝ→ℂ)
    (hW0 : HasCompactSupport W0) (hW1 : HasCompactSupport W1)
    (F : Finset α) (X Y : α→ℝ) (hX : ∀k∈F,0<X k) (hY : ∀k∈F,0<Y k) :
    ∃R : Finset PhysicalRowIndex,∀k∈F,∀r,r∉R→physicalRowWeight C W0 W1 (X k) (Y k) r=0 := by
  have hf (k : {k // k∈F}) := physicalRowWeight_finite_support C W0 W1 hW0 hW1
    (X k.val) (Y k.val) (hX k.val k.property) <| hY k.val k.property
  let R := F.attach.biUnion fun k=>hf k |>.toFinset
  refine ⟨R,?_⟩
  intro k hk r hr
  by_contra hn
  apply hr
  exact Finset.mem_biUnion.mpr ⟨⟨k,hk⟩,by simp,by simpa using hn⟩

theorem physical_selected_gaussian_reassembly {ι α : Type*} [Fintype ι]
    (W : ι→ℝ→ℂ) (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (hsep : ∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : ι→ℝ,(∀i,0<q i)→
      gaussianAnnulus x*(∏i,W i (q i))*gaussianMellinProfile (R*x/(∏i,q i))=
        ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
          (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*gaussianJointDensity V hV R t)
    (η : HeckeFamily.Character) (C : CalibrationData) (W0 W1 : ℝ→ℂ)
    (hW0 : HasCompactSupport W0) (hW1 : HasCompactSupport W1)
    (F : Finset α) (a : α→ℂ) (D : α→EisIdeal) (X Y : α→ℝ)
    (hX : ∀k∈F,0<X k) (hY : ∀k∈F,0<Y k) (Z : ℝ) (hZ : 0<Z)
    (q : α→ι→ℝ) (hq : ∀k∈F,∀i,0<q k i) :
    (∑k∈F,a k*(∏i,W i (q k i))*markedPhysicalProbe η C (D k) W0 W1
      (X k) (Y k) (Z*∏i,q k i))=
      ∑'j : ℕ,∫t : ℝ,(∑k∈F,a k*
        (∑'r : PhysicalRowIndex,physicalRowWeight C W0 W1 (X k) (Y k) r*
          correctedCompletedT C.excluded (D k) (physicalRowMonoid η C r)
            (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j))*
        (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i)))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by
  obtain ⟨R,hR⟩ := physicalRows_common_finset C W0 W1 hW0 hW1 F X Y hX hY
  have hs (k : α) (hk : k∈F) (f : PhysicalRowIndex→ℂ) :
      (∑'r,physicalRowWeight C W0 W1 (X k) (Y k) r*f r)=
      ∑r∈R,physicalRowWeight C W0 W1 (X k) (Y k) r*f r :=
    tsum_eq_sum fun r hr=>by rw [hR k hk r hr,zero_mul]
  let A (p : α×PhysicalRowIndex) := a p.1*physicalRowWeight C W0 W1 (X p.1) (Y p.1) p.2
  have hh := gaussian_selected_tuple_reassembly W V hV hsep (F×ˢR) A C.excluded
    (D ·.1) (physicalRowMonoid η C ·.2)
    (fun p _=>physicalRowMonoid_norm η C p.2) Z hZ (q ·.1)
    fun p hp=>hq p.1 (Finset.mem_product.mp hp).1
  calc
    _ = _ :=
      Eq.trans (by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro k hk
        rw [markedPhysicalProbe_eq_gaussian_rows η C (D k) W0 W1 hW0 hW1
          (X k) (Y k) _ (hX k hk) (hY k hk) <| mul_pos hZ <| Finset.prod_pos fun i _=>hq k hk i,hs k hk,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        ring) hh
    _ = _ := by
      apply tsum_congr
      intro j
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      congr 1
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hs k hk,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      ring

lemma physicalElementNorm_pos (a : Eis) (ha : a≠0) : 0<elementNorm a := by
  unfold elementNorm
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr ha

variable {K : ℕ}

section
variable (p : Fin K→Eis)

lemma elementNorm_slotProduct (J : Finset <| Fin K) :
    elementNorm (slotProduct p J)=∏i∈J,elementNorm (p i) := by
  induction J using Finset.induction_on with
  | empty => simp [slotProduct,elementNorm_one]
  | @insert i J hi ih => simpa only [slotProduct,Finset.prod_insert hi,elementNorm_mul] using congrArg (elementNorm (p i)*·) ih

variable (hp : ∀i,p i≠0) (J : Finset <| Fin K)
include hp

lemma slotProduct_nonzero :
    slotProduct p J≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>hp i

lemma slotProduct_norm_pos :
    0<elementNorm (slotProduct p J) := physicalElementNorm_pos _ <| slotProduct_nonzero p hp J

end

section
variable (η : HeckeFamily.Character)

def compensationSubsetCoefficient (p : Fin K→Eis) (J : Finset <| Fin K) : ℂ :=
  (-1:ℂ)^J.card*((elementNorm (slotProduct p J)^(-(3/2:ℝ)):ℝ):ℂ)*
    star (HeckeFamily.elementCoeff η <| slotProduct p (Finset.univ\J))

variable (C : CalibrationData) (W0 W1 : ℝ→ℂ)

section
variable (p : Fin K→Eis)

def compensationSubsetProbe (J : Finset <| Fin K) (X Y Z : ℝ) : ℂ :=
  compensationSubsetCoefficient η p J*
    markedPhysicalProbe η C ⟮slotProduct p (Finset.univ\J)⟯ W0 W1
      (X/elementNorm (slotProduct p J)) (Y/elementNorm (slotProduct p J))
      (Z*elementNorm (slotProduct p (Finset.univ\J)))

lemma compensatedTuple_eq_subsets (X Y Z : ℝ) :
    compensatedTuple η C W0 W1 p X Y Z=
      ∑J∈(Finset.univ : Finset (Fin K)).powerset,compensationSubsetProbe η C W0 W1 p J X Y Z := rfl

end

lemma compensatedPhysicalProbe_eq_subsets (slotPrimes : Fin K→Finset Eis)
    (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (X Y Z : ℝ) :
    compensatedPhysicalProbe η C W0 W1 slotPrimes W P X Y Z=
      ∑J∈(Finset.univ : Finset (Fin K)).powerset,
        ∑p : ((i : Fin K)→{a : Eis // a∈slotPrimes i}),
          (∏i,W i (elementNorm (p i).val/P i))*
            compensationSubsetProbe η C W0 W1 (fun i=>p i |>.val) J X Y Z := by
  unfold compensatedPhysicalProbe
  simp_rw [compensatedTuple_eq_subsets,Finset.mul_sum]
  exact Finset.sum_comm

end

abbrev SelectedSlot (J : Finset <| Fin K) := ↥(Finset.univ\J)

section
variable (η : HeckeFamily.Character) (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (p : Fin K→Eis)
  (J : Finset <| Fin K)

def compensationSubsetWeight : ℂ :=
  compensationSubsetCoefficient η p J*(∏i∈J,W i (elementNorm (p i)/P i))

def selectedSlotFactor (t : ℝ) : ℂ :=
  ∏i : SelectedSlot J,W i.val (elementNorm (p i.val)/P i.val)*
    logPhase (-t) (Real.log <| elementNorm (p i.val)/P i.val)

end

def compensationRowTest (η : HeckeFamily.Character) (C : CalibrationData)
    (W0 W1 : ℝ→ℂ) (p : Fin K→Eis) (J : Finset <| Fin K) (X Y T t : ℝ) : ℂ :=
  ∑'r : PhysicalRowIndex,
    physicalRowWeight C W0 W1 (X/elementNorm (slotProduct p J)) (Y/elementNorm (slotProduct p J)) r*
      correctedCompletedT C.excluded ⟮slotProduct p (Finset.univ\J)⟯
        (physicalRowMonoid η C r) (CompletedHeight.normTwistedSource gaussianFixedWindow t) T

lemma gaussian_slot_window_split (W : Fin K→ℝ→ℂ) (q : Fin K→ℝ) (J : Finset <| Fin K) :
    (∏i,W i (q i))=(∏i∈J,W i (q i))*(∏i : SelectedSlot J,W i.val (q i.val)) := by
  rw [Finset.prod_coe_sort (Finset.univ\J) fun i=>W i <| q i]
  simpa only [mul_comm] using Finset.prod_sdiff (Finset.subset_univ J) (f:=fun i=>W i <| q i) |>.symm

lemma gaussian_compensation_scale (P : Fin K→ℝ) (hP : ∀i,0<P i)
    (p : Fin K→Eis) (J : Finset <| Fin K) (Z : ℝ) :
    (Z*∏i∈Finset.univ\J,P i)*(∏i : SelectedSlot J,elementNorm (p i.val)/P i.val)=
      Z*elementNorm (slotProduct p (Finset.univ\J)) := by
  rw [←Finset.prod_coe_sort (Finset.univ\J) P,
    gaussian_selected_scale Z (fun i : SelectedSlot J=>P i.val)
    (fun i =>elementNorm <| p i.val) fun i=>hP i.val,
    Finset.prod_coe_sort (Finset.univ\J) fun i=>elementNorm <| p i,elementNorm_slotProduct]

theorem compensation_subset_common {α : Type*}
    (J : Finset <| Fin K) (W : Fin K→ℝ→ℂ)
    (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (hsep : ∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : SelectedSlot J→ℝ,(∀i,0<q i)→
      gaussianAnnulus x*(∏i,W i.val (q i))*gaussianMellinProfile (R*x/(∏i,q i))=
        ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
          (∏i,W i.val (q i)*logPhase (-t) (Real.log <| q i))*gaussianJointDensity V hV R t)
    (η : HeckeFamily.Character) (C : CalibrationData) (W0 W1 : ℝ→ℂ)
    (hW0 : HasCompactSupport W0) (hW1 : HasCompactSupport W1)
    (F : Finset α) (p : α→Fin K→Eis) (hp : ∀k∈F,∀i,p k i≠0)
    (P : Fin K→ℝ) (hP : ∀i,0<P i) (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    (∑k∈F,(∏i,W i (elementNorm (p k i)/P i))*compensationSubsetProbe η C W0 W1 (p k) J X Y Z)=
      ∑'j : ℕ,∫t : ℝ,(∑k∈F,compensationSubsetWeight η W P (p k) J*
        compensationRowTest η C W0 W1 (p k) J X Y ((2:ℝ)^j) t*
          selectedSlotFactor W P (p k) J t)*
            gaussianJointDensity V hV ((2:ℝ)^j/(Z*∏i∈Finset.univ\J,P i)) t := by
  have hh := physical_selected_gaussian_reassembly
    (fun i =>W i.val) V hV hsep η C W0 W1 hW0 hW1 F
    (fun k=>compensationSubsetWeight η W P (p k) J)
    (fun k=>⟮slotProduct (p k) (Finset.univ\J)⟯)
    (fun k=>X/elementNorm (slotProduct (p k) J)) (fun k=>Y/elementNorm (slotProduct (p k) J))
    (fun k hk=>div_pos hX <| slotProduct_norm_pos (p k) (hp k hk) J)
    (fun k hk=>div_pos hY <| slotProduct_norm_pos (p k) (hp k hk) J)
    (Z*∏i∈Finset.univ\J,P i) (mul_pos hZ <| Finset.prod_pos fun i _=>hP i)
    (fun k (i : SelectedSlot J)=>elementNorm (p k i.val)/P i.val)
    fun k hk i=>div_pos (physicalElementNorm_pos _ <| hp k hk i.val) <| hP i.val
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro k hk
      rw [gaussian_compensation_scale P hP (p k) J Z,gaussian_slot_window_split W (fun i=>elementNorm (p k i)/P i) J]
      unfold compensationSubsetProbe compensationSubsetWeight
      ring)
    hh

end

section
open scoped Classical

theorem compensatedPhysicalProbe_common_gaussian {K : ℕ}
    (W : Fin K→ℝ→ℂ) (M : Fin K→ℝ) (hM : ∀i,0≤M i)
    (hwindow : ∀i y,W i (Real.exp y)≠0→|y|≤M i) :
    ∃V : Finset (Fin K)→𝒮ℂ,
    ∃hV : ∀A,HasCompactSupport (V A:ℝ→ℂ),
      (∀N : ℕ,∀s : ℝ,0<s→∃B : ℝ,0<B ∧
        ∀A : Finset <| Fin K,∀Z : ℝ,0<Z→
          Summable (fun j : ℕ=>((2:ℝ)^j)^s*gaussianJointMoment (V A) (hV A) N ((2:ℝ)^j/Z)) ∧
          (∑'j : ℕ,((2:ℝ)^j)^s*gaussianJointMoment (V A) (hV A) N ((2:ℝ)^j/Z))≤B*Z^s) ∧
      (∀η : HeckeFamily.Character,∀C : CalibrationData,∀W0 W1 : ℝ→ℂ,
        HasCompactSupport W0→HasCompactSupport W1→
        ∀slotPrimes : Fin K→Finset Eis,(∀i a,a∈slotPrimes i→a≠0)→
        ∀P : Fin K→ℝ,(∀i,0<P i)→∀X Y Z : ℝ,0<X→0<Y→0<Z→
          compensatedPhysicalProbe η C W0 W1 slotPrimes W P X Y Z=
          ∑A∈(Finset.univ : Finset (Fin K)).powerset,
            ∑'j : ℕ,∫t : ℝ,
              (∑p : ((i : Fin K)→{a : Eis // a∈slotPrimes i}),
                compensationSubsetWeight η W P (fun i=>p i |>.val) A*
                  compensationRowTest η C W0 W1 (fun i=>p i |>.val) A X Y ((2:ℝ)^j) t*
                    selectedSlotFactor W P (fun i=>p i |>.val) A t)*
                      gaussianJointDensity (V A) (hV A) ((2:ℝ)^j/(Z*∏i∈Finset.univ\A,P i)) t) := by
  choose V hV hsep hbound using fun A : Finset <| Fin K=>
    gaussian_selected_slot_family (fun i : SelectedSlot A=>W i.val)
      (fun i =>M i.val) (fun i=>hM i.val) fun i=>hwindow i.val
  refine ⟨V,hV,?_,?_⟩
  · intro N s hs
    choose B hB hb using fun A : Finset <| Fin K=>gaussianJointMoment_summed (V A) (hV A) N s hs
    let B0 := (∑A∈(Finset.univ : Finset (Fin K)).powerset,B A)+1
    have hB0 : 0<B0 := by
      have hh : 0≤∑A∈(Finset.univ : Finset (Fin K)).powerset,B A :=
        Finset.sum_nonneg fun A _=>hB A |>.le
      dsimp only [B0]
      linarith
    refine ⟨B0,hB0,?_⟩
    intro A Z hZ
    obtain ⟨hsm,hbd⟩ := hb A Z hZ
    refine ⟨hsm,hbd.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg hZ.le s
    have hh := Finset.single_le_sum (fun A _=>hB A |>.le) <| Finset.mem_powerset.mpr <| Finset.subset_univ A
    linarith
  · intro η C W0 W1 hW0 hW1 slotPrimes hp P hP X Y Z hX hY hZ
    rw [compensatedPhysicalProbe_eq_subsets]
    apply Finset.sum_congr rfl
    intro A hA
    exact compensation_subset_common A W (V A) (hV A) (hsep A) η C W0 W1 hW0 hW1 Finset.univ
      (fun p : ((i : Fin K)→{a : Eis // a∈slotPrimes i})=>fun i=>p i |>.val)
      (fun p _ i=>hp i (p i).val (p i).property) P hP X Y Z hX hY hZ

end

section
open scoped Classical ContDiff
open ProbeCompleted CanonicalRowCompletion RayFourExpansion CanonicalQuadraticSieve

section
variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
  (hbad : fixedBadPrimes⊆S) (D : EisIdeal) (T t : ℝ) (hT : 0<T) (σ : RayRing) (m : Eis)

def lowMarkedInverseRow : ℂ :=
  ∑χ : RayCharacter,correctionCoeff χ*
    InverseMoment.markedCompletedT
      (rowTwist (physicalRayPeriodicBase η S hS σ χ) (calibrationForSet S hS).generator 1 m)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) T
      (fun A=>if D∣A then (1:ℂ) else 0)

include hbad hT in
lemma lowMarkedInverseRow_eq :
    correctedCompletedT S D (physicalRayRowMonoid η (calibrationForSet S hS) σ m)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) T=
        lowMarkedInverseRow η S hS D T t σ m :=
  physicalRayRow_eq_periodic_inverse η S hS hbad σ m D _ (gaussianFixedWindow_twist_compact t) T hT

end

theorem compensationRowTest_low_separated {K : ℕ} (η : HeckeFamily.Character)
    (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (p : Fin K→Eis) (hp : ∀i,p i≠0) (J : Finset <| Fin K)
    (X Y T t : ℝ) (hX : 0<X) (hY : 0<Y) (hT : 0<T) :
    compensationRowTest η (calibrationForSet S hS) W0 W1 p J X Y T t=
      (Real.sqrt <| lowPhysicalScale (calibrationForSet S hS)
        (X/elementNorm (slotProduct p J)) <| Y/elementNorm (slotProduct p J):ℂ)⁻¹*(1/(2*Real.pi):ℂ)*
        ∫v : ℝ,lowSeparatedIntegrand (calibrationForSet S hS) W0 W1
          (lowOuterCutoff (a0*a1) <| max 1 <| b0*b1)
          (X/elementNorm (slotProduct p J)) (Y/elementNorm (slotProduct p J))
          (lowMarkedInverseRow η S hS ⟮slotProduct p (Finset.univ\J)⟯ T t) v := by
  unfold compensationRowTest
  simp_rw [physicalRowMonoid_eq_ray]
  rw [calibrationForSet_excluded S hS]
  simp_rw [lowMarkedInverseRow_eq η S hS hbad _ T t hT]
  exact physicalRowWeight_low_separated (calibrationForSet S hS) W0 W1 a0 b0 a1 b1 ha0 ha1
    hW0 hW1 hWs _ _ (div_pos hX <| slotProduct_norm_pos p hp J)
      (div_pos hY <| slotProduct_norm_pos p hp J)
      <| lowMarkedInverseRow η S hS ⟮slotProduct p (Finset.univ\J)⟯ T t

open MeasureTheory

variable {α : Type*} (F : Finset α) (c : α→ℂ)

section
variable (C : CalibrationData) (W0 W1 Ω : ℝ→ℂ) (a0 b0 : ℝ) (ha0 : 0<a0)
  (hW0 : Function.support W0⊆Set.Icc a0 b0) (hWs : ContDiff ℝ ∞ W0) (hW1 : HasCompactSupport W1)
  (hΩ : HasCompactSupport Ω) (hΩ0 : Ω 0=0) (X Y : ℝ) (hX : 0<X) (hY : 0<Y) (B : α→RayRing→Eis→ℂ)
include hW1 hΩ hX hY

lemma lowSeparatedIntegrand_finite_sum (v : ℝ) :
    (∑k∈F,c k*lowSeparatedIntegrand C W0 W1 Ω X Y (B k) v)=
      lowSeparatedIntegrand C W0 W1 Ω X Y (fun σ m=>∑k∈F,c k*B k σ m) v := by
  simp_rw [←lowSeparatedIntegrand_eq C W0 W1 Ω hW1 hΩ X Y hX hY]
  simp_rw [←tsum_mul_left]
  rw [←Summable.tsum_finsetSum fun k _=>
    lowRowMellinIntegrand_mul_summable C W0 W1 Ω hW1 hΩ X Y hX hY v
      (fun r=>B k (physicalIdealRay r.1) r.2) |>.mul_left <| c k]
  apply tsum_congr
  intro r
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

include ha0 hW0 hWs hΩ0 in
lemma lowSeparatedIntegral_finite_sum :
    (∑k∈F,c k*∫v : ℝ,lowSeparatedIntegrand C W0 W1 Ω X Y (B k) v)=
      ∫v : ℝ,lowSeparatedIntegrand C W0 W1 Ω X Y (fun σ m=>∑k∈F,c k*B k σ m) v := by
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum F fun k _=>lowSeparatedIntegrand_integrable C W0 W1 Ω
    a0 b0 ha0 hW0 hWs hW1 hΩ hΩ0 X Y hX hY (B k) |>.const_mul <| c k]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall <| lowSeparatedIntegrand_finite_sum F c C W0 W1 Ω hW1 hΩ X Y hX hY B

end

variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (D : α→EisIdeal) (T t : ℝ)
  (σ : RayRing) (m : Eis)

def lowSelectedInverseRow : ℂ :=
  ∑k∈F,c k*lowMarkedInverseRow η S hS (D k) T t σ m

lemma lowSelectedInverseRow_correction :
    lowSelectedInverseRow F c η S hS D T t σ m=
      ∑χ : RayCharacter,ProbeCompleted.correctionCoeff χ*
        ∑k∈F,c k*InverseMoment.markedCompletedT
          (CanonicalRowCompletion.rowTwist (physicalRayPeriodicBase η S hS σ χ)
            (calibrationForSet S hS).generator 1 m)
          (CompletedHeight.normTwistedSource gaussianFixedWindow t) T
          (if D k∣· then (1:ℂ) else 0) := by
  unfold lowSelectedInverseRow lowMarkedInverseRow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro k hk
  ring

end

section
open scoped Classical

variable {K : ℕ} (slots : Fin K→Finset Eis)

section
variable (J : Finset <| Fin K)

abbrev LowUnselectedTuple :=
  ∀i : J,↥(slots i.val)

abbrev LowSelectedTuple :=
  ∀i : SelectedSlot J,↥(slots i.val)

def lowSlotTupleEquiv :
    (∀i,↥(slots i)) ≃ LowUnselectedTuple slots J×LowSelectedTuple slots J where
  toFun p := (fun i=>p i.val,fun i=>p i.val)
  invFun p i := if hi : i∈J then p.1 ⟨i,hi⟩ else p.2 ⟨i,by simp [hi]⟩
  left_inv p := by
    funext i
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp only [dite_eq_left i.property]
    · funext i
      have hi : i.val∉J := Finset.mem_sdiff.mp i.property |>.2
      simp only [dite_eq_right hi]

def lowSlotJoin
    (a : LowUnselectedTuple slots J) (b : LowSelectedTuple slots J) : Fin K→Eis :=
  fun i=>lowSlotTupleEquiv slots J |>.symm (a,b) i |>.val

end

lemma lowSlotJoin_nonzero (hslots : ∀i x,x∈slots i→x≠0) (J : Finset <| Fin K)
    (a : LowUnselectedTuple slots J) (b : LowSelectedTuple slots J) (i : Fin K) :
    lowSlotJoin slots J a b i≠0 := hslots i _ (lowSlotTupleEquiv slots J |>.symm (a,b) i).property

variable (J : Finset <| Fin K)

section
variable (a : LowUnselectedTuple slots J) (b : LowSelectedTuple slots J)

lemma lowSlotJoin_unselected (i : J) :
    lowSlotJoin slots J a b i.val=(a i).val := by
  simp only [lowSlotJoin,lowSlotTupleEquiv,Equiv.coe_fn_symm_mk,dite_eq_left i.property]

lemma lowSlotJoin_selected (i : SelectedSlot J) :
    lowSlotJoin slots J a b i.val=(b i).val := by
  simp only [lowSlotJoin,lowSlotTupleEquiv,Equiv.coe_fn_symm_mk,dite_eq_right (Finset.mem_sdiff.mp i.property).2]

lemma lowSlotJoin_unselectedProduct :
    slotProduct (lowSlotJoin slots J a b) J=∏i : J,(a i).val := by
  unfold slotProduct
  rw [←Finset.prod_coe_sort J]
  simp only [lowSlotJoin_unselected]

lemma lowSlotJoin_selectedProduct :
    slotProduct (lowSlotJoin slots J a b) (Finset.univ\J)=∏i : SelectedSlot J,(b i).val := by
  unfold slotProduct
  rw [←Finset.prod_coe_sort (Finset.univ\J)]
  simp only [lowSlotJoin_selected]

lemma lowSlotJoin_selectedFactor (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (t : ℝ) :
    selectedSlotFactor W P (lowSlotJoin slots J a b) J t=
      ∏i : SelectedSlot J,W i.val (elementNorm (b i).val/P i.val)*
        FourierBridge.logPhase (-t) (Real.log <| elementNorm (b i).val/P i.val) := by
  unfold selectedSlotFactor
  simp only [lowSlotJoin_selected]

end

theorem sum_lowSlotJoin (F : (Fin K→Eis)→ℂ) :
    (∑p : (∀i,↥(slots i)),F (fun i=>p i |>.val))=
      ∑a : LowUnselectedTuple slots J,∑b : LowSelectedTuple slots J,F (lowSlotJoin slots J a b) := Eq.trans (Equiv.sum_comp (lowSlotTupleEquiv slots J).symm fun p=>F fun i=>p i |>.val).symm
    <| Fintype.sum_prod_type _

end

section
open scoped Classical ContDiff
open CanonicalQuadraticSieve

variable {K : ℕ}

section
variable (η : HeckeFamily.Character) (slots : Fin K→Finset Eis) (J : Finset <| Fin K)
  (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ)

def lowUnselectedWeight (a : LowUnselectedTuple slots J) : ℂ :=
  (-1:ℂ)^J.card*((elementNorm (∏i : J,(a i).val)^(-(3/2:ℝ)):ℝ):ℂ)*
    ∏i : J,W i.val (elementNorm (a i).val/P i.val)

def lowSelectedWeight (t : ℝ)
    (b : LowSelectedTuple slots J) : ℂ :=
  star (HeckeFamily.elementCoeff η <| ∏i : SelectedSlot J,(b i).val)*
    ∏i : SelectedSlot J,W i.val (elementNorm (b i).val/P i.val)*
      FourierBridge.logPhase (-t) (Real.log <| elementNorm (b i).val/P i.val)

end

section
variable (η : HeckeFamily.Character) (slots : Fin K→Finset Eis) (J : Finset <| Fin K)
  (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (t : ℝ) (a : LowUnselectedTuple slots J)
  (b : LowSelectedTuple slots J)

def lowSelectedIdeal : EisIdeal := ⟮∏i : SelectedSlot J,(b i).val⟯

lemma lowSlotJoin_weight :
    compensationSubsetWeight η W P (lowSlotJoin slots J a b) J*
      selectedSlotFactor W P (lowSlotJoin slots J a b) J t=
        lowUnselectedWeight slots J W P a*lowSelectedWeight η slots J W P t b := by
  unfold compensationSubsetWeight compensationSubsetCoefficient
  rw [lowSlotJoin_unselectedProduct,lowSlotJoin_selectedProduct,lowSlotJoin_selectedFactor,
    ←Finset.prod_coe_sort J fun i=>W i <| elementNorm (lowSlotJoin slots J a b i)/P i]
  simp only [lowSlotJoin_unselected]
  unfold lowUnselectedWeight lowSelectedWeight
  ring

end

lemma lowUnselectedProduct_norm_pos (slots : Fin K→Finset Eis)
    (hslots : ∀i x,x∈slots i→x≠0) (J : Finset <| Fin K) (a : LowUnselectedTuple slots J) :
    0<elementNorm (∏i : J,(a i).val) := by
  apply physicalElementNorm_pos
  exact Finset.prod_ne_zero_iff.mpr fun i _=>hslots i.val _ (a i).property

variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
  (hbad : fixedBadPrimes⊆S) (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
  (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
  (hWs : ContDiff ℝ ∞ W0) (slots : Fin K→Finset Eis) (hslots : ∀i x,x∈slots i→x≠0)
  (J : Finset <| Fin K)
include hbad ha0 ha1 hW0 hW1 hWs hslots

lemma compensationRowTest_join_low (a : LowUnselectedTuple slots J) (b : LowSelectedTuple slots J)
    (X Y T t : ℝ) (hX : 0<X) (hY : 0<Y) (hT : 0<T) :
    compensationRowTest η (calibrationForSet S hS) W0 W1 (lowSlotJoin slots J a b) J X Y T t=
      (Real.sqrt <| lowPhysicalScale (calibrationForSet S hS)
        (X/elementNorm (∏i : J,(a i).val)) <| Y/elementNorm (∏i : J,(a i).val):ℂ)⁻¹*(1/(2*Real.pi):ℂ)*
        ∫v : ℝ,lowSeparatedIntegrand (calibrationForSet S hS) W0 W1
          (lowOuterCutoff (a0*a1) <| max 1 <| b0*b1)
          (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))
          (lowMarkedInverseRow η S hS (lowSelectedIdeal slots J b) T t) v := by
  simpa only [lowSlotJoin_unselectedProduct,lowSlotJoin_selectedProduct,lowSelectedIdeal] using
    compensationRowTest_low_separated η S hS hbad W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hWs
      (lowSlotJoin slots J a b) (lowSlotJoin_nonzero slots hslots J a b) J X Y T t hX hY hT

theorem compensation_tuple_low_polynomial (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ)
    (X Y T t : ℝ) (hX : 0<X) (hY : 0<Y) (hT : 0<T) :
    (∑p : (∀i,↥(slots i)),compensationSubsetWeight η W P (fun i=>p i |>.val) J*
      compensationRowTest η (calibrationForSet S hS) W0 W1 (fun i=>p i |>.val) J X Y T t*
        selectedSlotFactor W P (fun i=>p i |>.val) J t)=
      ∑a : LowUnselectedTuple slots J,lowUnselectedWeight slots J W P a*
        ((Real.sqrt <| lowPhysicalScale (calibrationForSet S hS)
          (X/elementNorm (∏i : J,(a i).val)) <| Y/elementNorm (∏i : J,(a i).val):ℂ)⁻¹*(1/(2*Real.pi):ℂ))*
          ∫v : ℝ,lowSeparatedIntegrand (calibrationForSet S hS) W0 W1
            (lowOuterCutoff (a0*a1) <| max 1 <| b0*b1)
            (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))
            (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W P t)
              η S hS (lowSelectedIdeal slots J) T t) v := by
  rw [sum_lowSlotJoin slots J fun p=>compensationSubsetWeight η W P p J*
    compensationRowTest η (calibrationForSet S hS) W0 W1 p J X Y T t*selectedSlotFactor W P p J t]
  apply Finset.sum_congr rfl
  intro a ha
  let L := elementNorm <| ∏i : J,(a i).val
  have hL := lowUnselectedProduct_norm_pos slots hslots J a
  let C := calibrationForSet S hS
  let Ω := lowOuterCutoff (a0*a1) <| max 1 <| b0*b1
  let N := (Real.sqrt <| lowPhysicalScale C (X/L) <| Y/L:ℂ)⁻¹*(1/(2*Real.pi):ℂ)
  have hW1c := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1
  have hΩc : HasCompactSupport Ω := lowOuterCutoff_compact _ _ (mul_pos ha0 ha1)
    <| lt_of_lt_of_le (by norm_num) <| le_max_left _ _
  calc
    _ = lowUnselectedWeight slots J W P a*N*
        ∑b : LowSelectedTuple slots J,lowSelectedWeight η slots J W P t b*
          ∫v : ℝ,lowSeparatedIntegrand C W0 W1 Ω (X/L) (Y/L)
            (lowMarkedInverseRow η S hS (lowSelectedIdeal slots J b) T t) v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [compensationRowTest_join_low η S hS hbad W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hWs
        slots hslots J a b X Y T t hX hY hT]
      have hw := lowSlotJoin_weight η slots J W P t a b
      grind
    _ = _ := by
      rw [lowSeparatedIntegral_finite_sum Finset.univ (lowSelectedWeight η slots J W P t)
        C W0 W1 Ω a0 b0 ha0 hW0 hWs hW1c hΩc (lowOuterCutoff_small _ _ (mul_pos ha0 ha1) 0 <| by positivity) (X/L) (Y/L)
        (div_pos hX hL) <| div_pos hY hL]
      rfl

end
open scoped Classical
open ProbeRow FourierBridge

def lowSingleSlotWeight (η : HeckeFamily.Character) (W : ℝ→ℂ) (P t : ℝ) (a : Eis) : ℂ :=
  star (HeckeFamily.elementCoeff η a)*W (elementNorm a/P)*logPhase (-t) (Real.log <| elementNorm a/P)

lemma lowSelectedWeight_eq_product {K : ℕ} (η : HeckeFamily.Character) (slots : Fin K→Finset Eis)
    (J : Finset <| Fin K) (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (t : ℝ)
    (b : LowSelectedTuple slots J) :
    lowSelectedWeight η slots J W P t b=
      ∏i : SelectedSlot J,lowSingleSlotWeight η (W i.val) (P i.val) t (b i).val := by
  have he : HeckeFamily.elementCoeff η (∏i : SelectedSlot J,(b i).val)=
      ∏i : SelectedSlot J,HeckeFamily.elementCoeff η (b i).val := map_prod (targetMonoid η) _ _
  unfold lowSelectedWeight lowSingleSlotWeight
  rw [he,star_prod]
  simp only [Finset.prod_mul_distrib,mul_assoc]

lemma lowSingleSlotWeight_norm (η : HeckeFamily.Character) (W : ℝ→ℂ) (P t : ℝ) (a : Eis) :
    ‖lowSingleSlotWeight η W P t a‖≤‖W <| elementNorm a/P‖ := by
  rw [lowSingleSlotWeight,norm_mul,norm_mul,norm_star,logPhase_norm,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) <| targetMonoid_norm_le_one η a

end OAI.SevenEighths.ProbePhysical
