module

public import OAI.NumberTheory.DirichletL.Moments.SecondLedger
public import OAI.NumberTheory.DirichletL.Moments.Tail

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDescentLedger
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentSecondLedger CenteredMomentPartitionNorm

def firstSaving (c D₀ w q wo B g ell : ℝ) : ℝ :=
  c/6+5*D₀/6+w/3+q/6+wo+B-5*g/6+ell

section ActualSecond
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem common_log_ge_unit (p : ι → Eis) (hp : ∀ i, Supported ⟮p i⟯)
    (c d : ι → ℕ) (hc : ∀ i, 1 ≤ c i) (hd : ∀ i, 1 ≤ d i)
    (U : Finset ι) (Z : ℝ) (hZ : 1 < Z) :
    Real.logb Z 𝒩 (unitIdeal p U) ≤
      Real.logb Z 𝒩 (commonIdeal p c d) := by
  rw [unitIdeal,log_norm_radical p hp,commonIdeal,log_norm_power_product p hp]
  calc
    _ ≤ ∑ i, Real.logb Z 𝒩 ⟮p i⟯ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg <| Finset.subset_univ U
      intro i hi hni
      apply Real.logb_nonneg hZ
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : 0 ≤ Real.logb Z 𝒩 ⟮p i⟯ :=
        Real.logb_nonneg hZ <| by exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1
      have hm : (1:ℝ) ≤ (min (c i) <| d i : ℕ) := by exact_mod_cast le_min (hc i) <| hd i
      nlinarith

end ActualSecond

end OAI.SevenEighths.CenteredMomentDescentLedger

namespace OAI.SevenEighths.CenteredMomentSectorLocalization
open scoped Classical SchwartzMap ContDiff
open ConcreteTraceCRT EisensteinSchwartzPoisson

section
variable (x : ℝ)

def cutoff : ℝ := Real.smoothTransition <| 2-2*x

theorem cutoff_one (hx : x ≤ 1/2) : cutoff x=1 :=
  Real.smoothTransition.one_of_one_le <| by linarith

theorem cutoff_zero (hx : 1 ≤ x) : cutoff x=0 :=
  Real.smoothTransition.zero_of_nonpos <| by linarith

theorem cutoff_bounds : 0 ≤ cutoff x ∧ cutoff x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end

theorem cutoff_antitone : Antitone cutoff := fun x y hxy => Real.smoothTransition.monotone <| by linarith

section
variable (x : ℝ)

def annulus : ℝ := cutoff x-cutoff (2*x)

theorem annulus_zero_low (hx : x ≤ 1/4) : annulus x=0 := by
  rw [annulus, cutoff_one x <| by linarith,cutoff_one (2*x) <| by linarith,sub_self]

theorem annulus_zero_high (hx : 1 ≤ x) : annulus x=0 := by
  rw [annulus,cutoff_zero x hx,cutoff_zero (2*x) <| by linarith,sub_self]

theorem annulus_bounds : 0 ≤ annulus x ∧ annulus x ≤ 1 := by
  by_cases hx : x ≤ 1/4
  · rw [annulus_zero_low x hx]; constructor <;> norm_num
  have hm := cutoff_antitone <| show x ≤ 2*x by linarith
  have h₁ := cutoff_bounds x
  have h₂ := cutoff_bounds <| 2*x
  unfold annulus
  constructor <;> linarith

end

theorem annulus_smooth : ContDiff ℝ ∞ annulus := by
  have hc : ContDiff ℝ ∞ cutoff :=
    Real.smoothTransition.contDiff.comp <| contDiff_const.sub <| contDiff_const.mul contDiff_id
  exact hc.sub <| hc.comp <| contDiff_const.mul contDiff_id

section
variable (n : ℤ)

def dyadicScale : ℝ := (2:ℝ)^n

theorem dyadicScale_pos : 0 < dyadicScale n := by
  unfold dyadicScale
  positivity

theorem dyadicScale_add : dyadicScale (n+1)=2*dyadicScale n := by
  simp only [dyadicScale,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
  ring

section
variable (q : ℝ)

def dyadicWeight : ℝ := annulus <| q/dyadicScale n

theorem dyadicWeight_bounds :
    0 ≤ dyadicWeight n q ∧ dyadicWeight n q ≤ 1 := annulus_bounds _

theorem dyadicWeight_zero_low (hq : q ≤ dyadicScale n/4) :
    dyadicWeight n q=0 := by
  apply annulus_zero_low
  apply div_le_iff₀ (dyadicScale_pos n) |>.mpr
  linarith

theorem dyadicWeight_zero_high (hq : dyadicScale n ≤ q) :
    dyadicWeight n q=0 := by
  apply annulus_zero_high
  exact le_div_iff₀ (dyadicScale_pos n) |>.mpr <| by simpa using hq

end

theorem dyadicWeight_support :
    Function.support (dyadicWeight n) ⊆ Set.Ioo (dyadicScale n/4) (dyadicScale n) := by
  intro q hq
  constructor
  · exact lt_of_not_ge fun h => hq <| dyadicWeight_zero_low n q h
  · exact lt_of_not_ge fun h => hq <| dyadicWeight_zero_high n q h

theorem dyadicWeight_tsupport :
    tsupport (dyadicWeight n) ⊆ Set.Icc (dyadicScale n/4) (dyadicScale n) :=
  closure_minimal (fun _ h => Set.Ioo_subset_Icc_self <| dyadicWeight_support n h) isClosed_Icc

end

section
variable (q : ℝ)

theorem dyadicWeight_outside_pair (k : ℤ)
    (hlo : dyadicScale k ≤ q) (hhi : q < dyadicScale (k+1))
    (n : ℤ) (hn : n ∉ ({k+1,k+2} : Finset ℤ)) : dyadicWeight n q=0 := by
  have hn₁ : n ≠ k+1 := by simpa using fun h => hn <| by simp [h]
  have hn₂ : n ≠ k+2 := by simpa using fun h => hn <| by simp [h]
  by_cases hnk : n ≤ k
  · exact dyadicWeight_zero_high n q <| zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hnk |>.trans hlo
  · have hkn : k+3 ≤ n := by omega
    have hmono : dyadicScale (k+3) ≤ dyadicScale n :=
      zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hkn
    have he : dyadicScale (k+3)=4*dyadicScale (k+1) := by
      rw [show k+3=k+1+1+1 by omega,dyadicScale_add,dyadicScale_add]
      ring
    apply dyadicWeight_zero_low
    rw [he] at hmono
    linarith

theorem dyadicWeight_finite : (Function.support (dyadicWeight · q)).Finite := by
  by_cases hq : 0 < q
  · obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow hq (by norm_num : (1:ℝ) < 2)
    apply Set.toFinite (({k+1,k+2} : Finset ℤ) : Set ℤ) |>.subset
    intro n hn
    by_contra hh
    exact hn <| dyadicWeight_outside_pair q k hlo hhi n hh
  · have hz := fun n =>
      dyadicWeight_zero_low n q <| le_of_not_gt hq |>.trans <| div_nonneg (dyadicScale_pos n).le <| by norm_num
    simp [hz]

theorem dyadicWeight_summable : Summable (dyadicWeight · q) :=
  summable_of_hasFiniteSupport <| dyadicWeight_finite q

theorem dyadicWeight_partition (hq : 0 < q) : ∑' n,dyadicWeight n q=1 := by
  obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow hq (by norm_num : (1:ℝ) < 2)
  rw [tsum_eq_sum (s := {k+1,k+2}) <| dyadicWeight_outside_pair q k hlo hhi]
  change dyadicScale k ≤ q at hlo
  change q < dyadicScale (k+1) at hhi
  rw [Finset.sum_pair <| by omega]
  simp only [dyadicWeight,annulus]
  have h₁ : 2*(q/dyadicScale (k+1))=q/dyadicScale k := by
    rw [dyadicScale_add]; field_simp
  rw [h₁,show 2*(q/dyadicScale (k+2))=q/dyadicScale (k+1) by
    rw [show k+2=k+1+1 by omega,dyadicScale_add]; field_simp,cutoff_zero _ <| le_div_iff₀ (dyadicScale_pos k) |>.mpr <| by simpa using hlo]
  have hs : q/dyadicScale (k+2) ≤ 1/2 := by
    apply div_le_iff₀ (dyadicScale_pos <| k+2) |>.mpr
    rw [show k+2=k+1+1 by omega,dyadicScale_add]
    linarith
  rw [cutoff_one _ hs]
  ring

end

def Retained (R : ℝ) (n : ℤ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q ≤ R ∧ q ∈ tsupport (dyadicWeight n)

section
variable (R q : ℝ)

def retainedWeight : ℝ := ∑' n : ℤ, if Retained R n then dyadicWeight n q else 0
def discardedWeight : ℝ := ∑' n : ℤ, if Retained R n then 0 else dyadicWeight n q

theorem retained_summable :
    Summable fun n : ℤ => if Retained R n then dyadicWeight n q else 0 :=
  dyadicWeight_summable q |>.indicator {n | Retained R n}

theorem discarded_summable :
    Summable fun n : ℤ => if Retained R n then 0 else dyadicWeight n q := by
  convert (dyadicWeight_summable q |>.sub <| retained_summable R q) using 1
  ext n
  split_ifs <;> simp

theorem retained_add_discarded (hq : 0 < q) :
    retainedWeight R q+discardedWeight R q=1 := by
  rw [retainedWeight,discardedWeight,← retained_summable R q |>.tsum_add <| discarded_summable R q]
  convert dyadicWeight_partition q hq using 1
  apply tsum_congr
  intro n
  split_ifs <;> simp

end

theorem dyadicWeight_zero_nonpos (n : ℤ) (q : ℝ) (hq : q ≤ 0) : dyadicWeight n q=0 :=
  dyadicWeight_zero_low n q <| hq.trans <| div_nonneg (dyadicScale_pos n).le <| by norm_num

section
variable (R q : ℝ)

theorem retainedWeight_zero_nonpos (hq : q ≤ 0) : retainedWeight R q=0 := by
  simp [retainedWeight,dyadicWeight_zero_nonpos _ q hq]

theorem discardedWeight_zero_nonpos (hq : q ≤ 0) : discardedWeight R q=0 := by
  simp [discardedWeight,dyadicWeight_zero_nonpos _ q hq]

theorem retainedWeight_nonneg : 0 ≤ retainedWeight R q := by
  apply tsum_nonneg
  intro n
  split_ifs
  · exact dyadicWeight_bounds n q |>.1
  · exact le_rfl

theorem discardedWeight_nonneg : 0 ≤ discardedWeight R q := by
  apply tsum_nonneg
  intro n
  split_ifs
  · exact le_rfl
  · exact dyadicWeight_bounds n q |>.1

theorem retainedWeight_bounds : 0 ≤ retainedWeight R q ∧ retainedWeight R q ≤ 1 := by
  refine ⟨retainedWeight_nonneg R q,?_⟩
  by_cases hq : 0 < q
  · have hp := retained_add_discarded R q hq
    have hd := discardedWeight_nonneg R q
    linarith
  · rw [retainedWeight_zero_nonpos R q <| le_of_not_gt hq]; norm_num

theorem discardedWeight_bounds : 0 ≤ discardedWeight R q ∧ discardedWeight R q ≤ 1 := by
  refine ⟨discardedWeight_nonneg R q,?_⟩
  by_cases hq : 0 < q
  · have hp := retained_add_discarded R q hq
    have hd := retainedWeight_nonneg R q
    linarith
  · rw [discardedWeight_zero_nonpos R q <| le_of_not_gt hq]; norm_num

end

theorem retained_scale_le (R : ℝ) (n : ℤ) (hn : Retained R n) : dyadicScale n ≤ 4*R := by
  obtain ⟨q,hq,hqR,hs⟩ := hn
  have hb := dyadicWeight_tsupport n hs |>.1
  linarith

section
variable (R q : ℝ)

theorem retainedWeight_zero_above (hq : 4*R ≤ q) : retainedWeight R q=0 := by
  unfold retainedWeight
  trans ∑' _n : ℤ, (0:ℝ)
  · apply tsum_congr
    intro n
    split_ifs with hn
    · exact dyadicWeight_zero_high n q <| retained_scale_le R n hn |>.trans hq
    · rfl
  · exact tsum_zero

theorem retainedWeight_enclosure (hq : retainedWeight R q ≠ 0) : 0 < q ∧ q ≤ 4*R := by
  constructor
  · exact lt_of_not_ge fun h => hq <| retainedWeight_zero_nonpos R q h
  · exact le_of_not_gt fun h => hq <| retainedWeight_zero_above R q h.le

theorem discardedWeight_zero_below (hq : q ≤ R) : discardedWeight R q=0 := by
  by_cases hp : 0 < q
  · unfold discardedWeight
    trans ∑' _n : ℤ, (0:ℝ)
    · apply tsum_congr
      intro n
      split_ifs with hn
      · rfl
      · by_contra hne
        exact hn ⟨q,hp,hq,subset_tsupport _ hne⟩
    · exact tsum_zero
  · exact discardedWeight_zero_nonpos R q <| le_of_not_gt hp

theorem discardedWeight_support (hq : discardedWeight R q ≠ 0) : R < q :=
  lt_of_not_ge fun h => hq <| discardedWeight_zero_below R q h

end

theorem finite_retained_integral_dyads (R : ℝ) :
    {n : ℤ | Retained R n ∧ ∃ q : ℝ, 1 ≤ q ∧ dyadicWeight n q ≠ 0}.Finite := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4*R) (by norm_num : (1:ℝ) < 2)
  apply Set.finite_Icc (1:ℤ) (k:ℤ) |>.subset
  intro n hn
  obtain ⟨hr,q,hq,hne⟩ := hn
  have hu := retained_scale_le R n hr
  have hs := dyadicWeight_support n hne |>.2
  constructor
  · have := zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2) |>.mp <| by simpa [dyadicScale] using hq.trans_lt hs
    omega
  · have h : (2:ℝ)^n < (2:ℝ)^(k:ℤ) := by
      simpa only [zpow_natCast,dyadicScale] using hu.trans_lt hk
    have := zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2) |>.mp h
    omega

theorem annulus_pos (x : ℝ) (hlo : 1/4 < x) (hhi : x < 1) : 0 < annulus x := by
  by_cases hx : x ≤ 1/2
  · rw [annulus,cutoff_one x hx]
    exact sub_pos.mpr <| Real.smoothTransition.lt_one_of_lt_one (by linarith : 2-2*(2*x) < 1)
  · rw [annulus,cutoff_zero (2*x) <| by linarith,sub_zero]
    exact Real.smoothTransition.pos_of_pos <| by linarith

theorem dyadicWeight_support_eq (n : ℤ) :
    Function.support (dyadicWeight n)=Set.Ioo (dyadicScale n/4) (dyadicScale n) := by
  apply Set.Subset.antisymm <| dyadicWeight_support n
  intro q hq
  apply ne_of_gt
  apply annulus_pos
  · apply lt_div_iff₀ (dyadicScale_pos n) |>.mpr
    linarith [hq.1]
  · exact div_lt_one (dyadicScale_pos n) |>.mpr hq.2

theorem dyadicWeight_tsupport_eq (n : ℤ) :
    tsupport (dyadicWeight n)=Set.Icc (dyadicScale n/4) (dyadicScale n) := by
  rw [tsupport,dyadicWeight_support_eq,closure_Ioo]
  linarith [dyadicScale_pos n]

def normValue (h : Eis) : ℝ := Ideal.absNorm ⟮h⟯

theorem normValue_eq_embedding (h : Eis) : normValue h=‖eisEmbedding h‖^2 :=
  ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span h |>.symm

theorem normValue_mul (v h : Eis) : normValue (v*h)=normValue v*normValue h := by
  simp only [normValue,← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul]

section
variable (h : Eis) (hh : h ≠ 0)
include hh

theorem normValue_pos : 0 < normValue h := by
  unfold normValue
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr hh

theorem normValue_ge_one : 1 ≤ normValue h := by
  unfold normValue
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr hh

end

theorem retained_norm_enclosure (R : ℝ) (v h : Eis) (hv : v ≠ 0)
    (hne : retainedWeight R (normValue <| v*h) ≠ 0) : normValue h ≤ 4*R/normValue v := by
  have hb := retainedWeight_enclosure R _ hne |>.2
  rw [normValue_mul] at hb
  apply le_div_iff₀ (normValue_pos v hv) |>.mpr
  nlinarith

def frequencyRadius (Tsec Z ξ : ℝ) : ℝ := Tsec*Z^(ξ/2)

section
variable (Z Csec ξ : ℝ)

def frequencyLoss : ℝ := ξ/2+Real.logb Z (4*Csec)

theorem frequencyLoss_nonneg (hZ : 1 < Z) (hC : 1 ≤ Csec) (hξ : 0 ≤ ξ) :
    0 ≤ frequencyLoss Z Csec ξ := by
  have hlog := Real.logb_nonneg hZ <| show 1 ≤ 4*Csec by linarith
  unfold frequencyLoss
  linarith

end

theorem source_enclosure_power (Z Csec L ξ Nv : ℝ) (hZ : 1 < Z) (hC : 0 < Csec) (hNv : 0 < Nv) :
    4*(Csec*Z^L)*Z^(ξ/2)/Nv=Z^(L-Real.logb Z Nv+frequencyLoss Z Csec ξ) := by
  have hz := zero_lt_one.trans hZ
  rw [frequencyLoss,show L-Real.logb Z Nv+(ξ/2+Real.logb Z (4*Csec))=
    L+ξ/2+Real.logb Z (4*Csec)-Real.logb Z Nv by ring,
    Real.rpow_sub hz,Real.rpow_add hz,Real.rpow_add hz,
    Real.rpow_logb hz <| ne_of_gt hZ,Real.rpow_logb hz <| ne_of_gt hZ]
  · ring
  · exact hNv
  · positivity

theorem retained_first_dyad_enclosure (Tsec Z Csec L ξ : ℝ)
    (hZ : 1 < Z) (hC : 0 < Csec) (hT : Tsec ≤ Csec*Z^L)
    (n : ℤ) (hn : Retained (frequencyRadius Tsec Z ξ) n) :
    Real.logb Z (dyadicScale n) ≤ L+frequencyLoss Z Csec ξ := by
  have hb := retained_scale_le _ n hn
  have hp := source_enclosure_power Z Csec L ξ 1 hZ hC <| by norm_num
  simp only [Real.logb_one,sub_zero,div_one] at hp
  have he : dyadicScale n ≤ Z^(L+frequencyLoss Z Csec ξ) := by
    rw [← hp]
    dsimp only [frequencyRadius] at hb
    nlinarith [mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg (zero_lt_one.trans hZ).le <| ξ/2)]
  have hl := Real.logb_le_logb_of_le hZ (dyadicScale_pos n) he
  rwa [Real.logb_rpow (zero_lt_one.trans hZ) <| ne_of_gt hZ] at hl

def kernelReference (Tsec H : ℝ) : ℝ := Real.exp (-2*H)/Tsec

theorem kernelReference_pos (Tsec H : ℝ) (hT : 0 < Tsec) : 0 < kernelReference Tsec H :=
  div_pos (Real.exp_pos _) hT

theorem discarded_kernel_argument (Tsec Z Csec H ξ q : ℝ)
    (hT : 0 < Tsec) (hZ : 1 < Z) (hC : 1 ≤ Csec)
    (hthreshold : 2*H/Real.log Z+Real.log (4*Csec)/Real.log Z < ξ/4)
    (hne : discardedWeight (frequencyRadius Tsec Z ξ) q ≠ 0) :
    Z^(ξ/4) ≤ kernelReference Tsec H*q := by
  have hlogdiv := div_nonneg (Real.log_nonneg <| show 1 ≤ 4*Csec by linarith) (Real.log_pos hZ).le
  have he :=
    div_lt_iff₀ (Real.log_pos hZ) |>.mp (by linarith : 2*H/Real.log Z < ξ/4)
  have hs : Z^(ξ/4) ≤ Real.exp (-2*H)*Z^(ξ/2) := by
    rw [Real.rpow_def_of_pos <| zero_lt_one.trans hZ,Real.rpow_def_of_pos <| zero_lt_one.trans hZ,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hm := mul_le_mul_of_nonneg_left (discardedWeight_support _ q hne).le (kernelReference_pos Tsec H hT).le
  have hid : kernelReference Tsec H*frequencyRadius Tsec Z ξ=Real.exp (-2*H)*Z^(ξ/2) := by
    unfold kernelReference frequencyRadius
    field_simp
  linarith

theorem actual_discarded_lattice_tail (A : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝒮ℂ) (Tsec Z Csec H ξ K B : ℝ),
      0 < Tsec → 1 < Z → 1 ≤ Csec →
      (2*H/Real.log Z+Real.log (4*Csec)/Real.log Z < ξ/4) →
      kernelReference Tsec H ≤ K → 0 ≤ B →
      ∀ c : Eis → ℂ, (∀ h, ‖c h‖ ≤ B) →
      ‖∑' h : Eis,(discardedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*c h*
        paperRadialFourier W (K*normValue h)‖ ≤
      B*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
        ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^A) := by
  obtain ⟨s,C,hC,ht⟩ := CenteredMomentTail.uniform_sector_lattice_tail A
  refine ⟨s,C,hC,?_⟩
  intro W Tsec Z Csec H ξ K B hT hZ hCsec hthreshold hK hB c hc
  let D := {h | discardedWeight (frequencyRadius Tsec Z ξ) (normValue h) ≠ 0}
  have hb := ht W D (kernelReference Tsec H) (Z^(ξ/4)) B
    (kernelReference_pos Tsec H hT) (Real.rpow_nonneg (zero_lt_one.trans hZ).le _) hB
    (fun h hh => by
      rw [← normValue_eq_embedding]
      apply discarded_kernel_argument <;> assumption)
    K hK c (fun h => (discardedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ))
    (fun h _ => hc h) fun h _ => by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| discardedWeight_nonneg _ _]
      exact (discardedWeight_bounds _ _).2
  simp_rw [← normValue_eq_embedding] at hb
  have he := tsum_subtype_eq_of_support_subset (f := fun h : Eis =>
    (discardedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*c h*paperRadialFourier W (K*normValue h))
    (s := D) <| by
      intro h hh
      intro hz
      exact hh <| by simp [hz]
  rwa [he] at hb

theorem actual_discarded_second_tail (A : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝒮ℂ) (Tsec Z Csec H ξ K : ℝ),
      0 < Tsec → 1 < Z → 1 ≤ Csec →
      (2*H/Real.log Z+Real.log (4*Csec)/Real.log Z < ξ/4) →
      kernelReference Tsec H ≤ K →
      ∀ (u v : Eis) (hu : CanonicalQuadraticSieve.Supported ⟮u⟯)
        (hv : CanonicalQuadraticSieve.Supported ⟮v⟯),
      ‖∑' h : Eis,(discardedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*
        CenteredMomentSupportedCorrelation.actualCorrelation u v hu hv (-h)*
        paperRadialFourier W (K*normValue h)‖ ≤
      (normValue u*normValue v)*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
        ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^A) := by
  obtain ⟨s,C,hC,ht⟩ := actual_discarded_lattice_tail A
  refine ⟨s,C,hC,?_⟩
  intro W Tsec Z Csec H ξ K hT hZ hCsec hthreshold hK u v hu hv
  exact ht W Tsec Z Csec H ξ K (normValue u*normValue v) hT hZ hCsec hthreshold hK
    (by unfold normValue; positivity) _ fun h => CenteredMomentTail.actualCorrelation_norm_le u v hu hv <| -h

theorem retained_product_ne_zero (R : ℝ) (v h : Eis)
    (hne : retainedWeight R (normValue <| v*h) ≠ 0) : v ≠ 0 ∧ h ≠ 0 := by
  have hp := retainedWeight_enclosure R _ hne |>.1
  constructor <;> intro hz <;> simp [hz,normValue] at hp

theorem finite_retained_above (R a : ℝ) (ha : 0 < a) :
    {n : ℤ | Retained R n ∧ ∃ q : ℝ, a ≤ q ∧ dyadicWeight n q ≠ 0}.Finite := by
  obtain ⟨k,hk,_⟩ := exists_mem_Ico_zpow ha (by norm_num : (1:ℝ) < 2)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (4*R) (by norm_num : (1:ℝ) < 2)
  apply Set.finite_Icc k (l:ℤ) |>.subset
  intro n hn
  obtain ⟨hr,q,hq,hne⟩ := hn
  have hu := retained_scale_le R n hr
  have hs := dyadicWeight_support n hne |>.2
  constructor
  · exact zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2) |>.mp (hk.trans_lt <| hq.trans_lt hs) |>.le
  · exact zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2) |>.mp (by
        simpa only [zpow_natCast,dyadicScale] using hu.trans_lt hl) |>.le

end OAI.SevenEighths.CenteredMomentSectorLocalization
