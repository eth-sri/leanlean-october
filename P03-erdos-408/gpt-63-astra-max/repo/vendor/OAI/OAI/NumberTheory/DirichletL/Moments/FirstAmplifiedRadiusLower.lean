module

public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedNorm
public import OAI.NumberTheory.DirichletL.Moments.CommonRadiusSaving

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicRows
open scoped Classical SchwartzMap
open ConcreteTraceCRT HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstPhysicalSource
open CenteredMomentCanonicalFirst CenteredMomentFirstWholeKernel CenteredMomentLogDyadic
open CenteredMomentSectorLocalization CenteredMomentFirstAmplificationChoice

section
variable (rows : Finset HeckeO) (n : Fin 4→ℤ)

def activeRows : Finset HeckeO :=
  rows.filter fun h => h∈dyadRows (n 1)

section
variable (h : HeckeO)

lemma mem_activeRows :
    h∈activeRows rows n ↔ h∈rows ∧ dyadicWeight (n 1) (normValue h)≠0 := by
  simp only [activeRows,Finset.mem_filter,mem_dyadRows]

variable (hh : h∈activeRows rows n)
include hh

lemma activeRows_nonzero : h≠0 :=
  dyadRows_ne_zero (n 1) h (Finset.mem_filter.mp hh).2

lemma activeRows_norm :
    1≤normValue h ∧ dyadicScale (n 1)/4<normValue h ∧ normValue h<dyadicScale (n 1) :=
  ⟨normValue_ge_one h <| activeRows_nonzero rows n h hh,
    dyadicWeight_support (n 1) (mem_activeRows rows n h |>.mp hh).2⟩

end

lemma activeRows_scale_gt_one
    (hne : activeRows rows n |>.Nonempty) : 1<dyadicScale (n 1) := by
  obtain ⟨h,hh⟩:=hne
  exact activeRows_norm rows n h hh |>.1.trans_lt (activeRows_norm rows n h hh).2.2

end

lemma row_log_window (n : ℤ) (h : HeckeO) :
    logAnnulus (Real.log <| ‖eisEmbedding h‖^2/dyadicScale n) =
      (dyadicWeight n <| normValue h:ℂ) := by
  by_cases hh : h=0
  · subst h
    simp only [map_zero,norm_zero,zero_pow (by decide : 2≠0),zero_div,Real.log_zero,
      logAnnulus,Real.exp_zero]
    rw [annulus_zero_high 1 le_rfl,
      show normValue (0:HeckeO)=0 by simp [normValue_eq_embedding],
      dyadicWeight_zero_nonpos n 0 le_rfl,Complex.ofReal_zero]
  · rw [←normValue_eq_embedding]
    exact actual_dyadic_log_window n (normValue h)
      (zero_lt_one.trans_le <| normValue_ge_one h hh) |>.symm

theorem block_activeRows (η : Character) (m A : HeckeO) (t : ℝ)
    (S : HeckeIdeals) (c : HeckeIdeal→ℂ) (C D : HeckeIdeal)
    (hC : Supported C) (hD : Supported D) (E : Finset <| CommonIndex C D)
    (rows : Finset HeckeO) (W : 𝒮ℂ) (K : ℝ) (n : Fin 4→ℤ) :
    block η m A t S c C D hC hD E rows W (fun _=>logAnnulus) K
      (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) (dyadicScale <| n 3) =
    block η m A t S c C D hC hD E (activeRows rows n) W (fun _=>logAnnulus) K
      (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) (dyadicScale <| n 3) := by
  unfold block activeRows
  dsimp only
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hd : h∈dyadRows (n 1)
  · simp only [hd,ite_true]
  · simp only [hd,windows,row_log_window,show dyadicWeight (n 1) (normValue h)=0 by
        simpa only [mem_dyadRows,not_not] using hd,Complex.ofReal_zero,
      mul_zero,zero_mul,ite_self,Finset.sum_const_zero]

end OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicRows

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedRadiusLower
open scoped Classical
open CenteredMomentAmplifiedRetainedRadius CenteredMomentSectorLocalization
open CenteredMomentFirstAmplificationChoice CenteredMomentFirstScale
open CenteredMomentFirstPhysicalDyadicRows

lemma base_radius_identity (Z K0 Csec xi : ℝ) (hZ : 1<Z) (hC : 0<Csec) :
    Z^(K0+frequencyLoss Z (32*Csec) xi)=128*Csec*Z^K0*Z^(xi/2) := by
  have h := source_enclosure_power Z (32*Csec) K0 xi 1 hZ (by positivity) zero_lt_one
  simpa using h.symm.trans <| by ring

lemma retained_base_le (Z K0 Csec Tsec xi H0 : ℝ) (hZ : 1<Z) (hC : 0<Csec)
    (hsec : Tsec≤Csec*Z^K0) (hrow : H0≤4*frequencyRadius Tsec Z xi) :
    H0≤Z^(K0+frequencyLoss Z (32*Csec) xi) := by
  rw [base_radius_identity Z K0 Csec xi hZ hC]
  have hp : 0≤Z^(xi/2) := Real.rpow_nonneg (zero_lt_one.trans hZ).le _
  have hq : 0≤Z^K0 := Real.rpow_nonneg (zero_lt_one.trans hZ).le _
  exact le_trans
    hrow
    <| le_trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsec hp) <| by norm_num)
      <| by nlinarith [mul_nonneg (mul_nonneg hC.le hq) hp]

theorem common_radii_lower (Z d K0 c sigma reserve Csec Tsec xi H0 : ℝ)
    (hZ : 1<Z) (hC : 0<Csec) (hsigma : 0≤sigma) (hreserve : 0≤reserve)
    (hsec : Tsec≤Csec*Z^K0) (hrow : H0≤4*frequencyRadius Tsec Z xi)
    (p : Eis) (k : ℕ) :
    H0≤mainCommonRadius Z d K0 c sigma (frequencyLoss Z (32*Csec) xi) reserve ∧
    H0≤errorCommonRadius Z d K0 c sigma (frequencyLoss Z (32*Csec) xi) reserve p k := by
  have hb := retained_base_le Z K0 Csec Tsec xi H0 hZ hC hsec hrow
  constructor
  · apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    linarith [le_max_right (d-c) (0:ℝ)]
  · apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    linarith [le_max_right (d-c-2*errorRemoval p Z k+errorMoving p Z k) (0:ℝ)]

variable (I J E : EisIdeal) (hE : E≠0) (K X Z Csec Tsec xi d c sigma reserve : ℝ) (hK : 0<K)
  (hX : 0<X) (hZ : 1<Z) (hC : 0<Csec) (hsigma : 0≤sigma) (hreserve : 0≤reserve)
  (hsec : Tsec≤Csec*firstNominalScale I J E K X)
include hE hK hX hZ hC hsigma hreserve hsec

theorem actual_retained_radii_lower
    (n : ℤ) (hn : Retained (frequencyRadius Tsec Z xi) n) (p : Eis) (k : ℕ) :
    dyadicScale n≤mainCommonRadius Z d (nominalLog I J E K X Z) c sigma
      (frequencyLoss Z (32*Csec) xi) reserve ∧
    dyadicScale n≤errorCommonRadius Z d (nominalLog I J E K X Z) c sigma
      (frequencyLoss Z (32*Csec) xi) reserve p k := by
  apply common_radii_lower Z d _ c sigma reserve Csec Tsec xi _ hZ hC hsigma hreserve
  · simpa only [nominalLog,Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ)
      <| firstNominalScale_pos I J E hE K X hK hX] using hsec
  · exact retained_scale_le _ n hn

theorem active_row_reciprocals (rows : Finset Eis) (n : Fin 4→ℤ)
    (hn : Retained (frequencyRadius Tsec Z xi) <| n 1)
    (hne : activeRows rows n |>.Nonempty) (p : Eis) (k : ℕ) :
    (mainCommonRadius Z d (nominalLog I J E K X Z) c sigma
      (frequencyLoss Z (32*Csec) xi) reserve)⁻¹≤1 ∧
    (errorCommonRadius Z d (nominalLog I J E K X Z) c sigma
      (frequencyLoss Z (32*Csec) xi) reserve p k)⁻¹≤1 := by
  have hb := actual_retained_radii_lower I J E hE K X Z Csec Tsec xi d c sigma reserve
    hK hX hZ hC hsigma hreserve hsec (n 1) hn p k
  have ho := activeRows_scale_gt_one rows n hne |>.le
  exact ⟨inv_le_one_of_one_le₀ <| ho.trans hb.1,inv_le_one_of_one_le₀ <| ho.trans hb.2⟩

end OAI.SevenEighths.CenteredMomentFirstAmplifiedRadiusLower
