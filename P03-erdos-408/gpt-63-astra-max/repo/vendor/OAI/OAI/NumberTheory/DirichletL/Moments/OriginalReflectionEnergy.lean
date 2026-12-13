module

public import OAI.NumberTheory.DirichletL.Moments.ReflectionWeightedEnergy
public import OAI.NumberTheory.DirichletL.Moments.ReflectedNormalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRetainedReflection
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentReflectionMass
open CenteredMomentComparisonReflection CenteredMomentReflectionTailMass
open CenteredMomentSectorLocalization CenteredMomentNaturalPrimitive
open CenteredMomentNaturalReflection EisensteinSchwartzPoisson
local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

lemma masked_decayTwo (F : ℝ→ℂ) (hF : DecayTwo F) (w : ℝ→ℝ)
    (hw : ∀x,0≤w x ∧ w x≤1) : DecayTwo fun x=>(w x:ℂ)*F x := by
  obtain ⟨D,hD,hb⟩ := hF
  refine ⟨D,hD,?_⟩
  intro x hx
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw x).1]
  apply mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (hw x).2) (sq_nonneg x) |>.trans <| hb x hx

section
variable (η : Character) (F : ℝ→ℂ) (hF : DecayTwo F)
include hF

lemma column_retained_discarded (R Y : ℝ) (hY : 0<Y) :
    HeckeDyadic.polynomial η false F Y 0 0=
      HeckeDyadic.polynomial η false (fun x=>(retainedWeight R x:ℂ)*F x) Y 0 0+
      HeckeDyadic.polynomial η false (fun x=>(discardedWeight R x:ℂ)*F x) Y 0 0 := by
  have hr := plain_summable η _ (masked_decayTwo F hF _ <| retainedWeight_bounds R) Y hY
  have hd := plain_summable η _ (masked_decayTwo F hF _ <| discardedWeight_bounds R) Y hY
  simp only [CenteredMomentReflectionDeletion.norm] at hr hd
  rw [polynomial_plain _ _ _ hY,polynomial_plain _ _ _ hY,polynomial_plain _ _ _ hY,
    ←mul_add,←hr.tsum_add hd]
  congr 1
  apply tsum_congr
  intro I
  have hp := retained_add_discarded R (norm I/Y) <| div_pos (norm_pos I) hY
  simp only [CenteredMomentReflectionDeletion.norm] at hp ⊢
  rw [←mul_add,←add_mul,←Complex.ofReal_add,hp,Complex.ofReal_one,one_mul]

lemma bounded_columns :
    ∃C : ℝ,0≤C ∧ ∀Y U : ℝ,0<Y → Y≤U →
      ‖HeckeDyadic.polynomial η false F Y 0 0‖≤C*U ^ᵣ (3/2) := by
  obtain ⟨D,hD,hF⟩ := hF
  obtain ⟨C,hC,hb⟩ := plain_rapid_bound 2 <| by omega
  refine ⟨C*D,by positivity,?_⟩
  intro Y U hY hYU
  apply hb η F D Y hD hY hF |>.trans
  rw [normalized_power_eq Y hY 2]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)-1/2=3/2 by norm_num]
  gcongr

end

lemma reflected_column_summable (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
    (η ηi χ : Character) (F : ℝ→ℂ) (hF : DecayTwo F) (Q X : ℝ)
    (hQ : 0<Q) (hX : 0<X) (D : HeckeIdeals) (hD : D∈S.powerset) :
    Summable fun H : SmoothIdeal S=>coefficient η ηi S D H*
      HeckeDyadic.polynomial χ false F
        (Q*𝒩 (∏P∈D,P)/(X*norm H.val)) 0 0 := by
  obtain ⟨C,hC,hb⟩ := bounded_columns χ F hF
  obtain ⟨K,hK,hKb⟩ := coefficient_column_bound 1 <| by norm_num
  let U := Q*𝒩 (∏P∈S,P)/X
  have hu := div_pos (mul_pos hQ <| subset_product_norm_pos S hS) hX
  exact hKb S hS η ηi (fun E H=>HeckeDyadic.polynomial χ false F
    (Q*𝒩 (∏P∈E,P)/(X*norm H.val)) 0 0)
    (C*U ^ᵣ (3/2)) (by positivity) (by
      intro E hE H
      have hscale := dual_scale_bounds S E hS (Finset.mem_powerset.mp hE) H Q X U hQ hX <| by
        rw [div_mul_cancel₀ _ hX.ne']
      exact hb _ U hscale.1 hscale.2) |>.1 D hD

theorem original_retained_reflection (χ : Character) (hn : χ.residue≠1) :
    ∃(ψ : Character)(G : ℂ),FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ ψ.residue≠1 ∧ ‖G‖=1 ∧
      let S := redundantSet χ.modulus ψ.modulus
      ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm ∧
      ∀(W : 𝒮ℂ)(X R : ℝ)(_hX : 0<X),
        let Q := (ψ.modulus.absNorm:ℝ)
        let Y := fun (D : HeckeIdeals)(H : SmoothIdeal S)=>Q*𝒩 (∏P∈D,P)/(X*norm H.val)
        HeckeDyadic.polynomial χ false W X 0 0=
          G*((∑D∈S.powerset,∑'H : SmoothIdeal S,coefficient ψ ψ.inverse S D H*
            HeckeDyadic.polynomial χ.inverse false
              (fun x=>(retainedWeight R x:ℂ)*paperRadialFourier W x) (Y D H) 0 0)+
            ∑D∈S.powerset,∑'H : SmoothIdeal S,coefficient ψ ψ.inverse S D H*
            HeckeDyadic.polynomial χ.inverse false
              (fun x=>(discardedWeight R x:ℂ)*paperRadialFourier W x) (Y D H) 0 0) := by
  obtain ⟨ψ,G,hp,hnp,hG,hcap,heq⟩ := original_inverse_reflection χ hn
  refine ⟨ψ,G,hp,hnp,hG,hcap,?_⟩
  intro W X R hX
  dsimp only
  rw [heq W X hX]
  congr 1
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro D hD
  have hS := redundantSet_prime χ.modulus ψ.modulus
  have hQ : 0<(ψ.modulus.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr ψ.modulus_ne_bot
  have hF := reflected_decayTwo W
  have hr := reflected_column_summable _ hS ψ ψ.inverse χ.inverse _
    (masked_decayTwo _ hF _ <| retainedWeight_bounds R) _ X hQ hX D hD
  rw [←hr.tsum_add <| reflected_column_summable _ hS ψ ψ.inverse χ.inverse _
    (masked_decayTwo _ hF _ <| discardedWeight_bounds R) _ X hQ hX D hD]
  apply tsum_congr
  intro H
  have hY := dual_scale_bounds _ D hS (Finset.mem_powerset.mp hD) H
    (ψ.modulus.absNorm:ℝ) X ((ψ.modulus.absNorm:ℝ)*𝒩 (∏P∈redundantSet χ.modulus ψ.modulus,P)/X)
    hQ hX (by rw [div_mul_cancel₀ _ hX.ne']) |>.1
  change coefficient ψ ψ.inverse _ D H*HeckeDyadic.polynomial χ.inverse false
    (paperRadialFourier W) _ 0 0=_
  rw [column_retained_discarded χ.inverse _ hF R _ hY,mul_add]

end OAI.SevenEighths.CenteredMomentRetainedReflection

namespace OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation
open scoped Classical ContDiff
open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentReflectionMass
open CenteredMomentSectorLocalization CenteredMomentReflectedTruncation
open CenteredMomentReflectedAnnuli CenteredMomentNaturalPrimitive EisensteinSchwartzPoisson

section
variable (η : Character) (F : ℝ→ℂ)

def finiteAnnularColumn (R Y : ℝ) : ℂ :=
  if hY : 0<Y then ∑n∈retainedAnnuli R Y hY,(Real.sqrt <| dyadicScale n:ℂ)*
    HeckeDyadic.polynomial η false (annularProfile F <| dyadicScale n) (dyadicScale n*Y) 0 0 else 0

lemma finiteAnnularColumn_eq (hF : DecayTwo F)
    (R Y : ℝ) (hY : 0<Y) : finiteAnnularColumn η F R Y=
      HeckeDyadic.polynomial η false (fun x=>(retainedWeight R x:ℂ)*F x) Y 0 0 := by
  rw [finiteAnnularColumn,dite_eq_left hY]
  exact retained_finite_series η F hF R Y hY |>.symm

end

def retainedOriginal (χ ψ : Character) (W : ℝ→ℂ) (X R t : ℝ) : ℂ :=
  let S := redundantSet χ.modulus ψ.modulus
  ∑D∈S.powerset,∑'H : SmoothIdeal S,coefficient ψ ψ.inverse S D H*
    finiteAnnularColumn χ.inverse
      (paperRadialFourier <| CompletedHeight.normTwistedSource W t) R
      ((ψ.modulus.absNorm:ℝ)*𝒩 (∏P∈D,P)/(X*norm H.val))

lemma radical_le_original (χ ψ : Character)
    (hcap : ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm) :
    𝒩 (redundantIdeal χ.modulus ψ.modulus)≤(χ.modulus.absNorm:ℝ) := by
  have hp := Nat.one_le_iff_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr ψ.modulus_ne_bot
  exact_mod_cast (show (redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm by
    nlinarith)

end OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation

namespace OAI.SevenEighths.CenteredMomentOriginalReflectionEnergy
open scoped Classical ContDiff

lemma norm_sq_comparison (a b : ℂ) : ‖a‖^2≤2*‖b‖^2+2*‖a-b‖^2 := by
  have hh : ‖a‖≤‖b‖+‖a-b‖ := by nth_rw 1 [show a=b+(a-b) by ring];exact norm_add_le _ _
  nlinarith [norm_nonneg a,norm_nonneg b,norm_nonneg (a-b),sq_nonneg (‖b‖-‖a-b‖)]

end OAI.SevenEighths.CenteredMomentOriginalReflectionEnergy

namespace OAI.SevenEighths.CenteredMomentRetainedWeightedSource
open scoped Classical
open HeckeFamily CenteredMomentNaturalPrimitive CenteredMomentReflectionDeletion
open CenteredMomentReflectionMass CenteredMomentReflectionWeightedEnergy
open CenteredMomentOriginalReflectionApproximation CenteredMomentReflectedNormalization
open CenteredMomentReflectedAnnuli CenteredMomentReflectedTruncation
open CenteredMomentReflectedUniformPair CenteredMomentSectorLocalization EisensteinSchwartzPoisson

section
variable (χ ψ : Character)

abbrev sourcePrimes := redundantSet χ.modulus ψ.modulus

section
variable (X : ℝ) (hX : 0<X) (D : sourcePrimes χ ψ |>.powerset)
  (H : SmoothIdeal <| sourcePrimes χ ψ)

def dualScale : ℝ :=
  (ψ.modulus.absNorm:ℝ)*𝒩 (∏P∈D.val,P)/(X*norm H.val)

include hX in
lemma dualScale_pos :
    0<dualScale χ ψ X D H := by
  have hD := Finset.prod_ne_zero_iff.mpr fun P hP=>
    redundantSet_prime χ.modulus ψ.modulus P (Finset.mem_powerset.mp D.property hP) |>.ne_zero
  have hQ : 0<(ψ.modulus.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr ψ.modulus_ne_bot
  exact div_pos (mul_pos hQ <| by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD) <| mul_pos hX <| CenteredMomentReflectionDeletion.norm_pos H.val

end

variable (W : ℝ→ℂ) (X R t : ℝ) (hX : 0<X) (B n : ℕ) (P : ℂ)

def retainedColumn (a : Index <| sourcePrimes χ ψ) : ℂ :=
  if a.2∈retainedAnnuli R (dualScale χ ψ X a.1.1 a.1.2)
      (dualScale_pos χ ψ X hX a.1.1 a.1.2) then
    HeckeDyadic.polynomial χ.inverse false
      (normalizedReflected CenteredMomentReflectedAnnuli.logWindow W B n (dyadicScale a.2) t)
      (dyadicScale a.2*dualScale χ ψ X a.1.1 a.1.2) 0 0 * P
  else 0

theorem finiteAnnularColumn_normalized
    (D : sourcePrimes χ ψ |>.powerset) (H : SmoothIdeal <| sourcePrimes χ ψ) :
    finiteAnnularColumn χ.inverse (paperRadialFourier <| CompletedHeight.normTwistedSource W t)
      R (dualScale χ ψ X D H)*P =
    (((1+‖t‖)^n:ℝ):ℂ)*∑'k : ℤ,(annularMass B k:ℂ)*
      retainedColumn χ ψ W X R t hX B n P ((D,H),k) := by
  rw [finiteAnnularColumn,dite_eq_left <| dualScale_pos χ ψ X hX D H,
    tsum_eq_sum (s:=retainedAnnuli R (dualScale χ ψ X D H) <| dualScale_pos χ ψ X hX D H)
      fun k hk=>by simp only [retainedColumn,ite_eq_right hk,mul_zero],
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [retainedColumn,ite_eq_left hk,actual_annular_normalization]
  ring

variable (hs : Summable fun a : Index <| sourcePrimes χ ψ=>
    ‖signedWeight ψ ψ.inverse (sourcePrimes χ ψ) B a*
      retainedColumn χ ψ W X R t hX B n P a‖)
include hs

theorem retainedOriginal_eq_weighted :
    retainedOriginal χ ψ W X R t*P =
      (((1+‖t‖)^n:ℝ):ℂ)*∑'a : Index (sourcePrimes χ ψ),
        signedWeight ψ ψ.inverse (sourcePrimes χ ψ) B a*
          retainedColumn χ ψ W X R t hX B n P a := by
  rw [signed_series_reindex ψ ψ.inverse (sourcePrimes χ ψ) B _ hs]
  change (∑D∈sourcePrimes χ ψ |>.powerset,∑'H : SmoothIdeal (sourcePrimes χ ψ),
    coefficient ψ ψ.inverse (sourcePrimes χ ψ) D H*
      finiteAnnularColumn χ.inverse (paperRadialFourier <| CompletedHeight.normTwistedSource W t)
        R ((ψ.modulus.absNorm:ℝ)*𝒩 (∏P∈D,P)/(X*norm H.val)))*P = _
  rw [←Finset.sum_coe_sort (sourcePrimes χ ψ).powerset,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  rw [←tsum_mul_right,←tsum_mul_left]
  apply tsum_congr
  intro H
  change coefficient ψ ψ.inverse (sourcePrimes χ ψ) D.val H*
    finiteAnnularColumn χ.inverse (paperRadialFourier <| CompletedHeight.normTwistedSource W t)
      R (dualScale χ ψ X D H)*P = _
  rw [mul_assoc,finiteAnnularColumn_normalized χ ψ W X R t hX B n P D H]
  simp only [mul_assoc,tsum_mul_left]
  ring

theorem retainedOriginal_fiber_summable (D : sourcePrimes χ ψ |>.powerset) :
    Summable fun H : SmoothIdeal <| sourcePrimes χ ψ=>
      ‖coefficient ψ ψ.inverse (sourcePrimes χ ψ) D.val H*
        finiteAnnularColumn χ.inverse (paperRadialFourier <| CompletedHeight.normTwistedSource W t)
          R (dualScale χ ψ X D H)*P‖ := by
  apply hs.of_norm.prod.prod_factor D |>.mul_left (((1+‖t‖)^n:ℝ):ℂ) |>.norm.congr
  intro H
  congr 1
  rw [mul_assoc,finiteAnnularColumn_normalized χ ψ W X R t hX B n P D H]
  simp only [signedWeight,mul_assoc,tsum_mul_left]
  ring

end

theorem actual_retained_weighted_energy (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{ι : Type*} [Fintype ι],
      ∀(χ ψ : ι→Character)(W : ι→ℝ→ℂ)(X R t : ι→ℝ)
        (hX : ∀i,0<X i)(B : ι→ℕ)(n : ℕ)(P : ι→ℂ),
      (∀i,2≤B i) → ∀(T Rcap E : ℝ),0≤T → (∀i,‖t i‖≤T) → 1≤Rcap →
      (∀i,𝒩 (∏Q∈sourcePrimes (χ i) <| ψ i,Q)≤Rcap) →
      (∀a : ∀i,Index <| sourcePrimes (χ i) <| ψ i,
        (∑i,‖retainedColumn (χ i) (ψ i) (W i) (X i) (R i) (t i) (hX i) (B i) n (P i) <| a i‖^2)≤E) →
      (∀i,Summable fun a : Index <| sourcePrimes (χ i) <| ψ i=>
        ‖signedWeight (ψ i) (ψ i).inverse (sourcePrimes (χ i) <| ψ i) (B i) a*
          retainedColumn (χ i) (ψ i) (W i) (X i) (R i) (t i) (hX i) (B i) n (P i) a‖) ∧
      (∀i,retainedOriginal (χ i) (ψ i) (W i) (X i) (R i) (t i)*P i =
        (((1+‖t i‖)^n:ℝ):ℂ)*∑'a : Index (sourcePrimes (χ i) <| ψ i),
          signedWeight (ψ i) (ψ i).inverse (sourcePrimes (χ i) <| ψ i) (B i) a*
            retainedColumn (χ i) (ψ i) (W i) (X i) (R i) (t i) (hX i) (B i) n (P i) a) ∧
      (∀i,∀D : sourcePrimes (χ i) (ψ i) |>.powerset,
        Summable fun H : SmoothIdeal <| sourcePrimes (χ i) <| ψ i=>
          ‖coefficient (ψ i) (ψ i).inverse (sourcePrimes (χ i) <| ψ i) D.val H*
            finiteAnnularColumn (χ i).inverse
              (paperRadialFourier <| CompletedHeight.normTwistedSource (W i) <| t i)
              (R i) (dualScale (χ i) (ψ i) (X i) D H)*P i‖) ∧
      (∑i,‖retainedOriginal (χ i) (ψ i) (W i) (X i) (R i) (t i)*P i‖^2) ≤
        C*Rcap^ε*(1+T)^(2*n)*E := by
  obtain ⟨C,hC,hbound⟩ := actual_reflection_energy ε hε
  refine ⟨C,hC,?_⟩
  intro ι _ χ ψ W X R t hX B n P hB T Rcap E hT ht hRcap hcap hselection
  let f (i : ι) := retainedColumn (χ i) (ψ i) (W i) (X i) (R i) (t i) (hX i) (B i) n <| P i
  have he := hbound (fun i=>sourcePrimes (χ i) <| ψ i)
    (fun i=>redundantSet_prime (χ i).modulus (ψ i).modulus) ψ (fun i=>ψ i |>.inverse)
    B hB Rcap E hRcap hcap f hselection
  have hid (i : ι) := retainedOriginal_eq_weighted (χ i) (ψ i) (W i) (X i) (R i) (t i)
    (hX i) (B i) n (P i) <| he.1 i
  refine ⟨he.1,hid,?_,?_⟩
  · intro i D
    exact retainedOriginal_fiber_summable (χ i) (ψ i) (W i) (X i) (R i) (t i)
      (hX i) (B i) n (P i) (he.1 i) D
  · let z (i : ι) := ∑'a : Index (sourcePrimes (χ i) <| ψ i),
        signedWeight (ψ i) (ψ i).inverse (sourcePrimes (χ i) <| ψ i) (B i) a*f i a
    have hn (i : ι) :
        ‖retainedOriginal (χ i) (ψ i) (W i) (X i) (R i) (t i)*P i‖=(1+‖t i‖)^n*‖z i‖ := by
      rw [hid i,norm_mul,Complex.norm_real,Real.norm_of_nonneg <| by positivity]
    have hp (i : ι) : (1+‖t i‖)^n≤(1+T)^n :=
      pow_le_pow_left₀ (by positivity) (by linarith [ht i]) n
    calc
      _
          = ∑i,((1+‖t i‖)^n*‖z i‖)^2 := by simp_rw [hn]
      _ ≤ ∑i,((1+T)^n*‖z i‖)^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (hp i) <| norm_nonneg _) 2
      _ = ((1+T)^n)^2*∑i,‖z i‖^2 := by simp only [mul_pow,Finset.mul_sum]
      _ ≤ C*Rcap^ε*(1+T)^(2*n)*E :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_left he.2 <| sq_nonneg _) <| by rw [←pow_mul,Nat.mul_comm n 2];ring

end OAI.SevenEighths.CenteredMomentRetainedWeightedSource
