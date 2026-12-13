module

public import OAI.NumberTheory.DirichletL.Detector.GlobalHolomorphic
public import OAI.NumberTheory.DirichletL.Detector.HighEulerRational
public import OAI.NumberTheory.DirichletL.Detector.FixedEuler

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ProbeEuler

def globalPrimeDefectBound (P : PrimeIdeal) : ℝ :=
  240*𝒩 P.val^(-(17/10:ℝ))

def globalClosedCorrection (η : HeckeFamily.Character) (S : EisIdeals) (x w z : ℂ) : ℂ :=
  ∏' P : {P : PrimeIdeal // P.val∉S},idealClosedCorrection η P.val x w z

lemma globalPrimeDefectBound_nonneg (P : PrimeIdeal) : 0≤globalPrimeDefectBound P := by
  unfold globalPrimeDefectBound
  positivity

lemma globalPrimeDefectBound_summable : Summable globalPrimeDefectBound := by
  apply CubicEisenstein.fullIdealWeight_summable_norm ((17/10:ℝ):ℂ) (by norm_num) |>.comp_injective
    (Subtype.val_injective : Function.Injective (fun P : PrimeIdeal=>P.val)) |>.mul_left 240 |>.congr
  intro P
  change 240*‖CubicEisenstein.fullIdealWeight ((17/10:ℝ):ℂ) P.val‖=globalPrimeDefectBound P
  unfold globalPrimeDefectBound CubicEisenstein.fullIdealWeight
  simp only [P.property.ne_zero,ite_false]
  rw [Complex.norm_natCast_cpow_of_pos <| Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero]
  norm_num

structure CorrectionTail (S : EisIdeals) : Prop where
  norm_four : ∀P : PrimeIdeal,P.val∉S → 4≤Ideal.absNorm P.val
  small : (∑' P : {P : PrimeIdeal // P.val∉S},globalPrimeDefectBound P.val)≤1/6

lemma CorrectionTail.summable {S : EisIdeals} (_h : CorrectionTail S) :
    Summable fun P : {P : PrimeIdeal // P.val∉S}=>globalPrimeDefectBound P.val :=
  globalPrimeDefectBound_summable.subtype _

lemma CorrectionTail.half {S : EisIdeals} (h : CorrectionTail S)
    (P : {P : PrimeIdeal // P.val∉S}) : globalPrimeDefectBound P.val≤1/2 := by
  have hh := Summable.le_tsum h.summable P fun Q _=>globalPrimeDefectBound_nonneg Q.val
  linarith [h.small]

section
variable (η : HeckeFamily.Character)

lemma idealClosedCorrection_bound (P : PrimeIdeal)
    (hP : 4≤Ideal.absNorm P.val) (x w z : ℂ)
    (hx : 7/8≤x.re) (hw : 9/10≤w.re) (hz : 4/25≤z.re) :
    ‖idealClosedCorrection η P x w z-1‖≤globalPrimeDefectBound P := by
  apply unramifiedClosed_open_region_bound
  · exact_mod_cast hP
  · exact actualAPhase_norm_le_one η _
  · exact HeckeFamily.idealCoeff_norm_le_one η P.val
  · simp
  · exact hx
  · exact hw
  · exact hz

variable (S : EisIdeals) (hS : CorrectionTail S)
include hS

section
variable (x w z : ℂ) (hx : 7/8≤x.re) (hw : 9/10≤w.re) (hz : 4/25≤z.re)
include hx hw hz

theorem globalClosedCorrection_bound :
    ‖globalClosedCorrection η S x w z-1‖≤1/2 :=
  product_defect_le _ _ hS.summable
    (fun P=>idealClosedCorrection_bound η P.val (hS.norm_four P.val P.property) x w z hx hw hz)
    hS.half hS.small

lemma globalClosedCorrection_multipliable :
    Multipliable fun P : {P : PrimeIdeal // P.val∉S}=>idealClosedCorrection η P.val x w z := by
  let F := fun P : {P : PrimeIdeal // P.val∉S}=>idealClosedCorrection η P.val x w z
  let B := fun P : {P : PrimeIdeal // P.val∉S}=>globalPrimeDefectBound P.val
  have hB (P) : ‖F P-1‖≤B P :=
    idealClosedCorrection_bound η P.val (hS.norm_four P.val P.property) x w z hx hw hz
  refine ⟨Complex.exp (∑' P,Complex.log (F P)),?_⟩
  apply (log_summable_of_defect F B hS.summable hB hS.half |>.of_norm.hasSum.cexp).congr
  intro T
  apply Finset.prod_congr rfl
  intro P hP
  exact Complex.exp_log <| factor_ne_zero_of_defect _ <| hB P |>.trans <| hS.half P

end

theorem globalClosedCorrection_analytic_x (w z : ℂ) (hw : 9/10≤w.re) (hz : 4/25≤z.re) :
    AnalyticOnNhd ℂ (globalClosedCorrection η S · w z) {x : ℂ|7/8<x.re} := by
  apply normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hS.summable
  · intro P
    apply unramifiedClosed_analytic_x
    · exact_mod_cast hS.norm_four P.val P.property
    · exact actualAPhase_norm_le_one η _
    · exact HeckeFamily.idealCoeff_norm_le_one η _
    · simp
    · exact hz
  · intro P x hx
    exact idealClosedCorrection_bound η P.val (hS.norm_four P.val P.property) x w z hx.le hw hz
  · exact hS.half

theorem globalClosedCorrection_analytic_w (x z : ℂ) (hx : 7/8≤x.re) (hz : 4/25≤z.re) :
    AnalyticOnNhd ℂ (globalClosedCorrection η S x · z) {w : ℂ|9/10<w.re} := by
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
  · exact hS.half

theorem globalClosedCorrection_analytic_z (x w : ℂ) (hx : 7/8≤x.re) (hw : 9/10≤w.re) :
    AnalyticOnNhd ℂ (globalClosedCorrection η S x w) {z : ℂ|4/25<z.re} := by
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
  · exact hS.half

end

theorem exists_uniform_global_cutoff :
    ∃N : ℕ,4≤N ∧ ∀S : EisIdeals,
      (∀P : PrimeIdeal,Ideal.absNorm P.val≤N → P.val∈S) → CorrectionTail S := by
  obtain ⟨F,hF⟩ := tendsto_order.1 (tendsto_tsum_compl_atTop_zero globalPrimeDefectBound) |>.2 (1/6) (by norm_num) |>.exists
  let N := max 4 <| F.sup fun P=>Ideal.absNorm P.val
  refine ⟨N,le_max_left _ _,?_⟩
  intro S hS
  let T := {P : PrimeIdeal // P.val∉S}
  have hnot (P : T) : P.val∉F := fun hm => P.property <| hS P.val <| Finset.le_sup (f:=fun P : PrimeIdeal=>Ideal.absNorm P.val) hm |>.trans <| le_max_right _ _
  let inc : T→{P : PrimeIdeal // P∉F} := fun P=>⟨P.val,hnot P⟩
  have hi : Function.Injective inc := fun P Q h => Subtype.ext <| congrArg (fun P : {P : PrimeIdeal // P∉F}=>P.val) h
  constructor
  · intro P hP
    grind
  · apply le_trans ?_ hF.le
    exact Summable.tsum_le_tsum_of_inj inc hi
      (fun P _=>globalPrimeDefectBound_nonneg P.val) (fun _=>le_rfl)
      (globalPrimeDefectBound_summable.subtype _) <| globalPrimeDefectBound_summable.subtype _

open HeckeFamily CanonicalQuadraticSieve

theorem principalHigh_L_factorization (S : EisIdeals) (hS : ∀P∈S,Prime P)
    (hgood : ∀P : PrimeIdeal,P.val∉S → Supported P.val) (htail : CorrectionTail S)
    (η : Character) (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    markedIdealHighSeries S 1 η 1 x w z =
      LFunction (fixedSourcePrincipal S hS) (6*z) * LFunction (fixedSourcePrincipal S hS) w /
        LFunction (η.excludePrimes S hS) x * globalClosedCorrection η S x w z := by
  have hx1 : 1<x.re := by linarith
  have hw1 : 1<w.re := by linarith
  have hz1 : 1<(6*z).re := by
    norm_num [Complex.mul_re]
    linarith
  have he := fixedSourcePrincipal_hasProd S hS (6*z) hz1 |>.mul
    (fixedSourcePrincipal_hasProd S hS w hw1) |>.mul
      (excludedTarget_hasProd η S hS x hx1 |>.inv₀
        <| LFunction_ne_zero_of_one_lt_re (η.excludePrimes S hS) hx1) |>.mul (globalClosedCorrection_multipliable η S htail x w z (by linarith) (by linarith) <| by linarith).hasProd
  have hlocal (P : {P : PrimeIdeal // P.val∉S}) :
      (1-CubicEisenstein.fullIdealWeight (6*z) P.val.val)⁻¹ *
       (1-CubicEisenstein.fullIdealWeight w P.val.val)⁻¹ *
       ((1-idealCoeff η P.val.val*CubicEisenstein.fullIdealWeight x P.val.val)⁻¹)⁻¹ *
       idealClosedCorrection η P.val x w z = idealHighLocalFactor η P.val.val x w z := by
    rw [idealHighLocalFactor_rational η P.val (hgood P.val P.property) x w z hx hw hz]
    simp only [CubicEisenstein.fullIdealWeight,P.val.property.ne_zero,ite_false,
      Complex.ofReal_natCast,div_eq_mul_inv,mul_inv_rev,inv_inv]
    rw [show -(6*z)=(-6:ℂ)*z by ring]
    ring
  exact excludedIdealHighSeries_hasProd_outside S hS η x w z hx hw hz |>.unique <| by
    simpa only [hlocal,div_eq_mul_inv,globalClosedCorrection] using he

open UniqueFactorizationMonoid

lemma outside_prime_supported (S : EisIdeals) (hbad : fixedBadPrimes⊆S)
    (P : PrimeIdeal) (hP : P.val∉S) : Supported P.val := by
  let := Ideal.isPrime_of_prime P.property
  let := Ideal.IsPrime.isMaximal inferInstance P.property.ne_zero
  refine ⟨P.property.ne_zero,?_⟩
  intro Q hQ
  have heq : Q=P.val := by
    simpa only [normalizedFactors_irreducible P.property.irreducible,normalize_eq,
      Multiset.mem_singleton] using hQ
  subst Q
  exact prime_good_iff_not_bad P.val |>.mpr fun h=>hP <| hbad h

structure SourceExclusions (S : EisIdeals) : Prop where
  prime : ∀P∈S,Prime P
  bad : fixedBadPrimes⊆S
  tail : CorrectionTail S

theorem source_principalHigh_L_factorization (S : EisIdeals) (hS : SourceExclusions S)
    (η : HeckeFamily.Character) (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    markedIdealHighSeries S 1 η 1 x w z =
      HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) (6*z) *
      HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) w /
        HeckeFamily.LFunction (η.excludePrimes S hS.prime) x * globalClosedCorrection η S x w z :=
  principalHigh_L_factorization S hS.prime (outside_prime_supported S hS.bad) hS.tail η x w z hx hw hz

end OAI.SevenEighths.ProbePhysical
