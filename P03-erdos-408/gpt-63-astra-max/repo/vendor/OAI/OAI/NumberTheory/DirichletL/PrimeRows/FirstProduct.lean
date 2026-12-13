module

public import OAI.NumberTheory.DirichletL.PrimeRows.Continuation
public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedUnramified

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily ProbePhysical ProbeEuler

section
variable (eps : ℝ)

def firstPrimeDefectBound (P : PrimeIdeal) : ℝ :=
  240*(P.val.absNorm : ℝ)^(-1-min eps (1/50:ℝ))

theorem firstPrimeDefectBound_nonneg (P : PrimeIdeal) :
    0≤firstPrimeDefectBound eps P := by unfold firstPrimeDefectBound; positivity

theorem firstPrimeDefectBound_summable (heps : 0<eps) :
    Summable <| firstPrimeDefectBound eps := by
  have h := CubicEisenstein.fullIdealWeight_summable_norm
    (1+min eps (1/50:ℝ) : ℂ) (by
      simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re]
      have hm : 0<min eps (1/50:ℝ) := lt_min heps <| by norm_num
      linarith) |>.comp_injective
    (Subtype.val_injective : Function.Injective (fun P : PrimeIdeal=>P.val))
  apply h.mul_left 240 |>.congr
  intro P
  change 240*‖CubicEisenstein.fullIdealWeight (1+min eps (1/50:ℝ) : ℂ) P.val‖=_
  unfold firstPrimeDefectBound CubicEisenstein.fullIdealWeight
  simp only [P.property.ne_zero,ite_false]
  rw [Complex.norm_natCast_cpow_of_pos
    <| Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero]
  simp only [Complex.neg_re,Complex.add_re,Complex.one_re,Complex.ofReal_re]
  congr 2
  ring

end

structure FirstTail (eps : ℝ) (S : HeckeIdeals) : Prop where
  positive : 0<eps
  norm_four : ∀P : PrimeIdeal,P.val∉S → 4≤P.val.absNorm
  small : (∑' P : {P : PrimeIdeal // P.val∉S},firstPrimeDefectBound eps P.val)≤1/6

section
variable {eps : ℝ} {S : HeckeIdeals} (h : FirstTail eps S)
include h

theorem FirstTail.summable :
    Summable fun P : {P : PrimeIdeal // P.val∉S}=>firstPrimeDefectBound eps P.val :=
  firstPrimeDefectBound_summable eps h.positive |>.subtype _

theorem FirstTail.half
    (P : {P : PrimeIdeal // P.val∉S}) : firstPrimeDefectBound eps P.val≤1/2 := by
  have hh := Summable.le_tsum h.summable P fun Q _=>firstPrimeDefectBound_nonneg eps Q.val
  linarith [h.small]

end

section
variable (eps : ℝ) (heps : 0<eps)
include heps

theorem exists_first_cutoff :
    ∃N : ℕ,4≤N ∧ ∀S : HeckeIdeals,
      (∀P : PrimeIdeal,P.val.absNorm≤N → P.val∈S) → FirstTail eps S := by
  obtain ⟨F,hF⟩ := tendsto_order.1 (tendsto_tsum_compl_atTop_zero <| firstPrimeDefectBound eps) |>.2
    (1/6) (by norm_num) |>.exists
  let N := max 4 <| F.sup fun P=>P.val.absNorm
  refine ⟨N,le_max_left _ _,?_⟩
  intro S hS
  let T := {P : PrimeIdeal // P.val∉S}
  have hnot (P : T) : P.val∉F := fun hm => P.property <| hS P.val <| Finset.le_sup (f:=fun P : PrimeIdeal=>P.val.absNorm) hm |>.trans
      <| le_max_right _ _
  let inc : T→{P : PrimeIdeal // P∉F} := fun P=>⟨P.val,hnot P⟩
  have hi : Function.Injective inc := fun P Q h => Subtype.ext <| congrArg (fun P : {P : PrimeIdeal // P∉F}=>P.val) h
  refine ⟨heps,?_,?_⟩
  · intro P hP
    grind
  · apply le_trans ?_ hF.le
    exact Summable.tsum_le_tsum_of_inj inc hi
      (fun P _=>firstPrimeDefectBound_nonneg eps P.val) (fun _=>le_rfl)
      (firstPrimeDefectBound_summable eps heps |>.subtype _)
      <| firstPrimeDefectBound_summable eps heps |>.subtype _

theorem exists_both_source_exclusions
    (S₀ : HeckeIdeals) (hp : ∀P∈S₀,Prime P)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S₀) :
    ∃S : HeckeIdeals,S₀⊆S ∧ SourceExclusions S ∧ FirstTail eps S := by
  obtain ⟨N₁,hN₁,hcut₁⟩ := exists_uniform_global_cutoff
  obtain ⟨N₂,hN₂,hcut₂⟩ := exists_first_cutoff eps heps
  let N := max N₁ N₂
  let S := S₀∪smallPrimeSet N
  have hpS : ∀P∈S,Prime P := by
    intro P hP
    rcases Finset.mem_union.mp hP with hP|hP
    · exact hp P hP
    · exact Finset.mem_filter.mp hP |>.2
  have hcut : ∀P : PrimeIdeal,P.val.absNorm≤N → P.val∈S := fun P hP => Finset.mem_union_right _ <| mem_smallPrimeSet N P |>.mpr hP
  refine ⟨S,Finset.subset_union_left,⟨hpS,hbad.trans Finset.subset_union_left,?_⟩,?_⟩
  · exact hcut₁ S fun P hP=>hcut P <| hP.trans <| le_max_left _ _
  · exact hcut₂ S fun P hP=>hcut P <| hP.trans <| le_max_right _ _

end
open HeckeInverseAmplification CanonicalRowCompletion

theorem unramifiedFactor_first_defect (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hP : 4≤P.val.absNorm) (x w z : ℂ) (eps : ℝ) (heps : 0<eps)
    (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re)
    (hw : -(1/100:ℝ)≤w.re) (hxw : 1+eps≤x.re+w.re) :
    ‖unramifiedFactor η u P x w z-1‖≤firstPrimeDefectBound eps P := by
  unfold unramifiedFactor
  split_ifs
  · simpa using firstPrimeDefectBound_nonneg eps P
  · apply unramifiedClosed_first_region_bound
    · exact_mod_cast hP
    · exact actualAPhase_norm_le_one η _
    · exact idealCoeff_norm_le_one η _
    · exact idealRowHom_norm u.val _
    · exact heps
    · exact hx
    · exact hz
    · exact hw
    · exact hxw

variable (eps : ℝ) (S : HeckeIdeals) (hS : FirstTail eps S) (η : Character) (u : FreeRow)
  (x w z : ℂ) (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re) (hw : -(1/100:ℝ)≤w.re)
  (hxw : 1+eps≤x.re+w.re)
include hS hx hz hw hxw

theorem unramifiedProduct_first_defect :
    ‖unramifiedProduct S η u x w z-1‖≤1/2 :=
  product_defect_le _ _ hS.summable
    (fun P => unramifiedFactor_first_defect η u P.val (hS.norm_four P.val P.property)
      x w z eps hS.positive hx hz hw hxw) hS.half hS.small

theorem unramifiedProduct_first_multipliable :
    Multipliable fun P : {P : PrimeIdeal // P.val∉S}=>unramifiedFactor η u P.val x w z := by
  let F := fun P : {P : PrimeIdeal // P.val∉S}=>unramifiedFactor η u P.val x w z
  let B := fun P : {P : PrimeIdeal // P.val∉S}=>firstPrimeDefectBound eps P.val
  have hB (P) : ‖F P-1‖≤B P :=
    unramifiedFactor_first_defect η u P.val (hS.norm_four P.val P.property)
      x w z eps hS.positive hx hz hw hxw
  refine ⟨Complex.exp (∑' P,Complex.log (F P)),?_⟩
  apply (log_summable_of_defect F B hS.summable hB hS.half |>.of_norm.hasSum.cexp).congr
  intro T
  apply Finset.prod_congr rfl
  intro P hP
  exact Complex.exp_log <| factor_ne_zero_of_defect _ <| hB P |>.trans <| hS.half P

end OAI.SevenEighths.ProbeHighRowFamily
