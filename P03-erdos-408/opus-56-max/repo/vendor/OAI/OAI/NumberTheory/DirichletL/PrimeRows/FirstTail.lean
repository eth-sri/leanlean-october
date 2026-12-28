module

public import OAI.NumberTheory.DirichletL.PrimeRows.Product
public import OAI.NumberTheory.DirichletL.Detector.HighRowsFirstRegion

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeInverseAmplification ProbePhysical ProbeEuler

local notation "O" => HeckeFamily.O

def firstPrimeDefectBound (eps : ℝ) (P : PrimeIdeal) : ℝ :=
  240*(P.val.absNorm : ℝ)^(-1-min eps (1/50:ℝ))

theorem firstPrimeDefectBound_nonneg (eps : ℝ) (P : PrimeIdeal) :
    0≤firstPrimeDefectBound eps P := by unfold firstPrimeDefectBound; positivity

theorem firstPrimeDefectBound_summable (eps) (heps : 0<eps) :
    Summable (firstPrimeDefectBound eps) := by
  apply (((CubicEisenstein.fullIdealWeight_summable_norm
        (1+min eps (1/50)) (by
            simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re]
            have hm : 0<min eps (1/50) := by positivity
            linarith)).comp_injective
        (Subtype.val_injective : Function.Injective (fun P : PrimeIdeal=>P.val))).mul_left 240).congr
  intro P
  change 240*‖CubicEisenstein.fullIdealWeight (1+min eps (1/50)) P.val‖=_
  unfold firstPrimeDefectBound CubicEisenstein.fullIdealWeight
  simp only [P.property.ne_zero,ite_false]
  rw [Complex.norm_natCast_cpow_of_pos
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero))]
  simp only [Complex.neg_re,Complex.add_re,Complex.one_re,Complex.ofReal_re]
  congr 2
  ring

structure FirstTail (eps : ℝ) (S : Finset (Ideal O)) : Prop where
  positive : 0<eps
  norm_four : ∀P : PrimeIdeal,P.val∉S → 4≤P.val.absNorm
  small : ∑' P : {P : PrimeIdeal // P.val∉S},firstPrimeDefectBound eps P.val ≤1/6

theorem FirstTail.summable {eps : ℝ} {S : Finset (Ideal O)} (h : FirstTail eps S) :
    Summable (fun P : {P : PrimeIdeal // P.val∉S}=>firstPrimeDefectBound eps P.val) :=
  (firstPrimeDefectBound_summable eps h.positive).subtype _

theorem FirstTail.half {eps : ℝ} {S : Finset (Ideal O)} (h : FirstTail eps S)
    (P : {P : PrimeIdeal // P.val∉S}) : firstPrimeDefectBound eps P.val≤1/2 := by
  linarith [h.small, Summable.le_tsum h.summable P (fun Q _=>firstPrimeDefectBound_nonneg eps Q.val)]

theorem exists_both_source_exclusions (eps) (heps : 0<eps)
    (S₀ : Finset (Ideal O)) (hp : ∀P∈S₀,Prime P)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S₀) :
    ∃S : Finset (Ideal O),S₀⊆S ∧ SourceExclusions S ∧ FirstTail eps S := by
  obtain ⟨N₁,hN₁,hcut₁⟩ := exists_uniform_global_cutoff
  obtain ⟨N₂,hN₂,hcut₂⟩ := show ∃N : ℕ,4≤N ∧ ∀S : Finset (Ideal O), (∀P : PrimeIdeal,P.val.absNorm≤N → P.val∈S) → FirstTail eps S by
      obtain ⟨F,hF⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (firstPrimeDefectBound eps))).2
            (1/6) (by norm_num)).exists
      let N := max 4 (F.sup (fun P=>P.val.absNorm))
      refine ⟨N,le_max_left _ _,?_⟩
      intro S hS
      let T := {P : PrimeIdeal // P.val∉S}
      have hnot (P : T) : P.val∉F := by
        intro hm
        exact P.property (hS P.val ((Finset.le_sup (f:=fun P=>P.val.absNorm) hm).trans
          (le_max_right _ _)))
      let inc : T→{P : PrimeIdeal // P∉F} := fun P=>⟨P.val,hnot P⟩
      refine ⟨heps,?_,?_⟩
      · intro P hP
        grind
      · apply le_trans ?_ hF.le
        exact Summable.tsum_le_tsum_of_inj inc (by
            intro P Q h
            grind)
          (fun P _=>firstPrimeDefectBound_nonneg eps P.val) (fun _=>le_rfl)
          ((firstPrimeDefectBound_summable eps heps).subtype _)
          ((firstPrimeDefectBound_summable eps heps).subtype _)
  let N := max N₁ N₂
  let S := S₀∪smallPrimeSet N
  have hcut : ∀P : PrimeIdeal,P.val.absNorm≤N → P.val∈S := by
    intro P hP
    exact Finset.mem_union_right _ ((show P.val ∈ smallPrimeSet N ↔ Ideal.absNorm P.val ≤ N by simp [smallPrimeSet, P.property]).mpr hP)
  refine ⟨S,Finset.subset_union_left,⟨by
      intro P hP
      rcases Finset.mem_union.mp hP with hP|hP
      · grind
      · exact (Finset.mem_filter.mp hP).2,hbad.trans Finset.subset_union_left,?_⟩,?_⟩
  · exact hcut₁ S (fun P hP=>hcut P (hP.trans (le_max_left _ _)))
  · exact hcut₂ S (fun P hP=>hcut P (hP.trans (le_max_right _ _)))
