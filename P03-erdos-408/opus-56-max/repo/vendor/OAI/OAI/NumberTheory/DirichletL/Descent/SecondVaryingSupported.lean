module

public import OAI.NumberTheory.DirichletL.Descent.SecondVaryingLists
public import OAI.NumberTheory.DirichletL.Descent.SecondPuncture

public section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic

open scoped Classical

noncomputable section

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

theorem actual_second_supported_varying_lists_energy
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (hc : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
    {Jo } (u v : Eisˣ) (source : Finset (MarkedSecondSource ι Jo 0))
    (hs : ActualSecondSourceConditions p source)
    (Ψ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (m : MarkedSecondSource ι Jo 0 → Eis) (z)
    (J₁ J₂ : Finset σ) (base₁ base₂)
    (L₁ L₂)
    (hL₁ : ∀ x∈source,∀ i∈J₁,L₁ x i⊆base₁ i)
    (hL₂ : ∀ x∈source,∀ i∈J₂,L₂ x i⊆base₂ i) (a₁ a₂)
    (ha₁ : ∀ i ∈ J₁, ∀ q ∈ base₁ i, ‖a₁ i q‖ ≤ 1)
    (ha₂ : ∀ i ∈ J₂, ∀ q ∈ base₂ i, ‖a₂ i q‖ ≤ 1)
    (labels : Finset (Ideal Eis)) (rows)
    (hchild : ∀ x ∈ source, (actualSecondChild p u v x).2.1 ∈ labels ∧
      (actualSecondChild p u v x).2.2 ∈ rows)
    (K) (ho : Jo ≤ 2*K) (hJ₁ : J₁.card ≤ K) (hJ₂ : J₂.card ≤ K)
    (phase : MarkedSecondSource ι Jo 0 → ℂ) (hphase : ∀ x ∈ source, ‖phase x‖ ≤ 1)
    (F G) :
    ‖∑ x ∈ source, actualSecondSignedWeight p hp hcop hg Ψ (m x) z x * phase x *
      (star (primeMark J₁ (L₁ x) a₁ (x.second.sourceCommon∪x.second.overlap)) *
        primeMark J₂ (L₂ x) a₂ (x.second.sourceCommon∪x.second.overlap)) *
      F (actualSecondChild p u v x) * star (G (actualSecondChild p u v x))‖ ≤
      Real.sqrt (∑ γ ∈ actualSecondTriples p u v (varyingAssignedSource
          source J₁ J₂ base₁ base₂ L₁ L₂),
        tripleDivisorWeight K γ * secondLabelEnergy K (labels.filter Squarefree) rows F γ) *
      Real.sqrt (∑ γ ∈ actualSecondTriples p u v (varyingAssignedSource
          source J₁ J₂ base₁ base₂ L₁ L₂),
        tripleDivisorWeight K γ * secondLabelEnergy K (labels.filter Squarefree) rows G γ) := by
  let S := source.filter (fun x => actualSecondSignedWeight p hp hcop hg Ψ (m x) z x ≠ 0)
  have hsub : S ⊆ source := Finset.filter_subset _ _
  rw [show ∑ x ∈ source, actualSecondSignedWeight p hp hcop hg Ψ (m x) z x * phase x * (star (primeMark J₁ (L₁ x) a₁ (x.second.sourceCommon∪x.second.overlap)) * primeMark J₂ (L₂ x) a₂ (x.second.sourceCommon∪x.second.overlap)) * F _ * star (G _) = ∑ x ∈ S, actualSecondSignedWeight p hp hcop hg Ψ (m x) z x * phase x * (star (primeMark J₁ (L₁ x) a₁ (x.second.sourceCommon∪x.second.overlap)) * primeMark J₂ (L₂ x) a₂ (x.second.sourceCommon∪x.second.overlap)) * F _ * star (G _) by
      symm
      apply Finset.sum_subset hsub
      grind]
  apply (actual_second_varying_lists_weighted_count p hp hpr hcop hinj u v S
        (hs.mono p hsub) J₁ J₂ base₁ base₂ L₁ L₂
        (fun x hx=>hL₁ x (hsub hx)) (fun x hx=>hL₂ x (hsub hx)) a₁ a₂ ha₁ ha₂ (labels.filter Squarefree) rows
        (by
          intro x hx
          have hx0 := hsub hx
          refine ⟨Finset.mem_filter.mpr ⟨(hchild x hx0).1,?_⟩,(hchild x hx0).2⟩
          have hE := (hs.second_divisor x hx0)
          let J : Ideal Eis := Ideal.span {(OAI.FirstPassCubeLabels.jLabel p x.cube.support
            (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)}
          let C := OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal p x.firstCommon
          let E := OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal p x.second.divisor
          let G := OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal p x.second.sourceCommon
          let V := OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal p x.second.overlap
          have hj : J ∣ OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal p x.cube.support := by
              apply span_dvd_of_element_dvd
              change ∏ i ∈ x.cube.support,p i^OAI.FirstPassCubeLabels.bit (OAI.FirstPassCubeLabels.retained (OAI.FirstPassCubeLabels.parity ((fun i => x.cube.leftExponent i + x.cube.rightExponent i) i)) (x.cube.leftBit i) (x.cube.rightBit i)) ∣ ∏ i ∈ x.cube.support,p i
              apply Finset.prod_dvd_prod_of_dvd
              intro i hi
              cases OAI.FirstPassCubeLabels.retained (OAI.FirstPassCubeLabels.parity ((fun i => x.cube.leftExponent i + x.cube.rightExponent i) i)) (x.cube.leftBit i) (x.cube.rightBit i) <;> simp [OAI.FirstPassCubeLabels.bit]
          have hdg : E ∣ G := OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal_dvd p _ _ hE
          have hcspan : Ideal.span {((∏ i ∈ x.firstCommon,p i)*OAI.FirstPassCubeLabels.jLabel p x.cube.support
              (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)} = C*J :=
            (Ideal.span_singleton_mul_span_singleton _ _).symm
          obtain ⟨hgmask,hvmask⟩ := secondSignedSourceWeight_nonzero_masks p hp hcop hg Ψ _ _ _ z x.second hE ((Finset.mem_filter.mp hx).2)
          rw [hcspan] at hgmask hvmask
          have heJC : IsCoprime E (J*C) := by
            simpa only [mul_comm] using hgmask.of_isCoprime_of_dvd_left hdg
          have hdiv : J*C*E ∣ G*(C*J) := by
            obtain ⟨r,hr⟩ := hdg
            refine ⟨r,?_⟩
            rw [hr]
            ring
          exact squarefree_mul_iff.mpr ⟨(hvmask.of_isCoprime_of_dvd_right hdiv).symm.isRelPrime,
            squarefree_mul_iff.mpr ⟨heJC.symm.isRelPrime,
              squarefree_mul_iff.mpr ⟨((show IsCoprime (OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal p x.cube.support) (OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal p x.firstCommon) by
                  simp only [OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal,FiniteGaussPhase.span_finset_prod]
                  apply IsCoprime.prod_left
                  intro i hi
                  apply IsCoprime.prod_right
                  intro j hj
                  exact hcop (fun he => Finset.disjoint_left.mp (hs.common_disjoint x hx0).symm hi (he.symm ▸ hj))).of_isCoprime_of_dvd_left hj).isRelPrime,(sourceIdeal_squarefree p hcop x.cube.support).squarefree_of_dvd hj,sourceIdeal_squarefree p hcop _⟩,(sourceIdeal_squarefree p hcop _).squarefree_of_dvd hdg⟩,sourceIdeal_squarefree p hcop _⟩)
        K ho hJ₁ hJ₂ (fun x => actualSecondSignedWeight p hp hcop hg Ψ (m x) z x*phase x)
        (by
          intro x hx
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (secondSignedSourceWeight_norm_le_one p hp hcop hg hinj hc Ψ hΨ _ _ _ z x.second)).trans
              (hphase x (hsub hx))) F G).trans
  have hsum (P : SecondChild → ℂ) :
      ∑ γ ∈ actualSecondTriples p u v (varyingAssignedSource S J₁ J₂ base₁ base₂ L₁ L₂),
        tripleDivisorWeight K γ * secondLabelEnergy K (labels.filter Squarefree) rows P γ ≤
      ∑ γ ∈ actualSecondTriples p u v (varyingAssignedSource source J₁ J₂ base₁ base₂ L₁ L₂),
        tripleDivisorWeight K γ * secondLabelEnergy K (labels.filter Squarefree) rows P γ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (actualSecondTriples_mono p u v (Finset.filter_subset_filter _ (by
              intro x hx
              obtain ⟨y,hy,q₁,hq₁,q₂,hq₂,he⟩ := (mem_assignedSecondSource S J₁ J₂ base₁ base₂ x).mp hx
              exact (mem_assignedSecondSource source J₁ J₂ base₁ base₂ x).mpr ⟨y,hsub hy,q₁,hq₁,q₂,hq₂,he⟩)))
    intro γ _ _
    exact mul_nonneg (tripleDivisorWeight_nonneg K γ) (by
        unfold secondLabelEnergy
        positivity)
  exact mul_le_mul (Real.sqrt_le_sqrt (hsum F)) (Real.sqrt_le_sqrt (hsum G))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
