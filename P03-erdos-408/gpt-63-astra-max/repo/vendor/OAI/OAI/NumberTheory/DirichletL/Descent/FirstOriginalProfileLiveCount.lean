module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileLiveSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstOriginalProfile
open scoped Classical SchwartzMap
open InverseMoment ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open InverseMomentFirstChildWindows InverseSecondSourceBlocks
variable {ι : Type*} [DecidableEq ι]
variable (p : ι→Eis) [MaximalSpans p]

abbrev JointKey := SourceIndex × ℕ × ℕ

def jointKey (x : OriginalIndex ι) (j : FirstCommonIndex ι) : JointKey :=
  (sourceIndex (originalNorms p) x,dyadIndex <| primeProductNorm p j.2.1,
    dyadIndex <| InverseFirstGlobalCaps.jNorm p x.1)

section
variable (S : Finset <| OriginalIndex ι) (pool : Finset ι)
  (term : OriginalIndex ι→FirstCommonIndex ι→ℂ)

def liveJointKeys : Finset JointKey :=
  (S×ˢfirstCommonIndices pool).filter (fun x=>term x.1 x.2≠0) |>.image
    fun x=>jointKey p x.1 x.2

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma sum_live_joint_cells :
    (∑x∈S,∑j∈firstCommonIndices pool,term x j)=
      ∑k∈liveJointKeys p S pool term,∑x∈S,∑j∈firstCommonIndices pool,
        if jointKey p x j=k then term x j else 0 := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz : term x j=0
  · simp [hz]
  · have hk : jointKey p x j∈liveJointKeys p S pool term :=
      Finset.mem_image.mpr ⟨(x,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hj⟩,hz⟩,rfl⟩
    simp [hk]

end

section
variable (hp : ∀i,p i≠0) (hcop : CoprimeSpans p)
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

lemma sourceSummand_zero_of_weight
    (β : EisIdeal→(ι→₀ℕ)→ℂ) (cutoff : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (Ψ : Eis→*ℂ) (m : Eis) (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ) (K : ℝ)
    (x : OriginalIndex ι) (j : FirstCommonIndex ι) (hx : firstOriginalWeight p β cutoff x.1 x.2=0) :
    sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K x j=0 := by
  simp [sourceSummand,weight,retainedCubeWeight,hx]

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals) (β : EisIdeal→(ι→₀ℕ)→ℂ)
  (cutoff : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ) (Ψ : Eis→*ℂ) (m : Eis)
  (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ) (K Y : ℝ)

lemma joint_cell_eq_refined (k : JointKey) :
    let S := firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y
    let term := sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K
    (∑x∈S,∑j∈firstCommonIndices pool,if jointKey p x j=k then term x j else 0)=
      ∑x∈refinedSource p pool Q labels β cutoff Y k.1 <| labelGate p k.2.2,
        ∑j∈firstCommonIndices pool,commonSelector p (fun _=>1) k.2.1 j.2.1*term x j := by
  intro S term
  simp only [refinedSource,sourceCell,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hw : firstOriginalWeight p β cutoff x.1 x.2=0
  · have ht : ∀j,term x j=0 := fun j=>sourceSummand_zero_of_weight p hp hcop hg β cutoff Ψ m mark W Φ K x j hw
    simp [ht,hw]
  · by_cases hs : sourceIndex (originalNorms p) x=k.1
    · by_cases hj : dyadIndex (InverseFirstGlobalCaps.jNorm p x.1)=k.2.2
      · simp [jointKey,hs,hj,labelGate,hw,Prod.ext_iff,commonSelector,ite_mul]
      · simp [jointKey,hs,hj,labelGate,Prod.ext_iff]
    · simp [jointKey,hs,Prod.ext_iff]

theorem original_retained_joint_partition (s : Fin 9→ℝ) (hs : ∀i,0<s i) :
    let S := firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y
    let term := sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K
    originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W Φ K Y cutoff s=
      ∑k∈liveJointKeys p S pool term,
        ∑x∈refinedSource p pool Q labels β cutoff Y k.1 <| labelGate p k.2.2,
          ∑j∈firstCommonIndices pool,commonSelector p (fun _=>1) k.2.1 j.2.1*term x j := by
  intro S term
  rw [original_retained_sum p hp hcop hg pool Q labels β Ψ m mark W Φ K Y cutoff s hs,
    sum_live_joint_cells p S pool term]
  apply Finset.sum_congr rfl
  intro k hk
  apply joint_cell_eq_refined

end

variable (S : Finset <| OriginalIndex ι) (pool : Finset ι)
  (term : OriginalIndex ι→FirstCommonIndex ι→ℂ)

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem liveJointKeys_card (B : ℕ)
    (hcap : ∀x∈S,∀j∈firstCommonIndices pool,term x j≠0→
      (∀i,sourceIndex (originalNorms p) x i≤B) ∧
      dyadIndex (primeProductNorm p j.2.1)≤B ∧
      dyadIndex (InverseFirstGlobalCaps.jNorm p x.1)≤B) :
    (liveJointKeys p S pool term).card≤(B+1)^8 := by
  let box := (Fintype.piFinset fun _ : Fin 6=>Finset.range <| B+1) ×ˢ
    (Finset.range (B+1) ×ˢ Finset.range (B+1))
  have hsub : liveJointKeys p S pool term⊆box := by
    intro k hk
    obtain ⟨⟨x,j⟩,hm,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,hj⟩ := Finset.mem_product.mp hm
    obtain ⟨h₁,h₂,h₃⟩ := hcap x hx j hj hn
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr
      fun i=>Finset.mem_range.mpr <| Nat.lt_succ_of_le <| h₁ i,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr <| Nat.lt_succ_of_le h₂,
        Finset.mem_range.mpr <| Nat.lt_succ_of_le h₃⟩⟩
  have hc : box.card=(B+1)^8 := by
    simp only [box,Finset.card_product,Fintype.card_piFinset,Finset.card_range,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  exact hc ▸ Finset.card_le_card hsub

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem liveJointKeys_card_of_norm_cap (R : ℝ)
    (hcap : ∀x∈S,∀j∈firstCommonIndices pool,term x j≠0→
      (∀i,0<originalNorms p x i ∧ originalNorms p x i≤R) ∧
      (0<primeProductNorm p j.2.1 ∧ primeProductNorm p j.2.1≤R) ∧
      0<InverseFirstGlobalCaps.jNorm p x.1 ∧ InverseFirstGlobalCaps.jNorm p x.1≤R) :
    (liveJointKeys p S pool term).card≤(dyadIndex R+1)^8 := by
  apply liveJointKeys_card
  intro x hx j hj hn
  obtain ⟨h₁,h₂,h₃⟩ := hcap x hx j hj hn
  have hm : ∀a : ℝ,0<a→a≤R→dyadIndex a≤dyadIndex R := fun a ha haR=>
    Nat.floor_mono <| Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ha haR
  exact ⟨fun i=>hm _ (h₁ i).1 (h₁ i).2,hm _ h₂.1 h₂.2,hm _ h₃.1 h₃.2⟩

end OAI.SevenEighths.InverseMomentFirstOriginalProfile
