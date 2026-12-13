module

public import OAI.NumberTheory.DirichletL.Reflection.SlotMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (H : EisIdeal)

section
variable (L : EisIdeals)

def cubeDivList : EisIdeals := L.filter fun P => P∣H
def cubeAwayList : EisIdeals := L.filter fun P => ¬P∣H

end

variable (L : σ→EisIdeals)

def cubeChoiceActive (p : ∀ i,L i) : Finset σ :=
  Finset.univ.filter fun i => ¬(p i).val∣H

abbrev CubeSlotChoices :=
  Σ T : Finset σ,(∀ i : {i // i∉T},cubeDivList H <| L i.val)×(∀ i : T,cubeAwayList H <| L i.val)

section
variable (x : CubeSlotChoices H L)

def cubeChoicesJoin : ∀ i,L i :=
  slotChoiceSplit L x.1 |>.symm
    (fun i => ⟨x.2.2 i |>.val,Finset.mem_filter.mp (x.2.2 i).property |>.1⟩,
     fun i => ⟨x.2.1 i |>.val,Finset.mem_filter.mp (x.2.1 i).property |>.1⟩)

lemma cubeChoicesJoin_label :
    cubeChoiceActive H L (cubeChoicesJoin H L x)=x.1 := by
  rcases x with ⟨T,b,a⟩
  ext i
  simp only [cubeChoiceActive,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hi : i∈T
  · have ha := Finset.mem_filter.mp (a ⟨i,hi⟩).property |>.2
    have he := slotChoiceSplit_active L T
      (fun j => ⟨a j |>.val,Finset.mem_filter.mp (a j).property |>.1⟩)
      (fun j => ⟨b j |>.val,Finset.mem_filter.mp (b j).property |>.1⟩) ⟨i,hi⟩
    dsimp only [cubeChoicesJoin]
    rw [he]
    exact iff_of_true ha hi
  · have hb := Finset.mem_filter.mp (b ⟨i,hi⟩).property |>.2
    have he := slotChoiceSplit_inactive L T
      (fun j => ⟨a j |>.val,Finset.mem_filter.mp (a j).property |>.1⟩)
      (fun j => ⟨b j |>.val,Finset.mem_filter.mp (b j).property |>.1⟩) ⟨i,hi⟩
    dsimp only [cubeChoicesJoin]
    rw [he]
    exact iff_of_false (not_not_intro hb) hi

end

lemma cubeChoicesJoin_injective :
    Function.Injective <| cubeChoicesJoin H L := by
  rintro ⟨T,b,a⟩ ⟨U,d,c⟩ he
  have ht := congrArg (cubeChoiceActive H L) he
  rw [cubeChoicesJoin_label,cubeChoicesJoin_label] at ht
  dsimp only at ht
  subst U
  apply congrArg fun q => (⟨T,q⟩ : CubeSlotChoices H L)
  have hx := congrArg (slotChoiceSplit L T) he
  simp only [cubeChoicesJoin,Equiv.apply_symm_apply] at hx
  apply Prod.ext
  · funext i
    apply Subtype.ext
    exact congrArg (fun q => q.2 i |>.val) hx
  · funext i
    apply Subtype.ext
    exact congrArg (fun q => q.1 i |>.val) hx

lemma cubeChoicesJoin_surjective :
    Function.Surjective <| cubeChoicesJoin H L := by
  intro p
  let T := cubeChoiceActive H L p
  let a : ∀ i : T,cubeAwayList H <| L i.val := fun i =>
    ⟨p i.val |>.val,Finset.mem_filter.mpr ⟨p i.val |>.property,Finset.mem_filter.mp i.property |>.2⟩⟩
  have hd (i : {i // i∉T}) : (p i.val).val∣H := by
    by_contra hi
    exact i.property <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  let b : ∀ i : {i // i∉T},cubeDivList H <| L i.val := fun i =>
    ⟨p i.val |>.val,Finset.mem_filter.mpr ⟨p i.val |>.property,hd i⟩⟩
  refine ⟨⟨T,b,a⟩,?_⟩
  apply slotChoiceSplit L T |>.injective
  simp only [cubeChoicesJoin,Equiv.apply_symm_apply]
  apply Prod.ext <;> funext i <;> apply Subtype.ext <;> rfl

def cubeSlotChoiceEquiv :
    CubeSlotChoices H L ≃ (∀ i,L i) :=
  Equiv.ofBijective (cubeChoicesJoin H L) ⟨cubeChoicesJoin_injective H L,cubeChoicesJoin_surjective H L⟩

end

section
open scoped Classical
open InverseMoment
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (H : EisIdeal) (L : σ→EisIdeals)
    (hmax : ∀ i,∀ P∈L i,P.IsMaximal)
    (hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)

section
variable (x : CubeSlotChoices H L)

include hmax hgood in
lemma cubeJoined_mark (A : EisIdeal) :
    (∏ i,if (cubeChoicesJoin H L x i).val∣H^3*A then (1:ℂ) else 0)=
      ∏ i : x.1,if (x.2.2 i).val∣A then (1:ℂ) else 0 := by
  have hs := cube_shifted_mark H A <| slotChoiceFamily L hmax hgood <| cubeChoicesJoin H L x
  have hl : cubeActiveSlots H (slotChoiceFamily L hmax hgood <| cubeChoicesJoin H L x)=x.1 :=
    cubeChoicesJoin_label H L x
  rw [hl] at hs
  apply hs.trans
  rw [←Finset.prod_coe_sort x.1]
  apply Finset.prod_congr rfl
  intro i hi
  have he := slotChoiceSplit_active L x.1
    (fun i => ⟨x.2.2 i |>.val,Finset.mem_filter.mp (x.2.2 i).property |>.1⟩)
    (fun i => ⟨x.2.1 i |>.val,Finset.mem_filter.mp (x.2.1 i).property |>.1⟩) i
  change (if (slotChoiceSplit L x.1 |>.symm _ i.val).val∣A then (1:ℂ) else 0)=_
  rw [he]

include hmax hgood in
lemma cubeJoined_completed (Ψ : Eis→*ℂ) (W : ℝ→ℂ) (X : ℝ) :
    markedCompletedT Ψ W X
      (fun A => ∏ i,if (cubeChoicesJoin H L x i).val∣H^3*A then (1:ℂ) else 0)=
    markedCompletedT Ψ W X
      (fun A => ∏ i : x.1,if (x.2.2 i).val∣A then (1:ℂ) else 0) := by
  congr 1
  funext A
  apply cubeJoined_mark <;> assumption

lemma cubeJoined_coefficient (w : ∀ i,L i→ℂ) :
    (∏ i,w i (cubeChoicesJoin H L x i))=
      (∏ i : {i // i∉x.1},w i.val ⟨x.2.1 i |>.val,Finset.mem_filter.mp (x.2.1 i).property |>.1⟩)*
      (∏ i : x.1,w i.val ⟨x.2.2 i |>.val,Finset.mem_filter.mp (x.2.2 i).property |>.1⟩) := slot_coefficient_split L x.1 w _ _ |>.trans <| mul_comm _ _

end

section
variable (w : ∀ i,L i→ℂ) (T : Finset σ)

def cubeAbsorbedCoefficient : ℂ :=
  ∑ b : ∀ i : {i // i∉T},cubeDivList H <| L i.val,
    ∏ i : {i // i∉T},w i.val ⟨b i |>.val,Finset.mem_filter.mp (b i).property |>.1⟩

lemma cubeAbsorbedCoefficient_product :
    cubeAbsorbedCoefficient H L w T=
      ∏ i : {i // i∉T},∑ P : cubeDivList H (L i.val),w i.val ⟨P.val,Finset.mem_filter.mp P.property |>.1⟩ :=
  Fintype.prod_sum (fun (i : {i // i∉T}) (P : cubeDivList H (L i.val)) =>
    w i.val ⟨P.val,Finset.mem_filter.mp P.property |>.1⟩) |>.symm

end
include hmax hgood

theorem original_cube_shifted_tuple_source (w : ∀ i,L i→ℂ)
    (Ψ : Eis→*ℂ) (W : ℝ→ℂ) (X : ℝ) :
    (∑ p : ∀ i,L i,(∏ i,w i (p i))*markedCompletedT Ψ W X
      (fun A => ∏ i,if (p i).val∣H^3*A then (1:ℂ) else 0))=
    ∑ T : Finset σ,cubeAbsorbedCoefficient H L w T*
      ∑ a : ∀ i : T,cubeAwayList H <| L i.val,
        (∏ i : T,w i.val ⟨a i |>.val,Finset.mem_filter.mp (a i).property |>.1⟩)*
          markedCompletedT Ψ W X (∏ i : T,if (a i).val∣· then (1:ℂ) else 0) := by
  rw [←cubeSlotChoiceEquiv H L |>.sum_comp]
  change (∑ x : CubeSlotChoices H L,(∏ i,w i (cubeChoicesJoin H L x i))*
    markedCompletedT Ψ W X (fun A => ∏ i,if (cubeChoicesJoin H L x i).val∣H^3*A then (1:ℂ) else 0))=_
  simp_rw [cubeJoined_completed H L hmax hgood,cubeJoined_coefficient]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Fintype.sum_prod_type]
  simp only [cubeAbsorbedCoefficient,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end

section
open scoped Classical
open IdealMobiusDivisorSum
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section
variable (H : EisIdeal) (hH : H≠0)
include hH

lemma cubeDivList_card (L : EisIdeals) :
    (cubeDivList H L).card≤(idealDivisors H).card := by
  apply Finset.card_le_card
  intro P hP
  exact mem_idealDivisors hH |>.mpr (Finset.mem_filter.mp hP).2

lemma cube_divisor_card_one :
    (1:ℝ)≤(idealDivisors H).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨1,mem_idealDivisors hH |>.mpr <| one_dvd H⟩

variable (L : σ→EisIdeals) (w : ∀ i,L i→ℂ) (hw : ∀ i P,‖w i P‖≤1)
include hw

lemma cubeAbsorbedCoefficient_norm (T : Finset σ) (rmax : ℕ)
    (hr : Fintype.card σ≤rmax) :
    ‖cubeAbsorbedCoefficient H L w T‖≤(idealDivisors H |>.card:ℝ)^rmax := by
  rw [cubeAbsorbedCoefficient_product,norm_prod]
  calc
    _ ≤ ∏ i : {i // i∉T},(idealDivisors H |>.card:ℝ) := by
      apply Finset.prod_le_prod₀ fun i _ => norm_nonneg _
      intro i hi
      calc
        _ ≤ ∑ P : cubeDivList H (L i.val),‖w i.val ⟨P.val,Finset.mem_filter.mp P.property |>.1⟩‖ := norm_sum_le _ _
        _ ≤ ∑ _P : cubeDivList H (L i.val),(1:ℝ) := Finset.sum_le_sum fun P _ => hw _ _
        _ = (cubeDivList H (L i.val) |>.card:ℝ) := by simp
        _ ≤ _ := Nat.cast_le.mpr <| cubeDivList_card H hH _
    _ = (idealDivisors H |>.card:ℝ)^Fintype.card {i // i∉T} := by simp
    _ ≤ _ := pow_le_pow_right₀ (cube_divisor_card_one H hH)
      <| Fintype.card_subtype_le _ |>.trans hr

lemma cubeAbsorbedCoefficient_mass (rmax : ℕ) (hr : Fintype.card σ≤rmax) :
    (∑ T : Finset σ,‖cubeAbsorbedCoefficient H L w T‖)≤
      (2:ℝ)^rmax*(idealDivisors H |>.card:ℝ)^rmax := le_trans
    (Finset.sum_le_sum fun T _ => cubeAbsorbedCoefficient_norm H hH L w hw T rmax hr)
    <| le_of_eq_of_le (by
      simp) <| mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) <| by positivity

end

theorem cubeAbsorbedCoefficient_small_power (rmax : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      (H : EisIdeal),H≠0 → ∀ (L : σ→EisIdeals) (w : ∀ i,L i→ℂ),
      (∀ i P,‖w i P‖≤1) → Fintype.card σ≤rmax →
      (∑ T : Finset σ,‖cubeAbsorbedCoefficient H L w T‖)^2≤C*𝒩 H^ε := by
  let δ := ε/(2*rmax+1)
  obtain ⟨D,hD,hd⟩ := IdealDivisorBound.ideal_divisor_small_power δ <| div_pos hε <| by positivity
  refine ⟨((2:ℝ)^rmax*D^rmax)^2,by positivity,?_⟩
  intro σ _ _ H hH L w hw hr
  have hn : (1:ℝ)≤Ideal.absNorm H := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => hH <| Ideal.absNorm_eq_zero_iff.mp h
  have hn0 := lt_of_lt_of_le zero_lt_one hn
  calc
    _ ≤ ((2:ℝ)^rmax*(idealDivisors H |>.card:ℝ)^rmax)^2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (cubeAbsorbedCoefficient_mass H hH L w hw rmax hr) 2
    _ ≤ ((2:ℝ)^rmax*(D*𝒩 H^δ)^rmax)^2 := by gcongr; exact hd H hH
    _ ≤ _ :=
      le_of_eq_of_le (by
      have he := Real.rpow_mul_natCast hn0.le (δ*(rmax:ℝ)) 2
      norm_num only [Nat.cast_ofNat] at he
      rw [he,Real.rpow_mul_natCast hn0.le δ rmax]
      ring) <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn <| by
      dsimp [δ]
      have hp : (0:ℝ)<2*rmax+1 := by positivity
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply div_le_iff₀ hp |>.mpr
      nlinarith) <| by positivity

end
open scoped Classical
open InverseMoment

theorem original_cube_shifted_tuple_energy (rmax : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {σ κ : Type*} [Fintype σ] [DecidableEq σ]
      (H : EisIdeal),H≠0 → ∀ (L : σ→EisIdeals)
      (_hmax : ∀ i,∀ P∈L i,P.IsMaximal)
      (_hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)
      (w : ∀ i,L i→ℂ), (∀ i P,‖w i P‖≤1) → Fintype.card σ≤rmax →
    ∀ (rows : Finset κ) (Ψ : κ→(Eis→*ℂ)) (W : ℝ→ℂ) (X E : ℝ),0≤E →
      (∀ T : Finset σ,
        (∑ k∈rows,‖∑ a : ∀ i : T,cubeAwayList H <| L i.val,
          (∏ i : T,w i.val ⟨a i |>.val,Finset.mem_filter.mp (a i).property |>.1⟩)*
            markedCompletedT (Ψ k) W X (∏ i : T,if (a i).val∣· then (1:ℂ) else 0)‖^2)≤E) →
      (∑ k∈rows,‖∑ p : ∀ i,L i,(∏ i,w i (p i))*markedCompletedT (Ψ k) W X
        (fun A => ∏ i,if (p i).val∣H^3*A then (1:ℂ) else 0)‖^2)≤
      C*𝒩 H^ε*E := by
  obtain ⟨C,hC,hb⟩ := cubeAbsorbedCoefficient_small_power rmax ε hε
  refine ⟨C,hC,?_⟩
  intro σ κ _ _ H hH L hmax hgood w hw hr rows Ψ W X E hE he
  simp_rw [original_cube_shifted_tuple_source H L hmax hgood w]
  apply (weighted_finite_row_energy_uniform Finset.univ rows (cubeAbsorbedCoefficient H L w)
    (fun T k => ∑ a : ∀ i : T,cubeAwayList H <| L i.val,
      (∏ i : T,w i.val ⟨a i |>.val,Finset.mem_filter.mp (a i).property |>.1⟩)*
        markedCompletedT (Ψ k) W X (∏ i : T,if (a i).val∣· then (1:ℂ) else 0)) E
    fun T _ => he T).trans
  exact mul_le_mul_of_nonneg_right (hb H hH L w hw hr) hE

end OAI.SevenEighths.InverseReflectedPhase
