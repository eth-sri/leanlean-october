module

public import OAI.NumberTheory.DirichletL.Reflection.SectorAggregation
public import OAI.NumberTheory.DirichletL.Reflection.TupleFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion

lemma maximal_coprime_iff_ne (P Q : EisIdeal) [P.IsMaximal] [Q.IsMaximal] :
    IsCoprime P Q ↔ P≠Q := by
  constructor
  · intro h he
    subst Q
    exact (show P.IsPrime from inferInstance).ne_top <| by simpa using h.sup_eq
  · exact Ideal.isCoprime_of_isMaximal

variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime Q₀ <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
local notation "E" => D.primeFiberEquiv R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
local notation "K" => rowResidualPart I (Ideal.span (Set.singleton m)*F)
local notation "hK" => rowResidualPart_admissible I (Ideal.span (Set.singleton m)*F) hbad
include hR hI hF hm hf hz hbad hcop hpow hmask

theorem original_slot_mask_iff (S : PrimeFamily σ) :
    (∀ P : FreePrimeIndex D.movingIdeal Q₀, ∀ t, S.ideal t≠P.val.val) ↔
    IsCoprime K (∏ t, S.ideal t) ∧
      ∀ b : FreeReflection.pool R (⟮m⟯*F) Q₀, ∀ t, S.ideal t≠b.val := by
  constructor
  · intro h
    constructor
    · rw [← PrimeFamily.residual_product K hK]
      apply IsCoprime.prod_left_iff.mpr
      intro a ha
      apply IsCoprime.prod_right_iff.mpr
      intro t ht
      apply Ideal.isCoprime_of_isMaximal
      have hh := h (E <| Sum.inl a) t
      exact hh.symm
    · intro b t
      have hh := h (E <| Sum.inr b) t
      exact hh
  · rintro ⟨hrow,hfixed⟩ P t
    obtain ⟨x,rfl⟩ := (E).surjective P
    cases x with
    | inl a =>
      rw [D.primeFiberEquiv_val R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask <| Sum.inl a]
      exact maximal_coprime_iff_ne _ _ |>.mp (hrow.of_isCoprime_of_dvd_left (PrimeFamily.residual_dvd K hK a) |>.of_isCoprime_of_dvd_right
        <| Finset.dvd_prod_of_mem S.ideal <| Finset.mem_univ t) |>.symm
    | inr b =>
      exact hfixed b t

end

section
open scoped Classical
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section
variable (L : σ→EisIdeals) (T : Finset σ)

def slotChoiceSplit :
    (∀ i, L i)≃(∀ i : T, L i.val)×(∀ i : {i // i∉T}, L i.val) :=
  Equiv.piEquivPiSubtypeProd (fun i => i∈T) fun i => L i

section
variable (a : ∀ i : T, L i.val) (b : ∀ i : {i // i∉T}, L i.val)

omit [Fintype σ] in
lemma slotChoiceSplit_active (i : T) :
    (slotChoiceSplit L T).symm (a,b) i.val=a i := by
  simp only [slotChoiceSplit,Equiv.piEquivPiSubtypeProd,Equiv.coe_fn_symm_mk,dite_eq_left i.property]

omit [Fintype σ] in
lemma slotChoiceSplit_inactive (i : {i // i∉T}) :
    (slotChoiceSplit L T).symm (a,b) i.val=b i := by
  simp only [slotChoiceSplit,Equiv.piEquivPiSubtypeProd,Equiv.coe_fn_symm_mk,dite_eq_right i.property]

end

lemma slot_choice_inactive_weight (p : ∀ i, L i) :
    (∏ i∈(Finset.univ:Finset σ)\T,(Ideal.absNorm (p i).val:ℂ)⁻¹)=
      ∏ i : {i // i∉T}, (Ideal.absNorm (slotChoiceSplit L T p |>.2 i).val:ℂ)⁻¹ := Finset.prod_subtype (Finset.univ\T) (fun i => by simp)
    fun i => (Ideal.absNorm (p i).val:ℂ)⁻¹

lemma slot_choice_coprime_split
    (a : ∀ i : T, L i.val) (b : ∀ i : {i // i∉T}, L i.val) (K : EisIdeal) :
    IsCoprime K (∏ i, (slotChoiceSplit L T |>.symm (a,b) i).val) ↔
      IsCoprime K (∏ i : T, (a i).val) ∧ IsCoprime K (∏ i : {i // i∉T}, (b i).val) := by
  simp only [IsCoprime.prod_right_iff,Finset.mem_univ,forall_const]
  constructor
  · intro h
    constructor
    · intro i
      simpa only [slotChoiceSplit_active] using h i.val
    · intro i
      simpa only [slotChoiceSplit_inactive] using h i.val
  · rintro ⟨ha,hb⟩ i
    by_cases hi : i∈T
    · rw [slotChoiceSplit_active L T a b ⟨i,hi⟩]
      apply ha
    · rw [slotChoiceSplit_inactive L T a b ⟨i,hi⟩]
      apply hb

end
open CanonicalQuadraticSieve

variable (L : σ→EisIdeals) (T : Finset σ)

lemma inactive_choices_mass :
    (∑ b : ∀ i : {i // i∉T}, L i.val,
      ‖∏ i : {i // i∉T}, (Ideal.absNorm (b i).val:ℂ)⁻¹‖)=
    ∏ i : {i // i∉T}, ∑ P∈L i.val, (Ideal.absNorm P:ℝ)⁻¹ := by
  simp only [norm_prod,norm_inv,Complex.norm_natCast]
  refine Fintype.prod_sum (fun (i : {i // i∉T}) (P : L i.val) => (Ideal.absNorm P.val:ℝ)⁻¹) |>.symm.trans ?_
  apply Finset.prod_congr rfl
  intro i hi
  exact Finset.sum_coe_sort (L i.val) fun P => (Ideal.absNorm P:ℝ)⁻¹

lemma inactive_choices_mass_bound (H : σ→ℝ) (hzero : ∀ i, ∀ P∈L i, P≠0)
    (hH : ∀ i, ∀ P∈L i, 𝒩 P≤H i) :
    (∑ b : ∀ i : {i // i∉T}, L i.val,
      ‖∏ i : {i // i∉T}, (Ideal.absNorm (b i).val:ℂ)⁻¹‖)≤
      ∏ i : {i // i∉T}, 256*(columnDyadicLength (H i.val)+1:ℝ) := by
  rw [inactive_choices_mass]
  apply Finset.prod_le_prod₀
  · intro i hi
    positivity
  · intro i hi
    simpa using finite_inverse_norm_sum (L i.val) (H i.val) (hzero i.val) <| hH i.val

end

section
open scoped Classical
variable {σ φ : Type*} [Fintype σ] [DecidableEq σ]

section
variable (L : σ→EisIdeals)

section
variable (T : Finset σ) (a : ∀ i : T,L i.val) (b : ∀ i : {i // i∉T},L i.val) (F : φ→EisIdeal)

omit [Fintype σ] in
lemma slot_choice_fixed_split :
    (∀ j i,(slotChoiceSplit L T |>.symm (a,b) i).val≠F j) ↔
      (∀ j,∀ i : T,(a i).val≠F j) ∧ (∀ j,∀ i : {i // i∉T},(b i).val≠F j) := by
  constructor
  · intro h
    constructor
    · intro j i
      simpa only [slotChoiceSplit_active] using h j i.val
    · intro j i
      simpa only [slotChoiceSplit_inactive] using h j i.val
  · rintro ⟨ha,hb⟩ j i
    by_cases hi : i∈T
    · rw [slotChoiceSplit_active L T a b ⟨i,hi⟩]
      apply ha
    · rw [slotChoiceSplit_inactive L T a b ⟨i,hi⟩]
      apply hb

lemma slot_choice_mask_split (K : EisIdeal) :
    (IsCoprime K (∏ i,((slotChoiceSplit L T).symm (a,b) i).val) ∧
      ∀ j i,((slotChoiceSplit L T).symm (a,b) i).val≠F j) ↔
    (IsCoprime K (∏ i : {i // i∉T},(b i).val) ∧ ∀ j,∀ i : {i // i∉T},(b i).val≠F j) ∧
      (IsCoprime K (∏ i : T,(a i).val) ∧ ∀ j,∀ i : T,(a i).val≠F j) := by
  rw [slot_choice_coprime_split,slot_choice_fixed_split]
  tauto

end

def supportedSlotChoices (F : φ→EisIdeal) (K : EisIdeal) :=
  {p : ∀ i,L i // IsCoprime K (∏ i,(p i).val) ∧ ∀ j i,(p i).val≠F j}

end

instance supportedSlotChoices_fintype (L : σ→EisIdeals) (F : φ→EisIdeal) (K : EisIdeal) :
    Fintype <| supportedSlotChoices L F K := inferInstanceAs (Fintype {_p : ∀ i,L i // _})

def supportedSlotSplit (L : σ→EisIdeals) (T : Finset σ) (F : φ→EisIdeal) (K : EisIdeal) :
    supportedSlotChoices L F K ≃
      supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K ×
        supportedSlotChoices (fun i : T => L i.val) F K where
  toFun p :=
    let q := slotChoiceSplit L T p.val
    have h := slot_choice_mask_split L T q.1 q.2 F K |>.mp <| by simpa only [q,Prod.mk.eta,Equiv.symm_apply_apply] using p.property
    (⟨q.2,h.1⟩,⟨q.1,h.2⟩)
  invFun q := ⟨slotChoiceSplit L T |>.symm (q.2.val,q.1.val),
    slot_choice_mask_split L T q.2.val q.1.val F K |>.mpr ⟨q.1.property,q.2.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    exact slotChoiceSplit L T |>.symm_apply_apply p.val
  right_inv q := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.snd <| slotChoiceSplit L T |>.apply_symm_apply (q.2.val,q.1.val)
    · exact congrArg Prod.fst <| slotChoiceSplit L T |>.apply_symm_apply (q.2.val,q.1.val)

end

section
open scoped Classical
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma PrimeFamily.eq_of_ideal_eq {ι : Type*} (P Q : PrimeFamily ι) (h : P.ideal=Q.ideal) : P=Q := by
  cases P
  cases Q
  cases h
  rfl

variable (L : σ→EisIdeals)

section
variable (hmax : ∀ i,∀ P∈L i,P.IsMaximal)
  (hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)

def slotChoiceFamily (p : ∀ i,L i) : PrimeFamily σ where
  ideal i := p i |>.val
  maximal i := hmax i _ (p i).property
  good i := hgood i _ (p i).property

omit [Fintype σ] in
lemma slotChoiceFamily_active
    (T : Finset σ) (a : ∀ i : T,L i.val) (b : ∀ i : {i // i∉T},L i.val) :
    (slotChoiceFamily L hmax hgood <| slotChoiceSplit L T |>.symm (a,b)).restrict T=
      slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) a := by
  apply PrimeFamily.eq_of_ideal_eq
  funext i
  exact congrArg Subtype.val <| slotChoiceSplit_active L T a b i

end

lemma slot_coefficient_split (T : Finset σ)
    (w : ∀ i,L i→ℂ) (a : ∀ i : T,L i.val) (b : ∀ i : {i // i∉T},L i.val) :
    (∏ i,w i (slotChoiceSplit L T |>.symm (a,b) i))=
      (∏ i : T,w i.val (a i))*(∏ i : {i // i∉T},w i.val (b i)) := by
  have he := Fintype.prod_subtype_mul_prod_subtype (·∈T)
    fun i => w i <| slotChoiceSplit L T |>.symm (a,b) i
  simp only [slotChoiceSplit_active,slotChoiceSplit_inactive] at he
  refine he.symm.trans ?_
  congr 1
  apply Finset.prod_congr <| by ext; simp
  simp

omit [DecidableEq σ] in
lemma slot_coefficient_norm (w : ∀ i,L i→ℂ)
    (hw : ∀ i P,‖w i P‖≤1) (p : ∀ i,L i) : ‖∏ i,w i (p i)‖≤1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hw i <| p i

end
open scoped Classical

lemma prime_dvd_cube_mul (P H A : EisIdeal) (hP : Prime P) :
    P∣H^3*A ↔ P∣H ∨ P∣A := by
  constructor
  · intro h
    rcases hP.dvd_mul.mp h with h|h
    · exact Or.inl <| hP.dvd_of_dvd_pow h
    · exact Or.inr h
  · rintro (h|h)
    · exact dvd_mul_of_dvd_left (dvd_pow h (by decide : (3:ℕ)≠0)) A
    · exact dvd_mul_of_dvd_right h _

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def cubeActiveSlots (H : EisIdeal) (S : PrimeFamily σ) : Finset σ :=
  Finset.univ.filter fun i => ¬S.ideal i∣H

omit [DecidableEq σ] in
lemma cube_shifted_mark (H A : EisIdeal) (S : PrimeFamily σ) :
    (∏ i,if S.ideal i∣H^3*A then (1:ℂ) else 0)=
      ∏ i∈cubeActiveSlots H S,if S.ideal i∣A then (1:ℂ) else 0 := by
  rw [cubeActiveSlots,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i hi
  rw [prime_dvd_cube_mul _ H A <| Ideal.prime_of_isPrime (NeZero.ne _) inferInstance]
  by_cases hh : S.ideal i∣H
  · simp [*]
  · simp [*]

end OAI.SevenEighths.InverseReflectedPhase
