module

public import OAI.NumberTheory.DirichletL.Reflection.LowDyads
public import OAI.NumberTheory.DirichletL.Reflection.LowPunctureLists

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseTerminalWidths InverseMoment
universe v
variable {Nlevel : Eis}

variable {γ : Type*} [Fintype γ] (a c₀ : γ→Eis) (mode : γ→Bool)
  [Fintype <| Eis⧸⟮Nlevel^2⟯] (lo hi : ℝ) (hlo : 0<lo) (W : ℝ→ℂ)
  (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
  (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c₀ i) <| mode i)
  (hc₀ : ∀ i,c₀ i≠0) (hNlevel : ∀ i,(9:Eis)*c₀ i∣Nlevel)
  (hbase : ∀ i,if mode i then ConcretePrimeRowBridge.goodLambda^2∣a i-1 else ConcretePrimeRowBridge.goodLambda^2∣c₀ i-1)
  (hac : ∀ i,IsCoprime (a i) <| c₀ i) (Q : EisIdeal) (hQ : Q≠0) (Ck η : ℝ) (hCk : 0<Ck)
  (hη : 0<η) (hη1 : η≤1)
include hlo hWs hW hNlevel hbase hac hQ hCk hη hη1

theorem low_original_choice_energy :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ g : γ,∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F Q₀ : EisIdeal)
      (_hJ : J≠0) (_hF : F≠0),
    ∀ (A : Finset <| FreeReflection.pool J Q Q₀)
      (Z d ell0 shift O₀ : ℝ),
      Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
      O₀=normWidth Z (rowPowerfulPart J) →
    ∀ (parents rows : EisIdeals),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Ck*Z^(5/6-2*d)) →
      rows⊆originalResidualRows parents J Q →
      (∀ P∈fixedBadPrimes,P∣Q) →
      let G := poolPrimeFamily J Q Q₀ |>.restrict A
      let jF := fun b : A => completedLocalExponent J F b.val.val
    ∀ (lists : σ→EisIdeals) (H : σ→ℝ)
      (_hdis : Pairwise fun i j => Disjoint (lists i) <| lists j)
      (hmax : ∀ i,∀ P∈lists i,P.IsMaximal)
      (hgood : ∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P)
      (_hprime : ∀ i,∀ P∈lists i,Prime P)
      (hrows : ∀ K∈rows,Admissible K),
      (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^ell0 →
      (∀ f,IsCoprime ⟮Nlevel⟯ <| G.ideal f) →
      (∀ f,ringChar (Eis⧸G.ideal f)≠2) →
      (∀ K∈rows,(∀ f,IsCoprime (G.ideal f) K) ∧ IsCoprime ⟮Nlevel⟯ K) →
      (∀ i,∀ P∈lists i,IsCoprime ⟮Nlevel⟯ P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
    ∃ D : ∀ K : rows,∀ p : supportedSlotChoices lists (poolPrimeFamily J Q Q₀).ideal K.val,
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val K.property)
        <| slotChoiceFamily lists hmax hgood p.val).generator Nlevel (a g) (c₀ g) <| mode g,
    ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ), (∀ i P,‖w i P‖≤1) →
      (∑ K : rows,‖∑ p : supportedSlotChoices lists (poolPrimeFamily J Q Q₀).ideal K.val,
        (∏ i,w i (p.val i))*mixedReflectedValue (D K p) (s g)
          (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_ne_zero (hc₀ g)
          (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_good
          (reflectedExponent jF) (slotIndices A (PrimeIndex K.val) σ)
          (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))‖^2)≤
        C*(1+‖θ‖)^degree*Z^(5/6-2*d+505*η-O₀/2) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_dyadic_geometry_uniform a c₀ mode lo hi hlo W hWs hW
    s hc₀ hNlevel hbase hac Q hQ Ck η hCk hη hη1
  obtain ⟨Cb,hCb,hbins⟩ := actual_dyad_count_budget 8 η (by norm_num) hη
  refine ⟨degree,Cb*C,max Z₀ <| max 2 Ck,mul_pos hCb hC,hZ₀.trans_le <| le_max_left _ _,?_⟩
  intro g σ _ _ J F Q₀ hJ hF A Z d ell0 shift O₀ hZ hd hd1 hell hellcap hshift hOeq parents rows hparents hsub hbad
  have hZbase := le_max_left _ _ |>.trans hZ
  have hCkZ := le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans hZ
  dsimp only
  intro lists H hdis hmax hgood hprime hrows hH hprod hGN hGchar hrowcop hLN hLchar
  let G := poolPrimeFamily J Q Q₀ |>.restrict A
  let FF := poolPrimeFamily J Q Q₀ |>.ideal
  let tuples := fixedSlotTupleSet lists FF
  let hm := originalTupleMax lists FF hmax
  let hg := originalTupleGood lists FF hgood
  have htuples := fun p hp => mem_fixedSlotTupleSet lists FF p |>.mp hp |>.1
  have hpair : ∀ p : tuples,Pairwise <| Function.onFun IsCoprime (G.sum <| memberTupleFamily tuples hm hg p).ideal := by
    intro p
    apply PrimeFamily.sum_pairwise G _ <| poolPrimeFamily J Q Q₀ |>.restrict_pairwise (poolPrimeFamily_pairwise J Q Q₀) A
    · intro i j hij
      apply Ideal.isCoprime_of_isMaximal
      intro heq
      change p.val i=p.val j at heq
      exact Finset.disjoint_left.mp (hdis hij) (htuples p.val p.property i)
        <| heq.symm ▸ htuples p.val p.property j
    · intro f i
      apply Ideal.isCoprime_of_isMaximal
      exact mem_fixedSlotTupleSet lists FF p.val |>.mp p.property |>.2 f.val i |>.symm
  have hPN : ∀ p : tuples,∀ b,IsCoprime ⟮Nlevel⟯ <| G.sum (memberTupleFamily tuples hm hg p) |>.ideal b := by
    intro p b
    cases b with
    | inl f => exact hGN f
    | inr i => exact hLN i _ <| htuples p.val p.property i
  have hPchar : ∀ p : tuples,∀ b,ringChar (Eis⧸(G.sum <| memberTupleFamily tuples hm hg p).ideal b)≠2 := by
    intro p b
    cases b with
    | inl f => exact hGchar f
    | inr i => exact hLchar i _ <| htuples p.val p.property i
  have hPnorm : ∀ p∈tuples,CubicSieve.Admissible (slotTupleProduct p) ∧ 𝒩 (slotTupleProduct p)≤Z^ell0 := by
    intro p hp
    refine ⟨slotTupleProduct_admissible lists hdis hprime ?_ p <| htuples p hp,?_⟩
    · intro i P hPi
      let := hmax i P hPi
      exact (primaryPrime_eq_primaryGenerator P).symm ▸ primaryPrime_ne_zero P (hgood i P hPi)
    · exact slotTupleProduct_norm_bound lists H (fun i P hPi => hprime i P hPi |>.ne_zero) hH p (htuples p hp) |>.2.trans hprod
  let Hrow := Ck*Z^(5/6-2*d)/(𝒩 (rowPowerfulPart J)*𝒩 (rowMaskPart J Q))
  let Hslot := Z^ell0
  obtain ⟨Dc,hDc⟩ := he g J F Q₀ hJ hF A Z d ell0 shift O₀
    hZbase hd hd1 hell hellcap hshift hOeq
    parents rows hparents hsub hbad tuples hm hg (fixedSlotTupleSet_product_injective lists FF hdis hprime)
    hrows hGN hGchar hrowcop hpair hPN hPchar hPnorm
  let D := fun (K : rows) (p : supportedSlotChoices lists FF K.val) =>
    memberChoiceControlled lists FF hmax hgood G K.val (hrows K.val K.property)
      (dyadicTupleControlled G rows hrows tuples hm hg Hrow Hslot Dc K) p
  refine ⟨D,?_⟩
  intro θ w hw
  have hsource (K : rows) :
      (∑ p : tuples,dyadicPhysicalTerm G rows hrows tuples hm hg Hrow Hslot Dc (s g) (hc₀ g)
        (completedLocalExponent J F ·.val.val) W θ (Z^(1+ell0+shift)) (fun _ => 1)
        (fixedTupleCoefficient lists w) K p)=
      ∑ p : supportedSlotChoices lists FF K.val,(∏ i,w i (p.val i))*mixedReflectedValue (D K p) (s g)
        (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_ne_zero (hc₀ g)
        (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_good
        (reflectedExponent (completedLocalExponent J F ·.val.val)) (slotIndices A (PrimeIndex K.val) σ)
        (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) := by
    simpa only [dyadicPhysicalTerm,D,one_mul] using member_source_eq_original_choices lists FF hmax hgood G K.val
      (hrows K.val K.property) (dyadicTupleControlled G rows hrows tuples hm hg Hrow Hslot Dc K)
      (s g) (hc₀ g) (completedLocalExponent J F ·.val.val)
      (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) 1 w
  have hb := hDc θ (fun _ => 1) (fixedTupleCoefficient lists w) (by simp) fun p hp => fixedTupleCoefficient_norm lists w hw p
  have hid : (∑ K : rows,‖∑ p : tuples,dyadicPhysicalTerm G rows hrows tuples hm hg Hrow Hslot Dc
      (s g) (hc₀ g) (completedLocalExponent J F ·.val.val) W θ (Z^(1+ell0+shift))
      (fun _ => 1) (fixedTupleCoefficient lists w) K p‖^2)=
      ∑ K : rows,‖∑ p : supportedSlotChoices lists FF K.val,(∏ i,w i (p.val i))*mixedReflectedValue (D K p) (s g)
        (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_ne_zero (hc₀ g)
        (G.reflected K.val (hrows K.val K.property) <| slotChoiceFamily lists hmax hgood p.val).generator_good
        (reflectedExponent (completedLocalExponent J F ·.val.val)) (slotIndices A (PrimeIndex K.val) σ)
        (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))‖^2 := by
    apply Finset.sum_congr rfl
    intro K hK
    exact congrArg (‖·‖^2) <| hsource K
  apply hid.symm.trans_le hb |>.trans
  have hz := lt_of_lt_of_le hZ₀ hZbase
  have hzpos := lt_trans zero_lt_one hz
  have hp := QuadraticMainBoundary.norm_one_le <| rowPowerfulPart_ne_zero J
  have hm' :=
    QuadraticMainBoundary.norm_one_le <| squarefreeMaskPart_ne_zero (rowSimplePart J) Q
  have hRpos : 0<Hrow := by dsimp [Hrow];positivity
  have hRcap : Hrow≤Z ^ᵣ 8 := by
    apply div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hp hm') |>.trans
    calc
      _ ≤ Z^(1+(5/6-2*d)) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_right hCkZ <| Real.rpow_nonneg hzpos.le _) <| by rw [Real.rpow_add hzpos,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith
  have hcount := hbins Z Hrow Hslot hz.le hRpos (Real.rpow_pos_of_pos hzpos _) hRcap <| Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith
  calc
    _ ≤ Cb*C*(1+‖θ‖)^degree*Z^(η+(5/6-2*d+504*η-O₀/2)) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hcount <| by positivity) <| by
      rw [Real.rpow_add hzpos];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith) <| by positivity

theorem low_original_inactive_energy :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ g : γ,∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F Q₀ : EisIdeal)
      (_hJ : J≠0) (_hF : F≠0),
    ∀ (A : Finset <| FreeReflection.pool J Q Q₀)
      (Z d ell0 shift O₀ : ℝ),
      Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
      O₀=normWidth Z (rowPowerfulPart J) →
    ∀ (parents rows : EisIdeals),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Ck*Z^(5/6-2*d)) →
      rows⊆originalResidualRows parents J Q →
      (∀ P∈fixedBadPrimes,P∣Q) →
      let G := poolPrimeFamily J Q Q₀ |>.restrict A
      let jF := fun b : A => completedLocalExponent J F b.val.val
    ∀ (lists : σ→EisIdeals) (H : σ→ℝ)
      (_hdis : Pairwise fun i j => Disjoint (lists i) <| lists j)
      (hmax : ∀ i,∀ P∈lists i,P.IsMaximal)
      (hgood : ∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P)
      (_hprime : ∀ i,∀ P∈lists i,Prime P)
      (hrows : ∀ K∈rows,Admissible K),
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^ell0 →
      (∀ f,IsCoprime ⟮Nlevel⟯ <| G.ideal f) →
      (∀ f,ringChar (Eis⧸G.ideal f)≠2) →
      (∀ K∈rows,(∀ f,IsCoprime (G.ideal f) K) ∧ IsCoprime ⟮Nlevel⟯ K) →
      (∀ i,∀ P∈lists i,IsCoprime ⟮Nlevel⟯ P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
    ∀ T : Finset σ,
    ∃ D : ∀ K : rows,
      ∀ _b : supportedSlotChoices (fun i : {i // i∉T} => lists i.val) (poolPrimeFamily J Q Q₀).ideal K.val,
      ∀ p : supportedSlotChoices (fun i : T => lists i.val) (poolPrimeFamily J Q Q₀).ideal K.val,
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val K.property)
        <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator
          Nlevel (a g) (c₀ g) <| mode g,
    ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ), (∀ i P,‖w i P‖≤1) →
      (∑ K : rows,‖∑ b : supportedSlotChoices (fun i : {i // i∉T} => lists i.val)
        (poolPrimeFamily J Q Q₀).ideal K.val,
        (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i))*
        ∑ p : supportedSlotChoices (fun i : T => lists i.val) (poolPrimeFamily J Q Q₀).ideal K.val,
          (∏ i : T,w i.val (p.val i))*mixedReflectedValue (D K b p) (s g)
          (G.reflected K.val (hrows K.val K.property)
            <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator_ne_zero (hc₀ g)
          (G.reflected K.val (hrows K.val K.property)
            <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator_good
          (reflectedExponent jF) (slotIndices A (PrimeIndex K.val) T)
          (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))‖^2)≤
        (∏ i : {i // i∉T},256*(columnDyadicLength (H i.val)+1:ℝ))^2*
          (C*(1+‖θ‖)^degree*Z^(5/6-2*d+505*η-O₀/2)) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_original_choice_energy a c₀ mode lo hi hlo W hWs hW
    s hc₀ hNlevel hbase hac Q hQ Ck η hCk hη hη1
  refine ⟨degree,C,Z₀,hC,hZ₀,?_⟩
  intro g σ _ _ J F Q₀ hJ hF A Z d ell0 shift O₀ hZ hd hd1 hell hellcap hshift hOeq parents rows hparents hsub hbad
  dsimp only
  intro lists H hdis hmax hgood hprime hrows hH1 hH hprod hGN hGchar hrowcop hLN hLchar T
  let G := poolPrimeFamily J Q Q₀ |>.restrict A
  let FF := poolPrimeFamily J Q Q₀ |>.ideal
  let rowsb := inactiveRowSet rows lists T FF
  have hbsub (b : ∀ i : {i // i∉T},lists i.val) : rowsb b⊆rows := fun K hK => inactiveRows_mem rows lists T FF b K |>.mp hK |>.1
  have hbr (b : ∀ i : {i // i∉T},lists i.val) : ∀ K∈rowsb b,Admissible K := fun K hK => hrows K <| hbsub b hK
  have hdisT : Pairwise fun i j : T => Disjoint (lists i.val) <| lists j.val := fun i j hij => hdis fun hv => hij <| Subtype.ext hv
  have hpT : (∏ i : T,H i.val)≤Z^ell0 := by
    rw [Finset.prod_coe_sort]
    apply le_trans _ hprod
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ T)
      (fun i _ => zero_le_one.trans <| hH1 i) fun i _ _ => hH1 i
  have hall := fun b : ∀ i : {i // i∉T},lists i.val =>
    he g J F Q₀ hJ hF A Z d ell0 shift O₀
      hZ hd hd1 hell hellcap hshift hOeq
      parents (rowsb b) hparents (hbsub b |>.trans hsub) hbad
      (fun i : T => lists i.val) (fun i : T => H i.val) hdisT
      (fun i => hmax i.val) (fun i => hgood i.val) (fun i => hprime i.val) (hbr b)
      (fun i => hH i.val) hpT hGN hGchar (fun K hK => hrowcop K <| hbsub b hK)
      (fun i => hLN i.val) fun i => hLchar i.val
  choose Db hDb using hall
  let D := fun (K : rows)
    (b : supportedSlotChoices (fun i : {i // i∉T} => lists i.val) FF K.val)
    (p : supportedSlotChoices (fun i : T => lists i.val) FF K.val) =>
      Db b.val ⟨K.val,inactiveRows_mem rows lists T FF b.val K.val |>.mpr ⟨K.property,b.property⟩⟩ p
  refine ⟨D,?_⟩
  intro θ w hw
  let f := fun (K : rows) (b : supportedSlotChoices (fun i : {i // i∉T} => lists i.val) FF K.val) =>
    ∑ p : supportedSlotChoices (fun i : T => lists i.val) FF K.val,
      (∏ i : T,w i.val (p.val i))*mixedReflectedValue (D K b p) (s g)
      (G.reflected K.val (hrows K.val K.property)
        <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator_ne_zero (hc₀ g)
      (G.reflected K.val (hrows K.val K.property)
        <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator_good
      (reflectedExponent fun b : A => completedLocalExponent J F b.val.val) (slotIndices A (PrimeIndex K.val) T)
      (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))
  have hzpos := lt_trans zero_lt_one <| lt_of_lt_of_le hZ₀ hZ
  apply supported_inactive_source_energy rows lists T FF H (fun i P hP => hprime i P hP |>.ne_zero)
    hH w hw f (C*(1+‖θ‖)^degree*Z^(5/6-2*d+505*η-O₀/2)) <| by positivity
  intro b
  exact hDb b θ (fun i : T => w i.val) fun i P => hw i.val P

theorem low_original_frozen_energy (rmax : ℕ) :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F Q₀ : EisIdeal)
      (_hJ : J≠0) (_hF : F≠0),
    ∀ (Z d ell0 shift O₀ : ℝ),
      Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
      O₀=normWidth Z (rowPowerfulPart J) → 𝒩 J≤Ck*Z^(5/6-2*d) →
    ∀ (parents rows : EisIdeals),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Ck*Z^(5/6-2*d)) →
      rows⊆originalResidualRows parents J Q →
      (∀ P∈fixedBadPrimes,P∣Q) →
    Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ)
      (_hdis : Pairwise fun i j => Disjoint (lists i) <| lists j)
      (hmax : ∀ i,∀ P∈lists i,P.IsMaximal)
      (hgood : ∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P)
      (_hprime : ∀ i,∀ P∈lists i,Prime P)
      (hrows : ∀ K∈rows,Admissible K),
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^ell0 →
      (∀ f,IsCoprime ⟮Nlevel⟯ <| poolPrimeFamily J Q Q₀ |>.ideal f) →
      (∀ f,ringChar (Eis⧸(poolPrimeFamily J Q Q₀).ideal f)≠2) →
      (∀ K∈rows,(∀ f,IsCoprime (poolPrimeFamily J Q Q₀ |>.ideal f) K) ∧ IsCoprime ⟮Nlevel⟯ K) →
      (∀ i,∀ P∈lists i,IsCoprime ⟮Nlevel⟯ P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
    ∃ D : ∀ g : γ,∀ A : Finset <| FreeReflection.pool J Q Q₀,∀ T : Finset σ,
      OriginalSplitCompletion (N:=Nlevel) (a:=a g) (c:=c₀ g) (mode:=mode g)
        (poolPrimeFamily J Q Q₀ |>.restrict A) (poolPrimeFamily J Q Q₀).ideal
        rows hrows lists hmax hgood T,
    ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ) (scalar : γ → rows → ℂ),
      (∀ i P,‖w i P‖≤1) → (∀ g K,‖scalar g K‖≤1) →
      (∑ K : rows,‖thetaDerivativeScalar⁻¹*∑ g : γ,scalar g K*
        ∑ A : Finset (FreeReflection.pool J Q Q₀),frozenInactiveWeight J F Q Q₀ A*
          ∑ T : Finset σ,originalInactivePhysical
            (poolPrimeFamily J Q Q₀ |>.restrict A) (poolPrimeFamily J Q Q₀).ideal
            rows hrows lists hmax hgood T (D g A T) (s g) (hc₀ g)
            (completedLocalExponent J F ·.val.val)
            (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) w K‖^2)≤
        C*(1+‖θ‖)^degree*Z^(5/6-2*d+506*η-O₀/2) := by
  obtain ⟨degree,C,Z₁,hC,hZ₁,he⟩ := low_original_inactive_energy a c₀ mode lo hi hlo W hWs hW
    s hc₀ hNlevel hbase hac Q hQ Ck η hCk hη hη1
  let ε := η/8
  obtain ⟨Cb,hCb,hcost⟩ := original_source_cost_budget (χ:=γ) rmax ε <| by dsimp [ε];positivity
  let Z₀ := max Z₁ <| max 2 <| max Ck 𝒩 Q
  refine ⟨degree,(‖thetaDerivativeScalar⁻¹‖^2+1)*Cb*C,Z₀,by positivity,hZ₁.trans_le <| le_max_left _ _,?_⟩
  intro σ _ _ J F Q₀ hJ hF Z d ell0 shift O₀ hZ hd hd1 hell hellcap hshift hOeq hJn
    parents rows hparents hsub hbad
    hcard lists H hdis hmax hgood hprime hrows hH1 hH hprod hGN hGchar hrowcop hLN hLchar
  have hz1 := le_max_left _ _ |>.trans hZ
  have hz := lt_of_lt_of_le hZ₁ hz1
  have hzp := lt_trans zero_lt_one hz
  let FF := poolPrimeFamily J Q Q₀ |>.ideal
  have hall := fun (g : γ) (A : Finset (FreeReflection.pool J Q Q₀)) (T : Finset σ) =>
    he g J F Q₀ hJ hF A Z d ell0 shift O₀
      hz1 hd hd1 hell hellcap hshift hOeq
      parents rows hparents hsub hbad lists H hdis hmax hgood hprime hrows hH1 hH hprod
      (fun f => hGN f.val) (fun f => hGchar f.val)
      (fun K hK => ⟨fun f => hrowcop K hK |>.1 f.val,hrowcop K hK |>.2⟩) hLN hLchar T
  choose D hD using hall
  refine ⟨D,?_⟩
  intro θ w scalar hw hscalar
  let energy := C*(1+‖θ‖)^degree*Z^(5/6-2*d+505*η-O₀/2)
  let harm := (∏ i,256*(columnDyadicLength (H i)+1:ℝ))^2
  let source := fun (g : γ) (A : Finset (FreeReflection.pool J Q Q₀)) (T : Finset σ) (K : rows) =>
    originalInactivePhysical (poolPrimeFamily J Q Q₀ |>.restrict A) FF rows hrows lists hmax hgood T
      (D g A T) (s g) (hc₀ g) (completedLocalExponent J F ·.val.val)
      (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) w K
  have hs (g : γ) (A : Finset <| FreeReflection.pool J Q Q₀) (T : Finset σ) :
      (∑ K : rows,‖source g A T K‖^2)≤harm*energy := by
    apply hD g A T θ w hw |>.trans
    apply mul_le_mul_of_nonneg_right _ <| by positivity
    apply pow_le_pow_left₀ <| by positivity
    exact subtype_product_le_full (·∉T) (fun i => 256*(columnDyadicLength (H i)+1:ℝ)) fun i => by linarith
  let Labels := γ×Finset (FreeReflection.pool J Q Q₀)×Finset σ
  let f := fun (b : Labels) (K : rows) => scalar b.1 K*frozenInactiveWeight J F Q Q₀ b.2.1*source b.1 b.2.1 b.2.2 K
  have hf (b : Labels) : (∑ K : rows,‖f b K‖^2)≤harm*energy := by
    apply bounded_row_multiplier_energy Finset.univ _ _ (fun K hK => ?_) |>.trans <| hs b.1 b.2.1 b.2.2
    rw [norm_mul]
    exact mul_le_mul (hscalar b.1 K) (frozenInactiveWeight_norm J F Q Q₀ b.2.1)
      (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul 1
  have hfam := weighted_finite_row_energy_uniform (Finset.univ : Finset Labels) (Finset.univ : Finset rows)
    (fun _ => (1:ℂ)) f (harm*energy) fun b _ => hf b
  simp only [one_mul,norm_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hfam
  have hid (K : rows) : (∑ b : Labels,f b K)=∑ g : γ,scalar g K*
      ∑ A : Finset (FreeReflection.pool J Q Q₀),frozenInactiveWeight J F Q Q₀ A*
        ∑ T : Finset σ,source g A T K := by
    simp only [Labels,f,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  have hsource : (∑ K : rows,‖thetaDerivativeScalar⁻¹*∑ g : γ,scalar g K*
      ∑ A : Finset (FreeReflection.pool J Q Q₀),frozenInactiveWeight J F Q Q₀ A*
        ∑ T : Finset σ,source g A T K‖^2)≤
      ‖thetaDerivativeScalar⁻¹‖^2*(Fintype.card Labels:ℝ)^2*harm*energy := by
    simp_rw [←hid]
    simp only [norm_mul,mul_pow,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hfam (sq_nonneg _) |>.trans_eq <| by ring
  apply hsource.trans
  have hQn := le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans hZ
  have hJcap : 𝒩 J≤Z ^ᵣ 2 := by
    apply hJn.trans
    calc
      _ ≤ Z^(1+(5/6-2*d)) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_right (le_max_left _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans hZ) <| Real.rpow_nonneg hzp.le _) <| by rw [Real.rpow_add hzp,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith
  have hpool : 𝒩 (J*Q)≤Z ^ᵣ 3 := by
    rw [map_mul,Nat.cast_mul]
    calc
      _ ≤ _ := mul_le_mul hJcap hQn (Nat.cast_nonneg _) <| Real.rpow_nonneg hzp.le _
      _ = _ := by norm_num;ring
  have hcst := hcost H hcard hH1 J Q Q₀ hJ hQ Z 3 2 η hz hpool (hprod.trans
    <| Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith) <| by dsimp [ε];linarith
  calc
    _ = ‖thetaDerivativeScalar⁻¹‖^2*((Fintype.card Labels:ℝ)^2*harm)*energy := by ring
    _ ≤ (‖thetaDerivativeScalar⁻¹‖^2+1)*(Cb*Z^η)*energy := by
      apply mul_le_mul_of_nonneg_right _ <| by positivity
      exact mul_le_mul (by linarith) hcst (by dsimp [harm];positivity) <| by positivity
    _ = (‖thetaDerivativeScalar⁻¹‖^2+1)*Cb*C*(1+‖θ‖)^degree*
        Z^(η+(5/6-2*d+505*η-O₀/2)) := by
      dsimp only [energy]
      rw [Real.rpow_add hzp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith) <| by positivity

end
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion
open InverseTerminalWidths InverseMoment
universe v

variable (Q : EisIdeal) (hQ : Q≠0) (F : EisIdeal) (hF : Squarefree F) (m : Eis) (hm : m≠0)
  (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
  (hperiod : Q*⟮(72:Eis)⟯∣⟮m⟯)
  (hbad : ∀ P∈fixedBadPrimes,P∣⟮m⟯*F) (lo hi : ℝ) (hlo : 0<lo) (W : ℝ→ℂ)
  (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W) (Ck η : ℝ) (hCk : 0<Ck)
  (hη : 0<η) (hη1 : η≤1) (rmax : ℕ)
include hQ hF hm hmLam hm2 hperiod hbad hlo hWs hW hCk hη hη1

theorem low_completed_fiber_energy :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J : EisIdeal) (_hJ : J≠0)
      (Z d ell0 shift : ℝ), Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
      𝒩 J≤Ck*Z^(5/6-2*d) →
    ∀ (parents : EisIdeals),(∀ I∈parents,I≠0 ∧ 𝒩 I≤Ck*Z^(5/6-2*d)) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,∀ P∈lists i,IsCoprime (Q*⟮(72:Eis)⟯) P) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^ell0 →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo Q Ψ →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ I∈representativeRowFiber parents J <| ⟮m⟯*F,
        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
          (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
          (Z^(1+ell0+shift)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2)≤
      C*(1+‖θ‖)^degree*Z^(5/6-2*d+506*η)*𝒩 (rowPowerfulPart J)^(-(1/2:ℝ)) := by
  let Q₀ := Q*⟮(72:Eis)⟯
  let c : Eis := (9:Eis)*ConcretePrimeRowBridge.idealGenerator Q*(72:Eis)
  have hc : c≠0 := mul_ne_zero (mul_ne_zero (by norm_num)
    <| ConcretePrimeRowBridge.idealGenerator_ne_zero Q hQ) <| by norm_num
  have hcQ : ⟮c⟯=⟮(9:Eis)⟯*Q₀ := by
    dsimp only [c,Q₀]
    rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
      ConcretePrimeRowBridge.span_idealGenerator]
    ring
  let : Finite <| Eis⧸⟮c⟯ := ConcreteTraceCRT.finite_quotient_span hc
  let : Fintype <| Eis⧸⟮c⟯ := Fintype.ofFinite _
  let : Finite <| Eis⧸⟮((9:Eis)*c)^2⟯ :=
    ConcreteTraceCRT.finite_quotient_span <| pow_ne_zero 2 <| mul_ne_zero (by norm_num) hc
  let : Fintype <| Eis⧸⟮((9:Eis)*c)^2⟯ := Fintype.ofFinite _
  let mask := ⟮m⟯*F
  have hmask0 : mask≠0 := mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm) hF.ne_zero
  let E := fixedFourierGeometry c hc
  have hEc : ∀ h,(E h).c0≠0 := fun h => E h |>.denominator_ne_zero
  have hEN : ∀ h,(9:Eis)*(E h).c0∣(9:Eis)*c := fun h => mul_dvd_mul_left (9:Eis) (E h).denominator_dvd
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_original_frozen_energy
    (fun h => E h |>.a0) (fun h => E h |>.c0) (fun h => E h |>.mode) lo hi hlo W hWs hW
    (fun h => E h |>.shape) hEc hEN (fun h => E h |>.primary) (fun h => E h |>.coprime)
    mask hmask0 Ck η hCk hη hη1 rmax
  refine ⟨degree,C,Z₀,hC,hZ₀,?_⟩
  intro σ _ _ J hJ Z d ell0 shift hZ hd hd1 hell hellcap hshift hJn
    parents hparents hcard lists H hdis hmax hgood hprime hodd hLP hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
  let rows := originalResidualRows parents J mask
  have hparents0 : ∀ I∈parents,I≠0 := fun I hI => hparents I hI |>.1
  let hrows : ∀ K∈rows,Admissible K := originalResidualAdmissible parents J F m hbad
  have hcop : ∀ K∈rows,IsCoprime Q₀ K := by
    intro K hK
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
    exact rowResidualPart_coprime_period I F Q₀ m hperiod
  have hGN : ∀ f,IsCoprime ⟮(9:Eis)*c⟯ <| poolPrimeFamily J mask Q₀ |>.ideal f :=
    poolPrimeFamily J mask Q₀ |>.level_coprime Q₀ c hcQ <| poolPrimeFamily_period J mask Q₀
  have hrowcop : ∀ K∈rows,(∀ f,IsCoprime (poolPrimeFamily J mask Q₀ |>.ideal f) K) ∧ IsCoprime ⟮(9:Eis)*c⟯ K := by
    intro K hK
    refine ⟨?_,residual_level_coprime K Q₀ (hrows K hK) c hcQ <| hcop K hK⟩
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨hIp,hpow,hmask'⟩ := Finset.mem_filter.mp hI
    exact poolPrimeFamily_fiber_row_coprime J I mask Q₀ hJ (hparents0 I hIp) hmask0 hpow.symm hmask'.symm
  have hLN : ∀ i,∀ P∈lists i,IsCoprime ⟮(9:Eis)*c⟯ P :=
    fun i P hP => maximal_prime_level_coprime P (hmax i P hP) (hgood i P hP) Q₀ c hcQ <| hLP i P hP
  have hz : 1<Z := lt_of_lt_of_le hZ₀ hZ
  have hzp : 0<Z := lt_trans zero_lt_one hz
  let O := normWidth Z <| rowPowerfulPart J
  have hO : 0≤O := normWidth_nonneg Z hz _ <| rowPowerfulPart_ne_zero J
  have hPowPos : 0<𝒩 (rowPowerfulPart J) := by
    have := QuadraticMainBoundary.norm_one_le <| rowPowerfulPart_ne_zero J
    linarith
  obtain ⟨D,hD⟩ := he (σ:=σ) J F Q₀ hJ hF.ne_zero Z d ell0 shift O
    hZ hd hd1 hell hellcap hshift rfl hJn parents rows hparents (Finset.Subset.refl _) hbad
    hcard lists H hdis hmax hgood hprime hrows hH1 hH hprod hGN (poolPrimeFamily_odd J mask Q₀)
    hrowcop hLN hodd
  let scalar := fun h (K : rows) => fixedThetaRowCoeff c hc
    (residualOriginalData parents J F hF m hm hparents0 u K |>.fixedFactor Ψ Q) h
  have hscalar : ∀ h K,‖scalar h K‖≤1 := fun h K =>
    residualOriginalData parents J F hF m hm hparents0 u K |>.fixedCoefficient_norm Ψ Q hΨnorm c hc h
  have henergy := hD θ w scalar hw hscalar
  have hTw : ContDiff ℝ ∞ <| CompletedHeight.normTwistedSource W θ :=
    CanonicalRowCompletion.normTwistedSource_contDiff W lo hi hlo hWs hW θ
  have hTs := CompletedHeight.normTwistedSource_support W θ |>.trans hWs
  have hTc : HasCompactSupport <| CompletedHeight.normTwistedSource W θ :=
    HasCompactSupport.intro isCompact_Icc fun x hx => by
      by_contra hn
      exact hx <| hTs hn
  have hid (K : rows) := original_completed_residual_source parents J F hJ hF m hm hparents0 u hbad
    Q hQ c hc hcQ E hcop lists hmax hgood hdis hodd hLP D Ψ hΨnorm hΨperiod hmLam hm2
    (CompletedHeight.normTwistedSource W θ) hTc lo hi hlo hTs hTw (Z^(1+ell0+shift)) (Real.rpow_pos_of_pos hzp _) w K
  have hre := original_fiber_energy_reindex parents J mask hparents0
    fun I => ∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
        <| u.val*ConcretePrimeRowBridge.idealGenerator I)
      (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))
      (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)
  rw [hre]
  have heq : (∑ K : rows,‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
        <| u.val*ConcretePrimeRowBridge.idealGenerator (reconstructFiberRow J mask K.val))
      (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))
      (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2)=
      ∑ K : rows,‖thetaDerivativeScalar⁻¹*∑ h,scalar h K*
        ∑ A : Finset (FreeReflection.pool J mask Q₀),frozenInactiveWeight J F mask Q₀ A*
          ∑ T : Finset σ,originalInactivePhysical (poolPrimeFamily J mask Q₀ |>.restrict A)
            (poolPrimeFamily J mask Q₀).ideal rows hrows lists hmax hgood T (D h A T) (E h).shape (E h).denominator_ne_zero
            (fun b : A => completedLocalExponent J F b.val.val)
            (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) w K‖^2 := by
    apply Finset.sum_congr rfl
    intro K hK
    exact congrArg (fun z : ℂ => ‖z‖^2) <| hid K
  have hbound := heq.trans_le henergy
  have hp : Z^O=𝒩 (rowPowerfulPart J) := Real.rpow_logb hzp (ne_of_gt hz) hPowPos
  have hR : C*(1+‖θ‖)^degree*Z^(5/6-2*d+506*η-O/2)=
      C*(1+‖θ‖)^degree*Z^(5/6-2*d+506*η)*𝒩 (rowPowerfulPart J)^(-(1/2:ℝ)) := by
    rw [show 5/6-2*d+506*η-O/2=5/6-2*d+506*η+O*(-(1/2:ℝ)) by ring,
      Real.rpow_add hzp,Real.rpow_mul hzp.le,hp]
    ring
  have hs := Finset.sum_coe_sort rows fun K : EisIdeal =>
    ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
        <| u.val*ConcretePrimeRowBridge.idealGenerator (reconstructFiberRow J mask K))
      (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))
      (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2
  exact hs.symm.trans_le <| hbound.trans_eq hR

theorem low_completed_rows_energy :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (Z d ell0 shift : ℝ), Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
    ∀ (parents : EisIdeals),(∀ I∈parents,I≠0 ∧ 𝒩 I≤Ck*Z^(5/6-2*d)) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,∀ P∈lists i,IsCoprime (Q*⟮(72:Eis)⟯) P) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^ell0 →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo Q Ψ →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ I∈parents,
        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
          (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
          (Z^(1+ell0+shift)) (∏ i,if (p i).val∣· then (1:ℂ) else 0)‖^2)≤
      C*(1+‖θ‖)^degree*Z^(5/6-2*d+507*η) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_completed_fiber_energy Q hQ F hF m hm hmLam hm2 hperiod hbad
    lo hi hlo W hWs hW Ck η hCk hη hη1 rmax
  obtain ⟨D,hD,ha⟩ := completed_representative_aggregation 2 η (by norm_num) hη
  let mask := ⟮m⟯*F
  let Z₁ := max Z₀ <| max 2 <| max Ck 𝒩 mask
  refine ⟨degree,D*C,Z₁,mul_pos hD hC,lt_of_lt_of_le hZ₀ <| le_max_left _ _,?_⟩
  intro σ _ _ Z d ell0 shift hZ hd hd1 hell hellcap hshift
    parents hparents hcard lists H hdis hmax hgood hprime hodd hLP hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
  have hZZ := le_max_left _ _ |>.trans hZ
  have hZ2 := le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hZ
  have hz : 0<Z := by linarith
  have hz1 : 1≤Z := by linarith
  have hCkZ := le_max_left _ _ |>.trans <| le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans hZ
  have hmaskn : 𝒩 mask≤Z ^ᵣ 2 := le_max_right _ _ |>.trans (le_max_right _ _ |>.trans <| le_max_right _ _ |>.trans hZ) |>.trans
    <| by simpa using Real.rpow_le_rpow_of_exponent_le hz1 <| show (1:ℝ)≤2 by norm_num
  have hparentn : ∀ I∈parents,I≠0 ∧ 𝒩 I≤Z ^ᵣ 2 := by
    intro I hI
    refine ⟨hparents I hI |>.1,hparents I hI |>.2.trans ?_⟩
    calc
      _ ≤ Z^(1+(5/6-2*d)) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_right hCkZ <| Real.rpow_nonneg hz.le _) <| by rw [Real.rpow_add hz,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz1 <| by linarith
  have hh := ha Z hZ2 parents mask hparentn
    (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm) hF.ne_zero) hmaskn
    (C*(1+‖θ‖)^degree*Z^(5/6-2*d+506*η))
    (fun I => ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
        <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
      (Z^(1+ell0+shift)) (∏ i,if (p i).val∣· then (1:ℂ) else 0)‖^2)
    (by positivity) fun J hJ => he (σ:=σ) J (hparents J hJ).1 Z d ell0 shift
      hZZ hd hd1 hell hellcap hshift (hparents J hJ).2
      parents hparents hcard lists H hdis hmax hgood hprime hodd hLP hH1 hH hprod
      Ψ hΨnorm hΨperiod u θ w hw
  apply hh.trans_eq
  trans D*C*(1+‖θ‖)^degree*(Z^η*Z^(5/6-2*d+506*η))
  · ring
  · rw [←Real.rpow_add hz]; congr 2; ring

theorem low_original_completed_energy :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (Z d ell0 shift : ℝ), Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
    ∀ (parents : EisIdeals),(∀ I∈parents,I≠0 ∧ 𝒩 I≤Ck*Z^(5/6-2*d)) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^ell0 →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo Q Ψ →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ I∈parents,
        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
          (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
          (Z^(1+ell0+shift)) (∏ i,if (p i).val∣· then (1:ℂ) else 0)‖^2)≤
      C*(1+‖θ‖)^degree*Z^(5/6-2*d+507*η) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_completed_rows_energy Q hQ F hF m hm hmLam hm2 hperiod hbad
    lo hi hlo W hWs hW Ck η hCk hη hη1 rmax
  refine ⟨degree,C,Z₀,hC,hZ₀,?_⟩
  intro σ _ _ Z d ell0 shift hZ hd hd1 hell hellcap hshift
    parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
  let S := actualPuncturePrimes lists m
  let lists' := punctureLists lists S
  have hsub (i : σ) : lists' i⊆lists i := Finset.filter_subset _ _
  let w' : ∀ i,lists' i→ℂ := fun i P => w i ⟨P.val,hsub i P.property⟩
  have hLP (i : σ) (P : EisIdeal) (hP : P∈lists' i) : IsCoprime (Q*⟮(72:Eis)⟯) P := by
    apply puncture_period_coprime _ m hperiod P <| hmax i P <| hsub i hP
    intro hmP
    exact Finset.mem_filter.mp hP |>.2 <| actualPuncturePrimes_mem lists m i P (hsub i hP) |>.mpr hmP
  have hh := he (σ:=σ) Z d ell0 shift hZ hd hd1 hell hellcap hshift
    parents hparents hcard lists' H
    (fun i j hij => hdis hij |>.mono (hsub i) <| hsub j)
    (fun i P hP => hmax i P <| hsub i hP) (fun i P hP => hgood i P <| hsub i hP)
    (fun i P hP => hprime i P <| hsub i hP) (fun i P hP => hodd i P <| hsub i hP)
    hLP hH1 (fun i P hP => hH i P <| hsub i hP) hprod
    Ψ hΨnorm hΨperiod u θ w' fun i P => hw i ⟨P.val,hsub i P.property⟩
  apply le_trans (le_of_eq ?_) hh
  apply Finset.sum_congr rfl
  intro I hI
  exact congrArg (‖·‖^2) <| original_completed_actual_puncture_lists lists hprime Ψ m
    (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)
    (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) w

end OAI.SevenEighths.InverseReflectedPhase
