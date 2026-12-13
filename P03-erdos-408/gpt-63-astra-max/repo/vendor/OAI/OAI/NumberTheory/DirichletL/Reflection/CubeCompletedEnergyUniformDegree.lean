module

public import OAI.NumberTheory.DirichletL.Reflection.CompletedCanonicalEnergy
public import OAI.NumberTheory.DirichletL.Reflection.CanonicalChoiceEnergyUniformDegree
public import OAI.NumberTheory.DirichletL.Reflection.LowPunctureLists
public import OAI.NumberTheory.DirichletL.Reflection.CubeSlotEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseTerminalWidths InverseMoment
universe v

section
variable (lo hi : ℝ) (hlo : 0<lo) (W : ℝ→ℂ) (hWs : Function.support W⊆Set.Icc lo hi)
  (hW : ContDiff ℝ ∞ W) (L cstar η : ℝ) (hL : 0≤L) (hcstar : 0<cstar) (hη : 0<η) (hη1 : η≤1)
  (hηc : η≤cstar/100000)
include hlo hWs hW hL hcstar hη hη1 hηc

theorem canonical_original_inactive_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ {Nlevel : Eis}, ∀
    {γ : Type*} [Fintype γ] (a c₀ : γ→Eis) (mode : γ→Bool)
    [Fintype <| Eis⧸⟮Nlevel^2⟯]
    (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c₀ i) <| mode i) (hc₀ : ∀ i,c₀ i≠0)
    (_hNlevel : ∀ i,(9:Eis)*c₀ i∣Nlevel)
    (_hbase : ∀ i,if mode i then ConcretePrimeRowBridge.goodLambda^2∣a i-1 else ConcretePrimeRowBridge.goodLambda^2∣c₀ i-1)
    (_hac : ∀ i,IsCoprime (a i) <| c₀ i)
    (B : EisIdeal) (_hB : B≠0),
    ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ g : γ,∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F R Q₀ : EisIdeal)
      (_hJ : J≠0) (_hF : F≠0) (_hR : R≠0),
    ∀ (A : Finset <| FreeReflection.pool J (B*F*R) Q₀)
      (Z N V M z₀ margin O₀ hhat d : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 F≤Z^V → 𝒩 R≤Z^L →
      0≤O₀ → O₀≤M → Z^O₀≤𝒩 (rowPowerfulPart J) →
      CanonicalMargins (N+V) M (normWidth Z R) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
    ∀ (parents rows : EisIdeals),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      rows⊆originalResidualRows parents J (B*F*R) →
      (∀ P∈fixedBadPrimes,P∣B*F*R) →
      let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
      let jF := fun b : A => completedLocalExponent J F b.val.val
    ∀ (lists : σ→EisIdeals) (H : σ→ℝ)
      (_hdis : Pairwise fun i j => Disjoint (lists i) <| lists j)
      (hmax : ∀ i,∀ P∈lists i,P.IsMaximal)
      (hgood : ∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P)
      (_hprime : ∀ i,∀ P∈lists i,Prime P)
      (hrows : ∀ K∈rows,Admissible K),
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
      (∀ f,IsCoprime ⟮Nlevel⟯ <| G.ideal f) →
      (∀ f,ringChar (Eis⧸G.ideal f)≠2) →
      (∀ K∈rows,(∀ f,IsCoprime (G.ideal f) K) ∧ IsCoprime ⟮Nlevel⟯ K) →
      (∀ i,∀ P∈lists i,IsCoprime ⟮Nlevel⟯ P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
    ∀ T : Finset σ,
    ∃ D : ∀ K : rows,
      ∀ _b : supportedSlotChoices (fun i : {i // i∉T} => lists i.val) (poolPrimeFamily J (B*F*R) Q₀).ideal K.val,
      ∀ p : supportedSlotChoices (fun i : T => lists i.val) (poolPrimeFamily J (B*F*R) Q₀).ideal K.val,
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val K.property)
        <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator
          Nlevel (a g) (c₀ g) <| mode g,
    ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ), (∀ i P,‖w i P‖≤1) →
      (∑ K : rows,‖∑ b : supportedSlotChoices (fun i : {i // i∉T} => lists i.val)
        (poolPrimeFamily J (B*F*R) Q₀).ideal K.val,
        (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i))*
        ∑ p : supportedSlotChoices (fun i : T => lists i.val) (poolPrimeFamily J (B*F*R) Q₀).ideal K.val,
          (∏ i : T,w i.val (p.val i))*mixedReflectedValue (D K b p) (s g)
          (G.reflected K.val (hrows K.val K.property)
            <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator_ne_zero (hc₀ g)
          (G.reflected K.val (hrows K.val K.property)
            <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator_good
          (reflectedExponent jF) (slotIndices A (PrimeIndex K.val) T)
          (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))‖^2)≤
        (∏ i : {i // i∉T},256*(columnDyadicLength (H i.val)+1:ℝ))^2*
          (C*(1+‖θ‖)^degree*Z^(N+V-cstar/8-O₀/2)) := by
  obtain ⟨degree,hu⟩ := canonical_original_choice_energy_uniform_degree lo hi hlo W hWs hW L cstar η hL hcstar hη hη1 hηc
  refine ⟨degree,?_⟩
  intro Nlevel γ _ a c₀ mode _ s hc₀ hNlevel hbase hac B hB
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu a c₀ mode s hc₀ hNlevel hbase hac B hB
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro g σ _ _ J F R Q₀ hJ hF hR A Z N V M z₀ margin O₀ hhat d hZ hN hM hMc hVc hzc hhc
    hFn hRn hO hOM hOn hinv hmargin hVd hhd hd parents rows hparents hsub hbad
  dsimp only
  intro lists H hdis hmax hgood hprime hrows hH1 hH hprod hGN hGchar hrowcop hLN hLchar T
  let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
  let FF := poolPrimeFamily J (B*F*R) Q₀ |>.ideal
  let rowsb := inactiveRowSet rows lists T FF
  have hbsub (b : ∀ i : {i // i∉T},lists i.val) : rowsb b⊆rows := fun K hK => inactiveRows_mem rows lists T FF b K |>.mp hK |>.1
  have hbr (b : ∀ i : {i // i∉T},lists i.val) : ∀ K∈rowsb b,Admissible K := fun K hK => hrows K <| hbsub b hK
  have hdisT : Pairwise fun i j : T => Disjoint (lists i.val) <| lists j.val := fun i j hij => hdis fun hv => hij <| Subtype.ext hv
  have hpT : (∏ i : T,H i.val)≤Z^z₀ := by
    rw [Finset.prod_coe_sort]
    apply le_trans _ hprod
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ T)
      (fun i _ => zero_le_one.trans <| hH1 i) fun i _ _ => hH1 i
  have hall := fun b : ∀ i : {i // i∉T},lists i.val =>
    he g J F R Q₀ hJ hF hR A Z N V M z₀ margin O₀ hhat d
      hZ hN hM hMc hVc hzc hhc hFn hRn hO hOM hOn hinv hmargin hVd hhd hd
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
      (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))
  have hzpos := lt_trans zero_lt_one <| lt_of_lt_of_le hZ₀ hZ
  apply supported_inactive_source_energy rows lists T FF H (fun i P hP => hprime i P hP |>.ne_zero)
    hH w hw f (C*(1+‖θ‖)^degree*Z^(N+V-cstar/8-O₀/2)) <| by positivity
  intro b
  exact hDb b θ (fun i : T => w i.val) fun i P => hw i.val P

theorem canonical_original_frozen_energy_uniform_degree (rmax : ℕ) :
    ∃ (degree : ℕ), ∀ {Nlevel : Eis}, ∀
    {γ : Type*} [Fintype γ] (a c₀ : γ→Eis) (mode : γ→Bool)
    [Fintype <| Eis⧸⟮Nlevel^2⟯]
    (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c₀ i) <| mode i) (hc₀ : ∀ i,c₀ i≠0)
    (_hNlevel : ∀ i,(9:Eis)*c₀ i∣Nlevel)
    (_hbase : ∀ i,if mode i then ConcretePrimeRowBridge.goodLambda^2∣a i-1 else ConcretePrimeRowBridge.goodLambda^2∣c₀ i-1)
    (_hac : ∀ i,IsCoprime (a i) <| c₀ i)
    (B : EisIdeal) (_hB : B≠0),
    ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F R Q₀ : EisIdeal)
      (_hJ : J≠0) (_hF : F≠0) (_hR : R≠0),
    ∀ (Z N V M z₀ margin O₀ hhat d : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 J≤Z^M → 𝒩 F≤Z^V → 𝒩 R≤Z^L →
      0≤O₀ → O₀≤M → Z^O₀≤𝒩 (rowPowerfulPart J) →
      CanonicalMargins (N+V) M (normWidth Z R) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
    ∀ (parents rows : EisIdeals),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      rows⊆originalResidualRows parents J (B*F*R) →
      (∀ P∈fixedBadPrimes,P∣B*F*R) →
    Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ)
      (_hdis : Pairwise fun i j => Disjoint (lists i) <| lists j)
      (hmax : ∀ i,∀ P∈lists i,P.IsMaximal)
      (hgood : ∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P)
      (_hprime : ∀ i,∀ P∈lists i,Prime P)
      (hrows : ∀ K∈rows,Admissible K),
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
      (∀ f,IsCoprime ⟮Nlevel⟯ <| poolPrimeFamily J (B*F*R) Q₀ |>.ideal f) →
      (∀ f,ringChar (Eis⧸(poolPrimeFamily J (B*F*R) Q₀).ideal f)≠2) →
      (∀ K∈rows,(∀ f,IsCoprime (poolPrimeFamily J (B*F*R) Q₀ |>.ideal f) K) ∧ IsCoprime ⟮Nlevel⟯ K) →
      (∀ i,∀ P∈lists i,IsCoprime ⟮Nlevel⟯ P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
    ∃ D : ∀ g : γ,∀ A : Finset <| FreeReflection.pool J (B*F*R) Q₀,∀ T : Finset σ,
      OriginalSplitCompletion (N:=Nlevel) (a:=a g) (c:=c₀ g) (mode:=mode g)
        (poolPrimeFamily J (B*F*R) Q₀ |>.restrict A) (poolPrimeFamily J (B*F*R) Q₀).ideal
        rows hrows lists hmax hgood T,
    ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ) (scalar : γ → rows → ℂ),
      (∀ i P,‖w i P‖≤1) → (∀ g K,‖scalar g K‖≤1) →
      (∑ K : rows,‖thetaDerivativeScalar⁻¹*∑ g : γ,scalar g K*
        ∑ A : Finset (FreeReflection.pool J (B*F*R) Q₀),frozenInactiveWeight J F (B*F*R) Q₀ A*
          ∑ T : Finset σ,originalInactivePhysical
            (poolPrimeFamily J (B*F*R) Q₀ |>.restrict A) (poolPrimeFamily J (B*F*R) Q₀).ideal
            rows hrows lists hmax hgood T (D g A T) (s g) (hc₀ g)
            (completedLocalExponent J F ·.val.val)
            (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) w K‖^2)≤
        C*(1+‖θ‖)^degree*Z^(N+V-cstar/16-O₀/2) := by
  obtain ⟨degree,hu⟩ := canonical_original_inactive_energy_uniform_degree lo hi hlo W hWs hW L cstar η hL hcstar hη hη1 hηc
  refine ⟨degree,?_⟩
  intro Nlevel γ _ a c₀ mode _ s hc₀ hNlevel hbase hac B hB
  obtain ⟨C,Z₁,hC,hZ₁,he⟩ := hu a c₀ mode s hc₀ hNlevel hbase hac B hB
  let ε := cstar/(32*(4*L+2))
  have hε : 0<ε := div_pos hcstar <| by positivity
  obtain ⟨Cb,hCb,hcost⟩ := original_source_cost_budget (χ:=γ) rmax ε hε
  let Z₀ := max Z₁ 𝒩 B
  refine ⟨(‖thetaDerivativeScalar⁻¹‖^2+1)*Cb*C,Z₀,by positivity,hZ₁.trans_le <| le_max_left _ _,?_⟩
  intro σ _ _ J F R Q₀ hJ hF hR Z N V M z₀ margin O₀ hhat d hZ hN hM hMc hVc hzc hhc
    hJn hFn hRn hO hOM hOn hinv hmargin hVd hhd hd parents rows hparents hsub hbad
    hcard lists H hdis hmax hgood hprime hrows hH1 hH hprod hGN hGchar hrowcop hLN hLchar
  have hz1 := le_max_left _ _ |>.trans hZ
  have hz := lt_of_lt_of_le hZ₁ hz1
  have hzp := lt_trans zero_lt_one hz
  let FF := poolPrimeFamily J (B*F*R) Q₀ |>.ideal
  have hall := fun (g : γ) (A : Finset (FreeReflection.pool J (B*F*R) Q₀)) (T : Finset σ) =>
    he g J F R Q₀ hJ hF hR A Z N V M z₀ margin O₀ hhat d
      hz1 hN hM hMc hVc hzc hhc hFn hRn hO hOM hOn hinv hmargin hVd hhd hd
      parents rows hparents hsub hbad lists H hdis hmax hgood hprime hrows hH1 hH hprod
      (fun f => hGN f.val) (fun f => hGchar f.val)
      (fun K hK => ⟨fun f => hrowcop K hK |>.1 f.val,hrowcop K hK |>.2⟩) hLN hLchar T
  choose D hD using hall
  refine ⟨D,?_⟩
  intro θ w scalar hw hscalar
  let energy := C*(1+‖θ‖)^degree*Z^(N+V-cstar/8-O₀/2)
  let harm := (∏ i,256*(columnDyadicLength (H i)+1:ℝ))^2
  let source := fun (g : γ) (A : Finset (FreeReflection.pool J (B*F*R) Q₀)) (T : Finset σ) (K : rows) =>
    originalInactivePhysical (poolPrimeFamily J (B*F*R) Q₀ |>.restrict A) FF rows hrows lists hmax hgood T
      (D g A T) (s g) (hc₀ g) (completedLocalExponent J F ·.val.val)
      (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) w K
  have hs (g : γ) (A : Finset <| FreeReflection.pool J (B*F*R) Q₀) (T : Finset σ) :
      (∑ K : rows,‖source g A T K‖^2)≤harm*energy := by
    apply hD g A T θ w hw |>.trans
    apply mul_le_mul_of_nonneg_right _ <| by positivity
    apply pow_le_pow_left₀ <| by positivity
    exact subtype_product_le_full (·∉T) (fun i => 256*(columnDyadicLength (H i)+1:ℝ)) fun i => by linarith
  let Labels := γ×Finset (FreeReflection.pool J (B*F*R) Q₀)×Finset σ
  let f := fun (b : Labels) (K : rows) => scalar b.1 K*frozenInactiveWeight J F (B*F*R) Q₀ b.2.1*source b.1 b.2.1 b.2.2 K
  have hf (b : Labels) : (∑ K : rows,‖f b K‖^2)≤harm*energy := by
    apply bounded_row_multiplier_energy Finset.univ _ _ (fun K hK => ?_) |>.trans <| hs b.1 b.2.1 b.2.2
    rw [norm_mul]
    exact mul_le_mul (hscalar b.1 K) (frozenInactiveWeight_norm J F (B*F*R) Q₀ b.2.1)
      (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul 1
  have hfam := weighted_finite_row_energy_uniform (Finset.univ : Finset Labels) (Finset.univ : Finset rows)
    (fun _ => (1:ℂ)) f (harm*energy) fun b _ => hf b
  simp only [one_mul,norm_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hfam
  have hid (K : rows) : (∑ b : Labels,f b K)=∑ g : γ,scalar g K*
      ∑ A : Finset (FreeReflection.pool J (B*F*R) Q₀),frozenInactiveWeight J F (B*F*R) Q₀ A*
        ∑ T : Finset σ,source g A T K := by
    simp only [Labels,f,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  have hsource : (∑ K : rows,‖thetaDerivativeScalar⁻¹*∑ g : γ,scalar g K*
      ∑ A : Finset (FreeReflection.pool J (B*F*R) Q₀),frozenInactiveWeight J F (B*F*R) Q₀ A*
        ∑ T : Finset σ,source g A T K‖^2)≤
      ‖thetaDerivativeScalar⁻¹‖^2*(Fintype.card Labels:ℝ)^2*harm*energy := by
    simp_rw [←hid]
    simp only [norm_mul,mul_pow,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hfam (sq_nonneg _) |>.trans_eq <| by ring
  apply hsource.trans
  have hmaskn := canonical_mask_norm_cap B F R Z V L L hz.le (le_max_right _ _ |>.trans hZ) hFn hRn hVc <| le_refl _
  have hpool : 𝒩 (J*(B*F*R))≤Z^(3*L+1) := by
    rw [map_mul,Nat.cast_mul]
    exact le_of_le_of_eq (mul_le_mul (hJn.trans <| Real.rpow_le_rpow_of_exponent_le hz.le hMc) hmaskn (Nat.cast_nonneg _) <| Real.rpow_nonneg hzp.le _) <| by rw [←Real.rpow_add hzp];congr 1;ring
  have hcst := hcost H hcard hH1 J (B*F*R) Q₀ hJ (mul_ne_zero (mul_ne_zero hB hF) hR)
    Z (3*L+1) L (cstar/32) hz hpool
    (hprod.trans <| Real.rpow_le_rpow_of_exponent_le hz.le hzc) <| by
      have heq : ε*(4*L+2)=cstar/32 := by dsimp [ε];field_simp
      have hh := mul_le_mul_of_nonneg_left (show 3*L+1+L≤4*L+2 by linarith) hε.le
      rwa [heq] at hh
  calc
    _ = ‖thetaDerivativeScalar⁻¹‖^2*((Fintype.card Labels:ℝ)^2*harm)*energy := by ring
    _ ≤ (‖thetaDerivativeScalar⁻¹‖^2+1)*(Cb*Z^(cstar/32))*energy := by
      apply mul_le_mul_of_nonneg_right _ <| by positivity
      exact mul_le_mul (by linarith) hcst (by dsimp [harm];positivity) <| by positivity
    _ = (‖thetaDerivativeScalar⁻¹‖^2+1)*Cb*C*(1+‖θ‖)^degree*
        Z^(cstar/32+(N+V-cstar/8-O₀/2)) := by
      dsimp only [energy]
      rw [Real.rpow_add hzp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz.le <| by linarith) <| by positivity

end
open CanonicalRowCompletion

variable (lo hi : ℝ) (hlo : 0<lo) (W : ℝ→ℂ) (hWs : Function.support W⊆Set.Icc lo hi)
  (hW : ContDiff ℝ ∞ W) (L cstar η : ℝ) (hL : 0≤L) (hcstar : 0<cstar) (hη : 0<η) (hη1 : η≤1)
  (hηc : η≤cstar/100000) (rmax : ℕ)
include hlo hWs hW hL hcstar hη hη1 hηc

theorem canonical_completed_fiber_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F : EisIdeal) (_hJ : J≠0) (_hF : Squarefree F)
      (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hhat d : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 J≤Z^M → 𝒩 F≤Z^V → 𝒩 ⟮m⟯≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z ⟮m⟯) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
    ∀ (parents : EisIdeals),(∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,∀ P∈lists i,P∉reflectionExcludedPrimes q) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ I∈representativeRowFiber parents J <| ActualFiber.maskIdeal q m F,
        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
          (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
          (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2)≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/16)*𝒩 (rowPowerfulPart J)^(-(1/2:ℝ)) := by
  obtain ⟨degree,hu⟩ := canonical_original_frozen_energy_uniform_degree lo hi hlo W hWs hW
    L cstar η hL hcstar hη hη1 hηc rmax
  refine ⟨degree,?_⟩
  intro q hq
  let Q := CanonicalCoefficientClass.fixedBaseConductor q
  have hQ : Q≠0 := CanonicalCoefficientClass.fixedBaseConductor_ne_zero q hq
  let c := reflectionConductor q
  have hc : c≠0 := reflectionConductor_ne_zero q hq
  let : Finite <| Eis⧸⟮c⟯ := ConcreteTraceCRT.finite_quotient_span hc
  let : Fintype <| Eis⧸⟮c⟯ := Fintype.ofFinite _
  let : Finite <| Eis⧸⟮((9:Eis)*c)^2⟯ :=
    ConcreteTraceCRT.finite_quotient_span <| pow_ne_zero 2 <| mul_ne_zero (by norm_num) hc
  let : Fintype <| Eis⧸⟮((9:Eis)*c)^2⟯ := Fintype.ofFinite _
  let b := excludedGenerator <| reflectionExcludedPrimes q
  let B : EisIdeal := ⟮b⟯
  have hb : b≠0 := reflectionExcludedGenerator_ne_zero q
  have hB : B≠0 := Ideal.span_singleton_eq_bot.not.mpr hb
  let E := fixedFourierGeometry c hc
  have hEc : ∀ h,(E h).c0≠0 := fun h => E h |>.denominator_ne_zero
  have hEN : ∀ h,(9:Eis)*(E h).c0∣(9:Eis)*c := fun h => mul_dvd_mul_left (9:Eis) (E h).denominator_dvd
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu
    (fun h => E h |>.a0) (fun h => E h |>.c0) (fun h => E h |>.mode)
    (fun h => E h |>.shape) hEc hEN (fun h => E h |>.primary) (fun h => E h |>.coprime) B hB
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro σ _ _ J F hJ hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
    hJn hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hexcluded
    hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
  let mfull := ActualFiber.maskElement q m
  have hmfull : mfull≠0 := ActualFiber.maskElement_ne_zero q m hm
  let mask := ⟮mfull⟯*F
  let Q₀ := Q*⟮(72:Eis)⟯
  have hmask : mask=B*F*⟮m⟯ := by
    dsimp only [mask,mfull,ActualFiber.maskElement,B,b]
    rw [←Ideal.span_singleton_mul_span_singleton]
    ring
  have hmask0 : mask≠0 := mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hmfull) hF.ne_zero
  have hbad : ∀ P∈fixedBadPrimes,P∣mask := ActualFiber.mask_bad q m F
  let rows := originalResidualRows parents J mask
  have hparents0 : ∀ I∈parents,I≠0 := fun I hI => hparents I hI |>.1
  let hrows : ∀ K∈rows,Admissible K := originalResidualAdmissible parents J F mfull hbad
  have hcop : ∀ K∈rows,IsCoprime Q₀ K := by
    intro K hK
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
    exact residual_coprime_free_base q hq m F I
  have hcQ : ⟮c⟯=⟮(9:Eis)⟯*Q₀ := reflectionConductor_ideal q
  have hGN : ∀ f,IsCoprime ⟮(9:Eis)*c⟯ <| poolPrimeFamily J mask Q₀ |>.ideal f :=
    poolPrimeFamily J mask Q₀ |>.level_coprime Q₀ c hcQ <| poolPrimeFamily_period J mask Q₀
  have hrowcop : ∀ K∈rows,(∀ f,IsCoprime (poolPrimeFamily J mask Q₀ |>.ideal f) K) ∧ IsCoprime ⟮(9:Eis)*c⟯ K := by
    intro K hK
    refine ⟨?_,residual_level_coprime K Q₀ (hrows K hK) c hcQ <| hcop K hK⟩
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨hIp,hpow,hmask'⟩ := Finset.mem_filter.mp hI
    exact poolPrimeFamily_fiber_row_coprime J I mask Q₀ hJ (hparents0 I hIp) hmask0 hpow.symm hmask'.symm
  have hLP : ∀ i,∀ P∈lists i,IsCoprime Q₀ P := by
    intro i P hP
    let : P.IsMaximal := hmax i P hP
    have hh := reflectionConductor_coprime_of_not_excluded q hq P <| hexcluded i P hP
    rw [reflectionConductor_ideal] at hh
    exact hh.of_isCoprime_of_dvd_left <| dvd_mul_left _ ⟮(9:Eis)⟯
  have hLN : ∀ i,∀ P∈lists i,IsCoprime ⟮(9:Eis)*c⟯ P :=
    fun i P hP => maximal_prime_level_coprime P (hmax i P hP) (hgood i P hP) Q₀ c hcQ <| hLP i P hP
  have hz : 1<Z := lt_of_lt_of_le hZ₀ hZ
  have hzp : 0<Z := lt_trans zero_lt_one hz
  let O := normWidth Z <| rowPowerfulPart J
  have hO : 0≤O := normWidth_nonneg Z hz _ <| rowPowerfulPart_ne_zero J
  have hPowPos : 0<𝒩 (rowPowerfulPart J) := by
    have := QuadraticMainBoundary.norm_one_le <| rowPowerfulPart_ne_zero J
    linarith
  have hOM : O≤M := by
    have hh := Real.logb_le_logb_of_le hz hPowPos <| original_powerful_norm_le J hJ |>.trans hJn
    rwa [Real.logb_rpow hzp <| ne_of_gt hz] at hh
  have hOn : Z^O≤𝒩 (rowPowerfulPart J) := by
    dsimp [O,normWidth]
    rw [Real.rpow_logb hzp (ne_of_gt hz) hPowPos]
  have ha := he (σ:=σ) J F ⟮m⟯ Q₀ hJ hF.ne_zero <| Ideal.span_singleton_eq_bot.not.mpr hm
  rw [←hmask] at ha
  obtain ⟨D,hD⟩ := ha Z N V M z₀ margin O hhat d hZ hN hM hMc hVc hzc hhc
    hJn hFn hRn hO hOM hOn hinv hmargin hVd hhd hd parents rows hparents (Finset.Subset.refl _) hbad
    hcard lists H hdis hmax hgood hprime hrows hH1 hH hprod hGN (poolPrimeFamily_odd J mask Q₀)
    hrowcop hLN hodd
  let scalar := fun h (K : rows) => fixedThetaRowCoeff c hc
    (residualOriginalData parents J F hF mfull hmfull hparents0 u K |>.fixedFactor Ψ Q) h
  have hscalar : ∀ h K,‖scalar h K‖≤1 := fun h K =>
    residualOriginalData parents J F hF mfull hmfull hparents0 u K |>.fixedCoefficient_norm Ψ Q hΨnorm c hc h
  have henergy := hD θ w scalar hw hscalar
  have hTw : ContDiff ℝ ∞ <| CompletedHeight.normTwistedSource W θ :=
    CanonicalRowCompletion.normTwistedSource_contDiff W lo hi hlo hWs hW θ
  have hTs := CompletedHeight.normTwistedSource_support W θ |>.trans hWs
  have hTc : HasCompactSupport <| CompletedHeight.normTwistedSource W θ :=
    HasCompactSupport.intro isCompact_Icc fun x hx => by
      by_contra hn
      exact hx <| hTs hn
  have hmLam : ConcretePrimeRowBridge.goodLambda∣mfull :=
    (reflectionExcludedGenerator_bad q |>.1).trans <| dvd_mul_left _ m
  have hm2 : (2:Eis)∣mfull := (reflectionExcludedGenerator_bad q |>.2).trans <| dvd_mul_left _ m
  have hid (K : rows) := original_completed_residual_source parents J F hJ hF mfull hmfull hparents0 u hbad
    Q hQ c hc hcQ E hcop lists hmax hgood hdis hodd hLP D Ψ hΨnorm hΨperiod hmLam hm2
    (CompletedHeight.normTwistedSource W θ) hTc lo hi hlo hTs hTw (Z^(N-3*hhat)) (Real.rpow_pos_of_pos hzp _) w K
  have hre := original_fiber_energy_reindex parents J (ActualFiber.maskIdeal q m F) hparents0
    fun I => ∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ mfull (ConcretePrimeRowBridge.idealGenerator F)
        <| u.val*ConcretePrimeRowBridge.idealGenerator I)
      (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))
      (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)
  rw [hre]
  have heq : (∑ K : rows,‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ mfull (ConcretePrimeRowBridge.idealGenerator F)
        <| u.val*ConcretePrimeRowBridge.idealGenerator (reconstructFiberRow J mask K.val))
      (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))
      (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2)=
      ∑ K : rows,‖thetaDerivativeScalar⁻¹*∑ h,scalar h K*
        ∑ A : Finset (FreeReflection.pool J mask Q₀),frozenInactiveWeight J F mask Q₀ A*
          ∑ T : Finset σ,originalInactivePhysical (poolPrimeFamily J mask Q₀ |>.restrict A)
            (poolPrimeFamily J mask Q₀).ideal rows hrows lists hmax hgood T (D h A T) (E h).shape (E h).denominator_ne_zero
            (fun b : A => completedLocalExponent J F b.val.val)
            (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) w K‖^2 := by
    apply Finset.sum_congr rfl
    intro K hK
    exact congrArg (fun z : ℂ => ‖z‖^2) <| hid K
  have hbound := heq.trans_le henergy
  have hp : Z^O=𝒩 (rowPowerfulPart J) := Real.rpow_logb hzp (ne_of_gt hz) hPowPos
  have hR : C*(1+‖θ‖)^degree*Z^(N+V-cstar/16-O/2)=
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/16)*𝒩 (rowPowerfulPart J)^(-(1/2:ℝ)) := by
    rw [show N+V-cstar/16-O/2=N+V-cstar/16+O*(-(1/2:ℝ)) by ring,
      Real.rpow_add hzp,Real.rpow_mul hzp.le,hp]
    ring
  have hs := Finset.sum_coe_sort rows fun K : EisIdeal =>
    ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ mfull (ConcretePrimeRowBridge.idealGenerator F)
        <| u.val*ConcretePrimeRowBridge.idealGenerator (reconstructFiberRow J mask K))
      (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))
      (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2
  exact hs.symm.trans_le <| hbound.trans_eq hR

theorem canonical_completed_rows_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (F : EisIdeal) (_hF : Squarefree F)
      (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hhat d : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 F≤Z^V → 𝒩 ⟮m⟯≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z ⟮m⟯) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
    ∀ (parents : EisIdeals),(∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,∀ P∈lists i,P∉reflectionExcludedPrimes q) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ I∈parents,
        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
          (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
          (Z^(N-3*hhat)) (∏ i,if (p i).val∣· then (1:ℂ) else 0)‖^2)≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/32) := by
  obtain ⟨degree,hu⟩ := canonical_completed_fiber_energy_uniform_degree lo hi hlo W hWs hW
    L cstar η hL hcstar hη hη1 hηc rmax
  refine ⟨degree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
  obtain ⟨D,hD,ha⟩ := completed_representative_aggregation (2*L+1) (cstar/32) (by linarith) <| by positivity
  let B := ⟮excludedGenerator (reflectionExcludedPrimes q)⟯
  let Z₁ := max Z₀ <| max 2 𝒩 B
  refine ⟨D*C,Z₁,mul_pos hD hC,lt_of_lt_of_le hZ₀ <| le_max_left _ _,?_⟩
  intro σ _ _ F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
    hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hexcluded
    hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
  have hZZ := le_max_left _ _ |>.trans hZ
  have hZ2 := le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hZ
  have hz : 0<Z := by linarith
  have hz1 : 1≤Z := by linarith
  have hBn := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hZ
  have hmaskn : 𝒩 (ActualFiber.maskIdeal q m F)≤Z^(2*L+1) := by
    rw [show ActualFiber.maskIdeal q m F=B*F*⟮m⟯ by
      dsimp only [ActualFiber.maskIdeal,ActualFiber.maskElement,B]
      rw [←Ideal.span_singleton_mul_span_singleton]
      ring]
    exact canonical_mask_norm_cap B F ⟮m⟯ Z V L L hz1 hBn hFn hRn hVc le_rfl
  have hh := ha Z hZ2 parents (ActualFiber.maskIdeal q m F) (by
    intro I hI
    exact ⟨hparents I hI |>.1,hparents I hI |>.2.trans
      <| Real.rpow_le_rpow_of_exponent_le hz1 <| by linarith⟩)
    (ActualFiber.maskIdeal_ne_zero q m hm F hF.ne_zero) hmaskn
    (C*(1+‖θ‖)^degree*Z^(N+V-cstar/16))
    (fun I => ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
        <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
      (Z^(N-3*hhat)) (∏ i,if (p i).val∣· then (1:ℂ) else 0)‖^2)
    (by positivity) fun J hJ => he (σ:=σ) J F (hparents J hJ).1 hF m hm Z N V M z₀ margin hhat d
      hZZ hN hM hMc hVc hzc hhc (hparents J hJ).2 hFn hRn hinv hmargin hVd hhd hd
      parents hparents hcard lists H hdis hmax hgood hprime hodd hexcluded hH1 hH hprod
      Ψ hΨnorm hΨperiod u θ w hw
  apply hh.trans_eq
  trans D*C*(1+‖θ‖)^degree*(Z^(cstar/32)*Z^(N+V-cstar/16))
  · ring
  · rw [←Real.rpow_add hz]; congr 2; ring

theorem canonical_original_completed_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (F : EisIdeal) (_hF : Squarefree F)
      (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hhat d : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 F≤Z^V → 𝒩 ⟮m⟯≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z ⟮m⟯) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
    ∀ (parents : EisIdeals),(∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ I∈parents,
        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
          (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
          (Z^(N-3*hhat)) (∏ i,if (p i).val∣· then (1:ℂ) else 0)‖^2)≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/32) := by
  obtain ⟨degree,hu⟩ := canonical_completed_rows_energy_uniform_degree lo hi hlo W hWs hW
    L cstar η hL hcstar hη hη1 hηc rmax
  refine ⟨degree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro σ _ _ F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
    hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists H hdis hmax hgood hprime hodd
    hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
  let S := reflectionExcludedPrimes q
  let lists' := punctureLists lists S
  have hsub (i : σ) : lists' i⊆lists i := Finset.filter_subset _ _
  let w' : ∀ i,lists' i→ℂ := fun i P => w i ⟨P.val,hsub i P.property⟩
  have hh := he (σ:=σ) F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
    hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists' H
    (fun i j hij => hdis hij |>.mono (hsub i) <| hsub j)
    (fun i P hP => hmax i P <| hsub i hP) (fun i P hP => hgood i P <| hsub i hP)
    (fun i P hP => hprime i P <| hsub i hP) (fun i P hP => hodd i P <| hsub i hP)
    (fun i P hP => Finset.mem_filter.mp hP |>.2) hH1 (fun i P hP => hH i P <| hsub i hP) hprod
    Ψ hΨnorm hΨperiod u θ w' fun i P => hw i ⟨P.val,hsub i P.property⟩
  apply le_trans (le_of_eq ?_) hh
  apply Finset.sum_congr rfl
  intro I hI
  exact congrArg (‖·‖^2) <| original_completed_puncture_lists lists hprime S Ψ m
    (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)
    (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) w

theorem canonical_cube_shifted_completed_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (F : EisIdeal) (_hF : Squarefree F)
      (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hhat d : ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L →
      𝒩 F≤Z^V → 𝒩 ⟮m⟯≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z ⟮m⟯) z₀ margin → cstar/2≤margin →
      V≤d → hhat≤d+η → d≤cstar/200 →
    ∀ (parents : EisIdeals),(∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀ (Hcube : EisIdeal),Hcube≠0 → 𝒩 Hcube≤Z^hhat →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ I∈parents,
        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
          (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
          (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣Hcube^3*A then (1:ℂ) else 0)‖^2)≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/64) := by
  obtain ⟨degree,hu⟩ := canonical_original_completed_energy_uniform_degree lo hi hlo W hWs hW
    L cstar η hL hcstar hη hη1 hηc rmax
  refine ⟨degree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
  let ε := cstar/(64*(L+1))
  have hε : 0<ε := by dsimp [ε];positivity
  obtain ⟨D,hD,hcube⟩ := original_cube_shifted_tuple_energy rmax ε hε
  refine ⟨D*C,Z₀,mul_pos hD hC,hZ₀,?_⟩
  intro σ _ _ F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
    hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists H hdis hmax hgood hprime hodd
    hH1 hH hprod Ψ hΨnorm hΨperiod Hcube hcube0 hcuben u θ w hw
  have hz1 := lt_of_lt_of_le hZ₀ hZ |>.le
  have hz := lt_of_lt_of_le zero_lt_one hz1
  have hremain (T : Finset σ) :
      (∑ I∈parents,‖∑ a : ∀ i : T,cubeAwayList Hcube <| lists i.val,
        (∏ i : T,w i.val ⟨a i |>.val,Finset.mem_filter.mp (a i).property |>.1⟩)*
          markedCompletedT (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
            (Z^(N-3*hhat)) (∏ i : T,if (a i).val∣· then (1:ℂ) else 0)‖^2)≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/32) := by
    have hsub (i : T) : cubeAwayList Hcube (lists i.val)⊆lists i.val := Finset.filter_subset _ _
    have hcardT : Fintype.card T≤rmax := by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ T |>.trans hcard
    have hprodT : (∏ i : T,H i.val)≤Z^z₀ := by
      apply le_trans ?_ hprod
      rw [Finset.prod_coe_sort]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ T)
        (fun i hi => hH1 i |>.trans' <| by norm_num) fun i hi hnot => hH1 i
    exact he (σ:=T) F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
      hFn hRn hinv hmargin hVd hhd hd parents hparents hcardT
      (fun i => cubeAwayList Hcube <| lists i.val) (fun i => H i.val)
      (fun i j hij => hdis (fun he => hij <| Subtype.ext he) |>.mono (hsub i) <| hsub j)
      (fun i P hP => hmax i.val P <| hsub i hP) (fun i P hP => hgood i.val P <| hsub i hP)
      (fun i P hP => hprime i.val P <| hsub i hP) (fun i P hP => hodd i.val P <| hsub i hP)
      (fun i => hH1 i.val) (fun i P hP => hH i.val P <| hsub i hP) hprodT
      Ψ hΨnorm hΨperiod u θ (fun i P => w i.val ⟨P.val,hsub i P.property⟩)
      fun i P => hw i.val ⟨P.val,hsub i P.property⟩
  have hh := hcube Hcube hcube0 lists hmax hgood w hw hcard parents
    (fun I => rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
      <| u.val*ConcretePrimeRowBridge.idealGenerator I) (CompletedHeight.normTwistedSource W θ)
    (Z^(N-3*hhat)) (C*(1+‖θ‖)^degree*Z^(N+V-cstar/32)) (by positivity) hremain
  have hεcap : hhat*ε≤cstar/64 := by
    have hhε : ε*(64*(L+1))=cstar := by dsimp [ε];field_simp
    nlinarith [mul_le_mul_of_nonneg_right hhc hε.le]
  have hn : 𝒩 Hcube^ε≤Z^(cstar/64) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) hcuben hε.le |>.trans
    rw [←Real.rpow_mul hz.le]
    exact Real.rpow_le_rpow_of_exponent_le hz1 hεcap
  apply hh.trans
  calc
    _ ≤ D*Z^(cstar/64)*(C*(1+‖θ‖)^degree*Z^(N+V-cstar/32)) := by gcongr
    _ = D*C*(1+‖θ‖)^degree*(Z^(cstar/64)*Z^(N+V-cstar/32)) := by ring
    _ = _ := by rw [←Real.rpow_add hz];congr 2;ring

end OAI.SevenEighths.InverseReflectedPhase
