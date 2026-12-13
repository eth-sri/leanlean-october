module

public import OAI.NumberTheory.DirichletL.Moments.SupportedZeroEnergy
public import OAI.NumberTheory.DirichletL.Moments.LogDyadic
public import OAI.NumberTheory.DirichletL.Moments.RadicalFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceZeroEnergy
open scoped Classical SchwartzMap ContDiff
open ActualEisensteinCubic HeckeFamily CenteredMomentRectangle CenteredMomentAddedZeroUniform
open CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentFirstLocalization

variable {ι : Type*} [Fintype ι]

section
variable (R : EisIdeal) (ν : ι → EisIdeal → ℂ) (hν : ∀ j I,‖ν j I‖≤1) (Wslot : ι → ℝ → ℂ)

include hν in
theorem profileCoefficient_norm_le (P D : ι → ℝ) (W₁ W₂ : ℝ → ℂ) (D₁ D₂ : ℝ)
    (hD : ∀ j,0≤D j) (hD₁ : 0≤D₁) (hD₂ : 0≤D₂)
    (hslot : ∀ j x,‖Wslot j x‖≤D j)
    (h₁ : ∀ x,‖W₁ x‖≤D₁) (h₂ : ∀ x,‖W₂ x‖≤D₂)
    (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (v : Tuple ι) :
    ‖profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖≤
      2*D₁*D₂*(∏ j,D j) := by
  have hp : ‖∏ j,ν j (v <| Sum.inl j)*Wslot j (𝒩 (v <| Sum.inl j)/P j)‖≤∏ j,D j := by
    rw [norm_prod]
    apply Finset.prod_le_prod₀ fun _ _ => norm_nonneg _
    intro j _
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hν j _) (hslot j _)
      (norm_nonneg _) zero_le_one
  have hr (I J : EisIdeal) : ‖idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J‖≤2*D₁*D₂ := by
    unfold idealRectangle
    apply norm_sub_le _ _ |>.trans
    rw [norm_mul,norm_mul]
    have hx := mul_le_mul (h₁ <| 𝒩 I/X₁)
      (h₂ <| 𝒩 J/X₂) (norm_nonneg _) hD₁
    have hy := mul_le_mul (h₁ <| 𝒩 I/Y₁)
      (h₂ <| 𝒩 J/Y₂) (norm_nonneg _) hD₁
    linarith
  have hm (p : Prop) [Decidable p] : ‖(if p then 1 else 0 : ℂ)‖≤1 := by
    split_ifs <;> norm_num
  have hDp : 0≤∏ j,D j := Finset.prod_nonneg fun j _ => hD j
  unfold profileCoefficient
  rw [norm_mul,norm_mul,norm_mul]
  have h := mul_le_mul
    (mul_le_mul (mul_le_mul hp (hm <| IsCoprime (finiteTupleProduct v) R) (norm_nonneg _) <| Finset.prod_nonneg fun j _ => hD j)
      (hr (B₁*v (Sum.inr 0)) <| B₂*v (Sum.inr 1)) (norm_nonneg _) <| by positivity)
    (hm (s∣finiteTupleProduct v)) (norm_nonneg _) <| by positivity
  exact h.trans_eq <| by ring

theorem profileCoefficient_product_bound
    (P b : ι → ℝ) (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ T : ℝ)
    (B₁ B₂ s : EisIdeal)
    (hP : ∀ j,0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hB₁ : B₁≠0) (hB₂ : B₂≠0) (hX : X₁*X₂=T) (hY : Y₁*Y₂=T)
    (hz : ∀ j,Wslot j 0=0) (hz₁ : W₁ 0=0) (hz₂ : W₂ 0=0)
    (hs : ∀ j x,Wslot j x≠0 → x≤b j)
    (hs₁ : ∀ x,W₁ x≠0 → x≤b₁) (hs₂ : ∀ x,W₂ x≠0 → x≤b₂)
    (v : Tuple ι)
    (hv : profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v≠0) :
    finiteTupleProduct v≠0 ∧ 𝒩 (finiteTupleProduct v)≤
      (∏ j,b j)*b₁*b₂*(T/(𝒩 B₁*Ideal.absNorm B₂))*(∏ j,P j) := by
  let e := Fintype.equivFin ι
  have hzero : ∀ i,sourceProfiles (fun j => Wslot <| e.symm j) W₁ W₂ i 0=0 := by
    simpa only [Fin.forall_fin_add,sourceProfiles,Fin.append_left,Fin.append_right,
      Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      using And.intro (fun j => hz <| e.symm j) <| And.intro hz₁ hz₂
  have hsup : ∀ i x,sourceProfiles (fun j => Wslot <| e.symm j) W₁ W₂ i x≠0 →
      x≤sourceBounds (fun j => b <| e.symm j) b₁ b₂ i := by
    simpa only [Fin.forall_fin_add,sourceProfiles,sourceBounds,Fin.append_left,Fin.append_right,
      Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      using And.intro (fun j => hs <| e.symm j) <| And.intro hs₁ hs₂
  have hh := originalCoefficient_product_bound (Fintype.card ι) 1
    (1 : MulChar (Eis ⧸ ⟮(1:Eis)⟯) ℂ) R 0 (fun j => ν <| e.symm j)
    (fun j => Wslot <| e.symm j) (fun j => P <| e.symm j) (fun j => b <| e.symm j)
    W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ T B₁ B₂ s (fun j => hP <| e.symm j)
    hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hX hY hzero hsup (tupleEquiv e v) <| by
      rw [originalCoefficient_reindex,←profileCoefficient_eq_original]
      exact hv
  simpa only [tupleProduct_reindex,sourceRadius,e.symm.prod_comp] using hh

end

theorem zeroEnergy_eq_zero_of_subunit
    (η : Character) (m A : Eis) (t : ℝ) (S : Finset <| Tuple ι) (β : Tuple ι → ℂ)
    (W : 𝒮ℂ) (K Y : ℝ) (hY : Y<1)
    (hN : ∀ v∈S,β v≠0 → finiteTupleProduct v≠0 ∧
      𝒩 (finiteTupleProduct v)≤Y) :
    zeroEnergy η m A t (finiteColumns S) (finiteColumnCoefficient S β) W K=0 := by
  have hb (v : Tuple ι) (hv : v∈S) : β v=0 := by
    by_contra hn
    have hh := hN v hv hn
    have hnorm : (1:ℝ)≤Ideal.absNorm (finiteTupleProduct v) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hh.1
    linarith
  have hc (I : EisIdeal) : finiteColumnCoefficient S β I=0 := by
    unfold finiteColumnCoefficient
    exact Finset.sum_eq_zero fun v hv => hb v (Finset.mem_filter.mp hv).1
  simp only [zeroEnergy,hc,zero_mul,star_zero,mul_zero,Finset.sum_const_zero]

end OAI.SevenEighths.CenteredMomentSourceZeroEnergy

namespace OAI.SevenEighths.CenteredMomentSourceSecondZeroEnergy
open scoped Classical ContDiff
open ActualEisensteinCubic HeckeFamily CanonicalQuadraticSieve CompletedGauss
open CenteredMomentAddedZeroUniform CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentSourceZeroEnergy CenteredMomentSupportedZeroEnergy CenteredMomentSourceRow
open CenteredMomentHeckeColumnWindow CenteredMomentSecondDiagonal

def sourceSecondZero (S : EisIdeals) (β : EisIdeal→ℂ) (η : Character) (t : ℝ) : ℂ :=
  secondZeroEnergy Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
    fun I => β I*heightCoeff η t I

lemma heightCoeff_norm_le_one (η : Character) (t : ℝ) (I : EisIdeal) (hI : I≠0) :
    ‖heightCoeff η t I‖≤1 := by
  have hp : ‖(Ideal.absNorm I:ℂ)^(Complex.I*t)‖=1 := by
    rw [show (Ideal.absNorm I:ℂ)=(𝒩 I:ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos <| by
        exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI]
    simp
  rw [heightCoeff,norm_mul,hp,mul_one]
  exact idealCoeff_norm_le_one η I

theorem secondZeroEnergy_filter {α : Type*} (S : Finset α) (a : α→Eis)
    (ha : ∀ i,Supported ⟮a i⟯) (c : α→ℂ)
    (p : α→Prop) [DecidablePred p] (hc : ∀ i∈S,¬p i→c i=0) :
    secondZeroEnergy S a ha c=secondZeroEnergy (S.filter p) a ha c := by
  unfold secondZeroEnergy
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hpi : p i
  · rw [ite_eq_left hpi]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hpj : p j
    · rw [ite_eq_left hpj]
    grind
  · simp [*]

section
variable (S : EisIdeals)

lemma sourceGenerator_span (I : supportedColumns S) :
    ⟮sourceGenerator S I⟯=(I:EisIdeal) :=
  primary_span_supported I (Finset.mem_filter.mp I.property).2

lemma sourceGenerator_primary (I : supportedColumns S) :
    ConcretePrimeRowBridge.goodLambda^2∣sourceGenerator S I-1 :=
  primaryGenerator_spec I (supported_primaryGenerator_ne_zero I (Finset.mem_filter.mp I.property).2) |>.2

lemma sourceGenerator_injective : Function.Injective <| sourceGenerator S := by
  intro I J h
  apply Subtype.ext
  rw [←sourceGenerator_span S I,←sourceGenerator_span S J,h]

variable (β : EisIdeal→ℂ) (η : Character)

theorem sourceSecondZero_divisor_bound (t B Y : ℝ) (hB : 0≤B) (hY : 0≤Y)
    (s : EisIdeal) (hs : s≠0)
    (hc : ∀ I∈supportedColumns S,β I≠0→‖β I‖≤B)
    (hdiv : ∀ I∈supportedColumns S,β I≠0→s∣I)
    (hN : ∀ I∈supportedColumns S,β I≠0→𝒩 I≤Y) :
    ‖sourceSecondZero S β η t‖≤128*B^2*Y/𝒩 s := by
  let Q : Finset <| supportedColumns S := Finset.univ.filter (β ·≠0)
  rw [sourceSecondZero,secondZeroEnergy_filter Finset.univ (sourceGenerator S)
    (sourceGenerator_supported S) (fun I => β I*heightCoeff η t I) (β ·≠0)
      <| by grind]
  refine secondZeroEnergy_divisor_bound Q (sourceGenerator S) (sourceGenerator_supported S)
    (sourceGenerator_primary S) (sourceGenerator_injective S).injOn _ B hB ?_ s hs ?_ Y hY ?_
  · intro I hI
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (heightCoeff_norm_le_one η t I
      (Finset.mem_filter.mp I.property).2.1) (norm_nonneg _) |>.trans
      <| by simpa using hc I I.property (Finset.mem_filter.mp hI).2
  · intro I hI
    rw [sourceGenerator_span]
    exact hdiv I I.property (Finset.mem_filter.mp hI).2
  · intro I hI
    rw [sourceGenerator_span]
    exact hN I I.property (Finset.mem_filter.mp hI).2

theorem sourceSecondZero_eq_zero_of_subunit (t Y : ℝ) (hY : Y<1)
    (hN : ∀ I∈supportedColumns S,β I≠0→𝒩 I≤Y) :
    sourceSecondZero S β η t=0 := by
  have hc (I : supportedColumns S) : β I=0 := by
    by_contra hn
    have hi : (1:ℝ)≤Ideal.absNorm (I:EisIdeal) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        <| Ideal.absNorm_eq_zero_iff.not.mpr (Finset.mem_filter.mp I.property).2.1
    linarith [hN I I.property hn]
  simp only [sourceSecondZero,secondZeroEnergy,hc,zero_mul,star_zero,mul_zero,Finset.sum_const_zero]

end

section
variable (N : ℕ) (ε : ℝ) (hε : 0<ε)
include hε

theorem tuple_second_zero_bound :
    ∃ C : ℝ,0<C ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι≤N →
      ∀ (S : Finset <| Tuple ι) (β : Tuple ι→ℂ) (η : Character) (t B Y : ℝ),
      0≤B → 1≤Y → (∀ v∈S,finiteTupleProduct v≠0→‖β v‖≤B) →
      ∀ (s : EisIdeal),s≠0 →
      (∀ v∈S,β v≠0→s∣finiteTupleProduct v) →
      (∀ v∈S,β v≠0→𝒩 (finiteTupleProduct v)≤Y) →
      ‖sourceSecondZero (finiteColumns S) (finiteColumnCoefficient S β) η t‖≤
        C*B^2*Y^(1+ε)/𝒩 s := by
  let δ := ε/(2*(N+2:ℕ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδn : δ*(N+2:ℕ)=ε/2 := by dsimp [δ]; push_cast; field_simp
  obtain ⟨D,hD,hd⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  refine ⟨128*((1+D)^(N+2))^2,by positivity,?_⟩
  intro ι _ hi S β η t B Y hB hY hβ s hs hdiv hN
  let c := finiteColumnCoefficient S β
  have hY0 := zero_lt_one.trans_le hY
  have hbound (I : EisIdeal) (hI : I∈supportedColumns (finiteColumns S)) (hn : c I≠0) :
      𝒩 I≤Y := by
    obtain ⟨v,hv,hv0,he⟩ := finiteColumnCoefficient_witness S β I hn
    rw [←he]
    exact hN v hv hv0
  have hbase : 1≤(1+D)*Y^δ := by
    have hp := Real.one_le_rpow hY hδ.le
    nlinarith
  have hcoeff (I : EisIdeal) (hI : I∈supportedColumns (finiteColumns S)) (hn : c I≠0) :
      ‖c I‖≤B*((1+D)^(N+2)*Y^(ε/2)) := by
    have hI0 := Finset.mem_filter.mp hI |>.2.1
    have hdI : (IdealMobiusDivisorSum.idealDivisors I |>.card:ℝ)≤(1+D)*Y^δ :=
      hd I hI0 |>.trans <| mul_le_mul (by linarith)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hbound I hI hn) hδ.le) (by positivity) <| by positivity
    calc
      _ ≤ B*(IdealMobiusDivisorSum.idealDivisors I |>.card:ℝ)^(Fintype.card ι+2) :=
        finiteColumnCoefficient_norm_le S β B hB hβ I hI0
      _ ≤ B*((1+D)*Y^δ)^(Fintype.card ι+2) := by gcongr
      _ ≤ B*((1+D)*Y^δ)^(N+2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase <| by omega) hB
      _ = _ := by rw [show ((1+D)*Y^δ)^(N+2)=(1+D)^(N+2)*Y^(ε/2) by
        rw [mul_pow,←Real.rpow_mul_natCast hY0.le,hδn]]
  have hb := sourceSecondZero_divisor_bound (finiteColumns S) c η t
    (B*((1+D)^(N+2)*Y^(ε/2))) Y (by positivity) hY0.le s hs hcoeff
    (by
      intro I hI hn
      obtain ⟨v,hv,hv0,he⟩ := finiteColumnCoefficient_witness S β I hn
      rw [←he]
      exact hdiv v hv hv0) hbound
  apply hb.trans_eq
  have hp : (Y^(ε/2))^2*Y=Y^(1+ε) := by
    rw [←Real.rpow_mul_natCast hY0.le]
    norm_num only [Nat.cast_ofNat]
    rw [show ε/2*(2:ℝ)=ε by ring,Real.rpow_add hY0,Real.rpow_one]
    ring
  grind

theorem normalized_tuple_second_zero_bound :
    ∃ C : ℝ,0<C ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι≤N →
      ∀ (S : Finset <| Tuple ι) (β : Tuple ι→ℂ) (η : Character) (t B L T : ℝ),
      0≤B → 0<L → 0<T → (∀ v∈S,finiteTupleProduct v≠0→‖β v‖≤B) →
      ∀ (s : EisIdeal),s≠0 →
      (∀ v∈S,β v≠0→s∣finiteTupleProduct v) →
      (∀ v∈S,β v≠0→𝒩 (finiteTupleProduct v)≤L*T) →
      (L*T<1 → sourceSecondZero (finiteColumns S) (finiteColumnCoefficient S β) η t=0) ∧
      ∀ κ : ℂ,‖κ/(T:ℂ)*sourceSecondZero (finiteColumns S) (finiteColumnCoefficient S β) η t‖≤
        C*‖κ‖*B^2*L^(1+ε)*T^ε/𝒩 s := by
  obtain ⟨C,hC,hbound⟩ := tuple_second_zero_bound N ε hε
  refine ⟨C,hC,?_⟩
  intro ι _ hi S β η t B L T hB hL hT hβ s hs hdiv hN
  have hz (hsmall : L*T<1) : sourceSecondZero (finiteColumns S) (finiteColumnCoefficient S β) η t=0 := by
    apply sourceSecondZero_eq_zero_of_subunit _ _ η t (L*T) hsmall
    intro I hI hn
    obtain ⟨v,hv,hv0,he⟩ := finiteColumnCoefficient_witness S β I hn
    rw [←he]
    exact hN v hv hv0
  refine ⟨hz,?_⟩
  intro κ
  by_cases hsmall : L*T<1
  · rw [hz hsmall,mul_zero,norm_zero]
    positivity
  have hb := hbound hi S β η t B (L*T) hB (le_of_not_gt hsmall) hβ s hs hdiv hN
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  apply mul_le_mul_of_nonneg_left hb (div_nonneg (norm_nonneg _) hT.le) |>.trans_eq
  rw [Real.mul_rpow hL.le hT.le,Real.rpow_add hT,Real.rpow_one]
  field_simp

end

lemma profileCoefficient_dvd {ι : Type*} [Fintype ι]
    (R : EisIdeal) (ν : ι→EisIdeal→ℂ) (Wslot : ι→ℝ→ℂ) (P : ι→ℝ)
    (W₁ W₂ : ℝ→ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (v : Tuple ι)
    (hv : profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v≠0) :
    s∣finiteTupleProduct v := by
  by_contra h
  exact hv <| by simp only [profileCoefficient,ite_eq_right h,mul_zero]

theorem profile_second_zero_energy (N : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι≤N →
      ∀ (η : Character) (t : ℝ) (R : EisIdeal) (ν : ι→EisIdeal→ℂ),
      (∀ j I,‖ν j I‖≤1) → ∀ (Wslot : ι→ℝ→ℂ) (P D b : ι→ℝ)
      (W₁ W₂ : ℝ→ℂ) (D₁ D₂ b₁ b₂ : ℝ),
      (∀ j,0≤D j) → 0≤D₁ → 0≤D₂ → (∀ j,0≤b j) → 0≤b₁ → 0≤b₂ →
      (∀ j x,‖Wslot j x‖≤D j) → (∀ x,‖W₁ x‖≤D₁) → (∀ x,‖W₂ x‖≤D₂) →
      (∀ j,Wslot j 0=0) → W₁ 0=0 → W₂ 0=0 →
      (∀ j x,Wslot j x≠0→x≤b j) → (∀ x,W₁ x≠0→x≤b₁) → (∀ x,W₂ x≠0→x≤b₂) →
      ∀ (X₁ X₂ Y₁ Y₂ T : ℝ) (B₁ B₂ s : EisIdeal),
      (∀ j,0<P j) → 0<X₁ → 0<X₂ → 0<Y₁ → 0<Y₂ → B₁≠0 → B₂≠0 → s≠0 →
      X₁*X₂=T → Y₁*Y₂=T → ∀ S : Finset <| Tuple ι,
      let Traw := T/(𝒩 B₁*Ideal.absNorm B₂)*(∏ j,P j)
      let L := (∏ j,b j)*b₁*b₂
      let E := sourceSecondZero (finiteColumns S)
        (finiteColumnCoefficient S <| profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) η t
      (L*Traw<1 → E=0) ∧ ∀ κ : ℂ,
        ‖κ/(Traw:ℂ)*E‖≤C*‖κ‖*(2*D₁*D₂*(∏ j,D j))^2*(1+L)^(1+ε)*Traw^ε/𝒩 s := by
  obtain ⟨C,hC,hbound⟩ := normalized_tuple_second_zero_bound N ε hε
  refine ⟨C,hC,?_⟩
  intro ι _ hi η t R ν hν Wslot P D b W₁ W₂ D₁ D₂ b₁ b₂
    hD hD₁ hD₂ hb hb₁ hb₂ hslot h₁ h₂ hz hz₁ hz₂ hs hs₁ hs₂
    X₁ X₂ Y₁ Y₂ T B₁ B₂ s hP hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hsz hX hY S Traw L E
  let β := profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s
  have hβ (v : Tuple ι) :=
    profileCoefficient_norm_le R ν hν Wslot P D W₁ W₂ D₁ D₂ hD hD₁ hD₂
      hslot h₁ h₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v
  have hT := hX ▸ mul_pos hX₁ hX₂
  have hn₁ : (0:ℝ)<Ideal.absNorm B₁ := by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hB₁
  have hraw : 0<Traw := mul_pos (div_pos hT <| mul_pos hn₁ <| by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hB₂) <| Finset.prod_pos fun j _=>hP j
  have hL : 0≤L := mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _=>hb j) hb₁) hb₂
  have hN (v : Tuple ι) (hv : β v≠0) : 𝒩 (finiteTupleProduct v)≤L*Traw := by
    exact profileCoefficient_product_bound R ν Wslot P b W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ T B₁ B₂ s
      hP hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hX hY hz hz₁ hz₂ hs hs₁ hs₂ v hv |>.2.trans_eq <| by ring
  refine ⟨?_,?_⟩
  · intro hsmall
    apply sourceSecondZero_eq_zero_of_subunit _ _ η t (L*Traw) hsmall
    intro I hI hn
    obtain ⟨v,hv,hv0,he⟩ := finiteColumnCoefficient_witness S β I hn
    rw [←he]
    exact hN v hv0
  · exact hbound hi S β η t (2*D₁*D₂*(∏ j,D j)) (1+L) Traw
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD₁) hD₂) <| Finset.prod_nonneg fun j _=>hD j)
      (by linarith) hraw (fun v _ _=>hβ v) s hsz
      (fun v _ hv=>profileCoefficient_dvd R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v hv)
      (fun v _ hv=>hN v hv |>.trans <| mul_le_mul_of_nonneg_right (by linarith : L≤1+L) hraw.le) |>.2

end OAI.SevenEighths.CenteredMomentSourceSecondZeroEnergy

namespace OAI.SevenEighths.CenteredMomentSecondTail
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson CompletedGauss
open CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentSectorLocalization
open CenteredMomentSupportedCorrelation CenteredMomentSecondWholeKernel

section
variable (I J : EisIdeal)

theorem actual_second_kernel_reference (hI : I≠0) (hJ : J≠0)
    (K X H Tsec : ℝ) (hK : 0<K) (hX : 0<X)
    (hi : 𝒩 I≤Real.exp H*X) (hj : 𝒩 J≤Real.exp H*X)
    (hsec : X^2/K≤Tsec) :
    kernelReference Tsec H≤K/(𝒩 I*𝒩 J) := by
  have hT := div_pos (sq_pos_of_pos hX) hK |>.trans_le hsec
  have hNi := CenteredMomentFirstScale.norm_pos I hI
  have hNj := CenteredMomentFirstScale.norm_pos J hJ
  have hprod : 𝒩 I*𝒩 J≤Real.exp (2*H)*X^2 := by
    apply mul_le_mul hi hj hNj.le (by positivity) |>.trans_eq
    rw [show 2*H=H+H by ring,Real.exp_add]
    ring
  unfold kernelReference
  apply le_div_iff₀ (mul_pos hNi hNj) |>.mpr
  calc
    _ ≤ X^2/Tsec :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hprod <| by positivity) <| by
      rw [show -2*H=-(2*H) by ring,Real.exp_neg]
      field_simp
    _ ≤ K := div_le_iff₀ hT |>.mpr <| by simpa only [mul_comm] using div_le_iff₀ hK |>.mp hsec

def secondDiscardedPair (hI : Supported I) (hJ : Supported J)
    (W : 𝒮ℂ) (K Tsec Z ξ : ℝ) : ℂ :=
  (K:ℂ)/((Real.sqrt 𝒩 I:ℂ)*(Real.sqrt 𝒩 J:ℂ))*
    ∑' h : Eis,(discardedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*
      actualCorrelation (primaryGenerator I) (primaryGenerator J)
        (supported_span_primaryGenerator_iff I |>.mpr hI) (supported_span_primaryGenerator_iff J |>.mpr hJ) (-h)*
      paperRadialFourier W (K*‖eisEmbedding h‖^2/
        ‖eisEmbedding <| primaryGenerator I*primaryGenerator J‖^2)

end

theorem second_discarded_pair_bound (Adec : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
      ∀ (W : 𝒮ℂ) (I J : EisIdeal) (hI : Supported I) (hJ : Supported J)
        (K X H Tsec Z Csec ξ : ℝ),0<K → 0<X → 1<Z → 1≤Csec →
      𝒩 I≤Real.exp H*X → 𝒩 J≤Real.exp H*X →
      X^2/K≤Tsec → (2*H/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4) →
      ‖secondDiscardedPair I J hI hJ W K Tsec Z ξ‖≤
        K*(Real.exp H*X)^2*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
          ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^Adec) := by
  obtain ⟨s,C,hC,ht⟩ := actual_discarded_second_tail Adec
  refine ⟨s,C,hC,?_⟩
  intro W I J hI hJ K X H Tsec Z Csec ξ hK hX hZ hCs hi hj hsec hthreshold
  have hb := ht W Tsec Z Csec H ξ (K/(𝒩 I*𝒩 J))
    ((div_pos (sq_pos_of_pos hX) hK).trans_le hsec) hZ hCs hthreshold (actual_second_kernel_reference I J hI.1 hJ.1 K X H Tsec hK hX hi hj hsec)
    (primaryGenerator I) (primaryGenerator J)
    ((supported_span_primaryGenerator_iff I).mpr hI) <| (supported_span_primaryGenerator_iff J).mpr hJ
  have he (h : Eis) : K*‖eisEmbedding h‖^2/‖eisEmbedding <| primaryGenerator I*primaryGenerator J‖^2=
      (K/(𝒩 I*𝒩 J))*normValue h := by
    rw [map_mul,norm_mul,mul_pow,primary_norm_sq I hI,primary_norm_sq J hJ,normValue_eq_embedding]
    ring
  have hu : normValue (primaryGenerator I)=𝒩 I := by rw [normValue,primary_span_supported I hI]
  rw [hu,show normValue (primaryGenerator J)=𝒩 J by rw [normValue,primary_span_supported J hJ]] at hb
  have hNi : (1:ℝ)≤Ideal.absNorm I := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI.1
  have hNj : (1:ℝ)≤Ideal.absNorm J := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hJ.1
  have hnorm : ‖(K:ℂ)/((Real.sqrt 𝒩 I:ℂ)*(Real.sqrt 𝒩 J:ℂ))‖≤K := by
    rw [norm_div,norm_mul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK,abs_of_nonneg <| Real.sqrt_nonneg _]
    exact div_le_self hK.le <| one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hNi) <| Real.one_le_sqrt.mpr hNj
  unfold secondDiscardedPair
  simp_rw [he]
  rw [norm_mul]
  apply (mul_le_mul hnorm hb (norm_nonneg _) hK.le).trans
  have hprod := mul_le_mul hi hj (Nat.cast_nonneg _) (by positivity : 0≤Real.exp H*X)
  have hfac : 0≤(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
      ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^Adec) := by positivity
  convert (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hfac) hK.le) using 1 <;> ring

end OAI.SevenEighths.CenteredMomentSecondTail

namespace OAI.SevenEighths.CenteredMomentSupportedTailAggregate
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentSourceRow CenteredMomentHeckeColumnWindow CenteredMomentSecondTail
open CenteredMomentFirstTailAggregate CenteredMomentSectorLocalization
open CenteredMomentSecondHeightFamily

private theorem pair_mass {α : Type*} [Fintype α] (c w : α → ℂ) (F : α → α → ℂ)
    (hw : ∀ i,‖w i‖≤1) (B : ℝ) (_hB : 0≤B)
    (hF : ∀ i j,c i≠0 → c j≠0 → ‖F i j‖≤B) :
    ‖∑ i,∑ j,c i*w i*star (c j*w j)*F i j‖≤(∑ i,‖c i‖)^2*B := by
  have ht (i j : α) : ‖c i*w i*star (c j*w j)*F i j‖≤‖c i‖*‖c j‖*B := by
    by_cases hi : c i=0
    · simp [hi]
    by_cases hj : c j=0
    · simp [hj]
    rw [norm_mul,norm_mul,norm_star]
    apply mul_le_mul _ (hF i j hi hj) (norm_nonneg _) <| mul_nonneg (norm_nonneg _) <| norm_nonneg _
    apply mul_le_mul _ _ (norm_nonneg _) <| norm_nonneg _
    · simp [*]
    · simp [*]
  exact le_trans
    (norm_sum_le _ _)
    <| le_of_le_of_eq
      (Finset.sum_le_sum fun i _ => norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun j _ => ht i j)
      <| by rw [pow_two,Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;rw [Finset.mul_sum,Finset.sum_mul]

def secondDiscardedEnergy (η : Character) (t : ℝ) (S : EisIdeals)
    (c : EisIdeal → ℂ) (W : 𝒮ℂ) (K Tsec Z ξ : ℝ) : ℂ :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*heightCoeff η t I*star (c J*heightCoeff η t J)*
      secondDiscardedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K Tsec Z ξ

theorem second_discarded_energy_bound (Adec : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
      ∀ (η : Character) (t : ℝ) (S : EisIdeals) (c : EisIdeal → ℂ)
        (W : 𝒮ℂ) (K X H Tsec Z Csec ξ : ℝ),0<K → 0<X → 1<Z → 1≤Csec →
      (∀ I∈S,c I≠0 → 𝒩 I≤Real.exp H*X) →
      X^2/K≤Tsec → (2*H/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4) →
      ‖secondDiscardedEnergy η t S c W K Tsec Z ξ‖≤
        (∑ I∈S,‖c I‖)^2*K*(Real.exp H*X)^2*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
          ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^Adec) := by
  obtain ⟨s,C,hC,ht⟩ := second_discarded_pair_bound Adec
  refine ⟨s,C,hC,?_⟩
  intro η t S c W K X H Tsec Z Csec ξ hK hX hZ hCs hN hsec hthreshold
  let B := K*(Real.exp H*X)^2*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
    ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^Adec)
  have hB : 0≤B := by dsimp only [B];positivity
  have hweight (I : supportedColumns S) : ‖heightCoeff η t I‖≤1 := by
    rw [heightCoeff_eq_fixed_rowWeight η t I (Finset.mem_filter.mp I.property).2]
    exact rowWeight_norm_le_one η fixedBadMask 1 1 t I (Finset.mem_filter.mp I.property).2.1
  have hp := pair_mass (fun I : supportedColumns S => c I) (heightCoeff η t ·)
    (fun I J => secondDiscardedPair I J (Finset.mem_filter.mp I.property).2
      (Finset.mem_filter.mp J.property).2 W K Tsec Z ξ) hweight B hB
    fun I J hi hj => ht W I J (Finset.mem_filter.mp I.property).2
      (Finset.mem_filter.mp J.property).2 K X H Tsec Z Csec ξ hK hX hZ hCs
      (hN I (Finset.mem_filter.mp I.property).1 hi) (hN J (Finset.mem_filter.mp J.property).1 hj) hsec hthreshold
  have hm : (∑ I : supportedColumns S,‖c I‖)≤∑ I∈S,‖c I‖ := by
    rw [Finset.sum_coe_sort (supportedColumns S) (‖c ·‖)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
  apply hp.trans
  convert mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ ∑ I : supportedColumns S, ‖c I‖ from
      Finset.sum_nonneg (fun I _ => norm_nonneg <| c I)) hm 2) hB using 1 ; ring

end OAI.SevenEighths.CenteredMomentSupportedTailAggregate

namespace OAI.SevenEighths.CenteredMomentSecondLocalization
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson
open CenteredMomentSourceRow CenteredMomentHeckeColumnWindow CenteredMomentSecondSourceEnergy
open CenteredMomentSecondSourcePoisson CenteredMomentSecondWholeKernel CenteredMomentSecondTail
open CenteredMomentFirstLocalization CenteredMomentSectorLocalization
open CenteredMomentSupportedCorrelation CenteredMomentSupportedTailAggregate
open CenteredMomentSourceSecondZeroEnergy CenteredMomentSecondDiagonal

section
variable (I J : EisIdeal) (hI : Supported I) (hJ : Supported J) (W : 𝒮ℂ) (K Tsec Z ξ : ℝ)

def secondRetainedPair : ℂ :=
  (K:ℂ)/((Real.sqrt 𝒩 I:ℂ)*(Real.sqrt 𝒩 J:ℂ))*
    ∑' h : Eis,(retainedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*
      actualCorrelation (primaryGenerator I) (primaryGenerator J)
        (supported_span_primaryGenerator_iff I |>.mpr hI) (supported_span_primaryGenerator_iff J |>.mpr hJ) (-h)*
      paperRadialFourier W (K*‖eisEmbedding h‖^2/
        ‖eisEmbedding <| primaryGenerator I*primaryGenerator J‖^2)

theorem secondSourceKernel_split (hK : 0<K) :
    secondSourceKernel I J W K=
      (K:ℂ)/((Real.sqrt 𝒩 I:ℂ)*(Real.sqrt 𝒩 J:ℂ))*
        actualCorrelation (primaryGenerator I) (primaryGenerator J)
          (supported_span_primaryGenerator_iff I |>.mpr hI) (supported_span_primaryGenerator_iff J |>.mpr hJ) 0*
          paperRadialFourier W 0+
      secondRetainedPair I J hI hJ W K Tsec Z ξ+
      secondDiscardedPair I J hI hJ W K Tsec Z ξ := by
  have hpI := supported_span_primaryGenerator_iff I |>.mpr hI
  have hpJ := supported_span_primaryGenerator_iff J |>.mpr hJ
  have hs := lattice_fourier_split W _ (div_pos hK <| mul_pos (CenteredMomentFirstScale.norm_pos I hI.1) <| CenteredMomentFirstScale.norm_pos J hJ.1)
    (fun h => actualCorrelation (primaryGenerator I) (primaryGenerator J) hpI hpJ <| -h)
    _ (fun h => CenteredMomentTail.actualCorrelation_norm_le _ _ hpI hpJ <| -h)
    <| frequencyRadius Tsec Z ξ
  have he (h : Eis) : K*‖eisEmbedding h‖^2/‖eisEmbedding <| primaryGenerator I*primaryGenerator J‖^2=
      K/(𝒩 I*𝒩 J)*normValue h := by
    rw [map_mul,norm_mul,mul_pow,primary_norm_sq I hI,primary_norm_sq J hJ,normValue_eq_embedding]
    ring
  rw [secondSourceKernel_poisson I J hI hJ W K hK]
  unfold secondRetainedPair secondDiscardedPair
  simp_rw [he]
  rw [hs]
  simp only [neg_zero]
  ring

end

variable (η : Character) (t : ℝ) (S : EisIdeals) (c : EisIdeal → ℂ) (β : EisIdeal → ℂ)
  (W : 𝒮ℂ) (K Tsec Z ξ : ℝ)

def secondRetainedEnergy : ℂ :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*heightCoeff η t I*star (c J*heightCoeff η t J)*
      secondRetainedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K Tsec Z ξ

theorem sourceGaussEnergy_localized (hK : 0<K) :
    CenteredMomentOriginalChildEnergy.sourceGaussEnergy S β (heightCoeff η t) W K=
      (K:ℂ)*paperRadialFourier W 0*sourceSecondZero S β η t+
      secondRetainedEnergy η t S β W K Tsec Z ξ+
      secondDiscardedEnergy η t S β W K Tsec Z ξ := by
  rw [sourceGaussEnergy_poisson η t S β W K hK]
  unfold sourceSecondZero secondZeroEnergy secondRetainedEnergy secondDiscardedEnergy
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  have he := secondSourceKernel_split I J (Finset.mem_filter.mp I.property).2
    (Finset.mem_filter.mp J.property).2 W K Tsec Z ξ hK
  rw [secondSourceKernel_poisson I J (Finset.mem_filter.mp I.property).2
    (Finset.mem_filter.mp J.property).2 W K hK] at he
  simp only [sourceGenerator,primary_span_supported I (Finset.mem_filter.mp I.property).2,
    primary_span_supported J (Finset.mem_filter.mp J.property).2]
  grind

end OAI.SevenEighths.CenteredMomentSecondLocalization
