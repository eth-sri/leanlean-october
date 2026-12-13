module

public import OAI.NumberTheory.DirichletL.Descent.FirstWholeCubePriority
public import OAI.NumberTheory.DirichletL.Descent.SecondParentInput

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open SecondPassArithmetic

lemma first_tail_fixed_cap (K D E U₁ U₂ B G₁ G₂ P H : ℝ) (A : ℕ)
    (hK : 0<K) (hD : 0<D) (hE : 0<E) (hU₁ : 0<U₁) (hU₂ : 0<U₂) (hB : 1≤B)
    (hG₁ : 0≤G₁) (hG₂ : 0≤G₂) (hP : 0≤P) (hH : 0≤H)
    (hKb : K≤B) (hKi : K⁻¹≤B) (hDb : D≤B) (hEb : E≤B) (h₁ : U₁≤B) (h₂ : U₂≤B) :
    (128*U₁)*(128*U₂)*(G₁*G₂*K)*
      (P/((min 1 <| K/(D*E*U₁*U₂))^2*(1+H)^A)) ≤
    65536*G₁*G₂*P*B^19/(1+H)^A := by
  have hB0 := zero_le_one.trans hB
  have hB2 : B≤B^2 := by nlinarith
  have hb := firstTail_scalar_bound K D E U₁ U₂ B B G₁ G₂ P H A hK hD hE hU₁ hU₂
    hB0 hG₁ hG₂ hP hH (hDb.trans <| le_mul_of_one_le_right hB0 <| one_le_pow₀ hB) (hEb.trans hB2) h₁ h₂
  have hscale : 1+B^3*B^4/K≤2*B^8 := by
    trans 1+B^3*B^4*B
    · rw [div_eq_mul_inv]; gcongr
    · have hh : 1≤B^8 := one_le_pow₀ hB; nlinarith [hh]
  apply hb.trans
  apply div_le_div_of_nonneg_right _ <| by positivity
  calc
    _ ≤ (128*B)^2*(G₁*G₂*B)*P*(2*B^8)^2 := by gcongr
    _ = _ := by ring

theorem choose_first_tail_order (Lcap tau saving : ℝ) (hL : 0≤Lcap) (htau : 0<tau) :
    ∃ A : ℕ, ∀ (Z K D E U₁ U₂ G₁ G₂ P : ℝ),1≤Z →
      0<K → 0<D → 0<E → 0<U₁ → 0<U₂ → 0≤G₁ → 0≤G₂ → 0≤P →
      K≤Z^Lcap → K⁻¹≤Z^Lcap → D≤Z^Lcap → E≤Z^Lcap → U₁≤Z^Lcap → U₂≤Z^Lcap →
      (128*U₁)*(128*U₂)*(G₁*G₂*K)*
        (P/((min 1 <| K/(D*E*U₁*U₂))^2*(1+Z^tau)^A)) ≤
      65536*G₁*G₂*P*Z^(-saving) := by
  obtain ⟨A,hA⟩ := exists_nat_gt <| (19*Lcap+saving)/tau
  refine ⟨A,?_⟩
  intro Z K D E U₁ U₂ G₁ G₂ P hZ hK hD hE hU₁ hU₂ hG₁ hG₂ hP hKb hKi hDb hEb h₁ h₂
  have hz := zero_lt_one.trans_le hZ
  have hb := first_tail_fixed_cap K D E U₁ U₂ (Z^Lcap) G₁ G₂ P (Z^tau) A
    hK hD hE hU₁ hU₂ (Real.one_le_rpow hZ hL) hG₁ hG₂ hP
    (Real.rpow_pos_of_pos hz _).le hKb hKi hDb hEb h₁ h₂
  have hdecay : (Z^Lcap)^19/(1+Z^tau)^A≤Z^(-saving) := by
    calc
      _ ≤ (Z^Lcap)^19/(Z^tau)^A := div_le_div_of_nonneg_left (by positivity)
        (by positivity) <| pow_le_pow_left₀ (by positivity) (by linarith) A
      _ = Z^(19*Lcap-tau*(A:ℝ)) := by
        rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_mul_natCast hz.le,←Real.rpow_sub hz]
        congr 1
        norm_num
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hZ
        have hh := (div_lt_iff₀ htau).mp hA
        nlinarith
  apply hb.trans
  exact le_of_eq_of_le (by ring)
    <| mul_le_mul_of_nonneg_left hdecay <| by positivity

end

section
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} (p : ι→Eis) (hp : ∀i,p i≠0)
variable [DecidableEq ι]

include hp in
theorem first_source_scalar_caps (b : CubeCoordinates ι) (C D : Finset ι)
    (hCB : Disjoint C b.support)
    (hD : D⊆C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit)
    (Z M Mmax Fmax r ell V eta : ℝ) (hZ : 1≤Z)
    (hM : 0≤M) (hMm : M≤Mmax) (hF : 0≤Fmax) (hell : 0≤ell) (hV : 0≤V)
    (heta : 0≤eta) (hr : -eta≤r) (hwhole : r+3*ell+V≤Fmax)
    (h1 : ‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤Z^(ell+eta))
    (hC : primeProductNorm p C≤Z^(r+eta)) :
    let cap := Mmax+Fmax+3*eta
    Z^M≤Z^cap ∧ (Z^M)⁻¹≤Z^cap ∧ primeProductNorm p D≤Z^cap ∧
    primeProductNorm p (cubeActiveSupport b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit)≤Z^cap ∧
    (∀ eps : ι→Bool,Z^(r+eta)/(‖eisEmbedding <| aLabel p b.support eps‖^2*primeProductNorm p C)≤Z^cap) := by
  dsimp only
  have hz := zero_lt_one.trans_le hZ
  have hcap : 0≤Mmax+Fmax+3*eta := by linarith
  refine ⟨Real.rpow_le_rpow_of_exponent_le hZ <| by linarith,?_,?_,?_,?_⟩
  · exact le_trans (inv_le_one_of_one_le₀ <| Real.one_le_rpow hZ hM) <| Real.one_le_rpow hZ hcap
  · have hd := cubeSourceDivisor_norm_bound p hp b C D (Z^(ell+eta)) (Z^(r+eta))
      (Real.rpow_pos_of_pos hz _).le (Real.rpow_pos_of_pos hz _).le hCB h1 h2 hC hD
    apply hd.trans
    rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_add hz]
    apply Real.rpow_le_rpow_of_exponent_le hZ
    norm_num
    linarith
  · apply primeProductNorm_mono p hp (Finset.filter_subset _ _) |>.trans
    apply cubeCoordinates_radical_bound p hp b (Z^(ell+eta)) (Real.rpow_pos_of_pos hz _).le h1 h2 |>.trans
    rw [←Real.rpow_mul_natCast hz.le]
    apply Real.rpow_le_rpow_of_exponent_le hZ
    norm_num
    linarith
  · intro eps
    have ha := element_norm_ge_one (aLabel p b.support eps) <| primeProduct_ne_zero p hp _ _
    exact le_trans (div_le_self (Real.rpow_pos_of_pos hz _).le <| one_le_mul_of_one_le_of_one_le ha <| primeProductNorm_ge_one p hp C) <| Real.rpow_le_rpow_of_exponent_le hZ <| by linarith

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels InversePrincipalEnergy
open ConcreteTraceCRT (eisEmbedding)

theorem marked_radial_uniform_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
      (p : ι → Eis) (_hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (_hcop : CoprimeSpans p)
      (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ),
      (slots : Set σ).PairwiseDisjoint lists →
      (∀ i ∈ slots, ∀ k ∈ lists i, ‖a i k‖ ≤ 1) →
      ∀ (A : Finset ι) (V : 𝒮ℂ) (X M : ℝ), 0 < X →
      (∀ u, V u ≠ 0 → u ≤ Real.exp M) →
      ∀ U, ‖markedRadial p slots lists a A V X U‖ ≤
        (2:ℝ)^A.card * Cm * (X*Real.exp M)^ε * SchwartzMap.seminorm ℝ 0 0 V := by
  obtain ⟨Cm,hCm,hmark⟩ := finite_primeMark_extracted_bound ε hε
  refine ⟨Cm,hCm,?_⟩
  intro ι σ _ _ p hp _ hcop slots lists a hslots ha A V X M hX hV U
  by_cases hz : V (primeProductNorm p U/X) = 0
  · simp only [markedRadial,hz,mul_zero,norm_zero]
    positivity
  · have hn : primeProductNorm p U ≤ X*Real.exp M := by
      simpa only [mul_comm] using div_le_iff₀ hX |>.mp <| hV _ hz
    have hn0 := primeProductNorm_pos p hp U |>.le
    rw [markedRadial,norm_mul]
    apply mul_le_mul (hmark p hp hcop slots lists a hslots ha A U)
      (V.norm_le_seminorm ℝ _) (norm_nonneg _) (by positivity) |>.trans
    gcongr

open SecondPassArithmetic

theorem first_whole_extracted_norm {ι:Type*} [DecidableEq ι]
    (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
    (b:CubeCoordinates ι) (hb:b.Admissible) (C extra:Finset ι) (he:extra⊆b.support)
    (negative:Bool) (B:ℝ) (hB:0≤B)
    (h₁:‖ConcreteTraceCRT.eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤B)
    (h₂:‖ConcreteTraceCRT.eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤B) :
    primeProductNorm p (extra∪((if negative then b.rightDivisor else b.leftDivisor)∪C))≤
      B^2*primeProductNorm p C := by
  have hbits:(if negative then b.rightDivisor else b.leftDivisor)⊆b.support:=by
    cases negative
    · exact hb.1
    · exact hb.2
  have hs :=Finset.union_subset (he.trans Finset.subset_union_left)
      <| Finset.union_subset_union hbits <| Finset.Subset.refl C
  apply primeProductNorm_mono p hp hs |>.trans
  apply primeProductNorm_union_le_mul p hp b.support C |>.trans
  exact mul_le_mul_of_nonneg_right (cubeCoordinates_radical_bound p hp b B hB h₁ h₂)
    (primeProductNorm_pos p hp C).le

end

section

lemma second_tail_fixed_cap (Y L cap B P H : ℝ) (order : ℕ)
    (hY : 0<Y) (hL : 0≤L) (hc : 1≤cap) (_hB : 0≤B) (hP : 0≤P) (hH : 0≤H)
    (hy : Y≤cap) (hyi : Y⁻¹≤cap) (hl : L≤cap) :
    (128*L)^4*(B^2*(Y*P*(1+L^3/Y)^2/(1+H)^order))≤
      4*128^4*B^2*P*cap^13/(1+H)^order := by
  have hscale : 1+L^3/Y≤2*cap^4 := by
    trans 1+cap^3*cap
    · rw [div_eq_mul_inv]; gcongr
    · have hh : 1≤cap^4 := one_le_pow₀ hc; nlinarith
  calc
    _ = (128*L)^4*B^2*Y*P*(1+L^3/Y)^2/(1+H)^order := by ring
    _ ≤ (128*cap)^4*B^2*cap*P*(2*cap^4)^2/(1+H)^order := by
      apply div_le_div_of_nonneg_right _ <| by positivity
      gcongr
    _ = _ := by ring

theorem choose_second_tail_order (Lcap tau saving : ℝ) (hL : 0≤Lcap) (htau : 0<tau) :
    ∃ order : ℕ,∀ Z Y L B P : ℝ,1≤Z → 0<Y → 0≤L → 0≤B → 0≤P →
      Y≤Z^Lcap → Y⁻¹≤Z^Lcap → L≤Z^Lcap →
      (128*L)^4*(B^2*(Y*P*(1+L^3/Y)^2/(1+Z^tau)^order))≤
        4*128^4*B^2*P*Z^(-saving) := by
  obtain ⟨order,ho⟩ := exists_nat_gt <| (13*Lcap+saving)/tau
  refine ⟨order,?_⟩
  intro Z Y L B P hZ hY hL0 hB hP hy hyi hl
  have hz := zero_lt_one.trans_le hZ
  have hb := second_tail_fixed_cap Y L (Z^Lcap) B P (Z^tau) order hY hL0
    (Real.one_le_rpow hZ hL) hB hP (Real.rpow_pos_of_pos hz _).le hy hyi hl
  have hdecay : (Z^Lcap)^13/(1+Z^tau)^order≤Z^(-saving) := by
    calc
      _ ≤ (Z^Lcap)^13/(Z^tau)^order := div_le_div_of_nonneg_left (by positivity)
        (by positivity) <| pow_le_pow_left₀ (by positivity) (by linarith) order
      _ = Z^(13*Lcap-tau*(order:ℝ)) := by
        rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_mul_natCast hz.le,←Real.rpow_sub hz]
        congr 1
        norm_num
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hZ
        have hh := div_lt_iff₀ htau |>.mp ho
        nlinarith
  apply hb.trans
  exact le_of_eq_of_le (by ring)
    <| mul_le_mul_of_nonneg_left hdecay <| by positivity

end
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

theorem full_second_rapid_correlated_tail (Lcap tau saving : ℝ)
    (hLcap : 0≤Lcap) (htau : 0<tau) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hc : ∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (F : Finset ι) (Ψ : Eis→*ℂ), (∀ a,‖Ψ a‖≤1) →
      ∀ (m c d : Eis),d≠0 → ∀ (Hcol : Finset ι→ℂ) (W : 𝒮ℂ)
      (Z B Y L : ℝ) (R : Finset ι→Finset ι→ℝ),
      1≤Z → 0≤B → 0<Y → 1≤L → Y≤Z^Lcap → Y⁻¹≤Z^Lcap → L≤Z^Lcap →
      (∀ U,‖Hcol U‖≤B) → (∀ U,Hcol U≠0 → primeProductNorm p U≤L) →
      (∀ G∈F.powerset,∀ E : G.powerset,correlatedSecondRadius p d G E.val L Y (Z^tau)≤R G E.val) →
      ‖secondSourceTail p hp hg hinj F Ψ m c d Hcol W Y
        fun G E=>childFrequencyBall (d*primeSubsetGenerator (spans p) E) <| R G E‖≤
      C*B^2*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W*Z^(-saving) := by
  obtain ⟨order,horder⟩ := choose_second_tail_order Lcap tau saving hLcap htau
  obtain ⟨s,Ct,hCt,htail⟩ := full_second_correlated_tail order
  refine ⟨s,4*128^4*Ct,by positivity,?_⟩
  intro ι _ p hp _ hg hinj hc F Ψ hΨ m c d hd Hcol W Z B Y L R hZ hB hY hL hy hyi hl hcol hsupp hR
  have he := htail p hp hg hinj hc F Ψ hΨ m c d hd Hcol W B Y (Z^tau) L R
    hB hY (Real.rpow_pos_of_pos (zero_lt_one.trans_le hZ) _).le hL hcol hsupp hR
  apply he.trans
  convert (horder Z Y L B (Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)
    hZ hY (zero_le_one.trans hL) hB (mul_nonneg hCt.le <| apply_nonneg _ _) hy hyi hl) using 1 ; ring

end OAI.SevenEighths.InverseMoment
