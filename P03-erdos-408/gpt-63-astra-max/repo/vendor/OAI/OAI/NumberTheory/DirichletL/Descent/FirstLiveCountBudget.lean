module

public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicCell
public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileLiveCount

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstOriginalProfile

section
open scoped Classical SchwartzMap
open InverseMoment ActualEisensteinCubic SecondPassArithmetic InverseMomentFirstChildWindows
open InverseMomentFirstProfileUniform CompletedHeight
variable {ι : Type*} [DecidableEq ι]
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
variable (hcop : CoprimeSpans p)
variable (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

section
variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals) (β : EisIdeal→(ι→₀ℕ)→ℂ)
  (cutoff : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ) (Ψ : Eis→*ℂ) (m : Eis)
  (mark : (ι→₀ℕ)→Finset ι→ℂ) (om : 𝒮ℂ) (a b : ℝ) (ha : 0<a)
  (hsom : Function.support om⊆Set.Icc a b) (Φ : 𝒮ℂ) (K Y X theta : ℝ) (hX : 0<X)
include hX

theorem original_refined_cell_profile_identity
    (k : SourceIndex) (l : ℕ) (gate : FirstOriginalOuter ι→Prop) (s : Fin 9→ℝ) (hs : ∀i,0<s i)
    (hleft : s 0*s 2*s 5*s 7=X) (hright : s 1*s 2*s 5*s 8=X) :
    let source := refinedSource p pool Q labels β cutoff Y k gate
    (∑x∈source,∑j∈firstCommonIndices pool,commonSelector p (fun _=>1) l j.2.1*
      sourceSummand p hp hcop hg β cutoff Ψ m mark
        (fun y=>normTwistedSource om theta <| y/X) Φ K x j)=
    refinedCellRows p hp hcop hg pool Q labels β cutoff Ψ m mark k l gate
      (positiveSource (priorityLogWindow om a b ha hsom true) 1 <| -theta)
      (positiveSource (priorityLogWindow om a b ha hsom false) 1 theta) Φ K Y s := by
  intro source
  have he := original_family_profiles p hp hg source pool (fun _=>commonSelector p (fun _=>1) l)
    (coefficient p hp hcop hg Ψ m mark true) (coefficient p hp hcop hg Ψ m mark false)
    (weight p hp hcop hg β cutoff Ψ m) om a b ha hsom Φ
    (leftNorm p) (rightNorm p) (commonNorm p) (activeNorm p) K X theta
    (divisorElement p ·.1) (·.2.2) s hs
    (by intro x hx;have hh:=original_source_positive p hp pool Q labels Y x (Finset.mem_filter.mp <| refinedSource_subset p pool Q labels β cutoff Y k gate hx).1
        exact ⟨hh.1,hh.2.1,hh.2.2.1⟩) hX hleft hright
  change _=firstFamilyPhysicalRows p hg source pool _ _ _ _ _ _ Φ _ _ _ _ K _ _ s
  rw [←he]
  have hl := hleft.trans_ne <| ne_of_gt hX
  have hr := hright.trans_ne <| ne_of_gt hX
  simp only [firstFamilyPhysicalRows,firstBlockedPhysicalRows,sourceSummand,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro j hj
  simp only [firstNormProfile,mul_div_cancel₀ _ hl,mul_div_cancel₀ _ hr]
  ring

theorem original_retained_joint_profile_bound
    (reference : Fin 9→ℝ) (href : ∀i,0<reference i) :
    let source := firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y
    let W := fun y=>normTwistedSource om theta <| y/X
    let term := sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K
    ‖originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W Φ K Y cutoff reference‖≤
      ∑k∈liveJointKeys p source pool term,
        ‖refinedCellRows p hp hcop hg pool Q labels β cutoff Ψ m mark k.1 k.2.1 (labelGate p k.2.2)
          (positiveSource (priorityLogWindow om a b ha hsom true) 1 <| -theta)
          (positiveSource (priorityLogWindow om a b ha hsom false) 1 theta) Φ K Y <| physicalScales X k.1 k.2.1‖ := by
  intro source W term
  rw [original_retained_joint_partition p hp hcop hg pool Q labels β cutoff Ψ m mark W Φ K Y reference href]
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro k hk
  have hp₁ := physicalScales_products X k.1 k.2.1 |>.1
  rw [original_refined_cell_profile_identity p hp hcop hg pool Q labels β cutoff Ψ m mark om a b ha hsom
    Φ K Y X theta hX k.1 k.2.1 (labelGate p k.2.2) (physicalScales X k.1 k.2.1) (physicalScales_pos X hX k.1 k.2.1) hp₁ (physicalScales_products X k.1 k.2.1).2]

end
open FirstPassCubeLabels InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)

def liveNormCap (L B Y : ℝ) : ℝ := max Y <| max L <| max (L*B^2) <| B^2

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals) (Y : ℝ)
  (β : EisIdeal→(ι→₀ℕ)→ℂ) (cutoff : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ) (Ψ : Eis→*ℂ)
  (m : Eis) (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ)

theorem original_live_joint_card (K L B : ℝ)
    (hB : 0≤B) (hQ : ∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤B)
    (hlabels : ∀I∈labels,I≠0) (hW : ∀y,W y≠0→y≤L) :
    (liveJointKeys p
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y) pool
      <| sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K).card≤
        (dyadIndex (liveNormCap L B Y)+1)^8 := by
  apply liveJointKeys_card_of_norm_cap
  intro x hx j hj hn
  obtain ⟨h₁,h₂,h₃⟩ := InverseMomentFirstLiveCaps.original_live_norm_caps p hp hcop hg
    pool Q labels Y β cutoff Ψ m mark W Φ K L B hB hQ hlabels hW x hx j hn
  have hc : ∀i : Fin 6,(![L,L,L,L*B^2,B^2,Y] : Fin 6→ℝ) i≤liveNormCap L B Y := by
    intro i
    fin_cases i <;> simp [liveNormCap,le_max_iff]
  refine ⟨fun i=>⟨lt_of_lt_of_le zero_lt_one <| original_source_norms_ge_one p hp pool Q labels Y x hx i,h₁ i |>.trans <| hc i⟩,?_,?_⟩
  · exact ⟨primeProductNorm_pos p hp _,h₂.trans <| le_max_of_le_right <| le_max_left _ _⟩
  · refine ⟨lt_of_lt_of_le zero_lt_one <| element_norm_ge_one _ <| primeProduct_ne_zero p hp _ _,?_⟩
    exact h₃.trans <| le_max_of_le_right <| le_max_of_le_right <| le_max_right _ _

theorem original_twisted_live_joint_card (K b B X theta : ℝ)
    (hX : 0<X) (hB : 0≤B) (hQ : ∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤B)
    (hlabels : ∀I∈labels,I≠0) (hW : ∀y,W y≠0→y≤b) :
    (liveJointKeys p
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y) pool
      <| sourceSummand p hp hcop hg β cutoff Ψ m mark
        (fun y=>CompletedHeight.normTwistedSource W theta <| y/X) Φ K).card≤
        (dyadIndex (liveNormCap (b*X) B Y)+1)^8 := by
  apply original_live_joint_card p hp hcop hg pool Q labels Y β cutoff Ψ m mark _ Φ K (b*X) B hB hQ hlabels
  intro y hy
  exact div_le_iff₀ hX |>.mp <| hW _ <| by
    intro hz
    exact hy <| by simp [CompletedHeight.normTwistedSource,hz]

end
open scoped Classical SchwartzMap
open InverseMoment ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)

lemma liveNormCap_power_bound (b Lcap Z r ell F eta tau : ℝ)
    (_hb : 0 ≤ b) (hcap : 0 ≤ Lcap) (hZ : 2 ≤ Z)
    (hr : r ≤ Lcap) (hell : ell ≤ Lcap) (hF : 0 ≤ F) (hFcap : F ≤ Lcap)
    (heta : 0 ≤ eta) (heta1 : eta ≤ 1) (htau : 0 ≤ tau) (htau1 : tau ≤ 1) :
    1 ≤ liveNormCap (b*Z^r) (Z^(ell+eta)) (Z^(2*F+15*eta+tau)) ∧
    liveNormCap (b*Z^r) (Z^(ell+eta)) (Z^(2*F+15*eta+tau)) ≤
      max 1 b * Z^(3*Lcap+16) := by
  have hz : 0<Z := by linarith
  have hz1 : 1 ≤ Z := by linarith
  have hb1 : 1 ≤ max 1 b := le_max_left _ _
  have hbmax : b ≤ max 1 b := le_max_right _ _
  have hpow (a : ℝ) (ha : a ≤ 3*Lcap+16) :=
    Real.rpow_le_rpow_of_exponent_le hz1 ha |>.trans <| le_mul_of_one_le_left (Real.rpow_nonneg hz.le _) hb1
  have hsq : (Z^(ell+eta))^2=Z^(2*(ell+eta)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hz.le]
    congr 1
    ring
  refine ⟨Real.one_le_rpow hz1 (by linarith : 0 ≤ 2*F+15*eta+tau) |>.trans <| le_max_left _ _,?_⟩
  unfold liveNormCap
  apply max_le <| hpow _ <| by linarith
  apply max_le
  · gcongr <;> linarith
  apply max_le
  · rw [hsq,mul_assoc,←Real.rpow_add hz]
    exact mul_le_mul hbmax (Real.rpow_le_rpow_of_exponent_le hz1 <| by linarith)
      (Real.rpow_nonneg hz.le _) <| by linarith
  · grind

lemma dyadIndex_power_log_bound (b A : ℝ) (hb : 1 ≤ b) (hA : 0 ≤ A) :
    ∃ C : ℝ,0<C ∧ ∀ Z R : ℝ,2 ≤ Z → 1 ≤ R → R ≤ b*Z^A →
      ((dyadIndex R+1:ℕ):ℝ)^8 ≤ C*(1+Real.log Z)^8 := by
  let c := 1+Real.log b/Real.log 2+A/Real.log 2
  have hl2 : 0<Real.log 2 := Real.log_pos <| by norm_num
  have hcb := div_nonneg (Real.log_nonneg hb) hl2.le
  have hcA := div_nonneg hA hl2.le
  have hc : 0<c := by dsimp [c];linarith
  refine ⟨c^8,pow_pos hc _,?_⟩
  intro Z R hZ hR hbound
  have hz : 0<Z := by linarith
  have hr : 0<R := by linarith
  have hb0 : 0<b := by linarith
  have hlz : 0 ≤ Real.log Z := Real.log_nonneg <| by linarith
  have hf := Nat.floor_le <| Real.logb_nonneg (by norm_num : (1:ℝ)<2) hR
  have hl := Real.log_le_log hr hbound
  rw [Real.log_mul (ne_of_gt hb0) <| ne_of_gt <| Real.rpow_pos_of_pos hz _,Real.log_rpow hz] at hl
  have hstep : ((dyadIndex R+1:ℕ):ℝ) ≤ c*(1+Real.log Z) := by
    simp only [Nat.cast_add,Nat.cast_one,dyadIndex,Real.logb] at *
    have hd := div_le_div_of_nonneg_right hl hl2.le
    have hmul : 0 ≤ Real.log b/Real.log 2*Real.log Z := mul_nonneg hcb hlz
    dsimp [c]
    rw [show (Real.log b+A*Real.log Z)/Real.log 2=Real.log b/Real.log 2+A/Real.log 2*Real.log Z by ring] at hd
    nlinarith
  calc
    _ ≤ (c*(1+Real.log Z))^8 := pow_le_pow_left₀ (by positivity) hstep 8
    _= _ := by rw [mul_pow]

theorem live_joint_scalar_log_budget (b Lcap : ℝ) (hb : 0 ≤ b) (hcap : 0 ≤ Lcap) :
    ∃ C : ℝ,0<C ∧ ∀ Z r ell F eta tau : ℝ,2 ≤ Z → r ≤ Lcap → ell ≤ Lcap →
      0 ≤ F → F ≤ Lcap → 0 ≤ eta → eta ≤ 1 → 0 ≤ tau → tau ≤ 1 →
      ((dyadIndex (liveNormCap (b*Z^r) (Z^(ell+eta)) <| Z^(2*F+15*eta+tau))+1:ℕ):ℝ)^8 ≤
        C*(1+Real.log Z)^8 := by
  obtain ⟨C,hC,hcount⟩ := dyadIndex_power_log_bound (max 1 b) (3*Lcap+16) (le_max_left _ _) <| by linarith
  refine ⟨C,hC,?_⟩
  intro Z r ell F eta tau hZ hr hell hF hFcap heta heta1 htau htau1
  have hc := liveNormCap_power_bound b Lcap Z r ell F eta tau hb hcap hZ hr hell hF hFcap heta heta1 htau htau1
  bound

lemma log_eighth_small_power (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ Z : ℝ,1 ≤ Z → (1+Real.log Z)^8 ≤ C*Z^ε := by
  let δ := ε/8
  have hd : 0<δ := by dsimp [δ];positivity
  refine ⟨(1+1/δ)^8,by positivity,?_⟩
  intro Z hZ
  have hz : 0<Z := by linarith
  have h1 := Real.one_le_rpow hZ hd.le
  have hb : 1+Real.log Z ≤ (1+1/δ)*Z^δ := le_of_le_of_eq (add_le_add h1 <| Real.log_le_rpow_div hz.le hd) <| by ring
  exact le_of_le_of_eq (pow_le_pow_left₀ (by linarith [Real.log_nonneg hZ]) hb 8) <| by
      rw [mul_pow,show (Z^δ)^8=Z^ε by
        rw [←Real.rpow_natCast,←Real.rpow_mul hz.le]
        congr 1
        dsimp [δ]
        ring]

variable (b Lcap ε : ℝ) (hb : 0 ≤ b) (hcap : 0 ≤ Lcap) (hε : 0<ε)
include hb hcap hε

theorem live_joint_scalar_small_power :
    ∃ C : ℝ,0<C ∧ ∀ Z r ell F eta tau : ℝ,2 ≤ Z → r ≤ Lcap → ell ≤ Lcap →
      0 ≤ F → F ≤ Lcap → 0 ≤ eta → eta ≤ 1 → 0 ≤ tau → tau ≤ 1 →
      ((dyadIndex (liveNormCap (b*Z^r) (Z^(ell+eta)) <| Z^(2*F+15*eta+tau))+1:ℕ):ℝ)^8 ≤ C*Z^ε := by
  obtain ⟨C₁,hC₁,h₁⟩ := live_joint_scalar_log_budget b Lcap hb hcap
  obtain ⟨C₂,hC₂,h₂⟩ := log_eighth_small_power ε hε
  refine ⟨C₁*C₂,mul_pos hC₁ hC₂,?_⟩
  intro Z r ell F eta tau hZ hr hell hF hFcap heta heta1 htau htau1
  exact h₁ Z r ell F eta tau hZ hr hell hF hFcap heta heta1 htau htau1 |>.trans
    <| mul_le_mul_of_nonneg_left (h₂ Z <| by linarith) hC₁.le |>.trans_eq (mul_assoc _ _ _).symm

theorem original_live_joint_small_power :
    ∃ C : ℝ,0<C ∧ ∀{ι : Type*}[DecidableEq ι](p : ι → Eis)(hp : ∀i,p i≠0)
      [MaximalSpans p]
      (hcop : CoprimeSpans p)
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (pool : Finset ι)(Q : Finset (ι→₀ℕ))(labels : EisIdeals)
      (β : EisIdeal → (ι→₀ℕ) → ℂ)(cutoff : CubeCoordinates ι → Finset ι → EisIdeal → Finset ι → ℝ)
      (Ψ : Eis→*ℂ)(m : Eis)(mark : (ι→₀ℕ) → Finset ι → ℂ)(W : ℝ → ℂ)(Φ : 𝒮ℂ)
      (K Z r ell F eta tau theta : ℝ),
      2 ≤ Z → r ≤ Lcap → ell ≤ Lcap → 0 ≤ F → F ≤ Lcap → 0 ≤ eta → eta ≤ 1 → 0 ≤ tau → tau ≤ 1 →
      (∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2 ≤ Z^(ell+eta)) →
      (∀I∈labels,I≠0) → (∀y,W y≠0 → y ≤ b) →
      ((liveJointKeys p
        (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1)
          <| Z^(2*F+15*eta+tau)) pool
        <| sourceSummand p hp hcop hg β cutoff Ψ m mark
          (fun y=>CompletedHeight.normTwistedSource W theta <| y/Z^r) Φ K).card:ℝ) ≤ C*Z^ε := by
  obtain ⟨C,hC,hcount⟩ := live_joint_scalar_small_power b Lcap ε hb hcap hε
  refine ⟨C,hC,?_⟩
  intro ι _ p hp _ hcop hg pool Q labels β cutoff Ψ m mark W Φ K Z r ell F eta tau theta
    hZ hr hell hF hFcap heta heta1 htau htau1 hQ hlabels hW
  have hz : 0<Z := by linarith
  have he := original_twisted_live_joint_card p hp hcop hg pool Q labels (Z^(2*F+15*eta+tau))
    β cutoff Ψ m mark W Φ K b (Z^(ell+eta)) (Z^r) theta
    (Real.rpow_pos_of_pos hz _) (Real.rpow_nonneg hz.le _) hQ hlabels hW
  have he' : ((liveJointKeys p
        (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1)
          <| Z^(2*F+15*eta+tau)) pool
        <| sourceSummand p hp hcop hg β cutoff Ψ m mark
          (fun y=>CompletedHeight.normTwistedSource W theta <| y/Z^r) Φ K).card:ℝ) ≤
      (((dyadIndex <| liveNormCap (b*Z^r) (Z^(ell+eta)) <| Z^(2*F+15*eta+tau))+1:ℕ):ℝ)^8 := by exact_mod_cast he
  exact he'.trans <| hcount Z r ell F eta tau hZ hr hell hF hFcap heta heta1 htau htau1

end OAI.SevenEighths.InverseMomentFirstOriginalProfile
