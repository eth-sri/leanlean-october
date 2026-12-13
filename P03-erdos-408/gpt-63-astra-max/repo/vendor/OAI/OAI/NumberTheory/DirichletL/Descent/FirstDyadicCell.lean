module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileLiveSource
public import OAI.NumberTheory.DirichletL.Descent.OriginalCellPriority
public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicRadius

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstOriginalProfile

section
open scoped Classical SchwartzMap
open InverseMoment ActualEisensteinCubic SecondPassArithmetic InverseMomentFirstChildWindows
open InverseMomentFirstProfileUniform JointLogSeparation
variable {ι : Type*} [DecidableEq ι]

section
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
  (hinj : Function.Injective <| spans p) (pool : Finset ι) (Q : Finset (ι→₀ℕ))

def refinedChildEnergy (k : SourceIndex) (l : ℕ)
    (gate : FirstOriginalOuter ι→Prop) (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis) (mark : (ι→₀ℕ)→Finset ι→ℂ)
    (omega : ℝ→ℂ) (T t Y : ℝ) : ℝ :=
  ∑x∈refinedOuter p pool Q k gate,
    firstCanonicalSecondEnergy p hp hg hinj pool x.1 x.2.1 negative Ψ m (divisorElement p x)
      (mark <| if negative then x.1.rightExponent else x.1.leftExponent)
      (commonSelector p (fun _=>1) l) omega T t Y

def refinedCellRows (labels : EisIdeals)
    (β : EisIdeal→(ι→₀ℕ)→ℂ) (cutoff : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (Ψ : Eis→*ℂ) (m : Eis) (mark : (ι→₀ℕ)→Finset ι→ℂ)
    (k : SourceIndex) (l : ℕ) (gate : FirstOriginalOuter ι→Prop) (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ) (K Y : ℝ) (s : Fin 9→ℝ) : ℂ :=
  firstFamilyPhysicalRows p hg
    (refinedSource p pool Q labels β cutoff Y k gate)
    pool (fun _=>commonSelector p (fun _=>1) l)
    (coefficient p hp hcop hg Ψ m mark true) (coefficient p hp hcop hg Ψ m mark false)
    (weight p hp hcop hg β cutoff Ψ m) W₁ W₂ Φ
    (leftNorm p) (rightNorm p) (commonNorm p) (activeNorm p) K
    (fun x=>divisorElement p x.1) (fun x=>x.2.2) s

end

theorem original_refined_cell_physical_budget (g₁ g₂ Φ : 𝒮ℂ) (m₁ m₂ : ℝ)
    (hm₁ : 0≤m₁) (hm₂ : 0≤m₂)
    (hg₁ : Function.support g₁⊆Set.Icc (-m₁) m₁)
    (hg₂ : Function.support g₂⊆Set.Icc (-m₂) m₂) :
    ∃(omega₁ omega₂ : 𝒮ℂ)(lo hi : ℝ),0<lo ∧ lo≤hi ∧
      HasCompactSupport (omega₁ : ℝ→ℂ) ∧ HasCompactSupport (omega₂ : ℝ→ℂ) ∧
      tsupport (omega₁ : ℝ→ℂ)⊆Set.Icc lo hi ∧ tsupport (omega₂ : ℝ→ℂ)⊆Set.Icc lo hi ∧
    ∀(ε : ℝ),0<ε→∀(Aker J : ℕ),∃ Cprofile Kpush : ℝ,0≤Cprofile ∧ 0<Kpush ∧
    ∀{ι : Type*}[DecidableEq ι](p : ι→Eis)(hp : ∀i,p i≠0)[MaximalSpans p]
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (hcop : CoprimeSpans p)
      (_hc : ∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (_hpr : ∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals)
      (β : EisIdeal→(ι→₀ℕ)→ℂ) (cutoff : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
      (Ψ : Eis→*ℂ) (m : Eis) (mark : (ι→₀ℕ)→Finset ι→ℂ) (Γ Ysource Y : ℝ)
      (_hΨ : ∀u,‖Ψ u‖≤1) (_hΓ : 0≤Γ) (_hY : 0<Y)
      (_hsf : ∀I∈labels,Squarefree I) (_hn : ∀I∈labels,I≠0)
      (_hβ : ∀I∈labels,∀v∈Q,‖β I v‖≤Γ)
      (k : SourceIndex) (l : ℕ) (gate : FirstOriginalOuter ι→Prop)
      (_hcutoff : ∀x∈refinedOuter p pool Q k gate,∀I∈labels,cutoff x.1 x.2.1 I x.2.2≤Y)
      (T₁ T₂ K theta L : ℝ)
      (_hT₁ : 0<T₁) (_hT₂ : 0<T₂) (_hK : 0<K) (_hL : 0≤L)
      (Benergy Z M r ell V delta aa₁ aa₂ bb rr tq hh eta : ℝ)
      (_hB : 0≤Benergy) (_hZ : 0<Z)
      (_hscale : rawScales k l T₁ T₂=fun i=>Z^![aa₁,aa₂,bb,delta,rr,tq,hh,r-aa₁-bb-tq,r-aa₂-bb-tq] i)
      (_hLe : L=eta*Real.log Z)
      (_hleft : ∀z : Frequency×(Fin 9→ℝ),
        Z^firstKappa M r ell V delta aa₁ bb rr*Real.exp ((9/2:ℝ)*(eta*Real.log Z))*
          refinedChildEnergy p hp hg hinj pool Q k l gate true Ψ m mark omega₁ T₁
            (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7) Y≤
          Benergy*(tripleHeight J z.1*coordinateHeight J z.2))
      (_hright : ∀z : Frequency×(Fin 9→ℝ),
        Z^firstKappa M r ell V delta aa₂ bb rr*Real.exp ((9/2:ℝ)*(eta*Real.log Z))*
          refinedChildEnergy p hp hg hinj pool Q k l gate false Ψ m mark omega₂ T₂
            (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8) Y≤
          Benergy*(tripleHeight J z.1*coordinateHeight J z.2)),
      Z^(-r-2*ell-V)*Z^M*‖refinedCellRows p hp hcop hg pool Q labels β cutoff Ψ m mark k l gate
        (positiveSource g₁ 1 <| -theta) (positiveSource g₂ 1 theta) Φ K Ysource <| rawScales k l T₁ T₂‖≤
        Γ^2*Kpush*Y^ε*Benergy*(Cprofile*((1+‖-theta‖)^InverseClippingProfiles.momentOrder J*
          (1+‖theta‖)^InverseClippingProfiles.momentOrder J)/
          (1+K*rawScales k l T₁ T₂ 6/(rawScales k l T₁ T₂ 3*rawScales k l T₁ T₂ 4*
            rawScales k l T₁ T₂ 5^2*T₁*T₂))^Aker) := by
  obtain ⟨w₁,w₂,U,M₀,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,hM,hUc,hUs,hwin⟩ :=
    original_cell_windows g₁ g₂ m₁ m₂ 1 (fun _=>0) hm₁ hm₂ hg₁ hg₂ fun _=>le_rfl
  refine ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,?_⟩
  intro ε hε Aker J
  obtain ⟨Cprofile,Kpush,hC,hKp,he⟩ := actual_first_original_subset_physical_budget
    ε hε U g₁ g₂ Φ M₀ (fun _=>0) m₁ m₂ 1
    hM (fun _=>le_rfl) hUs hg₁ hg₂ Aker J
  refine ⟨Cprofile,Kpush,hC,hKp,?_⟩
  intro ι _ p hp _ hg hinj hcop hc hpr pool Q labels β cutoff Ψ m mark Γ Ysource Y hΨ hΓ hY hsf hn hβ
    k l gate hcutoff T₁ T₂ K theta L hT₁ hT₂ hK hL Benergy Z M r ell V delta aa₁ aa₂ bb rr tq hh eta hB hZ hscale hLe hleft hright
  let source := refinedSource p pool Q labels β cutoff Ysource k gate
  have hgates := hwin p hp hg pool Q labels Ysource (coefficient p hp hcop hg Ψ m mark true)
    (coefficient p hp hcop hg Ψ m mark false) k l T₁ T₂ (fun _=>0) 1 1 (-theta) theta
    hT₁ hT₂ (by simp) le_rfl le_rfl le_rfl le_rfl
  have hb := he p hp hg hinj hcop hc hpr pool (refinedOuter p pool Q k gate) (·.1) (·.2.1)
    Ψ Ψ m m (divisorElement p) (mark ·.1.rightExponent) (mark ·.1.leftExponent)
    (fun _=>commonSelector p (fun _=>1) l) (fun _=>labels) (firstOriginalWeight p β cutoff) (Γ^2) Y
    hΨ hΨ (sq_nonneg _) hY (fun _ _=>hsf) (fun _ _=>hn)
    (fun x hx=>original_weight_bound p pool Q labels β cutoff Γ Y hΓ hβ x <| original_outer_cell_subset p pool Q k (Finset.mem_filter.mp hx).1)
    w₁ w₂ (fun _=>0) 1 1 (-theta) theta (leftNorm p) (rightNorm p) (commonNorm p) (activeNorm p)
    K L hK (rawScales k l T₁ T₂) (rawScales_pos k l T₁ T₂ hT₁ hT₂)
    source (refined_source_radius p hp pool Q labels β cutoff Ysource Y k gate hn hcutoff)
    (fun x hx=>original_source_positive p hp pool Q labels Ysource x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    (by simp) le_rfl le_rfl le_rfl le_rfl hL
    (fun x hx=>hgates.1 x (Finset.mem_filter.mp hx).1)
    (fun x hx=>hgates.2.1 x (Finset.mem_filter.mp hx).1)
    (fun x hx=>hgates.2.2 x (Finset.mem_filter.mp hx).1)
    Benergy hB Z M r ell V delta aa₁ aa₂ bb rr tq hh eta hZ hscale hLe
    hleft
    hright
  assumption

end
open scoped Classical
open InverseMoment ActualEisensteinCubic InverseMomentFirstChildWindows InverseFirstGlobalParents
variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]

variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
  (hinj : Function.Injective <| spans p) (hc : ∀i,ringChar (Eis⧸⟮p i⟯)≠2)
  (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (selector : FirstOriginalOuter ι→Finset ι→ℂ)
  (k : SourceIndex) (l j : ℕ)

lemma refined_parent_source :
    globalParentSource (originalSubsetSource <| refinedOuter p pool Q k <| labelGate p j)
      pool (originalSelector fun x=>commonSelector p (selector x) l)=
      InverseFirstGlobalCaps.labelParentCell p pool Q selector k l j := by
  ext x
  rw [InverseFirstGlobalCaps.labelParentCell,Finset.mem_filter,InverseFirstGlobalCaps.mem_parentCell]
  simp only [globalParentSource,Finset.mem_biUnion,originalSubsetSource,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨y,⟨o,ho,rfl⟩,D,⟨hD,hs⟩,rfl⟩
    have ho' := Finset.mem_filter.mp ho
    refine ⟨⟨o,?_,D,hD,by simpa using hs,rfl⟩,?_⟩
    · simpa only [originalOuterCell_eq_caps] using ho'.1
    · exact ho'.2
  · rintro ⟨⟨o,ho,D,hD,hs,rfl⟩,hj⟩
    refine ⟨ofOriginal o,⟨o,?_,rfl⟩,D,⟨hD,by simpa using hs⟩,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · simpa only [originalOuterCell_eq_caps] using ho
    assumption

include hc in
theorem refined_child_priority
    (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis) (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (om : ℝ→ℂ) (X t Y : ℝ) (hY : 0<Y) :
    refinedChildEnergy p hp hg hinj pool Q k l (labelGate p j) negative Ψ m
      (fun v U=>primeMark slots lists a <| v.support∪U) om X t Y ≤
    globalPriorityOriginalEnergy p hg hp hinj
      (fun b=>if negative then b.rightExponent.support else b.leftExponent.support) pool
      (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k l j)
      (fun x=>(‖commonSelector p (fun _=>1) l x.quotientSupport‖:ℂ))
      negative Ψ m slots lists a om X t Y := by
  have he := original_subset_canonical_priority p hp hg hinj hc
    (refinedOuter p pool Q k <| labelGate p j) pool (fun _=>commonSelector p (fun _=>1) l)
    (fun b=>if negative then b.rightExponent.support else b.leftExponent.support)
    negative Ψ m slots lists a om X t Y hY
  rw [refined_parent_source] at he
  cases negative <;> simpa [refinedChildEnergy,divisorElement] using he

end OAI.SevenEighths.InverseMomentFirstOriginalProfile

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseFirstGlobalCaps
open InverseSecondSourceBlocks InverseMomentFirstChildWindows InverseMomentFirstOriginalProfile
open ConcreteTraceCRT (eisEmbedding)
variable {ι:Type*}[DecidableEq ι]
variable (p:ι→Eis)

def firstCellRadius (Z M r ell V eta tau:ℝ)(k:SourceIndex)(j:ℕ):ℝ:=
  Z^(firstPhysicalHeight M r ell V (dyadicExponent Z <| k 3)
    (dyadicExponent Z <| k 2) (dyadicExponent Z j)+12*eta+tau)

variable (pool:Finset ι) (Q:Finset (ι→₀ℕ)) (k:SourceIndex) (j:ℕ)

theorem first_dyadic_radius_cell (x:FirstOriginalOuter ι)
    (hx:x∈refinedOuter p pool Q k (labelGate p j))
    (Z M r ell V eta tau:ℝ):
    firstDyadicRadius p x.1 x.2.1 x.2.2 Z M r ell V eta tau=
      firstCellRadius Z M r ell V eta tau k j:=by
  rw [refinedOuter_label] at hx
  obtain ⟨hx,hj⟩:=Finset.mem_filter.mp hx
  have hg :=Finset.mem_filter.mp hx |>.2
  have hC:=hg 2
  have hD:=hg 3
  change dyadIndex (primeProductNorm p x.2.1)=k 2 at hC
  change dyadIndex (‖eisEmbedding <| primeSubsetGenerator (spans p) x.2.2‖^2)=k 3 at hD
  rw [primeSubsetGenerator_norm_eq_productNorm] at hD
  unfold firstDyadicRadius firstCellRadius firstDyadicExponent
  rw [hD,hC]
  change dyadIndex (‖eisEmbedding <| jLabel p x.1.support
    (fun i=>x.1.leftExponent i+x.1.rightExponent i) x.1.leftBit x.1.rightBit‖^2)=j at hj
  rw [hj]

theorem first_dyadic_refined_cutoff (Z M r ell V eta tau:ℝ):
    ∀x∈refinedOuter p pool Q k <| labelGate p j,∀_I:EisIdeal,
      firstDyadicRadius p x.1 x.2.1 x.2.2 Z M r ell V eta tau≤
        firstCellRadius Z M r ell V eta tau k j:=fun x hx I => first_dyadic_radius_cell p pool Q k j x hx Z M r ell V eta tau |>.le

end OAI.SevenEighths.InverseMoment
