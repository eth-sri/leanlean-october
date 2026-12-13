module

public import OAI.NumberTheory.DirichletL.Descent.FirstLiveCaps
public import OAI.NumberTheory.DirichletL.Inversion.FirstGlobalCaps
public import OAI.NumberTheory.DirichletL.Descent.FirstRapidPhysicalTail

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstLiveCaps
open scoped Classical SchwartzMap
open InverseMoment InverseMomentFirstOriginalProfile ActualEisensteinCubic FirstPassCubeLabels
open SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι:Type*}[DecidableEq ι]
    (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
    (hcop:CoprimeSpans p)
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem original_live_norm_caps
    (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)(Y:ℝ)
    (β:EisIdeal→(ι→₀ℕ)→ℂ)(cutoff:CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (Ψ:Eis→*ℂ)(m:Eis)(mark:(ι→₀ℕ)→Finset ι→ℂ)(W:ℝ→ℂ)(Φ:𝒮ℂ)(K L B:ℝ)
    (hB:0≤B)(hQ:∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤B)
    (hlabels:∀I∈labels,I≠0)(hW:∀y,W y≠0→y≤L)(x:OriginalIndex ι)
    (hx:x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y)
    (j:FirstCommonIndex ι)
    (hn:sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K x j≠0):
    (∀i:Fin 6,originalNorms p x i≤(![L,L,L,L*B^2,B^2,Y]:Fin 6→ℝ) i) ∧
      primeProductNorm p j.2.1≤L ∧ InverseFirstGlobalCaps.jNorm p x.1≤B^2:=by
  obtain ⟨ha₁,ha₂,hcommon,hquot⟩:=original_live_profile_caps p hp hcop hg pool Q labels Y β cutoff Ψ m mark W Φ K L hW x hx j hn
  obtain ⟨ho,hfreq⟩:=Finset.mem_sigma.mp hx
  obtain ⟨hb,hC,hD⟩:=mem_firstOriginalOuter pool Q x.1 |>.mp ho
  obtain ⟨hf,hrow⟩:=mem_firstRetainedSource p labels x.1.1 Y x.2 |>.mp hfreq
  have hcube:=reopenedCubeFamily_cube_norms p Q B hQ x.1.1 hb
  have hsup:=cube_whole_support_dyad p hp x.1.1 B hB hcube.1 hcube.2
  have hdiv:primeProductNorm p x.1.2.2≤L*B^2:=by
    calc
      _ ≤ primeProductNorm p x.1.2.1*primeProductNorm p x.1.1.support :=
        le_trans (primeProductNorm_mono p hp <| Finset.mem_powerset.mp hD) <| by
        apply primeProductNorm_union_le_mul p hp _ _ |>.trans
        exact mul_le_mul_of_nonneg_left (primeProductNorm_mono p hp <| Finset.filter_subset _ _)
          (primeProductNorm_pos p hp _).le
      _≤_:=mul_le_mul hcommon hsup (primeProductNorm_pos p hp _).le
        <| primeProductNorm_pos p hp _ |>.le.trans hcommon
  have hactive:activeNorm p x≤B^2:=
    primeProductNorm_mono p hp (Finset.filter_subset _ _) |>.trans hsup
  have hE:=firstPhysicalMultiplier_ne_zero p hp x.1.1.support x.1.1.leftExponent x.1.1.rightExponent
    x.1.1.leftBit x.1.1.rightBit x.2.1 <| hlabels _ hf
  have hfreqnorm :=
    element_norm_le_of_dvd (mul_ne_zero hE (Finset.mem_erase.mp hrow).1) (dvd_mul_left x.2.2 _) |>.trans (mem_nonzeroChildFrequencyBall _ hE Y x.2.2 |>.mp hrow).2
  have hj:InverseFirstGlobalCaps.jNorm p x.1≤B^2:=by
    have hnorm:=element_norm_le_of_dvd
      (mul_ne_zero (primeProduct_ne_zero p hp _ _) <| primeProduct_ne_zero p hp _ _) <| jLabel_dvd_cube_product p x.1.1.support x.1.1.leftExponent x.1.1.rightExponent
        x.1.1.leftBit x.1.1.rightBit x.1.1.support_pos
    simp only [map_mul,norm_mul,mul_pow] at hnorm
    exact hnorm.trans <| mul_le_mul hcube.1 hcube.2 (sq_nonneg _) hB |>.trans_eq (pow_two B).symm
  refine ⟨?_,hquot,hj⟩
  intro i
  fin_cases i
  · exact ha₁
  · exact ha₂
  · exact hcommon
  · simpa [originalNorms,InverseMomentFirstChildWindows.sourceNorms,divisorElement,
      primeSubsetGenerator_norm_eq_productNorm] using hdiv
  · exact hactive
  · exact hfreqnorm

end OAI.SevenEighths.InverseMomentFirstLiveCaps

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseFirstGlobalCaps
open InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)
variable {ι:Type*}[DecidableEq ι]

def firstDyadicExponent (Z x:ℝ):ℝ:=dyadicExponent Z <| dyadIndex x

theorem first_dyadic_bounds (Z eta x:ℝ)(hZ:1<Z)(hbin:2≤Z^eta)(hx:1≤x):
    0≤firstDyadicExponent Z x ∧ Z^firstDyadicExponent Z x≤x ∧ x≤Z^(firstDyadicExponent Z x+eta):=by
  have hd:=dyadIndex_bounds x hx
  refine ⟨?_,(dyad_power_bounds Z eta x hZ hbin (dyadIndex x) ⟨hd.1,hd.2.le⟩)⟩
  apply Real.rpow_le_rpow_left_iff hZ |>.mp
  rw [Real.rpow_zero,firstDyadicExponent,rpow_dyadicExponent Z hZ]
  exact one_le_pow₀ (by norm_num : (1:ℝ)≤2)

variable (p:ι→Eis)

def firstDyadicRadius (b:CubeCoordinates ι)(C D:Finset ι)
    (Z M r ell V eta tau:ℝ):ℝ:=
  Z^(firstPhysicalHeight M r ell V (firstDyadicExponent Z <| primeProductNorm p D)
    (firstDyadicExponent Z <| primeProductNorm p C)
    (firstDyadicExponent Z <| ‖eisEmbedding <| jLabel p b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit‖^2)+12*eta+tau)

def firstDyadicPhysicalCutoff (b:CubeCoordinates ι)(C:Finset ι)(I:EisIdeal)
    (Z M r ell V eta tau:ℝ)(D:Finset ι):Finset Eis:=
  childFrequencyBall (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit I)
    <| firstDyadicRadius p b C D Z M r ell V eta tau

theorem first_dyadic_radius_global_cap (hp:∀i,p i≠0)[MaximalSpans p]
    (b:CubeCoordinates ι)(C D:Finset ι)
    (hD:D⊆C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit)
    (Z M r ell V eta tau Fmax:ℝ)(hZ:1<Z)(hbin:2≤Z^eta)(hM:0≤M)
    (hF:r+3*ell+V≤Fmax)
    (h₁:‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤Z^(ell+eta))
    (h₂:‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤Z^(ell+eta)):
    firstDyadicRadius p b C D Z M r ell V eta tau≤Z^(2*Fmax+15*eta+tau):=by
  have hz :=zero_lt_one.trans hZ
  have hC:=first_dyadic_bounds Z eta (primeProductNorm p C) hZ hbin <| primeProductNorm_ge_one p hp C
  have hd:=first_dyadic_bounds Z eta (primeProductNorm p D) hZ hbin <| primeProductNorm_ge_one p hp D
  have hj:=first_dyadic_bounds Z eta (‖eisEmbedding <| jLabel p b.support
    (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit‖^2) hZ hbin
    <| EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq _ <| primeProduct_ne_zero p hp _ _
  have hn:primeProductNorm p D≤Z^(firstDyadicExponent Z (primeProductNorm p C)+2*ell+3*eta):=by
    calc
      _ ≤ primeProductNorm p C*primeProductNorm p b.support :=
        le_trans (primeProductNorm_mono p hp hD) <| primeProductNorm_union_le_mul p hp _ _ |>.trans
          <| mul_le_mul_of_nonneg_left (primeProductNorm_mono p hp <| Finset.filter_subset _ _) (primeProductNorm_pos p hp _).le
      _ ≤ _ :=
        le_of_le_of_eq (mul_le_mul hC.2.2 (cube_whole_support_dyad p hp b (Z^(ell+eta)) (Real.rpow_nonneg hz.le _) h₁ h₂) (primeProductNorm_pos p hp _).le <| Real.rpow_nonneg hz.le _) <| by
        rw [←Real.rpow_natCast,←Real.rpow_mul hz.le,←Real.rpow_add hz]
        congr 1
        norm_num
        ring
  have hde:= Real.rpow_le_rpow_left_iff hZ |>.mp <| hd.2.1.trans hn
  unfold firstDyadicRadius firstPhysicalHeight
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  linarith [hC.1,hj.1]

end OAI.SevenEighths.InverseMoment
