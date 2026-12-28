module

public import OAI.NumberTheory.DirichletL.GaussSum.ReflectedBranches

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal Set

open scoped Topology Classical ContDiff

section

open scoped Manifold

lemma kernelCompact_smooth_cutoff (K) (hK : IsCompact K) :
    ∃χ : KernelQuotient→ℝ,ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ χ ∧
      HasCompactSupport χ ∧ (∀q∈K,χ=ᶠ[𝓝 q] fun _ => 1) ∧ ∀q,χ q∈Set.Icc 0 1 := by
  obtain ⟨J,hJ,hKJ⟩ := exists_compact_superset hK
  obtain ⟨χ,hχone,hχzero,hχrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,SpatialCoordinates) hK.isClosed hKJ (n := (⊤))
  refine ⟨χ,χ.contMDiff,?_,?_,hχrange⟩
  · apply HasCompactSupport.of_support_subset_isCompact hJ
    intro q hq
    by_contra hn
    exact hq (hχzero q hn)
  · intro q hq
    exact hχone.filter_mono (nhds_le_nhdsSet hq)

end

section

open scoped MatrixGroups

section
variable (M : SL(2,ActualEisensteinCubic.O))

lemma integral_upper_triangular_height_all
    (hc : M 1 0=0) (w) :
    hyperbolicHeight (integralComplexMatrix M • w)=hyperbolicHeight w := by
  obtain ⟨z,v,hv,rfl⟩ := upperPoint_surjective w
  rw [integral_upper_triangular_height M hc,hyperbolicHeight_upperPoint]

def fullMatrixHeight (w)  :=
  hyperbolicHeight (integralComplexMatrix M • w)

end

def fullCuspHeightRelation  := Setoid.ker fullMatrixHeight

abbrev FullCuspClasses := Quotient fullCuspHeightRelation

def fullCuspOf (M : SL(2,ActualEisensteinCubic.O)) : FullCuspClasses := Quotient.mk _ M

def fullCuspHeight : FullCuspClasses→HyperbolicSpace→ℝ :=
  Quotient.lift fullMatrixHeight (fun _ _ h => h)

lemma fullCuspHeight_of (M) (w) :
    fullCuspHeight (fullCuspOf M) w=fullMatrixHeight M w := rfl

lemma fullCuspHeight_continuous (x) : Continuous (fullCuspHeight x) := by
  induction x using Quotient.inductionOn with
  | _ M => exact hyperbolicHeight_continuous.comp (continuous_hyperbolic_action (integralComplexMatrix M))

section
variable (M N : SL(2,ActualEisensteinCubic.O))

lemma fullMatrixHeight_eq_of_lower_zero
    (h : (M*N⁻¹) 1 0=0) : fullMatrixHeight M=fullMatrixHeight N := by
  funext w
  simpa only [fullMatrixHeight,map_mul,map_inv,mul_smul,inv_smul_smul] using integral_upper_triangular_height_all (M*N⁻¹) h (integralComplexMatrix N • w)

lemma fullCuspOf_eq_iff :
    fullCuspOf M=fullCuspOf N ↔ (M*N⁻¹) 1 0=0 := by
  constructor
  · intro h
    by_contra hc
    let w := upperPoint 0 2 (by norm_num)
    have hh := congrFun (Quotient.exact h) (integralComplexMatrix N⁻¹ • w)
    have hp := integral_hyperbolicHeight_mul_le_one (M*N⁻¹) hc w
    change hyperbolicHeight (integralComplexMatrix M • integralComplexMatrix N⁻¹ • w)=
      hyperbolicHeight (integralComplexMatrix N • integralComplexMatrix N⁻¹ • w) at hh
    simp only [map_inv,smul_inv_smul] at hh
    simp only [map_mul,map_inv,mul_smul] at hp
    rw [hh,hyperbolicHeight_upperPoint _ _ _] at hp
    norm_num at hp
  · intro h
    exact Quotient.sound (fullMatrixHeight_eq_of_lower_zero M N h)

end

def fullCuspTranslate (M : SL(2,ActualEisensteinCubic.O)) : FullCuspClasses→FullCuspClasses :=
  Quotient.map (fun N => N*M) (by
    intro N P h
    change fullMatrixHeight (N*M)=fullMatrixHeight (P*M)
    funext w
    have hh := congrFun h (integralComplexMatrix M • w)
    simpa only [fullMatrixHeight,map_mul,mul_smul] using hh)

lemma fullCuspTranslate_mul (M N) (x) :
    fullCuspTranslate N (fullCuspTranslate M x)=fullCuspTranslate (M*N) x := by
  induction x using Quotient.inductionOn with
  | _ P => change fullCuspOf (P*M *N)=fullCuspOf (P*(M*N)); grind

lemma fullCuspTranslate_one (x) : fullCuspTranslate 1 x=x := by
  induction x using Quotient.inductionOn with
  | _ P => change fullCuspOf (P*1)=fullCuspOf P; simp

section
variable (M : SL(2,ActualEisensteinCubic.O))

def fullCuspRightEquiv : FullCuspClasses≃FullCuspClasses where
  toFun := fullCuspTranslate M
  invFun := fullCuspTranslate M⁻¹
  left_inv x := by rw [fullCuspTranslate_mul,mul_inv_cancel,fullCuspTranslate_one]
  right_inv x := by rw [fullCuspTranslate_mul,inv_mul_cancel,fullCuspTranslate_one]

lemma fullCuspHeight_translate (x)
    (w) :
    fullCuspHeight (fullCuspRightEquiv M x) w=fullCuspHeight x (integralComplexMatrix M • w) := by
  induction x using Quotient.inductionOn with
  | _ N => change fullMatrixHeight (N*M) w=fullMatrixHeight N (integralComplexMatrix M • w)
           simp only [fullMatrixHeight,map_mul,mul_smul]

end

lemma fullCuspHeight_high_unique (w) (x y)
    (hx : 1<fullCuspHeight x w) (hy : 1<fullCuspHeight y w) : x=y := by
  induction x using Quotient.inductionOn with
  | _ M =>
    induction y using Quotient.inductionOn with
    | _ N =>
      apply (fullCuspOf_eq_iff M N).mpr
      by_contra hc
      have hp := integral_hyperbolicHeight_mul_le_one (M*N⁻¹) hc (integralComplexMatrix N • w)
      simp only [map_mul,map_inv,mul_smul,inv_smul_smul] at hp
      change 1<fullMatrixHeight M w at hx
      change 1<fullMatrixHeight N w at hy
      change fullMatrixHeight M w*fullMatrixHeight N w≤1 at hp
      nlinarith

variable (F : ℝ→ℝ)

lemma fullCusp_profile_finite (hF : ∀v≤1,F v=0) (w) :
    Function.HasFiniteSupport (fun x => F (fullCuspHeight x w)) := by
  have hs : Set.Subsingleton {x : FullCuspClasses | 1<fullCuspHeight x w} :=
    fun x hx y hy => fullCuspHeight_high_unique w x y hx hy
  apply hs.finite.subset
  intro x hx
  by_contra hn
  exact hx (hF _ (le_of_not_gt hn))

def fullCuspProfileSum (w)  :=
  ∑'x : FullCuspClasses,F (fullCuspHeight x w)

lemma fullCuspProfileSum_summable (hF : ∀v≤1,F v=0) (w) :
    Summable (fun x => F (fullCuspHeight x w)) :=
  summable_of_hasFiniteSupport (fullCusp_profile_finite F hF w)

lemma fullCuspProfileSum_invariant (M : SL(2,ActualEisensteinCubic.O)) (w) :
    fullCuspProfileSum F (integralComplexMatrix M • w)=fullCuspProfileSum F w := by
  unfold fullCuspProfileSum
  simp only [←fullCuspHeight_translate M]
  exact (fullCuspRightEquiv M).tsum_eq (fun x : FullCuspClasses => F (fullCuspHeight x w))

lemma fullCuspProfileSum_eq_single (hF : ∀v≤1,F v=0)
    (w) (x) (hx : 1<fullCuspHeight x w) :
    fullCuspProfileSum F w=F (fullCuspHeight x w) := by
  apply tsum_eq_single x
  grind [fullCuspHeight_high_unique]

end

section

open scoped MatrixGroups

variable (a b : ℝ)

def cuspBarrierProfile (v)  := cuspTransition a b v*(v-1)

lemma cuspBarrierProfile_smooth : ContDiff ℝ ∞ (cuspBarrierProfile a b) :=
  (cuspTransition_contDiff a b).mul (contDiff_id.sub contDiff_const)

lemma cuspBarrierProfile_zero (hab : a<b) (v) (hv : v≤a) :
    cuspBarrierProfile a b v=0 := by
  rw [cuspBarrierProfile,cuspTransition_zero a b v hab hv,zero_mul]

lemma cuspBarrierProfile_nonneg (ha : 1≤a) (hab : a<b) (v) :
    0≤cuspBarrierProfile a b v := by
  by_cases hv : v≤a
  · rw [cuspBarrierProfile_zero a b hab v hv]
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (ha.trans (le_of_not_ge hv)))

def cuspBarrier (w)  :=
  1+fullCuspProfileSum (cuspBarrierProfile a b) w

lemma cuspBarrier_one_le (ha : 1≤a) (hab : a<b) (w) :
    1≤cuspBarrier a b w := le_add_of_nonneg_right (tsum_nonneg (fun x => cuspBarrierProfile_nonneg a b ha hab _))

lemma cuspBarrier_invariant (M : SL(2,ActualEisensteinCubic.O)) (w) :
    cuspBarrier a b (integralComplexMatrix M • w)=cuspBarrier a b w := by
  rw [cuspBarrier,cuspBarrier,fullCuspProfileSum_invariant]

theorem cuspBarrier_high (ha : 1≤a) (hab : a<b)
    (M : SL(2,ActualEisensteinCubic.O)) (z) (v) (hv : 0<v) (hbv : b<v) :
    cuspBarrier a b (integralComplexMatrix M • upperPoint z v hv)=v := by
  rw [cuspBarrier_invariant]
  have hx : fullCuspHeight (fullCuspOf 1) (upperPoint z v hv)=v := by
    simp only [fullCuspHeight_of,fullMatrixHeight,map_one,one_smul,hyperbolicHeight_upperPoint]
  rw [cuspBarrier,fullCuspProfileSum_eq_single _
    (fun y hy => cuspBarrierProfile_zero a b hab y (hy.trans ha)) _ (fullCuspOf 1)
      (by linarith),hx,cuspBarrierProfile,cuspTransition_one a b v hab hbv.le,one_mul]
  ring

def kernelQuotientBarrier : KernelQuotient→ℝ :=
  Quotient.lift (cuspBarrier a b) (by
    rintro w u ⟨M,hM⟩
    rw [←hM]
    exact (cuspBarrier_invariant a b (M:SL(2,ActualEisensteinCubic.O)) w).symm)

variable (ha : 1≤a) (hab : a<b)
include ha hab

lemma kernelQuotientBarrier_one_le (q) :
    1≤kernelQuotientBarrier a b q := by
  induction q using Quotient.inductionOn with
  | _ w => exact cuspBarrier_one_le a b ha hab w

lemma kernelQuotientBarrier_fordCusp
    (M) (p) (hp : b<p.1.2) :
    kernelQuotientBarrier a b (fordOrbitChart globalKubotaKernel M p)=p.1.2 :=
  cuspBarrier_high a b ha hab M⁻¹ p.1.1 p.1.2 p.2 hp

end

section

open scoped MatrixGroups

lemma principal_high_locally_finite (w) :
    ∃U : Set HyperbolicSpace,IsOpen U ∧ w∈U ∧ ∃T : Finset CuspCosets,
      ∀z∈U,∀x∉T,cosetHeight x z<1 := by
  obtain ⟨U,hU,hw,T,hT⟩ := locally_finite_high_rows (hyperbolicSpatialCoordinates w)
    (hyperbolicSpatialCoordinates_positive w)
  refine ⟨hyperbolicSpatialCoordinates ⁻¹' U,hU.preimage hyperbolicSpatialCoordinates_continuous,
    hw,T,?_⟩
  intro z hz x hx
  have hh := (hT _ hz).2 x hx
  rwa [←cosetHeight_upperPoint_rowHeight x _ (hyperbolicSpatialCoordinates_positive z),
    hyperbolicSpatialCoordinates_reconstruct] at hh

section
variable (r : SL(2,ActualEisensteinCubic.O))

def fullCuspFromPrincipal : CuspCosets→FullCuspClasses :=
  Quotient.lift (fun N : CubicKubota.levelThree => fullCuspOf ((N:SL(2,ActualEisensteinCubic.O))*r⁻¹)) (by
    intro N P h
    apply Quotient.sound
    funext w
    have he : cosetOf N=cosetOf P := Quotient.sound h
    have hh := congrArg (fun x => cosetHeight x (integralComplexMatrix r⁻¹ • w)) he
    simpa only [cosetHeight_cosetOf,fullMatrixHeight,map_mul,mul_smul,integralComplexMatrix_levelThree] using hh)

lemma fullCuspFromPrincipal_height (x)
    (w) :
    fullCuspHeight (fullCuspFromPrincipal r x) w=cosetHeight x (integralComplexMatrix r⁻¹ • w) := by
  induction x using Quotient.inductionOn with
  | _ N =>
    change fullMatrixHeight (N*r⁻¹) w=cosetHeight (cosetOf N) _
    simp only [fullMatrixHeight,cosetHeight_cosetOf,map_mul,mul_smul,integralComplexMatrix_levelThree]

end

lemma fullCusp_finite_principal_cover :
    ∃S : Finset (SL(2,ActualEisensteinCubic.O)),∀x : FullCuspClasses,
      ∃r∈S,∃y : CuspCosets,fullCuspFromPrincipal r y=x := by
  let : CubicKubota.levelThree.FiniteIndex := levelThree_finiteIndex
  obtain ⟨S,hS⟩ := finite_right_representatives CubicKubota.levelThree
  refine ⟨S,fun x => ?_⟩
  induction x using Quotient.inductionOn with
  | _ M =>
    obtain ⟨r,hr,hM⟩ := hS M⁻¹
    refine ⟨r,hr,cosetOf ⟨M*r,by simpa  using CubicKubota.levelThree.inv_mem hM⟩,?_⟩
    change fullCuspOf (M*r *r⁻¹)=fullCuspOf M
    simp

lemma full_high_locally_finite (w) :
    ∃U : Set HyperbolicSpace,IsOpen U ∧ w∈U ∧ ∃T : Finset FullCuspClasses,
      ∀z∈U,∀x∉T,fullCuspHeight x z<1 := by
  obtain ⟨S,hS⟩ := fullCusp_finite_principal_cover
  choose U hU hw T hT using fun r => principal_high_locally_finite _
  let V : Set HyperbolicSpace := ⋂r : S,(fun z => integralComplexMatrix r.1⁻¹ • z) ⁻¹' U r
  let B : Finset FullCuspClasses := Finset.univ.biUnion (fun r => (T r).image (fullCuspFromPrincipal r.1))
  refine ⟨V,isOpen_iInter_of_finite (fun r => (hU r).preimage (continuous_hyperbolic_action _)), Set.mem_iInter.mpr hw,B,?_⟩
  · intro z hz x hx
    obtain ⟨r,hr,y,hxy⟩ := hS x
    let i : S := ⟨r,hr⟩
    rw [←hxy,fullCuspFromPrincipal_height]
    exact hT i _ (Set.mem_iInter.mp hz i) y (by grind)

section
variable (F : ℝ→ℝ) (hF : ∀v≤1,F v=0)
include hF

lemma fullCuspProfileSum_locally_finite (w) :
    ∃T,fullCuspProfileSum F =ᶠ[𝓝 w]
      fun z => ∑x∈T,F (fullCuspHeight x z) := by
  obtain ⟨U,hU,hw,T,hT⟩ := full_high_locally_finite w
  refine ⟨T,?_⟩
  filter_upwards [hU.mem_nhds hw] with z hz
  apply tsum_eq_sum
  grind

lemma fullCuspProfileSum_continuous (hFc : Continuous F) :
    Continuous (fullCuspProfileSum F) := by
  rw [continuous_iff_continuousAt]
  intro w
  obtain ⟨T,hT⟩ := fullCuspProfileSum_locally_finite F hF w
  apply ContinuousAt.congr _ hT.symm
  exact (continuous_finsetSum T (fun x hx => hFc.comp (fullCuspHeight_continuous x))).continuousAt

end

lemma cuspBarrier_continuous (a b) (ha : 1≤a) (hab : a<b) :
    Continuous (cuspBarrier a b) :=
  continuous_const.add (fullCuspProfileSum_continuous _
    (fun v hv => cuspBarrierProfile_zero a b hab v (hv.trans ha)) (cuspBarrierProfile_smooth a b).continuous)

end

section

open scoped Manifold

lemma fullCuspHeight_chart_contDiffAt (x) (p)
    (hp : p∈hyperbolicSpatialChart.target) :
    ContDiffAt ℝ ∞ (fun q => fullCuspHeight x (hyperbolicSpatialChart.symm q)) p := by
  induction x using Quotient.inductionOn with
  | _ M =>
    apply ((contDiff_apply ℝ ℝ 2).contDiffAt.comp p
          (mobiusSpatial_contDiffAt _ p (hyperbolicSpatialChart_target_positive hp))).congr_of_eventuallyEq
    filter_upwards [hyperbolicSpatialChart.open_target.mem_nhds hp] with q hq
    rw [hyperbolicSpatialChart_symm_eq hq]
    exact congrArg (fun r => r 2)
      (mobiusSpatial_coordinates (integralComplexMatrix M) q
        (hyperbolicSpatialChart_target_positive hq))

lemma fullCuspProfileSum_chart_contDiffAt (F) (hF : ∀v≤1,F v=0)
    (hFc : ContDiff ℝ ∞ F) (p) (hp : p∈hyperbolicSpatialChart.target) :
    ContDiffAt ℝ ∞ (fun q => fullCuspProfileSum F (hyperbolicSpatialChart.symm q)) p := by
  obtain ⟨T,hT⟩ := fullCuspProfileSum_locally_finite F hF _
  apply ContDiffAt.congr_of_eventuallyEq _ (hT.comp_tendsto (hyperbolicSpatialChart.continuousAt_symm hp))
  exact ContDiffAt.sum (fun x hx => hFc.contDiffAt.comp p
    (fullCuspHeight_chart_contDiffAt x p hp))

variable (a b : ℝ) (ha : 1≤a) (hab : a<b)
include ha hab

lemma cuspBarrier_chart_contDiffAt
    (p) (hp : p∈hyperbolicSpatialChart.target) :
    ContDiffAt ℝ ∞ (fun q => cuspBarrier a b (hyperbolicSpatialChart.symm q)) p :=
  contDiffAt_const.add (fullCuspProfileSum_chart_contDiffAt _
    (fun v hv => cuspBarrierProfile_zero a b hab v (hv.trans ha))
    (cuspBarrierProfile_smooth a b) p hp)

lemma kernelQuotientBarrier_continuous :
    Continuous (kernelQuotientBarrier a b) :=
  (cuspBarrier_continuous a b ha hab).quotient_lift _

lemma kernelQuotientBarrier_contMDiff :
    ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ (kernelQuotientBarrier a b) := by
  intro q
  rw [contMDiffAt_iff]
  refine ⟨(kernelQuotientBarrier_continuous a b ha hab).continuousAt,?_⟩
  have hq : q∈(kernelQuotientChart q).source := mem_chart_source SpatialCoordinates q
  simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,Set.range_id,
    chartAt_self_eq,kernelSpatial_chartAt,OpenPartialHomeomorph.refl_apply,Function.comp_def,id_eq] using ((show (fun p => kernelQuotientBarrier a b ((kernelQuotientChart q).symm p))= fun p => cuspBarrier a b (hyperbolicSpatialChart.symm p) by
        funext p
        rw [kernelQuotientChart_symm]
        rfl).symm ▸ cuspBarrier_chart_contDiffAt a b ha hab _ (((kernelQuotientChart q).map_source hq).1)).contDiffWithinAt (s := Set.univ)

lemma cuspBarrier_euclidean_contDiffAt
    (p) (hp : 0<p 2) :
    ContDiffAt ℝ ∞ (fun q => cuspBarrier a b (euclideanToHyperbolic q)) p :=
  (((kernelQuotientBarrier_contMDiff a b ha hab).comp kernelProjection_contMDiff)
    (euclideanToHyperbolic p) |>.comp p (euclideanToHyperbolic_contMDiffAt p hp)).contDiffAt

end

open scoped MatrixGroups

def positiveHeightLaplacian (F) (v : ℝ)  :=
  v*deriv F v-v^2*deriv (deriv F) v

def cuspBarrierDefectProfile (a b v)  :=
  positiveHeightLaplacian (cuspBarrierProfile a b) v-cuspBarrierProfile a b v

lemma positiveHeightLaplacian_smooth (F) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (positiveHeightLaplacian F) := by
  have hD : ContDiff ℝ ∞ (deriv F) := by fun_prop
  exact (contDiff_id.mul hD).sub ((contDiff_id.pow 2).mul ((contDiff_infty_iff_deriv.mp hD).2))

section
variable (a b : ℝ)

lemma cuspBarrierDefectProfile_smooth :
    ContDiff ℝ ∞ (cuspBarrierDefectProfile a b) :=
  (positiveHeightLaplacian_smooth _ (cuspBarrierProfile_smooth a b)).sub
    (cuspBarrierProfile_smooth a b)

section
variable (v : ℝ) (hab : a<b)
include hab

lemma cuspBarrierDefectProfile_zero (hv : v<a) :
    cuspBarrierDefectProfile a b v=0 := by
  have he : cuspBarrierProfile a b =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hv] with x hx
    exact cuspBarrierProfile_zero a b hab x hx.le
  have hd := he.deriv_eq
  simp only [deriv_const] at hd
  simp only [cuspBarrierDefectProfile,positiveHeightLaplacian,he.eq_of_nhds,hd,by simpa  using he.deriv.deriv_eq,mul_zero,sub_zero]

lemma cuspBarrierDefectProfile_one (hv : b<v) :
    cuspBarrierDefectProfile a b v=1 := by
  have he : cuspBarrierProfile a b =ᶠ[𝓝 v] fun x => x-1 := by
    filter_upwards [Ioi_mem_nhds hv] with x hx
    rw [cuspBarrierProfile,cuspTransition_one a b x hab hx.le,one_mul]
  have hd := he.deriv_eq
  simp only [deriv_sub_const,deriv_id''] at hd
  simp only [cuspBarrierDefectProfile,positiveHeightLaplacian,he.eq_of_nhds,hd,by simpa  using he.deriv.deriv_eq]
  ring

end

def cuspBarrierDefect (w)  :=
  -1+fullCuspProfileSum (cuspBarrierDefectProfile a b) w

lemma cuspBarrierDefect_invariant (M : SL(2,ActualEisensteinCubic.O))
    (w) :
    cuspBarrierDefect a b (integralComplexMatrix M • w)=cuspBarrierDefect a b w := by
  rw [cuspBarrierDefect,cuspBarrierDefect,fullCuspProfileSum_invariant]

lemma cuspBarrierDefect_high (ha : 1<a) (hab : a<b)
    (M : SL(2,ActualEisensteinCubic.O)) (z) (v) (hv : 0<v) (hbv : b<v) :
    cuspBarrierDefect a b (integralComplexMatrix M • upperPoint z v hv)=0 := by
  rw [cuspBarrierDefect_invariant]
  have hx : fullCuspHeight (fullCuspOf 1) (upperPoint z v hv)=v := by
    simp only [fullCuspHeight_of,fullMatrixHeight,map_one,one_smul,hyperbolicHeight_upperPoint]
  rw [cuspBarrierDefect,fullCuspProfileSum_eq_single _
    (fun y hy => cuspBarrierDefectProfile_zero a b y hab (hy.trans_lt ha)) _ (fullCuspOf 1)
      (by linarith),hx,cuspBarrierDefectProfile_one a b v hab hbv]
  ring

def kernelQuotientBarrierDefect : KernelQuotient→ℝ :=
  Quotient.lift (cuspBarrierDefect a b) (by
    rintro w u ⟨M,hM⟩
    rw [←hM]
    exact (cuspBarrierDefect_invariant a b (M:SL(2,ActualEisensteinCubic.O)) w).symm)

section
variable (ha : 1<a) (hab : a<b)
include ha hab

lemma kernelQuotientBarrierDefect_hasCompactSupport :
    HasCompactSupport (kernelQuotientBarrierDefect a b) := by
  obtain ⟨S,hS⟩ := globalKubotaKernel_compact_core_cusp_cover
  obtain ⟨hcompact,hcover⟩ := hS b
  apply HasCompactSupport.of_support_subset_isCompact hcompact
  intro q hq
  rcases show q∈compactFordCore globalKubotaKernel S b ∪ ⋃r∈S,fordCuspTail globalKubotaKernel r b by grind with hcore | htail
  · exact hcore
  · exfalso
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp htail
    obtain ⟨hrS,htail⟩ := Set.mem_iUnion.mp hr
    obtain ⟨p,hp,rfl⟩ := htail
    exact hq (cuspBarrierDefect_high a b ha hab r⁻¹ p.1.1 p.1.2 p.2 hp.2.2)

lemma kernelQuotientBarrierDefect_continuous :
    Continuous (kernelQuotientBarrierDefect a b) := by
  apply Continuous.quotient_lift
  exact continuous_const.add (fullCuspProfileSum_continuous _
    (fun v hv => cuspBarrierDefectProfile_zero a b v hab (hv.trans_lt ha))
    (cuspBarrierDefectProfile_smooth a b).continuous)

end

end

section
variable (x : FullCuspClasses)

def fullCuspRow  :=
  complexBottomRow (integralComplexMatrix x.out)

lemma fullCuspRow_ne_zero : fullCuspRow x≠0 :=
  complexBottomRow_ne_zero _

lemma fullCuspRow_height (p) (hp : 0<p 2) :
    rowHeight (fullCuspRow x) p=fullCuspHeight x (upperPoint (spatialHorizontal p) (p 2) hp) := by
  conv_rhs => rw [←show fullCuspOf x.out=x from Quotient.out_eq x]
  rw [fullCuspHeight_of,fullMatrixHeight,hyperbolicHeight_action_upperPoint, rowHeight_eq_transformedHeight]
  simp only [transformedHeight,heightDenominator,fullCuspRow,complexBottomRow,spatialHorizontal]

end

section
variable (F : ℝ→ℝ) (p : SpatialCoordinates)

def fullCuspProfileField  :=
  ∑'x : FullCuspClasses,F (rowHeight (fullCuspRow x) p)

lemma fullCuspProfileField_eq (hp : 0<p 2) :
    fullCuspProfileField F p=fullCuspProfileSum F (upperPoint (spatialHorizontal p) (p 2) hp) := by
  simp only [fullCuspProfileField,fullCuspProfileSum,fullCuspRow_height _ p hp]

end

lemma fullCuspRows_locally_finite (p) (hp : 0<p 2) :
    ∃T : Finset FullCuspClasses,∀ᶠq in 𝓝 p,∀x∉T,rowHeight (fullCuspRow x) q<1 := by
  let w := upperPoint (spatialHorizontal p) (p 2) hp
  obtain ⟨U,hU,hw,T,hT⟩ := full_high_locally_finite w
  have ht : p∈hyperbolicSpatialChart.target := by
    rw [←show hyperbolicSpatialChart w=p by
        simp only [w,hyperbolicSpatialChart_apply,hyperbolicSpatialCoordinates,spatialHorizontal,
          hyperbolicHorizontal_upperPoint,hyperbolicHeight_upperPoint]
        ext j
        fin_cases j <;> simp]
    exact hyperbolicSpatialChart.map_source (Set.mem_univ _)
  refine ⟨T,?_⟩
  filter_upwards [(hyperbolicSpatialChart.continuousAt_symm ht) (by simpa only [show hyperbolicSpatialChart.symm p=w by rw [hyperbolicSpatialChart_symm_eq ht]] using hU.mem_nhds hw),hyperbolicSpatialChart.open_target.mem_nhds ht] with q hq hqt
  intro x hx
  rw [fullCuspRow_height x q (hyperbolicSpatialChart_target_positive hqt),←hyperbolicSpatialChart_symm_eq hqt]
  grind

variable (F : ℝ→ℝ)

lemma cast_profile_deriv (hF : Differentiable ℝ F) (v) :
    deriv (fun y => (F y:ℂ)) v= deriv F v :=
  (hF v).hasDerivAt.ofReal_comp.deriv

variable (hF : ContDiff ℝ ∞ F)
include hF

lemma cast_profile_deriv2 (v) :
    deriv (deriv (fun y => (F y:ℂ))) v= deriv (deriv F) v := by
  rw [show deriv (fun y => (F y:ℂ))= fun y => ((deriv F y:ℝ):ℂ) from funext (cast_profile_deriv F (hF.differentiable (by simp)))]
  exact cast_profile_deriv _ (((contDiff_infty_iff_deriv.mp hF).2).differentiable (by simp)) v

lemma fullCuspProfile_row_laplacian
    (x) (p) (hp : 0<p 2) :
    -axisLaplacian (fun q => (F (rowHeight (fullCuspRow x) q))) p=
      positiveHeightLaplacian F (rowHeight (fullCuspRow x) p) := by
  rw [rowProfile_laplacian (fun y => (F y:ℂ)) (fun v hv => Complex.ofRealCLM.contDiff.contDiffAt.comp v hF.contDiffAt)
    _ (fullCuspRow_ne_zero x) p hp,cast_profile_deriv F (hF.differentiable (by simp)),cast_profile_deriv2 F hF]
  simp only [positiveHeightLaplacian,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma fullCuspProfileField_laplacian
    (hzero : ∀v≤1,F v=0) (hLzero : ∀v≤1,positiveHeightLaplacian F v=0)
    (p) (hp : 0<p 2) :
    -axisLaplacian (fun q => (fullCuspProfileField F q)) p=
      fullCuspProfileField (positiveHeightLaplacian F) p := by
  obtain ⟨T,hT⟩ := fullCuspRows_locally_finite p hp
  rw [axisLaplacian_congr_eventuallyEq _ _ p (show (fun q => (fullCuspProfileField F q:ℂ)) =ᶠ[𝓝 p] fun q => ∑x∈T,(F _:ℂ) by
      filter_upwards [hT] with q hq
      rw [show fullCuspProfileField F q=∑x∈T,F (rowHeight (fullCuspRow x) q) from tsum_eq_sum (fun x hx => hzero _ (hq x hx).le)]
      push_cast
      rfl),axisLaplacian_finset_sum T _ (by
      intro x hx q hq j
      have hd := rowProfile_axis_derivatives (fun v => (F v:ℂ))
        (fun v hv => Complex.ofRealCLM.contDiff.contDiffAt.comp v hF.contDiffAt)
        (fullCuspRow x) (fullCuspRow_ne_zero x) q hq j
      exact ⟨hd.1.differentiableAt,hd.2.differentiableAt⟩) p hp,show fullCuspProfileField (positiveHeightLaplacian F) p= ∑x∈T,positiveHeightLaplacian F (rowHeight (fullCuspRow x) p) from tsum_eq_sum (fun x hx => hLzero _ (hT.self_of_nhds x hx).le), ←Finset.sum_neg_distrib]
  push_cast
  grind [fullCuspProfile_row_laplacian]
