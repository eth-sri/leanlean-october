module

public import OAI.NumberTheory.DirichletL.Eisenstein.CubeCuspAverage

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

namespace CubicEisenstein

section

open scoped MatrixGroups

variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)
include hHK

theorem integralCoverTraceFunction_memLp (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K]
    (f) (hmeas : Measurable f)
    (hf : MemLp f 2 (integralQuotientVolume H)) :
    MemLp (integralCoverTraceFunction H K f) 2 (integralQuotientVolume K) := by
  let : Fintype (IntegralCoverCosets H K) := Fintype.ofFinite _
  have hm := quotient_projection_measurePreserving K
  have hi := memLp_map_measure_iff (p:=2)
    (integralCoverTraceFunction_measurable H K f hmeas).aestronglyMeasurable hm.aemeasurable
  rw [hm.map_eq] at hi
  apply hi.mpr
  exact memLp_finsetSum Finset.univ (fun q _=>by
      have hD := hf.comp_measurePreserving (integralCoverDomain_projection_measurePreserving hHK hK)
      have hm := integralCoverSheet_measurePreserving H K q
      have hi := memLp_map_measure_iff (p:=2)
        (hmeas.comp (integralCoverFiberPoint_measurable H K q)).aestronglyMeasurable hm.aemeasurable
      rw [hm.map_eq] at hi
      apply hi.mpr
      simpa only [Function.comp_def,integralCoverFiberPoint_rep_smul] using MemLp.mono_measure
            (Measure.restrict_mono_set hyperbolicVolume (Set.subset_iUnion (integralCoverSheet H K) q)) hD)

lemma integralCoverMap_fiberPoint
    (q) (w) :
    integralCoverMap hHK (integralCoverFiberPoint H K q w)=integralOrbitProjection K w := by
  rw [integralCoverFiberPoint_rep,integralCoverMap_projection,integralSubgroup_smul,
    integralOrbitProjection_eq]

theorem integralCoverTrace_representative (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K]
    (G : IntegralQuotientL2 H) (f) (hmeas : Measurable f)
    (hrep : G=ᵐ[integralQuotientVolume H]f) :
    integralCoverTrace hHK hK G=ᵐ[integralQuotientVolume K]integralCoverTraceFunction H K f := by
  have hf := (memLp_congr_ae hrep).mp (Lp.memLp G)
  rw [Lp.ext (hrep.trans hf.coeFn_toLp.symm)]
  let htr := integralCoverTraceFunction_memLp hHK hK f hmeas hf
  let Tf : IntegralQuotientL2 K := htr.toLp (integralCoverTraceFunction H K f)
  rw [←show Tf=integralCoverTrace hHK hK (hf.toLp f) by
      apply ext_inner_left ℂ
      intro F
      let pair : IntegralOrbitQuotient H→ℂ := fun r=>inner ℂ (F (integralCoverMap hHK r)) (f r)
      have hae : (fun r=>inner ℂ (integralCoverPullback hHK hK F r) (hf.toLp f r))
          =ᵐ[integralQuotientVolume H]pair := by
        filter_upwards [integralCoverPullback_ae hHK hK F,hf.coeFn_toLp] with r hr hfR
        grind
      calc
        _ = ∫q,inner ℂ (F q) (integralCoverTraceFunction H K f q)∂integralQuotientVolume K := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [htr.coeFn_toLp] with q hq
          grind
        _ = ∫q,integralCoverTraceFunction H K pair q∂integralQuotientVolume K := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun q=>(show integralCoverTraceFunction H K (fun r=>inner ℂ (F (integralCoverMap hHK r)) (f r)) q= inner ℂ (F q) (integralCoverTraceFunction H K f q) by
              let : Fintype (IntegralCoverCosets H K) := Fintype.ofFinite _
              induction q using Quotient.inductionOn with
              | _ w =>
                change ∑r : IntegralCoverCosets H K,inner ℂ
                  (F (integralCoverMap hHK (integralCoverFiberPoint H K r w)))
                  (f (integralCoverFiberPoint H K r w)) =
                  inner ℂ (F (integralOrbitProjection K w)) (∑r : IntegralCoverCosets H K,f _)
                simp only [integralCoverMap_fiberPoint,inner_sum]).symm)
        _ = _ :=
          integralCoverTraceFunction_integral hHK hK pair (by
              have hm := hmeas.mul (continuous_star.measurable.comp ((Lp.stronglyMeasurable F).measurable.comp (integralCoverMap_measurable hHK)))
              change Measurable (fun r=>f r*star (F (integralCoverMap hHK r))) at hm
              simpa only [pair,RCLike.inner_apply,starRingEnd_apply] using hm) ((L2.integrable_inner (integralCoverPullback hHK hK F) (hf.toLp f)).congr hae)
        _ = _ :=
          (integral_congr_ae hae).symm
        _ = _ :=
          (integralCoverTrace_pairing hHK hK F (hf.toLp f)).symm]
  exact htr.coeFn_toLp

end

def primaryDenominatorShift (a:PrimaryLower) (m:Eis) : PrimaryCoprimeDenominator a≃PrimaryCoprimeDenominator a where
  toFun d:=⟨⟨d.val.val+3*a.val*m,by
    convert dvd_add d.val.2 (show (3:Eis)∣3*a.val*m from ⟨a.val*m,by ring⟩) using 1 ;ring⟩,by
      exact (isCoprime_right_congr_of_dvd a.val (d.val.val+3*a.val*m) d.val.val ⟨3*m,by ring⟩).mpr d.2⟩
  invFun d:=⟨⟨d.val.val-3*a.val*m,by
    convert dvd_sub d.val.2 (show (3:Eis)∣3*a.val*m from ⟨a.val*m,by ring⟩) using 1 ;ring⟩,by
      exact (isCoprime_right_congr_of_dvd a.val (d.val.val-3*a.val*m) d.val.val ⟨-(3*m),by ring⟩).mpr d.2⟩
  left_inv d:=by simp
  right_inv d:=by simp

def unitLowerDataShift (m:Eis) : UnitLowerData≃UnitLowerData :=
  Equiv.sigmaCongrRight (fun a=>primaryDenominatorShift a m)

def affineCuspBlock (q r) (z) (v) (s)  :=
  ∑'p:UnitLowerData,affineLowerTerm q r z v s p.1.val p.2.val.val

lemma affineCuspBlock_weighted_periodic (h q r:Eis) (j n)
    (hq:q≠0) (hr:r=omega^j*ramifiedTraceLambda^n ∨ r=-(omega^j*ramifiedTraceLambda^n))
    (hbase: 3 ∣h+ramifiedAffineParameter j n*q) (v) (s) (m:Eis) (z) :
    affineCuspBlock q r (z+3*eisEmbedding m) v s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding m))=
      affineCuspBlock q r z v s*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) := by
  rw [affineCuspBlock,affineCuspBlock,←tsum_mul_right,←tsum_mul_right]
  calc
    _ = _ := by
      apply tsum_congr
      intro p
      exact (show affineLowerTerm q r z v s p.1.val (p.2.val.val+3*p.1.val*(q*m))*ShortDraftTrace.breveE (-ninthCuspFrequency h*z)= affineLowerTerm q r (z+3*eisEmbedding m) v s p.1.val p.2.val.val* ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding m)) by
          obtain ⟨x,hx⟩:=by simpa  using dvd_sub p.2.val.2 p.1.2
          obtain ⟨ell,hell⟩:=show 3∣h+ramifiedAffineParameter j n*q*p.1.val by
              convert dvd_add hbase (p.1.2.mul_left (ramifiedAffineParameter j n*q)) using 1
              ring
          have he:=affineCusp_general_weighted_translate h q r p.1.val ell x (q*m) j n
            (primaryLower_primary p.1) hq hr hell.symm z v s
          rw [show Ideal.Quotient.mk (Ideal.span {q}) (q*m)=0 by simp,AddChar.map_zero_eq_one,one_mul, show 3*eisEmbedding (q*m)/eisEmbedding q=3*eisEmbedding m by
              rw [map_mul]
              field_simp [eisEmbedding_ne_zero hq]] at he
          rwa [show p.2.val.val=p.1.val+3*x by linear_combination hx,show p.1.val+3*x+3*p.1.val*(q*m)=p.1.val+3*(x+p.1.val*(q*m)) by ring]).symm
    _ = _ := (unitLowerDataShift (q*m)).tsum_eq
      (fun p=>affineLowerTerm q r z v s p.1.val p.2.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z))

lemma period_integral_twisted_translation (f:ℂ→ℂ) (freq)
    (hp:∀(n:Eis)(z:ℂ),f (z+3*eisEmbedding n)*ShortDraftTrace.breveE (-freq*(z+3*eisEmbedding n))=
      f z*ShortDraftTrace.breveE (-freq*z)) (b) :
    ∫z in periodDomain,f (z+b)*ShortDraftTrace.breveE (-freq*z) =
      ShortDraftTrace.breveE (freq*b)*∫z in periodDomain,f z*ShortDraftTrace.breveE (-freq*z) := by
  let g:ℂ→ℂ:=fun z=>f z*ShortDraftTrace.breveE (-freq*z)
  have he (z:ℂ):f (z+b)*ShortDraftTrace.breveE (-freq*z)=ShortDraftTrace.breveE (freq*b)*g (b+z):=by
    rw [mul_left_comm,←AddChar.map_add_eq_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul,period_integral_translation g hp b]

section
variable (u t : Eisˣ)

lemma diagonal_once_block_expansion (z) (v) (hv:0<v) (s) (hs:2<s.re) :
    eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix (onceCuspScale t))*
      upperSection z v hv) s=
    ∑l:Fin 3,affineCuspBlock (onceCuspScale t*omega^l.val)
      (↑u⁻¹ ^2*(onceCuspScale t*omega^l.val)) z v s := by
  rw [mul_assoc,diagonal_once_eisenstein_rows,(((diagonalOnceCuspIndex u t).summable_iff.mpr
        (summable_summand (integralComplexMatrix (unitCuspDiagonal u)*
          (integralComplexMatrix (lowerCuspMatrix (onceCuspScale t))*upperSection z v hv)) s hs)).congr (diagonal_once_summand u t z v hv s)).tsum_prod,tsum_fintype]
  rfl

lemma diagonal_unit_fourier_shift (j) (h:Eis)
    (hr: ↑u⁻¹ ^2* t =omega^j ∨ ↑u⁻¹ ^2* t =- omega^j)
    (hbase: 3 ∣h+ramifiedAffineParameter j 0* t)
    (v) (hv:0<v) (s b) :
    ∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix t)*upperSection (z+b) v hv) s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
      ShortDraftTrace.breveE (ninthCuspFrequency h*b)*
        ∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
          integralComplexMatrix (lowerCuspMatrix t)*upperSection z v hv) s*
            ShortDraftTrace.breveE (-ninthCuspFrequency h*z) :=
  period_integral_twisted_translation
    (fun z=>eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix t)*upperSection z v hv) s)
    _ (by
        intro m z
        simpa only [diagonal_unit_eisenstein_rows,affineCuspBlock] using
          affineCuspBlock_weighted_periodic h t _ j 0 t.ne_zero
            (by simpa using hr) hbase v s m z) b

end

section
variable (b : Bool)

def ramifiedCuspRoot  := if b then ramifiedOmegaUnit^2 else ramifiedOmegaUnit

def ramifiedCuspScaleUnit  := if b then ramifiedOmegaUnit^2 else -ramifiedOmegaUnit

def ramifiedCuspDirectIndex  := if b then 2 else 1

def ramifiedCuspOppositeIndex  := if b then 1 else 2

end

lemma ramified_omega_four : omega^4=omega := by
  rw [show 4=3+1 from rfl,pow_add,omega_primitive.pow_eq_one,pow_one,one_mul]

section
variable (b : Bool)

lemma ramifiedCuspRoot_val : ramifiedCuspRoot b =omega^ ramifiedCuspDirectIndex b := by
  cases b <;>simp [ramifiedCuspRoot,ramifiedCuspDirectIndex,ramifiedOmegaUnit_val]

lemma ramifiedCuspRoot_cube : (ramifiedCuspRoot b:Eis)^3=1 := by
  rw [ramifiedCuspRoot_val,←pow_mul,Nat.mul_comm,pow_mul,omega_primitive.pow_eq_one,one_pow]

lemma ramifiedCusp_neg_inv_square :
    ↑(- ramifiedCuspRoot b)⁻¹ ^2=(ramifiedCuspRoot b:Eis) := by
  have hi: ↑(- ramifiedCuspRoot b)⁻¹ =-(ramifiedCuspRoot b:Eis)^2:=by
    apply (- ramifiedCuspRoot b).inv_eq_of_mul_eq_one_right
    change - ramifiedCuspRoot b * -(ramifiedCuspRoot b:Eis)^2 =1
    convert ramifiedCuspRoot_cube b using 1 ;ring
  grind [ramifiedCuspRoot_cube]

end

section
variable (u t : Eisˣ)

def unitCuspGaussSeries (h:Eis) (s)  :=
  ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding t)*
    unramifiedCubicGaussSeries s (3*(↑u⁻¹ ^2* t)^2*(↑t⁻¹ *h))

lemma unitCusp_eisenstein_fourier_base (j) (h:Eis)
    (hr: ↑u⁻¹ ^2* t =omega^j ∨ ↑u⁻¹ ^2* t =- omega^j)
    (hbase: 3 ∣h+ramifiedAffineParameter j 0* t)
    (v) (hv:0<v) (s) (hs:2<s.re) :
    ∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix t)*upperSection z v hv) s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
      v ^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v) *unitCuspGaussSeries u t h s := by
  rw [show ∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)* integralComplexMatrix (lowerCuspMatrix (t:Eis))*upperSection z v hv) s* ShortDraftTrace.breveE (-ninthCuspFrequency h*z) = (v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v) * ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (t:Eis))* unramifiedCubicGaussSeries s (3*((↑u⁻¹:Eis)^2*(t:Eis))^2*(↑t⁻¹ *h)) by
      have hsum:=show HasSum (fun p:UnitLowerData=>∫z in periodDomain, affineLowerTerm (t:Eis) ((↑u⁻¹:Eis)^2*(t:Eis)) z v s p.1.val p.2.val.val* ShortDraftTrace.breveE (- ninthCuspFrequency h *z)) (∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)* integralComplexMatrix (lowerCuspMatrix (t:Eis))*upperSection z v hv) s* ShortDraftTrace.breveE (- ninthCuspFrequency h *z)) by
          apply ((diagonalUnitCuspIndex u t).hasSum_iff.mpr
                (hasSum_integral_fixed_left_Eisenstein
                  (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix t))
                  v hv s (ninthCuspFrequency h) hs)).congr_fun
          intro p
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z=>by dsimp only; rw [diagonal_unit_summand])
      rw [←hsum.tsum_eq]
      simpa only [GaussGeneratorTransport.norm_eisEmbedding_unit,one_pow,Complex.ofReal_one,
        Complex.one_cpow,Ideal.span_singleton_eq_top.mpr t.isUnit,Ideal.absNorm_top,map_one,Nat.cast_one,one_mul] using affineCusp_branch_fourier h (↑t⁻¹ *h) _ _ j 0 t.ne_zero
              (by simpa using hr) (by simp) (by
                    rw [←show (↑t⁻¹:Eis)*(h+ramifiedAffineParameter j 0*t)= ↑t⁻¹ *h+ramifiedAffineParameter j 0 by
                        rw [mul_add]
                        congr 1
                        calc
                          _ = (↑t⁻¹:Eis)*t *ramifiedAffineParameter j 0 := by ring
                          _ = _ := by simp]
                    exact hbase.mul_left _) v hv s (by linarith) hsum.summable,
    unitCuspGaussSeries]
  ring

end

lemma unitCuspDiagonal_one : unitCuspDiagonal 1 =1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;>fin_cases j <;>simp [unitCuspDiagonal]

lemma ramifiedCusp_opposite_base (b) (h:Eis)
    (hf: 3 ∣h-onceCuspScale (ramifiedCuspScaleUnit b)) :
    3 ∣h+ramifiedAffineParameter (ramifiedCuspOppositeIndex b) 0* - ramifiedCuspRoot b := by
  convert dvd_add hf (show (3:Eis)∣onceCuspScale (ramifiedCuspScaleUnit b)+ ramifiedAffineParameter (ramifiedCuspOppositeIndex b) 0* -(ramifiedCuspRoot b:Eis) by
      cases b
      · refine ⟨-(omega*ramifiedTraceLambda),?_⟩
        simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedCuspOppositeIndex,
          ramifiedAffineParameter,ramifiedOmegaUnit_val]
        ring
      · refine ⟨0,?_⟩
        simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedCuspOppositeIndex,
          ramifiedAffineParameter,ramifiedOmegaUnit_val]
        ring) using 1 ;ring

end CubicEisenstein

namespace CubicKubota

variable (p : ActualEisensteinCubic.O) (hp : p≠0)

lemma cubeKernelRightGlobal_injective :
    Function.Injective (cubeKernelRightGlobal p hp) := by
  intro x y hxy
  apply (cubeKernel_finite_covers p hp).2.1
  apply Subtype.ext
  exact Subtype.ext hxy

def cubeKernelRangeEquiv :
    (cubeKernelLeftGlobal p).range≃*(cubeKernelRightGlobal p hp).range :=
  (MonoidHom.ofInjective (by
      intro x y hxy
      apply (cubeKernel_finite_covers p hp).1
      apply Subtype.ext
      exact Subtype.ext hxy)).symm.trans
    (MonoidHom.ofInjective (cubeKernelRightGlobal_injective p hp))
