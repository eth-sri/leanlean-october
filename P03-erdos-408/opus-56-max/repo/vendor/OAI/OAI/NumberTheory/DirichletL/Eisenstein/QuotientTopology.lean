module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.HighKernelGeometry

@[expose] public noncomputable section

namespace OAI

open Filter MeasureTheory Real ShortDraftLatticeCount Ideal Set

namespace CubicEisenstein

open scoped MatrixGroups

section

local notation "O" => ActualEisensteinCubic.O

instance complexSLTopology : TopologicalSpace (SL(2,ℂ)) :=
  inferInstanceAs (TopologicalSpace {A : Matrix (Fin 2) (Fin 2) ℂ // A.det=1})

lemma continuous_complexSL_coe :
    Continuous (fun g : SL(2,ℂ) => (g : Matrix (Fin 2) (Fin 2) ℂ)) :=
  continuous_subtype_val

lemma continuous_complexSL_mul (g) :
    Continuous (fun h : SL(2,ℂ) => g*h) := by
  apply Continuous.subtype_mk
  fun_prop

lemma continuous_coordinateSection : Continuous coordinateSection := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hne : ∀w : UpperCoordinates,(Real.sqrt w.1.2 : ℂ)≠0 := fun w =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr w.2).ne'
  fun_prop

lemma continuous_hyperbolicProjection :
    Continuous (fun g : SL(2,ℂ) => (g : HyperbolicSpace)) :=
  continuous_quotient_mk'

lemma continuous_upperCoordinates :
    Continuous (fun w : UpperCoordinates => upperPoint w.1.1 w.1.2 w.2) :=
  continuous_hyperbolicProjection.comp continuous_coordinateSection

lemma continuous_translatedUpperCoordinates (g : SL(2,ℂ)) :
    Continuous (fun w : UpperCoordinates => g • upperPoint w.1.1 w.1.2 w.2) := continuous_hyperbolicProjection.comp
    ((continuous_complexSL_mul g).comp continuous_coordinateSection)

def integralOrbitRel (H : Subgroup (SL(2,O))) : Setoid HyperbolicSpace where
  r w w' := ∃h : H, integralComplexMatrix (h:SL(2,O)) • w = w'
  iseqv := ⟨by intro w; exact ⟨1,by simp⟩,
    by
      rintro w w' ⟨h,hh⟩
      refine ⟨h⁻¹,?_⟩
      rw [←hh]
      simp,
    by
      rintro w w' w'' ⟨h,hh⟩ ⟨k,hk⟩
      refine ⟨k*h,?_⟩
      simpa only [Subgroup.coe_mul,map_mul,mul_smul,hh] using hk⟩

abbrev IntegralOrbitQuotient (H) := Quotient (integralOrbitRel H)

variable (H : Subgroup (SL(2,O)))

def integralOrbitProjection :
    HyperbolicSpace → IntegralOrbitQuotient H := Quotient.mk _

lemma continuous_integralOrbitProjection :
    Continuous (integralOrbitProjection H) := continuous_quotient_mk'

lemma integralOrbitProjection_eq (h : H) (w) :
    integralOrbitProjection H (integralComplexMatrix h • w)=
      integralOrbitProjection H w := by
  apply Eq.symm
  exact Quotient.sound ⟨h,rfl⟩

end

local notation "O" => ActualEisensteinCubic.O

section
variable (T : ℝ)

def truncatedFordLift (p : truncatedFordBox T) : UpperCoordinates :=
  ⟨p.1,lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2/3)) p.2.2.1⟩

lemma continuous_truncatedFordLift : Continuous (truncatedFordLift T) :=
  continuous_subtype_val.subtype_mk _

end

section
variable (H : Subgroup (SL(2,O)))

section
variable (r : SL(2,O))

def fordOrbitChart (p : UpperCoordinates)  := integralOrbitProjection H
      (integralComplexMatrix r⁻¹ • upperPoint p.1.1 p.1.2 p.2)

lemma continuous_fordOrbitChart :
    Continuous (fordOrbitChart H r) :=
  (continuous_integralOrbitProjection H).comp
    (continuous_translatedUpperCoordinates _)

end

def compactFordCore (S : Finset (SL(2,O))) (T)  :=
  ⋃r∈S, Set.range (fun p => fordOrbitChart H r (truncatedFordLift T p))

def fordCuspTail (r) (T)  :=
  fordOrbitChart H r '' {p : UpperCoordinates | Complex.normSq p.1.1≤1/3 ∧
    Real.sqrt (2/3)≤p.1.2 ∧ T<p.1.2}

end

theorem globalKubotaKernel_compact_core_cusp_cover :
    ∃S, ∀T,
      IsCompact (compactFordCore globalKubotaKernel S T) ∧
      Set.univ=compactFordCore globalKubotaKernel S T ∪ ⋃r∈S, fordCuspTail globalKubotaKernel r T := by
  let : globalKubotaKernel.FiniteIndex := globalKubotaKernel_finiteIndex
  obtain ⟨S,hS⟩ := finiteIndex_ford_cover globalKubotaKernel
  refine ⟨S,fun T => ⟨by
      let : CompactSpace (truncatedFordBox T) :=
        isCompact_iff_compactSpace.mp (truncatedFordBox_isCompact T)
      apply S.isCompact_biUnion
      intro r hr
      exact isCompact_range ((continuous_fordOrbitChart globalKubotaKernel r).comp (continuous_truncatedFordLift T)),?_⟩⟩
  apply Set.Subset.antisymm
  · intro q hq
    induction q using Quotient.inductionOn with | _ w =>
      obtain ⟨h,r,hr,z,v,hv,heq,hz,hfloor⟩ := hS w
      change integralOrbitProjection globalKubotaKernel w∈_
      rw [show integralOrbitProjection globalKubotaKernel w=fordOrbitChart globalKubotaKernel r ⟨(z,v),hv⟩ by
          rw [←integralOrbitProjection_eq globalKubotaKernel h w,heq]
          rfl]
      by_cases hT : v≤T
      · apply Or.inl
        apply Set.mem_iUnion.mpr
        refine ⟨r,Set.mem_iUnion.mpr ⟨hr,?_⟩⟩
        exact ⟨⟨(z,v),by
            refine ⟨?_,hfloor,hT⟩
            rw [Metric.mem_closedBall,dist_zero_right]
            rw [Complex.normSq_eq_norm_sq] at hz
            nlinarith⟩,rfl⟩
      · apply Or.inr
        apply Set.mem_iUnion.mpr
        refine ⟨r,Set.mem_iUnion.mpr ⟨hr,?_⟩⟩
        exact ⟨⟨(z,v),hv⟩,⟨hz,hfloor,lt_of_not_ge hT⟩,rfl⟩
  simp
