module

public import OAI.NumberTheory.DirichletL.Inversion.SecondChildWindows

public section

namespace OAI.SevenEighths.InverseInitialOverlapFresh

variable {σ : Type*} [DecidableEq σ]

omit [DecidableEq σ] in
theorem overlap_column_interval (I) (lo hi y : σ→ℝ)
    (a b jlo jhi yj yc) (ha : 0<a) (hab : a≤b)
    (hlo : ∀i∈I,0<lo i) (hy : ∀i∈I,y i∈Set.Icc (lo i) (hi i))
    (hjlo : 0<jlo) (hj : yj∈Set.Icc jlo jhi) (hc : 0<yc)
    (hsource : yj*yc/ ∏i∈I,y i ∈Set.Icc a b) :
    yc∈Set.Icc (a*(∏i∈I,lo i)/jhi) (b*(∏i∈I,hi i)/jlo) := by
  have hyp : ∀i∈I,0<y i := by grind
  have hprod := Finset.prod_pos hyp
  constructor
  · apply (div_le_iff₀ ((hjlo.trans_le hj.1).trans_le hj.2)).mpr
    calc
      _≤_ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i hi=>(hlo i hi).le) (fun i hi=>(hy i hi).1)) ha.le
      _≤_ := (le_div_iff₀ hprod).mp hsource.1
      _≤_ := mul_le_mul_of_nonneg_right hj.2 hc.le
      _=_ := mul_comm _ _
  · apply (le_div_iff₀ hjlo).mpr
    calc
      _=_ := mul_comm _ _
      _≤_ := mul_le_mul_of_nonneg_right hj.1 hc.le
      _≤_ := (div_le_iff₀ hprod).mp hsource.2
      _≤_ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i hi=>(hyp i hi).le) (fun i hi=>(hy i hi).2)) (ha.le.trans hab)
