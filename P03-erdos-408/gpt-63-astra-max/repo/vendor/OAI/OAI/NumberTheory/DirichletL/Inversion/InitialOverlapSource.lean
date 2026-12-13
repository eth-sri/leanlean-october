module

public import OAI.NumberTheory.DirichletL.Inversion.SecondChildWindows
public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapHeight

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialOverlapFresh
open scoped Classical ContDiff
variable {σ : Type*} [DecidableEq σ]

omit [DecidableEq σ] in
theorem overlap_column_interval (I : Finset σ) (lo hi y : σ→ℝ)
    (a b jlo jhi yj yc : ℝ) (ha : 0<a) (hab : a≤b)
    (hlo : ∀i∈I,0<lo i) (hy : ∀i∈I,y i∈Set.Icc (lo i) (hi i))
    (hjlo : 0<jlo) (hj : yj∈Set.Icc jlo jhi) (hc : 0<yc)
    (hsource : yj*yc/(∏i∈I,y i)∈Set.Icc a b) :
    yc∈Set.Icc (a*(∏i∈I,lo i)/jhi) (b*(∏i∈I,hi i)/jlo) := by
  have hyp := fun i hi=>hlo i hi |>.trans_le (hy i hi).1
  have hprod := Finset.prod_pos hyp
  have hloP :=
    Finset.prod_le_prod₀ (fun i hi=>hlo i hi |>.le) fun i hi=>hy i hi |>.1
  have hhiP :=
    Finset.prod_le_prod₀ (fun i hi=>hyp i hi |>.le) fun i hi=>hy i hi |>.2
  have hjhip := hjlo.trans_le hj.1 |>.trans_le hj.2
  have hsourceLo := le_div_iff₀ hprod |>.mp hsource.1
  have hsourceHi := div_le_iff₀ hprod |>.mp hsource.2
  constructor
  · apply div_le_iff₀ hjhip |>.mpr
    exact le_trans (le_trans (mul_le_mul_of_nonneg_left hloP ha.le) hsourceLo) <| le_of_le_of_eq (mul_le_mul_of_nonneg_right hj.2 hc.le) <| mul_comm _ _
  · apply le_div_iff₀ hjlo |>.mpr
    exact le_trans (le_of_eq_of_le (mul_comm _ _) <| mul_le_mul_of_nonneg_right hj.1 hc.le) <| le_trans hsourceHi <| mul_le_mul_of_nonneg_left hhiP <| ha.le.trans hab

end OAI.SevenEighths.InverseInitialOverlapFresh

namespace OAI.SevenEighths.InverseInitialOverlapSource
open scoped Classical ContDiff
variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

variable (I : Finset σ)

section
variable (y : σ→ι→ℝ) (q : ∀i∈I,ι)

def tupleCoordinate (i : σ) : ℝ :=
  if hi:i∈I then y i (q i hi) else 1

omit [DecidableEq ι] in
theorem tupleCoordinate_product :
    (∏i∈I,tupleCoordinate I y q i)=∏i∈I.attach,y i.val (q i.val i.property) := by
  rw [←Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [tupleCoordinate,dite_eq_left i.property]

end

theorem insert_original_fresh (L : σ→Finset ι) (a : σ→ι→ℂ) (y : σ→ι→ℝ)
    (lo hi : σ→ℝ) (W wFresh : ℝ→ℂ) (a₀ b₀ jlo jhi : ℝ)
    (_hW : Function.support W⊆Set.Icc a₀ b₀)
    (ha : ∀i∈I,∀q∈L i,a i q≠0→y i q∈Set.Icc (lo i) (hi i))
    (hFresh : ∀(v:σ→ℝ)(yj yc:ℝ),
      (∀i∈I,v i∈Set.Icc (lo i) (hi i))→yj∈Set.Icc jlo jhi→0<yc→
      W (yj*yc/(∏i∈I,v i))≠0→wFresh yc=1)
    (A : Finset ι) (yj yc : ℝ) (hj : yj∈Set.Icc jlo jhi) (hc : 0<yc) :
    wFresh yc*(∑q∈I.pi L,
      (∏i∈I.attach,if q i.val i.property∈A then a i.val <| q i.val i.property else 0)*
        W (yj*yc/(∏i∈I.attach,y i.val (q i.val i.property)))) =
      ∑q∈I.pi L,
        (∏i∈I.attach,if q i.val i.property∈A then a i.val <| q i.val i.property else 0)*
          W (yj*yc/(∏i∈I.attach,y i.val (q i.val i.property))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hz : (∏i∈I.attach,if q i.val i.property∈A then a i.val <| q i.val i.property else 0)=0
  · simp only [hz,zero_mul,mul_zero]
  by_cases hw : W (yj*yc/(∏i∈I.attach,y i.val (q i.val i.property)))=0
  · simp only [hw,mul_zero]
  have hf := hFresh (tupleCoordinate I y q) yj yc (by
    intro i hi
    have hn := Finset.prod_ne_zero_iff.mp hz ⟨i,hi⟩ <| Finset.mem_attach _ _
    have hcoeff : a i (q i hi)≠0 := by
      intro he
      apply hn
      split_ifs
      · exact he
      · rfl
    simpa only [tupleCoordinate,dite_eq_left hi] using
      ha i hi (q i hi) (Finset.mem_pi.mp hq i hi) hcoeff) hj hc
    <| by rwa [tupleCoordinate_product]
  rw [hf,one_mul]

end OAI.SevenEighths.InverseInitialOverlapSource
