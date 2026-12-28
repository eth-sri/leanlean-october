module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCommonProfile
public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapSource

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseInitialCommonCutoff

open InverseInitialCommonProfile InverseInitialCommonRatios InverseInitialOverlapIdealFourier

variable {σ:Type*} [DecidableEq σ]

variable (I : Finset σ) (L : σ→Finset (Ideal Eis)) (a : σ→Ideal Eis→ℂ)

def tupleProfile
    (Z)(ell)(W:ℝ→ℂ)(yj yc)(c)  :=
  ∑q∈I.pi L,(∏i∈I.attach,a i.val (q i.val i.property))*
    if survivingProduct I q∣c then
      W (yj*yc/ ∏i∈I.attach,slotRatio Z ell i.val (q i.val i.property)) else 0

theorem tupleProfile_gates
    (hcop:∀q∈I.pi L,Pairwise (Function.onFun IsCoprime (fun i:I=>q i.val i.property)))
    (Z)(ell)(W)(yj yc)(c) :
    tupleProfile I L a Z ell W yj yc c=
      ∑q∈I.pi L,
        (∏i∈I.attach,if q i.val i.property∈activeIndices id I L c then a i.val (q i.val i.property) else 0)*
          W (yj*yc/ ∏i∈I.attach,slotRatio Z ell i.val (q i.val i.property)) := by
  apply Finset.sum_congr rfl
  intro q hq
  have hg : (∏i∈I.attach,if q i.val i.property∈activeIndices id I L c then a i.val (q i.val i.property) else 0)=
      if survivingProduct I q∣c then ∏i∈I.attach,a i.val (q i.val i.property) else 0 := by
    calc
      _ = ∏i∈I.attach,if q i.val i.property∣c then a i.val (q i.val i.property) else 0 := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [activeIndices_mem id I L _ i.property ((Finset.mem_pi.mp hq) i.val i.property),id_eq]
      _ = _ := by
        convert! tuple_gate_product id I a q c (hcop q hq) using 1
  grind
