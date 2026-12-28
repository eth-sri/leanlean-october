module

public import OAI.NumberTheory.DirichletL.Moments.SecondLiveBlock

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondDyadicRowSupport

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondPhysicalBlock CenteredMomentSectorLocalization CenteredMomentCanonicalFirst

local notation "O"=>HeckeFamily.O

section
variable (rows : Finset O) (n : Fin 4→ℤ)

def dyadicRows:Finset O:=
  rows.filter (fun z=>dyadicWeight (n 1) (normValue z)≠0)

theorem mem_dyadicRows(z):
    z∈dyadicRows rows n ↔ z∈rows ∧ dyadicWeight (n 1) (normValue z)≠0 :=
  Finset.mem_filter

theorem dyadicRows_subset:dyadicRows rows n⊆rows:=
  Finset.filter_subset _ _

section
variable (z : O) (hz : z∈dyadicRows rows n)
include hz

theorem dyadicRows_norm:
    dyadicScale (n 1)/4<normValue z ∧ normValue z<dyadicScale (n 1):=
  dyadicWeight_support (n 1) ((mem_dyadicRows rows n z).mp hz).2

theorem dyadicRows_nonzero:z≠0:=by
  have hn:0<normValue z:=by grind [dyadicRows_norm]
  intro he
  simp only [he,normValue_eq_embedding,map_zero,norm_zero,zero_pow (by decide : 2≠0)] at hn
  grind

end

end

theorem physicalBlock_dyadic_rows (η)(t)(S:Finset (Ideal O))(β:Ideal O→ℂ)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(U)
    (R)(rows:Finset O)(W)(K)(n):
    physicalBlock η t S β C D hC hD U R rows W K n=
      physicalBlock η t S β C D hC hD U R (dyadicRows rows n) W K n :=by
  unfold physicalBlock dyadicRows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hd:dyadicWeight (n 1) (normValue z)=0
  · simp only [hd,ne_eq,not_true_eq_false,mul_zero,zero_mul,
      Complex.ofReal_zero,Finset.sum_const_zero,ite_self]
  grind
