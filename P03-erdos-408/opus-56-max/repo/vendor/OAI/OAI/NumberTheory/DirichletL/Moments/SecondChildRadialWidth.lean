module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFamily
public import OAI.NumberTheory.DirichletL.Moments.SecondDyadicRowSupport
public import OAI.NumberTheory.DirichletL.Moments.SecondWidthDrop

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondChildRadialWidth

open HeckeFamily CanonicalQuadraticSieve RayFourExpansion CenteredMomentCanonicalFirst CenteredMomentSecondPhysicalBlock CenteredMomentSecondLiveBlock CenteredMomentSecondDyadicRowSupport CenteredMomentSectorLocalization CenteredMomentSecondExceptionalFamily

local notation "O" => HeckeFamily.O

theorem physicalBlock_live_dyadic_witness (η)(t)
    (S:Finset (Ideal O))(β:Ideal O→ℂ)(C D:Ideal O)(hC:Supported C)(hD:Supported D)
    (U)(R)(rows:Finset O)(W)(K)(n)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    ∃z,z∈liveRows C D U R rows ∧ z∈dyadicRows rows n ∧
      z≠0 ∧ dyadicScale (n 1)<4*normValue z := by
  rw [(physicalBlock_live_rows η t S β C D hC hD U R rows W K n).trans
      (physicalBlock_dyadic_rows η t S β C D hC hD U R _ W K n)] at hne
  obtain ⟨z,hz,_⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hl,hd⟩:=(mem_dyadicRows _ n z).mp hz
  have hz' := (mem_dyadicRows rows n z).mpr
    ⟨(Finset.mem_filter.mp hl).1,hd⟩
  exact ⟨z,hl,hz',dyadicRows_nonzero rows n z hz',by
    linarith [(dyadicRows_norm rows n z hz').1]⟩

section

variable {η:Character}{C D:Ideal O}{hC:Supported C}{hD:Supported D}
  {U:Finset (CommonIndex C D)}{τ:RayCharacter→Character}
  (h:Family η C D hC hD U τ)
  (t:ℝ)(S:Finset (Ideal O))(β:Ideal O→ℂ)(R:ℝ)(rows:Finset O)
  (W:𝓢(ℝ,ℂ))(K:ℝ)(hK:0<K)(n:Fin 4→ℤ)
  (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)

include h hK hne

omit h hK hne in

theorem radial_support_bound (Φ:ℝ→ℂ)(b)
    (hs:Function.support Φ⊆Set.Iic b)(y:O)
    (hy:Φ (normValue y/dyadicScale (n 1))≠0) :
    normValue y≤b*dyadicScale (n 1) :=
  (div_le_iff₀ (dyadicScale_pos (n 1))).mp (hs hy)
