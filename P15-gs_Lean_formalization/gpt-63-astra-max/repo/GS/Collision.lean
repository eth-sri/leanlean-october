module
public import GS.Slice
public import Mathlib.Tactic.Module

@[expose] public section

/-! # The local model at a repeated middle factor

Split the two dephased coordinates into their mean and half difference.
The axis and half difference have precisely the cone identifications.
Compactness upgrades the fibre calculation to neighbourhood coverage. -/
noncomputable section
open Set Filter Matrix Module
open scoped Topology Matrix.Norms.L2Operator
open scoped ComplexOrder
namespace GS
attribute [local instance] matrixAlgebra
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [RCLike K] {q : ℕ} {o : Fin q}

def tensor (Q : M K q) : M K (q*2) := blocks.symm (Matrix.of fun i j => Q i j • (1:M K 2))

lemma join_base (i : Axis K) (Q : M K q) : join (i,Q,Q,(1:Shell K o)) = tensor Q := by
  simp [join,left,tensor]

lemma compact_domain (o : Fin q) (Q : M K q) : IsCompact (domain o Q) := by
  have h : IsCompact {A | Clean o Q A} := by
    refine (compact_unitary (G := M K q)).inter_right (t :=
      {A | ∀ i j, i = o ∨ j = o → 0 ≤ A i j / Q i j}) ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  exact isCompact_univ.prod (h.prod (h.prod compact_unitary))

@[fun_prop] lemma H_cont : Continuous (H (K := K)) := by
    apply continuous_matrix; intro i j
    fin_cases i <;> fin_cases j <;> simp [H,- RCLike.star_def] <;> fun_prop

@[fun_prop] lemma join_cont : Continuous (join (K := K) (o := o)) := by
  have b : Continuous (blocks.symm : Grid K q 2 → M K (q*2)) := by
    apply continuous_matrix; intro i j
    let r := finProdFinEquiv.symm i
    let s := finProdFinEquiv.symm j
    exact (continuous_apply_apply r.2 s.2).comp (continuous_apply_apply r.1 s.1)
  unfold join
  apply b.comp
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply,left,mid]; split <;> fun_prop (disch := assumption)

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {Q : M K q}

lemma collision (o : Fin q) (u : IsU Q) (h : Full Q) (R : Thin (Axis K) E B)
    (dim : finrank ℝ (Phases K o) + finrank ℝ E = finrank ℝ (Sk (M K q))) :
    Shuffle (tensor Q) ∧ ¬EuclideanAtSubset {T | Shuffle T} (tensor Q) := by
  obtain ⟨p,P⟩ := clean_param o u h dim
  obtain ⟨s,S,_⟩ := unit_chart (unitary (Shell K o)).one_mem
  let W := Sk (Shell K o)
  obtain ⟨U,u,ip,g⟩ := P.good
  obtain ⟨V,v,is,k⟩ := S.good
  have cp := g 0 (mem_of_mem_nhds u)
  have a : Clean o Q Q := P.center ▸ cp.1
  let l (z : E × E × W) := z.2.1 + z.1
  let r (z : E × E × W) := z.2.1 - z.1
  let blend (z : Axis K × E × E × W) := join (z.1,p (l z.2),p (r z.2),s z.2.2.2)
  have t : ∀ᶠ z in 𝓝 (0:E), z ∈ U ∧ Full (p z) := by
    apply (eventually_mem_set.mpr u).and
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have c : ContinuousAt (fun y => p y i j) 0 := (continuous_apply_apply i j).continuousAt.comp cp.2
    exact c.eventually (eventually_ne_nhds (by dsimp only; rw [P.center]; exact h i j))
  have m := ((Continuous.tendsto' (f := l) (by unfold l; fun_prop) 0 0 (by simp [l])).eventually t).and
    (((Continuous.tendsto' (f := r) (by unfold r; fun_prop) 0 0 (by simp [r])).eventually t).and
      (continuousAt_snd.snd.eventually (eventually_mem_set.mpr v)))
  refine singular (S := {T | Shuffle T}) R blend ?_ ?_ ?_ ?_
  · intro i; simp [blend,l,r,P.center,S.center,join_base]
  · filter_upwards [m] with z hz
    intro i
    obtain ⟨u₁,c⟩ := g _ hz.1.1
    obtain ⟨u₂,d⟩ := g _ hz.2.1.1
    obtain ⟨u₃,e⟩ := k _ hz.2.2
    change _ ∧ blend (i,z) ∈ {T | Shuffle T}
    rw [normalized o Q]
    refine ⟨?_,⟨(i,p (l z),p (r z),s z.2.2),⟨trivial,u₁,u₂,u₃⟩,rfl⟩⟩
    unfold blend l r; fun_prop
  · filter_upwards [continuousAt_fst.eventually m,continuousAt_snd.eventually m] with z x y
    intro i j
    dsimp only [blend]
    obtain ⟨⟨a,c⟩,⟨b,d⟩,e⟩ := x
    obtain ⟨⟨f,_⟩,⟨u,_⟩,v⟩ := y
    rw [join_fibres h i j (g _ a).1 (g _ b).1 (g _ f).1 (g _ u).1 c d (k _ e).1 (k _ v).1]
    simp (disch := assumption) only [is.eq_iff,ip.eq_iff,Prod.ext_iff]
    have : IsAddTorsionFree E := .of_isTorsionFree ℝ _
    unfold l r at *
    grind only [Twin]
  · intro U hu
    let T (z : E × E × W) := ((2:ℝ)⁻¹ • (z.1 - z.2.1),(2:ℝ)⁻¹ • (z.1 + z.2.1),z.2.2)
    have t := Continuous.tendsto' (f := T) (by unfold T; fun_prop) 0 0 (by simp [T])
    obtain ⟨V,hv,D,hd,d⟩ := mem_nhds_prod_iff.mp (t hu)
    obtain ⟨Z,hz,R,hr,e⟩ := mem_nhds_prod_iff.mp hd
    have := isCompact_iff_compactSpace.mp (compact_domain o Q)
    rw [normalized o Q,← range_domRestrict,mem_nhdsWithin_iff_eventually]
    apply compact_descend (join_cont.comp continuous_subtype_val)
    rintro ⟨⟨i,A,B,X⟩,_,u,v,x⟩ hx
    have j := (join_fibres h i i a a u v h h (unitary _).one_mem x).mp
      ((join_base i Q).trans hx.symm)
    obtain ⟨rfl,rfl,rfl⟩ : X = 1 ∧ A = Q ∧ B = Q := by tauto
    filter_upwards [continuous_subtype_val.continuousAt.snd.fst (P.cover V hv),
      continuous_subtype_val.continuousAt.snd.snd.fst (P.cover Z hz),
      continuous_subtype_val.continuousAt.snd.snd.snd (S.cover R hr)] with z f g k
    rcases z with ⟨⟨j,C,D,Y⟩,_,u',v',x'⟩
    obtain ⟨L,hl,l'⟩ := f u'
    obtain ⟨m,hm,m'⟩ := g v'
    obtain ⟨n,hn,n'⟩ := k x'
    refine ⟨(j,T (L,m,n)),⟨trivial,d (a := (L,m,n)) ⟨hl,e ⟨hm,hn⟩⟩⟩,?_⟩
    dsimp [blend,l,r,T] at l' m' n' ⊢
    rw [← l',← m',← n']
    congr 5 <;> module
end GS
