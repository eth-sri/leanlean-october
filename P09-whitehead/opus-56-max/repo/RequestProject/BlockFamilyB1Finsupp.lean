module

public import RequestProject.OrderCocycleExtension
public import RequestProject.GenerationStepFinsupp
public import RequestProject.PresChainTopologicalFinsupp

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb.SpanningTree
/-! The reverse direction of the spanning-tree comparison for actual
cellular inclusions. It lets a relative presentation extension be moved
back to the original graph without losing its vanishing on pi2.
 -/

variable {X Y : Complex2.{u}} {TX : SpanningTree X} {TY : SpanningTree Y}
  [DecidableEq (NonTree TX)] [DecidableEq (NonTree TY)]
  {h : Hom X Y} (hiff : ∀ e : X.E, TY.isTree (h.onE e) ↔ TX.isTree e)
  (hE : Function.Injective h.onE)

theorem zeroPi2_of_zeroPi2_presInclHom
    (hz : ZeroPi2 (presInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
      (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff))) : ZeroPi2 h := by
  classical
  have hzero := (zeroPi2_presInclHom_iff (ρ := treeRel TX) 
    _ _ h.onF _).mp hz
  intro x z hz
  have hcycle := (mem_pi2_iff_bdry2_univCover TX z).mp hz
  have hinj : Function.Injective (chain2 (treeUnivHom TY (h.onV x))) :=
    Finsupp.mapDomain_injective (uvFace_injective TY)
  apply hinj
  rw [chain2_treeUnivHom_square hiff hE]
  aesop

end FiniteChains.Comb.SpanningTree
namespace FiniteChains.Comb.PresGeneratorRelabel
open scoped Classical
/-! Literal cellular isomorphisms for a bijective change of generator
labels, with two-cell labels fixed. Pending final Lean verification. -/

variable {A B J : Type u} [DecidableEq A] [DecidableEq B]
  (e : A ≃ B) (ρ : J → FreeGroup A) (σ : J → FreeGroup B)
  (hrel : ∀ j, σ j = FreeGroup.map e (ρ j))

def forward : Hom (presComplex ρ) (presComplex σ) :=
  presInclHom e e.injective ρ σ id hrel

omit [DecidableEq A] [DecidableEq B] in
include hrel in
theorem inverse_rel (j : J) : ρ j = FreeGroup.map e.symm (σ j) := by
  rw [hrel j, FreeGroup.map.comp]
  simp

def backward : Hom (presComplex σ) (presComplex ρ) :=
  presInclHom e.symm e.symm.injective σ ρ id (inverse_rel e ρ σ hrel)

theorem backward_forward_V (x : (presComplex ρ).V) :
    (backward e ρ σ hrel).onV ((forward e ρ σ hrel).onV x) = x :=
  rfl

theorem backward_forward_E (x : A) :
    (backward e ρ σ hrel).onE ((forward e ρ σ hrel).onE x) = x :=
  e.symm_apply_apply x

theorem backward_forward_F (x : J) :
    (backward e ρ σ hrel).onF ((forward e ρ σ hrel).onF x) = x := rfl

end FiniteChains.Comb.PresGeneratorRelabel
namespace FiniteChains
open BlockFamily
open scoped Classical
section
/-! Core collapse and Hurewicz reflection for arbitrary cell sets.  Only the
individual chains are finitely supported.  Core H2 vanishing is expressed by
injectivity of the genuine finitely supported exponent-sum map.
Pending Lean verification; no finiteness of the core or family is assumed. -/

variable {A B M J : Type} [DecidableEq A] [DecidableEq B]

theorem expMatrix_augmentation (ρ : J → FreeGroup A)
    (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    expMatrix ρ (v.mapRange (augPres ρ) (map_zero _)) =
      (coverSecondBoundary (relSub ρ) ρ v).mapRange (augPres ρ) (map_zero _) := by
  have hadd {I : Type} (x y : I →₀ _) :
      (x + y).mapRange (augPres ρ) (map_zero _) =
        x.mapRange (augPres ρ) (map_zero _) + y.mapRange (augPres ρ) (map_zero _) := by
    aesop
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp_all
  | single j a =>
      simp  [expMatrix, coverSecondBoundary]
      ext i : 1
      change augPres ρ a * _ =
        augPres ρ (a * foxMatrixPres ρ i j)
      rw [map_mul, augPres_foxMatrixPres, expVec_apply]
      rfl

/-- Injectivity on supported core chains reflects vanishing when the extra
coordinates vanish.  This is the actual H2 injection used by terminal B3. -/
theorem corePres_expMatrix_kernel_reflect (core : M → FreeGroup A)
    (extra : J → FreeGroup (A ⊕ B)) (hcore : Function.Injective (expMatrix core))
    (c : (M ⊕ J) →₀ ℤ) (hc : expMatrix (corePres core extra) c = 0)
    (hextra : ∀ j, c (Sum.inr j) = 0) : c = 0 := by
  let d := c.comapDomain Sum.inl Sum.inl_injective.injOn
  have he : Finsupp.mapDomain Sum.inl d = c := by
    apply Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective c
    all_goals grind
  have hd : expMatrix core d = 0 := by
    ext a
    rw [← (by
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add d d hc hd => simp_all [expMatrix]
      | single m n =>
          simp only [Finsupp.mapDomain_single, expMatrix, Finsupp.linearCombination_single,
            Finsupp.smul_apply, smul_eq_mul, expVec_apply]
          change n * Multiplicative.toAdd (expSum _
              (FreeGroup.map Sum.inl _)) =
            _
          rw [expSum_map_inl] : expMatrix (corePres core extra) (Finsupp.mapDomain Sum.inl d) (Sum.inl a) =
      expMatrix core d a), he, hc]
    rfl
  simp_all

theorem corePres_fsAugmentation_reflect (core : M → FreeGroup A)
    (extra : J → FreeGroup (A ⊕ B)) (hcore : Function.Injective (expMatrix core))
    (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra)))
    (hv : FSIsFoxCycle (corePres core extra) v)
    (hextra : ∀ j, augPres (corePres core extra) (v (Sum.inr j)) = 0) :
    ∀ j, augPres (corePres core extra) (v j) = 0 := by
  let c := v.mapRange (augPres _) (map_zero _)
  intro j
  exact congrArg (fun c  => c j) (corePres_expMatrix_kernel_reflect core extra hcore c (by
    rw [expMatrix_augmentation]
    change coverSecondBoundary _ _ v = 0 at hv
    grind) hextra)

namespace CoreSignedCollapse

variable (core : M → FreeGroup A) (extra : J → FreeGroup (A ⊕ B))
  (target : J → FreeGroup B) (rev : J → Bool)
  (hword : ∀ j, dropCore (extra j) = if rev j then (target j)⁻¹ else target j)

/-- The supported signed collapse has support contained in the extra part
of the original chain's support. -/
def cellsFS (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra))) :
    J →₀ MonoidAlgebra ℤ (PresGroup target) :=
  Finsupp.onFinset (v.comapDomain Sum.inr Sum.inr_injective.injOn).support
    (fun j => if rev j then -coefficientMap core extra target rev hword (v (Sum.inr j))
      else coefficientMap core extra target rev hword (v (Sum.inr j))) (by
    aesop)

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem cellsFS_apply
    (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra))) (j : J) :
    cellsFS core extra target rev hword v j =
      if rev j then -coefficientMap core extra target rev hword (v (Sum.inr j))
        else coefficientMap core extra target rev hword (v (Sum.inr j)) := rfl

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem cellsFS_zero : cellsFS core extra target rev hword 0 = 0 := by
  aesop

omit [DecidableEq A] [DecidableEq B] in
theorem cellsFS_add (v w : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra))) :
    cellsFS core extra target rev hword (v + w) =
      cellsFS core extra target rev hword v + cellsFS core extra target rev hword w := by
  ext j : 1
  cases h : rev j <;> simp [cellsFS_apply, h, map_add, add_comm]

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem cellsFS_single_core (m : M)
    (a : MonoidAlgebra ℤ (PresGroup (corePres core extra))) :
    cellsFS core extra target rev hword (Finsupp.single (Sum.inl m) a) = 0 := by
  aesop

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem cellsFS_single_extra (j : J)
    (a : MonoidAlgebra ℤ (PresGroup (corePres core extra))) :
    cellsFS core extra target rev hword (Finsupp.single (Sum.inr j) a) =
      Finsupp.single j (if rev j then -coefficientMap core extra target rev hword a
        else coefficientMap core extra target rev hword a) := by
  ext k : 1
  by_cases h : j = k <;> simp_all

theorem cellsFS_boundary_apply
    (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra))) (b : B) :
    coverSecondBoundary (relSub target) target (cellsFS core extra target rev hword v) b =
      coefficientMap core extra target rev hword
        (coverSecondBoundary (relSub (corePres core extra)) (corePres core extra) v
          (Sum.inr b)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp  [cellsFS_add, hv, hw]
  | single j a =>
      cases j with
      | inl m =>
          simp  [-coverSecondBoundary_single]
          rw [fsCoverSecondBoundary_apply, Finsupp.sum_single_index (zero_mul _),
            matrix_core, mul_zero, map_zero]
      | inr j =>
          simp only [fsCoverSecondBoundary_apply,
            Finsupp.sum_single_index, zero_mul, map_mul, matrix_extra]
          simp

theorem cellsFS_cycle
    (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra)))
    (hv : FSIsFoxCycle (corePres core extra) v) :
    FSIsFoxCycle target (cellsFS core extra target rev hword v) := by
  ext b : 1
  rw [cellsFS_boundary_apply, hv]
  rfl

theorem hurewiczFS_reflect (hcore : Function.Injective (expMatrix core))
    (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra)))
    (hv : FSIsFoxCycle (corePres core extra) v)
    (hz : ∀ j, augPres target (cellsFS core extra target rev hword v j) = 0) :
    ∀ j, augPres (corePres core extra) (v j) = 0 := by
  apply corePres_fsAugmentation_reflect core extra hcore v hv
  intro j
  have ha : augPres target
      (coefficientMap core extra target rev hword _) =
      augPres _ (v (Sum.inr j)) :=
    augQ_mapDomain _ _
  have h := hz j
  grind [cellsFS_apply]

include hword in
theorem fsIsCockcroft (hcore : Function.Injective (expMatrix core))
    (htarget : FSIsCockcroft target) : FSIsCockcroft (corePres core extra) := fun v hv => hurewiczFS_reflect core extra target rev hword hcore v hv
    (htarget _ (cellsFS_cycle core extra target rev hword v hv))

end CoreSignedCollapse
end
/-! The actual initial presentation `relY` is Cockcroft for an arbitrary
acyclic core. All cycle computations use finite-support chains. The
pointwise Fox and first-order augmentation calculations are those of the
original construction; no finite presentation is substituted for the core. -/

variable {I J : Type} [LinearOrder I] [DecidableEq I] (r : J → FreeGroup I)

omit [LinearOrder I] in
theorem expSurjective_of_expMatrix_surjective
    (h : Function.Surjective (expMatrix r)) : ExpSurjective r := by
  aesop

/-- A supported cycle can be read through any additive coefficient
functional which detects one cell. -/
theorem fs_boundary_extract {A L : Type} [DecidableEq A]
    (ρ : L → FreeGroup A) (ψ : MonoidAlgebra ℤ (PresGroup ρ) →+ ℤ)
    (a : A) (k : L) (s : ℤ)
    (hterm : ∀ (j : L) (z : MonoidAlgebra ℤ (PresGroup ρ)),
      ψ (z * foxMatrixPres ρ a j) = if j = k then s * augPres ρ z else 0)
    (v : L →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    ψ (coverSecondBoundary (relSub ρ) ρ v a) = s * augPres ρ (v k) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp  [hv, hw, mul_add]
  | single j z =>
      rw [fsCoverSecondBoundary_apply, Finsupp.sum_single_index _]
      all_goals grind

theorem psiY_mid_cross_zero (hM : ExpSurjective r) (i : I)
    (c : CrossY I) (z : MonoidAlgebra ℤ (GroupY r)) :
    psiY r (i, true)
      (z * foxMatrixPres (relY r) (Sum.inr (i, false)) (Sum.inr (Sum.inr c))) = 0 := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, w⟩ := c
  rw [psiY_cross_term hM]
  all_goals grind

theorem psiY_mid_cell (hM : ExpSurjective r) (i : I)
    (c : CellY I J) (z : MonoidAlgebra ℤ (GroupY r)) :
    psiY r (i, true) (z * foxMatrixPres (relY r) (Sum.inr (i, false)) c) =
      if c = Sum.inr (Sum.inl i) then augPres (relY r) z else 0 := by
  cases c with
  | inl j => simp  [foxMatrix_inr_inl]
  | inr c =>
    cases c with
    | inl k =>
      by_cases hk : k = i
      · subst k
        rw [foxMatrix_inr_mid hM]
        simpa using psiY_mul_sub_one r (i, true) (i, true) z
      · simp [foxMatrix_inr_mid hM, hk]
    | inr c =>
      grind [psiY_mid_cross_zero]

theorem fs_aug_cycle_mid (hM : ExpSurjective r)
    {v : CellY I J →₀ MonoidAlgebra ℤ (GroupY r)}
    (hv : FSIsFoxCycle (relY r) v) (i : I) :
    augPres (relY r) (v (Sum.inr (Sum.inl i))) = 0 := by
  have h := fs_boundary_extract _ (psiY r (i, true)).toAddMonoidHom
    (Sum.inr (i, false)) (Sum.inr (Sum.inl i)) 1
    (by simp_all [psiY_mid_cell]) v
  change coverSecondBoundary _ _ v = 0 at hv
  grind

theorem psiY_cross_mid_zero (hM : ExpSurjective r) {p q : I} (hpq : p < q)
    (u w : Bool) (k : I) (z : MonoidAlgebra ℤ (GroupY r)) :
    psiY r (q, w)
      (z * foxMatrixPres (relY r) (Sum.inr (p, u)) (Sum.inr (Sum.inl k))) = 0 := by
  rw [foxMatrix_inr_mid hM]
  by_cases hk : k = p
  · subst k
    have hne b : (p, b) ≠ (q, w) :=
      fun h => (ne_of_lt hpq) (congrArg Prod.fst h)
    rw [if_pos rfl]
    cases u
    · change psiY r (q, w) (z * (yRing p true - 1)) = 0
      rw [psiY_mul_sub_one r (q, w) (p, true), if_neg (hne true), mul_zero]
    · change psiY r (q, w) (z * -_) = 0
      rw [mul_neg, map_neg, psiY_mul_sub_one r (q, w) (p, false),
        if_neg (hne false), mul_zero, neg_zero]
  grind

theorem psiY_cross_cross_extract (hM : ExpSurjective r)
    (c₀ c : CrossY I) (z : MonoidAlgebra ℤ (GroupY r)) :
    psiY r (c₀.1.1.2, c₀.2.2)
      (z * foxMatrixPres (relY r) (Sum.inr (c₀.1.1.1, c₀.2.1))
        (Sum.inr (Sum.inr c))) =
      if c = c₀ then -augPres (relY r) z else 0 := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, w⟩ := c₀
  by_cases hc : c = (⟨(p, q), hpq⟩, u, w)
  · rw [psiY_cross_term hM]
    grind
  · obtain ⟨⟨⟨p', q'⟩, hpq'⟩, u', w'⟩ := c
    rw [psiY_cross_term hM]
    all_goals grind

theorem psiY_cross_cell (hM : ExpSurjective r) (c₀ : CrossY I)
    (c : CellY I J) (z : MonoidAlgebra ℤ (GroupY r)) :
    psiY r (c₀.1.1.2, c₀.2.2)
      (z * foxMatrixPres (relY r) (Sum.inr (c₀.1.1.1, c₀.2.1)) c) =
      if c = Sum.inr (Sum.inr c₀) then -augPres (relY r) z else 0 := by
  cases c with
  | inl j => simp  [foxMatrix_inr_inl]
  | inr c =>
    grind [psiY_cross_mid_zero, psiY_cross_cross_extract]

theorem fs_aug_cycle_cross (hM : ExpSurjective r)
    {v : CellY I J →₀ MonoidAlgebra ℤ (GroupY r)}
    (hv : FSIsFoxCycle (relY r) v) (c₀ : CrossY I) :
    augPres (relY r) (v (Sum.inr (Sum.inr c₀))) = 0 := by
  have h := fs_boundary_extract _
    (psiY r (c₀.1.1.2, c₀.2.2)).toAddMonoidHom
    (Sum.inr (c₀.1.1.1, c₀.2.1)) (Sum.inr (Sum.inr c₀)) (-1)
    (by simp_all [psiY_cross_cell]) v
  change coverSecondBoundary _ _ v = 0 at hv
  grind

/-- The same concrete initial presentation as in Lemma 3.1, now for any
sets of core generators and core relators. -/
theorem fsIsCockcroft_relY (hMs : ExpSurjective r)
    (hMi : Function.Injective (expMatrix r)) : FSIsCockcroft (relY r) := by
  let extra  := fun c => relY r (Sum.inr c)
  have href := corePres_fsAugmentation_reflect r extra hMi
  rw [(by
    aesop : corePres r extra = relY r)] at href
  grind [fs_aug_cycle_mid, fs_aug_cycle_cross, FSIsCockcroft]

theorem fsIsCockcroft_relY_of_expMatrix_bijective
    (hM : Function.Bijective (expMatrix r)) : FSIsCockcroft (relY r) :=
  fsIsCockcroft_relY r (expSurjective_of_expMatrix_surjective r hM.2) hM.1

end FiniteChains
namespace FiniteChains
open BlockFamily
open scoped Classical
section
/-! An arbitrary wedge of finite Cockcroft presentations is Cockcroft for
actual supported chains.  Retraction onto one factor reads its finite cycle
directly; no finiteness of the family or ambient alphabet is imposed.
Pending Lean verification. -/

variable {A B J L : Type} [DecidableEq A] [DecidableEq B] [Fintype J]
  {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
  {f : A → B} {g : J → L} {r : FreeGroup B →* FreeGroup A}
  (hb : IsBlock ρ τ f g r)

omit [DecidableEq A] [Fintype J] in
theorem IsBlock.retract_hom_apply (x : PresGroup ρ) : hb.retract (hb.hom x) = x := by
  induction x using QuotientGroup.induction_on with
  | H w =>
      change QuotientGroup.mk _ = QuotientGroup.mk w
      rw [hb.retract_map]

def IsBlock.retractCoefficient :
    MonoidAlgebra ℤ (PresGroup τ) →+* MonoidAlgebra ℤ (PresGroup ρ) :=
  MonoidAlgebra.mapDomainRingHom ℤ hb.retract

omit [DecidableEq A] [Fintype J] in
theorem IsBlock.retractCoefficient_ringHom (x : MonoidAlgebra ℤ (PresGroup ρ)) :
    hb.retractCoefficient (hb.ringHom x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp  [hx, hy]
  | single a n =>
      change MonoidAlgebra.mapDomain hb.retract (MonoidAlgebra.mapDomain hb.hom _) = _
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, hb.retract_hom_apply]

/-- Reading a factor's coefficients through its actual retraction commutes
with the boundary at every generator in that factor. -/
theorem IsBlock.fsRetract_boundary (v : L →₀ MonoidAlgebra ℤ (PresGroup τ)) (a : A) :
    (∑ j : J, hb.retractCoefficient (v (g j)) * foxMatrixPres ρ a j) =
      hb.retractCoefficient (coverSecondBoundary (relSub τ) τ v (f a)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
      simp  [add_mul, Finset.sum_add_distrib, hv, hw]
  | single l c =>
      by_cases hl : l ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hl
        simp  [-coverSecondBoundary_single, Finsupp.single_apply, hb.cell_injective.eq_iff,
          apply_ite hb.retractCoefficient]
        simp  [-coverSecondBoundary_single, fsCoverSecondBoundary_apply, hb.foxMatrix_block, hb.retractCoefficient_ringHom]
      · rw [fsCoverSecondBoundary_apply, Finsupp.sum_single_index (zero_mul _), (by
          change quotRingHom ℤ _ _ = 0
          rw [hb.fox_outside a l hl, map_zero] : foxMatrixPres τ _ l = 0)]
        simp_all

variable {S : Type} {X C : S → Type} [DecidableEq S]
  [∀ s, DecidableEq (X s)] [∀ s, Fintype (C s)]

/-- The indexing family is arbitrary.  Only each individual block has a
finite cell set, as do the genuine genus spines. -/
theorem fsIsCockcroft_sigmaWedgeRel (rels : ∀ s, C s → FreeGroup (X s))
    (h : ∀ s, IsCockcroft (rels s)) : FSIsCockcroft (sigmaWedgeRel rels) := by
  rintro v hv ⟨s, j⟩
  exact (augQ_mapDomain (isBlock_sigmaWedge rels s).retract _).symm.trans ((h s) _ (by
        intro a
        rw [(isBlock_sigmaWedge rels s).fsRetract_boundary, hv, Finsupp.zero_apply, map_zero] : IsFoxCycle (rels s) (fun j => (isBlock_sigmaWedge rels s).retractCoefficient (v ((Sigma.mk s) j)))) j)

end
end FiniteChains
namespace FiniteChains
section
/-!
The actual B1 chain identity for simultaneous block substitution, with finite
support in every cell index. Its base-change boundary uses the existing
`coeffF`, and its target boundary is `coverSecondBoundary`.

Together with the block-local B2 assembly, injectivity of the substituted
group map yields generation by original-group Fox cycles. The proof uses
the existing finite-support coset-slice theorem, not an assumed global
generation statement. Geometric B1 and block-local B2 remain the stated
inputs. This source has not been compiled under the current workflow.
-/

section RingMap

variable {R S : Type*} [Ring R] [Ring S] {J I : Type*}

/-- Extend every finite matrix column along a coefficient ring homomorphism. -/
def fsRingMapBoundary (φ : R →+* S) (A : J → I →₀ R) :
    (J →₀ S) →ₗ[S] (I →₀ S) :=
  Finsupp.linearCombination S (fun j => (A j).mapRange φ (map_zero _))

/-- The base-changed boundary commutes with the actual coefficient map. -/
theorem fsRingMapBoundary_mapRange (φ : R →+* S) (A : J → I →₀ R)
    (y : J →₀ R) :
    fsRingMapBoundary φ A (y.mapRange φ (map_zero _)) =
      (Finsupp.linearCombination R A y).mapRange φ (map_zero _) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
      rw [Finsupp.mapRange_add, map_add, map_add, Finsupp.mapRange_add, hy, hz] <;>
        exact fun a b => map_add φ a b
  | single j a =>
      simp  [fsRingMapBoundary]
      aesop

end RingMap

section GroupMap

variable {G G' : Type*} [Group G] [Group G'] {J I : Type*}

/-- For an injective group map, the cycles of the base-changed finite-support
matrix are generated by coefficient images of original-group cycles. -/
theorem fs_cycle_mem_span_groupMap_cycles (f : G →* G') (hf : Function.Injective f)
    (A : J → I →₀ MonoidAlgebra ℤ G) (x : J →₀ MonoidAlgebra ℤ G')
    (hx : fsRingMapBoundary (MonoidAlgebra.mapDomainRingHom ℤ f) A x = 0) :
    x ∈ Submodule.span (MonoidAlgebra ℤ G')
      {v : J →₀ MonoidAlgebra ℤ G' | ∃ y : J →₀ MonoidAlgebra ℤ G,
        Finsupp.linearCombination (MonoidAlgebra ℤ G) A y = 0 ∧
        v = y.mapRange (MonoidAlgebra.mapDomainRingHom ℤ f) (map_zero _)} := by
  classical
  let H := f.range
  let e : G ≃* H := MonoidHom.ofInjective hf
  let φ : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ H :=
    MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom
  let ψ : MonoidAlgebra ℤ H →+* MonoidAlgebra ℤ G :=
    MonoidAlgebra.mapDomainRingHom ℤ e.symm.toMonoidHom
  let θ  :=
    MonoidAlgebra.mapDomainRingHom ℤ f
  have hφ : ∀ a, subRingHom H (φ a) = θ a := by
    intro a
    change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ a) = MonoidAlgebra.mapDomain _ a
    rw [← MonoidAlgebra.mapDomain_comp]
    rfl
  have hφψ : ∀ a, φ (ψ a) = a := by
    intro a
    change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ a) = a
    rw [← MonoidAlgebra.mapDomain_comp]
    simp
  have hφinj : Function.Injective φ := fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective e.injective (congrArg MonoidAlgebra.coeff h))
  let A'  :=
    fun j => (A j).mapRange φ (map_zero _)
  have hboundary : fsExtendedBoundary H A' = fsRingMapBoundary θ A := by
    ext j a
    simp  [fsExtendedBoundary, fsRingMapBoundary]
    aesop
  refine Submodule.span_mono ?_ (fs_cycle_mem_span_subgroup_cycles H A' x (by
    grind))
  rintro v ⟨w, hw, rfl⟩
  let y := w.mapRange ψ (map_zero _)
  have hy : y.mapRange φ (map_zero _) = w := by
    aesop
  refine ⟨y, ?_, ?_⟩
  · have hb : (Finsupp.linearCombination (MonoidAlgebra ℤ G) A y).mapRange
        φ (map_zero _) = 0 := by
      rw [← fsRingMapBoundary_mapRange]
      change Finsupp.linearCombination _ A'
        _ = 0
      simp_all
    simp_all
  · apply Finsupp.ext
    intro j
    change subRingHom H _ = θ (ψ _)
    rw [← hφ, hφψ]

end GroupMap

namespace BlockFamily

section ChainColumns

variable {Jr Sx R : Type u} {Mt : Sx → Type u} [Ring R]

/-- The filling of one block, in the actual substituted cell coordinates. -/
def fsSurfaceChain (c : ∀ s, Mt s →₀ R) (s : Sx) : (Jr ⊕ (Σ s, Mt s)) →₀ R :=
  (c s).mapDomain (fun m => Sum.inr ⟨s, m⟩)

@[simp] theorem fsSurfaceChain_inl (c : ∀ s, Mt s →₀ R) (s : Sx) (j : Jr) :
    fsSurfaceChain c s (Sum.inl j) = 0 := by
  apply Finsupp.mapDomain_notin_range
  simp

@[simp] theorem fsSurfaceChain_inr (c : ∀ s, Mt s →₀ R) (s : Sx) (m : Mt s) :
    fsSurfaceChain (Jr := Jr) c s (Sum.inr ⟨s, m⟩) = c s m := by
  apply Finsupp.mapDomain_apply_of_injective
  intro a b h
  grind

theorem fsSurfaceChain_inr_of_ne (c : ∀ s, Mt s →₀ R) {s t : Sx}
    (hst : s ≠ t) (m : Mt t) :
    fsSurfaceChain (Jr := Jr) c s (Sum.inr ⟨t, m⟩) = 0 := by
  apply Finsupp.mapDomain_notin_range
  grind

@[simp] theorem fsCellsBase_single_inl (c : ∀ s, Mt s →₀ R) (j : Jr) :
    fsCellsBase c (Finsupp.single (Sum.inl j) 1) = Finsupp.single (Sum.inl j) 1 := by
  classical
  ext k
  cases k with
  | inl i => simp only [fsCellsBase_inl, Finsupp.single_apply, Sum.inl.injEq]
  | inr p => obtain ⟨s, m⟩ := p; simp

@[simp] theorem fsCellsBase_single_inr (c : ∀ s, Mt s →₀ R) (s : Sx) :
    fsCellsBase (Jr := Jr) c (Finsupp.single (Sum.inr s) 1) = fsSurfaceChain c s := by
  classical
  ext k
  cases k with
  | inl j => simp
  | inr p =>
      obtain ⟨t, m⟩ := p
      by_cases hst : s = t
      · subst t
        simp
      · simp [hst, fsSurfaceChain_inr_of_ne c hst m]

/-- Include old generator chains by extension by zero on the internal ones. -/
def fsOldOneIncl {α Z : Type u} : (α →₀ R) →ₗ[R] ((α ⊕ Z) →₀ R) where
  toFun x := Finsupp.sumElim x 0
  map_add' x y := by aesop
  map_smul' a x := by aesop

@[simp] theorem fsOldOneIncl_inl {α Z : Type u} (x : α →₀ R) (i : α) :
    fsOldOneIncl (Z := Z) x (Sum.inl i) = x i := rfl

@[simp] theorem fsOldOneIncl_inr {α Z : Type u} (x : α →₀ R) (z : Z) :
    fsOldOneIncl x (Sum.inr z) = 0 := rfl

theorem fsOldOneIncl_injective {α Z : Type u} :
    Function.Injective (fsOldOneIncl (α := α) (Z := Z) (R := R)) := by
  intro x y h
  ext i
  exact congrArg (fun z  => z (Sum.inl i)) h

end ChainColumns

section Substitution

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}
  [DecidableEq α] [DecidableEq Sx] [∀ s, DecidableEq (Zt s)]
  (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s, Mt s → FreeGroup (α ⊕ Zt s))
  (hfill : FilledF ρ bsub)

local notation "R'" => MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub))
local notation "R₀" => MonoidAlgebra ℤ (PresGroup ρ)

/-- The old Fox boundary over the actual substituted group ring. -/
def fsFoxPushBoundary : ((Jr ⊕ Sx) →₀ R') →ₗ[R'] (α →₀ R') :=
  fsRingMapBoundary (coeffF ρ bsub hfill)
    (fun k => coverFoxGradient (relSub ρ) (ρ k))

omit [DecidableEq Sx] [∀ s, DecidableEq (Zt s)] in
@[simp] theorem fsFoxPushBoundary_single (k : Jr ⊕ Sx) (i : α) :
    fsFoxPushBoundary ρ bsub hfill (Finsupp.single k 1) i =
      coeffF ρ bsub hfill (foxMatrixPres ρ i k) := by
  simp  [fsFoxPushBoundary, fsRingMapBoundary]
  rfl

/-- B1 in finite-support coordinates: the surface filling has the replaced
polygon's old boundary and zero internal boundary in its own block. -/
structure IsFillingFS (c : ∀ s, Mt s →₀ R') : Prop where
  base : ∀ (s : Sx) (i : α),
    (c s).sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inl i) (Sum.inr ⟨s, m⟩)) =
        coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inr s))
  internal : ∀ (s : Sx) (z : Zt s),
    (c s).sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0

/-- A geometric B1 calculation on each finite block supplies the supported
input without imposing any finiteness on the family or the old presentation. -/
theorem isFillingFS_of_finite_blocks [∀ s, Fintype (Mt s)]
    (c : ∀ s, Mt s →₀ R')
    (hbase : ∀ (s : Sx) (i : α), ∑ m : Mt s, c s m *
      foxMatrixPres (substPresF ρ bsub) (Sum.inl i) (Sum.inr ⟨s, m⟩) =
        coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inr s)))
    (hinternal : ∀ (s : Sx) (z : Zt s), ∑ m : Mt s, c s m *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) = 0) :
    IsFillingFS ρ bsub hfill c where
  base s i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    grind
  internal s z := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp_all

theorem fsSurfaceChain_boundary_apply (c : ∀ s, Mt s →₀ R') (s : Sx)
    (i : α ⊕ (Σ s, Zt s)) :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)
        (fsSurfaceChain c s) i =
      (c s).sum (fun m a => a *
        foxMatrixPres (substPresF ρ bsub) i (Sum.inr ⟨s, m⟩)) := by
  rw [fsCoverSecondBoundary_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)

/-- B1 extends from every single actual surface filling to the full
simultaneous substitution chain map, without finite index assumptions. -/
theorem fsCellsBase_chainMap (c : ∀ s, Mt s →₀ R')
    (hc : IsFillingFS ρ bsub hfill c) :
    (coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)).comp
        (fsCellsBase c) =
      fsOldOneIncl.comp (fsFoxPushBoundary ρ bsub hfill) := by
  classical
  apply Finsupp.lhom_ext
  intro k a
  rw [← Finsupp.smul_single_one k a, map_smul, map_smul]
  congr 1
  simp
  cases k with
  | inl j =>
      ext i : 1
      cases i with
      | inl i =>
          rw [fsCoverSecondBoundary_apply]
          simp [foxMatrix_inl_inl ρ bsub hfill]
      | inr p =>
          rw [fsCoverSecondBoundary_apply]
          simp [foxMatrix_inr_inl ρ bsub]
  | inr s =>
      rw [fsCellsBase_single_inr]
      ext i : 1
      cases i with
      | inl i =>
          rw [fsOldOneIncl_inl, fsFoxPushBoundary_single, fsSurfaceChain_boundary_apply]
          exact hc.base s i
      | inr p =>
          obtain ⟨t, z⟩ := p
          rw [fsOldOneIncl_inr, fsSurfaceChain_boundary_apply]
          by_cases hst : s = t
          · subst t
            exact hc.internal s z
          · simp [foxMatrix_inr_inr_of_ne ρ bsub hst z]

/-- The supported structural map carries the actual old boundary to the
actual new boundary using the existing coefficient homomorphism. -/
theorem fsCellsF_boundary (c : ∀ s, Mt s →₀ R')
    (hc : IsFillingFS ρ bsub hfill c) (y : (Jr ⊕ Sx) →₀ R₀) :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)
        (fsCellsF ρ bsub hfill c y) =
      fsOldOneIncl ((coverSecondBoundary (relSub ρ) ρ y).mapRange
        (coeffF ρ bsub hfill) (map_zero _)) := by
  have h := LinearMap.congr_fun (fsCellsBase_chainMap ρ bsub hfill c hc)
    (y.mapRange (coeffF ρ bsub hfill) (map_zero _))
  change _ = fsOldOneIncl _ at h
  rw [fsFoxPushBoundary, fsRingMapBoundary_mapRange] at h
  exact h

/-- Full arbitrary-family generation by actual original-group cycles. The
only remaining inputs are the geometric B1 filling, block-local B2, and the
already separately constructed injection of presentation groups. -/
theorem fsGenerates_familySubst (c : ∀ s, Mt s →₀ R')
    (hc : IsFillingFS ρ bsub hfill c)
    (hblock : BlockSurfaceGeneratesFS ρ bsub c)
    (hinj : Function.Injective (substHomF ρ bsub hfill))
    (x : (Jr ⊕ (Σ s, Mt s)) →₀ R')
    (hx : coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x = 0) :
    x ∈ Submodule.span R'
      {v : (Jr ⊕ (Σ s, Mt s)) →₀ R' | ∃ y : (Jr ⊕ Sx) →₀ R₀,
        coverSecondBoundary (relSub ρ) ρ y = 0 ∧ v = fsCellsF ρ bsub hfill c y} := by
  obtain ⟨y, hy, hxy⟩ := (by
    obtain ⟨y, hy, _, _⟩ := fsCellsBase_preimage_of_internal_zero ρ bsub c hblock x
      (fun s z => congrArg (fun v => v (Sum.inr ⟨s, z⟩)) hx)
    refine ⟨y, ?_, hy⟩
    apply fsOldOneIncl_injective (Z := Σ s, Zt s)
    rw [map_zero]
    have h := LinearMap.congr_fun (fsCellsBase_chainMap ρ bsub hfill c hc) y
    change coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)
      (fsCellsBase c y) = fsOldOneIncl (fsFoxPushBoundary ρ bsub hfill y) at h
    rw [hy, hx] at h
    exact h.symm : ∃ y : (Jr ⊕ Sx) →₀ R', fsFoxPushBoundary ρ bsub hfill y = 0 ∧
      fsCellsBase c y = x)
  have hmem := fs_cycle_mem_span_groupMap_cycles _ hinj
    (fun k => coverFoxGradient _ _) y hy
  rw [← hxy]
  clear hy hxy
  induction hmem using Submodule.span_induction with
  | mem v hv =>
      aesop
  | zero =>
      simp
  | add v w hv hw hv' hw' =>
      aesop
  | smul a v hv hv' =>
      aesop

end Substitution

end BlockFamily
end
open BlockFamily
/-! The triangular two-chain isomorphism for simultaneous slides over a
fixed core. Both the family and the core may have infinitely many cells.
Each input chain uses finitely many of the finite correction columns.

-/

variable {C S I R : Type u} [Ring R]

@[simp] theorem fsOldOneIncl_single (c : C) (a : R) :
    fsOldOneIncl (Z := S) (Finsupp.single c a) = Finsupp.single (Sum.inl c) a := by
  simp [fsOldOneIncl]

/-- The off-diagonal correction has values entirely in the retained core. -/
def coreSlideCorrection (lam : S → C →₀ R) :
    ((C ⊕ S) →₀ R) →ₗ[R] ((C ⊕ S) →₀ R) :=
  Finsupp.linearCombination R
    (Sum.elim (fun _ : C => 0) (fun s => fsOldOneIncl (lam s)))

@[simp] theorem coreSlideCorrection_single_inl (lam : S → C →₀ R) (c : C) (a : R) :
    coreSlideCorrection lam (Finsupp.single (Sum.inl c) a) = 0 := by
  simp [coreSlideCorrection]

@[simp] theorem coreSlideCorrection_single_inr (lam : S → C →₀ R) (s : S) (a : R) :
    coreSlideCorrection lam (Finsupp.single (Sum.inr s) a) = a • fsOldOneIncl (lam s) := by
  simp [coreSlideCorrection]

theorem coreSlideCorrection_core (lam : S → C →₀ R) (x : C →₀ R) :
    coreSlideCorrection lam (fsOldOneIncl x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => grind
  | single c a => simp

theorem coreSlideCorrection_square (lam : S → C →₀ R) (x : (C ⊕ S) →₀ R) :
    coreSlideCorrection lam (coreSlideCorrection lam x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => grind
  | single c a =>
      cases c with
      | inl c => simp
      | inr s =>
          rw [coreSlideCorrection_single_inr, map_smul, coreSlideCorrection_core, smul_zero]

def coreSlideForward (lam : S → C →₀ R) :
    ((C ⊕ S) →₀ R) →ₗ[R] ((C ⊕ S) →₀ R) :=
  LinearMap.id - coreSlideCorrection lam

def coreSlideReverse (lam : S → C →₀ R) :
    ((C ⊕ S) →₀ R) →ₗ[R] ((C ⊕ S) →₀ R) :=
  LinearMap.id + coreSlideCorrection lam

@[simp] theorem coreSlideForward_reverse (lam : S → C →₀ R) (x : (C ⊕ S) →₀ R) :
    coreSlideForward lam (coreSlideReverse lam x) = x := by
  simp [coreSlideForward, coreSlideReverse, coreSlideCorrection_square]

@[simp] theorem coreSlideReverse_forward (lam : S → C →₀ R) (x : (C ⊕ S) →₀ R) :
    coreSlideReverse lam (coreSlideForward lam x) = x := by
  simp [coreSlideForward, coreSlideReverse, coreSlideCorrection_square]

/-- A column calculation suffices for the simultaneous boundary identity. -/
theorem coreSlide_boundary (lam : S → C →₀ R)
    (old new : ((C ⊕ S) →₀ R) →ₗ[R] (I →₀ R))
    (hcore : ∀ c, new (Finsupp.single (Sum.inl c) 1) = old (Finsupp.single (Sum.inl c) 1))
    (hextra : ∀ s, new (Finsupp.single (Sum.inr s) 1) =
      old (Finsupp.single (Sum.inr s) 1) + old (fsOldOneIncl (lam s)))
    (x : (C ⊕ S) →₀ R) : new x = old (coreSlideReverse lam x) := by
  have hm : new = old.comp (coreSlideReverse lam) := by
    apply Finsupp.lhom_ext
    intro k a
    rw [← Finsupp.smul_single_one k a, map_smul, map_smul]
    cases k <;> simp_all [coreSlideReverse]
  simp_all

theorem coreSlideForward_aug_zero (lam : S → C →₀ R) (ε : R →+* ℤ)
    (x : (C ⊕ S) →₀ R) (hx : ∀ k, ε (x k) = 0) (j : C ⊕ S) :
    ε (coreSlideForward lam x j) = 0 := by
  have hc : ε (coreSlideCorrection lam x j) = 0 := by
    rw [coreSlideCorrection, Finsupp.linearCombination_apply, Finsupp.sum_apply,
      map_finsuppSum]
    apply Finset.sum_eq_zero
    simp_all
  change ε (x j - coreSlideCorrection lam x j) = 0
  grind

end FiniteChains
