module

public import RequestProject.Cellulation
public import RequestProject.HomologyComparison
public import RequestProject.PresentationDisks

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open scoped Classical

namespace FiniteChains.Comb.StrictNormalized

variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- The normalized strict edge-chain map of an arbitrary monotone map. -/
def mapOne (f : P → Q) (hf : Monotone f) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge Q →₀ ℤ) :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap f hf)).comp (chain1 (strictOrderIncl P)))

theorem mapOne_single (f : P → Q) hf e n :
    mapOne f hf (Finsupp.single e n) =
      n • normalizeOrdEdge ⟨(f e.1.1, f e.1.2), hf e.2.le⟩ := by
  change normalizeOrdChain1 (Finsupp.mapDomain (orderCxMap f hf).onE
    (Finsupp.mapDomain (strictOrderIncl P).onE (Finsupp.single e n))) = _
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, normalizeOrdChain1_single]
  rfl

theorem mapOne_strict (f : P → Q) hf c :
    mapOne f hf.monotone c = chain1 (strictOrderCxMap f hf) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    simp [mapOne_single, normalizeOrdEdge, (hf e.2).ne, chain1, strictOrderCxMap]

theorem mapOne_id (c : StrictOrdEdge P →₀ ℤ) : mapOne id monotone_id c = c :=
  normalizedStrictChain1_id c

theorem mapOne_comp (f : P → Q) hf (g : Q → R) hg
    c :
    mapOne g hg (mapOne f hf c) = mapOne (g ∘ f) (hg.comp hf) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    rw [mapOne_single, map_smul]
    by_cases h : f e.1.1 = f e.1.2
    · simp_all [normalizeOrdEdge, mapOne_single]
    · simp_all [normalizeOrdEdge, mapOne_single]

/-- Exact naturality of normalization under a strict change of coordinates. -/
theorem mapOne_semiconj e he
    (g : P → P) hg (h : Q → Q) hh
    (hs : ∀ x, e (g x) = h (e x)) c :
    chain1 (strictOrderCxMap e he) (normalizedStrictChain1 g hg c) =
      normalizedStrictChain1 h hh (chain1 (strictOrderCxMap e he) c) := by
  change chain1 (strictOrderCxMap e he) (mapOne g hg c) =
    mapOne h hh (chain1 (strictOrderCxMap e he) c)
  rw [← mapOne_strict, ← mapOne_strict, mapOne_comp, mapOne_comp]
  have heq : e ∘ g = h ∘ e := funext hs
  simp_all

end FiniteChains.Comb.StrictNormalized

namespace FiniteChains.PresModel

open Comb
variable {A J : Type u}

/-! The actual normalized attaching-circle fundamental chain reads the
exponent vector in the subdivided rose. -/

def roseIntegerBaseEdge (a : A) (b : Bool) : StrictOrdEdge (Rose A) :=
  ⟨(Rose.base, Rose.edg a b), lt_of_le_of_ne (Rose.base_le_edg a b) (by simp)⟩

def roseIntegerMidEdge (a : A) (b : Bool) : StrictOrdEdge (Rose A) :=
  ⟨(Rose.mid a, Rose.edg a b), lt_of_le_of_ne (Rose.mid_le_edg a b) (by simp)⟩

def roseIntegerGeneratorChain (a : A) : StrictOrdEdge (Rose A) →₀ ℤ :=
  Finsupp.single (roseIntegerBaseEdge a false) 1 -
    Finsupp.single (roseIntegerMidEdge a false) 1 +
    Finsupp.single (roseIntegerMidEdge a true) 1 -
    Finsupp.single (roseIntegerBaseEdge a true) 1

def roseIntegerRealize : (A →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (Rose A) →₀ ℤ) :=
  Finsupp.linearCombination ℤ roseIntegerGeneratorChain

theorem roseIntegerGeneratorChain_selected (a b : A) :
    roseIntegerGeneratorChain a (roseIntegerMidEdge b true) = if a = b then 1 else 0 := by
  have hb s : roseIntegerBaseEdge a s ≠ roseIntegerMidEdge b true := by
    intro h
    have he := congrArg (fun e : StrictOrdEdge (Rose A) => e.val.1) h
    change Rose.base = Rose.mid b at he
    cases he
  have hm : roseIntegerMidEdge a false ≠ roseIntegerMidEdge b true := by
    intro h
    have he := congrArg (fun e : StrictOrdEdge (Rose A) => e.val.2) h
    change Rose.edg a false = Rose.edg b true at he
    cases he
  have he : roseIntegerMidEdge a true = roseIntegerMidEdge b true ↔ a = b := by
    constructor
    · intro h
      exact Rose.mid.inj (congrArg (fun e : StrictOrdEdge (Rose A) => e.val.1) h)
    · rintro rfl
      rfl
  simp_all [roseIntegerGeneratorChain, Finsupp.single_apply]

theorem roseIntegerRealize_selected c (a : A) :
    roseIntegerRealize c (roseIntegerMidEdge a true) = c a := by
  induction c using Finsupp.induction_linear <;> simp_all [map_add, Finsupp.add_apply, roseIntegerRealize, Finsupp.linearCombination_single, Finsupp.smul_apply, roseIntegerGeneratorChain_selected, Finsupp.single_apply]

theorem roseIntegerRealize_injective : Function.Injective (roseIntegerRealize (A := A)) := by
  intro c d h
  apply Finsupp.ext
  intro a
  have he := congrArg (fun z => z (roseIntegerMidEdge a true)) h
  simpa only [roseIntegerRealize_selected] using he

theorem roseIntegerGeneratorChain_cycle a :
    Comb.bdry1 (strictOrderCx (Rose A)) (roseIntegerGeneratorChain a) = 0 := by
  simp only [roseIntegerGeneratorChain, map_sub, map_add, Comb.bdry1_single (X := strictOrderCx (Rose A)),
    Finsupp.linearCombination_single, one_smul]
  change (Finsupp.single (Rose.edg a false) 1 - Finsupp.single Rose.base 1) -
      (Finsupp.single (Rose.edg a false) 1 - Finsupp.single (Rose.mid a) 1) +
      (Finsupp.single (Rose.edg a true) 1 - Finsupp.single (Rose.mid a) 1) -
      (Finsupp.single (Rose.edg a true) 1 - Finsupp.single Rose.base 1) = 0
  abel

theorem roseIntegerRealize_cycle c :
    Comb.bdry1 (strictOrderCx (Rose A)) (roseIntegerRealize c) = 0 := by
  induction c using Finsupp.induction_linear <;> simp_all [roseIntegerRealize, roseIntegerGeneratorChain_cycle]

theorem mapOne_single_of_endpoints {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    f hf (e : StrictOrdEdge P) (d : StrictOrdEdge Q)
    (he : (f e.val.1, f e.val.2) = d.val) :
    StrictNormalized.mapOne f hf (Finsupp.single e 1) = Finsupp.single d 1 := by
  erw [StrictNormalized.mapOne_single, one_smul]
  have hn : f e.val.1 ≠ f e.val.2 := by
    grind
  simp_all [normalizeOrdEdge]

variable (w : J → List (A × Bool)) (j : J)

theorem relatorCircleLetterChain_exponent k :
    StrictNormalized.mapOne (fun x : RelatorCircle w j => aFun w x.val)
      ((aFun_monotone w).comp (fun _ _ h => h)) (relatorCircleLetterChain w j k) =
        if (w j)[k.val].2 then roseIntegerGeneratorChain (w j)[k.val].1
          else -roseIntegerGeneratorChain (w j)[k.val].1 := by
  let f := fun x : RelatorCircle w j => aFun w x.val
  let hf : Monotone f := (aFun_monotone w).comp (fun _ _ h => h)
  have hp := List.getElem?_eq_getElem k.isLt
  have hmid :=
    aFun_pt_cmid_of_get w hp
  have hL :=
    aFun_pt_cedgL_of_get w hp
  have hR :=
    aFun_pt_cedgR_of_get w hp
  have h₀ := mapOne_single_of_endpoints f hf (relatorCircleEdge0 w j k)
    (roseIntegerBaseEdge (w j)[k.val].1 (!(w j)[k.val].2)) (Prod.ext rfl hL)
  have h₁ := mapOne_single_of_endpoints f hf (relatorCircleEdge1 w j k)
    (roseIntegerMidEdge (w j)[k.val].1 (!(w j)[k.val].2)) (Prod.ext hmid hL)
  have h₂ := mapOne_single_of_endpoints f hf (relatorCircleEdge2 w j k)
    (roseIntegerMidEdge (w j)[k.val].1 (w j)[k.val].2) (Prod.ext hmid hR)
  have h₃ := mapOne_single_of_endpoints f hf (relatorCircleEdge3 w j k)
    (roseIntegerBaseEdge (w j)[k.val].1 (w j)[k.val].2) (Prod.ext rfl hR)
  change StrictNormalized.mapOne f hf (relatorCircleLetterChain w j k) = _
  erw [relatorCircleLetterChain, map_sub, map_add, map_sub, h₀, h₁, h₂, h₃]
  cases (w j)[k.val].2 <;> simp only [Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_false, if_true, roseIntegerGeneratorChain]
  abel

theorem pathChain_eq_sum_get (l : List (A × Bool)) :
    pathChain l = ∑ k : Fin l.length,
      if l[k.val].2 then Finsupp.single l[k.val].1 1 else -Finsupp.single l[k.val].1 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    erw [pathChain_cons]
    change _ = ∑ k : Fin (l.length + 1),
      if (p :: l)[k.val].2 then Finsupp.single (p :: l)[k.val].1 1
        else -Finsupp.single (p :: l)[k.val].1 1
    erw [Fin.sum_univ_succ]
    simpa

theorem expVec_mk_eq_pathChain (l : List (A × Bool)) :
    FiniteChains.expVec (FreeGroup.mk l) = pathChain l := congrArg Multiplicative.toAdd (Comb.expVec_pathChain l)

/-- Exact exponent-vector formula for the normalized image of the genuine
attaching-circle fundamental chain; valid also for the empty circle. -/
theorem relatorCircleFundamentalChain_exponent :
    StrictNormalized.mapOne (fun x : RelatorCircle w j => aFun w x.val)
      ((aFun_monotone w).comp fun _ _ h => h) (relatorCircleFundamentalChain w j) =
        roseIntegerRealize (FiniteChains.expVec (FreeGroup.mk (w j))) := by
  erw [relatorCircleFundamentalChain, map_sum]
  simp_rw [relatorCircleLetterChain_exponent]
  erw [expVec_mk_eq_pathChain, pathChain_eq_sum_get, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases (w j)[k.val].2 <;>
    simp only [Bool.false_eq_true, if_false, if_true, map_neg,
      roseIntegerRealize, Finsupp.linearCombination_single, one_smul]

end FiniteChains.PresModel

namespace FiniteChains.PresModel.IdentityChains

open Comb Comb.StrictNormalized
variable {α J : Type u} (w : J → List (α × Bool))

def cover : IsPosetCover (id : PresPos w → PresPos w) :=
  ⟨monotone_id, Function.surjective_id,
    fun _ b h => ⟨b, ⟨h, rfl⟩, fun _ hz => hz.2⟩,
    fun _ b h => ⟨b, ⟨h, rfl⟩, fun _ hz => hz.2⟩⟩

/-- In the identity cover the actual lifted-apex labels are exactly the original labels. -/
def relatorEquiv : J ≃ PresCoverRelator w id where
  toFun j := ⟨(apexOf w j, j), rfl⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.2.symm rfl)

abbrev Base := {p : PresPos w // p ∈ coneAdjBaseSet}

def baseIso : Base w ≃o CylBase w := coneAdjBaseOrderIso

def baseProjection :=
  chain1 (strictOrderCxMap (baseIso w) (baseIso w).strictMono)

theorem baseProjection_injective : Function.Injective (baseProjection w) :=
  Finsupp.mapDomain_injective
    (strictOrderCxMap_onE_injective (baseIso w) (baseIso w).strictMono (baseIso w).injective)

theorem baseIso_collapse p :
    baseIso w (presCoverCylinderCollapse w id (cover w) p) =
      cylCollapse (aHom w) (baseIso w p) :=
  cylinderCoverCollapse_projection w (coneAdjCoverBaseEnd_isPosetCover id (cover w)) p

theorem baseProjection_collapse c :
    baseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) =
      normalizedStrictChain1 (cylCollapse (aHom w)) (cylCollapse_monotone (aHom w))
        (baseProjection w c) :=
  mapOne_semiconj (baseIso w) (baseIso w).strictMono _ _ _ _ (baseIso_collapse w) c

def circleIntoCylinder j : RelatorCircle w j → CylBase w :=
  fun x => cylOuter (aHom w) x.val

theorem circleIntoCylinder_strictMono j : StrictMono (circleIntoCylinder w j) := by
  solve_by_elim

def cylinderBoundary j :=
  mapOne (circleIntoCylinder w j) (circleIntoCylinder_strictMono w j).monotone
    (relatorCircleFundamentalChain w j)

theorem baseIso_circle p x :
    baseIso w (presCoverCircleCylinderInclusion w id (cover w) p x) =
      circleIntoCylinder w p.1.2 x := by
  apply Sum.inl_injective
  exact (coneAdjCoverBaseEnd_spec id
    (presCoverCircleCylinderInclusion w id (cover w) p x)).trans
      (presCoverConeCircleOrderIso_symm_projection w id (cover w) p.1.1 p.1.2 p.2 x)

theorem baseProjection_relatorBoundary p :
    baseProjection w (presCoverCylinderRelatorBoundary w id (cover w) p) =
      cylinderBoundary w p.1.2 := by
  change chain1 (strictOrderCxMap (baseIso w) (baseIso w).strictMono)
    (chain1 (strictOrderCxMap (presCoverCircleCylinderInclusion w id (cover w) p)
      (presCoverCircleCylinderInclusion_strictMono w id (cover w) p)) _) = _
  erw [← mapOne_strict,
    ← mapOne_strict]
  erw [mapOne_comp]
  have he : baseIso w ∘ presCoverCircleCylinderInclusion w id (cover w) p =
      circleIntoCylinder w p.1.2 := funext (baseIso_circle w p)
  simp only [he]
  rfl

/-- The actual cylinder retraction, in literal rose-edge coordinates. -/
def roseProjection :=
  (mapOne (cylRetr (aHom w)) (cylRetr_monotone (aHom w))).comp (baseProjection w)

theorem baseProjection_collapse_eq c :
    baseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) =
      mapOne (cylIn (aHom w)) (cylIn_monotone (aHom w)) (roseProjection w c) := by
  erw [baseProjection_collapse]
  change mapOne (cylCollapse (aHom w)) _ (baseProjection w c) =
    mapOne (cylIn (aHom w)) _ (mapOne (cylRetr (aHom w)) _ (baseProjection w c))
  rw [mapOne_comp]; rfl

theorem collapsed_eq_zero_of_roseProjection_eq_zero
    c (hc : roseProjection w c = 0) :
    normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c = 0 := by
  apply baseProjection_injective w
  erw [baseProjection_collapse_eq, hc, map_zero]

theorem roseProjection_collapse c :
    roseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) = roseProjection w c := by
  change mapOne (cylRetr (aHom w)) _ (baseProjection w _) = _
  erw [baseProjection_collapse_eq, mapOne_comp]
  exact mapOne_id _

def roseIntoBase (x : Rose α) : Base w :=
  ⟨ConeAdj.inc (cylIn (aHom w) x), ⟨cylIn (aHom w) x, rfl⟩⟩

theorem roseIntoBase_strictMono : StrictMono (roseIntoBase w) := by
  solve_by_elim

theorem baseIso_roseIntoBase x : baseIso w (roseIntoBase w x) = cylIn (aHom w) x :=
  (baseIso w).apply_symm_apply (cylIn (aHom w) x)

def roseInclusion :=
  chain1 (strictOrderCxMap (roseIntoBase w) (roseIntoBase_strictMono w))

theorem roseProjection_inclusion c :
    roseProjection w (roseInclusion w c) = c := by
  change mapOne (cylRetr (aHom w)) _
    (chain1 (strictOrderCxMap (baseIso w) (baseIso w).strictMono)
      (chain1 (strictOrderCxMap (roseIntoBase w) (roseIntoBase_strictMono w)) c)) = c
  erw [← mapOne_strict,
    ← mapOne_strict, mapOne_comp, mapOne_comp]
  have he : (cylRetr (aHom w) ∘ baseIso w) ∘ roseIntoBase w = id := by
    funext x
    exact congrArg (cylRetr (aHom w)) (baseIso_roseIntoBase w x)
  simpa only [he] using (mapOne_id c)

/-! Actual singular acyclicity of a presentation realization forces its
finitely supported exponent matrix to be bijective. The alphabets and relator
sets are arbitrary; finiteness is used only in individual chain supports. -/

theorem roseProjection_relatorBoundary p :
    roseProjection w (presCoverCylinderRelatorBoundary w id (cover w) p) =
      roseIntegerRealize (FiniteChains.expVec (FreeGroup.mk (w p.1.2))) := by
  change mapOne (cylRetr (aHom w)) _ (baseProjection w _) = _
  erw [baseProjection_relatorBoundary]
  unfold cylinderBoundary
  erw [mapOne_comp]
  exact relatorCircleFundamentalChain_exponent w p.1.2

/-- With the actual identity-cover labels, the actual attaching differential
is the original exponent matrix, realized by genuine rose cycles. -/
theorem roseProjection_relatorBoundaryChain c :
    roseProjection w (presCoverCylinderRelatorBoundaryChain w id (cover w) c) =
      roseIntegerRealize (expMatrix (fun j => FreeGroup.mk (w j))
        (Finsupp.mapDomain (fun p : PresCoverRelator w id => p.1.2) c)) := by
  induction c using Finsupp.induction_linear with
  | zero =>
      rfl
  | add c d hc hd => simp only [map_add, Finsupp.mapDomain_add, hc, hd]
  | single p n =>
    simp [presCoverCylinderRelatorBoundaryChain, roseProjection_relatorBoundary, expMatrix]

theorem roseProjection_relative_boundary hpos
    c b
    (hb : Comb.bdry2 (strictOrderCx (PresPos w)) c =
      chain1 (strictSubposetIncl coneAdjBaseSet) b) :
    roseProjection w b =
      roseIntegerRealize (expMatrix (fun j => FreeGroup.mk (w j))
        (Finsupp.mapDomain (fun p : PresCoverRelator w id => p.1.2)
          (presCoverRelatorChain w id (cover w) hpos c))) := by
  have h := congrArg (roseProjection w)
    (presCover_relative_collapsed_boundary w id (cover w) hpos c b hb)
  rw [roseProjection_collapse, roseProjection_collapse,
    roseProjection_relatorBoundaryChain] at h
  exact h

/-- Vanishing actual H₂ rules out every exponent-matrix kernel vector.
The proof realizes the vector by actual cone fans and an actual cylinder
prism before applying H₂. -/
theorem expMatrix_injective_of_strict_h2 (hpos : ∀ j, 0 < (w j).length)
    (h2 : Function.Injective (Comb.bdry2 (strictOrderCx (PresPos w)))) :
    Function.Injective (expMatrix fun j => FreeGroup.mk (w j)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  let d := Finsupp.mapDomain (relatorEquiv w) c
  have hd : Finsupp.mapDomain (fun p : PresCoverRelator w id => p.1.2) d = c := by
    change Finsupp.mapDomain (fun p : PresCoverRelator w id => p.1.2)
      (Finsupp.mapDomain (relatorEquiv w) c) = c
    erw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id
  have hb : roseProjection w (presCoverCylinderRelatorBoundaryChain w id (cover w) d) = 0 := by
    erw [roseProjection_relatorBoundaryChain, hd, hc, map_zero]
  obtain ⟨z, hz, hcoord⟩ := exists_presCover_cycle_of_collapsed_relator_boundary
    w id (cover w) hpos d
    (collapsed_eq_zero_of_roseProjection_eq_zero w _ hb)
  have hz0 := h2 (hz.trans (map_zero _).symm)
  have hd0 : d = 0 := by simp_all
  simp_all

/-- Vanishing actual H₁ supplies every exponent vector: realize it on the
rose, fill it in the original strict complex, and extract the actual apex
coefficients of that filling. -/
theorem expMatrix_surjective_of_strict_h1 (hpos : ∀ j, 0 < (w j).length)
    (h1 : ∀ c : StrictOrdEdge (PresPos w) →₀ ℤ,
      Comb.bdry1 (strictOrderCx (PresPos w)) c = 0 →
        ∃ d : StrictOrdTri (PresPos w) →₀ ℤ,
          Comb.bdry2 (strictOrderCx (PresPos w)) d = c) :
    Function.Surjective (expMatrix fun j => FreeGroup.mk (w j)) := by
  intro v
  let b := roseInclusion w (roseIntegerRealize v)
  let I := strictSubposetIncl (coneAdjBaseSet (S := circSet w))
  have hb : Comb.bdry1 (strictOrderCx (Base w)) b = 0 := by
    change Comb.bdry1 _ (chain1 (strictOrderCxMap (roseIntoBase w)
      (roseIntoBase_strictMono w)) (roseIntegerRealize v)) = 0
    erw [bdry1_chain1, roseIntegerRealize_cycle, map_zero]
  have hz : Comb.bdry1 (strictOrderCx (PresPos w)) (chain1 I b) = 0 := by
    erw [bdry1_chain1, hb, map_zero]
  obtain ⟨d, hd⟩ := h1 (chain1 I b) hz
  refine ⟨Finsupp.mapDomain (fun p : PresCoverRelator w id => p.1.2)
    (presCoverRelatorChain w id (cover w) hpos d), ?_⟩
  apply roseIntegerRealize_injective
  have h := roseProjection_relative_boundary w hpos d b hd
  erw [show b = roseInclusion w (roseIntegerRealize v) from rfl,
    roseProjection_inclusion] at h
  exact h.symm

end FiniteChains.PresModel.IdentityChains

namespace FiniteChains.PresModel

open Comb in
variable {α J : Type u} in
/-- An acyclic actual strict presentation complex has a bijective exponent
matrix, without finiteness assumptions on either cell-index type. -/
theorem expMatrix_bijective_of_strict_pres_acyclic
    (ρ : J → FreeGroup α) w
    (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
    (h : IsAcyclic (strictOrderCx (PresPos w))) : Function.Bijective (expMatrix ρ) := by
  have he := funext hw
  erw [← he]
  exact ⟨IdentityChains.expMatrix_injective_of_strict_h2 w hpos h.h2,
    IdentityChains.expMatrix_surjective_of_strict_h1 w hpos h.h1⟩

open Comb CategoryTheory in
variable {α J : Type} in
/-- The actual singular acyclicity hypothesis discharges the algebraic matrix
hypothesis used by the arbitrary-cell initial construction. -/
theorem expMatrix_bijective_of_presRealization_acyclic
    (ρ : J → FreeGroup α) w
    (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
    (h : Whitehead.Acyclic (orderNerveRealization (PresPos w))) :
    Function.Bijective (expMatrix ρ) := by
  letI : Nonempty (PresPos w) := ⟨ptBase w⟩
  letI :=
    orderNerve_hasDimensionLE (presPosDimension w) (presPosDimension_strictMono w) 2
      (presPosDimension_le_two w)
  exact expMatrix_bijective_of_strict_pres_acyclic ρ w hw hpos
    ((orderRealization_acyclic_iff_strict_isAcyclic (PresPos w)
      (presPos_isConnected w fun j => List.length_pos_iff.mp (hpos j))).mp h)

end FiniteChains.PresModel

namespace FiniteChains.Comb.OrderTriangleAttachment

open scoped Topology
open RelativeAttachment ClassicalSkeletonAttachment CategoryTheory Topology

/-! The actual second skeleton of an order realization is obtained by
attaching explicitly parametrized triangle disks to its actual first
skeleton. -/

def metricBallNormBallHomeomorph n :
    (Metric.closedBall 0 1 : Set (Fin n → ℝ)) ≃ₜ ClosedUnitBall (Fin n → ℝ) where
  toFun x := ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩
  invFun x := ⟨x.val, by simpa using x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def simplexNormDiskHomeomorph n :=
  (standardSimplexClosedBallHomeomorph n).trans (metricBallNormBallHomeomorph n)

theorem simplexNormDiskHomeomorph_positive_iff n
    z :
    (∀ i, 0 < z.val i) ↔ ‖(simplexNormDiskHomeomorph n z).val‖ < 1 := by
  change (∀ i, 0 < z.val i) ↔ ‖(standardSimplexClosedBallHomeomorph n z).val‖ < 1
  simpa using standardSimplexClosedBallHomeomorph_positive_iff n z

def diskReparametrization :=
  (simplexNormDiskHomeomorph 2).toContinuousMap.comp OrderTriangleDisk.disk

theorem diskReparametrization_interior x :
    ‖(diskReparametrization x).val‖ < 1 ↔ ‖x.val‖ < 1 :=
  (simplexNormDiskHomeomorph_positive_iff 2 (OrderTriangleDisk.disk x)).symm.trans
    (OrderTriangleDisk.disk_positive_iff x)

theorem diskReparametrization_isQuotientMap : IsQuotientMap diskReparametrization :=
  (simplexNormDiskHomeomorph 2).isQuotientMap.comp OrderTriangleDisk.disk_isQuotientMap

theorem diskReparametrization_injective_interior :
    Set.InjOn diskReparametrization {x | ‖x.val‖ < 1} := fun x hx y hy h => OrderTriangleDisk.disk_injOn_interior hx hy ((simplexNormDiskHomeomorph 2).injective h)

def boundaryReparametrization : C(UnitBoundary (Fin 2 → ℝ), UnitBoundary (Fin 2 → ℝ)) where
  toFun z := ⟨(diskReparametrization (unitBoundaryInclusion _ z)).val, by
    apply le_antisymm (diskReparametrization (unitBoundaryInclusion _ z)).property
    apply le_of_not_gt
    intro h
    have h' := (diskReparametrization_interior (unitBoundaryInclusion _ z)).mp h
    erw [z.property] at h'
    exact lt_irrefl _ h'⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

theorem diskReparametrization_boundary z :
    diskReparametrization (unitBoundaryInclusion _ z) =
      unitBoundaryInclusion _ (boundaryReparametrization z) := rfl

variable (P : Type) [PartialOrder P]

abbrev OneSkeleton := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 2

abbrev TwoSkeleton := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 3

def triangleDiskMap (t : StrictOrdTri P) :
    C(ClosedUnitBall (Fin 2 → ℝ), orderNerveRealization P) where
  toFun x := orderNerveRealizationSimplex P (strictTriNerveEquiv P t).val
    (ULift.up ((TopologicalSingular.simplexCoordinates 2).symm (OrderTriangleDisk.disk x)))
  continuous_toFun := (orderNerveRealizationSimplex P (strictTriNerveEquiv P t).val).hom.continuous.comp
    (continuous_uliftUp.comp
      ((TopologicalSingular.simplexCoordinates 2).symm.continuous.comp OrderTriangleDisk.disk.continuous))

theorem characteristicDisk_simplex n s
    z :
    Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) n s
      (simplexNormDiskHomeomorph n z).val =
        orderNerveRealizationSimplex P s.val (ULift.up ((TopologicalSingular.simplexCoordinates n).symm z)) := by
  rw [show Topology.CWComplex.map n s
      (simplexNormDiskHomeomorph n z).val =
        orderNerveClosedBallChart s (standardSimplexClosedBallHomeomorph n z) from
    orderNerveCharacteristicFunction_closedBall s (standardSimplexClosedBallHomeomorph n z)]
  change orderNerveRealizationSimplex P s.val
    (ULift.up ((TopologicalSingular.simplexCoordinates n).symm
      ((standardSimplexClosedBallHomeomorph n).symm
      (standardSimplexClosedBallHomeomorph n z)))) = _
  rw [Homeomorph.symm_apply_apply]

theorem triangleDiskMap_characteristic t
    x :
    Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) 2
      (strictTriNerveEquiv P t) (diskReparametrization x).val = triangleDiskMap P t x :=
  characteristicDisk_simplex P 2 (strictTriNerveEquiv P t) (OrderTriangleDisk.disk x)

def triangleAttaching : C(BoundaryFamily (StrictOrdTri P) (Fin 2 → ℝ), OneSkeleton P) where
  toFun := reparametrizedAttaching
    (skeletonAttachingMap Set.univ 2)
    (strictTriNerveEquiv P) fun _ => boundaryReparametrization
  continuous_toFun := by
    apply continuous_sigma
    intro t
    have hs : Continuous (Sigma.mk
        (β := fun _ : (nerve P).nonDegenerate 2 => UnitBoundary (Fin 2 → ℝ))
        (strictTriNerveEquiv P t)) := continuous_sigmaMk
    exact (skeletonAttachingMap Set.univ 2).continuous.comp
      (hs.comp boundaryReparametrization.continuous)

theorem triangleAttaching_val t z :
    (triangleAttaching P ⟨t, z⟩).val = triangleDiskMap P t (unitBoundaryInclusion _ z) :=
  triangleDiskMap_characteristic P t (unitBoundaryInclusion _ z)

def triangleReparametrizationHomeomorph :=
  diskAttachmentQuotientReparametrization
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 2)
    (strictTriNerveEquiv P) (fun _ => diskReparametrization)
    (fun _ => boundaryReparametrization) (fun _ => diskReparametrization_boundary)
    (fun _ => diskReparametrization_isQuotientMap)
    (fun _ => diskReparametrization_interior)
    fun _ => diskReparametrization_injective_interior

def triangleAttachmentHomeomorph :=
  (triangleReparametrizationHomeomorph P).trans
    (skeletonAttachmentHomeomorph Set.univ 2)

/-- When the nerve is two-dimensional, these are all the cells of the
actual realization, not just an auxiliary finite or truncated space. -/
def triangleAttachmentRealizationHomeomorph [Nonempty P]
    [(nerve P).HasDimensionLE 2] hP :=
  (triangleAttachmentHomeomorph P).trans
    (ClassicalCW.originalTopSkeletonHomeomorph (orderNerveTwoComplex P hP)).symm

end FiniteChains.Comb.OrderTriangleAttachment

namespace FiniteChains.Comb.OrderEdgeAttachment

open scoped unitInterval Topology
open RelativeAttachment ClassicalSkeletonAttachment ClassicalGraphModel
open OrderTriangleAttachment CategoryTheory Topology

/-! Explicitly oriented graph disks for the genuine first skeleton of
an order realization. -/

def intervalSimplexHomeomorph : I ≃ₜ stdSimplex ℝ (Fin 2) where
  toFun t := ⟨![1 - t, t], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr t.property.2
      · exact t.property.1
    · simp [Fin.sum_univ_two]⟩
  invFun z := ⟨z.val 1, z.property.1 1, by
    have hs := (Fin.sum_univ_two z.val).symm.trans z.property.2
    linarith [z.property.1 0]⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    have hs := (Fin.sum_univ_two z.val).symm.trans z.property.2
    fin_cases i
    · change 1 - z.val 1 = z.val 0
      linarith
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_apply 1).comp continuous_subtype_val

def edgeDiskSimplexHomeomorph :=
  oneBallIntervalHomeomorph.trans intervalSimplexHomeomorph

theorem edgeDiskSimplexHomeomorph_positive_iff x :
    (∀ i, 0 < (edgeDiskSimplexHomeomorph x).val i) ↔ ‖x.val‖ < 1 := by
  rw [finOne_norm, abs_lt]
  constructor
  · intro h
    have h₀ : 0 < 1 - (x.val 0 + 1) / 2 := h 0
    have h₁ : 0 < (x.val 0 + 1) / 2 := h 1
    constructor <;> linarith
  · rintro ⟨hl, hu⟩ i
    fin_cases i
    · change 0 < 1 - (x.val 0 + 1) / 2
      linarith
    · change 0 < (x.val 0 + 1) / 2
      linarith

def edgeDiskReparametrization :=
  edgeDiskSimplexHomeomorph.trans (simplexNormDiskHomeomorph 1)

theorem edgeDiskReparametrization_interior x :
    ‖(edgeDiskReparametrization x).val‖ < 1 ↔ ‖x.val‖ < 1 :=
  (simplexNormDiskHomeomorph_positive_iff 1 (edgeDiskSimplexHomeomorph x)).symm.trans
    (edgeDiskSimplexHomeomorph_positive_iff x)

def edgeBoundaryReparametrization : C(UnitBoundary (Fin 1 → ℝ), UnitBoundary (Fin 1 → ℝ)) where
  toFun z := ⟨(edgeDiskReparametrization (unitBoundaryInclusion _ z)).val, by
    apply le_antisymm (edgeDiskReparametrization (unitBoundaryInclusion _ z)).property
    apply le_of_not_gt
    intro h
    have h' := (edgeDiskReparametrization_interior (unitBoundaryInclusion _ z)).mp h
    erw [z.property] at h'
    exact lt_irrefl _ h'⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

variable (P : Type) [PartialOrder P]

abbrev Vertices := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 1

def vertexEquiv :=
  (vertexNerveEquiv P).trans (ClassicalCW.zeroCellEquiv (X := orderNerveRealization P))

theorem vertexEquiv_val p : (vertexEquiv P p).val = orderNerveRealizationVertex p := by
  change Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) 0
    (vertexNerveEquiv P p) ![] = _
  have he : (simplexNormDiskHomeomorph 0 (default : stdSimplex ℝ (Fin 1))).val = ![] :=
    Subsingleton.elim ..
  rw [← he, characteristicDisk_simplex]
  apply congrArg (orderNerveRealizationSimplex P (vertexNerveEquiv P p).val)
  exact Subsingleton.elim ..

def edgeDiskMap (e : StrictOrdEdge P) :
    C(ClosedUnitBall (Fin 1 → ℝ), orderNerveRealization P) where
  toFun x := orderNerveRealizationSimplex P (strictEdgeNerveEquiv P e).val
    (ULift.up ((TopologicalSingular.simplexCoordinates 1).symm (edgeDiskSimplexHomeomorph x)))
  continuous_toFun := (orderNerveRealizationSimplex P (strictEdgeNerveEquiv P e).val).hom.continuous.comp
    (continuous_uliftUp.comp
      ((TopologicalSingular.simplexCoordinates 1).symm.continuous.comp edgeDiskSimplexHomeomorph.continuous))

theorem edgeDiskMap_characteristic e x :
    Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) 1
      (strictEdgeNerveEquiv P e) (edgeDiskReparametrization x).val = edgeDiskMap P e x :=
  characteristicDisk_simplex P 1 (strictEdgeNerveEquiv P e) (edgeDiskSimplexHomeomorph x)

theorem edgeDiskMap_coordinates e x p :
    orderNerveRealizationCoordinates P (edgeDiskMap P e x) p =
      (1 - (oneBallIntervalHomeomorph x)) * (if e.val.1 = p then 1 else 0) +
      (oneBallIntervalHomeomorph x) * (if e.val.2 = p then 1 else 0) := by
  erw [orderNerveRealizationCoordinates_simplex]
  simp only [orderNerveAffineSimplex, ContinuousMap.coe_mk,
    TopologicalSingular.simplexCoordinates_symm_weights_apply]
  erw [Fin.sum_univ_two]
  rfl

theorem edgeDiskMap_edgePath e t :
    edgeDiskMap P e (graphDiskHomeomorph t) = orderNerveAffineEdgePath e.property.le t := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [edgeDiskMap_coordinates, orderNerveAffineEdgePath_coordinates, oneBallIntervalHomeomorph, graphDiskHomeomorph]

def graphAttaching : C(BoundaryFamily (StrictOrdEdge P) (Fin 1 → ℝ), Vertices P) where
  toFun := reparametrizedAttaching
    (skeletonAttachingMap Set.univ 1)
    (strictEdgeNerveEquiv P) fun _ => edgeBoundaryReparametrization
  continuous_toFun := by
    fun_prop

theorem graphAttaching_val e z :
    (graphAttaching P ⟨e, z⟩).val = edgeDiskMap P e (unitBoundaryInclusion _ z) :=
  edgeDiskMap_characteristic P e (unitBoundaryInclusion _ z)

theorem graphAttaching_source e :
    graphSrc (graphAttaching P) e = vertexEquiv P e.val.1 := by
  apply Subtype.ext
  rw [graphSrc, graphAttaching_val, vertexEquiv_val, ← graphDiskHomeomorph_zero,
    edgeDiskMap_edgePath]
  simp

theorem graphAttaching_target e :
    graphTgt (graphAttaching P) e = vertexEquiv P e.val.2 := by
  apply Subtype.ext
  rw [graphTgt, graphAttaching_val, vertexEquiv_val, ← graphDiskHomeomorph_one,
    edgeDiskMap_edgePath]
  simp

def edgeReparametrizationHomeomorph :=
  diskAttachmentQuotientReparametrization
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 1)
    (strictEdgeNerveEquiv P) (fun _ => edgeDiskReparametrization.toContinuousMap)
    (fun _ => edgeBoundaryReparametrization) (fun _ _ => rfl)
    (fun _ => edgeDiskReparametrization.isQuotientMap)
    (fun _ => edgeDiskReparametrization_interior)
    fun _ _ _ _ _ h => edgeDiskReparametrization.injective h

def graphHomeomorph :=
  (edgeReparametrizationHomeomorph P).trans
    (skeletonAttachmentHomeomorph Set.univ 1)

@[simp] theorem graphHomeomorph_old v :
    (graphHomeomorph P (old (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) v)).val =
      v.val := rfl

@[simp] theorem graphHomeomorph_cell e x :
    (graphHomeomorph P (cell (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) ⟨e, x⟩)).val =
      edgeDiskMap P e x := by
  change (skeletonAttachmentHomeomorph Set.univ 1
    (edgeReparametrizationHomeomorph P (cell _ _ ⟨e, x⟩))).val = _
  rw [edgeReparametrizationHomeomorph]
  erw [diskAttachmentQuotientReparametrization_cell]
  rw [skeletonAttachmentHomeomorph_cell]
  exact edgeDiskMap_characteristic P e x

theorem graphHomeomorph_edgePath e t :
    (graphHomeomorph P (graphEdgePath (graphAttaching P) e t)).val =
      orderNerveAffineEdgePath e.property.le t :=
  (graphHomeomorph_cell P e (graphDiskHomeomorph t)).trans (edgeDiskMap_edgePath P e t)

end FiniteChains.Comb.OrderEdgeAttachment

namespace FiniteChains.Comb.OrderTriangleWords

section

open scoped unitInterval Topology
open RelativeAttachment ClassicalGraphModel ContinuousEdgeWords
open OrderTriangleAttachment OrderEdgeAttachment CategoryTheory
variable (P : Type) [PartialOrder P]

/-! The actual triangle attaching circle reads the literal strict
boundary 01,12,02^-1 in the graph model. The trailing constant segment in
the recursive word reader is handled by an endpoint-fixed homotopy on
all four sides. -/

def edge01 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.val.1, t.val.2.1), t.property.1⟩

def edge12 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.val.2.1, t.val.2.2), t.property.2⟩

def edge02 (t : StrictOrdTri P) : StrictOrdEdge P :=
  ⟨(t.val.1, t.val.2.2), t.property.1.trans t.property.2⟩

def corner (t : StrictOrdTri P) (z : SquareBoundary) :=
  vertexEquiv P (if z.val 1 = 0 then t.val.1 else
    if z.val 0 = 0 then t.val.2.1 else t.val.2.2)

def sideWord t (s : SquareSide) :=
  if s.1 = 0 then
    if s.2 then [(edge02 P t, true)] else [(edge01 P t, true)]
  else if s.2 then [(edge12 P t, true)] else []

def words (t : StrictOrdTri P) : BoundaryWords (graphAttaching P) where
  vertex := corner P t
  word := sideWord P t
  isPath := by
    simp [sideWord, corner, squareSideMap, Whitehead.squareEdge, boolEndpoint, IsPath, germSrc, germTgt, graphAttaching_source, graphAttaching_target, edge01, edge12, edge02]

theorem words_loopWord t :
    (words P t).loopWord = (strictOrderCx P).att t := rfl

def graphAttachingTriangles :=
  (graphHomeomorph P).symm.toContinuousMap.comp (triangleAttaching P)

def graphBoundary t :=
  (graphAttachingTriangles P).comp
    ⟨Sigma.mk t,
      continuous_sigmaMk⟩

def graphSquare t :=
  (graphBoundary P t).comp unitBoundarySquareHomeomorph.symm.toContinuousMap

theorem graphSquare_coordinates t z p :
    orderNerveRealizationCoordinates P (graphHomeomorph P (graphSquare P t z)).val p =
      (1 - (z.val 1)) * (if t.val.1 = p then 1 else 0) +
      ((z.val 1) * (1 - (z.val 0))) * (if t.val.2.1 = p then 1 else 0) +
      ((z.val 1) * (z.val 0)) * (if t.val.2.2 = p then 1 else 0) := by
  have he : graphHomeomorph P (graphSquare P t z) =
      triangleAttaching P ⟨t, unitBoundarySquareHomeomorph.symm z⟩ :=
    (graphHomeomorph P).apply_symm_apply _
  rw [he, triangleAttaching_val]
  have hd : OrderTriangleDisk.disk
      (unitBoundaryInclusion _ (unitBoundarySquareHomeomorph.symm z)) =
        OrderTriangleDisk.parametrization z.val := by
    change OrderTriangleDisk.parametrization
      (OrderTriangleDisk.squareBallHomeomorph
        (unitBoundaryInclusion _ (unitBoundarySquareHomeomorph.symm z))) = _
    rw [OrderTriangleDisk.squareBallHomeomorph_boundary, Homeomorph.apply_symm_apply]
  change orderNerveRealizationCoordinates P
    (orderNerveRealizationSimplex P (strictTriNerveEquiv P t).val
      (ULift.up ((TopologicalSingular.simplexCoordinates 2).symm (OrderTriangleDisk.disk
        (unitBoundaryInclusion _ (unitBoundarySquareHomeomorph.symm z)))))) p = _
  rw [hd, orderNerveRealizationCoordinates_simplex]
  simp only [orderNerveAffineSimplex, ContinuousMap.coe_mk,
    TopologicalSingular.simplexCoordinates_symm_weights_apply]
  erw [Fin.sum_univ_three]
  rfl

theorem graphSquare_left t u :
    graphSquare P t (squareSideMap (0, false) u) = graphEdgePath (graphAttaching P) (edge01 P t) u := by
  apply (graphHomeomorph P).injective
  apply Subtype.ext
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates, squareSideMap, Whitehead.squareEdge, boolEndpoint, edge01]

theorem graphSquare_top t u :
    graphSquare P t (squareSideMap (1, true) u) = graphEdgePath (graphAttaching P) (edge12 P t) u := by
  apply (graphHomeomorph P).injective
  apply Subtype.ext
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates, squareSideMap, Whitehead.squareEdge, boolEndpoint, edge12]

theorem graphSquare_right t u :
    graphSquare P t (squareSideMap (0, true) u) = graphEdgePath (graphAttaching P) (edge02 P t) u := by
  apply (graphHomeomorph P).injective
  apply Subtype.ext
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates, squareSideMap, Whitehead.squareEdge, boolEndpoint, edge02]

theorem graphSquare_bottom t u :
    graphSquare P t (squareSideMap (1, false) u) =
      old (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) (vertexEquiv P t.val.1) := by
  apply (graphHomeomorph P).injective
  apply Subtype.ext
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [graphSquare_coordinates, graphHomeomorph_old, vertexEquiv_val, orderNerveRealizationCoordinates_vertex, squareSideMap, Whitehead.squareEdge, boolEndpoint]

def intervalPath : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

def pausedIntervalPath := intervalPath.trans (Path.refl 1)

theorem single_word_paused {V E X : Type} [TopologicalSpace X]
    src tgt (v : V → X) edge
    (g : E × Bool) {a b : V} (h : IsPath src tgt [g] a b) u :
    realize src tgt v edge [g] h u = germPath src tgt v edge g (pausedIntervalPath u) := by
  by_cases hu : (u : ℝ) ≤ 2⁻¹ <;> · simp [realize, pausedIntervalPath, intervalPath, Path.trans_apply, hu]

theorem words_side_paused t s u :
    (words P t).sidePath s u = graphSquare P t (squareSideMap s (pausedIntervalPath u)) := by
  rcases s with ⟨i, b⟩
  fin_cases i <;> cases b
  · erw [graphSquare_left]
    exact single_word_paused _ _ _ _ _ ((words P t).isPath (0, false)) u
  · erw [graphSquare_right]
    exact single_word_paused _ _ _ _ _ ((words P t).isPath (0, true)) u
  · erw [graphSquare_bottom]
    simp [BoundaryWords.sidePath, words, sideWord, realize, corner,
      squareSideMap, Whitehead.squareEdge, boolEndpoint]
  · erw [graphSquare_top]
    exact single_word_paused _ _ _ _ _ ((words P t).isPath (1, true)) u

/-- All side homotopies use the same fixed-endpoint interval homotopy,
so they agree at corners throughout the deformation. -/
theorem graphSquare_homotopic_words t :
    (graphSquare P t).Homotopic (words P t).squareMap := by
  let H := Classical.choice (Path.Homotopic.trans_refl intervalPath).symm
  let F s :=
    (graphSquare P t).comp ((squareSideMap s).comp H.toHomotopy.toContinuousMap)
  have hend : ∀ s τ u, u = 0 ∨ u = 1 → F s (τ, u) = graphSquare P t (squareSideMap s u) := by
    intro s τ u hu
    rcases hu with rfl | rfl
    · exact congrArg (fun u => graphSquare P t (squareSideMap s u)) (H.source τ)
    · exact congrArg (fun u => graphSquare P t (squareSideMap s u)) (H.target τ)
  let G := squareBoundaryHomotopyPasting F (fun _ => graphSquare P t) hend
  exact ⟨{
    toContinuousMap := G
    map_zero_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting F (fun _ => graphSquare P t) hend
        (0, squareSideMap s u) = graphSquare P t (squareSideMap s u)
      rw [squareBoundaryHomotopyPasting_side]
      change graphSquare P t (squareSideMap s (H (0, u))) = _
      rw [H.apply_zero]
      rfl
    map_one_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting F (fun _ => graphSquare P t) hend
        (1, squareSideMap s u) = (words P t).squareMap (squareSideMap s u)
      rw [squareBoundaryHomotopyPasting_side, BoundaryWords.squareMap_side]
      change graphSquare P t (squareSideMap s (H (1, u))) = _
      rw [H.apply_one]
      exact (words_side_paused P t s u).symm }⟩

theorem graphBoundary_homotopic_words t :
    (graphBoundary P t).Homotopic (words P t).boundaryMap := by
  have H := (graphSquare_homotopic_words P t).comp
    (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)
  have he : (graphSquare P t).comp unitBoundarySquareHomeomorph.toContinuousMap =
      graphBoundary P t := by
    apply ContinuousMap.ext
    intro z
    exact congrArg (graphBoundary P t) (unitBoundarySquareHomeomorph.symm_apply_apply z)
  rwa [he] at H

end

open scoped unitInterval Topology ContinuousMap
open RelativeAttachment ClassicalGraphModel PresModel SpanningTree
open OrderTriangleAttachment OrderEdgeAttachment CategoryTheory
variable (P : Type) [PartialOrder P]
local instance : DiscreteTopology (Vertices P) :=
  ClassicalCW.zeroSkeleton_discrete

theorem graph_germSrc g :
    germSrc (graphSrc (graphAttaching P)) (graphTgt (graphAttaching P)) g =
      vertexEquiv P (germSrc (strictOrderCx P).src (strictOrderCx P).tgt g) := by
  rcases g with ⟨e, b⟩
  cases b <;> simp only [germSrc, graphAttaching_source, graphAttaching_target] <;> rfl

theorem graph_germTgt g :
    germTgt (graphSrc (graphAttaching P)) (graphTgt (graphAttaching P)) g =
      vertexEquiv P (germTgt (strictOrderCx P).src (strictOrderCx P).tgt g) := by
  rcases g with ⟨e, b⟩
  cases b <;> simp only [germTgt, graphAttaching_source, graphAttaching_target] <;> rfl

variable (T : SpanningTree (strictOrderCx P))

/-- Only the vertex names change. In particular the non-tree edge type
is definitionally the prescribed type `NonTree T`. -/
def graphTree : SpanningTree (graphCx (graphAttaching P)) where
  root := vertexEquiv P T.root
  ht v := T.ht ((vertexEquiv P).symm v)
  isTree := T.isTree
  up v hv := T.up ((vertexEquiv P).symm v) (by
    intro h
    apply hv
    simpa only [Equiv.apply_symm_apply] using congrArg (vertexEquiv P) h)
  ht_root := by simpa only [Equiv.symm_apply_apply] using T.ht_root
  ht_eq_zero := by
    intro v hv
    simpa only [Equiv.apply_symm_apply] using
      congrArg (vertexEquiv P) (T.ht_eq_zero _ hv)
  up_src := by
    intro v hv
    erw [graph_germSrc, T.up_src, Equiv.apply_symm_apply]
  up_ht := by
    intro v hv
    erw [graph_germTgt, Equiv.symm_apply_apply]
    exact T.up_ht ..
  isTree_iff := by
    intro e
    constructor
    · intro he
      obtain ⟨v, hv, he⟩ := (T.isTree_iff e).mp he
      refine ⟨vertexEquiv P v, (fun h => hv ((vertexEquiv P).injective h)), ?_⟩
      simpa only [Equiv.symm_apply_apply] using he
    · rintro ⟨v, hv, he⟩
      refine (T.isTree_iff e).mpr ⟨(vertexEquiv P).symm v, ?_, he⟩
      intro h
      apply hv
      simpa only [Equiv.apply_symm_apply] using congrArg (vertexEquiv P) h

theorem graphTree_pathWord l :
    pathWord (graphTree P T) l = pathWord T l := rfl

def collapsedWords t :=
  (words P t).eraseTree (graphAttaching P) (graphTree P T)

theorem collapsedWords_mk t :
    FreeGroup.mk (collapsedWords P T t).loopWord = treeRel T t := by
  erw [BoundaryWords.eraseTree_mk, graphTree_pathWord, words_loopWord]
  rfl

def oneSkeletonRoseEquiv :=
  (graphHomeomorph P).symm.toHomotopyEquiv.trans
    (graphRoseHomotopyEquiv (graphAttaching P) (graphAttaching P).continuous (graphTree P T))

def collapsedAttaching :=
  (oneSkeletonRoseEquiv P T).toFun.comp (triangleAttaching P)

def collapsedCellBoundary t :=
  (collapsedAttaching P T).comp
    ⟨Sigma.mk t,
      continuous_sigmaMk⟩

theorem collapsedCellBoundary_homotopic_words t :
    (collapsedCellBoundary P T t).Homotopic (collapsedWords P T t).boundaryMap := by
  have H := (ContinuousMap.Homotopic.refl
    (graphRoseHomotopyEquiv (graphAttaching P) (graphAttaching P).continuous
      (graphTree P T)).toFun).comp (graphBoundary_homotopic_words P t)
  exact H.trans ((words P t).collapse_homotopic_eraseTree
    (graphAttaching P) (graphAttaching P).continuous (graphTree P T))

variable (a : NonTree T)

theorem collapsedCellBoundary_homotopic_canonical t :
    (collapsedCellBoundary P T t).Homotopic
      (classicalPresCellBoundary (presCanonicalWords (treeRel T) a) t
        (presCanonicalWords_ne_nil (treeRel T) a)) := by
  have he :=
    (collapsedWords_mk P T t).trans (mk_presCanonicalWords (treeRel T) a t).symm
  exact (collapsedCellBoundary_homotopic_words P T t).trans
    ((boundaryWords_homotopic_classicalWord (collapsedWords P T t)).trans
      ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (presCanonicalWords (treeRel T) a) t
          (presCanonicalWords_ne_nil (treeRel T) a)).symm))

def collapsedAttachingCanonicalHomotopy :
    (collapsedAttaching P T).Homotopy
      (classicalPresWordAttaching (presCanonicalWords (treeRel T) a)
        (presCanonicalWords_ne_nil (treeRel T) a)) := by
  let H t := Classical.choice
    (collapsedCellBoundary_homotopic_canonical P T a t)
  let F : C(BoundaryFamily (StrictOrdTri P) (Fin 2 → ℝ),
      C(I, ClassicalGraphModel.Rose (NonTree T))) :=
    ⟨fun z => ((H z.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry z.2,
      continuous_sigma fun t =>
        ((H t).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun z => (H z.1).apply_zero z.2
    map_one_left := fun z => (H z.1).apply_one z.2 }

/-- The comparison uses the actual CW attaching maps of every triangle,
not a homology or fundamental-group surrogate for a homotopy equivalence. -/
def canonicalTreeDiskRealizationEquiv [Nonempty P] [(nerve P).HasDimensionLE 2]
    hP :=
  (((triangleAttachmentRealizationHomeomorph P hP).symm.toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (triangleAttaching P)
      (oneSkeletonRoseEquiv P T))).trans
    (diskAttachingHomotopyEquiv (collapsedAttaching P T)
      (classicalPresWordAttaching (presCanonicalWords (treeRel T) a)
        (presCanonicalWords_ne_nil (treeRel T) a))
      (collapsedAttachingCanonicalHomotopy P T a))).symm

end FiniteChains.Comb.OrderTriangleWords
