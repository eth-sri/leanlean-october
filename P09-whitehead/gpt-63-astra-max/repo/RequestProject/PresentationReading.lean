module

public import RequestProject.CylinderCovers
public import RequestProject.Normalization

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe s t u v
open scoped Classical

namespace FiniteChains.Comb

variable {X : Complex2.{u}}

section
variable {a : X.V} {G : Type v}

/-! ### Reading a word of generators as an edge loop -/

/-- The edge path contributed by one signed letter: the chosen loop of the letter, reversed if
the letter carries the negative sign. -/
def germLoopPath (g : G → Loop X a) (gb : G × Bool) :=
  if gb.2 then (g gb.1).1 else revPath (g gb.1).1

@[simp] theorem germLoopPath_pos (g : G → Loop X a) x :
    germLoopPath g (x, true) = (g x).1 := rfl

@[simp] theorem germLoopPath_neg (g : G → Loop X a) x :
    germLoopPath g (x, false) = revPath (g x).1 := rfl

/-- **The edge loop spelled by a word**: the concatenation of the chosen loops of its letters. -/
def wordPath (g : G → Loop X a) (l : List (G × Bool)) :=
  (l.map (germLoopPath g)).flatten

@[simp] theorem wordPath_nil (g : G → Loop X a) : wordPath g [] = [] := rfl

@[simp] theorem wordPath_cons (g : G → Loop X a) gb l :
    wordPath g (gb :: l) = germLoopPath g gb ++ wordPath g l := rfl

theorem wordPath_append (g : G → Loop X a) l l' :
    wordPath g (l ++ l') = wordPath g l ++ wordPath g l' := by
  simp [wordPath]

/-- **The homomorphism determined by concrete loops on the generators.** -/
def loopHom (g : G → Loop X a) :=
  FreeGroup.lift fun x => Pi1.mk (g x)

@[simp] theorem loopHom_of (g : G → Loop X a) x :
    loopHom g (FreeGroup.of x) = Pi1.mk (g x) := by
  simp [loopHom]

end

variable {o a b c : X.V}

/-- The actual based loop obtained by joining a path to chosen paths from the root. -/
def rootedPathLoop r (hr : IsPath X.src X.tgt r o a)
    p (hp : IsPath X.src X.tgt p a b)
    s (hs : IsPath X.src X.tgt s o b) : Loop X o :=
  ⟨r ++ p ++ revPath s, (hr.append hp).append (isPath_revPath hs)⟩

/-- Actual rooted path classes multiply by concatenation; the intermediate root path cancels. -/
theorem rootedPathLoop_append r hr
    p (hp : IsPath X.src X.tgt p a b)
    s hs
    q hq
    t (ht : IsPath X.src X.tgt t o c) :
    Pi1.mk (rootedPathLoop r hr (p ++ q) (hp.append hq) t ht) =
      Pi1.mk (rootedPathLoop r hr p hp s hs) *
        Pi1.mk (rootedPathLoop s hs q hq t ht) := by
  apply Quotient.sound
  have h := (htpy_revPath_append hs).congr_append (hr.append hp)
    (hq.append (isPath_revPath ht))
  change Htpy X o o ((r ++ (p ++ q)) ++ revPath t)
    ((r ++ p ++ revPath s) ++ (s ++ q ++ revPath t))
  simpa using h.symm

/-- Closing the empty actual path at a vertex gives the trivial based loop. -/
theorem rootedPathLoop_nil r (hr : IsPath X.src X.tgt r o a) :
    Pi1.mk (rootedPathLoop r hr [] rfl r hr) = 1 := by
  apply Quotient.sound
  change Htpy X o o ..
  simpa only [rootedPathLoop, List.append_nil] using htpy_append_revPath hr

/-- Close an actual oriented edge by actual paths from the root to its endpoints. -/
def rootedGermLoop (r : X.V → List (X.E × Bool))
    (hr : ∀ v, IsPath X.src X.tgt (r v) o v) e :=
  rootedPathLoop (r (germSrc X.src X.tgt e)) (hr _) [e] (isPath_single e)
    (r (germTgt X.src X.tgt e)) (hr _)

/-- Every actual rooted path class factors into its actual rooted single-edge classes. -/
theorem rootedPathLoop_eq_prod r
    (hr : ∀ v, IsPath X.src X.tgt (r v) o v)
    p a b hp :
    Pi1.mk (rootedPathLoop (r a) (hr a) p hp (r b) (hr b)) =
      (p.map fun e => Pi1.mk (rootedGermLoop r hr e)).prod := by
  induction p generalizing a with
  | nil =>
    change a = b at hp
    subst b
    exact rootedPathLoop_nil ..
  | cons e p ih =>
    obtain ⟨he, hp⟩ := hp
    subst a
    have h := rootedPathLoop_append (r (germSrc X.src X.tgt e)) (hr _)
      [e] (isPath_single e) (r (germTgt X.src X.tgt e)) (hr _) p hp (r b) (hr b)
    simp_all [rootedGermLoop]

/-- Reversing an actual rooted germ inverts its actual loop class. -/
theorem rootedGermLoop_rev r
    (hr : ∀ v, IsPath X.src X.tgt (r v) o v) e :
    Pi1.mk (rootedGermLoop r hr (revGerm e)) =
      (Pi1.mk (rootedGermLoop r hr e))⁻¹ := by
  apply Quotient.sound <;> simp_all [rootedGermLoop, rootedPathLoop, germSrc_revGerm, germTgt_revGerm, revPath_append, revPath_revPath, revPath_cons, revPath_nil]

end FiniteChains.Comb

namespace FiniteChains.PresModel

section

open Comb

section
variable {α : Type u}

/-- Concrete paths from the rose base along the chosen spanning tree. -/
def roseRootPath : Rose α → List ((orderCx (Rose α)).E × Bool)
  | .base => []
  | .mid i => [ordPos (Rose.base_le_edg i false), ordNeg (Rose.mid_le_edg i false)]
  | .edg i b => [ordPos (Rose.base_le_edg i b)]

theorem roseRootPath_isPath v :
    IsPath (orderCx (Rose α)).src (orderCx (Rose α)).tgt (roseRootPath v) Rose.base v := by
  cases v with
  | base => rfl
  | mid i => exact ⟨rfl, rfl, rfl⟩
  | edg i b => exact ⟨rfl, rfl⟩

/-- The actual four-edge generator loop in the rose. -/
def roseGeneratorLoop (i : α) : Loop (orderCx (Rose α)) Rose.base :=
  ⟨[ordPos (Rose.base_le_edg i false), ordNeg (Rose.mid_le_edg i false),
    ordPos (Rose.mid_le_edg i true), ordNeg (Rose.base_le_edg i true)],
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Every rooted base incidence is a tree loop and has trivial actual class. -/
theorem roseRooted_base (i : α) b :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
      (ordPos (Rose.base_le_edg i b))) = 1 := by
  apply Quotient.sound
  exact htpy_append_revPath (isPath_ordPos (Rose.base_le_edg i b))

/-- The remaining tree incidence at the midpoint has trivial actual class. -/
theorem roseRooted_mid_false (i : α) :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
      (ordPos (Rose.mid_le_edg i false))) = 1 := by
  apply Quotient.sound
  have h := (htpy_revPath_append (isPath_ordPos (Rose.mid_le_edg i false))).congr_append
    (isPath_ordPos (Rose.base_le_edg i false))
    (isPath_revPath (isPath_ordPos (Rose.base_le_edg i false)))
  have h' : Htpy (orderCx (Rose α)) Rose.base Rose.base
      [ordPos (Rose.base_le_edg i false), ordNeg (Rose.mid_le_edg i false),
        ordPos (Rose.mid_le_edg i false), ordNeg (Rose.base_le_edg i false)]
      [ordPos (Rose.base_le_edg i false), ordNeg (Rose.base_le_edg i false)] := by
    assumption
  exact h'.trans (htpy_append_revPath (isPath_ordPos (Rose.base_le_edg i false)))

/-- The non-tree midpoint incidence closes to the concrete generator loop. -/
theorem roseRooted_mid_true (i : α) :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
      (ordPos (Rose.mid_le_edg i true))) = Pi1.mk (roseGeneratorLoop i) := rfl

/-- Reflexive actual rose edges contribute no rooted loop class. -/
theorem roseRooted_self (v : Rose α) :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
      (ordPos (le_refl v))) = 1 := by
  apply Quotient.sound
  have h := (htpy_ordSelf_nil v).congr_append (roseRootPath_isPath v)
    (isPath_revPath (roseRootPath_isPath v))
  have h' : Htpy (orderCx (Rose α)) Rose.base Rose.base
      (roseRootPath v ++ [ordPos (le_refl v)] ++ revPath (roseRootPath v))
      (roseRootPath v ++ revPath (roseRootPath v)) := by
    simp_all
  exact h'.trans (htpy_append_revPath (roseRootPath_isPath v))

/-- Every positive actual rose germ class is in the image of the concrete generator map. -/
theorem roseRooted_positive_mem_range e :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath (e, true)) ∈
      (loopHom (roseGeneratorLoop (α := α))).range := by
  rcases e with ⟨⟨a, b⟩, h⟩
  by_cases hab : a = b
  · subst b
    erw [roseRooted_self]
    exact Subgroup.one_mem _
  · let d : StrictOrdEdge (Rose α) := ⟨(a, b), lt_of_le_of_ne h hab⟩
    obtain ⟨i, c, hd | hd⟩ := rose_strict_edge_cases d
    · have he : (⟨(a, b), h⟩ : OrdEdge (Rose α)) =
          (ordPos (Rose.base_le_edg i c)).1 :=
        Subtype.ext (congrArg (fun z : StrictOrdEdge (Rose α) => z.val) hd)
      erw [he]
      erw [roseRooted_base]
      exact Subgroup.one_mem _
    · have he : (⟨(a, b), h⟩ : OrdEdge (Rose α)) =
          (ordPos (Rose.mid_le_edg i c)).1 :=
        Subtype.ext (congrArg (fun z : StrictOrdEdge (Rose α) => z.val) hd)
      erw [he]
      change Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
        (ordPos (Rose.mid_le_edg i c))) ∈ _
      cases c
      · rw [roseRooted_mid_false]
        exact Subgroup.one_mem _
      · rw [roseRooted_mid_true]
        exact ⟨FreeGroup.of i, loopHom_of ..⟩

/-- Every oriented actual rose germ class lies in the image of its generator map. -/
theorem roseRooted_mem_range e :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath e) ∈
      (loopHom (roseGeneratorLoop (α := α))).range := by
  rcases e with ⟨e, b⟩
  cases b
  · have h := rootedGermLoop_rev roseRootPath roseRootPath_isPath (e, true)
    erw [h]
    exact Subgroup.inv_mem _ (roseRooted_positive_mem_range e)
  · exact roseRooted_positive_mem_range e

/-- The actual rose fundamental group is generated by its concrete generator loops. -/
theorem roseLoopHom_surjective :
    Function.Surjective (loopHom (roseGeneratorLoop (α := α))) := by
  intro z
  induction z using Quotient.inductionOn with
  | h p =>
    have h := rootedPathLoop_eq_prod roseRootPath roseRootPath_isPath p.val
      Rose.base Rose.base p.property
    simp only [rootedPathLoop, roseRootPath, revPath_nil, List.nil_append,
      List.append_nil] at h
    have hm : (p.val.map fun e =>
        Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath e)).prod ∈
        (loopHom roseGeneratorLoop).range := by
      induction p.val with
      | nil => exact Subgroup.one_mem _
      | cons e l ih =>
        exact Subgroup.mul_mem _ (roseRooted_mem_range e) ih
    rw [← h] at hm
    exact hm

end

variable {α J : Type u}

section
variable (w : J → List (α × Bool))

/-- Inclusion of the genuine rose generator map is the actual marked free-group map. -/
theorem roseLoopHom_inclusion :
    (pi1Map (orderCxMap (iRose w) (iRose_monotone w)) Rose.base).comp
      (loopHom roseGeneratorLoop) = alphaFree w := by
  aesop

/-- The actual free-group marking surjects onto the presentation fundamental group. -/
theorem alphaFree_surjective (hpos : ∀ j, 0 < (w j).length) :
    Function.Surjective (alphaFree w) := by
  intro z
  obtain ⟨q, hq⟩ := presRoseInclusion_pi1_surjective w hpos Rose.base z
  obtain ⟨p, hp⟩ := roseLoopHom_surjective q
  refine ⟨p, ?_⟩
  have h := DFunLike.congr_fun (roseLoopHom_inclusion w) p
  rw [MonoidHom.comp_apply, hp, hq] at h
  exact h.symm

variable (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

/-- The marked presentation comparison is surjective for actual nonempty relator words. -/
theorem alphaHomW_surjective (hpos : ∀ j, 0 < (w j).length) :
    Function.Surjective (alphaHomW ρ w hw) := by
  intro z
  obtain ⟨p, hp⟩ := alphaFree_surjective w hpos z
  exact ⟨QuotientGroup.mk p, hp⟩

/-- Reading and marking are actual inverse maps on the presentation fundamental group. -/
theorem alphaHomW_readingPresW (hpos : ∀ j, 0 < (w j).length)
    z :
    alphaHomW ρ w hw (readingPresW ρ w hw z) = z := by
  obtain ⟨p, rfl⟩ := alphaHomW_surjective w ρ hw hpos z
  rw [readingPresW_alphaHomW]

/-- The actual presentation reading is injective, without a group-comparison premise. -/
theorem readingPresW_injective (hpos : ∀ j, 0 < (w j).length) :
    Function.Injective (readingPresW ρ w hw) :=
  Function.LeftInverse.injective (alphaHomW_readingPresW w ρ hw hpos)

end

variable (ρ : J → FreeGroup α) (w : J → List (α × Bool)) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

/-- Evaluating a word in the presentation group is its actual quotient image. -/
theorem presGroup_wordVal l :
    wordVal (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ)) l =
      QuotientGroup.mk (FreeGroup.mk l) := by
  have h : (FreeGroup.lift fun i : α =>
      QuotientGroup.mk (FreeGroup.of i)) = QuotientGroup.mk' (relSub ρ) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact DFunLike.congr_fun h (FreeGroup.mk l)

include hw in
/-- The relator words evaluate to one in their actual presentation group. -/
theorem presGroup_wordVal_eq_one j :
    wordVal (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ)) (w j) = 1 := by
  have hlift : (FreeGroup.lift fun i : α =>
      QuotientGroup.mk (FreeGroup.of i)) = QuotientGroup.mk' (relSub ρ) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  change FreeGroup.lift _ (FreeGroup.mk (w j)) = 1
  rw [hlift, hw]
  exact (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨j, rfl⟩))

/-- The genuine presentation cocycle with values in its actual presentation group. -/
def presGroupCocycle :=
  presCoc w (fun i => QuotientGroup.mk (FreeGroup.of i)) (presGroup_wordVal_eq_one ρ w hw)

@[simp] theorem presGroupCocycle_monodromy :
    (presGroupCocycle ρ w hw).monodromy (ptBase w) = readingPresW ρ w hw := rfl

/-- The actual universal-cover reading separates vertices in every endpoint fibre. -/
theorem presUniversal_reading_injective (hpos : ∀ j, 0 < (w j).length)
    p q (he : endV p = endV q)
    (hr : (presGroupCocycle ρ w hw).readVertex (ptBase w) p =
      (presGroupCocycle ρ w hw).readVertex (ptBase w) q) : p = q :=
  (presGroupCocycle ρ w hw).readVertex_fibre_injective (ptBase w)
    (readingPresW_injective w ρ hw hpos) p q he hr

/-- Reading gives genuine group coordinates on every actual endpoint fibre of the universal cover. -/
def presUniversalFibreGroupEquiv (hpos : ∀ j, 0 < (w j).length)
    v :
    {p : UV (orderCx (PresPos w)) (ptBase w) // endV p = v} ≃ PresGroup ρ :=
  Equiv.ofBijective (fun p => (presGroupCocycle ρ w hw).readVertex (ptBase w) p.val) ⟨by
    intro p q h
    apply Subtype.ext
    exact presUniversal_reading_injective ρ w hw hpos p.val q.val
      (p.property.trans q.property.symm) h, by
    intro z
    obtain ⟨p, hp⟩ := endV_surjective
      (presPos_isConnected w fun j => List.length_pos_iff.mp (hpos j)) v
    obtain ⟨q, hq, hz⟩ := (presGroupCocycle ρ w hw).readVertex_fibre_surjective
      (ptBase w) (readingPresW_surjective ρ w hw) p z
    exact ⟨⟨q, hq.trans hp⟩, hz⟩⟩

variable (hpos : ∀ j, 0 < (w j).length)

/-- Actual lifted relators are indexed by their apex reading and actual relator label. -/
def presUniversalRelatorGroupEquiv :
    PresCoverRelator w (uOrderEnd (a := ptBase w)) ≃ PresGroup ρ × J where
  toFun p := ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1, p.val.2)
  invFun q :=
    let p := (presUniversalFibreGroupEquiv ρ w hw hpos (apexOf w q.2)).symm q.1
    ⟨(p.val, q.2), p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        ((presUniversalFibreGroupEquiv ρ w hw hpos (apexOf w p.val.2)).symm_apply_apply
          ⟨p.val.1, p.property⟩)
    · rfl
  right_inv q := by
    apply Prod.ext
    · exact (presUniversalFibreGroupEquiv ρ w hw hpos (apexOf w q.2)).apply_symm_apply q.1
    · rfl

/-- Finite actual relator coefficients expressed in actual presentation-group coordinates. -/
def presUniversalRelatorGroupChainEquiv :=
  Finsupp.domLCongr (R := ℤ) (M := ℤ) (presUniversalRelatorGroupEquiv ρ w hw hpos)

/-- Reading coordinates on an actual universal rose-cover midpoint fibre. -/
def presUniversalRoseMidpointFibreEquiv i :=
  (presCoverRoseFibreEquiv w uOrderEnd (Rose.mid i)).trans
    (presUniversalFibreGroupEquiv ρ w hw hpos (iRose w (Rose.mid i)))

/-- Actual universal lifted midpoints are indexed by their reading and generator label. -/
def presUniversalMidpointGroupEquiv :
    roseCoverMidpoints (cylinderCoverRoseEnd w
      (coneAdjCoverBaseEnd (uOrderEnd (a := ptBase w)))) ≃ PresGroup ρ × α where
  toFun p := (presUniversalRoseMidpointFibreEquiv ρ w hw hpos p.val.2
    ⟨p.val.1, p.property⟩, p.val.2)
  invFun q :=
    let p := (presUniversalRoseMidpointFibreEquiv ρ w hw hpos q.2).symm q.1
    ⟨(p.val, q.2), p.property⟩
  left_inv p := by
    simp
  right_inv q := by
    simp

/-- Selected actual universal rose edges have the same genuine group-generator coordinates. -/
def presUniversalGeneratorGroupEquiv :=
  (roseCoverMidpointEdgeEquiv _
    (cylinderCoverRoseEnd_isPosetCover w _
      (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos)))).symm.trans
    (presUniversalMidpointGroupEquiv ρ w hw hpos)

/-- Finite selected-edge coefficients in actual group-generator coordinates. -/
def presUniversalGeneratorGroupChainEquiv :=
  Finsupp.domLCongr (R := ℤ) (M := ℤ) (presUniversalGeneratorGroupEquiv ρ w hw hpos)

end

section

open Comb CategoryTheory

instance cPos_finite : Finite CPos := by
  let index : CPos → Fin 4
    | .cor => 0
    | .cmid => 1
    | .cedgL => 2
    | .cedgR => 3
  exact Finite.of_injective index (by
    intro a b h
    cases a <;> cases b <;> simp_all [index])

instance rose_finite {α : Type u} [Finite α] : Finite (Rose α) := by
  let decode : Option (α × Option Bool) → Rose α
    | none => .base
    | some (a, none) => .mid a
    | some (a, some b) => .edg a b
  apply Finite.of_surjective decode
  intro r
  cases r with
  | base => exact ⟨none, rfl⟩
  | mid a => exact ⟨some (a, none), rfl⟩
  | edg a b => exact ⟨some (a, some b), rfl⟩

end

variable {α J : Type u} (w : J → List (α × Bool)) (j : J)

instance relatorCircle_finite : Finite (RelatorCircle w j) := by
  let f : RelatorCircle w j → Fin (w j).length × CPos :=
    fun x => (⟨x.val.2.1, x.property.2⟩, x.val.2.2)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · grind
  · grind

theorem relatorCircle_nonempty (hw : w j ≠ []) : Nonempty (RelatorCircle w j) := by
  have hn := List.length_pos_of_ne_nil hw
  exact ⟨⟨TCirc.pt w j 0 CPos.cor, rfl, hn⟩⟩

end FiniteChains.PresModel

namespace FiniteChains.PresModel.PresWordEmbedding

open Comb
variable {α β J K : Type u} {G : Type t} {H : Type s} [Group G] [Group H] {w : J → List (α × Bool)}
  {v : K → List (β × Bool)} (h : PresWordEmbedding w v) (a : α → G) (b : β → H) (φ : G →* H)
  (hb : ∀ i, b (h.gen i) = φ (a i))

section

include hb

theorem wordVal_map l :
    wordVal b (l.map fun p => (h.gen p.1, p.2)) = φ (wordVal a l) := by
  have he : (FreeGroup.lift b).comp (FreeGroup.map h.gen) = φ.comp (FreeGroup.lift a) := by
    apply FreeGroup.ext_hom
    simpa
  exact DFunLike.congr_fun he (FreeGroup.mk l)

theorem prefixVal_map j k :
    prefixVal v b (h.cell j) k = φ (prefixVal w a j k) := by
  unfold prefixVal
  rw [h.word, ← List.map_take]
  exact h.wordVal_map a b φ hb _

theorem roseVal_map p q :
    roseVal b (h.roseMap p) (h.roseMap q) = φ (roseVal a p q) := by
  cases p <;> cases q <;> simp [roseMap, Function.Embedding.coeFn_mk, roseVal, hb, apply_ite]
  split_ifs <;> simp_all

theorem trivVal_map j k c :
    trivVal v b (h.cell j) k c = φ (trivVal w a j k c) := by
  have ha : aFun v (h.cell j, k, CPos.cedgL) = h.roseMap (aFun w (j, k, CPos.cedgL)) :=
    h.attaching_map (j, k, CPos.cedgL)
  have hr : roseVal b Rose.base (aFun v (h.cell j, k, CPos.cedgL)) =
      φ (roseVal a Rose.base (aFun w (j, k, CPos.cedgL))) := by
    rw [ha]
    exact h.roseVal_map a b φ hb Rose.base _
  cases c <;> simp only [trivVal, h.prefixVal_map a b φ hb, hr, map_mul, map_inv]

end

def cylinderFun : CylBase w → CylBase v
  | .inl p => .inl (h.roseMap p)
  | .inr p => .inr (h.circleFun p)

theorem posMap_inl p : h.posMap (.inl p) = .inl (h.cylinderFun p) := by
  cases p <;> rfl

theorem cylinderFun_retraction p :
    cylRetr (aHom v) (h.cylinderFun p) = h.roseMap (cylRetr (aHom w) p) := by
  cases p with
  | inl p => rfl
  | inr p => exact h.attaching_map p

variable (hw : ∀ j, wordVal a (w j) = 1) (hv : ∀ j, wordVal b (v j) = 1)
include hb

/-- The complete presentation cocycle is natural under literal word embeddings. -/
theorem presCoc_map p q :
    (presCoc v b hv).val (h.posMap p) (h.posMap q) = φ ((presCoc w a hw).val p q) := by
  cases p with
  | inr j =>
    cases q with
    | inr k => exact (map_one φ).symm
    | inl q =>
      rw [h.posMap_inl]
      exact (map_one φ).symm
  | inl p =>
    cases q with
    | inl q =>
      rw [h.posMap_inl, h.posMap_inl]
      change roseVal b (cylRetr (aHom v) (h.cylinderFun p))
        (cylRetr (aHom v) (h.cylinderFun q)) =
          φ (roseVal a (cylRetr (aHom w) p) (cylRetr (aHom w) q))
      simpa [h.cylinderFun_retraction] using h.roseVal_map a b φ hb _ _
    | inr j =>
      cases p with
      | inl r => exact (map_one φ).symm
      | inr c => exact h.trivVal_map a b φ hb c.1 c.2.1 c.2.2

theorem readGerm_map e :
    (presCoc v b hv).readGerm ((orderCxMap h.posMap h.posMap.monotone).onE e.1, e.2) =
      φ ((presCoc w a hw).readGerm e) := by
  rcases e with ⟨e, s⟩
  cases s <;> simp only [OrdCocycle.readGerm, Bool.false_eq_true, if_false, if_true]
  · rw [map_inv]
    exact congrArg Inv.inv (h.presCoc_map a b φ hb hw hv ..)
  · exact h.presCoc_map a b φ hb hw hv ..

theorem readPath_map p :
    (presCoc v b hv).readPath (mapPath (orderCxMap h.posMap h.posMap.monotone) p) =
      φ ((presCoc w a hw).readPath p) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    change (presCoc v b hv).readPath
      (((orderCxMap h.posMap h.posMap.monotone).onE e.1, e.2) ::
        mapPath (orderCxMap h.posMap h.posMap.monotone) p) = _
    grind [OrdCocycle.readPath_cons, h.readGerm_map]

/-- Naturality holds on the actual path-class universal cover, not just on loops. -/
theorem readVertex_map x p :
    (presCoc v b hv).readVertex (h.posMap x)
      (@univLiftV (orderCx (PresPos w)) (orderCx (PresPos v)) x
        (orderCxMap h.posMap h.posMap.monotone) p) =
        φ ((presCoc w a hw).readVertex x p) := by
  induction p using Quotient.inductionOn with
  | h p => exact h.readPath_map a b φ hb hw hv p.val

end FiniteChains.PresModel.PresWordEmbedding

namespace FiniteChains.PresModel

open Comb

section
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))

section
variable (j : J) (f : P → CylBase w) (hf : IsPosetCover f) (m : RelatorCircle w j → P)
  (hm : StrictMono m) (hp : ∀ x, f (m x) = cylOuter (aHom w) x.val)

/-- The actual collapsed midpoint associated to a valid letter of the lifted attaching circle. -/
def cylinderCoverCollapsedLetterMidpoint k :=
  roseCoverLetterMidpoint w j (cylinderCoverRoseEnd w f)
    (cylinderCoverCollapsedCircle w j f hf m)
    (cylinderCoverCollapsedCircle_projection w j f hf m hp) k ((w j)[k.val])
      (List.getElem?_eq_getElem k.isLt)

/-- Actual collapsed attaching coefficients are the signed sum of actual lifted letter incidences. -/
theorem cylinderCoverCollapsedCircle_coordinates :
    cylinderCoverCollapsedGeneratorCoordinates w f hf
      (chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j)) =
      ∑ k : Fin (w j).length,
        (if ((w j)[k.val]).2 then 1 else -1) •
          Finsupp.single (roseCoverMidpointEdge (cylinderCoverRoseEnd w f)
            (cylinderCoverRoseEnd_isPosetCover w f hf)
            (cylinderCoverCollapsedLetterMidpoint w j f hf m hp k)) 1 := by
  change roseCoverGeneratorCoordinates (cylinderCoverRoseEnd w f)
    (cylinderCoverRoseEnd_isPosetCover w f hf)
      (cylinderCoverCollapsedRoseChain w f hf
        (chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j))) = _
  rw [cylinderCoverCollapsedCircle_chain w j f hf m hm hp]
  exact roseCoverFundamentalChain_coordinates w j (cylinderCoverRoseEnd w f)
    (cylinderCoverRoseEnd_isPosetCover w f hf) (cylinderCoverCollapsedCircle w j f hf m)
    (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)
    (cylinderCoverCollapsedCircle_projection w j f hf m hp)

end

variable (f : P → PresPos w) (hf : IsPosetCover f)

/-- The genuine cylinder projection of a lifted attaching circle is the actual outer circle. -/
theorem presCoverCircleCylinderInclusion_projection p
    x :
    coneAdjCoverBaseEnd f (presCoverCircleCylinderInclusion w f hf p x) =
      cylOuter (aHom w) x.val := by
  apply Sum.inl.inj
  exact (coneAdjCoverBaseEnd_spec f _).trans
    (presCoverConeCircleOrderIso_symm_projection w f hf p.val.1 p.val.2 p.property x)

/-- Actual collapsed lifted-letter midpoints for a genuine lifted relator. -/
def presCoverRelatorLetterMidpoint p
    k :=
  cylinderCoverCollapsedLetterMidpoint w p.val.2 (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf) (presCoverCircleCylinderInclusion w f hf p)
      (presCoverCircleCylinderInclusion_projection w f hf p) k

/-- The actual relator generator-boundary column is its signed actual lifted-letter sum. -/
theorem presCoverRelatorGeneratorBoundary_single p :
    presCoverRelatorGeneratorBoundary w f hf (Finsupp.single p 1) =
      ∑ k : Fin (w p.val.2).length,
        (if ((w p.val.2)[k.val]).2 then 1 else -1) •
          Finsupp.single (roseCoverMidpointEdge
            (cylinderCoverRoseEnd w (coneAdjCoverBaseEnd f))
            (cylinderCoverRoseEnd_isPosetCover w (coneAdjCoverBaseEnd f)
              (coneAdjCoverBaseEnd_isPosetCover f hf))
            (presCoverRelatorLetterMidpoint w f hf p k)) 1 := by
  change cylinderCoverCollapsedGeneratorCoordinates w (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (Finsupp.single p 1)) = _
  rw [presCoverCylinderRelatorBoundaryChain, Finsupp.linearCombination_single, one_smul]
  exact cylinderCoverCollapsedCircle_coordinates w p.val.2 (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf) (presCoverCircleCylinderInclusion w f hf p)
    (presCoverCircleCylinderInclusion_strictMono w f hf p)
    (presCoverCircleCylinderInclusion_projection w f hf p)

end

variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)

/-- The actual lifted-letter midpoint coordinates are exactly the signed prefix coordinates. -/
theorem presUniversalLetter_midpoint_coordinates
    p
    k :
    presUniversalMidpointGroupEquiv ρ w hw hpos
      (presCoverRelatorLetterMidpoint w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos) p k) =
      ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 *
        (prefixVal w (fun i => QuotientGroup.mk (FreeGroup.of i))
          p.val.2 k.val *
          (if ((w p.val.2)[k.val]).2 then 1 else
            (QuotientGroup.mk (FreeGroup.of ((w p.val.2)[k.val]).1))⁻¹)),
        ((w p.val.2)[k.val]).1) := by
  apply Prod.ext
  · exact presUniversalRelator_collapsed_midpoint_reading w hpos
      (fun i => QuotientGroup.mk (FreeGroup.of i))
      (presGroup_wordVal_eq_one ρ w hw) p k
  · rfl

/-- The selected incidence of an actual midpoint has that midpoint's group coordinates. -/
theorem presUniversalGeneratorGroupEquiv_midpoint
    m :
    presUniversalGeneratorGroupEquiv ρ w hw hpos
      (roseCoverMidpointEdge _ (cylinderCoverRoseEnd_isPosetCover w _
        (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos))) m) =
      presUniversalMidpointGroupEquiv ρ w hw hpos m := by
  change presUniversalMidpointGroupEquiv ρ w hw hpos
    ((roseCoverMidpointEdgeEquiv _ (cylinderCoverRoseEnd_isPosetCover w _
      (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos)))).symm
      ((roseCoverMidpointEdgeEquiv _ (cylinderCoverRoseEnd_isPosetCover w _
        (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos)))) m)) = _
  rw [Equiv.symm_apply_apply]

/-- The genuine universal relator boundary expressed in actual group coordinates. -/
def presUniversalGroupBoundary :=
  (presUniversalGeneratorGroupChainEquiv ρ w hw hpos).toLinearMap.comp
    ((presCoverRelatorGeneratorBoundary w uOrderEnd
      (presUniversalEnd_isPosetCover w hpos)).comp
        (presUniversalRelatorGroupChainEquiv ρ w hw hpos).symm.toLinearMap)

/-- An actual relator boundary column is the sum of its signed prefix group-generator incidences. -/
theorem presUniversalGroupBoundary_actual_column
    p :
    presUniversalGroupBoundary ρ w hw hpos
      (Finsupp.single (presUniversalRelatorGroupEquiv ρ w hw hpos p) 1) =
      ∑ k : Fin (w p.val.2).length,
        (if ((w p.val.2)[k.val]).2 then 1 else -1) •
          Finsupp.single
            ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 *
              (prefixVal w (fun i => QuotientGroup.mk (FreeGroup.of i))
                p.val.2 k.val *
                (if ((w p.val.2)[k.val]).2 then 1 else
                  (QuotientGroup.mk (FreeGroup.of ((w p.val.2)[k.val]).1))⁻¹)),
              ((w p.val.2)[k.val]).1) 1 := by
  simp only [presUniversalGroupBoundary, LinearMap.comp_apply,
    LinearEquiv.coe_coe, presUniversalRelatorGroupChainEquiv,
    Finsupp.domLCongr_symm, Finsupp.domLCongr_single, Equiv.symm_apply_apply]
  rw [presCoverRelatorGeneratorBoundary_single]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  congr 1
  rw [presUniversalGeneratorGroupChainEquiv, Finsupp.domLCongr_single,
    presUniversalGeneratorGroupEquiv_midpoint, presUniversalLetter_midpoint_coordinates]

/-- The actual universal boundary in group-ring cell coordinates. -/
def presUniversalGroupRingBoundary :=
  groupCellChainEquiv.toLinearMap.comp
    ((presUniversalGroupBoundary ρ w hw hpos).comp groupCellChainEquiv.symm.toLinearMap)

/-- Actual geometric columns in generator-indexed group-ring coefficients. -/
theorem presUniversalGroupRingBoundary_actual_column
    (p : PresCoverRelator w uOrderEnd) :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single p.val.2 (MonoidAlgebra.single
        ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) 1)) =
      ∑ k : Fin (w p.val.2).length,
        (if ((w p.val.2)[k.val]).2 then 1 else -1) •
          Finsupp.single ((w p.val.2)[k.val]).1
            (MonoidAlgebra.single
              ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 *
                ((QuotientGroup.mk (FreeGroup.mk ((w p.val.2).take k.val))) *
                  (if ((w p.val.2)[k.val]).2 then 1 else
                    (QuotientGroup.mk (FreeGroup.of ((w p.val.2)[k.val]).1))⁻¹))) 1) := by
  have hs := groupCellChainEquiv_single
    ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) p.val.2 1
  rw [← hs]
  change groupCellChainEquiv (presUniversalGroupBoundary ρ w hw hpos
    (groupCellChainEquiv.symm (groupCellChainEquiv
      (Finsupp.single (presUniversalRelatorGroupEquiv ρ w hw hpos p) 1)))) = _
  rw [LinearEquiv.symm_apply_apply, presUniversalGroupBoundary_actual_column, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, groupCellChainEquiv_single]
  congr 3
  rw [prefixVal, presGroup_wordVal]

end FiniteChains.PresModel

namespace FiniteChains

variable {α : Type*} [DecidableEq α] (N : Subgroup (FreeGroup α)) [N.Normal]

/-- Projected Fox coefficients are the signed group-ring incidences at actual word prefixes. -/
theorem coverFox_mk_prefix_sum i l :
    proj N (fox i (FreeGroup.mk l)) =
      ∑ k : Fin l.length,
        if i = l[k.val].1 then
          MonoidAlgebra.single
            ((QuotientGroup.mk (FreeGroup.mk (l.take k.val))) *
              (if l[k.val].2 then 1 else
                (QuotientGroup.mk (FreeGroup.of l[k.val].1))⁻¹))
            (if l[k.val].2 then 1 else -1)
        else 0 := by
  rw [fox_mk_prefix_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : i = l[k.val].1
  · cases hb : l[k.val].2 <;>
      simp [foxWordIncidence, hi, hb, map_neg,
        MonoidAlgebra.single_mul_single, grp_eq_single, proj_single,
        QuotientGroup.mk_inv]
  · simp [foxWordIncidence, hi]

/-- A translated projected Fox coefficient is the translated signed prefix-incidence sum. -/
theorem coverFox_translated_prefix_sum g
    i l :
    MonoidAlgebra.single g 1 * proj N (fox i (FreeGroup.mk l)) =
      ∑ k : Fin l.length,
        if i = l[k.val].1 then
          MonoidAlgebra.single
            (g * ((QuotientGroup.mk (FreeGroup.mk (l.take k.val))) *
              (if l[k.val].2 then 1 else
                (QuotientGroup.mk (FreeGroup.of l[k.val].1))⁻¹)))
            (if l[k.val].2 then 1 else -1)
        else 0 := by
  simp [coverFox_mk_prefix_sum, Finset.mul_sum]

end FiniteChains

namespace FiniteChains.PresModel

open Comb
variable {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)

/-- The genuine geometric boundary coefficient is the actual translated projected Fox derivative. -/
theorem presUniversalGroupRingBoundary_actual_fox
    (p : PresCoverRelator w uOrderEnd) i :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single p.val.2 (MonoidAlgebra.single
        ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) 1)) i =
      MonoidAlgebra.single ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) 1 *
        proj (relSub ρ) (fox i (ρ p.val.2)) := by
  rw [presUniversalGroupRingBoundary_actual_column, ← hw,
    coverFox_translated_prefix_sum]
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finsupp.smul_apply]
  by_cases hi : i = ((w p.val.2)[k.val]).1
  · subst i
    simp only [Finsupp.single_eq_same]
    cases hb : ((w p.val.2)[k.val]).2 <;>
      simp
  · simp [hi]

/-- Every group-translated geometric basis column is the corresponding Fox column. -/
theorem presUniversalGroupRingBoundary_fox_single g j i :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single j (MonoidAlgebra.single g 1)) i =
      MonoidAlgebra.single g 1 * proj (relSub ρ) (fox i (ρ j)) := by
  let p := (presUniversalRelatorGroupEquiv ρ w hw hpos).symm (g, j)
  have he := (presUniversalRelatorGroupEquiv ρ w hw hpos).apply_symm_apply (g, j)
  have hg : (presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 = g :=
    congrArg Prod.fst he
  have hj : p.val.2 = j := congrArg Prod.snd he
  simpa only [hg, hj] using presUniversalGroupRingBoundary_actual_fox ρ w hw hpos p i

/-- The genuine universal geometric boundary equals the actual algebraic Fox boundary. -/
theorem presUniversalGroupRingBoundary_eq_fox :
    presUniversalGroupRingBoundary ρ w hw hpos =
      (coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ := by
  apply Finsupp.lhom_ext
  intro j r
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => simp only [Finsupp.single_add, map_add, hr, hs]
  | single g n =>
    have hn : MonoidAlgebra.single g n = n • MonoidAlgebra.single g 1 := by
      simp [MonoidAlgebra.smul_single]
    erw [hn, ← Finsupp.smul_single, map_smul, map_smul]
    congr 1
    ext i
    rw [presUniversalGroupRingBoundary_fox_single]
    simp [coverSecondBoundary, coverFoxGradient, foxGradient_apply,
      Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]

/-- Actual relator-chain coordinates in the cell-indexed presentation group ring. -/
def presUniversalRelatorRingEquiv :=
  (presUniversalRelatorGroupChainEquiv ρ w hw hpos).trans
    groupCellChainEquiv

/-- Actual generator-chain coordinates in the cell-indexed presentation group ring. -/
def presUniversalGeneratorRingEquiv :=
  (presUniversalGeneratorGroupChainEquiv ρ w hw hpos).trans
    groupCellChainEquiv

/-- The actual geometric boundary commutes with the proved Fox coordinate equivalences. -/
theorem presUniversalFox_coordinates_commute
    c :
    presUniversalGeneratorRingEquiv ρ w hw hpos
      (presCoverRelatorGeneratorBoundary w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos) c) =
      coverSecondBoundary (relSub ρ) ρ (presUniversalRelatorRingEquiv ρ w hw hpos c) := by
  have h := LinearMap.congr_fun (presUniversalGroupRingBoundary_eq_fox ρ w hw hpos)
    (presUniversalRelatorRingEquiv ρ w hw hpos c)
  simp_all [presUniversalGroupRingBoundary, presUniversalGroupBoundary, presUniversalRelatorRingEquiv, presUniversalGeneratorRingEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- The genuine universal geometric generator-boundary kernel is the actual Fox kernel. -/
def presUniversalGeneratorFoxKernelEquiv :
    LinearMap.ker (presCoverRelatorGeneratorBoundary
      w uOrderEnd (presUniversalEnd_isPosetCover w hpos)) ≃ₗ[ℤ]
    LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ) where
  toFun c := ⟨presUniversalRelatorRingEquiv ρ w hw hpos c.val, by
    change coverSecondBoundary (relSub ρ) ρ _ = 0
    rw [← presUniversalFox_coordinates_commute]
    rw [c.property, map_zero]⟩
  invFun c := ⟨(presUniversalRelatorRingEquiv ρ w hw hpos).symm c.val, by
    apply (presUniversalGeneratorRingEquiv ρ w hw hpos).injective
    rw [map_zero, presUniversalFox_coordinates_commute, LinearEquiv.apply_symm_apply]
    exact c.property⟩
  left_inv c := Subtype.ext ((presUniversalRelatorRingEquiv ρ w hw hpos).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((presUniversalRelatorRingEquiv ρ w hw hpos).apply_symm_apply c.val)
  map_add' c d := Subtype.ext (map_add _ c.val d.val)
  map_smul' n c := Subtype.ext (map_smul _ n c.val)

/-- Actual strict universal presentation two-cycles have the genuine algebraic Fox kernel coordinates. -/
def presUniversalTwoCycleFoxKernelEquiv :=
  (presCoverCycleRelatorGeneratorKernelEquiv w uOrderEnd
    (presUniversalEnd_isPosetCover w hpos) hpos).trans
      (presUniversalGeneratorFoxKernelEquiv ρ w hw hpos)

end FiniteChains.PresModel
