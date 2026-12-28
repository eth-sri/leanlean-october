module

public import RequestProject.OrderNerveCellularSingularChains
public import RequestProject.OrderNerveFiniteCoordinates
public import RequestProject.PresPosetConnected
public import RequestProject.SurfaceFullCubeConeChains

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u t s
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (w : J → List (α × Bool))

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α β γ J K L : Type u}

/-- Literal inclusions of labelled attaching words. This retains positions, including
the chosen subdivisions, and does not choose new word representatives. -/
structure PresWordEmbedding (w : J → List (α × Bool)) (v : K → List (β × Bool)) where
  gen : α ↪ β
  cell : J ↪ K
  word : ∀ j, v (cell j) = (w j).map (fun p => (gen p.1, p.2))

namespace PresWordEmbedding
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  {z : L → List (γ × Bool)} (h : PresWordEmbedding w v)

def roseMap : Rose α ↪o Rose β where
  toFun
    | .base => .base
    | .mid a => .mid (h.gen a)
    | .edg a b => .edg (h.gen a) b
  inj' := by
    intro x y he
    cases x <;> cases y <;> simp_all [h.gen.injective.eq_iff]
  map_rel_iff' := by
    intro x y
    change Rose.le _ _ ↔ Rose.le x y
    cases x <;> cases y <;> simp [Rose.le, h.gen.injective.eq_iff, Function.Embedding.coeFn_mk]

def circleFun (c : TCirc w) : TCirc v := (h.cell c.1, c.2)

theorem word_length (j : J) : (v (h.cell j)).length = (w j).length := by
  simp  [h.word]

theorem circleFun_injective : Function.Injective h.circleFun := by
  rintro ⟨j, k, t⟩ ⟨j', k', t'⟩ he
  change (h.cell j, k, t) = (h.cell j', k', t') at he
  grind

theorem circleFun_le_iff (c d : TCirc w) : h.circleFun c ≤ h.circleFun d ↔ c ≤ d := by
  rcases c with ⟨j, k, t⟩
  rcases d with ⟨j', k', t'⟩
  change _ ∨ TCirc.lt v _ _ ↔
    _ ∨ TCirc.lt w _ _
  erw [h.circleFun_injective.eq_iff]
  simp  [circleFun, TCirc.lt, TCirc.csucc, h.word_length]

def circleMap : TCirc w ↪o TCirc v where
  toFun := h.circleFun
  inj' := h.circleFun_injective
  map_rel_iff' := h.circleFun_le_iff _ _

theorem attaching_map (c : TCirc w) : aFun v (h.circleFun c) = h.roseMap (aFun w c) := by
  rcases c with ⟨j, k, t⟩
  cases t <;> simp  [circleFun, aFun, (by
    rw [h.word, List.getElem?_map] : (v _)[k]? = ((w j)[k]?).map _)] <;>
    cases hg : (w j)[k]? <;> rfl

def posFun : PresPos w → PresPos v
  | .inl (.inl r) => iRose v (h.roseMap r)
  | .inl (.inr c) => iCirc v (h.circleFun c)
  | .inr j => apexOf v (h.cell j)

theorem circle_le_apex_iff (c : TCirc w) (j : J) :
    iCirc w c ≤ apexOf w j ↔ c.1 = j ∧ c.2.1 < (w j).length := by
  constructor
  · intro hc
    rcases (presPos_le_apex_iff w j _).mp hc with he | ⟨k, t, hk, he⟩
    · cases he
    · have he' : c = (j, k, t) := Sum.inr.inj (Sum.inl.inj he)
      grind
  · rintro ⟨hj, hk⟩
    rcases c with ⟨j', k, t⟩
    change j' = j at hj
    subst j'
    exact iCirc_le_apexOf w t hk

theorem rose_not_le_apex (r : Rose α) (j : J) : ¬ iRose w r ≤ apexOf w j := by
  intro hr
  rcases (presPos_le_apex_iff w j _).mp hr with he | ⟨k, t, hk, he⟩ <;> cases he

theorem posFun_le_iff (p q : PresPos w) : h.posFun p ≤ h.posFun q ↔ p ≤ q := by
  cases p with
  | inr j =>
    cases q with
    | inr k => exact h.cell.injective.eq_iff
    | inl q => cases q <;> exact Iff.rfl
  | inl p =>
    cases q with
    | inr j =>
      cases p with
      | inl r => exact iff_of_false (rose_not_le_apex _ _) (rose_not_le_apex _ _)
      | inr c =>
        change iCirc v _ ≤ apexOf v _ ↔ iCirc w c ≤ apexOf w j
        rw [circle_le_apex_iff, circle_le_apex_iff]
        simp  [circleFun, h.word_length]
    | inl q =>
      cases p with
      | inl r =>
        cases q with
        | inl s => exact h.roseMap.le_iff_le
        | inr c => exact Iff.rfl
      | inr c =>
        cases q with
        | inl r =>
          change aFun v _ ≤ h.roseMap r ↔ _
          rw [h.attaching_map]
          exact h.roseMap.le_iff_le
        | inr d => exact h.circleFun_le_iff c d

def posMap : PresPos w ↪o PresPos v where
  toFun := h.posFun
  inj' := by
    intro p q he
    cases p with
    | inr j =>
      cases q with
      | inr k => exact congrArg Sum.inr (h.cell.injective (Sum.inr.inj he))
      | inl q => cases q <;> cases he
    | inl p =>
      cases q with
      | inr k => cases p <;> cases he
      | inl q =>
        cases p with
        | inl r =>
          cases q with
          | inl s => exact congrArg (iRose w) (h.roseMap.injective (Sum.inl.inj (Sum.inl.inj he)))
          | inr c => cases he
        | inr c =>
          cases q with
          | inl r => cases he
          | inr d => exact congrArg (iCirc w) (h.circleFun_injective (Sum.inr.inj (Sum.inl.inj he)))
  map_rel_iff' := h.posFun_le_iff _ _

end PresWordEmbedding
end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)

/-- An actual single coordinate triangle has exactly its single lifted-apex coefficient. -/
theorem presCoverRelatorChain_single_triangle (p : PresCoverRelator w f) (n : ℤ) :
    presCoverRelatorChain w f hf hpos
      (Finsupp.single (presCoverRelatorTriangle w f hf hpos p) n) = Finsupp.single p n := Finsupp.comapDomain_single _ p n
    _

/-- Actual triangles outside all coordinate-triangle fibres contribute no relator coefficients. -/
theorem presCoverRelatorChain_single_off_coordinates (t : StrictOrdTri P) (n : ℤ)
    (ht : ∀ j, (strictOrderCxMap f hf.strictMono).onF t ≠ presRelatorFirstTriangle w hpos j) :
    presCoverRelatorChain w f hf hpos (Finsupp.single t n) = 0 := by
  classical
  ext p
  rw [presCoverRelatorChain_apply]
  have hn : t ≠ presCoverRelatorTriangle w f hf hpos p := by
    intro he
    apply ht p.val.2
    rw [he]
    exact presCoverRelatorTriangle_projection w f hf hpos p
  simp_all

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
section
variable {α J : Type u} (w : J → List (α × Bool))
  (hpos : ∀ j, 0 < (w j).length)

include hpos

/-- The actual path-class cover projection of the nonempty-word presentation model. -/
theorem presUniversalEnd_isPosetCover :
    IsPosetCover (uOrderEnd (P := PresPos w) (a := ptBase w)) := by
  apply uOrderEnd_isPosetCover
  apply presPos_isConnected w
  grind

end
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)

/-- Reading coordinates on an actual universal rose-cover midpoint fibre. -/
def presUniversalRoseMidpointFibreEquiv (i : α) :
    {p : cylinderCoverRoseSet w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w))) //
      cylinderCoverRoseEnd w (coneAdjCoverBaseEnd uOrderEnd) p = Rose.mid i} ≃ PresGroup ρ :=
  (presCoverRoseFibreEquiv w uOrderEnd (Rose.mid i)).trans
    (presUniversalFibreGroupEquiv ρ w hw hpos (iRose w (Rose.mid i)))

/-- Actual universal lifted midpoints are indexed by their reading and generator label. -/
def presUniversalMidpointGroupEquiv :
    roseCoverMidpoints (cylinderCoverRoseEnd w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w)))) ≃ PresGroup ρ × α where
  toFun p := (presUniversalRoseMidpointFibreEquiv ρ w hw hpos p.val.2
    ⟨p.val.1, p.property⟩, p.val.2)
  invFun q :=
    let p := (presUniversalRoseMidpointFibreEquiv ρ w hw hpos q.2).symm q.1
    ⟨(p.val, q.2), p.property⟩
  left_inv p := by
    aesop
  right_inv q := by
    all_goals grind

/-- Selected actual universal rose edges have the same genuine group-generator coordinates. -/
def presUniversalGeneratorGroupEquiv :
    roseCoverGeneratorEdges (cylinderCoverRoseEnd w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w))))
      (cylinderCoverRoseEnd_isPosetCover w _
        (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos))) ≃
      PresGroup ρ × α :=
  (roseCoverMidpointEdgeEquiv _
    (cylinderCoverRoseEnd_isPosetCover w _
      (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos)))).symm.trans
    (presUniversalMidpointGroupEquiv ρ w hw hpos)

/-- Finite selected-edge coefficients in actual group-generator coordinates. -/
def presUniversalGeneratorGroupChainEquiv :
    (roseCoverGeneratorEdges (cylinderCoverRoseEnd w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w))))
      (cylinderCoverRoseEnd_isPosetCover w _
        (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos))) →₀ ℤ) ≃ₗ[ℤ]
      (PresGroup ρ × α →₀ ℤ) :=
  Finsupp.domLCongr (R := ℤ) (M := ℤ) (presUniversalGeneratorGroupEquiv ρ w hw hpos)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
variable {α β J K : Type u} [DecidableEq α] [DecidableEq β]

/-- Reduced words with a cancelling pair. Choosing a compatible generator makes
these nonempty representatives commute literally with generator embeddings. -/
def presCanonicalWords (ρ : J → FreeGroup α) (a : α) (j : J) : List (α × Bool) :=
  (ρ j).toWord ++ [(a, true), (a, false)]

theorem presCanonicalWords_ne_nil (ρ : J → FreeGroup α) (a : α) (j : J) :
    presCanonicalWords ρ a j ≠ [] := by
  simp [presCanonicalWords]

theorem presCanonicalWords_positive (ρ : J → FreeGroup α) (a : α) (j : J) :
    0 < (presCanonicalWords ρ a j).length := by
  simp [presCanonicalWords]

theorem mk_presCanonicalWords (ρ : J → FreeGroup α) (a : α) (j : J) :
    FreeGroup.mk (presCanonicalWords ρ a j) = ρ j := by
  rw [presCanonicalWords, ← FreeGroup.mul_mk, (by
    change FreeGroup.of a * (FreeGroup.of a)⁻¹ = 1
    simp : FreeGroup.mk [(a, true), (a, false)] = 1), mul_one, FreeGroup.mk_toWord]

/-- A labelled inclusion of group presentations now gives a literal word embedding,
with no independent compatibility assumption on the representatives. -/
def canonicalPresWordEmbedding (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
    (f : α ↪ β) (g : J ↪ K) (h : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) (a : α) :
    PresWordEmbedding (presCanonicalWords ρ a) (presCanonicalWords σ (f a)) where
  gen := f
  cell := g
  word := fun j => by
    simp  [presCanonicalWords, h, FiniteChains.toWord_map f f.injective]

end FiniteChains.PresModel
section
namespace FiniteChains.PresModel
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

variable {α J : Type u} (w : J → List (α × Bool))

end FiniteChains.PresModel

namespace FiniteChains.PresModel
open Comb CategoryTheory
variable {α J : Type} (w : J → List (α × Bool))

end FiniteChains.PresModel

end
namespace FiniteChains.PresModel
open scoped Classical
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)

instance relatorCircle_finite : Finite (RelatorCircle w j) := by
  let f : RelatorCircle w j → Fin _ × CPos :=
    fun x => (⟨x.val.2.1, x.property.2⟩, x.val.2.2)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  all_goals grind

theorem relatorCircle_nonempty (hw : w j ≠ []) : Nonempty (RelatorCircle w j) := ⟨⟨TCirc.pt w j 0 CPos.cor, rfl, (List.length_pos_of_ne_nil hw)⟩⟩

end FiniteChains.PresModel
namespace FiniteChains.PresModel.PresWordEmbedding
open Comb
section
variable {α β J K P Q : Type u} [PartialOrder P] [PartialOrder Q]
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, 0 < (w j).length) (hv : ∀ j, 0 < (v j).length)

/-- A triangle mapped to a distinguished relator triangle was already one,
with the corresponding original relator label. -/
theorem firstTriangle_preimage (t : StrictOrdTri (PresPos w)) (j : K)
    (ht : (strictOrderCxMap h.posMap h.posMap.strictMono).onF t = presRelatorFirstTriangle v hv j) :
    ∃ i : J, h.cell i = j ∧ t = presRelatorFirstTriangle w hw i := by
  have he : h.posFun t.val.2.2 = apexOf v j := congrArg (fun s => s.val.2.2) ht
  have hj : ∃ i : J, h.cell i = j := by
    cases hp : t.val.2.2 with
    | inr i => grind [posFun, apexOf, ConeAdj.apex]
    | inl p => cases p <;> simp  [hp] at he <;> cases he
  obtain ⟨i, rfl⟩ := hj
  refine ⟨i, rfl, ?_⟩
  apply strictOrderCxMap_onF_injective h.posMap h.posMap.strictMono h.posMap.injective
  aesop

variable (f : P → PresPos w) (hf : IsPosetCover f)
  (g : Q → PresPos v) (hg : IsPosetCover g)
  (k : P → Q) (hk : StrictMono k) (hc : ∀ p, g (k p) = h.posMap (f p))

/-- The actual map of lifted relator apices, with labels renamed by the inclusion. -/
def coverRelatorMap (p : PresCoverRelator w f) : PresCoverRelator v g :=
  ⟨(k p.val.1, h.cell p.val.2), (hc p.val.1).trans (congrArg h.posMap p.property)⟩

include hc in
theorem coverTriangle_projection (t : StrictOrdTri P) :
    (strictOrderCxMap g hg.strictMono).onF ((strictOrderCxMap k hk).onF t) =
      (strictOrderCxMap h.posMap h.posMap.strictMono).onF
        ((strictOrderCxMap f hf.strictMono).onF t) := by
  apply Subtype.ext
  aesop

/-- The lift respects the distinguished triangles even when the induced group
map, and hence the map of universal-cover vertices, is not injective. -/
theorem coverRelatorTriangle_map (p : PresCoverRelator w f) :
    (strictOrderCxMap k hk).onF (presCoverRelatorTriangle w f hf hw p) =
      presCoverRelatorTriangle v g hg hv (h.coverRelatorMap f g k hc p) := by
  apply presCoverRelatorTriangle_unique v g hg hv
  · erw [h.coverTriangle_projection f hf g hg k hk hc,
      presCoverRelatorTriangle_projection]
    rfl
  · rfl

/-- Every finite relator-coordinate chain transforms by the actual lifted map.
No injectivity or surjectivity of the map between covers is assumed. -/
theorem coverRelatorChain_map (c : StrictOrdTri P →₀ ℤ) :
    presCoverRelatorChain v g hg hv (chain2 (strictOrderCxMap k hk) c) =
      Finsupp.mapDomain (h.coverRelatorMap f g k hc) (presCoverRelatorChain w f hf hw c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc' hd' =>
    simp only [map_add, Finsupp.mapDomain_add, hc', hd']
  | single t n =>
    change presCoverRelatorChain v g hg hv
      (Finsupp.mapDomain (strictOrderCxMap k hk).onF (Finsupp.single t n)) = _
    erw [Finsupp.mapDomain_single]
    by_cases ht : ∃ j, (strictOrderCxMap f hf.strictMono).onF t = presRelatorFirstTriangle w hw j
    · obtain ⟨j, hj⟩ := ht
      let p : PresCoverRelator w f :=
        ⟨(t.val.2.2, j), congrArg (fun s  => s.val.2.2) hj⟩
      erw [(presCoverRelatorTriangle_unique w f hf hw p t hj rfl), h.coverRelatorTriangle_map hw hv f hf g hg k hk hc,
        presCoverRelatorChain_single_triangle, presCoverRelatorChain_single_triangle,
        Finsupp.mapDomain_single]
    · erw [presCoverRelatorChain_single_off_coordinates w f hf hw t n
        (fun j hj => ht ⟨j, hj⟩), Finsupp.mapDomain_zero]
      apply presCoverRelatorChain_single_off_coordinates
      intro j hj
      erw [h.coverTriangle_projection f hf g hg k hk hc] at hj
      obtain ⟨i, _, hi⟩ := h.firstTriangle_preimage hw hv _ j hj <;> grind

end
section
variable {α β J K : Type u} {G : Type t} {H : Type s} [Group G] [Group H]
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v) (a : α → G) (b : β → H) (φ : G →* H)
  (hb : ∀ i, b (h.gen i) = φ (a i))

include hb in
theorem prefixVal_map (j : J) (k : ℕ) :
    prefixVal v b (h.cell j) k = φ (prefixVal w a j k) := by
  unfold prefixVal
  rw [h.word, ← List.map_take]
  exact DFunLike.congr_fun (by
      aesop : (FreeGroup.lift b).comp (FreeGroup.map h.gen) = φ.comp _) (FreeGroup.mk (List.take k (w j)))

include hb in
theorem roseVal_map (p q : Rose α) :
    roseVal b (h.roseMap p) (h.roseMap q) = φ (roseVal a p q) := by
  cases p <;> cases q <;> simp [roseMap, roseVal]
  split_ifs <;> simp_all

include hb in
theorem trivVal_map (j : J) (k : ℕ) (c : CPos) :
    trivVal v b (h.cell j) k c = φ (trivVal w a j k c) := by
  have ha : aFun v (h.cell j, k, CPos.cedgL) = _ :=
    h.attaching_map (j, k, CPos.cedgL)
  cases c <;> simp  [trivVal, h.prefixVal_map a b φ hb, (by
    rw [ha]
    exact h.roseVal_map a b φ hb Rose.base _ : roseVal b Rose.base (aFun v (h.cell j, k, CPos.cedgL)) =
      φ _)]

def cylinderFun : CylBase w → CylBase v
  | .inl p => .inl (h.roseMap p)
  | .inr p => .inr (h.circleFun p)

theorem posMap_inl (p : CylBase w) : h.posMap (.inl p) = .inl (h.cylinderFun p) := by
  cases p <;> rfl

theorem cylinderFun_retraction (p : CylBase w) :
    cylRetr (aHom v) (h.cylinderFun p) = h.roseMap (cylRetr (aHom w) p) := by
  cases p with
  | inl p => rfl
  | inr p => exact h.attaching_map p

variable (hw : ∀ j, wordVal a (w j) = 1) (hv : ∀ j, wordVal b (v j) = 1)

include hb in
/-- The complete presentation cocycle is natural under literal word embeddings. -/
theorem presCoc_map (p q : PresPos w) :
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
      change roseVal b _
        _ =
          _
      rw [h.cylinderFun_retraction, h.cylinderFun_retraction]
      exact h.roseVal_map a b φ hb _ _
    | inr j =>
      cases p with
      | inl r => exact (map_one φ).symm
      | inr c => exact h.trivVal_map a b φ hb c.1 c.2.1 c.2.2

include hb in
theorem readPath_map (p : List ((orderCx (PresPos w)).E × Bool)) :
    (presCoc v b hv).readPath (mapPath (orderCxMap h.posMap h.posMap.monotone) p) =
      φ ((presCoc w a hw).readPath p) := by
  rw [← OrdCocycle.comap_readPath, ← OrdCocycle.postcompose_readPath]
  exact congrArg (OrdCocycle.readPath · p)
    (OrdCocycle.eq_of_val_eq (h.presCoc_map a b φ hb hw hv))

include hb in
/-- Naturality holds on the actual path-class universal cover, not just on loops. -/
theorem readVertex_map (x : PresPos w) (p : UV (orderCx (PresPos w)) x) :
    (presCoc v b hv).readVertex (h.posMap x)
      (@univLiftV (orderCx (PresPos w)) (orderCx (PresPos v)) x
        (orderCxMap h.posMap h.posMap.monotone) p) =
        φ ((presCoc w a hw).readVertex x p) := by
  induction p using Quotient.inductionOn with
  | h p => exact h.readPath_map a b φ hb hw hv p.val

end
end FiniteChains.PresModel.PresWordEmbedding
