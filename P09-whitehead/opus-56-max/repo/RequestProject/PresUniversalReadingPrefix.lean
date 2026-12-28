module

public import RequestProject.PresPosetReading
public import RequestProject.OrderNervePositiveFillings
public import RequestProject.PresPosetDimension
public import RequestProject.StrictOrderNormalizationMaps

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.PresModel
variable {α J : Type u} {G : Type v} [Group G]
  (w : J → List (α × Bool)) (gen : α → G)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} {G : Type v} [Group G]
  (w : J → List (α × Bool)) (gen : α → G)
  (hrel : ∀ j, wordVal gen (w j) = 1) (a : PresPos w)

/-- The actual lifted cone midpoint reads as its apex reading times the signed word prefix. -/
theorem presUniversal_midpoint_reading (j : J) (k : ℕ) (b : α × Bool)
    (hb : (w j)[k]? = some b) (p q : UOrder (PresPos w) a) (hle : p ≤ q)
    (hp : uOrderEnd p = iCirc w (TCirc.pt w j k CPos.cmid))
    (hq : uOrderEnd q = apexOf w j) :
    (presCoc w gen hrel).readVertex a p =
      (presCoc w gen hrel).readVertex a q *
        (prefixVal w gen j k * (if b.2 then 1 else (gen b.1)⁻¹)) := by
  rw [(presCoc w gen hrel).readVertex_lower_of_le a p q hle, hp, hq]
  change _ * (trivVal w gen j k CPos.cmid)⁻¹ = _
  rw [(by
    rw [(by
      unfold trivVal
      rw [aFun_cedgL_of_get w hb]
      aesop : trivVal w gen j k CPos.cmid =
        (if b.2 then (1 : G) else gen b.1) * (prefixVal w gen j k)⁻¹)]
    aesop : (trivVal w gen j k CPos.cmid)⁻¹ =
      prefixVal w gen j k * (if b.2 then (1 : G) else (gen b.1)⁻¹))]

end FiniteChains.PresModel
namespace FiniteChains.Comb.OrdCocycle
variable {P G : Type u} [PartialOrder P] [Group G] (c : OrdCocycle P G)

/-- Sheet coordinates on an actual fibre of the cocycle covering. -/
def coverFibreEquiv (p : P) : {x : c.Cover // x.point = p} ≃ G where
  toFun x := x.val.sheet
  invFun g := ⟨⟨p, g⟩, rfl⟩
  left_inv x := by
    aesop
  right_inv _ := rfl

/-- The genuine universal-cover path class maps to its endpoint and reading. -/
def universalReading (a : P) (v : UOrder P a) : c.Cover :=
  ⟨uOrderEnd v, c.readVertex a v⟩

theorem universalReading_surjective (a : P) (hP : IsConnected (orderCx P))
    (hm : Function.Surjective (c.monodromy a)) :
    Function.Surjective (c.universalReading a) := by
  rintro ⟨p, g⟩
  obtain ⟨v, hv⟩ := (uOrderEnd_isPosetCover (a := a) hP).surj p
  obtain ⟨z, hz, hg⟩ := c.readVertex_fibre_surjective a hm v g
  refine ⟨z, ?_⟩
  simp_all [uOrderEnd, universalReading]

/-- Surjective monodromy, rather than faithful monodromy, gives a connected cover. -/
theorem cover_isConnected (a : P) (hP : IsConnected (orderCx P))
    (hm : Function.Surjective (c.monodromy a)) : IsConnected (orderCx c.Cover) := by
  intro v w
  obtain ⟨v', rfl⟩ := c.universalReading_surjective a hP hm v
  obtain ⟨w', rfl⟩ := c.universalReading_surjective a hP hm w
  obtain ⟨p, hp⟩ := uOrder_complex_isConnected   v' w'
  exact ⟨mapPath (orderCxMap _ (by
    rintro v w ⟨h, hw⟩
    refine ⟨h, ?_⟩
    change c.readVertex a v * c.val (uOrderEnd v) (uOrderEnd w) = c.readVertex a w
    have he := c.readVertex_extend a (ordPos h) v rfl
    change c.readVertex a (uOrderStep v _ h) =
      c.readVertex a v * c.val (uOrderEnd v) (uOrderEnd w) at he
    grind : Monotone (c.universalReading a))) p,
    isPath_mapPath _ hp⟩

theorem cover_deck_transitive (v w : c.Cover) (h : v.point = w.point) :
    ∃ e : c.Cover ≃o c.Cover,
      (∀ p, (e p).point = p.point) ∧ e v = w := by
  refine ⟨c.coverDeck (w.sheet * v.sheet⁻¹), fun _ => rfl, ?_⟩
  simp_all [coverDeck]

def coverBase (a : P) : c.Cover := ⟨a, 1⟩
def coverHom : Hom (orderCx c.Cover) (orderCx P) :=
  orderCxMap Cover.point c.coverProjection_isPosetCover.mono

theorem coverGerm_sheet (e : (orderCx c.Cover).E × Bool) :
    (germSrc (orderCx c.Cover).src (orderCx c.Cover).tgt e).sheet *
        c.readGerm ((c.coverHom).onE e.1, e.2) =
      (germTgt (orderCx c.Cover).src (orderCx c.Cover).tgt e).sheet := by
  obtain ⟨e, b⟩ := e
  cases b with
  | true => exact e.property.2
  | false =>
    change e.val.2.sheet * (c.val e.val.1.point e.val.2.point)⁻¹ = e.val.1.sheet
    rw [← e.property.2]
    simp

theorem coverPath_sheet {a b : c.Cover} {p : List ((orderCx c.Cover).E × Bool)}
    (hp : IsPath (orderCx c.Cover).src (orderCx c.Cover).tgt p a b) :
    a.sheet * c.readPath (mapPath c.coverHom p) = b.sheet := by
  induction p generalizing a with
  | nil => cases hp; simp
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    change a.sheet * c.readPath ((_, e.2) :: mapPath c.coverHom p) = _
    rw [readPath_cons, ← mul_assoc, ha, c.coverGerm_sheet]
    exact ih hp

/-- The fundamental group of the honest cocycle cover maps to the monodromy kernel. -/
def coverPi1KernelHom (a : P) :
    Pi1 (orderCx c.Cover) (c.coverBase a) →* (c.monodromy a).ker :=
  (pi1Map c.coverHom (c.coverBase a)).codRestrict _ fun g => by
    induction g using Quotient.inductionOn with
    | h p =>
      have h := c.coverPath_sheet p.property
      aesop

def coverPi1KernelEquiv (a : P) :
    Pi1 (orderCx c.Cover) (c.coverBase a) ≃* (c.monodromy a).ker :=
  MulEquiv.ofBijective (c.coverPi1KernelHom a)
    ⟨fun g h he => pi1Map_injective_of_isCovering
        (isCovering_orderCxMap c.coverProjection_isPosetCover) _
          (congrArg Subtype.val he), by
      intro g
      obtain ⟨p, hp⟩ := Quotient.exists_rep g.val
      change Pi1.mk p = g.val at hp
      have hread : c.readPath p.val = 1 := by
        aesop
      obtain ⟨m, b, hm, he⟩ := exists_liftPathAt
        (isCovering_orderCxMap c.coverProjection_isPosetCover)
        p.val (c.coverBase a) a p.property
      change mapPath c.coverHom m = p.val at he
      have hbpoint : b.point = a :=
        isPath_endpoint_eq (isPath_mapPath c.coverHom hm) (he.symm ▸ p.property)
      have hbsheet : b.sheet = 1 := by
        have h := c.coverPath_sheet hm
        simp_all [coverBase]
      refine ⟨Pi1.mk ⟨m, (by
        cases b <;> aesop : b = c.coverBase a) ▸ hm⟩, ?_⟩
      apply Subtype.ext
      change Pi1.mk ⟨mapPath c.coverHom m, _⟩ = g.val
      simp_all⟩

end FiniteChains.Comb.OrdCocycle
section
end
