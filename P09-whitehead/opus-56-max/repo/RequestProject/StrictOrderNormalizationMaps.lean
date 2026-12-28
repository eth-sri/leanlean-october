module

public import RequestProject.OrderUniversalDeck
public import RequestProject.ChamberZConnected
public import RequestProject.OrderThreeNormalization
public import RequestProject.OrderIsoPi1Surjective
public import RequestProject.OrderReflexiveConjugation

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P]

/-- Actual cellular normalization and an actual monotone endomorphism commute
with the genuine two-to-one boundary. -/
theorem bdry2_normalizedStrictChain2 (g : P → P) (hg : Monotone g)
    (c : StrictOrdTri P →₀ ℤ) :
    bdry2 (strictOrderCx P) (normalizedStrictChain2 g hg c) =
      normalizedStrictChain1 g hg (bdry2 (strictOrderCx P) c) := by
  change bdry2 (strictOrderCx P)
    (normalizeOrdChain2 (chain2 (orderCxMap g hg) (chain2 (strictOrderIncl P) c))) =
    normalizeOrdChain1 (chain1 (orderCxMap g hg)
      (chain1 _ _))
  rw [bdry2_normalizeOrdChain2, bdry2_chain2, bdry2_chain2]

end FiniteChains.Comb
namespace FiniteChains.Comb
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The actual map on two-cycles induced by a monotone map. -/
def orderNerveCycleMap (f : P → Q) (hf : Monotone f) :
    LinearMap.ker (bdry2 (orderCx P)) →ₗ[ℤ] LinearMap.ker (bdry2 (orderCx Q)) where
  toFun c := ⟨chain2 (orderCxMap f hf) c.val, by
    change _ = 0
    rw [bdry2_chain2, c.property]
    rfl⟩
  map_add' c d := Subtype.ext (map_add _ _ _)
  map_smul' n c := Subtype.ext (map_smul _ _ _)

/-- The actual induced map on second integral order-nerve homology. -/
def orderNerveH2Map (f : P → Q) (hf : Monotone f) :
    OrderNerveH2 P →ₗ[ℤ] OrderNerveH2 Q :=
  (LinearMap.range (ordBoundary3Cycles P)).mapQ
    (LinearMap.range (ordBoundary3Cycles Q)) (orderNerveCycleMap f hf) (by
      rintro c ⟨y, rfl⟩
      exact ⟨_,
        Subtype.ext (chain2_ordBoundary3 f hf y).symm⟩)

/-- For an actual strict map, the normalized map is its genuine strict cellular chain map. -/
theorem normalizedStrictChain2_eq_strict (f : P → Q) (hf : StrictMono f)
    (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain2 f hf.monotone c = chain2 (strictOrderCxMap f hf) c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind [strictOrderCx]
  | single t n =>
    have h01 := hf t.2.1
    have h12 := hf t.2.2
    change normalizeOrdChain2 (Finsupp.mapDomain _
      (Finsupp.mapDomain _ _)) =
      _
    simp_all [normalizeOrdTriangle, orderCxMap, strictOrderIncl, strictOrderCxMap]

/-- Actual strict maps commute with genuine normalization of arbitrary finite weak chains. -/
theorem normalizeOrdChain2_strict_map (f : P → Q) (hf : StrictMono f)
    (c : OrdTri P →₀ ℤ) :
    normalizeOrdChain2 (chain2 (orderCxMap f hf.monotone) c) =
      chain2 (strictOrderCxMap f hf) (normalizeOrdChain2 c) := by
  rw [normalizeOrdChain2_map, normalizedStrictChain2_eq_strict]

open scoped Classical
/-! Regular-cover descent for arbitrary cell sets, carrying the actual
inclusions. No finite-complement hypothesis is needed for the chain or
its spherical vanishing. Finiteness can be supplied only where wanted.
Unverified source. -/

theorem pushF_eq_inr_imp {D K L : Complex2.{u}} (p : Hom D K) (i : Hom D L)
    (hi : Function.Injective i.onF) (e : L.F) (w : OffF i)
    (h : pushF p i e = Sum.inr w) : e = w.val := by
  by_cases he : ∃ d, i.onF d = e
  · obtain ⟨d, rfl⟩ := he
    rw [pushF_of_mem p hi] at h
    grind
  · rw [pushF_of_off p i ⟨e, fun d hd => he ⟨d, hd⟩⟩] at h
    grind

section Proper
variable {D K L L' : Complex2.{u}} (p : Hom D K) (j : Hom D L) (j' : Hom D L')
  (k : Hom L L') (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
  (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
  (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j')

end Proper

/-- Only actual map properties used in descent; no finite-cell assumptions. -/
structure RelativeCellChain (c : ℕ → Complex2.{u}) (n : ℕ) where
  inc : ∀ i, Hom (c i) (c (i + 1))
  incV : ∀ i, Function.Injective (inc i).onV
  incE : ∀ i, Function.Injective (inc i).onE
  incF : ∀ i, Function.Injective (inc i).onF
  conn : ∀ i, IsConnected (c i)
  zero : ∀ i < n, ZeroPi2 (inc i)
  pi1 : ∀ i, 1 ≤ i → i ≤ n → Pi1Trivial (inclFrom c inc i)
  proper : ∀ i < n, (¬ Function.Surjective (inc i).onE) ∨
    (¬ Function.Surjective (inc i).onF)

namespace RelativeCellChain
variable {c : ℕ → Complex2.{u}} {n : ℕ} (R : RelativeCellChain c n)

theorem inclV (i : ℕ) : Function.Injective (inclFrom c R.inc i).onV := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incV i).comp hi
theorem inclE (i : ℕ) : Function.Injective (inclFrom c R.inc i).onE := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incE i).comp hi
theorem inclF (i : ℕ) : Function.Injective (inclFrom c R.inc i).onF := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incF i).comp hi

variable {K : Complex2.{u}} (p : Hom (c 0) K)

def desc : ℕ → Complex2.{u}
  | 0 => K
  | i + 1 => pushoutComplex p (inclFrom c R.inc (i + 1)) (R.inclV (i + 1)) (R.inclE (i + 1))

def descInc : ∀ i, Hom (R.desc p i) (R.desc p (i + 1))
  | 0 => pushoutInl p (inclFrom c R.inc 1) (R.inclV 1) (R.inclE 1)
  | i + 1 => pushoutFunctor p (inclFrom c R.inc (i + 1)) (inclFrom c R.inc (i + 2))
      (R.inc (i + 1)) (R.inclV (i + 1)) (R.inclE (i + 1))
      (R.inclV (i + 2)) (R.inclE (i + 2)) (R.inclF (i + 2)) rfl

theorem descInc_injective_V : ∀ i, Function.Injective (R.descInc p i).onV
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injV K p _ _ _ _ _ _ _ _ rfl (R.incV (i + 1))
theorem descInc_injective_E : ∀ i, Function.Injective (R.descInc p i).onE
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injE K p _ _ _ _ _ _ _ _ rfl (R.incE (i + 1))
theorem descInc_injective_F : ∀ i, Function.Injective (R.descInc p i).onF
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injF K p _ _ _ _ _ _ _ _ rfl (R.incF (i + 1))

theorem desc_connected (hp : IsCovering p) (d₀ : (c 0).V) : ∀ i, IsConnected (R.desc p i)
  | 0 => isConnected_of_covering p hp (R.conn 0)
  | i + 1 => isConnected_pushoutComplex p (inclFrom c R.inc (i + 1))
      (R.inclV (i + 1)) (R.inclE (i + 1))
      (isConnected_of_covering p hp (R.conn 0)) (R.conn (i + 1)) d₀

theorem descInc_zeroPi2 (hp : IsCovering p) {Q : Type v} [Group Q]
    (a : DeckAction (c 0) Q) (hr : IsRegular p a)
    (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
    (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)
    (hD : IsAcyclic (c 0)) (d₀ : (c 0).V) : ∀ i < n, ZeroPi2 (R.descInc p i)
  | 0, hi => zeroPi2_pushoutInl (inclFrom c R.inc 1) (R.inclV 1) (R.inclE 1) (R.inclF 1)
      hp hD (R.conn 0) (isConnected_of_covering p hp (R.conn 0)) (R.conn 1)
      (R.pi1 1 le_rfl (by omega))
  | i + 1, hi => by
      apply zeroPi2_pushoutFunctor p _ _ _ _ _ _ _ _ _ rfl
        (R.desc_connected p hp d₀ (i + 2)) (R.zero _ hi)
      intro x z hz
      exact regularCover_cycle_mem_pi2FromSub_span p hp a hr he hf (R.conn 0) hD d₀
        _ _ _
        (R.inclF _) (R.conn _)
        (R.pi1 _ (by omega) (by omega)) x z hz

end RelativeCellChain
end FiniteChains.Comb
namespace FiniteChains.Comb
open FreeAbelianGroup
variable {P : Type u}

@[simp] theorem decodeOrdNerve0_of (l : List P) :
    decodeOrdNerve0 (of l) = decodeOrdVertexList l := lift_apply_of _ _

end FiniteChains.Comb
namespace FiniteChains.Comb.OrdCocycle
variable {P : Type u} [PartialOrder P] {G : Type v} [Group G]
  (c : OrdCocycle P G) (a : P)

/-- Actual upward edge lifting multiplies actual vertex reading by the actual cocycle value. -/
theorem readVertex_uOrderStep (p : UOrder P a) (q : P) (h : uOrderEnd p ≤ q) :
    c.readVertex a (uOrderStep p q h) = c.readVertex a p * c.val (uOrderEnd p) q :=
  c.readVertex_extend a _ p rfl

/-- Comparable actual universal-cover vertices satisfy the cocycle transport formula. -/
theorem readVertex_of_le (p q : UOrder P a) (h : p ≤ q) :
    c.readVertex a q = c.readVertex a p * c.val (uOrderEnd p) (uOrderEnd q) := by
  obtain ⟨hle, he⟩ := h
  rw [← he]
  simpa  [uOrderStep_end] using c.readVertex_uOrderStep a p _ hle

/-- Reading down a genuine lifted comparability multiplies by the inverse cocycle value. -/
theorem readVertex_lower_of_le (p q : UOrder P a) (h : p ≤ q) :
    c.readVertex a p = c.readVertex a q * (c.val (uOrderEnd p) (uOrderEnd q))⁻¹ := by
  rw [c.readVertex_of_le a p q h]
  simp

end FiniteChains.Comb.OrdCocycle
namespace FiniteChains.Comb.OrdCocycle
section
/-! A concrete ordered cover from a nonabelian cocycle, and its exact
realization in a universal order cover. Pending final Lean verification. -/

variable {P G : Type u} [PartialOrder P] [Group G] (c : OrdCocycle P G)

/-- The sheet is multiplied on the right when a comparability is traversed. -/
structure Cover (c : OrdCocycle P G) where
  point : P
  sheet : G

instance coverPartialOrder : PartialOrder c.Cover where
  le a b := a.point ≤ b.point ∧ a.sheet * c.val a.point b.point = b.sheet
  le_refl a := ⟨le_rfl, by simp⟩
  le_trans a b d hab hbd := ⟨hab.1.trans hbd.1, by
    rw [← c.comp hab.1 hbd.1, ← mul_assoc, hab.2, hbd.2]⟩
  le_antisymm a b hab hba := by
    have hp  := le_antisymm hab.1 hba.1
    cases a <;> simp_all

theorem coverProjection_isPosetCover : IsPosetCover (Cover.point (c := c)) := by
  refine ⟨fun _ _ h => h.1, fun p => ⟨⟨p, 1⟩, rfl⟩, ?_, ?_⟩
  · intro a p hp
    refine ⟨⟨p, a.sheet * c.val a.point p⟩, ⟨⟨hp, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨b, g⟩ ⟨h, hb⟩
    change b = p at hb
    subst b
    have hg : a.sheet * c.val a.point p = g := h.2
    cases hg
    rfl
  · intro a p hp
    refine ⟨⟨p, a.sheet * (c.val p a.point)⁻¹⟩,
      ⟨⟨hp, by simp⟩, rfl⟩, ?_⟩
    rintro ⟨b, g⟩ ⟨h, hb⟩
    change b = p at hb
    subst b
    cases (by
      rw [← h.2]
      group : g = a.sheet * (c.val p a.point)⁻¹)
    rfl

/-- Left translation changes the sheet and preserves every incidence. -/
def coverDeck (g : G) : c.Cover ≃o c.Cover where
  toFun x := ⟨x.point, g * x.sheet⟩
  invFun x := ⟨x.point, g⁻¹ * x.sheet⟩
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    change (x.point ≤ y.point ∧ (g * x.sheet) * c.val x.point y.point = g * y.sheet) ↔
      (x.point ≤ y.point ∧ _)
    simp  [mul_assoc]

variable (a : P) (hc : IsConnected (orderCx P))
  (hm : Function.Bijective (c.monodromy a))

include hc hm in
theorem exists_point_reading (p : P) (g : G) :
    ∃ v : UOrder P a, uOrderEnd v = p ∧ c.readVertex a v = g := by
  obtain ⟨v, hv⟩ := (uOrderEnd_isPosetCover hc).surj p
  obtain ⟨w, hw, hread⟩ := c.readVertex_fibre_surjective a hm.2 v g <;> aesop

/-- Actual path class with the specified endpoint and full group reading. -/
def pointReading (p : P) (g : G) : UOrder P a :=
  Classical.choose (c.exists_point_reading a hc hm p g)

theorem pointReading_end (p : P) (g : G) :
    uOrderEnd (c.pointReading a hc hm p g) = p :=
  (Classical.choose_spec (c.exists_point_reading a hc hm p g)).1

theorem pointReading_read (p : P) (g : G) :
    c.readVertex a (c.pointReading a hc hm p g) = g :=
  (Classical.choose_spec (c.exists_point_reading a hc hm p g)).2

/-- Comparable endpoint/read pairs lift to actual comparable vertices. -/
theorem pointReading_le {p r : P} {g h : G} (hpr : p ≤ r)
    (hgh : g * c.val p r = h) :
    c.pointReading a hc hm p g ≤ c.pointReading a hc hm r h := by
  let v := c.pointReading a hc hm p g
  have hv : uOrderEnd v = p := c.pointReading_end a hc hm p g
  let w := uOrderStep v r (by grind)
  rw [← (c.readVertex_fibre_injective a hm.1 w _
      ((uOrderStep_end v r _).trans (c.pointReading_end a hc hm r h).symm)
      ((by
    change c.readVertex a (extend _ v) = h
    rw [c.readVertex_extend a _ v rfl, c.pointReading_read,
      readGerm_ordPos, hv, hgh] : c.readVertex a w = h).trans (c.pointReading_read a hc hm r h).symm))]
  exact uOrderStep_le v r _

end
end FiniteChains.Comb.OrdCocycle
namespace FiniteChains.Comb.StrictNormalized
variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- The normalized strict edge-chain map of an arbitrary monotone map. -/
def mapOne (f : P → Q) (hf : Monotone f) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge Q →₀ ℤ) :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap f hf)).comp (chain1 (strictOrderIncl P)))

theorem mapOne_single (f : P → Q) (hf : Monotone f) (e : StrictOrdEdge P) (n : ℤ) :
    mapOne f hf (Finsupp.single e n) =
      n • normalizeOrdEdge ⟨(f e.1.1, f e.1.2), hf e.2.le⟩ := by
  change normalizeOrdChain1 (Finsupp.mapDomain _
    (Finsupp.mapDomain _ _)) = _
  aesop

theorem mapOne_strict (f : P → Q) (hf : StrictMono f) (c : StrictOrdEdge P →₀ ℤ) :
    mapOne f hf.monotone c = chain1 (strictOrderCxMap f hf) c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    rw [mapOne_single]
    simp [normalizeOrdEdge, (hf e.2).ne, chain1, strictOrderCxMap]

theorem mapOne_id (c : StrictOrdEdge P →₀ ℤ) : mapOne id monotone_id c = c :=
  normalizedStrictChain1_id c

theorem mapOne_comp (f : P → Q) (hf : Monotone f) (g : Q → R) (hg : Monotone g)
    (c : StrictOrdEdge P →₀ ℤ) :
    mapOne g hg (mapOne f hf c) = mapOne (g ∘ f) (hg.comp hf) c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single e n =>
    rw [mapOne_single, map_smul]
    by_cases h : f e.1.1 = f e.1.2
    · grind [normalizeOrdEdge, mapOne_single]
    · rw [show normalizeOrdEdge ⟨(f e.1.1, f e.1.2), hf e.2.le⟩ =
        Finsupp.single ⟨(f e.1.1, f e.1.2), lt_of_le_of_ne (hf e.2.le) h⟩ 1 by
          simp_all [normalizeOrdEdge], mapOne_single, one_smul, mapOne_single]
      rfl

/-- Exact naturality of normalization under a strict change of coordinates. -/
theorem mapOne_semiconj (e : P → Q) (he : StrictMono e)
    (g : P → P) (hg : Monotone g) (h : Q → Q) (hh : Monotone h)
    (hs : ∀ x, e (g x) = h (e x)) (c : StrictOrdEdge P →₀ ℤ) :
    chain1 (strictOrderCxMap e he) (normalizedStrictChain1 g hg c) =
      normalizedStrictChain1 h hh (chain1 (strictOrderCxMap e he) c) := by
  change chain1 (strictOrderCxMap e he) (mapOne g hg c) =
    mapOne h hh _
  rw [← mapOne_strict e he, ← mapOne_strict e he, mapOne_comp, mapOne_comp]
  have heq : e ∘ g = h ∘ e := funext hs
  grind

end FiniteChains.Comb.StrictNormalized
section
end
