module

public import RequestProject.CombHurewicz1Pres
public import RequestProject.OrderCocycleExtension

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb
/-! The genuine simplicial two-skeleton of a partial order: no degenerate edges or triangles. -/

variable (P : Type u) [PartialOrder P]

def StrictOrdEdge := {p : P × P // p.1 < p.2}
def StrictOrdTri := {p : P × P × P // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

def strictOrderCx : Complex2.{u} where
  V := P
  E := StrictOrdEdge P
  F := StrictOrdTri P
  src e := e.1.1
  tgt e := e.1.2
  base t := t.1.1
  att t := [((⟨(t.1.1, t.1.2.1), t.2.1⟩ : StrictOrdEdge P), true),
    ((⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : StrictOrdEdge P), true),
    ((⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ : StrictOrdEdge P), false)]
  att_isLoop := fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- The inclusion of nondegenerate simplices into the unnormalized cellular model. -/
def strictOrderIncl : Hom (strictOrderCx P) (orderCx P) where
  onV := id
  onE e := ⟨e.1, e.2.le⟩
  onF t := ⟨t.1, t.2.1.le, t.2.2.le⟩
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

instance [Finite P] : Finite (strictOrderCx P).E :=
  inferInstanceAs (Finite {p : P × P // p.1 < p.2})
instance [Finite P] : Finite (strictOrderCx P).F :=
  inferInstanceAs (Finite {p : P × P × P // p.1 < p.2.1 ∧ p.2.1 < p.2.2})

variable {P}

/-- Erase a degenerate germ, retaining each genuine edge with its orientation. -/
def normalizeOrdGerm (e : (orderCx P).E × Bool) :
    List ((strictOrderCx P).E × Bool) := by
  classical
  exact if h : e.1.1.1 = e.1.1.2 then [] else
    [(⟨e.1.1, lt_of_le_of_ne e.1.2 h⟩, e.2)]

def normalizeOrdPath (p : List ((orderCx P).E × Bool)) :
    List ((strictOrderCx P).E × Bool) := p.flatMap normalizeOrdGerm

/-- Normalizing an edge path preserves both endpoints. -/
theorem normalizeOrdPath_isPath {p : List ((orderCx P).E × Bool)} {a b : P}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    IsPath (strictOrderCx P).src (strictOrderCx P).tgt (normalizeOrdPath p) a b := by
  induction p generalizing a with
  | nil => exact hp
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    exact (by
      classical
      unfold normalizeOrdGerm
      split_ifs with h
      · obtain ⟨e, b⟩ := e
        cases b with
        | false => exact h.symm
        | true => exact h
      aesop : IsPath (strictOrderCx P).src (strictOrderCx P).tgt (normalizeOrdGerm e)
      (germSrc (orderCx P).src (orderCx P).tgt e)
      (germTgt (orderCx P).src (orderCx P).tgt e)).append (ih hp)

/-- Removing degenerate simplices preserves connectedness. -/
theorem strictOrderCx_isConnected (h : IsConnected (orderCx P)) :
    IsConnected (strictOrderCx P) := by
  intro a b
  obtain ⟨p, hp⟩ := h a b
  exact ⟨normalizeOrdPath p, normalizeOrdPath_isPath hp⟩

/-- The degenerate loop edge is null-homotopic, by its triangular relation. -/
theorem htpy_ordSelf_nil (a : P) : Htpy (orderCx P) a a [ordPos (le_refl a)] [] :=
  htpy_of_cocycles (isPath_ordPos _) rfl fun _ _ c => by simp

/-- Erasing degenerate edges does not change an edge path's homotopy class. -/
theorem normalizeOrdPath_htpy {p : List ((orderCx P).E × Bool)} {a b : P}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    Htpy (orderCx P) a b (mapPath (strictOrderIncl P) (normalizeOrdPath p)) p := by
  refine htpy_of_cocycles (isPath_mapPath _ (normalizeOrdPath_isPath hp)) hp fun G _ c => ?_
  clear hp
  induction p with
  | nil => rfl
  | cons e p ih =>
    change c.readPath (mapPath _ (normalizeOrdGerm e ++ normalizeOrdPath p)) = _
    rw [mapPath_append, c.readPath_append, ih, c.readPath_cons]
    congr 1
    obtain ⟨⟨⟨a, b⟩, h⟩, s⟩ := e
    by_cases i : a = b
    · subst i
      cases s <;> simp [normalizeOrdGerm, OrdCocycle.readGerm, OrdCocycle.labels, EdgeLabels.germ]
    · simp [normalizeOrdGerm, i, mapPath, strictOrderIncl]

/-- The genuine simplicial two-skeleton has exactly the same edge-path fundamental group
as the weak-chain model. No group comparison is supplied as a hypothesis. -/
def strictOrderPi1Equiv (a : P) : Pi1 (strictOrderCx P) a ≃* Pi1 (orderCx P) a :=
  .ofBijective (pi1Map (strictOrderIncl P) a) (by
    classical
    refine ⟨(injective_iff_map_eq_one _).2 ?_, ?_⟩
    · rintro ⟨p⟩ hp
      obtain ⟨w, hw, h⟩ := EdgeLabels.exists_universal (X := strictOrderCx P) a
      let c : OrdCocycle P (Pi1 (strictOrderCx P) a) := {
        val a b := if h : a < b then w ⟨(a, b), h⟩ else 1
        comp {a b d} h h' := by
          obtain rfl | h := h.eq_or_lt
          · simp
          obtain rfl | h' := h'.eq_or_lt
          · simp
          simp only [h, h', h.trans h', dite_true]
          have : w ⟨(a, b), h⟩ * (w ⟨(b, d), h'⟩ * ((w ⟨(a, d), h.trans h'⟩)⁻¹ * 1)) = 1 :=
            hw ⟨(a, b, d), h, h'⟩
          rw [mul_one, ← mul_assoc] at this
          exact mul_inv_eq_one.1 this }
      refine (h p).symm.trans (.trans ?_ (c.readPath_htpy (Quotient.exact hp)))
      refine .trans ?_ (EdgeLabels.read_mapPath c.labels (strictOrderIncl P) p.1).symm
      exact congrArg (EdgeLabels.read · p.1) (funext fun e => by
        have : e.1.1 < e.1.2 := e.2
        simp [c, OrdCocycle.labels, strictOrderIncl, this])
    · rintro ⟨p⟩
      exact ⟨.mk ⟨_, normalizeOrdPath_isPath p.2⟩, Quotient.sound (normalizeOrdPath_htpy p.2)⟩)

section Maps
variable {Q : Type u} [PartialOrder Q]

/-- A strict monotone map induces a cellular map on genuine simplicial two-skeleta. -/
def strictOrderCxMap (f : P → Q) (hf : StrictMono f) :
    Hom (strictOrderCx P) (strictOrderCx Q) where
  onV := f
  onE e := ⟨(f e.1.1, f e.1.2), hf e.2⟩
  onF t := ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf t.2.1, hf t.2.2⟩
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

end Maps
end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Integral cellular normalization of weak order chains, without finite cell assumptions. -/

variable {P : Type u} [PartialOrder P]

def normalizeOrdEdge (e : OrdEdge P) : StrictOrdEdge P →₀ ℤ := by
  classical
  exact if h : e.1.1 = e.1.2 then 0 else
    Finsupp.single ⟨e.1, lt_of_le_of_ne e.2 h⟩ 1

def normalizeOrdChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdEdge P →₀ ℤ) :=
  Finsupp.linearCombination ℤ normalizeOrdEdge

def normalizeOrdTriangle (t : OrdTri P) : StrictOrdTri P →₀ ℤ := by
  classical
  exact if h : t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2 then
    Finsupp.single ⟨t.1, h⟩ 1 else 0

def normalizeOrdChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ normalizeOrdTriangle

@[simp] theorem normalizeOrdChain1_single (e : OrdEdge P) (n : ℤ) :
    normalizeOrdChain1 (Finsupp.single e n) = n • normalizeOrdEdge e := by
  simp [normalizeOrdChain1]

@[simp] theorem normalizeOrdChain2_single (t : OrdTri P) (n : ℤ) :
    normalizeOrdChain2 (Finsupp.single t n) = n • normalizeOrdTriangle t := by
  simp [normalizeOrdChain2]

theorem normalizeOrdChain1_pathChain (p : List ((orderCx P).E × Bool)) :
    normalizeOrdChain1 (pathChain p) = pathChain (normalizeOrdPath p) := by
  classical
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [pathChain_cons, map_add, ih]
    change _ = pathChain (normalizeOrdGerm e ++ normalizeOrdPath p)
    rcases e with ⟨e, b⟩
    cases b <;> by_cases h : e.1.1 = e.1.2 <;>
      simp [normalizeOrdGerm, normalizeOrdEdge, h, pathChain]

theorem bdry1_normalizeOrdEdge (e : OrdEdge P) :
    bdry1 (strictOrderCx P) (normalizeOrdEdge e) =
      Finsupp.single e.1.2 1 - Finsupp.single e.1.1 1 := by
  classical
  by_cases h : e.1.1 = e.1.2
  · simp [normalizeOrdEdge, h]
  simp_all [normalizeOrdEdge, strictOrderCx, bdry1]

/-- Normalization commutes with the first cellular boundary. -/
theorem bdry1_normalizeOrdChain1 (c : OrdEdge P →₀ ℤ) :
    bdry1 (strictOrderCx P) (normalizeOrdChain1 c) = bdry1 (orderCx P) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    rw [normalizeOrdChain1_single, map_smul, bdry1_normalizeOrdEdge, bdry1_single]
    rfl

/-- Degenerate triangles normalize to zero; genuine triangles retain their boundary. -/
theorem bdry2_normalizeOrdTriangle (t : OrdTri P) :
    bdry2 (strictOrderCx P) (normalizeOrdTriangle t) =
      pathChain (normalizeOrdPath ((orderCx P).att t)) := by
  classical
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  by_cases heab : a = b
  · subst b
    by_cases hac : a = c <;> simp [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx,
      pathChain, hac]
  · by_cases hebc : b = c
    · subst c
      simp [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx,
        pathChain, heab]
    · have hab'  := lt_of_le_of_ne hab heab
      have hbc'  := lt_of_le_of_ne hbc hebc
      simp [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx,
        strictOrderCx, bdry2, hab', hbc', hab'.ne, hbc'.ne, (hab'.trans hbc').ne]

/-- Normalization commutes with the second cellular boundary. -/
theorem bdry2_normalizeOrdChain2 (c : OrdTri P →₀ ℤ) :
    bdry2 (strictOrderCx P) (normalizeOrdChain2 c) =
      normalizeOrdChain1 (bdry2 (orderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    rw [normalizeOrdChain2_single, map_smul, bdry2_normalizeOrdTriangle,
      bdry2_single, map_smul, normalizeOrdChain1_pathChain]

/-- Normalization is a retraction of the inclusion on one-chains. -/
theorem normalizeOrdChain1_inclusion (c : StrictOrdEdge P →₀ ℤ) :
    normalizeOrdChain1 (Finsupp.mapDomain (strictOrderIncl P).onE c) = c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [normalizeOrdChain1]
  | single e n =>
    simp [normalizeOrdEdge, strictOrderIncl, e.2.ne]

/-- Normalization is a retraction of the inclusion on two-chains. -/
theorem normalizeOrdChain2_inclusion (c : StrictOrdTri P →₀ ℤ) :
    normalizeOrdChain2 (Finsupp.mapDomain (strictOrderIncl P).onF c) = c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [normalizeOrdChain2]
  | single t n =>
    simp [normalizeOrdTriangle, strictOrderIncl, t.2.1, t.2.2]

/-- Every weak cellular two-cycle has a normalized strict cellular two-cycle. -/
theorem normalizeOrdChain2_cycle (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    bdry2 (strictOrderCx P) (normalizeOrdChain2 c) = 0 := by
  rw [bdry2_normalizeOrdChain2, hc, map_zero]

/-! Explicit degree-two normalization homotopy in the full weak order nerve. -/

def OrdTet (P : Type u) [PartialOrder P] :=
  {t : P × P × P × P // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2}

def ordTetBoundary (t : OrdTet P) : OrdTri P →₀ ℤ :=
  Finsupp.single ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ 1 +
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ 1

def ordBoundary3 : (OrdTet P →₀ ℤ) →ₗ[ℤ] (OrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ ordTetBoundary

/-- The alternating three-simplex boundary is a genuine cellular two-cycle. -/
theorem bdry2_ordTetBoundary (t : OrdTet P) :
    bdry2 (orderCx P) (ordTetBoundary t) = 0 := by
  simp  [ordTetBoundary, bdry2_single (X := orderCx P)]
  simp [orderCx, pathChain]
  all_goals abel

theorem bdry2_ordBoundary3 (c : OrdTet P →₀ ℤ) :
    bdry2 (orderCx P) (ordBoundary3 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    simp  [ordBoundary3, bdry2_ordTetBoundary]

def ordNormalizationHomotopy1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ]
    (OrdTri P →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ (fun e =>
    if e.1.1 = e.1.2 then
      Finsupp.single ⟨(e.1.1, e.1.1, e.1.1), le_rfl, le_rfl⟩ 1 else 0)

def ordNormalizationTriangleHomotopy (t : OrdTri P) : OrdTet P →₀ ℤ := by
  classical
  exact if h : t.1.1 = t.1.2.1 then
    Finsupp.single ⟨(t.1.1, t.1.1, t.1.1, t.1.2.2), le_rfl, le_rfl,
      h ▸ t.2.2⟩ 1 else if h' : t.1.2.1 = t.1.2.2 then
    -Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.1, t.1.2.1), t.2.1, le_rfl, le_rfl⟩ 1
    else 0

def ordNormalizationHomotopy2 : (OrdTri P →₀ ℤ) →ₗ[ℤ]
    (OrdTet P →₀ ℤ) :=
  Finsupp.linearCombination ℤ ordNormalizationTriangleHomotopy

/-- The inclusion on strict two-chains, as an integer-linear map. -/
def ordStrictInclusion2 : (StrictOrdTri P →₀ ℤ) →ₗ[ℤ]
    (OrdTri P →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ (strictOrderIncl P).onF

/-- The explicit normalization homotopy on arbitrary finitely supported two-chains. -/
theorem ordNormalization_chain_identity (c : OrdTri P →₀ ℤ) :
    c - ordStrictInclusion2 (normalizeOrdChain2 c) =
    ordNormalizationHomotopy1 (bdry2 (orderCx P) c) +
      ordBoundary3 (ordNormalizationHomotopy2 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp  
    rw [add_sub_add_comm, hc, hd]
    abel
  | single t n =>
    rw [bdry2_single]
    simpa [ordStrictInclusion2, ordNormalizationHomotopy2, smul_sub] using (congrArg (fun x  => n • x)
      (by
        classical
        rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
        by_cases heab : a = b
        · simp_all [normalizeOrdTriangle, ordNormalizationHomotopy1, pathChain, orderCx, ordNormalizationTriangleHomotopy, ordBoundary3, ordTetBoundary]
        · by_cases hebc : b = c
          · subst c
            simp [normalizeOrdTriangle, ordNormalizationHomotopy1, pathChain, orderCx,
              ordNormalizationTriangleHomotopy, ordBoundary3, ordTetBoundary, heab]
          · have hab'  := lt_of_le_of_ne hab heab
            have hbc'  := lt_of_le_of_ne hbc hebc
            simp [normalizeOrdTriangle, strictOrderIncl, ordNormalizationHomotopy1,
              pathChain, orderCx, ordNormalizationTriangleHomotopy, hab', hbc', heab, hebc, (hab'.trans hbc').ne] : Finsupp.single t (1 : ℤ) -
      (Finsupp.mapDomain (strictOrderIncl P).onF (normalizeOrdTriangle t) : OrdTri P →₀ ℤ) =
    ordNormalizationHomotopy1 (pathChain ((orderCx P).att t)) +
      ordBoundary3 (ordNormalizationTriangleHomotopy t)))

/-- A cellular two-cycle differs from its normalized image by an explicit three-boundary
in the full order nerve. No identification of the truncated second homotopy groups is used. -/
theorem ordNormalization_cycle_boundary (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    c - ordStrictInclusion2 (normalizeOrdChain2 c) =
      ordBoundary3 (ordNormalizationHomotopy2 c) := by
  rw [ordNormalization_chain_identity, hc, map_zero, zero_add]

/-! The actual cellular boundary maps in degrees two and three agree with the full nerve. -/

def ordNerveChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun e => FreeAbelianGroup.of [e.1.1, e.1.2])

def ordNerveChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun t => FreeAbelianGroup.of [t.1.1, t.1.2.1, t.1.2.2])

def ordNerveChain3 : (OrdTet P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun t =>
    FreeAbelianGroup.of [t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2])

/-- A triangle's attaching edge chain is its alternating simplicial boundary. -/
theorem ordNerveChain1_bdry2 (c : OrdTri P →₀ ℤ) :
    ordNerveChain1 (bdry2 (orderCx P) c) = Nerve.bdry (ordNerveChain2 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    rw [bdry2_single]
    simp [ordNerveChain1, ordNerveChain2, pathChain, orderCx, Nerve.bdryOn,
      smul_sub]
    abel

/-- The cellular three-boundary is exactly the full nerve three-boundary. -/
theorem ordNerveChain2_ordBoundary3 (c : OrdTet P →₀ ℤ) :
    ordNerveChain2 (ordBoundary3 c) = Nerve.bdry (ordNerveChain3 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    simp [ordNerveChain2, ordNerveChain3, ordBoundary3, ordTetBoundary,
      Nerve.bdryOn]
    abel

/-- The normalized image of every weak two-cycle represents the same full-nerve class. -/
theorem ordNerve_normalization_cycle (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    ordNerveChain2 c - ordNerveChain2 (ordStrictInclusion2 (normalizeOrdChain2 c)) =
      Nerve.bdry (ordNerveChain3 (ordNormalizationHomotopy2 c)) := by
  rw [← map_sub, ordNormalization_cycle_boundary c hc, ordNerveChain2_ordBoundary3]

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Three-simplex maps and their unique lifts through actual poset coverings. -/

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The three-cell map of the full nerve, without truncating at the two-skeleton. -/
def ordTetMap (f : P → Q) (hf : Monotone f) (t : OrdTet P) : OrdTet Q :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
    hf t.2.1, hf t.2.2.1, hf t.2.2.2⟩

namespace IsPosetCover
variable {f : P → Q} (hf : IsPosetCover f)

/-- Every full-nerve three-cell lifts uniquely from a specified lift of its first vertex. -/
theorem existsUnique_tetLift (s : OrdTet Q) (a : P) (ha : f a = s.1.1) :
    ∃! t : OrdTet P, t.1.1 = a ∧ ordTetMap f hf.mono t = s := by
  obtain ⟨b, ⟨hab, hfb⟩, -⟩ := hf.up a s.1.2.1 (by grind)
  obtain ⟨c, ⟨hbc, hfc⟩, -⟩ := hf.up b s.1.2.2.1 (by grind)
  obtain ⟨d, ⟨hcd, hfd⟩, -⟩ := hf.up c s.1.2.2.2 (by grind)
  refine ⟨⟨(a, b, c, d), hab, hbc, hcd⟩, ⟨rfl, ?_⟩, ?_⟩
  · simp_all [ordTetMap]
  · intro t ht
    have hb : t.1.2.1 = b := hf.up_inj (by grind) hab
      ((congrArg (fun s : OrdTet Q => s.1.2.1) ht.2).trans hfb.symm)
    have hc : t.1.2.2.1 = c := hf.up_inj
      (by grind) (hab.trans hbc)
      ((congrArg (fun s : OrdTet Q => s.1.2.2.1) ht.2).trans hfc.symm)
    have hd : t.1.2.2.2 = d := hf.up_inj
      (by grind)
      ((hab.trans hbc).trans hcd)
      ((congrArg (fun s : OrdTet Q => s.1.2.2.2) ht.2).trans hfd.symm)
    aesop

end IsPosetCover

section
/-! The actual lifted three-simplices of the path-class universal cover of an order nerve. -/

/-- A lifted three-simplex is a simplex and a path class at its first vertex. -/
def UOrdTet (P : Type u) [PartialOrder P] (a : P) :=
  {vt : UV (orderCx P) a × OrdTet P // endV vt.1 = vt.2.1.1}

variable {a : P}

/-- The lifted first face starts at the next vertex of the simplex. -/
def uOrdTetFace0 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(extend (ordPos t.1.2.2.1) t.1.1,
    ⟨(t.1.2.1.2.1, t.1.2.1.2.2.1, t.1.2.1.2.2.2), t.1.2.2.2⟩),
    endV_extend (eb := ordPos t.1.2.2.1) t.2⟩

def uOrdTetFace1 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(t.1.2.1.1, t.1.2.1.2.2.1, t.1.2.1.2.2.2),
    t.1.2.2.1.trans t.1.2.2.2.1, t.1.2.2.2.2⟩), t.2⟩

def uOrdTetFace2 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(t.1.2.1.1, t.1.2.1.2.1, t.1.2.1.2.2.2),
    t.1.2.2.1, t.1.2.2.2.1.trans t.1.2.2.2.2⟩), t.2⟩

def uOrdTetFace3 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(t.1.2.1.1, t.1.2.1.2.1, t.1.2.1.2.2.1),
    t.1.2.2.1, t.1.2.2.2.1⟩), t.2⟩

def uOrdTetBoundary (t : UOrdTet P a) : UF (orderCx P) a →₀ ℤ :=
  Finsupp.single (uOrdTetFace0 t) 1 - Finsupp.single (uOrdTetFace1 t) 1 +
    Finsupp.single (uOrdTetFace2 t) 1 - Finsupp.single (uOrdTetFace3 t) 1

def uOrdBoundary3 : (UOrdTet P a →₀ ℤ) →ₗ[ℤ] (UF (orderCx P) a →₀ ℤ) :=
  Finsupp.linearCombination ℤ uOrdTetBoundary

variable {f : P → Q} (hf : IsPosetCover f) (d₀ : P)

/-- The three-cell lift into a simply connected poset covering, extending the canonical
 path-class covering map on vertices and faces. -/
def coveredOrdTet (t : UOrdTet Q (f d₀)) : OrdTet P :=
  Classical.choose (hf.existsUnique_tetLift t.1.2
    (@coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
      (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1)
    (by
      exact (@onV_coverV _ _ _
        (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1).trans t.2))

theorem coveredOrdTet_spec (t : UOrdTet Q (f d₀)) :
    (coveredOrdTet hf d₀ t).1.1 =
      @coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
        (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1 ∧
    ordTetMap f hf.mono (coveredOrdTet hf d₀ t) = t.1.2 := by
  grind [coveredOrdTet]

/-- The four actual two-faces of a weak three-simplex. -/
def ordTetFace0 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩
def ordTetFace1 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩
def ordTetFace2 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩
def ordTetFace3 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩

/-- The canonical covering comparison is a chain map also in degree three. -/
theorem coverHom_uOrdBoundary3 (c : UOrdTet Q (f d₀) →₀ ℤ) :
    chain2 (coverHom (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl)
      (uOrdBoundary3 c) =
    ordBoundary3 (Finsupp.mapDomain (coveredOrdTet hf d₀) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [map_add, Finsupp.mapDomain_add, hc, hd]
  | single t n =>
    change Finsupp.mapDomain
      (coverF (isCovering_orderCxMap hf)   rfl)
      _ = _
    simp  [uOrdBoundary3, Finsupp.mapDomain_smul,
      (by
        have hsub x y :
            Finsupp.mapDomain _ _ =
              _ :=
          (Finsupp.lmapDomain ℤ ℤ (coverF (isCovering_orderCxMap hf)  (x₀ := f d₀) rfl)).map_sub x y
        simp  [uOrdTetBoundary, hsub, Finsupp.mapDomain_add, (by
          apply coverF_eq_of_base_and_image _
          · change _ =
              ordTetFace0 t.1.2
            rw [← (coveredOrdTet_spec hf d₀ t).2]
            rfl
          · exact (coverV_extend _   rfl
               (eb := ordPos t.1.2.2.1) t.2
              (x := ordPos (coveredOrdTet hf d₀ t).2.1)
              ((coveredOrdTet_spec hf d₀ t).1) (by
                rw [← (coveredOrdTet_spec hf d₀ t).2]
                rfl)).symm : coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl (uOrdTetFace0 t) =
            ordTetFace0 (coveredOrdTet hf d₀ t)), (by
              apply coverF_eq_of_base_and_image _
              · change _ =
                  ordTetFace1 t.1.2
                rw [← (coveredOrdTet_spec hf d₀ t).2]
                rfl
              · exact (coveredOrdTet_spec hf d₀ t).1 : coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl (uOrdTetFace1 t) =
            ordTetFace1 (coveredOrdTet hf d₀ t)),
          (by
            apply coverF_eq_of_base_and_image _
            · change _ =
                ordTetFace2 t.1.2
              rw [← (coveredOrdTet_spec hf d₀ t).2]
              rfl
            · exact (coveredOrdTet_spec hf d₀ t).1 : coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl (uOrdTetFace2 t) =
            ordTetFace2 (coveredOrdTet hf d₀ t)), (by
            apply coverF_eq_of_base_and_image _
            · change _ =
                ordTetFace3 t.1.2
              rw [← (coveredOrdTet_spec hf d₀ t).2]
              rfl
            · exact (coveredOrdTet_spec hf d₀ t).1 : coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl (uOrdTetFace3 t) =
            ordTetFace3 (coveredOrdTet hf d₀ t))]
        rfl : Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl)
      (uOrdTetBoundary t) = ordTetBoundary (coveredOrdTet hf d₀ t)), ordBoundary3]

include hf in
/-- Actual full-nerve degree-two exactness transports to the path-class universal cover
 through the constructed covering comparison. -/
theorem exists_uOrdBoundary3_of_cover_exact (hconn : IsConnected (orderCx P))
    (hsc : SimplyConnected (orderCx P))
    (hfill : ∀ z : OrdTri P →₀ ℤ, bdry2 (orderCx P) z = 0 →
      ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = z)
    (z : UF (orderCx Q) (f d₀) →₀ ℤ)
    (hz : bdry2 (uCover (orderCx Q) (f d₀)) z = 0) :
    ∃ y : UOrdTet Q (f d₀) →₀ ℤ, uOrdBoundary3 y = z := by
  let p := coverHom (isCovering_orderCxMap hf)  (x₀ := f d₀) rfl
  obtain ⟨w, hw⟩ := hfill _ (by
    rw [bdry2_chain2, hz, map_zero] : bdry2 _ (chain2 p z) = 0)
  obtain ⟨y, hy⟩ := Finsupp.mapDomain_surjective (by
    intro t
    obtain ⟨v, hv⟩ := coverV_surjective (d₀ := d₀) (isCovering_orderCxMap hf) hconn t.1.1
    let s : UOrdTet Q (f d₀) := ⟨(v, ordTetMap f hf.mono t), (by
      rw [← onV_coverV (isCovering_orderCxMap hf)   rfl v, hv]
      rfl)⟩
    refine ⟨s, ?_⟩
    obtain ⟨w, -, hw⟩ := hf.existsUnique_tetLift (ordTetMap f hf.mono t) t.1.1 rfl
    exact (hw _ ⟨(coveredOrdTet_spec hf d₀ s).1.trans hv,
        (coveredOrdTet_spec hf d₀ s).2⟩).trans (hw t ⟨rfl, rfl⟩).symm) w
  refine ⟨y, ?_⟩
  apply Finsupp.mapDomain_injective
    (coverF_injective  (isCovering_orderCxMap hf) hsc)
  change chain2 p _ = chain2 p z
  grind [coverHom_uOrdBoundary3]

end
end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# Adjoining cone points over prescribed subsets of a poset

The poset model of a presentation complex is obtained from the mapping cylinder of the
attaching circles by coning off each circle.  This file provides that last step in general
form: given a preorder `P`, an index type `T` of new points and, for every `t : T`, a set
`S t ⊆ P` of elements it is to dominate, the preorder

    `ConeAdj P T S = P ⊕ T`

puts `t` above the *down-closure* of `S t` and adds no other relation.  Taking the down-closure
is what makes transitivity automatic; on a down-closed `S t` — the only case used — it changes
nothing.

Also provided:

* `FiniteChains.Comb.OrdCocycle.comap` — a cocycle pulls back along a monotone map;
* `FiniteChains.Comb.OrdCocycle.coneAdj` — a cocycle on `P` extends to `ConeAdj P T S` as soon
  as for every cone point `t` a *trivialisation* `h t : P → G` of the cocycle on the elements
  under `t` is given; this is the exact point at which a relator of the presentation has to die
  in the receiving group;
* `FiniteChains.Comb.htpy_nil_of_pathIn_le` — the cone lemma in the form used later: a loop all
  of whose edges lie under a fixed element is null-homotopic.
-/

/-! ### The poset with adjoined cone points -/

variable {P : Type u} [Preorder P] {T : Type u}

/-- The preorder `P` with a new point above the down-closure of `S t` for every `t : T`. -/
def ConeAdj (_S : T → P → Prop) : Type u := P ⊕ T

namespace ConeAdj

variable {S : T → P → Prop}

/-- The inclusion of the original poset. -/
def inc (p : P) : ConeAdj S := Sum.inl p

/-- The cone point attached to `t`. -/
def apex (t : T) : ConeAdj S := Sum.inr t

/-- The order of `ConeAdj`: the old order on `P`, a new point above everything below some
element of `S t`, and no relation between two distinct new points. -/
protected def le (S : T → P → Prop) : ConeAdj S → ConeAdj S → Prop
  | Sum.inl p, Sum.inl q => p ≤ q
  | Sum.inl p, Sum.inr t => ∃ r, S t r ∧ p ≤ r
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr t, Sum.inr t' => t = t'

instance : Preorder (ConeAdj S) where
  le := ConeAdj.le S
  le_refl p := by
    cases p <;> simp [ConeAdj.le]
  le_trans p q r hpq hqr := by
    cases p with
    | inl x =>
        cases q with
        | inl y =>
            cases r <;> grind [ConeAdj.le]
        | inr t =>
            cases r <;> simp_all [ConeAdj.le]
    | inr t =>
        cases q <;> simp_all [ConeAdj.le]

@[simp] theorem inc_le_inc {p q : P} : (inc p : ConeAdj S) ≤ inc q ↔ p ≤ q := Iff.rfl

@[simp] theorem inc_le_apex {p : P} {t : T} :
    (inc p : ConeAdj S) ≤ apex t ↔ ∃ r, S t r ∧ p ≤ r := Iff.rfl

@[simp] theorem not_apex_le_inc {p : P} {t : T} : ¬ (apex t : ConeAdj S) ≤ inc p := id

theorem inc_monotone : Monotone (inc : P → ConeAdj S) := fun _ _ h => h

/-- The defining relation: an element of `S t` lies under the cone point `t`. -/
theorem inc_le_apex_of_mem {p : P} {t : T} (h : S t p) : (inc p : ConeAdj S) ≤ apex t :=
  by aesop

omit [Preorder P] in
theorem inc_injective : Function.Injective (inc : P → ConeAdj S) := fun _ _ h => Sum.inl_injective h

end ConeAdj

/-! ### Extending a cocycle over the cone points -/

variable {G : Type v} [Group G] {S : T → P → Prop}

/-- The extension of a cocycle over the adjoined cone points, given a trivialisation `h t` of
the cocycle under each cone point. -/
def OrdCocycle.coneAdjVal (c : OrdCocycle P G) (h : T → P → G) :
    ConeAdj S → ConeAdj S → G
  | Sum.inl p, Sum.inl q => c.val p q
  | Sum.inl p, Sum.inr t => h t p
  | Sum.inr _, Sum.inl _ => 1
  | Sum.inr _, Sum.inr _ => 1

/-- **Extension of a cocycle over the cone points.**  The hypothesis is that `h t` trivialises
the cocycle on the elements lying under the cone point `t`. -/
def OrdCocycle.coneAdj (c : OrdCocycle P G) (h : T → P → G)
    (hh : ∀ (t : T) {p q : P}, p ≤ q → (ConeAdj.inc q : ConeAdj S) ≤ ConeAdj.apex t →
      c.val p q * h t q = h t p) :
    OrdCocycle (ConeAdj S) G where
  val := c.coneAdjVal h
  comp := by
    rintro (p | t) (q | t') (r | t'') hpq hqr
    · exact c.comp hpq hqr
    · exact hh t'' hpq hqr
    · exact absurd hqr (fun x => x)
    · cases hqr
      aesop
    · exact absurd hpq (fun x => x)
    · exact absurd hpq (fun x => x)
    all_goals simp [coneAdjVal]

@[simp] theorem OrdCocycle.coneAdj_val_inc (c : OrdCocycle P G) (h : T → P → G) (hh) (p q : P) :
    (c.coneAdj (S := S) h hh).val (ConeAdj.inc p) (ConeAdj.inc q) = c.val p q := rfl

@[simp] theorem OrdCocycle.coneAdj_val_apex (c : OrdCocycle P G) (h : T → P → G) (hh)
    (p : P) (t : T) :
    (c.coneAdj (S := S) h hh).val (ConeAdj.inc p) (ConeAdj.apex t) = h t p := rfl

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
variable (P : Type u) [PartialOrder P]

/-- The project's actual weak edges are precisely Mathlib poset-nerve one-simplices. -/
def ordEdgeNerveEquiv : OrdEdge P ≃ ComposableArrows P 1 where
  toFun e := ComposableArrows.mk₁ (homOfLE e.2)
  invFun s := ⟨(s.obj 0, s.obj 1), s.monotone (by decide : (0 : Fin 2) ≤ 1)⟩
  left_inv e := Subtype.ext rfl
  right_inv s := by
    apply CategoryTheory.Functor.ext (fun i => by aesop)

/-- The project's actual weak triangles are precisely Mathlib poset-nerve two-simplices. -/
def ordTriNerveEquiv : OrdTri P ≃ ComposableArrows P 2 where
  toFun t := ComposableArrows.mk₂ (homOfLE t.2.1) (homOfLE t.2.2)
  invFun s := ⟨(s.obj 0, s.obj 1, s.obj 2),
    s.monotone (by decide : (0 : Fin 3) ≤ 1),
    s.monotone (by decide : (1 : Fin 3) ≤ 2)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := ComposableArrows.ext₂ rfl rfl rfl
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The project's actual weak tetrahedra are precisely Mathlib poset-nerve three-simplices. -/
def ordTetNerveEquiv : OrdTet P ≃ ComposableArrows P 3 where
  toFun t := ComposableArrows.mk₃ (homOfLE t.2.1) (homOfLE t.2.2.1) (homOfLE t.2.2.2)
  invFun s := ⟨(s.obj 0, s.obj 1, s.obj 2, s.obj 3),
    s.monotone (by decide : (0 : Fin 4) ≤ 1),
    s.monotone (by decide : (1 : Fin 4) ≤ 2),
    s.monotone (by decide : (2 : Fin 4) ≤ 3)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)

/-- The actual alternating tetrahedron boundary is Mathlib's four nerve faces. -/
theorem ordTetBoundary_nerve_faces (t : OrdTet P) :
    Finsupp.mapDomain (ordTriNerveEquiv P) (ordTetBoundary t) =
      Finsupp.single ((nerve P).δ (0 : Fin 4) (ordTetNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ (1 : Fin 4) (ordTetNerveEquiv P t)) 1 +
      Finsupp.single ((nerve P).δ (2 : Fin 4) (ordTetNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ (3 : Fin 4) (ordTetNerveEquiv P t)) 1 := by
  change (Finsupp.lmapDomain ℤ ℤ _) _ = _
  simp only [ordTetBoundary, map_sub, map_add, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  have h0 : ordTriNerveEquiv P
      ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ =
      (nerve P).δ (0 : Fin 4) (ordTetNerveEquiv P t) := by
    rfl
  have h1 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ =
      (nerve P).δ (1 : Fin 4) (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  have h2 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ =
      (nerve P).δ 2 (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  have h3 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ =
      (nerve P).δ 3 (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  simp_all

/-- The actual two-cell boundary agrees with Mathlib's alternating nerve faces. -/
theorem ordTriangleBoundary_nerve_faces (t : OrdTri P) :
    Finsupp.mapDomain (ordEdgeNerveEquiv P)
      (bdry2 (orderCx P) (Finsupp.single t 1)) =
      Finsupp.single ((nerve P).δ (0 : Fin 3) (ordTriNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ (1 : Fin 3) (ordTriNerveEquiv P t)) 1 +
      Finsupp.single ((nerve P).δ (2 : Fin 3) (ordTriNerveEquiv P t)) 1 := by
  have h0 : ordEdgeNerveEquiv P ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ =
      (nerve P).δ (0 : Fin 3) (ordTriNerveEquiv P t) := by
    rfl
  change (Finsupp.lmapDomain ℤ ℤ _)
    _ = _
  rw [(by
    simp [bdry2, orderCx, pathChain]
    abel : bdry2 (orderCx P) (Finsupp.single t 1) =
      Finsupp.single ⟨(t.1.1, t.1.2.1), t.2.1⟩ 1 +
      Finsupp.single ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ 1 -
      Finsupp.single (⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ : OrdEdge P) 1), map_sub, map_add]
  simp  [h0, (by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl) : ordEdgeNerveEquiv P ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ =
      (nerve P).δ 1 (ordTriNerveEquiv P t)), (by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl) : ordEdgeNerveEquiv P ⟨(t.1.1, t.1.2.1), t.2.1⟩ =
      (nerve P).δ 2 (ordTriNerveEquiv P t))]
  abel

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
variable (P : Type) [PartialOrder P]

/-- Mathlib's free integral module simplicial object of the actual poset nerve. -/
def mathlibOrderNerveModule : SimplicialObject (ModuleCat ℤ) :=
  nerve P ⋙ ModuleCat.free ℤ

/-- Actual finite two-chains satisfy the Mathlib/cellular boundary comparison. -/
theorem mathlibOrderNerve_d2 (c : OrdTri P →₀ ℤ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) =
        Finsupp.mapDomain (ordEdgeNerveEquiv P) (bdry2 (orderCx P) c) := by
  change ((AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 1).hom.comp
      (Finsupp.lmapDomain ℤ ℤ _)) c =
    ((Finsupp.lmapDomain ℤ ℤ _).comp _) c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd]
  | single t n =>
    have hn : Finsupp.single t n = n • Finsupp.single t 1 := by simp
    rw [hn, map_smul, map_smul]
    congr 1
    change (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain _ _) = _
    rw [Finsupp.mapDomain_single]
    exact (by
      rw [ordTriangleBoundary_nerve_faces]
      simp [mathlibOrderNerveModule,
        Fin.sum_univ_succ, ModuleCat.free]
      abel : (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.single (ordTriNerveEquiv P t) 1) =
        Finsupp.mapDomain (ordEdgeNerveEquiv P)
          (bdry2 (orderCx P) (Finsupp.single t 1)))

/-- Actual finite three-chains satisfy the Mathlib/order-nerve boundary comparison. -/
theorem mathlibOrderNerve_d3 (c : OrdTet P →₀ ℤ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 2).hom
      (Finsupp.mapDomain (ordTetNerveEquiv P) c) =
        Finsupp.mapDomain (ordTriNerveEquiv P) (ordBoundary3 c) := by
  change ((AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 2).hom.comp
      (Finsupp.lmapDomain ℤ ℤ _)) c =
    ((Finsupp.lmapDomain ℤ ℤ _).comp ordBoundary3) c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd]
  | single t n =>
    have hn : Finsupp.single t n = n • Finsupp.single t 1 := by simp
    rw [hn, map_smul, map_smul]
    congr 1
    change _ = Finsupp.mapDomain (ordTriNerveEquiv P)
      (ordBoundary3 _)
    rw [ordBoundary3, Finsupp.linearCombination_single, one_smul]
    change (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 2).hom
      (Finsupp.mapDomain _ _) = _
    rw [Finsupp.mapDomain_single]
    rw [ordTetBoundary_nerve_faces]
    simp [mathlibOrderNerveModule,
      Fin.sum_univ_succ, ModuleCat.free]
    abel

end FiniteChains.Comb
namespace FiniteChains.Comb
open FreeAbelianGroup
/-! Recover actual cellular two- and three-chains from homogeneous increasing nerve chains. -/

variable {P : Type u} [PartialOrder P]

def decodeOrdEdgeList : List P → OrdEdge P →₀ ℤ
  | [a, b] => by
    classical
    exact if h : a ≤ b then Finsupp.single ⟨(a, b), h⟩ 1 else 0
  | _ => 0

def decodeOrdNerve1 : Nerve.Ch P →+ (OrdEdge P →₀ ℤ) := lift decodeOrdEdgeList

@[simp] theorem decodeOrdNerve1_of (l : List P) :
    decodeOrdNerve1 (of l) = decodeOrdEdgeList l := lift_apply_of _ _

theorem decodeOrdNerve1_encode (c : OrdEdge P →₀ ℤ) :
    decodeOrdNerve1 (ordNerveChain1 c) = c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n => simp [ordNerveChain1, decodeOrdEdgeList, e.2]

theorem ordNerveChain1_injective : Function.Injective (ordNerveChain1 (P := P)) := by
  intro c d h
  simpa  [decodeOrdNerve1_encode] using congrArg decodeOrdNerve1 h

def decodeOrdTriList : List P → OrdTri P →₀ ℤ
  | [a, b, c] => by
    classical
    exact if h : a ≤ b ∧ b ≤ c then Finsupp.single ⟨(a, b, c), h⟩ 1 else 0
  | _ => 0

def decodeOrdTetList : List P → OrdTet P →₀ ℤ
  | [a, b, c, d] => by
    classical
    exact if h : a ≤ b ∧ b ≤ c ∧ c ≤ d then Finsupp.single ⟨(a, b, c, d), h⟩ 1 else 0
  | _ => 0

def decodeOrdNerve2 : Nerve.Ch P →+ (OrdTri P →₀ ℤ) := lift decodeOrdTriList
def decodeOrdNerve3 : Nerve.Ch P →+ (OrdTet P →₀ ℤ) := lift decodeOrdTetList

@[simp] theorem decodeOrdNerve2_of (l : List P) :
    decodeOrdNerve2 (of l) = decodeOrdTriList l := lift_apply_of _ _
@[simp] theorem decodeOrdNerve3_of (l : List P) :
    decodeOrdNerve3 (of l) = decodeOrdTetList l := lift_apply_of _ _

/-- Cellular coordinates are recovered exactly, including every integer coefficient. -/
theorem decodeOrdNerve2_encode (c : OrdTri P →₀ ℤ) :
    decodeOrdNerve2 (ordNerveChain2 c) = c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    simp [ordNerveChain2, decodeOrdTriList, t.2.1, t.2.2]

/-- On an increasing basis list, decoding followed by encoding retains its degree-two part. -/
theorem ordNerveChain2_decode_of {l : List P} (hl : List.IsChain (· ≤ ·) l) :
    ordNerveChain2 (decodeOrdTriList l) = Nerve.lengthProjection 3 (of l) := by
  classical
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons c l =>
        cases l <;> simp_all [decodeOrdTriList, ordNerveChain2]

/-- Every increasing homogeneous degree-two nerve chain is an actual cellular two-chain. -/
theorem ordNerveChain2_decode {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain2 (decodeOrdNerve2 c) = Nerve.lengthProjection 3 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    grind [decodeOrdNerve2_of, ordNerveChain2_decode_of]
  | zero => simp
  | add x y _ _ hx hy => simp_all
  | neg x _ hx => grind

theorem ordNerveChain3_decode_of {l : List P} (hl : List.IsChain (· ≤ ·) l) :
    ordNerveChain3 (decodeOrdTetList l) = Nerve.lengthProjection 4 (of l) := by
  classical
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons c l =>
        cases l with
        | nil => rfl
        | cons d l =>
          cases l <;> simp_all [decodeOrdTetList, ordNerveChain3]

theorem ordNerveChain3_decode {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain3 (decodeOrdNerve3 c) = Nerve.lengthProjection 4 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    grind [decodeOrdNerve3_of, ordNerveChain3_decode_of]
  | zero => simp
  | add x y _ _ hx hy => simp_all
  | neg x _ hx => grind

theorem ordNerveChain2_injective : Function.Injective (ordNerveChain2 (P := P)) := by
  intro c d h
  simpa  [decodeOrdNerve2_encode] using congrArg decodeOrdNerve2 h

/-- Zero nerve boundary is equivalent to the actual zero cellular boundary. -/
theorem ordNerveChain2_cycle_iff (c : OrdTri P →₀ ℤ) :
    Nerve.bdry (ordNerveChain2 c) = 0 ↔ bdry2 (orderCx P) c = 0 := by
  rw [← ordNerveChain1_bdry2]
  exact ⟨fun h => ordNerveChain1_injective (h.trans (map_zero _).symm),
    fun h => by simp_all⟩

theorem ordNerveChain2_lengthProjection (c : OrdTri P →₀ ℤ) :
    Nerve.lengthProjection 3 (ordNerveChain2 c) = ordNerveChain2 c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n => simp [ordNerveChain2]

theorem ordNerveChain2_mem_inc (c : OrdTri P →₀ ℤ) :
    ordNerveChain2 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => aesop
  | single t n =>
    simp  [ordNerveChain2]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    grind

/-- Triangles lying in a subposet, with all three vertices required to lie in it. -/
def ordTriOn (A : P → Prop) : Set (OrdTri P) :=
  {t | A t.1.1 ∧ A t.1.2.1 ∧ A t.1.2.2}

theorem decodeOrdTriList_supported {A : P → Prop} {l : List P}
    (hl : List.IsChain (· ≤ ·) l) (hA : ∀ x ∈ l, A x) :
    decodeOrdTriList l ∈ Finsupp.supported ℤ ℤ (ordTriOn A) := by
  classical
  cases l with
  | nil => simp [decodeOrdTriList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdTriList]
    | cons b l =>
      cases l with
      | nil => simp [decodeOrdTriList]
      | cons c l =>
        cases l with
        | nil =>
          simp  [decodeOrdTriList, dif_pos (by grind : a ≤ b ∧ b ≤ c)]
          exact Finsupp.single_mem_supported ℤ 1
            ⟨hA a (by simp), hA b (by simp), hA c (by simp)⟩
        | cons d l => simp [decodeOrdTriList]

theorem decodeOrdNerve2_supported {A : P → Prop} {c : Nerve.Ch P}
    (hc : c ∈ Nerve.IncOn A) :
    decodeOrdNerve2 c ∈ Finsupp.supported ℤ ℤ (ordTriOn A) := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [decodeOrdNerve2_of]
    exact decodeOrdTriList_supported hl.1 hl.2
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Naturality of actual cellular order chains in the full nerve. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

theorem ordNerveChain2_chain2 (f : P → Q) (hf : Monotone f) (c : OrdTri P →₀ ℤ) :
    ordNerveChain2 (chain2 (orderCxMap f hf) c) = Nerve.cmap f (ordNerveChain2 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [ordNerveChain2]
  | single t n =>
      simp [ordNerveChain2, orderCxMap]

/-- The full cellular three-boundary is natural under actual monotone maps. -/
theorem chain2_ordBoundary3 (f : P → Q) (hf : Monotone f) (c : OrdTet P →₀ ℤ) :
    chain2 (orderCxMap f hf) (ordBoundary3 c) =
      ordBoundary3 (Finsupp.mapDomain (ordTetMap f hf) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, Finsupp.mapDomain_add, map_add]
  | single t n =>
      rw [ordBoundary3, Finsupp.linearCombination_single, map_smul,
        Finsupp.mapDomain_single, ordBoundary3, Finsupp.linearCombination_single]
      congr 1
      have hsub x y :
          Finsupp.mapDomain _ _ =
            _ :=
        (Finsupp.lmapDomain ℤ ℤ (orderCxMap f hf).onF).map_sub x y
      simp  [ordTetBoundary, hsub, Finsupp.mapDomain_add]
      rfl

end FiniteChains.Comb
