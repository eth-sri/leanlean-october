module

public import RequestProject.Cocycles
public import RequestProject.UniversalChains

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u
open scoped Classical

namespace FiniteChains.Comb

section
variable {P : Type u} [PartialOrder P]

/-! Integral cellular normalization of weak order chains, without finite cell assumptions. -/

def normalizeOrdEdge (e : OrdEdge P) : StrictOrdEdge P →₀ ℤ := if h : e.1.1 = e.1.2 then 0 else
    Finsupp.single ⟨e.1, lt_of_le_of_ne e.2 h⟩ 1

def normalizeOrdChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdEdge P →₀ ℤ) :=
  Finsupp.linearCombination ℤ normalizeOrdEdge

def normalizeOrdTriangle (t : OrdTri P) : StrictOrdTri P →₀ ℤ := if h : t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2 then
    Finsupp.single ⟨t.1, h⟩ 1 else 0

def normalizeOrdChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ normalizeOrdTriangle

@[simp] theorem normalizeOrdChain1_single (e : OrdEdge P) n :
    normalizeOrdChain1 (Finsupp.single e n) = n • normalizeOrdEdge e := by
  simp [normalizeOrdChain1]

@[simp] theorem normalizeOrdChain2_single (t : OrdTri P) n :
    normalizeOrdChain2 (Finsupp.single t n) = n • normalizeOrdTriangle t := by
  simp [normalizeOrdChain2]

theorem normalizeOrdChain1_pathChain (p : List ((orderCx P).E × Bool)) :
    normalizeOrdChain1 (pathChain p) = pathChain (normalizeOrdPath p) := by
  induction p with
  | nil => simp [normalizeOrdPath]
  | cons e p ih =>
    rw [pathChain_cons, map_add, ih]
    erw [pathChain_append]
    congr 1
    rcases e with ⟨e, b⟩
    cases b <;> by_cases h : e.1.1 = e.1.2 <;>
      simp [normalizeOrdGerm, normalizeOrdEdge, h, pathChain, map_neg]

theorem bdry1_normalizeOrdEdge e :
    bdry1 (strictOrderCx P) (normalizeOrdEdge e) =
      Finsupp.single e.1.2 1 - Finsupp.single e.1.1 1 := by
  by_cases h : e.1.1 = e.1.2
  · simp_all [normalizeOrdEdge]
  · simp_all [normalizeOrdEdge, strictOrderCx, bdry1]

/-- Normalization commutes with the first cellular boundary. -/
theorem bdry1_normalizeOrdChain1 c :
    bdry1 (strictOrderCx P) (normalizeOrdChain1 c) = bdry1 (orderCx P) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    rw [normalizeOrdChain1_single, map_smul, bdry1_normalizeOrdEdge, bdry1_single]
    rfl

/-- Degenerate triangles normalize to zero; genuine triangles retain their boundary. -/
theorem bdry2_normalizeOrdTriangle t :
    bdry2 (strictOrderCx P) (normalizeOrdTriangle t) =
      pathChain (normalizeOrdPath ((orderCx P).att t)) := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  by_cases heab : a = b
  · subst b
    by_cases hac : a = c <;> simp [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx,
      pathChain, bdry2, Finsupp.linearCombination_apply, strictOrderCx, hac]
  · by_cases hebc : b = c
    · simp_all [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx, pathChain, bdry2, Finsupp.linearCombination_apply, strictOrderCx, heab]
    · have hab' := lt_of_le_of_ne hab heab
      have hbc' := lt_of_le_of_ne hbc hebc
      simp [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx,
        pathChain, bdry2, Finsupp.linearCombination_apply, strictOrderCx, bdry2, hab', hbc', hab'.ne, hbc'.ne, (hab'.trans hbc').ne]

/-- Normalization commutes with the second cellular boundary. -/
theorem bdry2_normalizeOrdChain2 c :
    bdry2 (strictOrderCx P) (normalizeOrdChain2 c) =
      normalizeOrdChain1 (bdry2 (orderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    rw [normalizeOrdChain2_single, map_smul, bdry2_normalizeOrdTriangle,
      bdry2_single, map_smul, normalizeOrdChain1_pathChain]

/-- Normalization is a retraction of the inclusion on one-chains. -/
theorem normalizeOrdChain1_inclusion c :
    normalizeOrdChain1 (Finsupp.mapDomain (strictOrderIncl P).onE c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [Finsupp.mapDomain_add, map_add]
  | single e n =>
    simp_all [normalizeOrdEdge, strictOrderIncl, e.2.ne]

/-- Normalization is a retraction of the inclusion on two-chains. -/
theorem normalizeOrdChain2_inclusion c :
    normalizeOrdChain2 (Finsupp.mapDomain (strictOrderIncl P).onF c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [Finsupp.mapDomain_add, map_add]
  | single t n =>
    simp [normalizeOrdTriangle, strictOrderIncl, t.2.1, t.2.2]

/-- Every weak cellular two-cycle has a normalized strict cellular two-cycle. -/
theorem normalizeOrdChain2_cycle c
    (hc : bdry2 (orderCx P) c = 0) :
    bdry2 (strictOrderCx P) (normalizeOrdChain2 c) = 0 := by
  simp_all [bdry2_normalizeOrdChain2]

/-! Explicit degree-two normalization homotopy in the full weak order nerve. -/

def OrdTet P [PartialOrder P] :=
  {t : P × P × P × P // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2}

def ordTetBoundary (t : OrdTet P) : OrdTri P →₀ ℤ :=
  Finsupp.single ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ 1 +
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ 1

def ordBoundary3 : (OrdTet P →₀ ℤ) →ₗ[ℤ] (OrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ ordTetBoundary

/-- The alternating three-simplex boundary is a genuine cellular two-cycle. -/
theorem bdry2_ordTetBoundary t :
    bdry2 (orderCx P) (ordTetBoundary t) = 0 := by
  simp only [ordTetBoundary, map_sub, map_add, bdry2_single (X := orderCx P), one_smul]
  simp [orderCx, pathChain]
  all_goals abel

theorem bdry2_ordBoundary3 c :
    bdry2 (orderCx P) (ordBoundary3 c) = 0 := by
  induction c using Finsupp.induction_linear <;> simp_all [ordBoundary3, bdry2_ordTetBoundary]

def ordNormalizationHomotopy1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ]
    (OrdTri P →₀ ℤ) := Finsupp.linearCombination ℤ (fun e =>
    if e.1.1 = e.1.2 then
      Finsupp.single ⟨(e.1.1, e.1.1, e.1.1), le_rfl, le_rfl⟩ 1 else 0)

def ordNormalizationTriangleHomotopy (t : OrdTri P) : OrdTet P →₀ ℤ := if h : t.1.1 = t.1.2.1 then
    Finsupp.single ⟨(t.1.1, t.1.1, t.1.1, t.1.2.2), le_rfl, le_rfl,
      h ▸ t.2.2⟩ 1 else if h' : t.1.2.1 = t.1.2.2 then
    -Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.1, t.1.2.1), t.2.1, le_rfl, le_rfl⟩ 1
    else 0

def ordNormalizationHomotopy2 : (OrdTri P →₀ ℤ) →ₗ[ℤ]
    (OrdTet P →₀ ℤ) :=
  Finsupp.linearCombination ℤ ordNormalizationTriangleHomotopy

/-- The discrepancy on a triangle is an explicit three-boundary plus the homotopy of
its edge boundary. This includes triangles with coinciding vertices. -/
theorem ordNormalization_triangle_identity t :
    Finsupp.single t 1 -
      (Finsupp.mapDomain (strictOrderIncl P).onF (normalizeOrdTriangle t) : OrdTri P →₀ ℤ) =
    ordNormalizationHomotopy1 (pathChain ((orderCx P).att t)) +
      ordBoundary3 (ordNormalizationTriangleHomotopy t) := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  by_cases heab : a = b
  · simp_all [normalizeOrdTriangle, ordNormalizationHomotopy1, pathChain, orderCx, ordNormalizationTriangleHomotopy, ordBoundary3, ordTetBoundary]
  · by_cases hebc : b = c
    · simp_all [normalizeOrdTriangle, ordNormalizationHomotopy1, pathChain, orderCx, ordNormalizationTriangleHomotopy, ordBoundary3, ordTetBoundary, heab]
    · have hab' := lt_of_le_of_ne hab heab
      have hbc' := lt_of_le_of_ne hbc hebc
      simp [normalizeOrdTriangle, strictOrderIncl, ordNormalizationHomotopy1,
        pathChain, orderCx, ordNormalizationTriangleHomotopy, ordBoundary3,
        hab', hbc', heab, hebc, (hab'.trans hbc').ne]

/-- The inclusion on strict two-chains, as an integer-linear map. -/
def ordStrictInclusion2 : (StrictOrdTri P →₀ ℤ) →ₗ[ℤ]
    (OrdTri P →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ (strictOrderIncl P).onF

/-- The explicit normalization homotopy on arbitrary finitely supported two-chains. -/
theorem ordNormalization_chain_identity c :
    c - ordStrictInclusion2 (normalizeOrdChain2 c) =
    ordNormalizationHomotopy1 (bdry2 (orderCx P) c) +
      ordBoundary3 (ordNormalizationHomotopy2 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add]
    rw [add_sub_add_comm, hc, hd]
    abel
  | single t n =>
    rw [bdry2_single]
    have h := congrArg (fun x : OrdTri P →₀ ℤ => n • x)
      (ordNormalization_triangle_identity t)
    simpa [ordStrictInclusion2, ordNormalizationHomotopy2, smul_sub,
      smul_add, Finsupp.smul_single] using h

/-- A cellular two-cycle differs from its normalized image by an explicit three-boundary
in the full order nerve. No identification of the truncated second homotopy groups is used. -/
theorem ordNormalization_cycle_boundary (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    c - ordStrictInclusion2 (normalizeOrdChain2 c) =
      ordBoundary3 (ordNormalizationHomotopy2 c) := by
  simp_all [ordNormalization_chain_identity]

/-! The actual cellular boundary maps in degrees two and three agree with the full nerve. -/

def ordNerveChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ fun e => FreeAbelianGroup.of [e.1.1, e.1.2]

def ordNerveChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ fun t => FreeAbelianGroup.of [t.1.1, t.1.2.1, t.1.2.2]

def ordNerveChain3 : (OrdTet P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ fun t =>
    FreeAbelianGroup.of [t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2]

/-- A triangle's attaching edge chain is its alternating simplicial boundary. -/
theorem ordNerveChain1_bdry2 c :
    ordNerveChain1 (bdry2 (orderCx P) c) = Nerve.bdry (ordNerveChain2 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single t n =>
    rw [bdry2_single]
    simp [ordNerveChain1, ordNerveChain2, pathChain, orderCx, Nerve.bdryOn,
      Nerve.consMap_of, smul_add, smul_sub]
    abel

/-- The cellular three-boundary is exactly the full nerve three-boundary. -/
theorem ordNerveChain2_ordBoundary3 (c : OrdTet P →₀ ℤ) :
    ordNerveChain2 (ordBoundary3 c) = Nerve.bdry (ordNerveChain3 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    simp [ordNerveChain2, ordNerveChain3, ordBoundary3, ordTetBoundary,
      Nerve.bdryOn, Nerve.consMap_of, smul_add, smul_sub]
    abel

/-- The normalized image of every weak two-cycle represents the same full-nerve class. -/
theorem ordNerve_normalization_cycle c
    (hc : bdry2 (orderCx P) c = 0) :
    ordNerveChain2 c - ordNerveChain2 (ordStrictInclusion2 (normalizeOrdChain2 c)) =
      Nerve.bdry (ordNerveChain3 (ordNormalizationHomotopy2 c)) := by
  rw [← map_sub, ordNormalization_cycle_boundary c hc, ordNerveChain2_ordBoundary3]

end

section

open FreeAbelianGroup
variable {P : Type u} [PartialOrder P]

/-! Recover actual cellular two- and three-chains from homogeneous increasing nerve chains. -/

def decodeOrdEdgeList : List P → OrdEdge P →₀ ℤ
  | [a, b] => if h : a ≤ b then Finsupp.single ⟨(a, b), h⟩ 1 else 0
  | _ => 0

def decodeOrdNerve1 : Nerve.Ch P →+ (OrdEdge P →₀ ℤ) := lift decodeOrdEdgeList

@[simp] theorem decodeOrdNerve1_of (l : List P) :
    decodeOrdNerve1 (of l) = decodeOrdEdgeList l := lift_apply_of ..

theorem decodeOrdNerve1_encode (c : OrdEdge P →₀ ℤ) :
    decodeOrdNerve1 (ordNerveChain1 c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n => simp [ordNerveChain1, decodeOrdEdgeList, e.2]

theorem ordNerveChain1_injective : Function.Injective (ordNerveChain1 (P := P)) := by
  intro c d h
  simpa only [decodeOrdNerve1_encode] using congrArg decodeOrdNerve1 h

def decodeOrdTriList : List P → OrdTri P →₀ ℤ
  | [a, b, c] => if h : a ≤ b ∧ b ≤ c then Finsupp.single ⟨(a, b, c), h⟩ 1 else 0
  | _ => 0

def decodeOrdTetList : List P → OrdTet P →₀ ℤ
  | [a, b, c, d] => if h : a ≤ b ∧ b ≤ c ∧ c ≤ d then Finsupp.single ⟨(a, b, c, d), h⟩ 1 else 0
  | _ => 0

def decodeOrdNerve2 : Nerve.Ch P →+ (OrdTri P →₀ ℤ) := lift decodeOrdTriList

def decodeOrdNerve3 : Nerve.Ch P →+ (OrdTet P →₀ ℤ) := lift decodeOrdTetList

@[simp] theorem decodeOrdNerve2_of (l : List P) :
    decodeOrdNerve2 (of l) = decodeOrdTriList l := lift_apply_of ..

@[simp] theorem decodeOrdNerve3_of (l : List P) :
    decodeOrdNerve3 (of l) = decodeOrdTetList l := lift_apply_of ..

/-- Cellular coordinates are recovered exactly, including every integer coefficient. -/
theorem decodeOrdNerve2_encode (c : OrdTri P →₀ ℤ) :
    decodeOrdNerve2 (ordNerveChain2 c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    simp [ordNerveChain2, decodeOrdTriList, t.2.1, t.2.2]

/-- On an increasing basis list, decoding followed by encoding retains its degree-two part. -/
theorem ordNerveChain2_decode_of {l : List P} (hl : List.IsChain (· ≤ ·) l) :
    ordNerveChain2 (decodeOrdTriList l) = Nerve.lengthProjection 3 (of l) := by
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
          have h : a ≤ b ∧ b ≤ c := by simpa [List.isChain_cons] using hl
          simp [decodeOrdTriList, h, ordNerveChain2]
        | cons d l => simp [decodeOrdTriList]

/-- Every increasing homogeneous degree-two nerve chain is an actual cellular two-chain. -/
theorem ordNerveChain2_decode {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain2 (decodeOrdNerve2 c) = Nerve.lengthProjection 3 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [decodeOrdNerve2_of]
    exact ordNerveChain2_decode_of hl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | neg x _ hx => simp only [map_neg, hx]

theorem ordNerveChain3_decode_of {l : List P} (hl : List.IsChain (· ≤ ·) l) :
    ordNerveChain3 (decodeOrdTetList l) = Nerve.lengthProjection 4 (of l) := by
  cases l with
  | nil => simp [decodeOrdTetList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdTetList]
    | cons b l =>
      cases l with
      | nil => simp [decodeOrdTetList]
      | cons c l =>
        cases l with
        | nil => simp [decodeOrdTetList]
        | cons d l =>
          cases l with
          | nil =>
            have h : a ≤ b ∧ b ≤ c ∧ c ≤ d := by simpa [List.isChain_cons] using hl
            simp [decodeOrdTetList, h, ordNerveChain3]
          | cons e l => simp [decodeOrdTetList]

theorem ordNerveChain3_decode {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain3 (decodeOrdNerve3 c) = Nerve.lengthProjection 4 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [decodeOrdNerve3_of]
    exact ordNerveChain3_decode_of hl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | neg x _ hx => simp only [map_neg, hx]

theorem ordNerveChain2_injective : Function.Injective (ordNerveChain2 (P := P)) := by
  intro c d h
  simpa only [decodeOrdNerve2_encode] using congrArg decodeOrdNerve2 h

/-- Zero nerve boundary is equivalent to the actual zero cellular boundary. -/
theorem ordNerveChain2_cycle_iff c :
    Nerve.bdry (ordNerveChain2 c) = 0 ↔ bdry2 (orderCx P) c = 0 := by
  rw [← ordNerveChain1_bdry2]
  exact ⟨fun h => ordNerveChain1_injective (h.trans (map_zero _).symm),
    fun h => by simp_all⟩

theorem ordNerveChain2_lengthProjection (c : OrdTri P →₀ ℤ) :
    Nerve.lengthProjection 3 (ordNerveChain2 c) = ordNerveChain2 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n => simp [ordNerveChain2]

theorem ordNerveChain2_mem_inc c :
    ordNerveChain2 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simpa using AddSubgroup.add_mem _ hc hd
  | single t n =>
    simp only [ordNerveChain2, Finsupp.linearCombination_single]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    grind

/-- Triangles lying in a subposet, with all three vertices required to lie in it. -/
def ordTriOn (A : P → Prop) : Set (OrdTri P) :=
  {t | A t.1.1 ∧ A t.1.2.1 ∧ A t.1.2.2}

theorem decodeOrdTriList_supported {A : P → Prop} {l : List P}
    (hl : List.IsChain (· ≤ ·) l) (hA : ∀ x ∈ l, A x) :
    decodeOrdTriList l ∈ Finsupp.supported ℤ ℤ (ordTriOn A) := by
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
          have h : a ≤ b ∧ b ≤ c := by simpa [List.isChain_cons] using hl
          simp only [decodeOrdTriList, dif_pos h]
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
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | neg x _ hx => simpa only [map_neg] using Submodule.neg_mem _ hx

end

section
variable {P : Type u} [PartialOrder P]

/-! Degree-three normalization of the full weak order nerve. -/

def StrictOrdTet P [PartialOrder P] :=
  {t : P × P × P × P // t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2}

def strictOrdTetBoundary (t : StrictOrdTet P) : StrictOrdTri P →₀ ℤ :=
  Finsupp.single ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ 1 +
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ 1

def strictOrdBoundary3 : (StrictOrdTet P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdTri P →₀ ℤ) := Finsupp.linearCombination ℤ strictOrdTetBoundary

def normalizeOrdTetrahedron (t : OrdTet P) : StrictOrdTet P →₀ ℤ := if h : t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2.1 ∧ t.1.2.2.1 < t.1.2.2.2 then
    Finsupp.single ⟨t.1, h⟩ 1 else 0

def normalizeOrdChain3 : (OrdTet P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdTet P →₀ ℤ) := Finsupp.linearCombination ℤ normalizeOrdTetrahedron

/-- Repeated-vertex tetrahedra normalize compatibly with every boundary face. -/
theorem normalizeOrdTetBoundary (t : OrdTet P) :
    normalizeOrdChain2 (ordTetBoundary t) =
      strictOrdBoundary3 (normalizeOrdTetrahedron t) := by
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩ := t
  by_cases he1 : a = b
  · simp_all [ordTetBoundary, normalizeOrdChain2, normalizeOrdTriangle, normalizeOrdTetrahedron]
  · by_cases he2 : b = c
    · simp_all [ordTetBoundary, normalizeOrdChain2, normalizeOrdTriangle, normalizeOrdTetrahedron]
    · by_cases he3 : c = d
      · simp_all [ordTetBoundary, normalizeOrdChain2, normalizeOrdTriangle, normalizeOrdTetrahedron]
      · have hab' := lt_of_le_of_ne hab he1
        have hbc' := lt_of_le_of_ne hbc he2
        have hcd' := lt_of_le_of_ne hcd he3
        simp [ordTetBoundary, normalizeOrdChain2, normalizeOrdTriangle, normalizeOrdTetrahedron, strictOrdBoundary3, strictOrdTetBoundary, hab', hbc', hcd', hab'.trans, hbc'.trans]

/-- Normalization commutes with the full three-boundary on arbitrary finite chains. -/
theorem normalizeOrdChain2_ordBoundary3 (c : OrdTet P →₀ ℤ) :
    normalizeOrdChain2 (ordBoundary3 c) = strictOrdBoundary3 (normalizeOrdChain3 c) := by
  induction c using Finsupp.induction_linear <;> simp_all [ordBoundary3, normalizeOrdTetBoundary, normalizeOrdChain3]

/-- A full weak-nerve boundary normalizes to an actual strict three-boundary. -/
theorem normalized_boundary3 c
    (h : ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = c) :
    ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = normalizeOrdChain2 c := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨normalizeOrdChain3 y, (normalizeOrdChain2_ordBoundary3 y).symm⟩

end

section
variable (P : Type u) [PartialOrder P]

/-- The actual order-nerve three-boundary with codomain its genuine two-cycle module. -/
def ordBoundary3Cycles :=
  ordBoundary3.codRestrict (LinearMap.ker (bdry2 (orderCx P)))
    fun y => bdry2_ordBoundary3 y

/-- Second integral homology of the genuine order nerve, defined by its actual boundaries. -/
abbrev OrderNerveH2 :=
  (LinearMap.ker (bdry2 (orderCx P))) ⧸ LinearMap.range (ordBoundary3Cycles P)

/-- The actual homology class of an actual finite order-nerve two-cycle. -/
def orderNerveH2Class c
    (hc : bdry2 (orderCx P) c = 0) : OrderNerveH2 P :=
  Submodule.Quotient.mk ⟨c, hc⟩

/-- An actual order-nerve cycle class vanishes exactly when the cycle has an actual finite three-filling. -/
theorem orderNerveH2Class_eq_zero_iff c
    hc :
    orderNerveH2Class P c hc = 0 ↔ ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = c := by
  rw [orderNerveH2Class, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · aesop

end

section

open CategoryTheory

section
variable (P : Type u) [PartialOrder P]

/-- The project's actual weak edges are precisely Mathlib poset-nerve one-simplices. -/
def ordEdgeNerveEquiv : OrdEdge P ≃ ComposableArrows P 1 where
  toFun e := ComposableArrows.mk₁ (homOfLE e.2)
  invFun s := ⟨(s.obj 0, s.obj 1), s.monotone (by decide)⟩
  left_inv e := Subtype.ext rfl
  right_inv s := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl

/-- The project's actual weak triangles are precisely Mathlib poset-nerve two-simplices. -/
def ordTriNerveEquiv : OrdTri P ≃ ComposableArrows P 2 where
  toFun t := ComposableArrows.mk₂ (homOfLE t.2.1) (homOfLE t.2.2)
  invFun s := ⟨(s.obj 0, s.obj 1, s.obj 2),
    s.monotone (by decide),
    s.monotone (by decide)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := ComposableArrows.ext₂ rfl rfl rfl
    (Subsingleton.elim ..) (Subsingleton.elim ..)

/-- The project's actual weak tetrahedra are precisely Mathlib poset-nerve three-simplices. -/
def ordTetNerveEquiv : OrdTet P ≃ ComposableArrows P 3 where
  toFun t := ComposableArrows.mk₃ (homOfLE t.2.1) (homOfLE t.2.2.1) (homOfLE t.2.2.2)
  invFun s := ⟨(s.obj 0, s.obj 1, s.obj 2, s.obj 3),
    s.monotone (by decide),
    s.monotone (by decide),
    s.monotone (by decide)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl

/-- The actual alternating tetrahedron boundary is Mathlib's four nerve faces. -/
theorem ordTetBoundary_nerve_faces t :
    Finsupp.mapDomain (ordTriNerveEquiv P) (ordTetBoundary t) =
      Finsupp.single ((nerve P).δ 0 (ordTetNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ 1 (ordTetNerveEquiv P t)) 1 +
      Finsupp.single ((nerve P).δ 2 (ordTetNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ 3 (ordTetNerveEquiv P t)) 1 := by
  change (Finsupp.lmapDomain ℤ ℤ (ordTriNerveEquiv P)) (ordTetBoundary t) = _
  simp only [ordTetBoundary, map_sub, map_add, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  have h0 : ordTriNerveEquiv P
      ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ =
      (nerve P).δ 0 (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl
  have h1 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ =
      (nerve P).δ 1 (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl
  have h2 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ =
      (nerve P).δ 2 (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl
  have h3 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ =
      (nerve P).δ 3 (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl
  rw [h0, h1, h2, h3]

/-- The actual two-cell boundary agrees with Mathlib's alternating nerve faces. -/
theorem ordTriangleBoundary_nerve_faces t :
    Finsupp.mapDomain (ordEdgeNerveEquiv P)
      (bdry2 (orderCx P) (Finsupp.single t 1)) =
      Finsupp.single ((nerve P).δ 0 (ordTriNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ 1 (ordTriNerveEquiv P t)) 1 +
      Finsupp.single ((nerve P).δ 2 (ordTriNerveEquiv P t)) 1 := by
  have h0 : ordEdgeNerveEquiv P ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ =
      (nerve P).δ 0 (ordTriNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl
  have h1 : ordEdgeNerveEquiv P ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ =
      (nerve P).δ 1 (ordTriNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl
  have h2 : ordEdgeNerveEquiv P ⟨(t.1.1, t.1.2.1), t.2.1⟩ =
      (nerve P).δ 2 (ordTriNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl
  have hb : bdry2 (orderCx P) (Finsupp.single t 1) =
      Finsupp.single ⟨(t.1.1, t.1.2.1), t.2.1⟩ 1 +
      Finsupp.single ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ 1 -
      Finsupp.single ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ 1 := by
    simp [bdry2, orderCx, pathChain]
    abel
  change (Finsupp.lmapDomain ℤ ℤ (ordEdgeNerveEquiv P))
    (bdry2 (orderCx P) (Finsupp.single t 1)) = _
  rw [hb, map_sub, map_add]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, h0, h1, h2]
  abel

end

variable (P : Type) [PartialOrder P]

/-- Mathlib's free integral module simplicial object of the actual poset nerve. -/
def mathlibOrderNerveModule :=
  nerve P ⋙ ModuleCat.free ℤ

/-- The actual Mathlib alternating-face differential on a triangle agrees with
its actual cellular second boundary in order coordinates. -/
theorem mathlibOrderNerve_d2_single t :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.single (ordTriNerveEquiv P t) 1) =
        Finsupp.mapDomain (ordEdgeNerveEquiv P)
          (bdry2 (orderCx P) (Finsupp.single t 1)) := by
  rw [ordTriangleBoundary_nerve_faces]
  simp [AlgebraicTopology.AlternatingFaceMapComplex.objD, mathlibOrderNerveModule,
    SimplicialObject.δ, Fin.sum_univ_succ, ModuleCat.free]
  abel

/-- The actual Mathlib alternating-face differential on a tetrahedron agrees
with its genuine order-nerve third boundary. -/
theorem mathlibOrderNerve_d3_single t :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 2).hom
      (Finsupp.single (ordTetNerveEquiv P t) 1) =
        Finsupp.mapDomain (ordTriNerveEquiv P) (ordTetBoundary t) := by
  rw [ordTetBoundary_nerve_faces]
  simp [AlgebraicTopology.AlternatingFaceMapComplex.objD, mathlibOrderNerveModule,
    SimplicialObject.δ, Fin.sum_univ_succ, ModuleCat.free]
  abel

/-- Actual finite two-chains satisfy the Mathlib/cellular boundary comparison. -/
theorem mathlibOrderNerve_d2 c :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) =
        Finsupp.mapDomain (ordEdgeNerveEquiv P) (bdry2 (orderCx P) c) := by
  change ((AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 1).hom.comp
      (Finsupp.lmapDomain ℤ ℤ (ordTriNerveEquiv P))) c =
    ((Finsupp.lmapDomain ℤ ℤ (ordEdgeNerveEquiv P)).comp (bdry2 (orderCx P))) c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd]
  | single t n =>
    have hn : Finsupp.single t n = n • Finsupp.single t 1 := by simp
    rw [hn, map_smul, map_smul]
    congr 1
    change (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) (Finsupp.single t 1)) = _
    rw [Finsupp.mapDomain_single]
    exact mathlibOrderNerve_d2_single P t

/-- Actual finite three-chains satisfy the Mathlib/order-nerve boundary comparison. -/
theorem mathlibOrderNerve_d3 c :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 2).hom
      (Finsupp.mapDomain (ordTetNerveEquiv P) c) =
        Finsupp.mapDomain (ordTriNerveEquiv P) (ordBoundary3 c) := by
  change ((AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 2).hom.comp
      (Finsupp.lmapDomain ℤ ℤ (ordTetNerveEquiv P))) c =
    ((Finsupp.lmapDomain ℤ ℤ (ordTriNerveEquiv P)).comp ordBoundary3) c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd]
  | single t n =>
    have hn : Finsupp.single t n = n • Finsupp.single t 1 := by simp
    rw [hn, map_smul, map_smul]
    congr 1
    change _ = Finsupp.mapDomain (ordTriNerveEquiv P)
      (ordBoundary3 (Finsupp.single t 1))
    rw [ordBoundary3, Finsupp.linearCombination_single, one_smul]
    change (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 2).hom
      (Finsupp.mapDomain (ordTetNerveEquiv P) (Finsupp.single t 1)) = _
    rw [Finsupp.mapDomain_single]
    exact mathlibOrderNerve_d3_single P t

end

section
variable (P : Type) [PartialOrder P]

/-- The actual Mathlib differential detects precisely the actual cellular two-cycles. -/
theorem mathlibOrderNerve_cycle_iff c :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) = 0 ↔ FiniteChains.Comb.bdry2 (orderCx P) c = 0 := by
  rw [mathlibOrderNerve_d2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective (ordEdgeNerveEquiv P).injective
    exact h
  · intro h
    rw [h, Finsupp.mapDomain_zero]

/-- The actual Mathlib alternating-face two-cycle kernel has genuine order-cell coordinates. -/
def mathlibOrderNerveCycleEquiv :
    LinearMap.ker (FiniteChains.Comb.bdry2 (orderCx P)) ≃ₗ[ℤ]
      LinearMap.ker (AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 1).hom where
  toFun c := ⟨Finsupp.domLCongr (ordTriNerveEquiv P) c.val,
    by simpa only [LinearMap.mem_ker, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain] using
        (mathlibOrderNerve_cycle_iff P c.val).mpr c.property⟩
  invFun c := ⟨(Finsupp.domLCongr (ordTriNerveEquiv P)).symm c.val, by
    apply (mathlibOrderNerve_cycle_iff P _).mp
    have he := (Finsupp.domLCongr (R := ℤ)
      (ordTriNerveEquiv P)).apply_symm_apply c.val
    simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain] at he
    rw [he]
    exact c.property⟩
  left_inv c := Subtype.ext (LinearEquiv.symm_apply_apply _ c.val)
  right_inv c := Subtype.ext (LinearEquiv.apply_symm_apply _ c.val)
  map_add' c d := Subtype.ext (map_add ..)
  map_smul' n c := Subtype.ext (map_smul ..)

/-- The actual Mathlib three-differential lands in its actual two-cycle kernel. -/
theorem mathlibOrderNerve_d2_d3 c :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 2).hom c) = 0 := by
  obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective c
  rw [mathlibOrderNerve_d3, mathlibOrderNerve_d2, bdry2_ordBoundary3,
    Finsupp.mapDomain_zero]

/-- The actual Mathlib third differential with its genuine cycle-kernel codomain. -/
def mathlibOrderNerveBoundary3Cycles :
    (CategoryTheory.ComposableArrows P 3 →₀ ℤ) →ₗ[ℤ]
      LinearMap.ker (AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 1).hom :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 2).hom.codRestrict _ (mathlibOrderNerve_d2_d3 P)

/-- The actual cycle comparison maps precisely onto Mathlib's actual three-boundary range. -/
theorem mathlibOrderNerveCycleEquiv_boundary_range :
    (LinearMap.range (ordBoundary3Cycles P)).map
      (mathlibOrderNerveCycleEquiv P).toLinearMap =
        LinearMap.range (mathlibOrderNerveBoundary3Cycles P) := by
  ext c
  constructor
  · rintro ⟨d, ⟨y, rfl⟩, rfl⟩
    refine ⟨Finsupp.mapDomain (ordTetNerveEquiv P) y, ?_⟩
    apply Subtype.ext
    change _ = (Finsupp.domLCongr
      (ordTriNerveEquiv P)) (ordBoundary3 y)
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain]
    exact mathlibOrderNerve_d3 P y
  · rintro ⟨y, rfl⟩
    obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective y
    refine ⟨ordBoundary3Cycles P d, ⟨d, rfl⟩, ?_⟩
    apply Subtype.ext
    change (Finsupp.domLCongr
      (ordTriNerveEquiv P)) (ordBoundary3 d) = _
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain]
    exact (mathlibOrderNerve_d3 P d).symm

/-- Actual order-cell second homology agrees with the quotient formed from
Mathlib's genuine alternating-face differentials. -/
def mathlibOrderNerveH2Equiv :=
  Submodule.Quotient.equiv _ _ (mathlibOrderNerveCycleEquiv P)
    (mathlibOrderNerveCycleEquiv_boundary_range P)

end

section

open CategoryTheory
variable (P : Type) [PartialOrder P]

/-- The actual degree-three to degree-one segment of Mathlib's alternating-face complex. -/
def mathlibOrderNerveShortComplex :=
  ShortComplex.mk
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 2)
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1)
    (by
      apply ModuleCat.hom_ext
      ext c
      exact mathlibOrderNerve_d2_d3 P c)

/-- The genuine order-cell quotient is linearly equivalent to Mathlib's
categorical homology of its actual alternating-face differential segment. -/
def mathlibOrderNerveCategoricalH2Equiv :=
  (mathlibOrderNerveH2Equiv P).trans
    (mathlibOrderNerveShortComplex P).moduleCatHomologyIso.symm.toLinearEquiv

/-- The explicit differential segment is the actual degree-two short complex. -/
def mathlibOrderNerveShortComplexIso :=
  (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    rfl
    rfl) ≪≫
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj
      (mathlibOrderNerveModule P)).isoSc' 3 2 1
        ((ComplexShape.down ℕ).prev_eq' (by decide))
        ((ComplexShape.down ℕ).next_eq' (by decide))).symm

/-- The order-cell quotient is the actual degree-two categorical homology of
Mathlib's alternating-face chain complex. -/
def mathlibOrderNerveComplexH2Equiv :=
  (mathlibOrderNerveCategoricalH2Equiv P).trans
    ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
      (mathlibOrderNerveShortComplexIso P)).toLinearEquiv

end

section

open CategoryTheory AlgebraicTopology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The stated nerve dimension bound excludes actual strictly increasing tetrahedra. -/
theorem strictOrdTet_isEmpty_of_dimension_two [(nerve P).HasDimensionLE 2] :
    IsEmpty (StrictOrdTet P) := by
  refine ⟨fun t => ?_⟩
  let s := ordTetNerveEquiv P ⟨t.1, t.2.1.le, t.2.2.1.le, t.2.2.2.le⟩
  have hs : s ∈ (nerve P).nonDegenerate 3 := by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mpr
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact t.2.1
    · exact t.2.2.1
    · exact t.2.2.2
  have hdim := (nerve P).dim_le_of_nonDegenerate ⟨s, hs⟩ 2
  omega

theorem normalizeOrdBoundary3_eq_zero_of_dimension_two [(nerve P).HasDimensionLE 2]
    (b : OrdTet P →₀ ℤ) : normalizeOrdChain2 (ordBoundary3 b) = 0 := by
  letI := strictOrdTet_isEmpty_of_dimension_two (P := P)
  erw [normalizeOrdChain2_ordBoundary3]
  have hz : normalizeOrdChain3 b = 0 := Subsingleton.elim ..
  simp_all

end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! Three-simplex maps and their unique lifts through actual poset coverings. -/

/-- The three-cell map of the full nerve, without truncating at the two-skeleton. -/
def ordTetMap (f : P → Q) (hf : Monotone f) (t : OrdTet P) : OrdTet Q :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
    hf t.2.1, hf t.2.2.1, hf t.2.2.2⟩

namespace IsPosetCover

variable {f : P → Q} (hf : IsPosetCover f) in
/-- Every full-nerve three-cell lifts uniquely from a specified lift of its first vertex. -/
theorem existsUnique_tetLift s a (ha : f a = s.1.1) :
    ∃! t : OrdTet P, t.1.1 = a ∧ ordTetMap f hf.mono t = s := by
  obtain ⟨b, ⟨hab, hfb⟩, -⟩ := hf.up a s.1.2.1 (by grind)
  obtain ⟨c, ⟨hbc, hfc⟩, -⟩ := hf.up b s.1.2.2.1 (by grind)
  obtain ⟨d, ⟨hcd, hfd⟩, -⟩ := hf.up c s.1.2.2.2 (by grind)
  refine ⟨⟨(a, b, c, d), hab, hbc, hcd⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact Subtype.ext (Prod.ext ha (Prod.ext hfb (Prod.ext hfc hfd)))
  · intro t ht
    have hb := hf.up_inj (by grind) hab
      ((congrArg (fun s : OrdTet Q => s.1.2.1) ht.2).trans hfb.symm)
    have hc := hf.up_inj
      (by grind) (hab.trans hbc)
      ((congrArg (fun s : OrdTet Q => s.1.2.2.1) ht.2).trans hfc.symm)
    have hd := hf.up_inj
      (by grind)
      ((hab.trans hbc).trans hcd)
      ((congrArg (fun s : OrdTet Q => s.1.2.2.2) ht.2).trans hfd.symm)
    exact Subtype.ext (Prod.ext ht.1 (Prod.ext hb (Prod.ext hc hd)))

end IsPosetCover

/-- The full-nerve three-cell map commutes with the actual cellular three-boundary. -/
theorem ordTetMap_boundary (f : P → Q) hf t :
    Finsupp.mapDomain (orderCxMap f hf).onF (ordTetBoundary t) =
      ordTetBoundary (ordTetMap f hf t) := by
  have hsub x y :
      Finsupp.mapDomain (orderCxMap f hf).onF (x - y) =
        Finsupp.mapDomain (orderCxMap f hf).onF x -
          Finsupp.mapDomain (orderCxMap f hf).onF y :=
    (Finsupp.lmapDomain ℤ ℤ (orderCxMap f hf).onF).map_sub x y
  simp only [ordTetBoundary, hsub, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single]
  rfl

end

section
variable {P : Type u} [PartialOrder P]

section
variable {a : P}

/-! Actual edge and triangle coordinates of the universal-cover order complex. -/

def uOrderEdge (e : OrdEdge (UOrder P a)) : UE (orderCx P) a :=
  ⟨(e.1.1, ⟨(uOrderEnd e.1.1, uOrderEnd e.1.2), uOrderEnd_monotone e.2⟩), rfl⟩

def uOrderFace (t : OrdTri (UOrder P a)) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(uOrderEnd t.1.1, uOrderEnd t.1.2.1, uOrderEnd t.1.2.2),
    uOrderEnd_monotone t.2.1, uOrderEnd_monotone t.2.2⟩), rfl⟩

theorem uOrder_up_injective {v w z : UOrder P a} (hw : v ≤ w) (hz : v ≤ z)
    (he : uOrderEnd w = uOrderEnd z) : w = z := by
  obtain ⟨hvw, ew⟩ := hw
  obtain ⟨hvz, ez⟩ := hz
  simp_all

theorem uOrderEdge_injective : Function.Injective (uOrderEdge (a := a)) := by
  intro e f h
  have hroot := congrArg (fun g : UE (orderCx P) a => g.1.1) h
  have hend :=
    congrArg (fun g : UE (orderCx P) a => g.1.2.1.2) h
  have ht := uOrder_up_injective e.2 (hroot ▸ f.2) hend
  exact Subtype.ext (Prod.ext hroot ht)

theorem uOrderFace_injective : Function.Injective (uOrderFace (a := a)) := by
  intro t s h
  have hroot := congrArg (fun g : UF (orderCx P) a => g.1.1) h
  have hmid :=
    congrArg (fun g : UF (orderCx P) a => g.1.2.1.2.1) h
  have htop :=
    congrArg (fun g : UF (orderCx P) a => g.1.2.1.2.2) h
  have hm := uOrder_up_injective t.2.1 (hroot ▸ s.2.1) hmid
  have ht :=
    uOrder_up_injective (t.2.1.trans t.2.2) (hroot ▸ s.2.1.trans s.2.2) htop
  exact Subtype.ext (Prod.ext hroot (Prod.ext hm ht))

theorem uOrderEdge_surjective : Function.Surjective (uOrderEdge (a := a)) := by
  rintro ⟨⟨v, e⟩, hv⟩
  have hv' : uOrderEnd (v : UOrder P a) = e.1.1 := hv
  let h := hv'.le.trans e.2
  let w := uOrderStep v e.1.2 h
  refine ⟨⟨(v, w), uOrderStep_le v _ h⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl
    (Subtype.ext (Prod.ext hv (uOrderStep_end v _ h))))

theorem uOrderFace_surjective : Function.Surjective (uOrderFace (a := a)) := by
  rintro ⟨⟨v, t⟩, hv⟩
  have hv' : uOrderEnd (v : UOrder P a) = t.1.1 := hv
  let h := hv'.le.trans t.2.1
  let w := uOrderStep v t.1.2.1 h
  let h' := (uOrderStep_end v _ h).le.trans t.2.2
  let z := uOrderStep w t.1.2.2 h'
  refine ⟨⟨(v, w, z), uOrderStep_le v _ h, uOrderStep_le w _ h'⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl (Subtype.ext
    (Prod.ext hv (Prod.ext (uOrderStep_end v _ h) (uOrderStep_end w _ h')))))

end

/-! Normalization preserves the actual vertex tuples in the support of finite chains. -/

theorem normalizeOrdChain2_support z (t : StrictOrdTri P)
    (ht : t ∈ (normalizeOrdChain2 z).support) :
    ∃ a ∈ z.support, a.1 = t.1 := by
  change t ∈ (∑ a ∈ z.support, z a • normalizeOrdTriangle a).support at ht
  obtain ⟨a, ha, hta⟩ := Finsupp.mem_support_finset_sum t ht
  have hn : normalizeOrdTriangle a t ≠ 0 := by
    simp_all
  unfold normalizeOrdTriangle at hn
  split_ifs at hn with h
  · grind
  · simp at hn

end

section

open CategoryTheory
variable (P : Type u) [PartialOrder P]

/-! Literal identification of strict combinatorial vertices, edges and
triangles with the nondegenerate cells of the actual poset nerve. -/

def vertexNerveEquiv : P ≃ (nerve P).nonDegenerate 0 where
  toFun p := ⟨ComposableArrows.mk₀ p,
    (PartialOrder.mem_nerve_nonDegenerate_iff_injective _).mpr
      fun i j _ => @Subsingleton.elim (Fin 1) inferInstance i j⟩
  invFun s := s.val.obj 0
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    exact ComposableArrows.ext₀ rfl

def strictEdgeNerveEquiv : StrictOrdEdge P ≃ (nerve P).nonDegenerate 1 where
  toFun e := ⟨ordEdgeNerveEquiv P ⟨e.val, e.property.le⟩, by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    exact e.property⟩
  invFun s := ⟨(s.val.obj 0, s.val.obj 1),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide)⟩
  left_inv e := Subtype.ext rfl
  right_inv s := by
    apply Subtype.ext <;> exact (ordEdgeNerveEquiv P).apply_symm_apply s.val

def strictTriNerveEquiv : StrictOrdTri P ≃ (nerve P).nonDegenerate 2 where
  toFun t := ⟨ordTriNerveEquiv P ⟨t.val, t.property.1.le, t.property.2.le⟩, by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    all_goals first | exact t.property.1 | exact t.property.2 |
      exact t.property.1.trans t.property.2⟩
  invFun s := ⟨(s.val.obj 0, s.val.obj 1, s.val.obj 2),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := by
    apply Subtype.ext <;> exact (ordTriNerveEquiv P).apply_symm_apply s.val

end

section
variable {P : Type} [PartialOrder P]

/-! Normalization preserves the coefficients of all genuine order simplices. -/

def ordTriangleCoefficient (t : OrdTri P) : Nerve.Ch P →+ ℤ := FreeAbelianGroup.lift (fun l =>
    if l = [t.1.1, t.1.2.1, t.1.2.2] then 1 else 0)

/-- Reading a flag coefficient in the full nerve agrees with reading its cellular coordinate. -/
theorem ordTriangleCoefficient_encode (t : OrdTri P) c :
    ordTriangleCoefficient t (ordNerveChain2 c) = c t := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
  | single w n =>
    have he : [w.1.1, w.1.2.1, w.1.2.2] = [t.1.1, t.1.2.1, t.1.2.2] ↔ w = t := by
      constructor
      · intro h
        apply Subtype.ext
        simp only [List.cons.injEq, and_true] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · rintro rfl
        rfl
    simp [ordNerveChain2, ordTriangleCoefficient, FreeAbelianGroup.lift_apply_of,
      Finsupp.single_apply, he]

theorem normalizeOrdChain2_apply c t :
    normalizeOrdChain2 c t = c ((strictOrderIncl P).onF t) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single w n =>
    rw [normalizeOrdChain2_single]
    by_cases hw : w.1.1 < w.1.2.1 ∧ w.1.2.1 < w.1.2.2
    · have he : ⟨w.1, hw⟩ = t ↔ w = (strictOrderIncl P).onF t := by
        aesop
      simp_all [normalizeOrdTriangle, Finsupp.single_apply]
    · have he : w ≠ (strictOrderIncl P).onF t := by
        grind [strictOrderIncl]
      simp [normalizeOrdTriangle, hw, he]

end

section
variable {P : Type u} [PartialOrder P]

section
variable {a : P}

/-- Actual deck transformations commute with actual lifted order steps. -/
theorem uOrderStep_deckV g (v : UOrder P a) q
    h :
    uOrderStep (deckV g v) q (by simp_all [uOrderEnd, endV_deckV]) =
      deckV g (uOrderStep v q h) := by
  simp [uOrderStep, uOrderEnd, endV_deckV, extend_deckV]

/-- The actual deck action preserves the genuine lifted partial order. -/
theorem uOrder_deckV_monotone g :
    @Monotone (UOrder P a) (UOrder P a)
      uOrderPartialOrder.toPreorder
      uOrderPartialOrder.toPreorder (deckV g) := by
  intro v z hvz
  obtain ⟨h, he⟩ := hvz
  refine ⟨by simpa only [uOrderEnd, endV_deckV] using h, ?_⟩
  have hs := uOrderStep_deckV g v (uOrderEnd z) h
  simp_all [uOrderEnd]

/-- Deck transformations are actual order isomorphisms of the path-class cover. -/
def uOrderDeckOrderIso (g : Pi1 (orderCx P) a) : UOrder P a ≃o UOrder P a where
  toFun := deckV g
  invFun := deckV g⁻¹
  left_inv v := by rw [← deckV_mul, inv_mul_cancel, deckV_one]
  right_inv v := by rw [← deckV_mul, mul_inv_cancel, deckV_one]
  map_rel_iff' {v z} := by
    change UOrderLe (deckV g v) (deckV g z) ↔ UOrderLe v z
    constructor
    · intro h
      have hi := uOrder_deckV_monotone g⁻¹ h
      change UOrderLe (deckV g⁻¹ (deckV g v)) (deckV g⁻¹ (deckV g z)) at hi
      simpa only [← deckV_mul, inv_mul_cancel, deckV_one] using hi
    · exact fun h => uOrder_deckV_monotone g h

/-- The deck action on the actual lifted-order type. -/
def uOrderDeck (g : Pi1 (orderCx P) a) v := deckV g v

theorem uOrderDeck_end g (v : UOrder P a) :
    uOrderEnd (uOrderDeck g v) = uOrderEnd v := endV_deckV g v

/-- Actual lifted-order face coordinates commute with the actual path-class deck action. -/
theorem uOrderFace_deck g (t : OrdTri (UOrder P a)) :
    uOrderFace ((orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onF t) =
      deckF g (uOrderFace t) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (endV (deckV g t.1.1), endV (deckV g t.1.2.1), endV (deckV g t.1.2.2)) =
      (endV t.1.1, endV t.1.2.1, endV t.1.2.2)
    simp only [endV_deckV]

end

variable (p : P)

/-! Relative chains at a minimal vertex of an actual order complex. -/

def cornerTriangleEdge (t : OrdTri P) :
    (orderCx (Set.Ioi p)).E →₀ ℤ := if h : t.1.1 = p ∧ p < t.1.2.1 then
    Finsupp.single ⟨(⟨t.1.2.1, h.2⟩, ⟨t.1.2.2, h.2.trans_le t.2.2⟩), t.2.2⟩ 1 else 0

def cornerChain2 :=
  Finsupp.linearCombination ℤ (cornerTriangleEdge p)

def cornerTetrahedronTriangle (t : OrdTet P) :
    (orderCx (Set.Ioi p)).F →₀ ℤ := if h : t.1.1 = p ∧ p < t.1.2.1 then
    Finsupp.single ⟨(⟨t.1.2.1, h.2⟩,
      ⟨t.1.2.2.1, h.2.trans_le t.2.2.1⟩,
      ⟨t.1.2.2.2, (h.2.trans_le t.2.2.1).trans_le t.2.2.2⟩), t.2.2⟩ 1 else 0

def cornerChain3 :=
  Finsupp.linearCombination ℤ (cornerTetrahedronTriangle p)

/-- Extracting a minimal corner from a three-boundary gives the negative boundary
of its actual upper-interval triangle chain. -/
theorem cornerTriangleEdge_ordTetBoundary
    (hp : ∀ v : P, v ≤ p → v = p) t :
    cornerChain2 p (ordTetBoundary t) =
      -bdry2 (orderCx (Set.Ioi p)) (cornerTetrahedronTriangle p t) := by
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩ := t
  by_cases ha : a = p
  · subst a
    by_cases hb : b = p
    · subst b
      simp [ordTetBoundary, cornerChain2, cornerTriangleEdge,
        cornerTetrahedronTriangle]
    · have hpb := lt_of_le_of_ne hab (Ne.symm hb)
      have hpc := hpb.trans_le hbc
      simp only [ordTetBoundary, cornerChain2, map_add, map_sub, Finsupp.linearCombination_single]
      simp [ordTetBoundary, cornerChain2, cornerTriangleEdge,
        cornerTetrahedronTriangle, hpb, hpc, hb,
        map_add, map_sub, map_smul, Finsupp.linearCombination_single,
        bdry2, orderCx, pathChain]
      abel
  · have hb : b ≠ p := fun h => ha (hp a (h ▸ hab))
    simp [ordTetBoundary, cornerChain2, cornerTriangleEdge,
      cornerTetrahedronTriangle, ha, hb]

theorem cornerChain2_ordBoundary3 (hp : ∀ v : P, v ≤ p → v = p)
    c :
    cornerChain2 p (ordBoundary3 c) = -bdry2 (orderCx (Set.Ioi p)) (cornerChain3 p c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add, neg_add]
  | single t n =>
      simp_all [ordBoundary3, cornerTriangleEdge_ordTetBoundary, cornerChain3]

end

/-- The two-sided inverse supplied by `Function.surjInv` for a bijection. -/
theorem surjInv_apply_apply {α β : Type u} {f : α → β} (hf : Function.Bijective f)
    x : Function.surjInv hf.2 (f x) = x :=
  hf.1 (Function.surjInv_eq hf.2 (f x))

section
variable {L E : Complex2.{u}} (ι : Hom L E) (hV : Function.Bijective ι.onV)
  (hE : Function.Bijective ι.onE) (hF : Function.Bijective ι.onF)

theorem map_surjInv_map (q : List (L.E × Bool)) :
    ((q.map fun eb => (ι.onE eb.1, eb.2)).map
      fun eb => (Function.surjInv hE.2 eb.1, eb.2)) = q := by
  induction q <;> simp_all [surjInv_apply_apply]

/-- The inverse of a cellular map which is bijective on cells. -/
def homInv : Hom E L where
  onV := Function.surjInv hV.2
  onE := Function.surjInv hE.2
  onF := Function.surjInv hF.2
  src_onE := by
    intro e
    obtain ⟨e', rfl⟩ := hE.2 e
    simp_all [surjInv_apply_apply, ι.src_onE]
  tgt_onE := by
    intro e
    obtain ⟨e', rfl⟩ := hE.2 e
    simp_all [surjInv_apply_apply, ι.tgt_onE]
  base_onF := by
    intro f
    obtain ⟨f', rfl⟩ := hF.2 f
    simp_all [surjInv_apply_apply, ι.base_onF]
  att_onF := by
    intro f
    obtain ⟨f', rfl⟩ := hF.2 f
    rw [surjInv_apply_apply hF, ι.att_onF]
    exact (map_surjInv_map ι hE (L.att f')).symm

@[simp] theorem homInv_onE_apply e : ι.onE ((homInv ι hV hE hF).onE e) = e :=
  Function.surjInv_eq hE.2 e

@[simp] theorem homInv_onF_apply f : ι.onF ((homInv ι hV hE hF).onF f) = f :=
  Function.surjInv_eq hF.2 f

@[simp] theorem homInv_onV_comp x : (homInv ι hV hE hF).onV (ι.onV x) = x :=
  surjInv_apply_apply hV x

@[simp] theorem homInv_onE_comp e : (homInv ι hV hE hF).onE (ι.onE e) = e :=
  surjInv_apply_apply hE e

@[simp] theorem homInv_onF_comp f : (homInv ι hV hE hF).onF (ι.onF f) = f :=
  surjInv_apply_apply hF f

theorem mapPath_homInv q :
    mapPath (homInv ι hV hE hF) (mapPath ι q) = q :=
  map_surjInv_map ι hE q

end

/-! Actual chains in strict lower intervals and their cone fillings. -/

variable {P : Type u} [PartialOrder P] in
def strictLowerIncl (c : P) : Hom (strictOrderCx (Set.Iio c)) (strictOrderCx P) :=
  strictOrderCxMap Subtype.val fun _ _ h => h

open CategoryTheory Simplicial in
variable {P : Type} [PartialOrder P] in
/-- Two simplices whose vertices are pairwise cross-comparable lie in an actual
common simplex, with explicit simplex operators for both inclusions. -/
theorem orderNerveSimplex_common {n k : SimplexCategory}
    s t
    (hc : ∀ i j, s.obj i ≤ t.obj j ∨ t.obj j ≤ s.obj i) :
    ∃ (m : SimplexCategory) (u : (nerve P).obj (Opposite.op m))
      (a : n ⟶ m) (b : k ⟶ m),
      (nerve P).map a.op u = s ∧ (nerve P).map b.op u = t := by
  let A := Set.range s.obj ∪ Set.range t.obj
  have hA : IsChain (· ≤ ·) A := by
    intro x hx y hy _
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases le_total i j with h | h
        · exact Or.inl (leOfHom (s.map (homOfLE h)))
        · exact Or.inr (leOfHom (s.map (homOfLE h)))
      · exact hc i j
    · rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (hc j i).symm
      · rcases le_total i j with h | h
        · exact Or.inl (leOfHom (t.map (homOfLE h)))
        · exact Or.inr (leOfHom (t.map (homOfLE h)))
  letI := ((Set.finite_range s.obj).union (Set.finite_range t.obj)).fintype
  letI : LinearOrder A :=
    { Subtype.partialOrder _ with
      le_total := fun x y => hA.total x.property y.property
      toDecidableLE := Subtype.decidableLE
      toDecidableLT := Subtype.decidableLT
      toDecidableEq := Subtype.instDecidableEq }
  letI : Nonempty A := ⟨⟨s.obj 0, Or.inl ⟨0, rfl⟩⟩⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := A)))
  let e := (Fintype.orderIsoFinOfCardEq A hr).symm
  let u :=
    (show Monotone fun i : Fin (r + 1) => (e.symm i).val from
      fun _ _ h => e.symm.monotone h).functor
  let a := SimplexCategory.mkHom
    ⟨fun i => e ⟨s.obj i, Or.inl ⟨i, rfl⟩⟩,
      fun _ _ h => e.monotone (leOfHom (s.map (homOfLE h)))⟩
  let b := SimplexCategory.mkHom
    ⟨fun i => e ⟨t.obj i, Or.inr ⟨i, rfl⟩⟩,
      fun _ _ h => e.monotone (leOfHom (t.map (homOfLE h)))⟩
  refine ⟨⦋r⦌, u, a, b, ?_, ?_⟩
  · exact CategoryTheory.Functor.ext fun i =>
      congrArg Subtype.val (e.symm_apply_apply ⟨s.obj i, Or.inl ⟨i, rfl⟩⟩)
  · exact CategoryTheory.Functor.ext fun i =>
      congrArg Subtype.val (e.symm_apply_apply ⟨t.obj i, Or.inr ⟨i, rfl⟩⟩)

/-- Paths from a chosen vertex fill every augmented cellular zero-cycle. -/
theorem zeroCycle_filling_of_connected X (a : X.V)
    (hX : IsConnected X) c (hc : augC X c = 0) :
    ∃ b : X.E →₀ ℤ, bdry1 X b = c := by
  choose p hp using hX a
  let s :=
    Finsupp.linearCombination ℤ fun v => pathChain (p v)
  have hs z : bdry1 X (s z) = z - augC X z • Finsupp.single a 1 := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z t hz ht =>
      rw [map_add, map_add, hz, ht, map_add, add_smul]
      abel
    | single v n =>
      erw [Finsupp.linearCombination_single, map_smul, bdry1_pathChain_of_isPath (hp v),
        augC_single, smul_sub]
      simp
  exact ⟨s c, by rw [hs, hc, zero_smul, sub_zero]⟩

/-- Normalizing a weak edge filling gives the required strict cellular filling. -/
theorem strict_order_zeroCycle_filling_of_connected {P : Type u} [PartialOrder P]
    (a : P) (hP : IsConnected (orderCx P)) c
    (hc : augC (strictOrderCx P) c = 0) :
    ∃ b : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) b = c := by
  obtain ⟨b, hb⟩ := zeroCycle_filling_of_connected (orderCx P) a hP c hc
  exact ⟨normalizeOrdChain1 b, by simp_all [bdry1_normalizeOrdChain1]⟩

section
variable {P : Type u} [PartialOrder P] {a : P}

/-! The cellular identification of the genuine universal-cover order complex. -/

theorem uOrderEdge_target (e : OrdEdge (UOrder P a)) :
    uTgt (uOrderEdge e) = e.1.2 := e.2.2

theorem uOrderFace_att t :
    uAtt (uOrderFace t) = ((orderCx (UOrder P a)).att t).map
      fun eb => (uOrderEdge eb.1, eb.2) := by
  obtain ⟨⟨v, w, z⟩, hvw, hwz⟩ := t
  have hvw' : extend (ordPos (uOrderEnd_monotone hvw)) v = w := hvw.2
  have hwz' : extend (ordPos (uOrderEnd_monotone hwz)) w = z := hwz.2
  have hvz' : extend (ordPos (uOrderEnd_monotone (hvw.trans hwz))) v = z :=
    (hvw.trans hwz).2
  have hback : extend (ordNeg (uOrderEnd_monotone (hvw.trans hwz))) z = v := by
    have h := extend_revGerm
      (eb := ordPos (uOrderEnd_monotone (hvw.trans hwz))) rfl
    change extend (ordNeg (uOrderEnd_monotone (hvw.trans hwz)))
      (extend (ordPos (uOrderEnd_monotone (hvw.trans hwz))) v) = v at h
    simp_all
  change uLiftPath [ordPos (uOrderEnd_monotone hvw), ordPos (uOrderEnd_monotone hwz),
    ordNeg (uOrderEnd_monotone (hvw.trans hwz))] v =
      [(uOrderEdge ⟨(v, w), hvw⟩, true), (uOrderEdge ⟨(w, z), hwz⟩, true),
        (uOrderEdge ⟨(v, z), hvw.trans hwz⟩, false)]
  rw [uLiftPath_cons rfl, hvw', uLiftPath_cons rfl, hwz', uLiftPath_cons rfl,
    uLiftPath_nil]
  simp only [ordPos, ordNeg, liftGerm_true, liftGerm_false]
  congr 1
  congr 1
  congr 1
  congr 1
  apply Subtype.ext
  exact Prod.ext hback rfl

/-- The constructed cellular map identifies the lifted-order cells with the existing
path-class universal-cover cells, and preserves their actual attaching paths. -/
def uOrderHom : Hom (orderCx (UOrder P a)) (uCover (orderCx P) a) where
  onV := id
  onE := uOrderEdge
  onF := uOrderFace
  src_onE _ := rfl
  tgt_onE := uOrderEdge_target
  base_onF _ := rfl
  att_onF := uOrderFace_att

theorem uOrderHom_chain2_injective :
    Function.Injective (chain2 (uOrderHom (a := a))) :=
  Finsupp.mapDomain_injective uOrderFace_injective

theorem uOrderHom_chain2_surjective :
    Function.Surjective (chain2 (uOrderHom (a := a))) :=
  Finsupp.mapDomain_surjective uOrderFace_surjective

theorem uOrderHom_cycle_iff c :
    bdry2 (uCover (orderCx P) a) (chain2 uOrderHom c) = 0 ↔
      bdry2 (orderCx (UOrder P a)) c = 0 := by
  rw [bdry2_chain2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective uOrderEdge_injective <;> exact h
  · simp_all

/-- Every actual universal-cover two-cycle has a unique finite cycle in the
constructed lifted-order complex as its preimage. -/
theorem exists_unique_uOrder_cycle c
    (hc : bdry2 (uCover (orderCx P) a) c = 0) :
    ∃! d : OrdTri (UOrder P a) →₀ ℤ,
      chain2 uOrderHom d = c ∧ bdry2 (orderCx (UOrder P a)) d = 0 := by
  obtain ⟨d, hd⟩ := uOrderHom_chain2_surjective c
  refine ⟨d, ⟨hd, (uOrderHom_cycle_iff d).mp (hd.symm ▸ hc)⟩, ?_⟩
  intro e he <;> exact uOrderHom_chain2_injective (he.1.trans hd.symm)

/-! Connectivity of the actual path-class universal-cover order complex. -/

def uOrderHomInv : Hom (uCover (orderCx P) a) (orderCx (UOrder P a)) :=
  homInv uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩

theorem uOrderHomInv_vertex (v : UOrder P a) : uOrderHomInv.onV v = v :=
  homInv_onV_comp uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩ v

theorem uOrderHomInv_path (p : List ((orderCx (UOrder P a)).E × Bool)) :
    mapPath uOrderHomInv (mapPath uOrderHom p) = p :=
  mapPath_homInv uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩ p

/-- The actual lifted-order complex is connected, without any connectivity assumption
on the original poset: path classes use only the component of the chosen base point. -/
theorem uOrder_complex_isConnected : IsConnected (orderCx (UOrder P a)) := by
  intro v w
  obtain ⟨p, hp⟩ := isConnected_univCover v w
  refine ⟨mapPath uOrderHomInv p, ?_⟩
  simpa only [uOrderHomInv_vertex] using isPath_mapPath uOrderHomInv hp

/-- Actual loops in the lifted-order complex contract, by the inverse of the
constructed cellular comparison with the path-class universal cover. -/
theorem uOrder_complex_simplyConnected : SimplyConnected (orderCx (UOrder P a)) := by
  intro v p hp
  have h := simplyConnected_univCover v
    (mapPath uOrderHom p) (isPath_mapPath uOrderHom hp)
  have hi := mapPath_htpy uOrderHomInv h
  simp_all [uOrderHomInv_path, uOrderHomInv_vertex]

end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! Naturality of actual cellular order chains in the full nerve. -/

theorem ordNerveChain2_chain2 (f : P → Q) hf c :
    ordNerveChain2 (chain2 (orderCxMap f hf) c) = Nerve.cmap f (ordNerveChain2 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]
  | single t n =>
      change ordNerveChain2 (Finsupp.mapDomain (orderCxMap f hf).onF
        (Finsupp.single t n)) = _
      rw [Finsupp.mapDomain_single]
      simp [ordNerveChain2, Nerve.cmap_of, orderCxMap]

/-- The full cellular three-boundary is natural under actual monotone maps. -/
theorem chain2_ordBoundary3 (f : P → Q) hf c :
    chain2 (orderCxMap f hf) (ordBoundary3 c) =
      ordBoundary3 (Finsupp.mapDomain (ordTetMap f hf) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [map_add, Finsupp.mapDomain_add]
  | single t n =>
      rw [ordBoundary3, Finsupp.linearCombination_single, map_smul,
        Finsupp.mapDomain_single, ordBoundary3, Finsupp.linearCombination_single]
      congr 1
      exact ordTetMap_boundary f hf t

/-! The degree-one dictionary for actual order chains and their finite prisms. -/

def ordNerveChain0 : (P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ fun p => FreeAbelianGroup.of [p]

theorem ordNerveChain0_bdry1 c :
    ordNerveChain0 (bdry1 (orderCx P) c) = Nerve.bdry (ordNerveChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single e n =>
    rw [bdry1_single]
    simp only [map_smul, map_sub]
    simp [ordNerveChain0, ordNerveChain1, orderCx, Nerve.bdryOn,
      Nerve.consMap_of, smul_sub, map_sub, Finsupp.linearCombination_single]

theorem ordNerveChain1_mem_inc c :
    ordNerveChain1 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simpa using AddSubgroup.add_mem _ hc hd
  | single e n =>
    simp only [ordNerveChain1, Finsupp.linearCombination_single]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    grind

theorem ordNerveChain1_lengthProjection (c : OrdEdge P →₀ ℤ) :
    Nerve.lengthProjection 2 (ordNerveChain1 c) = ordNerveChain1 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n => simp [ordNerveChain1]

theorem ordNerveChain1_chain1 (f : P → Q) hf c :
    ordNerveChain1 (chain1 (orderCxMap f hf) c) = Nerve.cmap f (ordNerveChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]
  | single e n =>
    change ordNerveChain1 (Finsupp.mapDomain (orderCxMap f hf).onE
      (Finsupp.single e n)) = _
    rw [Finsupp.mapDomain_single]
    simp [ordNerveChain1, Nerve.cmap_of, orderCxMap]

end

section
variable {P : Type u} [PartialOrder P]

/-! Genuine finite triangle fillings for two-leg order contractions in degree one. -/

def normalizedStrictChain1 (g : P → P) (hg : Monotone g) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge P →₀ ℤ) :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap g hg)).comp (chain1 (strictOrderIncl P)))

theorem normalizedStrictChain1_single g hg
    (e : StrictOrdEdge P) n :
    normalizedStrictChain1 g hg (Finsupp.single e n) =
      n • normalizeOrdEdge ⟨(g e.1.1, g e.1.2), hg e.2.le⟩ := by
  change normalizeOrdChain1 (Finsupp.mapDomain (orderCxMap g hg).onE
    (Finsupp.mapDomain (strictOrderIncl P).onE (Finsupp.single e n))) = _
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, normalizeOrdChain1_single]
  rfl

theorem normalizedStrictChain1_id (c : StrictOrdEdge P →₀ ℤ) :
    normalizedStrictChain1 id monotone_id c = c := by
  induction c using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add c d hc hd => simp_all
  | single e n =>
    simp [normalizedStrictChain1_single, normalizeOrdEdge, e.2.ne]

theorem normalizedStrictChain1_zero_of_comparable_equal
    g hg (he : ∀ {a b : P}, a ≤ b → g a = g b)
    c : normalizedStrictChain1 g hg c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add c d hc hd => simp_all
  | single e n =>
    simp [normalizedStrictChain1_single, normalizeOrdEdge, he e.2.le]

theorem strict_oneCycle_comparable_boundary g h
    hg hh (hgh : ∀ x, g x ≤ h x)
    c (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTri P →₀ ℤ,
      bdry2 (strictOrderCx P) y = normalizedStrictChain1 h hh c -
        normalizedStrictChain1 g hg c := by
  let w := chain1 (strictOrderIncl P) c
  have hw : bdry1 (orderCx P) w = 0 := by
    rw [bdry1_chain1, hc, map_zero]
  let p := Nerve.prism g h (ordNerveChain1 w)
  have hp :=
    Nerve.prism_mem_inc hg hh hgh (ordNerveChain1_mem_inc w)
  have hd : Nerve.bdry (ordNerveChain1 w) = 0 := by
    rw [← ordNerveChain0_bdry1, hw, map_zero]
  have hb : Nerve.bdry p = Nerve.cmap h (ordNerveChain1 w) -
      Nerve.cmap g (ordNerveChain1 w) := by
    simpa [p, hd] using Nerve.bdry_prism_add_prism_bdry g h (ordNerveChain1 w)
  let b := Nerve.lengthProjection 3 p
  have hbi : b ∈ Nerve.Inc P := Nerve.lengthProjection_mem_inc _ hp
  have hdeg : Nerve.lengthProjection 3 b = b := Nerve.lengthProjection_idempotent ..
  have hy : bdry2 (orderCx P) (decodeOrdNerve2 b) =
      chain1 (orderCxMap h hh) w - chain1 (orderCxMap g hg) w := by
    apply ordNerveChain1_injective
    rw [ordNerveChain1_bdry2, ordNerveChain2_decode hbi, hdeg, map_sub]
    dsimp only [b]
    rw [← Nerve.lengthProjection_bdry, hb, map_sub,
      ← ordNerveChain1_chain1, ← ordNerveChain1_chain1,
      ordNerveChain1_lengthProjection, ordNerveChain1_lengthProjection]
  refine ⟨normalizeOrdChain2 (decodeOrdNerve2 b), ?_⟩
  rw [bdry2_normalizeOrdChain2, hy, map_sub]
  rfl

theorem strict_oneCycle_boundary_of_roof_collapse g h
    (hg : Monotone g) (hh : Monotone h) (hgi : ∀ x, g x ≤ x)
    (hgh : ∀ x, g x ≤ h x) (he : ∀ {a b : P}, a ≤ b → h a = h b)
    c (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) y = c := by
  obtain ⟨y, hy⟩ := strict_oneCycle_comparable_boundary g id hg monotone_id hgi c hc
  obtain ⟨z, hz⟩ := strict_oneCycle_comparable_boundary g h hg hh hgh c hc
  refine ⟨y - z, ?_⟩
  simp [map_sub, hy, hz, normalizedStrictChain1_id, normalizedStrictChain1_zero_of_comparable_equal h hh he]

end

section

open FreeAbelianGroup
variable {P : Type u} [PartialOrder P]

/-! Recovering genuine cellular one-cycles from homogeneous increasing nerve cycles. -/

def decodeOrdVertexList : List P → P →₀ ℤ
  | [a] => Finsupp.single a 1
  | _ => 0

def decodeOrdNerve0 : Nerve.Ch P →+ (P →₀ ℤ) := lift decodeOrdVertexList

section

omit [PartialOrder P]

theorem decodeOrdNerve0_encode (c : P →₀ ℤ) :
    decodeOrdNerve0 (ordNerveChain0 c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single p n => simp [ordNerveChain0, decodeOrdNerve0, decodeOrdVertexList]

theorem ordNerveChain0_injective : Function.Injective (ordNerveChain0 (P := P)) := by
  intro c d h
  simpa only [decodeOrdNerve0_encode] using congrArg decodeOrdNerve0 h

end

theorem ordNerveChain1_cycle_iff c :
    Nerve.bdry (ordNerveChain1 c) = 0 ↔ bdry1 (orderCx P) c = 0 := by
  rw [← ordNerveChain0_bdry1]
  exact ⟨fun h => ordNerveChain0_injective (h.trans (map_zero _).symm),
    fun h => by simp_all⟩

theorem ordNerveChain1_decode_of {l : List P} (hl : List.IsChain (· ≤ ·) l) :
    ordNerveChain1 (decodeOrdEdgeList l) = Nerve.lengthProjection 2 (of l) := by
  cases l with
  | nil => simp [decodeOrdEdgeList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdEdgeList]
    | cons b l =>
      cases l <;> simp_all [decodeOrdEdgeList, ordNerveChain1]

theorem ordNerveChain1_decode {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain1 (decodeOrdNerve1 c) = Nerve.lengthProjection 2 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [decodeOrdNerve1_of]
    exact ordNerveChain1_decode_of hl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | neg x _ hx => simp only [map_neg, hx]

end

variable {P : Type u} [PartialOrder P]

/-! Strict cellular fillings give genuine fillings in the homogeneous full nerve. -/

def ordStrictInclusion1 : (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ]
    (OrdEdge P →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ (strictOrderIncl P).onE

theorem ordNormalization_one_boundary c :
    bdry2 (orderCx P) (ordNormalizationHomotopy1 c) =
      c - ordStrictInclusion1 (normalizeOrdChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]; abel
  | single e n =>
    rcases e with ⟨⟨a, b⟩, hab⟩
    by_cases he : a = b
    · subst b
      simp [ordNormalizationHomotopy1, normalizeOrdChain1, normalizeOrdEdge,
        ordStrictInclusion1, bdry2, orderCx, pathChain]
    · simp [ordNormalizationHomotopy1, normalizeOrdChain1, normalizeOrdEdge,
        ordStrictInclusion1, strictOrderIncl, he]

theorem weak_oneCycle_filling_of_strict
    (hfill : ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
      ∃ y : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) y = c)
    c (hc : bdry1 (orderCx P) c = 0) :
    ∃ y : OrdTri P →₀ ℤ, bdry2 (orderCx P) y = c := by
  have hn : bdry1 (strictOrderCx P) (normalizeOrdChain1 c) = 0 := by
    simp_all [bdry1_normalizeOrdChain1]
  obtain ⟨y, hy⟩ := hfill _ hn
  have hy' : bdry2 (orderCx P) (ordStrictInclusion2 y) =
      ordStrictInclusion1 (normalizeOrdChain1 c) := by
    erw [bdry2_chain2, hy]
    rfl
  refine ⟨ordStrictInclusion2 y + ordNormalizationHomotopy1 c, ?_⟩
  simp_all [ordNormalization_one_boundary]

def strictOrdTetWeak (t : StrictOrdTet P) : OrdTet P :=
  ⟨t.1, t.2.1.le, t.2.2.1.le, t.2.2.2.le⟩

theorem ordBoundary3_strict_inclusion (y : StrictOrdTet P →₀ ℤ) :
    ordBoundary3 (Finsupp.mapDomain strictOrdTetWeak y) =
      ordStrictInclusion2 (strictOrdBoundary3 y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [Finsupp.mapDomain_add, map_add, hc, hd, map_add, map_add]
  | single t n =>
    rw [Finsupp.mapDomain_single, ordBoundary3, Finsupp.linearCombination_single,
      strictOrdBoundary3, Finsupp.linearCombination_single, map_smul]
    simp [strictOrdTetBoundary, map_sub, map_add, ordTetBoundary, strictOrdTetWeak, ordStrictInclusion2, strictOrderIncl]

theorem weak_twoCycle_filling_of_strict
    (hfill : ∀ c : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) c = 0 →
      ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = c)
    (c : OrdTri P →₀ ℤ) (hc : bdry2 (orderCx P) c = 0) :
    ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = c := by
  obtain ⟨y, hy⟩ := hfill _ (normalizeOrdChain2_cycle c hc)
  refine ⟨Finsupp.mapDomain strictOrdTetWeak y + ordNormalizationHomotopy2 c, ?_⟩
  rw [map_add, ordBoundary3_strict_inclusion, hy, ← ordNormalization_cycle_boundary c hc]
  abel

theorem ordNerveChain3_mem_inc c :
    ordNerveChain3 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simpa using AddSubgroup.add_mem _ hc hd
  | single t n =>
    simp only [ordNerveChain3, Finsupp.linearCombination_single]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    grind

theorem nerve_oneCycle_filling_of_strict
    (hfill : ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
      ∃ y : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) y = c)
    c (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 2 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain1 (decodeOrdNerve1 c) = c := by
    simp_all [ordNerveChain1_decode]
  have hcyc :=
    (ordNerveChain1_cycle_iff _).mp (by rw [he]; exact hc)
  obtain ⟨y, hy⟩ := weak_oneCycle_filling_of_strict hfill _ hcyc
  refine ⟨ordNerveChain2 y, ordNerveChain2_mem_inc y, ?_⟩
  rw [← ordNerveChain1_bdry2, hy, he]

theorem nerve_twoCycle_filling_of_strict
    (hfill : ∀ c : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) c = 0 →
      ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = c)
    c (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 3 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain2 (decodeOrdNerve2 c) = c := by
    simp_all [ordNerveChain2_decode]
  have hcyc :=
    (ordNerveChain2_cycle_iff _).mp (by rw [he]; exact hc)
  obtain ⟨y, hy⟩ := weak_twoCycle_filling_of_strict hfill _ hcyc
  refine ⟨ordNerveChain3 y, ordNerveChain3_mem_inc y, ?_⟩
  rw [← ordNerveChain2_ordBoundary3, hy, he]

end FiniteChains.Comb
