module

public import RequestProject.Chambers
public import RequestProject.MappingCovers
public import RequestProject.OrderHomology

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Comb

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! The actual lifted three-simplices of the path-class universal cover of an order nerve. -/

/-- A lifted three-simplex is a simplex and a path class at its first vertex. -/
def UOrdTet P [PartialOrder P] a :=
  {vt : UV (orderCx P) a × OrdTet P // endV vt.1 = vt.2.1.1}

section
variable {a : P}

/-- The lifted first face starts at the next vertex of the simplex. -/
def uOrdTetFace0 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(extend (ordPos t.1.2.2.1) t.1.1,
    ⟨(t.1.2.1.2.1, t.1.2.1.2.2.1, t.1.2.1.2.2.2), t.1.2.2.2⟩),
    endV_extend t.2⟩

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
def coveredOrdTet (t : UOrdTet Q (f d₀)) :=
  Classical.choose (hf.existsUnique_tetLift t.1.2
    (@coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
      (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1)
    (by
      have h := @onV_coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
        (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1
      exact h.trans t.2))

theorem coveredOrdTet_spec t :
    (coveredOrdTet hf d₀ t).1.1 =
      @coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
        (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1 ∧
    ordTetMap f hf.mono (coveredOrdTet hf d₀ t) = t.1.2 := by
  grind [coveredOrdTet]

theorem coveredOrdTet_surjective (hconn : IsConnected (orderCx P)) :
    Function.Surjective (coveredOrdTet hf d₀) := by
  intro t
  obtain ⟨v, hv⟩ := coverV_surjective (isCovering_orderCxMap hf) hconn t.1.1
  have he : endV v = f t.1.1 := by
    rw [← onV_coverV (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl v, hv]
    rfl
  let s : UOrdTet Q (f d₀) := ⟨(v, ordTetMap f hf.mono t), he⟩
  refine ⟨s, ?_⟩
  obtain ⟨w, -, hw⟩ := hf.existsUnique_tetLift (ordTetMap f hf.mono t) t.1.1 rfl
  exact (hw _ ⟨(coveredOrdTet_spec hf d₀ s).1.trans hv, (coveredOrdTet_spec hf d₀ s).2⟩).trans (hw t ⟨rfl, rfl⟩).symm

/-- The four actual two-faces of a weak three-simplex. -/
def ordTetFace0 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩

def ordTetFace1 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩

def ordTetFace2 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩

def ordTetFace3 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩

theorem coverF_uOrdTetFace1 t :
    coverF (isCovering_orderCxMap hf) rfl (uOrdTetFace1 t) =
      ordTetFace1 (coveredOrdTet hf d₀ t) := by
  apply coverF_eq_of_base_and_image (isCovering_orderCxMap hf)
  · change (orderCxMap f hf.mono).onF (ordTetFace1 (coveredOrdTet hf d₀ t)) =
      ordTetFace1 t.1.2
    rw [← (coveredOrdTet_spec hf d₀ t).2]
    rfl
  · exact (coveredOrdTet_spec hf d₀ t).1

theorem coverF_uOrdTetFace2 t :
    coverF (isCovering_orderCxMap hf) rfl (uOrdTetFace2 t) =
      ordTetFace2 (coveredOrdTet hf d₀ t) := by
  apply coverF_eq_of_base_and_image (isCovering_orderCxMap hf)
  · change (orderCxMap f hf.mono).onF (ordTetFace2 (coveredOrdTet hf d₀ t)) =
      ordTetFace2 t.1.2
    rw [← (coveredOrdTet_spec hf d₀ t).2]
    rfl
  · exact (coveredOrdTet_spec hf d₀ t).1

theorem coverF_uOrdTetFace3 t :
    coverF (isCovering_orderCxMap hf) rfl (uOrdTetFace3 t) =
      ordTetFace3 (coveredOrdTet hf d₀ t) := by
  apply coverF_eq_of_base_and_image (isCovering_orderCxMap hf)
  · change (orderCxMap f hf.mono).onF (ordTetFace3 (coveredOrdTet hf d₀ t)) =
      ordTetFace3 t.1.2
    rw [← (coveredOrdTet_spec hf d₀ t).2]
    rfl
  · exact (coveredOrdTet_spec hf d₀ t).1

theorem coverF_uOrdTetFace0 t :
    coverF (isCovering_orderCxMap hf) rfl (uOrdTetFace0 t) =
      ordTetFace0 (coveredOrdTet hf d₀ t) := by
  apply coverF_eq_of_base_and_image (isCovering_orderCxMap hf)
  · change (orderCxMap f hf.mono).onF (ordTetFace0 (coveredOrdTet hf d₀ t)) =
      ordTetFace0 t.1.2
    rw [← (coveredOrdTet_spec hf d₀ t).2]
    rfl
  · have hm := coverV_extend (isCovering_orderCxMap hf) rfl (eb := ordPos t.1.2.2.1) t.2
      (x := ordPos (coveredOrdTet hf d₀ t).2.1)
      (coveredOrdTet_spec hf d₀ t).1 (by
        rw [← (coveredOrdTet_spec hf d₀ t).2]
        rfl)
    exact hm.symm

/-- The canonical cover map carries the full lifted three-boundary to the actual
 three-boundary upstairs, face by face. -/
theorem coverF_uOrdTetBoundary t :
    Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) rfl)
      (uOrdTetBoundary t) = ordTetBoundary (coveredOrdTet hf d₀ t) := by
  have hsub x y :
      Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl) (x - y) =
        Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl) x -
          Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl) y :=
    (Finsupp.lmapDomain ℤ ℤ (coverF (isCovering_orderCxMap hf) (x₀ := f d₀) rfl)).map_sub x y
  simp only [uOrdTetBoundary, hsub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    coverF_uOrdTetFace0 hf d₀ t, coverF_uOrdTetFace1 hf d₀ t,
    coverF_uOrdTetFace2 hf d₀ t, coverF_uOrdTetFace3 hf d₀ t]
  rfl

/-- The canonical covering comparison is a chain map also in degree three. -/
theorem coverHom_uOrdBoundary3 c :
    chain2 (coverHom (isCovering_orderCxMap hf) (x₀ := f d₀) rfl)
      (uOrdBoundary3 c) =
    ordBoundary3 (Finsupp.mapDomain (coveredOrdTet hf d₀) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [map_add, Finsupp.mapDomain_add]
  | single t n =>
    change Finsupp.mapDomain
      (coverF (isCovering_orderCxMap hf) rfl)
      (uOrdBoundary3 (Finsupp.single t n)) = _
    simp only [uOrdBoundary3, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, coverF_uOrdTetBoundary hf d₀ t, Finsupp.mapDomain_single, ordBoundary3]

include hf in
/-- Actual full-nerve degree-two exactness transports to the path-class universal cover
 through the constructed covering comparison. -/
theorem exists_uOrdBoundary3_of_cover_exact (hconn : IsConnected (orderCx P))
    (hsc : SimplyConnected (orderCx P))
    (hfill : ∀ z : OrdTri P →₀ ℤ, bdry2 (orderCx P) z = 0 →
      ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = z)
    z
    (hz : bdry2 (uCover (orderCx Q) (f d₀)) z = 0) :
    ∃ y : UOrdTet Q (f d₀) →₀ ℤ, uOrdBoundary3 y = z := by
  let p := coverHom (isCovering_orderCxMap hf) (x₀ := f d₀) rfl
  have hz' : bdry2 (orderCx P) (chain2 p z) = 0 := by
    simp_all [bdry2_chain2]
  obtain ⟨w, hw⟩ := hfill (chain2 p z) hz'
  obtain ⟨y, hy⟩ := Finsupp.mapDomain_surjective (coveredOrdTet_surjective hf d₀ hconn) w
  refine ⟨y, ?_⟩
  apply Finsupp.mapDomain_injective
    (coverF_injective (isCovering_orderCxMap hf) hsc)
  change chain2 p (uOrdBoundary3 y) = chain2 p z
  rw [coverHom_uOrdBoundary3 hf d₀ y, hy, hw]

end

/-! Naturality of genuine lifted tetrahedra, including the transported first face. -/

def uOrdTetMap (f : P → Q) (hf : Monotone f) (a : P) (t : UOrdTet P a) : UOrdTet Q (f a) :=
  ⟨(@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) t.1.1, ordTetMap f hf t.1.2), by
    rw [endV_univLiftV, t.2]
    rfl⟩

theorem uOrdTetMap_face0 (f : P → Q) hf a t :
    univLiftF a (orderCxMap f hf) (uOrdTetFace0 t) = uOrdTetFace0 (uOrdTetMap f hf a t) := by
  apply Subtype.ext
  apply Prod.ext
  · exact univLiftV_extend a (orderCxMap f hf) t.2
  · rfl

theorem uOrdTetMap_boundary f hf (a : P) t :
    Finsupp.mapDomain (@univLiftF (orderCx P) (orderCx Q) a (orderCxMap f hf))
      (uOrdTetBoundary t) = uOrdTetBoundary (uOrdTetMap f hf a t) := by
  let L :=
    Finsupp.lmapDomain ℤ ℤ (@univLiftF (orderCx P) (orderCx Q) a (orderCxMap f hf))
  change L (uOrdTetBoundary t) = _
  simp only [uOrdTetBoundary, map_sub, map_add]
  simp only [L, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [uOrdTetMap_face0]
  rfl

theorem univLift_uOrdBoundary3 (f : P → Q) hf (a : P)
    y :
    chain2 (univLift (orderCx P) (orderCxMap f hf) a) (uOrdBoundary3 y) =
      uOrdBoundary3 (Finsupp.mapDomain (uOrdTetMap f hf a) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [chain2]
  | add c d hc hd => rw [map_add, map_add, hc, hd, Finsupp.mapDomain_add, map_add]
  | single t n =>
    rw [uOrdBoundary3, Finsupp.linearCombination_single, map_smul]
    change n • Finsupp.mapDomain (@univLiftF (orderCx P) (orderCx Q) a (orderCxMap f hf))
      (uOrdTetBoundary t) = _
    rw [uOrdTetMap_boundary, Finsupp.mapDomain_single, uOrdBoundary3,
      Finsupp.linearCombination_single]

end

section
variable {P : Type u} [PartialOrder P]

section
variable {a : P}

/-! The actual lifted three-boundary under the universal-cover order identification. -/

def uOrderTet (t : OrdTet (UOrder P a)) : UOrdTet P a :=
  ⟨(t.1.1, ⟨(uOrderEnd t.1.1, uOrderEnd t.1.2.1,
    uOrderEnd t.1.2.2.1, uOrderEnd t.1.2.2.2),
    uOrderEnd_monotone t.2.1, uOrderEnd_monotone t.2.2.1,
    uOrderEnd_monotone t.2.2.2⟩), rfl⟩

/-- The four actual lifted faces have precisely the alternating nerve boundary. -/
theorem uOrderTet_boundary (t : OrdTet (UOrder P a)) :
    Finsupp.mapDomain uOrderFace (ordTetBoundary t) = uOrdTetBoundary (uOrderTet t) := by
  obtain ⟨⟨v, w, z, r⟩, hvw, hwz, hzr⟩ := t
  let t : OrdTet (UOrder P a) := ⟨(v, w, z, r), hvw, hwz, hzr⟩
  have h0 : uOrderFace ⟨(w, z, r), hwz, hzr⟩ = uOrdTetFace0 (uOrderTet t) := by
    apply Subtype.ext
    exact Prod.ext hvw.2.symm (Subtype.ext rfl)
  have h1 : uOrderFace ⟨(v, z, r), hvw.trans hwz, hzr⟩ =
      uOrdTetFace1 (uOrderTet t) := rfl
  have h2 : uOrderFace ⟨(v, w, r), hvw, hwz.trans hzr⟩ =
      uOrdTetFace2 (uOrderTet t) := rfl
  have h3 : uOrderFace ⟨(v, w, z), hvw, hwz⟩ = uOrdTetFace3 (uOrderTet t) := rfl
  have hsub (x y : OrdTri (UOrder P a) →₀ ℤ) :
      Finsupp.mapDomain uOrderFace (x - y) =
        Finsupp.mapDomain uOrderFace x - Finsupp.mapDomain uOrderFace y :=
    (Finsupp.lmapDomain ℤ ℤ uOrderFace).map_sub x y
  change Finsupp.mapDomain uOrderFace (ordTetBoundary t) = uOrdTetBoundary (uOrderTet t)
  simp only [ordTetBoundary, hsub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    uOrdTetBoundary]
  rw [h0, h1, h2, h3]

/-- The cellular comparison commutes with the full actual universal-cover three-boundary. -/
theorem uOrderHom_ordBoundary3 (c : OrdTet (UOrder P a) →₀ ℤ) :
    chain2 uOrderHom (ordBoundary3 c) = uOrdBoundary3 (Finsupp.mapDomain uOrderTet c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [map_add, Finsupp.mapDomain_add]
  | single t n =>
    rw [ordBoundary3, Finsupp.linearCombination_single, map_smul]
    change n • Finsupp.mapDomain uOrderFace (ordTetBoundary t) = _
    simp [uOrderTet_boundary, uOrdBoundary3]

/-- Every actual lifted nerve tetrahedron is an actual tetrahedron in the lifted order. -/
theorem uOrderTet_surjective : Function.Surjective (uOrderTet (a := a)) := by
  rintro ⟨⟨v, t⟩, hv⟩
  have hv' : uOrderEnd (v : UOrder P a) = t.1.1 := hv
  let h := hv'.le.trans t.2.1
  let w := uOrderStep v t.1.2.1 h
  let h' := (uOrderStep_end v _ h).le.trans t.2.2.1
  let z := uOrderStep w t.1.2.2.1 h'
  let h'' := (uOrderStep_end w _ h').le.trans t.2.2.2
  let r := uOrderStep z t.1.2.2.2 h''
  refine ⟨⟨(v, w, z, r), uOrderStep_le v _ h, uOrderStep_le w _ h',
    uOrderStep_le z _ h''⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl (Subtype.ext
    (Prod.ext hv (Prod.ext (uOrderStep_end v _ h)
      (Prod.ext (uOrderStep_end w _ h') (uOrderStep_end z _ h''))))))

/-- Genuine finite three-chains lift to genuine finite lifted-order three-chains. -/
theorem exists_uOrder_three_chain c :
    ∃ d : OrdTet (UOrder P a) →₀ ℤ, Finsupp.mapDomain uOrderTet d = c :=
  Finsupp.mapDomain_surjective uOrderTet_surjective c

end

section
variable (a : P)

/-! Forgetting the deck coordinate of the actual lifted three-boundary. -/

theorem hurewicz_uOrdTetBoundary t :
    hurewicz (orderCx P) a (uOrdTetBoundary t) = ordTetBoundary t.1.2 := by
  have hs c d :
      Finsupp.mapDomain (univProj (orderCx P) a).onF (c - d) =
        Finsupp.mapDomain (univProj (orderCx P) a).onF c -
          Finsupp.mapDomain (univProj (orderCx P) a).onF d :=
    (Finsupp.lmapDomain ℤ ℤ (univProj (orderCx P) a).onF).map_sub c d
  change Finsupp.mapDomain (univProj (orderCx P) a).onF (uOrdTetBoundary t) = _
  simp only [uOrdTetBoundary, hs, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  rfl

/-- Augmentation commutes with the actual degree-three cellular boundary. -/
theorem hurewicz_uOrdBoundary3 c :
    hurewicz (orderCx P) a (uOrdBoundary3 c) =
      ordBoundary3 (Finsupp.mapDomain (fun t : UOrdTet P a => t.1.2) c) := by
  induction c using Finsupp.induction_linear <;> simp_all [uOrdBoundary3, hurewicz_uOrdTetBoundary, ordBoundary3]

end

variable (S : Set P)

/-! Finite chains and cycles on an actual induced subposet. -/

def ordSubposetIncl : Hom (orderCx S) (orderCx P) :=
  orderCxMap Subtype.val fun _ _ h => h

theorem ordSubposetIncl_onE_injective :
    Function.Injective (ordSubposetIncl S).onE := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e : OrdEdge P => e.1.1) h
  · exact congrArg (fun e : OrdEdge P => e.1.2) h

theorem ordSubposetIncl_onF_injective :
    Function.Injective (ordSubposetIncl S).onF := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun t : OrdTri P => t.1.1) h
  · apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun t : OrdTri P => t.1.2.1) h
    · exact congrArg (fun t : OrdTri P => t.1.2.2) h

/-- A triangle is in the induced subcomplex exactly when its three vertices lie in it. -/
theorem ordSubposetIncl_onF_range t :
    t ∈ Set.range (ordSubposetIncl S).onF ↔
      t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1.1.2, a.1.2.1.2, a.1.2.2.2⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨(⟨t.1.1, ha⟩, ⟨t.1.2.1, hb⟩, ⟨t.1.2.2, hc⟩), t.2⟩,
      Subtype.ext rfl⟩

/-- Every finite chain supported on the actual subcomplex is the image of a finite
chain on that subcomplex. If it is a cycle, its unique lift is a cycle too. -/
theorem exists_ordSubposet_cycle c
    (hs : ∀ t ∈ c.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S)
    (hc : bdry2 (orderCx P) c = 0) :
    ∃ d : OrdTri S →₀ ℤ,
      chain2 (ordSubposetIncl S) d = c ∧ bdry2 (orderCx S) d = 0 := by
  let d := Finsupp.comapDomain (ordSubposetIncl S).onF c
    (ordSubposetIncl_onF_injective S).injOn
  have hd : chain2 (ordSubposetIncl S) d = c :=
    Finsupp.mapDomain_comapDomain _ (ordSubposetIncl_onF_injective S) c
      fun t ht => (ordSubposetIncl_onF_range S t).mpr (hs t ht)
  refine ⟨d, hd, ?_⟩
  apply Finsupp.mapDomain_injective (ordSubposetIncl_onE_injective S)
  change chain1 (ordSubposetIncl S) (bdry2 (orderCx S) d) =
    Finsupp.mapDomain _ 0
  rw [Finsupp.mapDomain_zero, ← bdry2_chain2, hd, hc]

end

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}

namespace IsPosetCover

variable (hf : IsPosetCover f)
include hf

/-! Lifting an actual downward monotone homotopy through a poset covering. -/

/-- A comparability interval lifts inside the specified interval upstairs. -/
theorem exists_interval_lift {a b : P} (hab : a ≤ b) q
    (haq : f a ≤ q) (hqb : q ≤ f b) :
    ∃ c : P, a ≤ c ∧ c ≤ b ∧ f c = q := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a q haq
  obtain ⟨d, ⟨hcd, hfd⟩, _⟩ := hf.up c (f b) (hfc ▸ hqb)
  have hd := hf.up_inj (hac.trans hcd) hab hfd
  grind

def downTransform (g : Q → Q) (hg : ∀ q, g q ≤ q) a :=
  Classical.choose (hf.down a (g (f a)) (hg (f a)))

theorem downTransform_spec g hg a :
    hf.downTransform g hg a ≤ a ∧ f (hf.downTransform g hg a) = g (f a) :=
  (Classical.choose_spec (hf.down a (g (f a)) (hg (f a)))).1

/-- The canonical downward lift is monotone; uniqueness of interval lifts supplies
the comparison between its values, without any choice-coherence hypothesis. -/
theorem downTransform_monotone g (hmono : Monotone g) hg :
    Monotone (hf.downTransform g hg) := by
  intro a b hab
  have ha := hf.downTransform_spec g hg a
  have hb := hf.downTransform_spec g hg b
  obtain ⟨c, hxc, hcb, hfc⟩ := hf.exists_interval_lift (ha.1.trans hab) (g (f b))
    (ha.2 ▸ hmono (hf.mono hab)) (hg (f b))
  have he := hf.down_inj hcb hb.1 (hfc.trans hb.2.symm)
  exact he ▸ hxc

/-- The lifted transformation lies below the identity, exactly as its original does. -/
theorem downTransform_le g hg a :
    hf.downTransform g hg a ≤ a := (hf.downTransform_spec g hg a).1

/-- Canonical lift of an upward order homotopy through an actual poset cover. -/
def upTransform (g : Q → Q) (hg : ∀ q, q ≤ g q) a :=
  Classical.choose (hf.up a (g (f a)) (hg (f a)))

theorem upTransform_spec g hg a :
    a ≤ hf.upTransform g hg a ∧ f (hf.upTransform g hg a) = g (f a) :=
  (Classical.choose_spec (hf.up a (g (f a)) (hg (f a)))).1

theorem upTransform_monotone g (hm : Monotone g) hg :
    Monotone (hf.upTransform g hg) := by
  intro a b hab
  obtain ⟨c, hac, hcb, hfc⟩ := hf.exists_interval_lift
    (hab.trans (hf.upTransform_spec g hg b).1) (g (f a)) (hg (f a))
    (by rw [(hf.upTransform_spec g hg b).2]; exact hm (hf.mono hab))
  have hc := hf.up_inj hac
    (hf.upTransform_spec g hg a).1 (hfc.trans (hf.upTransform_spec g hg a).2.symm)
  exact hc ▸ hcb

theorem le_upTransform g hg a :
    a ≤ hf.upTransform g hg a := (hf.upTransform_spec g hg a).1

theorem upTransform_fixed g hg a
    (ha : g (f a) = f a) : hf.upTransform g hg a = a :=
  hf.up_inj (hf.le_upTransform g hg a) (le_refl a)
    ((hf.upTransform_spec g hg a).2.trans ha)

theorem strictMono : StrictMono f := by
  intro a b h
  apply lt_of_le_of_ne (hf.mono h.le)
  intro he
  have hb := hf.up_inj h.le (le_refl a) he.symm
  simp_all

end IsPosetCover

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)

section
variable (g : Q → Q) (hg : ∀ q, g q ≤ q) (b : Q) (hb : ∀ q, g q ≤ b)

/-! The two legs of a contraction lift into the same sheet of a poset cover. -/

/-- Lift the upper leg from the canonical lower lift, rather than independently
choosing a lift of the endpoint. -/
def roofTransform a :=
  Classical.choose (hf.up (hf.downTransform g hg a) b
    ((hf.downTransform_spec g hg a).2 ▸ hb (f a)))

theorem roofTransform_spec a :
    hf.downTransform g hg a ≤ hf.roofTransform g hg b hb a ∧
      f (hf.roofTransform g hg b hb a) = b :=
  (Classical.choose_spec (hf.up (hf.downTransform g hg a) b
    ((hf.downTransform_spec g hg a).2 ▸ hb (f a)))).1

/-- Comparable vertices have exactly the same lifted endpoint. -/
theorem roofTransform_comparable_equal (hmono : Monotone g)
    {a a' : P} (haa' : a ≤ a') :
    hf.roofTransform g hg b hb a = hf.roofTransform g hg b hb a' := by
  have ha := hf.roofTransform_spec g hg b hb a
  have ha' := hf.roofTransform_spec g hg b hb a'
  exact hf.up_inj ha.1
    ((hf.downTransform_monotone g hmono hg haa').trans ha'.1)
    (ha.2.trans ha'.2.symm)

theorem roofTransform_monotone (hmono : Monotone g) :
    Monotone (hf.roofTransform g hg b hb) := fun a a' haa' => le_of_eq (hf.roofTransform_comparable_equal g hg b hb hmono haa')

end

/-- The actual unique lift of a strict edge from a specified actual source vertex. -/
def strictEdgeLiftFrom (e : StrictOrdEdge Q) v (hv : f v = e.1.1) :
    StrictOrdEdge P := by
  let h := hv.symm ▸ e.2.le
  let q := Classical.choose (hf.up v e.1.2 h)
  have hq := (Classical.choose_spec (hf.up v e.1.2 h)).1
  exact ⟨(v, q), lt_of_le_of_ne hq.1 (by
    grind)⟩

theorem strictEdgeLiftFrom_projection e v hv :
    (strictOrderCxMap f hf.strictMono).onE (hf.strictEdgeLiftFrom e v hv) = e := by
  apply Subtype.ext
  apply Prod.ext hv <;> exact (Classical.choose_spec (hf.up v e.1.2 (hv.symm ▸ e.2.le))).1.2

theorem strictEdgeLiftFrom_unique e v hv
    r (hr : (strictOrderCxMap f hf.strictMono).onE r = e)
    (hs : r.1.1 = v) : r = hf.strictEdgeLiftFrom e v hv := by
  apply Subtype.ext
  apply Prod.ext hs
  have hp := congrArg (fun s : StrictOrdEdge Q => s.1.2)
    (hr.trans (hf.strictEdgeLiftFrom_projection e v hv).symm)
  exact hf.up_inj (hs ▸ r.2.le) (hf.strictEdgeLiftFrom e v hv).2.le hp

/-- The actual unique lift of a strict edge to a specified actual target vertex. -/
def strictEdgeLiftTo (e : StrictOrdEdge Q) v (hv : f v = e.1.2) :
    StrictOrdEdge P := by
  let h := hv.symm ▸ e.2.le
  let q := Classical.choose (hf.down v e.1.1 h)
  have hq := (Classical.choose_spec (hf.down v e.1.1 h)).1
  exact ⟨(q, v), lt_of_le_of_ne hq.1 (by
    grind)⟩

theorem strictEdgeLiftTo_projection e v hv :
    (strictOrderCxMap f hf.strictMono).onE (hf.strictEdgeLiftTo e v hv) = e := by
  apply Subtype.ext
  apply Prod.ext
  · exact (Classical.choose_spec (hf.down v e.1.1 (hv.symm ▸ e.2.le))).1.2
  · exact hv

theorem strictEdgeLiftTo_unique e v hv
    r (hr : (strictOrderCxMap f hf.strictMono).onE r = e)
    (ht : r.1.2 = v) : r = hf.strictEdgeLiftTo e v hv := by
  apply Subtype.ext
  apply Prod.ext
  · have hp := congrArg (fun s : StrictOrdEdge Q => s.1.1)
      (hr.trans (hf.strictEdgeLiftTo_projection e v hv).symm)
    exact hf.down_inj (ht ▸ r.2.le) (hf.strictEdgeLiftTo e v hv).2.le hp
  · exact ht

end

variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [Preorder R] {f : P → Q}
  (hf : IsPosetCover f)

/-! Lift a comparable map from a previously chosen lift, preserving its sheet. -/

def lowerMapLift (a : R → P) (b : R → Q)
    (hab : ∀ x, b x ≤ f (a x)) x :=
  Classical.choose (hf.down (a x) (b x) (hab x))

omit [Preorder R] in
theorem lowerMapLift_spec a b
    hab (x : R) :
    hf.lowerMapLift a b hab x ≤ a x ∧ f (hf.lowerMapLift a b hab x) = b x :=
  (Classical.choose_spec (hf.down (a x) (b x) (hab x))).1

theorem lowerMapLift_monotone a (b : R → Q)
    (ha : Monotone a) (hb : Monotone b) hab :
    Monotone (hf.lowerMapLift a b hab) := by
  intro x y hxy
  have hx := hf.lowerMapLift_spec a b hab x
  have hy := hf.lowerMapLift_spec a b hab y
  obtain ⟨c, hxc, hcy, hfc⟩ := hf.exists_interval_lift (hx.1.trans (ha hxy)) (b y)
    (hx.2 ▸ hb hxy) (hab y)
  have he := hf.down_inj hcy hy.1 (hfc.trans hy.2.symm)
  exact he ▸ hxc

def upperMapLift (a : R → P) (b : R → Q)
    (hab : ∀ x, f (a x) ≤ b x) x :=
  Classical.choose (hf.up (a x) (b x) (hab x))

omit [Preorder R] in
theorem upperMapLift_spec a b
    hab (x : R) :
    a x ≤ hf.upperMapLift a b hab x ∧ f (hf.upperMapLift a b hab x) = b x :=
  (Classical.choose_spec (hf.up (a x) (b x) (hab x))).1

theorem upperMapLift_monotone a (b : R → Q)
    (ha : Monotone a) (hb : Monotone b) hab :
    Monotone (hf.upperMapLift a b hab) := by
  intro x y hxy
  have hx := hf.upperMapLift_spec a b hab x
  have hy := hf.upperMapLift_spec a b hab y
  obtain ⟨c, hxc, hcy, hfc⟩ := hf.exists_interval_lift ((ha hxy).trans hy.1) (b x)
    (hab x) (hy.2 ▸ hb hxy)
  have he := hf.up_inj hxc hx.1 (hfc.trans hx.2.symm)
  exact he ▸ hcy

/-- A constant endpoint lifts to a map constant on every comparability component. -/
theorem upperMapLift_constant_comparable a (ha : Monotone a)
    b hab {x y : R} (hxy : x ≤ y) :
    hf.upperMapLift a (fun _ => b) hab x = hf.upperMapLift a (fun _ => b) hab y := by
  have hx := hf.upperMapLift_spec a (fun _ => b) hab x
  have hy := hf.upperMapLift_spec a (fun _ => b) hab y
  exact hf.up_inj hx.1 ((ha hxy).trans hy.1) (hx.2.trans hy.2.symm)

include hf in
/-- Relabelling the base by an order isomorphism preserves actual interval lifting. -/
theorem postcomp_orderIso {S : Type u} [PartialOrder S] (e : Q ≃o S) :
    IsPosetCover fun x => e (f x) := by
  refine ⟨e.monotone.comp hf.mono, e.surjective.comp hf.surj, ?_, ?_⟩
  · intro a q h
    obtain ⟨b, hb, huniq⟩ := hf.up a (e.symm q) (by
      simpa only [e.symm_apply_apply] using e.symm.monotone h)
    refine ⟨b, ⟨hb.1, by rw [hb.2, e.apply_symm_apply]⟩, ?_⟩
    grind [e.symm_apply_apply]
  · intro a q h
    obtain ⟨b, hb, huniq⟩ := hf.down a (e.symm q) (by
      simpa only [e.symm_apply_apply] using e.symm.monotone h)
    refine ⟨b, ⟨hb.1, by rw [hb.2, e.apply_symm_apply]⟩, ?_⟩
    grind [e.symm_apply_apply]

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P → Q) (S : Set Q)

/-! A poset covering restricts to the actual preimage of any induced subposet. -/

def posetCoverRestriction : {p : P // f p ∈ S} → S := fun p => ⟨f p.1, p.2⟩

theorem IsPosetCover.restriction (hf : IsPosetCover f) :
    IsPosetCover (posetCoverRestriction f S) := by
  refine ⟨fun _ _ h => hf.mono h, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨p, hp⟩ := hf.surj q.1
    refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
    rw [hp]
    exact q.2
  · intro a q h
    obtain ⟨b, ⟨hab, hfb⟩, huniq⟩ := hf.up a.1 q.1 h
    have hb : f b ∈ S := by rw [hfb]; exact q.2
    refine ⟨⟨b, hb⟩, ⟨hab, Subtype.ext hfb⟩, ?_⟩
    intro c hc
    exact Subtype.ext (huniq c.1 ⟨hc.1, congrArg Subtype.val hc.2⟩)
  · intro a q h
    obtain ⟨b, ⟨hba, hfb⟩, huniq⟩ := hf.down a.1 q.1 h
    have hb : f b ∈ S := by rw [hfb]; exact q.2
    refine ⟨⟨b, hb⟩, ⟨hba, Subtype.ext hfb⟩, ?_⟩
    intro c hc
    exact Subtype.ext (huniq c.1 ⟨hc.1, congrArg Subtype.val hc.2⟩)

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover

/-! Actual interval-covering maps remain covering maps after an order isomorphism. -/

variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R] {f : P → Q} in
theorem postcompose_orderIso (hf : IsPosetCover f) (e : Q ≃o R) :
    IsPosetCover fun p => e (f p) where
  mono := e.monotone.comp hf.mono
  surj := e.surjective.comp hf.surj
  up a r har := by
    have ha : f a ≤ e.symm r := by
      simpa using e.symm.monotone har
    obtain ⟨b, ⟨hab, hfb⟩, hu⟩ := hf.up a (e.symm r) ha
    refine ⟨b, ⟨hab, by simp_all⟩, ?_⟩
    grind [OrderIso.symm_apply_apply]
  down a r hra := by
    have ha : e.symm r ≤ f a := by
      simpa using e.symm.monotone hra
    obtain ⟨b, ⟨hba, hfb⟩, hu⟩ := hf.down a (e.symm r) ha
    refine ⟨b, ⟨hba, by simp_all⟩, ?_⟩
    grind [OrderIso.symm_apply_apply]

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)

/-! A poset covering restricts to the genuine nondegenerate cellular
two-skeleton. -/

def strictMap := strictOrderCxMap f hf.strictMono

theorem strictMap_isCovering : IsCovering hf.strictMap := by
  refine ⟨hf.surj, ?_, ?_⟩
  · intro a
    change P at a
    constructor
    · rintro ⟨⟨e, b⟩, he⟩ ⟨⟨e', b'⟩, he'⟩ hEq
      have hb : b = b' := congrArg (fun g : Germ (strictOrderCx Q) _ => g.val.2) hEq
      subst b'
      have hpair :=
        congrArg (fun g : Germ (strictOrderCx Q) _ => g.val.1.val) hEq
      have h₁ := congrArg Prod.fst hpair
      have h₂ := congrArg Prod.snd hpair
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      cases b with
      | false =>
          have hea : e.val.2 = a := he
          have hea' : e'.val.2 = a := he'
          have hfst := hf.down_inj (a := a)
            (by grind)
            (by grind) h₁
          exact Subtype.ext (Prod.ext hfst (hea.trans hea'.symm))
      | true =>
          have hea : e.val.1 = a := he
          have hea' : e'.val.1 = a := he'
          have hsnd := hf.up_inj (a := a)
            (by grind)
            (by grind) h₂
          exact Subtype.ext (Prod.ext (hea.trans hea'.symm) hsnd)
    · rintro ⟨⟨d, b⟩, hd⟩
      cases b with
      | true =>
          have hfa : f a = d.val.1 := hd.symm
          obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a d.val.2 (by rw [hfa]; exact d.property.le)
          have hac' := lt_of_le_of_ne hac fun he =>
            d.property.ne (hfa.symm.trans ((congrArg f he).trans hfc))
          refine ⟨⟨(⟨(a, c), hac'⟩, true), rfl⟩, ?_⟩
          exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfa hfc)) rfl)
      | false =>
          have hfa : f a = d.val.2 := hd.symm
          obtain ⟨c, ⟨hca, hfc⟩, _⟩ := hf.down a d.val.1 (by rw [hfa]; exact d.property.le)
          have hca' := lt_of_le_of_ne hca fun he =>
            d.property.ne (hfc.symm.trans ((congrArg f he).trans hfa))
          refine ⟨⟨(⟨(c, a), hca'⟩, false), rfl⟩, ?_⟩
          exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfc hfa)) rfl)
  · constructor
    · intro t t' hEq
      have hbase : t.val.1 = t'.val.1 := congrArg (fun z => z.val.2) hEq
      have htri := congrArg (fun z => z.val.1.val) hEq
      have hmid := hf.up_inj t.property.1.le
        (by grind)
        (congrArg (fun z : Q × Q × Q => z.2.1) htri)
      have htop := hf.up_inj (t.property.1.trans t.property.2).le
        (by grind)
        (congrArg (fun z : Q × Q × Q => z.2.2) htri)
      exact Subtype.ext (Prod.ext hbase (Prod.ext hmid htop))
    · rintro ⟨⟨s, a⟩, hs⟩
      change P at a
      have hfa : f a = s.val.1 := hs.symm
      obtain ⟨b, ⟨hab, hfb⟩, _⟩ := hf.up a s.val.2.1 (by grind)
      obtain ⟨c, ⟨hbc, hfc⟩, _⟩ := hf.up b s.val.2.2 (by grind)
      have hab' := lt_of_le_of_ne hab fun he =>
        s.property.1.ne (hfa.symm.trans ((congrArg f he).trans hfb))
      have hbc' := lt_of_le_of_ne hbc fun he =>
        s.property.2.ne (hfb.symm.trans ((congrArg f he).trans hfc))
      refine ⟨⟨(a, b, c), hab', hbc'⟩, ?_⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfa (Prod.ext hfb hfc))) rfl)

end

open CategoryTheory Simplicial in
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q} in
/-- A genuine poset covering preserves the simplicial dimension bound upstairs. -/
theorem realization_hasDimensionLE (hf : IsPosetCover f) d
    [(nerve Q).HasDimensionLE d] : (nerve P).HasDimensionLE d := by
  constructor
  intro n hn
  apply Set.eq_univ_of_forall
  intro s
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
  intro hs
  let t := (nerveMap hf.mono.functor).app _ s
  have ht : t ∈ (nerve Q).nonDegenerate n := by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t).mpr
    exact hf.strictMono.comp
      ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mp hs)
  have hdim := (nerve Q).dim_le_of_nonDegenerate ⟨t, ht⟩ d
  omega

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb

section
variable {P T R : Type u} [PartialOrder P] [PartialOrder R] {S : T → P → Prop}

def coneAdjBaseSet := Set.range (ConeAdj.inc (S := S))

theorem coneAdjBaseSet_down_closed {p q : ConeAdj S}
    (hq : q ∈ coneAdjBaseSet) (hpq : p ≤ q) : p ∈ coneAdjBaseSet := by
  obtain ⟨r, rfl⟩ := hq
  cases p with
  | inl p => exact ⟨p, rfl⟩
  | inr t => exact hpq.elim

def coneAdjBaseOrderIso : coneAdjBaseSet (S := S) ≃o P where
  toFun q := Classical.choose q.2
  invFun p := ⟨ConeAdj.inc p, ⟨p, rfl⟩⟩
  left_inv q := Subtype.ext (Classical.choose_spec q.2)
  right_inv p := Sum.inl.inj (Classical.choose_spec
    (show ConeAdj.inc p ∈ coneAdjBaseSet from ⟨p, rfl⟩))
  map_rel_iff' {q r} := by
    change Classical.choose q.2 ≤ Classical.choose r.2 ↔ q.1 ≤ r.1
    have h : ConeAdj.inc (Classical.choose q.2) ≤
        ConeAdj.inc (S := S) (Classical.choose r.2) ↔ q.1 ≤ r.1 := by
      grind
    exact h

def coneAdjCoverBaseEnd (f : R → ConeAdj S) :
    {r : R // f r ∈ coneAdjBaseSet} → P :=
  fun r => coneAdjBaseOrderIso ⟨f r.1, r.2⟩

theorem coneAdjCoverBaseEnd_isPosetCover (f : R → ConeAdj S) (hf : IsPosetCover f) :
    IsPosetCover (coneAdjCoverBaseEnd f) :=
  (hf.restriction f coneAdjBaseSet).postcompose_orderIso coneAdjBaseOrderIso

omit [PartialOrder R] in
theorem coneAdjCoverBaseEnd_spec (f : R → ConeAdj S)
    r :
    ConeAdj.inc (coneAdjCoverBaseEnd f r) = f r.1 := Classical.choose_spec r.2

end

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! Deleting the whole inverse image of a free face preserves finite chain homology. -/

theorem exists_freeFace_upper_retraction {C : Q → Prop} {s t : Q}
    (ht : C t) (hst : s ≤ t) (hne : t ≠ s)
    (hunique : ∀ x, C x → s ≤ x → x ≠ s → x = t) :
    ∃ r : {x : Q // C x} → {x : Q // C x}, Monotone r ∧
      (∀ x, x ≤ r x) ∧ (∀ x, (r x).1 ≠ s) ∧ (∀ x, x.1 ≠ s → r x = x) := by
  let r : {x : Q // C x} → {x : Q // C x} :=
    fun x => if x.1 = s then ⟨t, ht⟩ else x
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.1 = s
    · by_cases hy : y.1 = s
      · simp [r, hx, hy]
      · have hyt := hunique y.1 y.2 (hx ▸ hxy) hy
        change (r x).1 ≤ (r y).1
        simp only [r, if_pos hx, if_neg hy]
        exact hyt.ge
    · by_cases hy : y.1 = s
      · have hxs : x.1 ≤ s := hy ▸ hxy
        change (r x).1 ≤ (r y).1
        simpa [r, hx, hy] using hxs.trans hst
      · simpa [r, hx, hy] using hxy
  · intro x
    by_cases hx : x.1 = s
    · change x.1 ≤ (r x).1
      simpa [r, hx] using hst
    · simp [r, hx]
  · intro x
    by_cases hx : x.1 = s <;> simp [r, hx, hne]
  · intro x hx
    simp [r, hx]

/-- The retraction is lifted in each sheet, so the full free-face fiber can be
deleted simultaneously even for an infinite or disconnected covering. -/
theorem cover_freeFace_homology {f : P → Q} (hf : IsPosetCover f)
    {C : Q → Prop} {s t : Q} (ht : C t) (hst : s ≤ t) (hne : t ≠ s)
    (hunique : ∀ x, C x → s ≤ x → x ≠ s → x = t) :
    Nerve.AcyclicRelIn (fun p => C (f p)) (fun p => C (f p) ∧ f p ≠ s) ∧
      ∀ n, Nerve.ReflectsBoundsIn (fun p => C (f p)) (fun p => C (f p) ∧ f p ≠ s) n := by
  obtain ⟨r, hr, hir, hav, hfix⟩ := exists_freeFace_upper_retraction ht hst hne hunique
  let hfc := IsPosetCover.restriction f {x | C x} hf
  let ρ := hfc.upTransform r hir
  have hρ := hfc.upTransform_monotone r hr hir
  have hρge := hfc.le_upTransform r hir
  have hbase : ∀ p, C (f (ρ p).1) ∧ f (ρ p).1 ≠ s := by
    intro p
    refine ⟨(ρ p).2, ?_⟩
    have hp := congrArg Subtype.val (hfc.upTransform_spec r hir p).2
    change f (ρ p).1 = (r ⟨f p.1, p.2⟩).1 at hp
    rw [hp]
    exact hav _
  have hρfix : ∀ p, (C (f p.1) ∧ f p.1 ≠ s) → ρ p = p := by
    intro p hp
    apply hfc.upTransform_fixed r hir p
    exact hfix _ hp.2
  have hnonempty : ∃ p, C (f p) := by
    obtain ⟨p, hp⟩ := hf.surj t
    exact ⟨p, hp.symm ▸ ht⟩
  exact ⟨Nerve.acyclicRelIn_of_upper_retraction hnonempty ρ hρ hρge hbase,
    fun n => Nerve.reflectsBoundsIn_of_retraction (fun _ h => h.1) ρ hρ hbase hρfix n⟩

/-! Finite positive-degree fillings for covered posets with a two-leg contraction. -/

variable {f : P → Q} in
theorem strict_oneCycle_cover_roof (hf : IsPosetCover f) g
    (hmono : Monotone g) (hg : ∀ q, g q ≤ q) (b : Q) (hb : ∀ q, g q ≤ b)
    c (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) y = c := strict_oneCycle_boundary_of_roof_collapse
    (hf.downTransform g hg) (hf.roofTransform g hg b hb)
    (hf.downTransform_monotone g hmono hg)
    (hf.roofTransform_monotone g hg b hb hmono)
    (hf.downTransform_le g hg)
    (fun a => (hf.roofTransform_spec g hg b hb a).1)
    (fun {_ _} h => hf.roofTransform_comparable_equal g hg b hb hmono h) c hc

end FiniteChains.Comb

namespace FiniteChains.Davis

/-! Actual finite fillings in lifted attaching intersections. -/

open RACG Mirror Comb in
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [PartialOrder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X} {P : Type u} [PartialOrder P]
  {f : P → Zpos A X M att} in
theorem strict_oneCycle_cover_attaching_intersection (hf : IsPosetCover f)
    w (hw : w ≠ 1)
    c
    (hc : Comb.bdry1 (strictOrderCx {p : P // ZJSet w (f p)}) c = 0) :
    ∃ y : StrictOrdTri {p : P // ZJSet w (f p)} →₀ ℤ,
      Comb.bdry2 (strictOrderCx {p : P // ZJSet w (f p)}) y = c := by
  let S : Set (Zpos A X M att) := {z | ZJSet w z}
  let e := zJSetOrderIso (M := M) (att := att) w
  let g := fun q => e.symm (interRho (e q))
  let b := e.symm (interTop hw)
  have hmono : Monotone g := fun _ _ h =>
    e.symm.monotone (interRho_mono (e.monotone h))
  have hg : ∀ q, g q ≤ q := by
    intro q
    have h := e.symm.monotone (interRho_le (e q))
    simpa only [OrderIso.symm_apply_apply] using h
  have hb := fun q =>
    e.symm.monotone (interRho_le_top hw (e q))
  exact strict_oneCycle_cover_roof (IsPosetCover.restriction f S hf)
    g hmono hg b hb c hc

/-! The actual marked-chamber retraction on covering posets. -/

open RACG Mirror Comb Nerve in
variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [PartialOrder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X} {P : Type u} [PartialOrder P]
  {f : P → Zpos A X M att} in
/-- The actual preimage of a marked chamber in a poset covering is acyclic relative
to the actual preimage of the inserted base. The retraction is constructed by unique
downward interval lifts of the geometric chamber retraction. -/
theorem acyclicRelIn_cover_marked_chamber [Nonempty X] (hf : IsPosetCover f)
    w (hw : M w) :
    AcyclicRelIn (fun p => InZChamber w (f p)) fun p => InZBase (f p) := by
  let S : Set (Zpos A X M att) := {z | InZChamber w z}
  let fc := posetCoverRestriction f S
  have hfc := IsPosetCover.restriction f S hf
  let g : S → S := zChamberRetr hw
  have hgle : ∀ q, g q ≤ q := zChamberRetr_le hw
  let ρ := hfc.downTransform g hgle
  have hmono := hfc.downTransform_monotone g (zChamberRetr_monotone hw) hgle
  have hρle := hfc.downTransform_le g hgle
  have hbase : ∀ q, InZBase (f (ρ q).1) := by
    intro q
    have he := congrArg Subtype.val (hfc.downTransform_spec g hgle q).2
    obtain ⟨x, hx⟩ := zChamberRetr_mem hw (fc q)
    have hb : InZBase (g (fc q)).1 := by
      erw [hx]
      trivial
    change f (ρ q).1 = (g (fc q)).1 at he
    rw [he]
    exact hb
  have hne : ∃ p : P, InZChamber w (f p) := by
    let x : X := Classical.choice inferInstance
    obtain ⟨p, hp⟩ := hf.surj (zNew ⟨w, hw⟩ x)
    refine ⟨p, ?_⟩
    rw [hp]
    rfl
  exact acyclicRelIn_of_retraction hne ρ hmono hρle hbase

end FiniteChains.Davis

namespace FiniteChains.Comb.LocalSystem

open CategoryTheory
variable {P : Type u} [PartialOrder P] (F : P ⥤ Type u)

/-! An actual set-valued local system on a poset gives a poset covering. -/

def Cover := Σ p : P, F.obj p

instance coverPartialOrder : PartialOrder (Cover F) where
  le x y := ∃ h : x.1 ≤ y.1, F.map (homOfLE h) x.2 = y.2
  le_refl x := ⟨le_rfl, by simp⟩
  le_trans x y z hxy hyz := by
    obtain ⟨hxy, hfx⟩ := hxy
    obtain ⟨hyz, hfy⟩ := hyz
    refine ⟨hxy.trans hyz, ?_⟩
    have hh := ConcreteCategory.congr_hom (F.map_comp (homOfLE hxy) (homOfLE hyz)) x.2
    simp_all
  le_antisymm x y hxy hyx := by
    rcases x with ⟨p, x⟩
    rcases y with ⟨q, y⟩
    obtain ⟨hpq, hx⟩ := hxy
    obtain ⟨hqp, _⟩ := hyx
    obtain rfl := le_antisymm hpq hqp
    simp_all

def projection : Cover F → P := Sigma.fst

theorem projection_monotone : Monotone (projection F) := fun _ _ h => h.choose

theorem projection_isPosetCover
    (hF : ∀ {p q : P} (h : p ≤ q), Function.Bijective (F.map (homOfLE h)))
    (hne : ∀ p, Nonempty (F.obj p)) : IsPosetCover (projection F) := by
  refine ⟨projection_monotone F, fun p => ⟨⟨p, Classical.choice (hne p)⟩, rfl⟩, ?_, ?_⟩
  · intro x q hxq
    refine ⟨⟨q, F.map (homOfLE hxq) x.2⟩, ⟨⟨hxq, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨r, y⟩ ⟨⟨hxy, hy⟩, hr⟩
    change r = q at hr
    subst r
    exact congrArg (Sigma.mk q) hy.symm
  · intro x q hqx
    obtain ⟨v, hv⟩ := (hF hqx).2 x.2
    refine ⟨⟨q, v⟩, ⟨⟨hqx, hv⟩, rfl⟩, ?_⟩
    rintro ⟨r, y⟩ ⟨⟨hyx, hy⟩, hr⟩
    change r = q at hr
    subst r
    exact congrArg (Sigma.mk q) ((hF hqx).1 (hy.trans hv.symm))

end FiniteChains.Comb.LocalSystem

namespace FiniteChains.Comb

section
variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R] (f : P → Q)
  (hf : IsPosetCover f) (g : R → Q) (hg : Monotone g)

/-! Actual cellular maps into a pulled-back ordered cover. -/

def strictPullbackOriginal :=
  (orderCxMap (posetPullbackOriginal f g) (posetPullbackOriginal_monotone f g)).comp
    (strictOrderIncl _)

def strictPullbackProjection :=
  strictOrderCxMap (posetPullbackProjection f g) (hf.pullback g hg).strictMono

omit [PartialOrder Q] in
theorem pullback_lt {a b : PosetCoverPullback f g}
    (hp : a.1.1 ≤ b.1.1) (hr : a.1.2 < b.1.2) : a < b := lt_iff_le_not_ge.mpr ⟨⟨hp, hr.le⟩, fun h => (not_le_of_gt hr) h.2⟩

variable {K : Complex2.{u}} (r : Hom K (orderCx P)) (s : Hom K (strictOrderCx R))
  (h : (orderCxMap f hf.mono).comp r =
    (orderCxMap g hg).comp ((strictOrderIncl R).comp s))

def strictPullbackVertex (a : K.V) : PosetCoverPullback f g :=
  ⟨(r.onV a, s.onV a), congrArg (fun k : Hom K (orderCx Q) => k.onV a) h⟩

def strictPullbackEdge (e : K.E) : StrictOrdEdge (PosetCoverPullback f g) := by
  have he := congrArg (fun k : Hom K (orderCx Q) => k.onE e) h
  let a : PosetCoverPullback f g :=
    ⟨((r.onE e).1.1, (s.onE e).1.1), congrArg (fun x : OrdEdge Q => x.1.1) he⟩
  let b : PosetCoverPullback f g :=
    ⟨((r.onE e).1.2, (s.onE e).1.2), congrArg (fun x : OrdEdge Q => x.1.2) he⟩
  exact ⟨(a, b), pullback_lt f g (r.onE e).2 (s.onE e).2⟩

def strictPullbackFace (t : K.F) : StrictOrdTri (PosetCoverPullback f g) := by
  have ht := congrArg (fun k : Hom K (orderCx Q) => k.onF t) h
  let a : PosetCoverPullback f g :=
    ⟨((r.onF t).1.1, (s.onF t).1.1), congrArg (fun x : OrdTri Q => x.1.1) ht⟩
  let b : PosetCoverPullback f g :=
    ⟨((r.onF t).1.2.1, (s.onF t).1.2.1), congrArg (fun x : OrdTri Q => x.1.2.1) ht⟩
  let c : PosetCoverPullback f g :=
    ⟨((r.onF t).1.2.2, (s.onF t).1.2.2), congrArg (fun x : OrdTri Q => x.1.2.2) ht⟩
  exact ⟨(a, b, c), pullback_lt f g (r.onF t).2.1 (s.onF t).2.1,
    pullback_lt f g (r.onF t).2.2 (s.onF t).2.2⟩

theorem strictPullbackEdge_first e :
    (strictPullbackOriginal f g).onE (strictPullbackEdge f hf g hg r s h e) = r.onE e := rfl

theorem strictPullbackEdge_second e :
    (strictPullbackProjection f hf g hg).onE (strictPullbackEdge f hf g hg r s h e) =
      s.onE e := rfl

theorem strictPullbackFace_first t :
    (strictPullbackOriginal f g).onF (strictPullbackFace f hf g hg r s h t) = r.onF t := rfl

theorem strictPullbackFace_second t :
    (strictPullbackProjection f hf g hg).onF (strictPullbackFace f hf g hg r s h t) =
      s.onF t := rfl

theorem list_eq_of_two_maps {A B C : Type*} (p : A → B) (q : A → C)
    (hi : ∀ x y, p x = p y → q x = q y → x = y)
    (l m : List A) (hp : l.map p = m.map p) (hq : l.map q = m.map q) : l = m := by
  induction l generalizing m with
  | nil => simp_all
  | cons x l ih =>
      cases m <;> grind

theorem pullback_germ_ext
    (x y : (strictOrderCx (PosetCoverPullback f g)).E × Bool)
    (hp : ((strictPullbackOriginal f g).onE x.1, x.2) =
      ((strictPullbackOriginal f g).onE y.1, y.2))
    (hq : ((strictPullbackProjection f hf g hg).onE x.1, x.2) =
      ((strictPullbackProjection f hf g hg).onE y.1, y.2)) : x = y := by
  have hb := congrArg (fun e : OrdEdge P × Bool => e.2) hp
  refine Prod.ext ?_ hb
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun e : OrdEdge P × Bool => e.1.1.1) hp)
      (congrArg (fun e : StrictOrdEdge R × Bool => e.1.1.1) hq)
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun e : OrdEdge P × Bool => e.1.1.2) hp)
      (congrArg (fun e : StrictOrdEdge R × Bool => e.1.1.2) hq)

/-- Two genuinely commuting cellular maps produce a cellular map into the
actual ordered fibre product. Its attaching paths follow from both projections. -/
def strictOrderPullbackHom :
    Hom K (strictOrderCx (PosetCoverPullback f g)) where
  onV := strictPullbackVertex f hf g hg r s h
  onE := strictPullbackEdge f hf g hg r s h
  onF := strictPullbackFace f hf g hg r s h
  src_onE e := by
    apply Subtype.ext
    exact Prod.ext (r.src_onE e) (s.src_onE e)
  tgt_onE e := by
    apply Subtype.ext
    exact Prod.ext (r.tgt_onE e) (s.tgt_onE e)
  base_onF t := by
    apply Subtype.ext
    exact Prod.ext (r.base_onF t) (s.base_onF t)
  att_onF t := by
    apply list_eq_of_two_maps
      (fun e => ((strictPullbackOriginal f g).onE e.1, e.2))
      (fun e => ((strictPullbackProjection f hf g hg).onE e.1, e.2))
      (pullback_germ_ext f hf g hg)
    · rw [← (strictPullbackOriginal f g).att_onF]
      simpa [strictPullbackFace_first, List.map_map, Function.comp_def, strictPullbackEdge_first] using r.att_onF t
    · rw [← (strictPullbackProjection f hf g hg).att_onF]
      simpa [strictPullbackFace_second, List.map_map, Function.comp_def, strictPullbackEdge_second] using s.att_onF t

end

section
variable {P : Type u} [PartialOrder P] (S : Set P)

/-! Finite chains and cycles on an actual induced subposet. -/

def strictSubposetIncl : Hom (strictOrderCx S) (strictOrderCx P) :=
  strictOrderCxMap Subtype.val fun _ _ h => h

theorem strictSubposetIncl_onE_injective :
    Function.Injective (strictSubposetIncl S).onE := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e : StrictOrdEdge P => e.1.1) h
  · exact congrArg (fun e : StrictOrdEdge P => e.1.2) h

theorem strictSubposetIncl_onF_injective :
    Function.Injective (strictSubposetIncl S).onF := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun t : StrictOrdTri P => t.1.1) h
  · apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun t : StrictOrdTri P => t.1.2.1) h
    · exact congrArg (fun t : StrictOrdTri P => t.1.2.2) h

/-- A triangle is in the induced subcomplex exactly when its three vertices lie in it. -/
theorem strictSubposetIncl_onF_range t :
    t ∈ Set.range (strictSubposetIncl S).onF ↔
      t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1.1.2, a.1.2.1.2, a.1.2.2.2⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨(⟨t.1.1, ha⟩, ⟨t.1.2.1, hb⟩, ⟨t.1.2.2, hc⟩), t.2⟩,
      Subtype.ext rfl⟩

/-- Every finite chain supported on the actual subcomplex is the image of a finite
chain on that subcomplex. If it is a cycle, its unique lift is a cycle too. -/
theorem exists_strictSubposet_cycle c
    (hs : ∀ t ∈ c.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S)
    (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri S →₀ ℤ,
      chain2 (strictSubposetIncl S) d = c ∧ bdry2 (strictOrderCx S) d = 0 := by
  let d := Finsupp.comapDomain (strictSubposetIncl S).onF c
    (strictSubposetIncl_onF_injective S).injOn
  have hd : chain2 (strictSubposetIncl S) d = c :=
    Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onF_injective S) c
      fun t ht => (strictSubposetIncl_onF_range S t).mpr (hs t ht)
  refine ⟨d, hd, ?_⟩
  apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective S)
  change chain1 (strictSubposetIncl S) (bdry2 (strictOrderCx S) d) =
    Finsupp.mapDomain _ 0
  rw [Finsupp.mapDomain_zero, ← bdry2_chain2, hd, hc]

end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! Normalized strict two-chain maps of actual monotone maps. -/

def normalizedStrictChain2 (f : P → Q) hf :=
  normalizeOrdChain2.comp ((chain2 (orderCxMap f hf)).comp (chain2 (strictOrderIncl P)))

/-- Mapping a weak two-chain and then normalizing agrees with first normalizing its
source and applying the actual normalized strict chain map. -/
theorem normalizeOrdChain2_map (f : P → Q) hf z :
    normalizeOrdChain2 (chain2 (orderCxMap f hf) z) =
      normalizedStrictChain2 f hf (normalizeOrdChain2 z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single t n =>
      obtain ⟨⟨a, b, c⟩, hab, hbc⟩ := t
      by_cases he1 : a = b
      · subst b
        simp [normalizedStrictChain2, chain2, orderCxMap, normalizeOrdChain2,
          normalizeOrdTriangle]
      · by_cases he2 : b = c
        · subst c
          simp [normalizedStrictChain2, chain2, orderCxMap, normalizeOrdChain2,
            normalizeOrdTriangle]
        · have hab' := lt_of_le_of_ne hab he1
          have hbc' := lt_of_le_of_ne hbc he2
          have hs : normalizeOrdChain2
              (Finsupp.single ⟨(a, b, c), hab, hbc⟩ n) =
              Finsupp.single ⟨(a, b, c), hab', hbc'⟩ n := by
            simp [normalizeOrdChain2, normalizeOrdTriangle, hab', hbc']
          erw [hs]
          change normalizeOrdChain2 (Finsupp.mapDomain (orderCxMap f hf).onF
              (Finsupp.single ⟨(a, b, c), hab, hbc⟩ n)) =
            normalizeOrdChain2 (Finsupp.mapDomain (orderCxMap f hf).onF
              (Finsupp.mapDomain (strictOrderIncl P).onF
                (Finsupp.single ⟨(a, b, c), hab', hbc'⟩ n)))
          simp only [Finsupp.mapDomain_single]
          rfl

theorem normalizedStrictChain2_single (f : P → Q) hf
    t n :
    normalizedStrictChain2 f hf (Finsupp.single t n) =
      n • normalizeOrdTriangle ((orderCxMap f hf).onF ((strictOrderIncl P).onF t)) := by
  change normalizeOrdChain2 (Finsupp.mapDomain (orderCxMap f hf).onF
    (Finsupp.mapDomain (strictOrderIncl P).onF (Finsupp.single t n))) = _
  simp

end

section
variable {P : Type u} [PartialOrder P]

/-! Finite strict three-chains witnessing a pointwise order homotopy. -/

theorem strict_cycle_comparable_boundary g h
    hg hh (hgh : ∀ x, g x ≤ h x)
    c (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTet P →₀ ℤ,
      strictOrdBoundary3 y = normalizedStrictChain2 h hh c -
        normalizedStrictChain2 g hg c := by
  let w := chain2 (strictOrderIncl P) c
  have hw : bdry2 (orderCx P) w = 0 := by
    rw [bdry2_chain2, hc, map_zero]
  let p := Nerve.prism g h (ordNerveChain2 w)
  have hp :=
    Nerve.prism_mem_inc hg hh hgh (ordNerveChain2_mem_inc w)
  have hd := (ordNerveChain2_cycle_iff w).mpr hw
  have hb : Nerve.bdry p = Nerve.cmap h (ordNerveChain2 w) -
      Nerve.cmap g (ordNerveChain2 w) := by
    simpa [p, hd] using Nerve.bdry_prism_add_prism_bdry g h (ordNerveChain2 w)
  let b := Nerve.lengthProjection 4 p
  have hbi : b ∈ Nerve.Inc P := Nerve.lengthProjection_mem_inc _ hp
  have hdeg : Nerve.lengthProjection 4 b = b := Nerve.lengthProjection_idempotent ..
  have hy : ordBoundary3 (decodeOrdNerve3 b) =
      chain2 (orderCxMap h hh) w - chain2 (orderCxMap g hg) w := by
    apply ordNerveChain2_injective
    rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hbi, hdeg, map_sub]
    dsimp only [b]
    rw [← Nerve.lengthProjection_bdry, hb, map_sub,
      ← ordNerveChain2_chain2, ← ordNerveChain2_chain2,
      ordNerveChain2_lengthProjection, ordNerveChain2_lengthProjection]
  refine ⟨normalizeOrdChain3 (decodeOrdNerve3 b), ?_⟩
  have hn := congrArg normalizeOrdChain2 hy
  rw [normalizeOrdChain2_ordBoundary3, map_sub] at hn
  exact hn

theorem normalizedStrictChain2_id (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain2 id monotone_id c = c := by
  induction c using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add c d hc hd => simp_all
  | single t n =>
    erw [normalizedStrictChain2_single]
    simp [normalizeOrdTriangle, orderCxMap, strictOrderIncl, t.2.1, t.2.2]

end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- For an actual strict map, the normalized map is its genuine strict cellular chain map. -/
theorem normalizedStrictChain2_eq_strict (f : P → Q) hf
    c :
    normalizedStrictChain2 f hf.monotone c = chain2 (strictOrderCxMap f hf) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    have h01 := hf t.2.1
    have h12 := hf t.2.2
    change normalizeOrdChain2 (Finsupp.mapDomain (orderCxMap f hf.monotone).onF
      (Finsupp.mapDomain (strictOrderIncl P).onF (Finsupp.single t n))) =
      Finsupp.mapDomain (strictOrderCxMap f hf).onF (Finsupp.single t n)
    simp_all [normalizeOrdChain2_single, normalizeOrdTriangle, orderCxMap, strictOrderIncl, strictOrderCxMap]

/-- Actual strict maps commute with genuine normalization of arbitrary finite weak chains. -/
theorem normalizeOrdChain2_strict_map (f : P → Q) hf
    c :
    normalizeOrdChain2 (chain2 (orderCxMap f hf.monotone) c) =
      chain2 (strictOrderCxMap f hf) (normalizeOrdChain2 c) := by
  rw [normalizeOrdChain2_map, normalizedStrictChain2_eq_strict]

end

variable {P : Type u} [PartialOrder P] in
/-- Actual cellular normalization and an actual monotone endomorphism commute
with the genuine two-to-one boundary. -/
theorem bdry2_normalizedStrictChain2 g hg
    c :
    bdry2 (strictOrderCx P) (normalizedStrictChain2 g hg c) =
      normalizedStrictChain1 g hg (bdry2 (strictOrderCx P) c) := by
  change bdry2 (strictOrderCx P)
    (normalizeOrdChain2 (chain2 (orderCxMap g hg) (chain2 (strictOrderIncl P) c))) =
    normalizeOrdChain1 (chain1 (orderCxMap g hg)
      (chain1 (strictOrderIncl P) (bdry2 (strictOrderCx P) c)))
  simp [bdry2_normalizeOrdChain2, bdry2_chain2]

/-! Faithfulness of actual normalized strict maps on retained vertex sets. -/

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] in
/-- A monotone map injective on the vertices supporting a strict two-chain reflects
zero of its actual normalized chain image. -/
theorem normalizedStrictChain2_zero_of_injOn (f : P → Q) hf
    S (hinj : Set.InjOn f S) r
    (hr : ∀ t ∈ r.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S)
    (hz : normalizedStrictChain2 f hf r = 0) : r = 0 := by
  let D := {t : StrictOrdTri P // t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S}
  let incl : D → StrictOrdTri P := Subtype.val
  have hstrict (t : D) : f t.1.1.1 < f t.1.1.2.1 ∧ f t.1.1.2.1 < f t.1.1.2.2 := by
    constructor
    · exact lt_of_le_of_ne (hf t.1.2.1.le)
        fun he => t.1.2.1.ne (hinj t.2.1 t.2.2.1 he)
    · exact lt_of_le_of_ne (hf t.1.2.2.le)
        fun he => t.1.2.2.ne (hinj t.2.2.1 t.2.2.2 he)
  let image : D → StrictOrdTri Q := fun t =>
    ⟨(f t.1.1.1, f t.1.1.2.1, f t.1.1.2.2), hstrict t⟩
  have himage : Function.Injective image := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact hinj a.2.1 b.2.1 (congrArg (fun t : StrictOrdTri Q => t.1.1) he)
    · apply Prod.ext
      · exact hinj a.2.2.1 b.2.2.1 (congrArg (fun t : StrictOrdTri Q => t.1.2.1) he)
      · exact hinj a.2.2.2 b.2.2.2 (congrArg (fun t : StrictOrdTri Q => t.1.2.2) he)
  let z := r.comapDomain incl Subtype.val_injective.injOn
  have hrecon : Finsupp.mapDomain incl z = r := by
    apply Finsupp.mapDomain_comapDomain _ Subtype.val_injective
    intro t ht
    exact ⟨⟨t, hr t ht⟩, rfl⟩
  have hmap w :
      normalizedStrictChain2 f hf (Finsupp.mapDomain incl w) = Finsupp.mapDomain image w := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w z hw hz => simp only [Finsupp.mapDomain_add, map_add, hw, hz]
    | single t n =>
        rw [Finsupp.mapDomain_single, normalizedStrictChain2_single, Finsupp.mapDomain_single]
        have hn : normalizeOrdTriangle ((orderCxMap f hf).onF ((strictOrderIncl P).onF (incl t))) =
            Finsupp.single (image t) 1 := by
          change (if h : f t.1.1.1 < f t.1.1.2.1 ∧ f t.1.1.2.1 < f t.1.1.2.2 then
            Finsupp.single ⟨(f t.1.1.1, f t.1.1.2.1, f t.1.1.2.2), h⟩ 1
            else 0) = Finsupp.single (image t) 1
          rw [dif_pos]
        rw [hn]
        simp
  have hz' : Finsupp.mapDomain image z = 0 := by rw [← hmap, hrecon, hz]
  have he := Finsupp.mapDomain_injective himage (hz'.trans Finsupp.mapDomain_zero.symm)
  rw [← hrecon, he, Finsupp.mapDomain_zero]

section
variable {P : Type u} [PartialOrder P]

/-! Actual finite three-chains for downward order homotopies on two-cycles. -/

def downwardOrdTriangleMap (g : P → P) (hg : Monotone g) : OrdTri P → OrdTri P :=
  fun t => ⟨(g t.1.1, g t.1.2.1, g t.1.2.2), hg t.2.1, hg t.2.2⟩

theorem ordCycle_downward_boundary g hg
    (hgle : ∀ x, g x ≤ x) (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = c -
      Finsupp.mapDomain (downwardOrdTriangleMap g hg) c := by
  let p := Nerve.prism g id (ordNerveChain2 c)
  have hp :=
    Nerve.prism_mem_inc hg monotone_id hgle (ordNerveChain2_mem_inc c)
  have hd := (ordNerveChain2_cycle_iff c).mpr hc
  have hb : Nerve.bdry p = ordNerveChain2 c - Nerve.cmap g (ordNerveChain2 c) := by
    simpa [p, hd] using Nerve.bdry_prism_add_prism_bdry g id (ordNerveChain2 c)
  let b := Nerve.lengthProjection 4 p
  have hbi : b ∈ Nerve.Inc P := Nerve.lengthProjection_mem_inc _ hp
  have hdeg : Nerve.lengthProjection 4 b = b := Nerve.lengthProjection_idempotent ..
  have hbdry : Nerve.bdry b = ordNerveChain2 c -
      Nerve.lengthProjection 3 (Nerve.cmap g (ordNerveChain2 c)) := by
    dsimp only [b]
    rw [← Nerve.lengthProjection_bdry, hb, map_sub, ordNerveChain2_lengthProjection]
  refine ⟨decodeOrdNerve3 b, ?_⟩
  apply ordNerveChain2_injective
  rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hbi, hdeg, map_sub, hbdry]
  rw [← ordNerveChain2_chain2 g hg, ordNerveChain2_lengthProjection]
  rfl

/-! Actual strict cycle fillings from a componentwise downward collapse. -/

theorem normalizedStrictChain2_zero_of_comparable_equal (g : P → P) hg
    (he : ∀ {a b : P}, a ≤ b → g a = g b) c :
    normalizedStrictChain2 g hg c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add c d hc hd => rw [map_add, hc, hd, add_zero]
  | single t n =>
    rw [normalizedStrictChain2_single]
    have ht := he t.2.1.le
    simp [normalizeOrdTriangle, orderCxMap, strictOrderIncl, ht]

/-- A downward monotone map that identifies comparable vertices gives genuine finite
strict three-fillings of all strict two-cycles, even when the poset is disconnected. -/
theorem strict_cycle_boundary_of_downward_collapse g (hg : Monotone g)
    (hle : ∀ x, g x ≤ x) (he : ∀ {a b : P}, a ≤ b → g a = g b)
    c (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = c := by
  let w := chain2 (strictOrderIncl P) c
  have hw : bdry2 (orderCx P) w = 0 := by
    rw [bdry2_chain2, hc, map_zero]
  obtain ⟨y, hy⟩ := ordCycle_downward_boundary g hg hle w hw
  have hn : normalizeOrdChain2 w = c := normalizeOrdChain2_inclusion c
  have hz : normalizeOrdChain2 (Finsupp.mapDomain (downwardOrdTriangleMap g hg) w) = 0 := normalizedStrictChain2_zero_of_comparable_equal g hg he c
  have h := congrArg normalizeOrdChain2 hy
  rw [normalizeOrdChain2_ordBoundary3, map_sub, hn, hz, sub_zero] at h
  exact ⟨normalizeOrdChain3 y, h⟩

end

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-! Genuine strict cycle fillings in arbitrary covers of a lower cone. -/

theorem strict_twoCycle_cover_lower_cone (hf : IsPosetCover f) (b : Q)
    (hb : ∀ q, b ≤ q) c
    (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = c := by
  let g := hf.downTransform (fun _ => b) hb
  have hg := hf.downTransform_monotone _ (fun _ _ _ => le_refl _) hb
  have hgle := hf.downTransform_le _ hb
  have he : ∀ {v w : P}, v ≤ w → g v = g w := by
    intro v w hvw
    have hv := hf.downTransform_spec (fun _ => b) hb v
    have hw := hf.downTransform_spec (fun _ => b) hb w
    exact hf.down_inj (hv.1.trans hvw) hw.1 (hv.2.trans hw.2.symm)
  exact strict_cycle_boundary_of_downward_collapse g hg hgle he c hc

/-! Actual cycle fillings in every cover of a poset with a three-leg contraction. -/

theorem exists_cover_zigzag_contraction (hf : IsPosetCover f)
    l r (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) (b : Q) (hlb : ∀ x, l x ≤ b) :
    ∃ L R E : P → P, Monotone L ∧ Monotone R ∧ Monotone E ∧
      (∀ x, x ≤ R x) ∧ (∀ x, L x ≤ R x) ∧ (∀ x, L x ≤ E x) ∧
      (∀ {x y}, x ≤ y → E x = E y) := by
  let R := hf.upTransform r hir
  have hR := hf.upTransform_monotone r hr hir
  have hlR : ∀ x, l (f x) ≤ f (R x) := by
    intro x
    rw [(hf.upTransform_spec r hir x).2]
    exact hlr (f x)
  let L := hf.lowerMapLift R (l ∘ f) hlR
  have hL := hf.lowerMapLift_monotone R (l ∘ f) hR (hl.comp hf.mono) hlR
  have hLb : ∀ x, f (L x) ≤ b := by
    intro x
    rw [(hf.lowerMapLift_spec R (l ∘ f) hlR x).2]
    exact hlb (f x)
  let E := hf.upperMapLift L (fun _ => b) hLb
  refine ⟨L, R, E, hL, hR,
    hf.upperMapLift_monotone L (fun _ => b) hL (fun _ _ _ => le_refl _) hLb,
    hf.le_upTransform r hir, ?_, ?_, ?_⟩
  · intro x
    exact (hf.lowerMapLift_spec R (l ∘ f) hlR x).1
  · intro x
    exact (hf.upperMapLift_spec L (fun _ => b) hLb x).1
  · intro x y hxy
    exact hf.upperMapLift_constant_comparable L hL b hLb hxy

theorem strict_oneCycle_cover_zigzag (hf : IsPosetCover f)
    l r (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) (b : Q) (hlb : ∀ x, l x ≤ b)
    c (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) d = c := by
  obtain ⟨L, R, E, hL, hR, hE, hiR, hLR, hLE, hconst⟩ :=
    exists_cover_zigzag_contraction hf l r hl hr hir hlr b hlb
  obtain ⟨y, hy⟩ := strict_oneCycle_comparable_boundary id R monotone_id hR hiR c hc
  obtain ⟨z, hz⟩ := strict_oneCycle_comparable_boundary L R hL hR hLR c hc
  obtain ⟨w, hw⟩ := strict_oneCycle_comparable_boundary L E hL hE hLE c hc
  refine ⟨z - y - w, ?_⟩
  rw [map_sub, map_sub, hz, hy, hw, normalizedStrictChain1_id,
    normalizedStrictChain1_zero_of_comparable_equal E hE hconst]
  abel_nf
  simp

theorem strict_twoCycle_cover_zigzag (hf : IsPosetCover f)
    l r (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) (b : Q) (hlb : ∀ x, l x ≤ b)
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 d = c := by
  obtain ⟨L, R, E, hL, hR, hE, hiR, hLR, hLE, hconst⟩ :=
    exists_cover_zigzag_contraction hf l r hl hr hir hlr b hlb
  obtain ⟨y, hy⟩ := strict_cycle_comparable_boundary id R monotone_id hR hiR c hc
  obtain ⟨z, hz⟩ := strict_cycle_comparable_boundary L R hL hR hLR c hc
  obtain ⟨w, hw⟩ := strict_cycle_comparable_boundary L E hL hE hLE c hc
  refine ⟨z - y - w, ?_⟩
  rw [map_sub, map_sub, hz, hy, hw, normalizedStrictChain2_id,
    normalizedStrictChain2_zero_of_comparable_equal E hE hconst]
  abel

end FiniteChains.Comb
