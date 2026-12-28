module

public import RequestProject.StrictOrderNormalizationMaps
public import RequestProject.OrderNerveCellularSingularChains
public import RequestProject.OrderNerveFiniteCoordinates
public import RequestProject.UniversalOrderChainBridge
public import RequestProject.PresPosetConnected

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! The old-block part of the actual quotient universal cover is an actual poset cover. -/
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

def qOldPartOrderIso : {p : Qpos A X att // InQOld p} ≃o QOld A where
  toFun p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | inl c => exact c
    | inr x => exact False.elim hp
  invFun c := ⟨Sum.inl c, trivial⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    cases p <;> aesop
  right_inv c := rfl
  map_rel_iff' := by
    rintro ⟨p, hp⟩ ⟨r, hr⟩
    cases p with
    | inr x => trivial
    | inl c =>
      cases r with
      | inr x => trivial
      | inl d => rfl

abbrev QLiftedOld (a : Qpos A X att) :=
  {p : UOrder (Qpos A X att) a // InQOld (uOrderEnd p)}

def qOldCoverEnd (a : Qpos A X att) (p : QLiftedOld a) : QOld A :=
  qOldPartOrderIso ⟨uOrderEnd p.1, p.2⟩

theorem qOldCoverEnd_spec (a : Qpos A X att) (p : QLiftedOld a) :
    (Sum.inl (qOldCoverEnd a p) : Qpos A X att) = uOrderEnd p.1 :=
  congrArg Subtype.val (qOldPartOrderIso.symm_apply_apply ⟨uOrderEnd p.1, p.2⟩)

variable [Fintype V]

theorem qOldCoverEnd_isPosetCover (x : X) (hx : IsConnected (orderCx X)) :
    IsPosetCover (qOldCoverEnd (qNew (A := A) (att := att) x)) := by
  letI : Nonempty X := ⟨x⟩
  exact (IsPosetCover.restriction
    _ {p | InQOld p}
    (uOrderEnd_isPosetCover (qpos_isConnected_of_zpos (zpos_isConnected hx) : IsConnected (orderCx (Qpos A X att))))).postcomp_orderIso qOldPartOrderIso

end FiniteChains.Davis
namespace FiniteChains.Davis
open Comb
section
/-! The literal signed word and literal edge path around the genus polygon.
The equality is before passing to homotopy or to edge-chain augmentation.
 -/

def commutatorLetterBlock {ι : Type u} (p : ι × ι) : List (ι × Bool) :=
  [(p.1, true), (p.2, true), (p.1, false), (p.2, false)]

def commutatorLetters {ι : Type u} (ps : List (ι × ι)) : List (ι × Bool) :=
  ps.flatMap commutatorLetterBlock

theorem mk_commutatorLetterBlock {ι : Type u} (p : ι × ι) :
    FreeGroup.mk (commutatorLetterBlock p) =
      FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of p.1)⁻¹ * (FreeGroup.of p.2)⁻¹ := by
  rfl

theorem mk_commutatorLetters {ι : Type u} (ps : List (ι × ι)) :
    FreeGroup.mk (commutatorLetters ps) = commWord FreeGroup.of ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      erw [← FreeGroup.mul_mk, mk_commutatorLetterBlock, ih, commWord_cons]

theorem wordPath_commutatorLetters {X : Complex2.{u}} {a : X.V} {ι : Type u}
    (f : ι → Loop X a) (ps : List (ι × ι)) :
    wordPath f (commutatorLetters ps) = surfacePath f ps := by
  induction ps <;> simp_all [commutatorLetterBlock, commutatorLetters, surfacePath]

theorem surfacePath_append {X : Complex2.{u}} {a : X.V} {ι : Type u}
    (f : ι → Loop X a) (ps rs : List (ι × ι)) :
    surfacePath f (ps ++ rs) = surfacePath f ps ++ surfacePath f rs := by
  induction ps <;> simp_all [surfacePath]

theorem surfacePath_eq_flatMap {X : Complex2.{u}} {a : X.V} {ι : Type u}
    (f : ι → Loop X a) (ps : List (ι × ι)) :
    surfacePath f ps = ps.flatMap (fun p =>
      (f p.1).1 ++ (f p.2).1 ++ revPath (f p.1).1 ++ revPath (f p.2).1) := by
  induction ps <;> simp_all [surfacePath]

theorem wordPath_map_letters {X : Complex2.{u}} {a : X.V} {ι κ : Type v}
    (f : κ → Loop X a) (j : ι → κ) (l : List (ι × Bool)) :
    wordPath f (l.map (fun x => (j x.1, x.2))) = wordPath (fun i => f (j i)) l := by
  induction l <;> aesop

namespace Genus
open RACG Mirror PresModel BlockFamily
variable (q : ℕ)

/-- Exactly the four oriented letters of each handle, in polygon order. -/
def genusSurfaceLetters : List ((Fin q × Bool) × Bool) :=
  (finitePairs q).flatMap (fun p =>
    [(p.1, true), (p.2, true), (p.1, false), (p.2, false)])

variable [NeZero q]

def naturalSurfaceLoops (i : ℕ × Bool) : Loop (sdCx (gc q)) (gBase q) :=
  ⟨gSig q i, isPath_gSig q i⟩

theorem naturalSurfaceLoops_block {n : ℕ} (hn : n < q) :
    surfacePath (naturalSurfaceLoops q) [((n, false), (n, true))] = gBlock q n := by
  simp  [surfacePath, (by
    simp  [naturalSurfaceLoops, gSig, Nat.mod_eq_of_lt hn] : (naturalSurfaceLoops q (n, false)).1 = gPath q (8 * n)), (by
    simp  [naturalSurfaceLoops, gSig, Nat.mod_eq_of_lt hn] : (naturalSurfaceLoops q (n, true)).1 = gPath q (8 * n + 2))]
  erw [← gPath_rev_a q hn, ← gPath_rev_b q hn]

/-- Every initial string of complete handle blocks is the actual polygon
boundary prefix, with its original edge order and signs. -/
theorem surfacePath_genPairs_eq_bdPath {n : ℕ} (hn : n ≤ q) :
    surfacePath (naturalSurfaceLoops q) (genPairs n) = bdPath (gc q) (8 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      erw [(by
        simp  [genPairs, List.range_succ] : genPairs (n + 1) = genPairs n ++ [((n, false), (n, true))]), surfacePath_append, ih (by omega),
        naturalSurfaceLoops_block q (by omega), bdPath_block]

/-- The marked free-group word traverses the genuine polygon boundary exactly. -/
theorem genusSurfaceLetters_wordPath :
    wordPath (finiteMarkedLoops q) (genusSurfaceLetters q) = bdPath (gc q) (8 * q) := by
  change wordPath _ (commutatorLetters _) = _
  simp [wordPath_commutatorLetters, (by
    have hreindex : surfacePath (finiteMarkedLoops q) (finitePairs q) =
        surfacePath (naturalSurfaceLoops q) (genPairs q) := by
      simp  [surfacePath_eq_flatMap, finitePairs, genPairs, List.flatMap_map]
      erw [← (List.map_coe_finRange_eq_range ), List.flatMap_map]
      rfl
    simp_all [surfacePath_genPairs_eq_bdPath] : surfacePath (finiteMarkedLoops q) (finitePairs q) = bdPath (gc q) (8 * q))]

variable {I : Type}

/-- The same literal word on the named alphabet; no internal generator occurs. -/
def genusNamedSurfaceLetters : List ((I ⊕ (Fin q × Bool)) × Bool) :=
  (genusSurfaceLetters q).map (fun x => (Sum.inr x.1, x.2))

omit [NeZero q] in
theorem genusNamedSurfaceLetters_mk :
    FreeGroup.mk (genusNamedSurfaceLetters (I := I) q) =
      commWord (fun i : Fin q × Bool => FreeGroup.of (Sum.inr (α := I) i)) (finitePairs q) := by
  erw [← FreeGroup.map.mk, mk_commutatorLetters _, map_commWord]
  rfl

end Genus
end
end FiniteChains.Davis
section
end
