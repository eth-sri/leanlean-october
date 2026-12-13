module

public import RequestProject.Bundle19
public import RequestProject.Bundle20
public import RequestProject.Bundle16
public import RequestProject.Bundle04
public import RequestProject.Bundle12
public import RequestProject.Bundle05
public import RequestProject.Bundle17
public import RequestProject.Bundle13
public import RequestProject.Bundle15
public import RequestProject.Bundle11
public import RequestProject.Bundle18
public import RequestProject.Bundle14
public import RequestProject.Bundle08

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v w

/-! Construct the old-piece cocycle from the actual finite-spine receiver,
then glue it to a base receiver using only the genuine marked readings.
This source is part of the pending reverse-comparison proof.
-/


namespace FiniteChains.Comb.OrdCocycle
open SpanningTree
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
  (T : SpanningTree (orderCx P)) (φ : PresGroup (treeRel T) →* G)

def fromTreeReceiver : OrdCocycle P G where
  val a b := if hab : a ≤ b then φ (wordClass T [ordPos hab]) else 1
  comp := by
    intro a b c hab hbc
    simp only [dif_pos hab, dif_pos hbc, dif_pos (hab.trans hbc)]
    rw [← map_mul, ← wordClass_append]
    exact congrArg φ (wordClass_htpy T (htpy_orderCx_tri hab hbc))

theorem fromTreeReceiver_readGerm e :
    (fromTreeReceiver T φ).readGerm e = φ (wordClass T [e]) := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, side⟩ := e
  cases side
  · change (if h : a ≤ b then φ (wordClass T [ordPos h]) else 1)⁻¹ =
      φ (wordClass T [ordNeg hab])
    rw [dif_pos hab]
    have hr : wordClass T [ordNeg hab] = (wordClass T [ordPos hab])⁻¹ := by
      erw [← QuotientGroup.mk_inv, ← pathWord_revPath]
      rfl
    rw [hr, map_inv]
  · change (if h : a ≤ b then φ (wordClass T [ordPos h]) else 1) = _
    rw [dif_pos hab]
    rfl

theorem fromTreeReceiver_readPath p :
    (fromTreeReceiver T φ).readPath p = φ (wordClass T p) := by
  induction p with
  | nil => simp [wordClass, pathWord_nil]
  | cons e p ih =>
    rw [readPath_cons, fromTreeReceiver_readGerm, ih, ← map_mul, ← wordClass_append]
    rfl

/-- Every actual fundamental-group homomorphism is realized by a cocycle.
The spanning tree is constructed from connectedness and has the prescribed root. -/
theorem exists_of_monodromy (hP : IsConnected (orderCx P)) x
    (ψ : Pi1 (orderCx P) x →* G) :
    ∃ c : OrdCocycle P G, ∀ p : Loop (orderCx P) x,
      c.readPath p.1 = ψ (Pi1.mk p) := by
  obtain ⟨T, hT⟩ := SpanningTree.exists_of_isConnected hP x
  subst x
  refine ⟨fromTreeReceiver T (ψ.comp (SpanningTree.presToPi1 T)), ?_⟩
  intro p
  rw [fromTreeReceiver_readPath]
  change ψ (SpanningTree.presToPi1 T (SpanningTree.pi1ToPres T (Pi1.mk p))) = _
  rw [SpanningTree.presToPi1_pi1ToPres]

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis.Genus
open Mirror Comb
variable (q₀ : ℕ) [NeZero q₀] {G : Type v} [Group G]
  (φ : PresGroup (namedSpinePresentation q₀) →* G)

def oldSpineReceiver :
    Pi1 (orderCx (QOld (cmpRel (GenusVertex q₀)))) (posQCube (gBase q₀)) →* G :=
  φ.comp (namedSpineToOldEquiv q₀).symm.toMonoidHom

theorem oldSpineReceiver_marked (x : Fin q₀ × Bool) :
    oldSpineReceiver q₀ φ
      (Pi1.mk ⟨mapPath (surfCx (cmpRel (GenusVertex q₀)))
        (gSig q₀ (x.1.val, x.2)),
        isPath_mapPath (surfCx _) (isPath_gSig q₀ (x.1.val, x.2))⟩) =
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) := by
  have hm := namedSpineToOld_marked q₀ x
  rw [spineMarkedLoop_toOld_class] at hm
  change φ ((namedSpineToOldEquiv q₀).symm _) = _
  rw [← hm, MulEquiv.symm_apply_apply]

/-- The receiver is carried by an actual cocycle on the old geometric block;
the standard surface loops read the exact distinguished names. -/
theorem exists_oldSpineCocycle :
    ∃ c : OrdCocycle (QOld (cmpRel (GenusVertex q₀))) G,
      (∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q₀)))) (posQCube (gBase q₀)),
        c.readPath p.1 = oldSpineReceiver q₀ φ (Pi1.mk p)) ∧
      ∀ x : Fin q₀ × Bool,
        c.readPath (mapPath (surfCx (cmpRel (GenusVertex q₀)))
          (gSig q₀ (x.1.val, x.2))) =
          φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) := by
  letI : Nonempty (GenusVertex q₀) := ⟨cV (gc q₀) (cyc (8 * q₀) 0)⟩
  obtain ⟨c, hread⟩ := OrdCocycle.exists_of_monodromy isConnected_orderCx_qOld
    (posQCube (gBase q₀))
    (oldSpineReceiver q₀ φ)
  refine ⟨c, hread, ?_⟩
  intro x
  rw [hread ⟨_, isPath_mapPath (surfCx _) (isPath_gSig q₀ (x.1.val, x.2))⟩]
  exact oldSpineReceiver_marked q₀ φ x

/-- Given the actual readings of the base, the reverse receiver extends over
the whole geometric quotient and has the prescribed homomorphism on old loops. -/
theorem exists_quotientReceiver {X : Type} [Preorder X]
    (att : NeSpx (cmpRel (GenusVertex q₀)) →o X) (base : OrdCocycle X G)
    (hbase : ∀ x : Fin q₀ × Bool,
      base.readPath (mapPath (orderCxMap att att.monotone) (gSig q₀ (x.1.val, x.2))) =
        φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x)))) :
    ∃ c : OrdCocycle (Qpos (cmpRel (GenusVertex q₀)) X att) G,
      (∀ x y, c.val (qNew x) (qNew y) = base.val x y) ∧
      c.val (qNew (att (gBase q₀))) (qOldIncl (posQCube (gBase q₀))) = 1 ∧
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q₀)))) (posQCube (gBase q₀)),
        c.readPath (mapPath (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) p.1) =
          oldSpineReceiver q₀ φ (Pi1.mk p) := by
  obtain ⟨old, hread, hmark⟩ := exists_oldSpineCocycle q₀ φ
  obtain ⟨c, hcold, hcbase, hccyl⟩ := exists_quotientCocycle_of_marked q₀ att old base
    (fun x => (hmark x).trans (hbase x).symm)
  refine ⟨c, hcbase, hccyl, ?_⟩
  intro p
  have he : c.comap (qOldIncl (att := att)) qOldIncl_monotone = old :=
    OrdCocycle.eq_of_val_eq hcold
  grind [OrdCocycle.comap_readPath]

variable {A Jr S : Type} (ρ : Jr ⊕ S → FreeGroup A)
  (q : S → ℕ) [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup A)

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis.Genus
open Mirror Comb PresModel
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
  {G : Type v} [Group G] (j : PresGroup ρ →* G)

/-- The receiver on the named base presentation is the original receiver
after the proved elimination of the auxiliary names. -/
def namedBaseReceiver : PresGroup (namedPres ρ q u) →* G :=
  j.comp (SurfaceWordExpansion.elimination ρ u (finitePairs q) hrho)

theorem namedBaseReceiver_marked x :
    namedBaseReceiver ρ q u hrho j (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      j (QuotientGroup.mk (u x)) := by
  change j (QuotientGroup.mk
    (SurfaceWordExpansion.foldNames u (FreeGroup.of (Sum.inr x)))) = _
  simp [SurfaceWordExpansion.foldNames, FreeGroup.lift_apply_of, Sum.elim_inr]

def namedBaseCocycle :
    OrdCocycle (PresPos (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q)
      (namedB (α := α) q) q)) G :=
  (presGroupCocycle (namedPres ρ q u)
    (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)
    (mk_genusNonemptyW _ _ _ _ (namedPres_surface ρ q u))).postcompose
      (namedBaseReceiver ρ q u hrho j)

theorem namedBaseCocycle_marked x :
    (namedBaseCocycle ρ q u hrho j).readPath
      (mapPath (orderCxMap
        (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)
        (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q).monotone)
        (gSig q (x.1.val, x.2))) = j (QuotientGroup.mk (u x)) := by
  let ep := namedPres ρ q u
  let aa := namedA (α := α) q
  let bb := namedB (α := α) q
  let w := genusNonemptyW ep aa bb q
  have hh := (namedBaseCocycle ρ q u hrho j).readPath_htpy
    (genusNonempty_hread ep aa bb q PUnit.unit.{1} (x.1.val, x.2))
  simp at hh
  rw [hh]
  have hl : genusLw aa bb q PUnit.unit.{1} (x.1.val, x.2) = [(Sum.inr x, true)] :=
    namedLw_eq q PUnit.unit x
  rw [hl, namedBaseCocycle, OrdCocycle.postcompose_readPath]
  change namedBaseReceiver ρ q u hrho j
    (reading w (fun a => (QuotientGroup.mk (FreeGroup.of a) : PresGroup ep))
      (presGroup_wordVal_eq_one ep w (mk_genusNonemptyW _ _ _ _ (namedPres_surface ρ q u)))
      (genClass w (Sum.inr x))) = _
  rw [reading_genClass]
  exact namedBaseReceiver_marked ρ q u hrho j x

/-- Concrete gluing over the prescribed word model. All base relators and
the surface comparison are discharged by the original word relation and
the exact distinguished-name agreement, rather than assumed presentations. -/
theorem exists_namedQuotientReceiver
    (φ : PresGroup (namedSpinePresentation q) →* G)
    (hm : ∀ x : Fin q × Bool,
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x))) :
    ∃ c : OrdCocycle (Qpos (cmpRel (GenusVertex q))
        (PresPos (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q))
        (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)) G,
      (∀ x y, c.val (qNew x) (qNew y) = (namedBaseCocycle ρ q u hrho j).val x y) ∧
      c.val
        (qNew (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
          (gBase q))) (qOldIncl (posQCube (gBase q))) = 1 ∧
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q)),
        c.readPath (mapPath
          (orderCxMap (qOldIncl (att := genusNonemptyAtt (namedPres ρ q u)
            (namedA (α := α) q) (namedB (α := α) q) q)) qOldIncl_monotone) p.1) =
          oldSpineReceiver q φ (Pi1.mk p) := by simp_all [exists_quotientReceiver, namedBaseCocycle_marked]

abbrev namedQuotientPos :=
  Qpos (cmpRel (GenusVertex q))
    (PresPos (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q))
    (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)

abbrev namedQuotientBase : namedQuotientPos ρ q u :=
  qNew (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
    (gBase q))

def namedSpineIntoQuotient :
    PresGroup (namedSpinePresentation q) →*
      Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (quotientOldBasedInclusion (gBase q)).comp (namedSpineToOldEquiv q).toMonoidHom

/-- A reverse homomorphism on the actual geometric fundamental group, with
its full action on the named spine and on the base proved simultaneously.
This is stronger than agreement merely on distinguished marked generators. -/
theorem exists_namedQuotientReading
    (φ : PresGroup (namedSpinePresentation q) →* G)
    (hm : ∀ x,
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x))) :
    ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →* G,
      ψ.comp (namedSpineIntoQuotient ρ q u) = φ ∧
      ψ.comp
        (pi1Map (orderCxMap (qNew (att := genusNonemptyAtt (namedPres ρ q u)
          (namedA (α := α) q) (namedB (α := α) q) q)) qNew_monotone)
          (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
            (gBase q))) =
        (namedBaseCocycle ρ q u hrho j).monodromy
          (genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
            (gBase q)) := by
  obtain ⟨c, hb, he, ho⟩ := exists_namedQuotientReceiver ρ q u hrho j φ hm
  refine ⟨c.monodromy (namedQuotientBase ρ q u), ?_, ?_⟩
  · have h := monodromy_quotientOldBasedInclusion (gBase q) c
      (oldSpineReceiver q φ) he ho
    change ((c.monodromy (namedQuotientBase ρ q u)).comp
      (quotientOldBasedInclusion (gBase q))).comp (namedSpineToOldEquiv q).toMonoidHom = φ
    rw [h]
    apply MonoidHom.ext
    intro z
    change φ ((namedSpineToOldEquiv q).symm ((namedSpineToOldEquiv q) z)) = φ z
    rw [MulEquiv.symm_apply_apply]
  · grind [monodromy_quotientBaseInclusion]

end FiniteChains.Davis.Genus

/-! The forward comparison with the actual quotient and its reverse reading.

-/


namespace FiniteChains.Comb
theorem pi1Conj_empty_apply {K : Complex2} (a : K.V) (z : Pi1 K a) :
    pi1Conj (show IsPath K.src K.tgt [] a a from rfl) z = z := by
  refine Quotient.inductionOn z ?_
  intro p
  apply Quotient.sound
  simp [conjLoop]
end FiniteChains.Comb

namespace FiniteChains.Comb.OrdCocycle
variable {P : Type} [Preorder P] {G : Type v} [Group G] {H : Type w} [Group H]

theorem monodromy_baseEq (c : OrdCocycle P G) {a b} h
    z :
    c.monodromy b (pi1BaseEqEquiv h z) = c.monodromy a z := by
  subst b
  rfl

theorem postcompose_monodromy (c : OrdCocycle P G) (φ : G →* H) a :
    (c.postcompose φ).monodromy a = φ.comp (c.monodromy a) := by
  apply MonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro p
  exact postcompose_readPath c φ p.1

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
  {X : Type} [Preorder X] {att : NeSpx A →o X}

theorem quotientOldBasedInclusion_surface (s : NeSpx A)
    (p : Loop (orderCx (NeSpx A)) s) :
    quotientOldBasedInclusion (att := att) s
      (Pi1.mk ⟨mapPath (surfCx A) p.1, isPath_mapPath (surfCx A) p.2⟩) =
      pi1Map (orderCxMap (qNew (att := att)) qNew_monotone) (att s)
        (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p.1,
          isPath_mapPath _ p.2⟩) := by
  let z := pi1Map (orderCxMap (qNew (att := att)) qNew_monotone) (att s)
    (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p.1, isPath_mapPath _ p.2⟩)
  have hpos := isPath_ordPos (qNew_att_le_qOldIncl (att := att) s)
  have hneg := isPath_ordNeg (qNew_att_le_qOldIncl (att := att) s)
  have hnat := htpy_loop_mapPath_le
    (qNew_monotone.comp att.monotone)
    (qOldIncl_monotone.comp posQCube_monotone)
    (fun t => qNew_att_le_qOldIncl (att := att) t) p.2
  have he : pi1Map (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) (posQCube s)
      (Pi1.mk ⟨mapPath (surfCx A) p.1, isPath_mapPath (surfCx A) p.2⟩) =
        pi1Conj hneg z := by
    apply Quotient.sound
    change Htpy (orderCx (Qpos A X att)) (qOldIncl (att := att) (posQCube s))
      (qOldIncl (att := att) (posQCube s)) _ _
    convert hnat using 1 <;>
      simp [conjLoop, mapPath, surfCx, orderCxMap, revGerm, ordNeg, ordPos, List.map_map, Function.comp_def]
  have he' := congrArg (pi1Conj hpos) he
  erw [he', pi1Conj_pi1Conj]
  calc
    pi1Conj (hpos.append hneg) z = pi1Conj (isPath_nil' (qNew (att s))) z :=
      pi1Conj_congr _ _ (htpy_ordPos_ordNeg (qNew_att_le_qOldIncl (att := att) s)) z
    _ = z := pi1Conj_empty_apply _ z

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedBasePos :=
  PresPos (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)

abbrev namedAtt : NeSpx (cmpRel (GenusVertex q)) →o namedBasePos ρ q u :=
  genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q

theorem namedBasePos_isConnected : IsConnected (orderCx (namedBasePos ρ q u)) :=
  genusNonemptyW_isConnected (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q

def namedBaseAlpha : PresGroup (namedPres ρ q u) →*
    Pi1 (orderCx (namedBasePos ρ q u)) (namedAtt ρ q u (gBase q)) :=
  (pi1BaseEqEquiv (genusNonemptyAtt_base (namedPres ρ q u)
    (namedA (α := α) q) (namedB (α := α) q) q).symm).toMonoidHom.comp
      (alphaHomW (namedPres ρ q u)
        (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)
        (mk_genusNonemptyW _ _ _ _ (namedPres_surface ρ q u)))

def namedBaseIntoQuotient : PresGroup (namedPres ρ q u) →*
    Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (pi1Map (orderCxMap (qNew (att := namedAtt ρ q u)) qNew_monotone)
    (namedAtt ρ q u (gBase q))).comp (namedBaseAlpha ρ q u)

def sourceIntoNamedQuotient : PresGroup ρ →*
    Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (namedBaseIntoQuotient ρ q u).comp
    (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho)

theorem namedBaseAlpha_marked x :
    namedBaseAlpha ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      Pi1.mk ⟨mapPath (orderCxMap (namedAtt ρ q u) (namedAtt ρ q u).monotone)
        (gSig q (x.1.val, x.2)),
        isPath_mapPath _ (isPath_gSig q (x.1.val, x.2))⟩ := by
  let w := genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
  let p : Loop (orderCx (namedBasePos ρ q u)) (namedAtt ρ q u (gBase q)) :=
    ⟨genLoop w (Sum.inr x), by
      rw [show namedAtt ρ q u (gBase q) = ptBase w from genusNonemptyAtt_base _ _ _ _]
      exact isPath_genLoop w (Sum.inr x)⟩
  have hp : namedBaseAlpha ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      Pi1.mk p := by
    rw [namedBaseAlpha, MonoidHom.comp_apply, alphaHomW_gen]
    exact pi1BaseEqEquiv_mk _ ⟨genLoop w (Sum.inr x), isPath_genLoop w (Sum.inr x)⟩ p rfl
  rw [hp]
  apply Quotient.sound
  have hh := genusNonempty_hread (namedPres ρ q u) (namedA (α := α) q)
    (namedB (α := α) q) q PUnit.unit.{1} (x.1.val, x.2)
  simp at hh
  have hl : genusLw (namedA (α := α) q) (namedB (α := α) q) q
      PUnit.unit.{1} (x.1.val, x.2) = [(Sum.inr x, true)] := namedLw_eq q PUnit.unit x
  rw [hl] at hh
  change Htpy (orderCx (namedBasePos ρ q u)) (namedAtt ρ q u (gBase q))
    (namedAtt ρ q u (gBase q)) (genLoop w (Sum.inr x))
    (mapPath (orderCxMap (namedAtt ρ q u) (namedAtt ρ q u).monotone)
      (gSig q (x.1.val, x.2)))
  simpa [namedAtt, genusNonemptyAtt_base, wordLoop, letterLoop] using hh.symm

theorem namedSpineIntoQuotient_marked x :
    namedSpineIntoQuotient ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      sourceIntoNamedQuotient ρ q u hrho (QuotientGroup.mk (u x)) := by
  change quotientOldBasedInclusion (att := namedAtt ρ q u) (gBase q)
    (namedSpineToOldEquiv q (QuotientGroup.mk (FreeGroup.of (Sum.inr x)))) = _
  rw [namedSpineToOld_marked, spineMarkedLoop_toOld_class,
    quotientOldBasedInclusion_surface (att := namedAtt ρ q u) (gBase q)
      ⟨gSig q (x.1.val, x.2), isPath_gSig q (x.1.val, x.2)⟩]
  rw [← namedBaseAlpha_marked]
  exact congrArg (namedBaseIntoQuotient ρ q u)
    (SurfaceWordExpansion.name_eq_word ρ u (finitePairs q) x)

theorem namedBaseCocycle_alpha {G : Type} [Group G] (j : PresGroup ρ →* G)
    z :
    (namedBaseCocycle ρ q u hrho j).monodromy (namedAtt ρ q u (gBase q))
      (namedBaseAlpha ρ q u z) = namedBaseReceiver ρ q u hrho j z := by
  rw [namedBaseAlpha, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    OrdCocycle.monodromy_baseEq]
  rw [namedBaseCocycle, OrdCocycle.postcompose_monodromy,
    presGroupCocycle_monodromy, MonoidHom.comp_apply, readingPresW_alphaHomW]

/-- The reverse receiver constructed on Q is a left inverse on the whole
source presentation group, not just on its chosen generators. -/
theorem exists_namedQuotientReading_both {G : Type} [Group G]
    (j : PresGroup ρ →* G) (φ : PresGroup (namedSpinePresentation q) →* G)
    (hm : ∀ x,
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x))) :
    ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →* G,
      ψ.comp (namedSpineIntoQuotient ρ q u) = φ ∧
      ψ.comp (sourceIntoNamedQuotient ρ q u hrho) = j := by
  obtain ⟨ψ, ho, hb⟩ := exists_namedQuotientReading ρ q u hrho j φ hm
  refine ⟨ψ, ho, ?_⟩
  apply MonoidHom.ext
  intro z
  have hh := DFunLike.congr_fun hb
    (namedBaseAlpha ρ q u (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho z))
  erw [show ψ (sourceIntoNamedQuotient ρ q u hrho z) =
    (namedBaseCocycle ρ q u hrho j).monodromy (namedAtt ρ q u (gBase q))
      (namedBaseAlpha ρ q u (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho z))
      from hh]
  rw [namedBaseCocycle_alpha]
  change j (SurfaceWordExpansion.elimination ρ u (finitePairs q) hrho
    (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho z)) = j z
  rw [SurfaceWordExpansion.elimination_inclusion]

section ComparisonMaps
variable {H : Type} [Group H] (j : PresGroup ρ →* H)
  (φ : PresGroup (namedSpinePresentation q) →* H)
  (hm : ∀ x : Fin q × Bool,
    φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x)))

def finiteSpineComparisonFree : FreeGroup (α ⊕ SpinePresentationGen q) →* H :=
  FreeGroup.lift (Sum.elim (fun a => j (QuotientGroup.mk (FreeGroup.of a)))
    (fun z => φ (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))))

theorem finiteSpineComparisonFree_old w :
    finiteSpineComparisonFree ρ q j φ (FreeGroup.map Sum.inl w) =
      j (QuotientGroup.mk w) := by
  have h : (finiteSpineComparisonFree ρ q j φ).comp (FreeGroup.map Sum.inl) =
      j.comp (QuotientGroup.mk' (relSub ρ)) := by
    apply FreeGroup.ext_hom
    intro a
    simp [finiteSpineComparisonFree]
  exact DFunLike.congr_fun h w

include hm in
theorem finiteSpineComparisonFree_substitution (s : PUnit.{1}) :
    ((finiteSpineComparisonFree ρ q j φ).comp
      (blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen q) (fun _ => u) s)).comp
      (FreeGroup.map Sum.swap) = φ.comp (QuotientGroup.mk' (relSub (namedSpinePresentation q))) := by
  apply FreeGroup.ext_hom
  rintro (z | x)
  · simp [finiteSpineComparisonFree]
  · simp [MonoidHom.comp_apply, FreeGroup.map.of, Sum.swap_inr,
      blockSubst_of_inl]
    rw [finiteSpineComparisonFree_old]
    exact (hm x).symm

def finiteSpineComparisonMaps :
    BlockMaps ρ (finiteSpineWordBlock q u) j where
  b _ := finiteSpineComparisonFree ρ q j φ
  mark _ a := by simp [finiteSpineComparisonFree]
  rel s m := by
    have h := DFunLike.congr_fun
      (finiteSpineComparisonFree_substitution ρ q u j φ hm s) (namedSpinePresentation q m)
    change finiteSpineComparisonFree ρ q j φ
      (blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen q) (fun _ => u) s
        (FreeGroup.map Sum.swap (namedSpinePresentation q m))) = 1
    simp only [MonoidHom.comp_apply] at h
    rw [h]
    have hz : (QuotientGroup.mk (namedSpinePresentation q m) :
        PresGroup (namedSpinePresentation q)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨m, rfl⟩)
    change φ (QuotientGroup.mk (namedSpinePresentation q m)) = 1
    rw [hz, map_one]

end ComparisonMaps

def finiteSpineToQuotient :
    PresGroup (substPresF ρ (finiteSpineWordBlock q u)) →*
      Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (finiteSpineComparisonMaps ρ q u (sourceIntoNamedQuotient ρ q u hrho)
    (namedSpineIntoQuotient ρ q u) (namedSpineIntoQuotient_marked ρ q u hrho)).psi

def singleSpineNamedReceiver : PresGroup (namedSpinePresentation q) →*
    PresGroup (substPresF ρ (finiteSpineWordBlock q u)) :=
  familySpineHom ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit

theorem singleSpineNamedReceiver_marked x :
    singleSpineNamedReceiver ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)
        (QuotientGroup.mk (u x)) :=
  familySpineHom_marked ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit x

theorem singleSpineNamedReceiver_internal z :
    singleSpineNamedReceiver ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inl z))) =
      QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩)) := rfl

theorem finiteSpineToQuotient_source :
    (finiteSpineToQuotient ρ q u hrho).comp
      (substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)) =
        sourceIntoNamedQuotient ρ q u hrho :=
  BlockMaps.psi_comp_substHomF _ (finiteSpineWordBlock_filled ρ q u hrho)

theorem finiteSpineToQuotient_internal z :
    finiteSpineToQuotient ρ q u hrho
      (QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩))) =
      namedSpineIntoQuotient ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inl z))) := by
  simp [finiteSpineToQuotient, BlockMaps.psi_mk, FreeGroup.lift_apply_of,
    BlockMaps.gen_inr, finiteSpineComparisonMaps, finiteSpineComparisonFree, Sum.elim_inr]

/-- The same forward comparison transports the entire block receiver,
including its internal generators, to the genuine geometric block map. -/
theorem finiteSpineToQuotient_spine :
    (finiteSpineToQuotient ρ q u hrho).comp (singleSpineNamedReceiver ρ q u) =
      namedSpineIntoQuotient ρ q u := by
  have h : ((finiteSpineToQuotient ρ q u hrho).comp (singleSpineNamedReceiver ρ q u)).comp
      (QuotientGroup.mk' (relSub (namedSpinePresentation q))) =
      (namedSpineIntoQuotient ρ q u).comp
        (QuotientGroup.mk' (relSub (namedSpinePresentation q))) := by
    apply FreeGroup.ext_hom
    rintro (z | x)
    · simp [singleSpineNamedReceiver_internal, finiteSpineToQuotient_internal, QuotientGroup.mk]
    · change finiteSpineToQuotient ρ q u hrho
        (singleSpineNamedReceiver ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x)))) = _
      rw [singleSpineNamedReceiver_marked ρ q u hrho]
      have hs := DFunLike.congr_fun (finiteSpineToQuotient_source ρ q u hrho)
        (QuotientGroup.mk (u x))
      exact hs.trans (namedSpineIntoQuotient_marked ρ q u hrho x).symm
  apply MonoidHom.ext
  intro z
  refine QuotientGroup.induction_on z ?_
  intro w
  exact DFunLike.congr_fun h w

/-- The actual single substituted group has a left inverse to its geometric
comparison. In particular no extra injectivity premise is needed for the map
used to transport the full group-ring coefficients into the universal cover. -/
theorem finiteSpineToQuotient_has_leftInverse :
    ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →*
        PresGroup (substPresF ρ (finiteSpineWordBlock q u)),
      ψ.comp (finiteSpineToQuotient ρ q u hrho) = MonoidHom.id _ := by
  let j := substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)
  let φ := singleSpineNamedReceiver ρ q u
  obtain ⟨ψ, ho, hb⟩ := exists_namedQuotientReading_both ρ q u hrho j φ
    (singleSpineNamedReceiver_marked ρ q u hrho)
  refine ⟨ψ, ?_⟩
  have hfree : ((ψ.comp (finiteSpineToQuotient ρ q u hrho)).comp
      (QuotientGroup.mk' (relSub (substPresF ρ (finiteSpineWordBlock q u))))) =
      QuotientGroup.mk' (relSub (substPresF ρ (finiteSpineWordBlock q u))) := by
    apply FreeGroup.ext_hom
    rintro (a | ⟨s, z⟩)
    · have hs := DFunLike.congr_fun (finiteSpineToQuotient_source ρ q u hrho)
        (QuotientGroup.mk (FreeGroup.of a))
      change ψ (finiteSpineToQuotient ρ q u hrho
        (j (QuotientGroup.mk (FreeGroup.of a)))) = j (QuotientGroup.mk (FreeGroup.of a))
      rw [show finiteSpineToQuotient ρ q u hrho
        (j (QuotientGroup.mk (FreeGroup.of a))) =
        sourceIntoNamedQuotient ρ q u hrho (QuotientGroup.mk (FreeGroup.of a)) from hs]
      exact DFunLike.congr_fun hb (QuotientGroup.mk (FreeGroup.of a))
    · cases s
      change ψ (finiteSpineToQuotient ρ q u hrho
        (QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩)))) = _
      rw [finiteSpineToQuotient_internal]
      calc
        _ = φ (QuotientGroup.mk (FreeGroup.of (Sum.inl z))) :=
          DFunLike.congr_fun ho _
        _ = _ := singleSpineNamedReceiver_internal ρ q u z
  apply MonoidHom.ext
  intro z
  refine QuotientGroup.induction_on z ?_
  intro w
  exact DFunLike.congr_fun hfree w

def finiteSpineCoefficientMap :
    MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))) →+*
      MonoidAlgebra ℤ (Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineToQuotient ρ q u hrho)

/-- A polygon multiple found in the geometric group ring reflects back to
the original substituted group ring. The proved reverse group homomorphism
supplies the coefficient retraction; no flatness of coinvariants is assumed. -/
theorem finiteSpineCoefficientMap_reflect_multiple {I : Type}
    (β γ : I → MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    w
    (hβ : ∀ i, finiteSpineCoefficientMap ρ q u hrho (β i) =
      w * finiteSpineCoefficientMap ρ q u hrho (γ i)) :
    ∃ a,
      ∀ i, β i = a * γ i := by
  obtain ⟨ψ, hψ⟩ := finiteSpineToQuotient_has_leftInverse ρ q u hrho
  let r := MonoidAlgebra.mapDomainRingHom ℤ ψ
  have hr : ∀ z, r (finiteSpineCoefficientMap ρ q u hrho z) = z := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | single g n =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain ψ
        (Finsupp.mapDomain (finiteSpineToQuotient ρ q u hrho) (Finsupp.single g n)) = _
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      have hg := DFunLike.congr_fun hψ g
      tauto
    | _ => simp_all
  refine ⟨r w, ?_⟩
  grind

end FiniteChains.Davis.Genus

/-!
The genuine surface cover under the lifted attaching locus of the named
quotient. Since its attaching map is `gHom ∘ chainMax`, the surface cover is
an actual pullback of the quotient's universal order cover. A unique lower
interval lift gives the sheet-preserving map from the subdivided attaching
locus. Its normalized finite-chain map commutes with the boundary and
preserves the required support on the polygon marking.

Written proof terms; not compiled under the current workflow. This constructs
the forward chain transfer, not an unproved inverse subdivision equivalence.
-/



namespace FiniteChains.Comb

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The normalized one-chain map of a monotone map between different posets. -/
def normalizedChain1To (f : P → Q) (hf : Monotone f) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge Q →₀ ℤ) :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap f hf)).comp (chain1 (strictOrderIncl P)))

end FiniteChains.Comb

namespace FiniteChains.Davis
open Mirror Comb

variable {P X : Type u} [PartialOrder P] [DecidableEq P]
  [PartialOrder X] (g : P →o X)
  (a : Qpos (cmpRel P) X (nerveAtt g))
  (hc : IsConnected (orderCx (Qpos (cmpRel P) X (nerveAtt g))))

/-- The cover of the original cell poset retains actual universal-cover sheets. -/
abbrev AttachingSurfaceCover := PosetCoverPullback
  (uOrderEnd (P := Qpos (cmpRel P) X (nerveAtt g)) (a := a))
  (fun p : P => qNew (att := nerveAtt g) (g p))

abbrev attachingSurfaceProjection : AttachingSurfaceCover g a → P :=
  posetPullbackProjection _ _

include hc in
theorem attachingSurfaceProjection_isPosetCover :
    IsPosetCover (attachingSurfaceProjection g a) :=
  (uOrderEnd_isPosetCover hc).pullback _ (qNew_monotone.comp g.monotone)

theorem qAttachingCoverEnd_monotone :
    Monotone (qAttachingCoverEnd a) := by
  intro p r hpr
  exact qPositiveOldOrderIso.monotone
    (show (⟨uOrderEnd p.1, p.2⟩ : QPositiveOld) ≤ ⟨uOrderEnd r.1, r.2⟩ from
      uOrderEnd_monotone hpr)

theorem qAttachingCoverEnd_oldPoint p :
    qOldIncl (att := nerveAtt g) (posQCube (qAttachingCoverEnd a p)) = uOrderEnd p.1 :=
  congrArg Subtype.val
    (qPositiveOldOrderIso.symm_apply_apply ⟨uOrderEnd p.1, p.2⟩)

theorem attachingSurface_lower_comparison p :
    qNew (att := nerveAtt g) (nerveAtt g (qAttachingCoverEnd a p)) ≤ uOrderEnd p.1 := by grind [qAttachingCoverEnd_oldPoint, qNew_att_le_qOldIncl]

/-- Move to the actual lower base lift in the same universal-cover sheet. -/
def attachingSurfaceLowerLift (p : QLiftedAttaching a) :
    UOrder (Qpos (cmpRel P) X (nerveAtt g)) a :=
  (uOrderEnd_isPosetCover hc).lowerMapLift Subtype.val
    (fun p => qNew (att := nerveAtt g) (nerveAtt g (qAttachingCoverEnd a p)))
    (attachingSurface_lower_comparison g a) p

theorem attachingSurfaceLowerLift_spec p :
    attachingSurfaceLowerLift g a hc p ≤ p.1 ∧
      uOrderEnd (attachingSurfaceLowerLift g a hc p) =
        qNew (att := nerveAtt g) (nerveAtt g (qAttachingCoverEnd a p)) :=
  (uOrderEnd_isPosetCover hc).lowerMapLift_spec _ _ _ p


/-- The actual lifted last-vertex map from the subdivided attaching locus. -/
def attachingToSurfaceCover (p : QLiftedAttaching a) : AttachingSurfaceCover g a :=
  ⟨(attachingSurfaceLowerLift g a hc p, chainMax (qAttachingCoverEnd a p)),
    (attachingSurfaceLowerLift_spec g a hc p).2⟩

theorem attachingToSurfaceCover_monotone :
    Monotone (attachingToSurfaceCover g a hc) := by
  intro p r hpr
  exact ⟨(fun g a hc => (uOrderEnd_isPosetCover hc).lowerMapLift_monotone
        (Subtype.val : QLiftedAttaching a → UOrder (Qpos (cmpRel P) X (nerveAtt g)) a)
        (fun p => qNew (att := nerveAtt g) (nerveAtt g (qAttachingCoverEnd a p)))
        (fun _ _ h => h)
        (qNew_monotone.comp ((nerveAtt g).monotone.comp (qAttachingCoverEnd_monotone g a)))
        (attachingSurface_lower_comparison g a)) g a hc hpr,
    chainMax_monotone (qAttachingCoverEnd_monotone g a hpr)⟩


def attachingSurfaceChain1 : (StrictOrdEdge (QLiftedAttaching a) →₀ ℤ) →ₗ[ℤ]
    (StrictOrdEdge (AttachingSurfaceCover g a) →₀ ℤ) :=
  normalizedChain1To (attachingToSurfaceCover g a hc)
    (attachingToSurfaceCover_monotone g a hc)

/-- The barycentric pullback cover, before applying its last-vertex map. -/
abbrev AttachingSurfaceSubdivision := PosetCoverPullback
  (uOrderEnd (P := Qpos (cmpRel P) X (nerveAtt g)) (a := a))
  (fun σ : NeSpx (cmpRel P) => qNew (att := nerveAtt g) (nerveAtt g σ))




theorem surfaceSubdivision_upper_comparison (p : AttachingSurfaceSubdivision g a) :
    uOrderEnd p.1.1 ≤ qOldIncl (att := nerveAtt g) (posQCube p.1.2) := by grind [qNew_att_le_qOldIncl]

/-- The inverse cover comparison is an actual upper interval lift in the
same sheet, rather than a selected homotopy equivalence of presentations. -/
def surfaceSubdivisionUpperLift (p : AttachingSurfaceSubdivision g a) :
    UOrder (Qpos (cmpRel P) X (nerveAtt g)) a :=
  (uOrderEnd_isPosetCover hc).upperMapLift (fun p => p.1.1)
    (fun p => qOldIncl (att := nerveAtt g) (posQCube p.1.2))
    (surfaceSubdivision_upper_comparison g a) p

theorem surfaceSubdivisionUpperLift_spec p :
    p.1.1 ≤ surfaceSubdivisionUpperLift g a hc p ∧
      uOrderEnd (surfaceSubdivisionUpperLift g a hc p) =
        qOldIncl (att := nerveAtt g) (posQCube p.1.2) :=
  (uOrderEnd_isPosetCover hc).upperMapLift_spec
    (fun p => p.1.1)
    (fun p => qOldIncl (att := nerveAtt g) (posQCube p.1.2))
    (surfaceSubdivision_upper_comparison g a) p


def surfaceSubdivisionToAttaching (p : AttachingSurfaceSubdivision g a) :
    QLiftedAttaching a :=
  ⟨surfaceSubdivisionUpperLift g a hc p, by
    rw [(surfaceSubdivisionUpperLift_spec g a hc p).2]
    exact ⟨trivial, rfl⟩⟩

theorem surfaceSubdivisionToAttaching_monotone :
    Monotone (surfaceSubdivisionToAttaching g a hc) :=
  (by
    apply (uOrderEnd_isPosetCover hc).upperMapLift_monotone
      (fun p : AttachingSurfaceSubdivision g a => p.1.1)
      (fun p => qOldIncl (att := nerveAtt g) (posQCube p.1.2))
      ?_ ?_ (surfaceSubdivision_upper_comparison g a)
    · exact fun _ _ h => h.1
    · intro p r hpr
      exact qOldIncl_monotone (show posQCube p.1.2 ≤ posQCube r.1.2 from
        ⟨hpr.2, fun _ _ => rfl⟩))


end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open Mirror Comb PresModel BlockFamily

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

def namedSurfaceLabel : GenusVertex q →o namedBasePos ρ q u :=
  gHom (w := genusNonemptyW (namedPres ρ q u)
      (namedA (α := α) q) (namedB (α := α) q) q) (j₀ := Sum.inr PUnit.unit)
    (genus_hM (namedA (α := α) q) (namedB (α := α) q) q)
    (genus_hvlab (namedA (α := α) q) (namedB (α := α) q) q)
    (genus_helb (namedA (α := α) q) (namedB (α := α) q) q) (gc q)


theorem namedQuotientPos_isConnected : IsConnected (orderCx (namedQuotientPos ρ q u)) := by
  letI : Nonempty (namedBasePos ρ q u) := ⟨namedAtt ρ q u (gBase q)⟩
  simp [qpos_isConnected_of_zpos, zpos_isConnected, namedBasePos_isConnected]

abbrev NamedSurfaceCover :=
  AttachingSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)

abbrev namedSurfaceProjection : NamedSurfaceCover ρ q u → GenusVertex q :=
  attachingSurfaceProjection (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)

theorem namedSurfaceProjection_isPosetCover : IsPosetCover (namedSurfaceProjection ρ q u) :=
  attachingSurfaceProjection_isPosetCover (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)


abbrev NamedPolygonDeckGroup :=
  Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)

/-- The genuine deck action on the first coordinate of the actual surface
pullback cover; the surface cell itself remains fixed. -/
def namedSurfaceDeck (g : NamedPolygonDeckGroup ρ q u) :
    NamedSurfaceCover ρ q u ≃o NamedSurfaceCover ρ q u where
  toFun p := ⟨(uOrderDeck g p.1.1, p.1.2), (uOrderDeck_end g p.1.1).trans p.2⟩
  invFun p := ⟨(uOrderDeck g⁻¹ p.1.1, p.1.2), (uOrderDeck_end g⁻¹ p.1.1).trans p.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change deckV g⁻¹ (deckV g p.1.1) = p.1.1
      rw [← deckV_mul, inv_mul_cancel, deckV_one]
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change deckV g (deckV g⁻¹ p.1.1) = p.1.1
      rw [← deckV_mul, mul_inv_cancel, deckV_one]
    · rfl
  map_rel_iff' {p r} := by
    exact and_congr (uOrderDeckOrderIso g).map_rel_iff Iff.rfl

@[simp] theorem namedSurfaceDeck_projection g
    p :
    namedSurfaceProjection ρ q u (namedSurfaceDeck ρ q u g p) =
      namedSurfaceProjection ρ q u p := rfl


theorem namedSurfaceDeck_mul g h
    p :
    namedSurfaceDeck ρ q u (g * h) p =
      namedSurfaceDeck ρ q u g (namedSurfaceDeck ρ q u h p) := by
  apply Subtype.ext
  exact Prod.ext (deckV_mul g h p.1.1) rfl

abbrev NamedPolygonPole := PolygonCoverPole (gc q) (namedSurfaceProjection ρ q u)

/-- One actual pole lift, chosen from the proved surjectivity of the actual
surface projection. -/
def namedPolygonPole : NamedPolygonPole ρ q u :=
  ⟨Classical.choose ((namedSurfaceProjection_isPosetCover ρ q u).surj (cC (gc q))),
    Classical.choose_spec ((namedSurfaceProjection_isPosetCover ρ q u).surj (cC (gc q)))⟩

def namedPolygonPoleOrbit (g : NamedPolygonDeckGroup ρ q u) : NamedPolygonPole ρ q u :=
  ⟨namedSurfaceDeck ρ q u g (namedPolygonPole ρ q u).1, (namedPolygonPole ρ q u).2⟩

/-- Regularity applies on the exact original universal-cover endpoint fibre;
the pullback's surface coordinate is fixed at the polygon centre. -/
theorem namedPolygonPoleOrbit_bijective :
    Function.Bijective (namedPolygonPoleOrbit ρ q u) := by
  constructor
  · intro g h he
    have hfirst := congrArg (fun p => p.1.1.1) he
    obtain ⟨d, _, hd⟩ := (isRegular_univProj
      (X := orderCx (namedQuotientPos ρ q u)) (x₀ := namedQuotientBase ρ q u)).simply_transitive
      (namedPolygonPole ρ q u).1.1.1
      (deckV g (namedPolygonPole ρ q u).1.1.1)
      (endV_deckV g (namedPolygonPole ρ q u).1.1.1).symm
    exact (hd g rfl).trans (hd h hfirst.symm).symm
  · intro v
    let v₀ := namedPolygonPole ρ q u
    have hcell := v₀.2.trans v.2.symm
    have hend :=
      v₀.1.2.trans ((congrArg (fun x =>
        qNew (att := namedAtt ρ q u) (namedSurfaceLabel ρ q u x)) hcell).trans v.1.2.symm)
    obtain ⟨g, hg, _⟩ := (isRegular_univProj
      (X := orderCx (namedQuotientPos ρ q u)) (x₀ := namedQuotientBase ρ q u)).simply_transitive
      v₀.1.1.1 v.1.1.1 hend
    refine ⟨g, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hg hcell

/-- The actual quotient fundamental group, rather than any hypothesized block
embedding, indexes the complete pole fibre. -/
def namedPolygonPoleEquiv : NamedPolygonDeckGroup ρ q u ≃ NamedPolygonPole ρ q u :=
  Equiv.ofBijective (namedPolygonPoleOrbit ρ q u) (namedPolygonPoleOrbit_bijective ρ q u)

@[simp] theorem namedPolygonPoleEquiv_apply g :
    (namedPolygonPoleEquiv ρ q u g).1 =
      namedSurfaceDeck ρ q u g (namedPolygonPole ρ q u).1 := rfl




/-- Rebase the actual sheet coordinates at any prescribed actual pole. This
allows the reference pole to be transported from the pre-substitution cover. -/
def namedPolygonPoleEquivAt (v : NamedPolygonPole ρ q u) :
    NamedPolygonDeckGroup ρ q u ≃ NamedPolygonPole ρ q u :=
  (Equiv.mulRight ((namedPolygonPoleEquiv ρ q u).symm v)).trans
    (namedPolygonPoleEquiv ρ q u)

theorem namedPolygonPoleEquivAt_apply v
    g :
    (namedPolygonPoleEquivAt ρ q u v g).1 = namedSurfaceDeck ρ q u g v.1 := by
  erw [namedPolygonPoleEquiv_apply, namedSurfaceDeck_mul]
  have he := congrArg Subtype.val ((namedPolygonPoleEquiv ρ q u).apply_symm_apply v)
  tauto


def namedPolygonCoefficientAt (v : NamedPolygonPole ρ q u)
    (c : StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) :=
  polygonCoverGroupCoefficient (gc q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) (namedPolygonPoleEquivAt ρ q u v).symm c

def namedPolygonFillingAt (v : NamedPolygonPole ρ q u) :
    StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ :=
  polygonCoverFilling (gc q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) v

def namedPolygonMultipleAt (v : NamedPolygonPole ρ q u) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) →ₗ[ℤ]
      (StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun g => chain2
    (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
    (namedPolygonFillingAt ρ q u v))).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- The actual scalar reconstruction can be based at the particular pole
arising from the chosen pre-substitution geometric reference. -/
theorem namedPolygon_reconstruct_at_pole v
    c
    (hrel : PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u) c) :
    c = namedPolygonMultipleAt ρ q u v (namedPolygonCoefficientAt ρ q u v c) :=
  polygonRelative_eq_deck_sum (gc q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) (genus_polygonData q)
    (namedSurfaceDeck ρ q u) (namedSurfaceDeck_projection ρ q u)
    v (namedPolygonPoleEquivAt ρ q u v) (namedPolygonPoleEquivAt_apply ρ q u v) c hrel

end FiniteChains.Davis.Genus

/-!
Reverse comparison for the actual lifted attaching surface. The six-triangle
subdivision and the interval-lift carrier give an explicit old three-boundary
whenever the normalized last-vertex image of a two-cycle is zero. Equal
boundaries and equal polygon images therefore imply equality modulo genuine
old three-boundaries, with no subdivision-equivalence hypothesis.

Written proof terms; not compiled under the current workflow.
-/


namespace FiniteChains.Davis
open Mirror Comb
variable {P X : Type u} [PartialOrder P] [DecidableEq P]
  [PartialOrder X] (g : P →o X)
  (a : Qpos (cmpRel P) X (nerveAtt g))
  (hc : IsConnected (orderCx (Qpos (cmpRel P) X (nerveAtt g))))

/-- Lift an actual simplex in the surface cover to its barycentric pullback.
The top vertex fixes the sheet and all other vertices remain in that sheet. -/
def surfaceBarycentricToSubdivision
    (σ : NeSpx (cmpRel (AttachingSurfaceCover g a))) : AttachingSurfaceSubdivision g a :=
  ⟨((chainMax σ).1.1,
      barycentricMap (attachingSurfaceProjection g a) (posetPullbackProjection_monotone _ _) σ), by
    change uOrderEnd (chainMax σ).1.1 =
      qNew (att := nerveAtt g) (g (chainMax
        (barycentricMap (attachingSurfaceProjection g a)
          (posetPullbackProjection_monotone _ _) σ)))
    erw [chainMax_barycentricMap]
    exact (chainMax σ).2⟩


def surfaceBarycentricReverse : NeSpx (cmpRel (AttachingSurfaceCover g a)) →
    QLiftedAttaching a :=
  (surfaceSubdivisionToAttaching g a hc) ∘ (surfaceBarycentricToSubdivision g a)

theorem surfaceBarycentricReverse_monotone : Monotone (surfaceBarycentricReverse g a hc) :=
  (surfaceSubdivisionToAttaching_monotone g a hc).comp
    ((by
       intro σ τ h
       exact ⟨(chainMax_monotone h).1,
         barycentricMap_monotone _ (posetPullbackProjection_monotone _ _) h⟩))

/-- The reverse subdivision of the last-vertex image is carried by the
original top simplex, inside the OLD attaching cover itself. -/
theorem surfaceBarycentricReverse_le_lastVertex
    (σ : NeSpx (cmpRel (QLiftedAttaching a))) :
    surfaceBarycentricReverse g a hc
      (barycentricMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc) σ) ≤ chainMax σ := by
  let F := attachingToSurfaceCover g a hc
  let hF := attachingToSurfaceCover_monotone g a hc
  let s := surfaceBarycentricToSubdivision g a (barycentricMap F hF σ)
  have hb : s.1.1 = attachingSurfaceLowerLift g a hc (chainMax σ) := by
    change (chainMax (barycentricMap F hF σ)).1.1 = _
    rw [chainMax_barycentricMap]
    rfl
  have hs : s.1.2 ≤ qAttachingCoverEnd a (chainMax σ) := by
    intro p hp
    obtain ⟨d, hd, he⟩ := (@Finset.mem_image _ P (Classical.decEq P) _ _ _).mp hp
    obtain ⟨e, heσ, hed⟩ := Finset.mem_image.mp hd
    subst d
    rw [← he]
    exact (qAttachingCoverEnd_monotone g a (le_chainMax σ heσ))
      (chainMax_mem (qAttachingCoverEnd a e))
  have hsold : qOldIncl (att := nerveAtt g) (posQCube s.1.2) ≤
      uOrderEnd (chainMax σ).1 := by
    rw [← qAttachingCoverEnd_oldPoint g a (chainMax σ)]
    exact qOldIncl_monotone ⟨hs, fun _ _ => rfl⟩
  have hlo : s.1.1 ≤ (chainMax σ).1 := by simp_all [attachingSurfaceLowerLift_spec]
  obtain ⟨v, hvlo, hvhi, hvend⟩ := (uOrderEnd_isPosetCover hc).exists_interval_lift hlo
    (qOldIncl (att := nerveAtt g) (posQCube s.1.2))
    (surfaceSubdivision_upper_comparison g a s) hsold
  have hu := surfaceSubdivisionUpperLift_spec g a hc s
  have heq :=
    (uOrderEnd_isPosetCover hc).up_inj hvlo hu.1 (hvend.trans hu.2.symm)
  aesop

/-- The only kernel of the normalized forward map on actual two-cycles is
made of actual old three-boundaries. All witnesses are finite cellular chains. -/
theorem attachingSurface_normalized_cycle_reflection
    c
    (hcycle : Comb.bdry2 (orderCx (QLiftedAttaching a)) c = 0)
    (hzero : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) c) = 0) :
    ∃ b, ordBoundary3 b = c := by
  let F := attachingToSurfaceCover g a hc
  let hF := attachingToSurfaceCover_monotone g a hc
  let R := surfaceBarycentricReverse g a hc
  let hR := surfaceBarycentricReverse_monotone g a hc
  let H := R ∘ barycentricMap F hF
  have hH := hR.comp (barycentricMap_monotone F hF)
  have hle := surfaceBarycentricReverse_le_lastVertex g a hc
  let s := barycentricChain2 c
  have hsc : Comb.bdry2 (orderCx (NeSpx (cmpRel (QLiftedAttaching a)))) s = 0 := by
    rw [barycentricChain2_boundary, hcycle, map_zero]
  have hnatural : chain2 (orderCxMap H hH) s =
      chain2 (orderCxMap R hR) (barycentricChain2 (chain2 (orderCxMap F hF) c)) := by
    change Finsupp.mapDomain
      ((orderCxMap R hR).onF ∘
        (orderCxMap (barycentricMap F hF) (barycentricMap_monotone F hF)).onF) s = _
    rw [Finsupp.mapDomain_comp]
    rw [show Finsupp.mapDomain
        (orderCxMap (barycentricMap F hF) (barycentricMap_monotone F hF)).onF s =
      barycentricChain2 (chain2 (orderCxMap F hF) c) from
        barycentricChain2_natural F hF c]
    rfl
  have hz : barycentricChain2 (chain2 (orderCxMap F hF) c) = 0 := by
    erw [barycentricChain2_normalization, hzero, map_zero]
  have hHz : chain2 (orderCxMap H hH) s = 0 := by erw [hnatural, hz, map_zero]
  let l := chain2 (orderCxMap (chainMax (P := QLiftedAttaching a)) chainMax_monotone) s
  let p := ordMapPrism2 H chainMax hH chainMax_monotone hle s
  have hp : ordBoundary3 p = l := by
    simpa [hHz, sub_zero] using ordMapPrism_cycle H chainMax hH chainMax_monotone hle s hsc
  have hlc : Comb.bdry2 (orderCx (QLiftedAttaching a)) l = 0 := by
    erw [bdry2_chain2, hsc, map_zero]
  have hln := barycentricChain2_lastVertex c
  refine ⟨ordNormalizationHomotopy2 c - ordNormalizationHomotopy2 l + p, ?_⟩
  erw [map_add, map_sub, ← ordNormalization_cycle_boundary c hcycle,
    ← ordNormalization_cycle_boundary l hlc, hp, hln]
  grind

/-- The reflection in exactly the homogeneous full-nerve interface used by
the old/star gluing theorem. -/
theorem attachingSurface_nerve_cycle_reflection
    c (hinc : c ∈ Nerve.Inc (QLiftedAttaching a))
    (hdegree : Nerve.lengthProjection 3 c = c) (hcycle : Nerve.bdry c = 0)
    (hzero : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 c)) = 0) :
    ∃ b ∈ Nerve.Inc (QLiftedAttaching a), Nerve.bdry b = c := by
  have he :=
    (ordNerveChain2_decode hinc).trans hdegree
  have hcell := (ordNerveChain2_cycle_iff (decodeOrdNerve2 c)).mp (by rw [he, hcycle])
  obtain ⟨b, hb⟩ := attachingSurface_normalized_cycle_reflection g a hc
    (decodeOrdNerve2 c) hcell hzero
  refine ⟨ordNerveChain3 b, ordNerveChain3_mem_inc b, ?_⟩
  rw [← ordNerveChain2_ordBoundary3, hb, he]

theorem attachingSurface_nerve_cycle_reflection_homogeneous
    c (hinc : c ∈ Nerve.Inc (QLiftedAttaching a))
    (hdegree : Nerve.lengthProjection 3 c = c) (hcycle : Nerve.bdry c = 0)
    (hzero : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 c)) = 0) :
    ∃ b ∈ Nerve.Inc (QLiftedAttaching a),
      Nerve.lengthProjection 4 b = b ∧ Nerve.bdry b = c := by
  obtain ⟨b, hb, hdb⟩ := attachingSurface_nerve_cycle_reflection g a hc
    c hinc hdegree hcycle hzero
  refine ⟨Nerve.lengthProjection 4 b, Nerve.lengthProjection_mem_inc _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry 3, hdb, hdegree]

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open Mirror PresModel
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

end FiniteChains.Davis.Genus

/-! The received spine cover mapped to the actual named quotient.

-/


namespace FiniteChains.Comb
variable {K Y Z : Complex2}

theorem pi1Map_comp_apply (f : Hom K Y) (g : Hom Y Z) (a : K.V)
    (z : Pi1 K a) :
    pi1Map (g.comp f) a z = pi1Map g (f.onV a) (pi1Map f a z) := by
  refine Quotient.inductionOn z ?_
  intro p
  apply congrArg Pi1.mk
  apply Subtype.ext
  simp [mapPath, Hom.comp, List.map_map, Function.comp_def]

theorem pi1Map_baseEq_apply (f : Hom K Y) {a b : K.V} (h : a = b)
    (z : Pi1 K a) :
    pi1Map f b (pi1BaseEqEquiv h z) =
      pi1BaseEqEquiv (congrArg f.onV h) (pi1Map f a z) := by
  subst b
  rfl

theorem pi1Conj_baseEq_end {a b c : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a c) (h : b = c)
    (hp' : IsPath K.src K.tgt p a b) (z : Pi1 K b) :
    pi1Conj hp (pi1BaseEqEquiv h z) = pi1Conj hp' z := by
  subst c
  rfl

theorem pi1Conj_reverse_cancel {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) (z : Pi1 K b) :
    pi1Conj (isPath_revPath hp) (pi1Conj hp z) = z := by
  rw [pi1Conj_pi1Conj]
  exact (pi1Conj_congr _ (show IsPath K.src K.tgt [] b b from rfl)
    (htpy_revPath_append hp) z).trans
    (pi1Conj_empty_apply b z)

theorem pi1Conj_cancel_reverse {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) (z : Pi1 K a) :
    pi1Conj hp (pi1Conj (isPath_revPath hp) z) = z := by
  rw [pi1Conj_pi1Conj]
  exact (pi1Conj_congr _ (show IsPath K.src K.tgt [] a a from rfl)
    (htpy_append_revPath hp) z).trans
    (pi1Conj_empty_apply a z)

theorem chain1_comp_apply (f : Hom K Y) (g : Hom Y Z) (c : K.E →₀ ℤ) :
    chain1 (g.comp f) c = chain1 g (chain1 f c) := by
  change Finsupp.mapDomain (g.onE ∘ f.onE) c =
    Finsupp.mapDomain g.onE (Finsupp.mapDomain f.onE c)
  rw [Finsupp.mapDomain_comp]

theorem chain2_comp_apply (f : Hom K Y) (g : Hom Y Z) (c : K.F →₀ ℤ) :
    chain2 (g.comp f) c = chain2 g (chain2 f c) := by
  change Finsupp.mapDomain (g.onF ∘ f.onF) c =
    Finsupp.mapDomain g.onF (Finsupp.mapDomain f.onF c)
  rw [Finsupp.mapDomain_comp]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily

variable (q : ℕ) [NeZero q]

def markedSpineToOld : Hom (markedSpineCx q)
    (orderCx (QOld (cmpRel (GenusVertex q)))) :=
  (genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))

theorem markedSpineToOld_root :
    (markedSpineToOld q).onV (markedSpineTree q).root = posQCube (gBase q) := by
  rw [markedSpineTree_root]
  rfl

/-- Naming the marked words does not change the geometric map from the
tree presentation of the connected spine. This identity holds on every word. -/
theorem namedSpineToOld_inclusion z :
    namedSpineToOldEquiv q
      (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z) =
    pi1BaseEqEquiv (markedSpineToOld_root q)
      (pi1Map (markedSpineToOld q) (markedSpineTree q).root
        (SpanningTree.presToPi1 (markedSpineTree q) z)) := by
  have hnamed : (namedSpinePi1Equiv q).symm
      (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z) =
      SpanningTree.presToPi1 (markedSpineTree q) z := by
    change (spinePresentationPi1Equiv q).symm
      ((namedSpineGroupEquiv q).symm ((namedSpineGroupEquiv q) z)) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  change pi1Map (genusSpineToOld q) (spineBase q)
    (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)
      (pi1BaseEqEquiv (markedSpineTree_root q)
        ((namedSpinePi1Equiv q).symm
          (NamedPresentation.inclusion (spinePresentation q)
            (spinePresentationMarkedWord q) z)))) = _
  rw [hnamed]
  erw [← pi1Map_comp_apply (componentIncl (genusSpineCx q) (spineBase q))
    (genusSpineToOld q) (markedSpineBase q)]
  exact pi1Map_baseEq_apply (markedSpineToOld q) (markedSpineTree_root q) _

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def markedSpineToNamedQuotient : Hom (markedSpineCx q)
    (orderCx (namedQuotientPos ρ q u)) :=
  (orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone).comp
    (markedSpineToOld q)

theorem markedSpineToNamedQuotient_root :
    (markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root =
      qOldIncl (att := namedAtt ρ q u) (posQCube (gBase q)) :=
  congrArg (qOldIncl (att := namedAtt ρ q u)) (markedSpineToOld_root q)

def spineQuotientCylinderPath :
    List ((orderCx (namedQuotientPos ρ q u)).E × Bool) :=
  [ordPos (qNew_att_le_qOldIncl (att := namedAtt ρ q u) (gBase q))]

theorem spineQuotientCylinderPath_isPath :
    IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt (spineQuotientCylinderPath q ρ u)
      (namedQuotientBase ρ q u)
      ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) := by
  rw [markedSpineToNamedQuotient_root]
  exact isPath_ordPos (qNew_att_le_qOldIncl (att := namedAtt ρ q u) (gBase q))

/-- The geometric map on all spine words, with the actual cylinder path
accounting for the two different base vertices. -/
theorem namedSpineIntoQuotient_inclusion z :
    namedSpineIntoQuotient ρ q u
      (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z) =
      pi1Conj (spineQuotientCylinderPath_isPath q ρ u)
        (pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root
          (SpanningTree.presToPi1 (markedSpineTree q) z)) := by
  change pi1Conj (isPath_ordPos
      (qNew_att_le_qOldIncl (att := namedAtt ρ q u) (gBase q)))
    (pi1Map (orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone)
      (posQCube (gBase q))
      (namedSpineToOldEquiv q
        (NamedPresentation.inclusion (spinePresentation q)
          (spinePresentationMarkedWord q) z))) = _
  rw [namedSpineToOld_inclusion, pi1Map_baseEq_apply]
  erw [pi1Conj_baseEq_end
    (isPath_ordPos (qNew_att_le_qOldIncl (att := namedAtt ρ q u) (gBase q)))
    (markedSpineToNamedQuotient_root q ρ u)
    (spineQuotientCylinderPath_isPath q ρ u)]
  rw [← pi1Map_comp_apply]
  rfl

abbrev singleReceivedSpineCover : Complex2 :=
  receivedSpineCover ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit

/-- The proved faithful comparison expressed at the old spine base vertex. -/
def finiteSpineOldRootReceiver :
    PresGroup (substPresF ρ (finiteSpineWordBlock q u)) →*
      Pi1 (orderCx (namedQuotientPos ρ q u))
        ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) :=
  (pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))).comp
    (finiteSpineToQuotient ρ q u hrho)

theorem finiteSpineOldRootReceiver_compatible :
    (finiteSpineOldRootReceiver q ρ u hrho).comp
      (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit) =
      (pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root).comp
        (SpanningTree.presToPi1 (markedSpineTree q)) := by
  apply MonoidHom.ext
  intro z
  change pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))
    (finiteSpineToQuotient ρ q u hrho
      (singleSpineNamedReceiver ρ q u
        (NamedPresentation.inclusion (spinePresentation q)
          (spinePresentationMarkedWord q) z))) = _
  have h := DFunLike.congr_fun (finiteSpineToQuotient_spine ρ q u hrho)
    (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z)
  rw [show finiteSpineToQuotient ρ q u hrho
      (singleSpineNamedReceiver ρ q u
        (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z)) =
      namedSpineIntoQuotient ρ q u
        (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z)
      from h]
  rw [namedSpineIntoQuotient_inclusion, pi1Conj_reverse_cancel]
  rfl

/-- A genuine cellular comparison, with compatibility now proved from the
actual substituted presentation instead of required as an extra hypothesis. -/
def receivedSpineToQuotientOldRoot :
    Hom (singleReceivedSpineCover q ρ u)
      (uCover (orderCx (namedQuotientPos ρ q u))
        ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root)) :=
  ReceivedTree.comparison (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
    (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)
    (finiteSpineOldRootReceiver q ρ u hrho)
    (finiteSpineOldRootReceiver_compatible q ρ u hrho)

/-- The comparison now lands at the base vertex used by the old/star
relative filling theorem. The change of base is the actual cylinder path. -/
def receivedSpineToQuotient :
    Hom (singleReceivedSpineCover q ρ u)
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (receivedSpineToQuotientOldRoot q ρ u hrho)

end FiniteChains.Davis.Genus

/-! The actual old-cell correction from spine markings to attaching-surface
markings. 
-/


namespace FiniteChains.Comb
variable {K Y : Complex2}

theorem univLift_pathChain (a : K.V) (f : Hom K Y) (v : UV K a)
    {p : List (K.E × Bool)} {b : K.V}
    (hp : IsPath K.src K.tgt p (endV v) b) :
    chain1 (univLift K f a) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath (mapPath f p) (univLiftV a f v)) := by
  change Finsupp.mapDomain (univLift K f a).onE (pathChain _) = _
  rw [← pathChain_map]
  exact congrArg pathChain (uLiftPath_univLiftV a f p v b hp).symm

theorem uCoverPathTransport_pathChain {a b : K.V} {c : List (K.E × Bool)}
    (hc : IsPath K.src K.tgt c a b) (v : UV K b)
    {p : List (K.E × Bool)} {d : K.V}
    (hp : IsPath K.src K.tgt p (endV v) d) :
    chain1 (uCoverPathTransport hc) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath p ((uCoverPathTransport hc).onV v)) := by
  change Finsupp.mapDomain (uCoverPathTransport hc).onE (pathChain _) = _
  rw [← pathChain_map]
  exact congrArg pathChain (uLiftPath_pathTransportV hc p v d hp).symm

theorem univDeck_pathChain a g v
    {p} {b}
    (hp : IsPath K.src K.tgt p (endV v) b) :
    chain1 ((univDeck K a).cellHom g) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath p (deckV g v)) := by
  change Finsupp.mapDomain ((univDeck K a).cellHom g).onE (pathChain (uLiftPath p v)) = _
  rw [← pathChain_map ((univDeck K a).cellHom g)]
  exact congrArg pathChain (uLiftPath_deckV g p v b hp).symm

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily
variable (q : ℕ) [NeZero q]

abbrev spineOldBase := posQCube (gBase q)
abbrev spineOldCx := orderCx (QOld (cmpRel (GenusVertex q)))

def spineOldMarking (i : Fin q × Bool) : List ((spineOldCx q).E × Bool) :=
  mapPath (genusSpineToOld q) (spineMarkedLoop q i).1

def surfaceOldMarking (i : Fin q × Bool) : List ((spineOldCx q).E × Bool) :=
  mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (i.1.val, i.2))

theorem spineOldMarking_isPath i :
    IsPath (spineOldCx q).src (spineOldCx q).tgt (spineOldMarking q i)
      (spineOldBase q) (spineOldBase q) :=
  isPath_mapPath (genusSpineToOld q) (spineMarkedLoop q i).2

theorem surfaceOldMarking_isPath i :
    IsPath (spineOldCx q).src (spineOldCx q).tgt (surfaceOldMarking q i)
      (spineOldBase q) (spineOldBase q) :=
  isPath_mapPath (surfCx _) (isPath_gSig q (i.1.val, i.2))

theorem exists_spineOldMarkingCorrection i :
    ∃ d : (uCover (spineOldCx q) (spineOldBase q)).F →₀ ℤ,
      Comb.bdry2 _ d =
        pathChain (uLiftPath (spineOldMarking q i) (UV.base _ (spineOldBase q))) -
          pathChain (uLiftPath (surfaceOldMarking q i) (UV.base _ (spineOldBase q))) :=
  (htpy_uLiftPath (c := UV.base (spineOldCx q) (spineOldBase q))
    (spineOldMarking_isPath q i) (spineMarkedLoop_toOld_htpy q i)).exists_boundary

def spineOldMarkingCorrection (i : Fin q × Bool) :
    (uCover (spineOldCx q) (spineOldBase q)).F →₀ ℤ :=
  Classical.choose (exists_spineOldMarkingCorrection q i)

theorem spineOldMarkingCorrection_boundary i :
    Comb.bdry2 _ (spineOldMarkingCorrection q i) =
      pathChain (uLiftPath (spineOldMarking q i) (UV.base _ (spineOldBase q))) -
        pathChain (uLiftPath (surfaceOldMarking q i) (UV.base _ (spineOldBase q))) :=
  Classical.choose_spec (exists_spineOldMarkingCorrection q i)

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def oldIntoNamedQuotient :
    Hom (spineOldCx q) (orderCx (namedQuotientPos ρ q u)) :=
  orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone

theorem oldCylinderPath_isPath :
    IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt (spineQuotientCylinderPath q ρ u)
      (namedQuotientBase ρ q u) ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) :=
  isPath_ordPos (qNew_att_le_qOldIncl (att := namedAtt ρ q u) (gBase q))

def quotientCylinderVertex :
    UV (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  UV.mk ⟨spineQuotientCylinderPath q ρ u, by
    rw [endpt_eq_of_isPath (oldCylinderPath_isPath q ρ u)]
    exact oldCylinderPath_isPath q ρ u⟩

theorem quotientCylinderVertex_end :
    endV (quotientCylinderVertex q ρ u) =
      (oldIntoNamedQuotient q ρ u).onV (spineOldBase q) :=
  endpt_eq_of_isPath (oldCylinderPath_isPath q ρ u)

/-- Every face of this lift is an actual old face of the quotient. -/
def oldCoverToNamedQuotient :
    Hom (uCover (spineOldCx q) (spineOldBase q))
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  (uCoverPathTransport (oldCylinderPath_isPath q ρ u)).comp
    (univLift (spineOldCx q) (oldIntoNamedQuotient q ρ u) (spineOldBase q))

theorem oldCoverToNamedQuotient_pathChain
    {p : List ((spineOldCx q).E × Bool)} (b : (spineOldCx q).V)
    (hp : IsPath (spineOldCx q).src (spineOldCx q).tgt p (spineOldBase q) b) :
    chain1 (oldCoverToNamedQuotient q ρ u)
      (pathChain (uLiftPath p (UV.base (spineOldCx q) (spineOldBase q)))) =
      pathChain (uLiftPath (mapPath (oldIntoNamedQuotient q ρ u) p)
        (quotientCylinderVertex q ρ u)) := by
  rw [oldCoverToNamedQuotient, chain1_comp_apply, univLift_pathChain _ _ _ hp, uCoverPathTransport_pathChain _ _ (isPath_mapPath (oldIntoNamedQuotient q ρ u) hp)]
  congr 2

theorem receivedSpineToQuotient_root
    g :
    (receivedSpineToQuotient q ρ u hrho).onV (g, (markedSpineTree q).root) =
      deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u) := by
  change (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).onV
    (deckV (finiteSpineOldRootReceiver q ρ u hrho g)
      (SpanningTree.mappedTreeReference (markedSpineTree q)
        (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root)) = _
  simp [SpanningTree.mappedTreeReference, SpanningTree.treePath_root,
    mapPath, List.map_nil, extendList_nil]
  rw [uCoverPathTransport_deckV, uCoverPathTransport_base]
  change deckV (pi1Conj (spineQuotientCylinderPath_isPath q ρ u)
    (pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))
      (finiteSpineToQuotient ρ q u hrho g))) (quotientCylinderVertex q ρ u) = _
  rw [pi1Conj_cancel_reverse]

def quotientMarkingCorrection
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ :=
  (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains
    (finiteSpineToQuotient ρ q u hrho g)
    (chain2 (oldCoverToNamedQuotient q ρ u) (spineOldMarkingCorrection q i))

/-- The correction is lifted in the old subcomplex before translation;
its boundary changes exactly the two chosen marking paths. -/
theorem quotientMarkingCorrection_boundary
    g i :
    Comb.bdry2 _ (quotientMarkingCorrection q ρ u hrho g i) =
      pathChain (uLiftPath
        (mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u))) -
      pathChain (uLiftPath
        (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u))) := by
  rw [quotientMarkingCorrection, DeckAction.faceChains_boundary, bdry2_chain2,
    spineOldMarkingCorrection_boundary, map_sub, map_sub]
  rw [oldCoverToNamedQuotient_pathChain q ρ u _ (spineOldMarking_isPath q i),
    oldCoverToNamedQuotient_pathChain q ρ u _ (surfaceOldMarking_isPath q i)]
  have hp : IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt
      (mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q i))
      (endV (quotientCylinderVertex q ρ u))
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
    rw [quotientCylinderVertex_end]
    exact isPath_mapPath _ (spineOldMarking_isPath q i)
  have hs : IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt
      (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i))
      (endV (quotientCylinderVertex q ρ u))
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
    rw [quotientCylinderVertex_end]
    exact isPath_mapPath _ (surfaceOldMarking_isPath q i)
  rw [univDeck_pathChain _ _ _ hp, univDeck_pathChain _ _ _ hs]

def quotientMarkingCorrections :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => quotientMarkingCorrection q ρ u hrho x.1 x.2)

def quotientSpineMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (uLiftPath
    (mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q x.2))
    (deckV (finiteSpineToQuotient ρ q u hrho x.1) (quotientCylinderVertex q ρ u))))

def quotientSurfaceMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (uLiftPath
    (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q x.2))
    (deckV (finiteSpineToQuotient ρ q u hrho x.1) (quotientCylinderVertex q ρ u))))

theorem quotientMarkingCorrections_boundary
    c :
    Comb.bdry2 _ (quotientMarkingCorrections q ρ u hrho c) =
      quotientSpineMarkingChains q ρ u hrho c - quotientSurfaceMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      rw [map_add, map_add, hc, hd, map_add, map_add]
      abel
  | single x n =>
      simp [quotientMarkingCorrections, quotientSpineMarkingChains,
        quotientSurfaceMarkingChains, Finsupp.linearCombination_single, map_smul,
        quotientMarkingCorrection_boundary, smul_sub]

theorem markedSpineToNamedQuotient_marking_path i :
    mapPath (markedSpineToNamedQuotient q ρ u) (treeMarkedSpineLoop q i).1 =
      mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q i) := by
  erw [← mapPath_comp, ← mapPath_comp, markedSpineLoop_inclusion]
  rfl

/-- The abstractly indexed marked chain map agrees exactly with the actual
translated lifted marking paths at the cylinder endpoint. -/
theorem quotientSpineMarkingChains_eq
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    chain1 (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u))
      (ReceivedTree.geometricMarkedChainMap (markedSpineTree q)
        (markedSpineToNamedQuotient q ρ u) (finiteSpineOldRootReceiver q ρ u hrho)
        (treeMarkedSpineLoop q) c) = quotientSpineMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      obtain ⟨g, i⟩ := x
      rw [ReceivedTree.geometricMarkedChainMap, Finsupp.linearCombination_single,
        map_smul, quotientSpineMarkingChains, Finsupp.linearCombination_single]
      apply congrArg (fun z => n • z)
      have hp : IsPath (orderCx (namedQuotientPos ρ q u)).src
          (orderCx (namedQuotientPos ρ q u)).tgt
          (mapPath (markedSpineToNamedQuotient q ρ u) (treeMarkedSpineLoop q i).1)
          (endV (ReceivedTree.receiverVertex (markedSpineTree q)
            (markedSpineToNamedQuotient q ρ u)
            (finiteSpineOldRootReceiver q ρ u hrho) g (markedSpineTree q).root))
          ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) := by
        rw [ReceivedTree.receiverVertex_end]
        exact isPath_mapPath _ (treeMarkedSpineLoop q i).2
      rw [uCoverPathTransport_pathChain _ _ hp, markedSpineToNamedQuotient_marking_path]
      erw [receivedSpineToQuotient_root]

  | _ => simp_all
def quotientCorrectedRelativeChain
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u)))) :
    (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ :=
  chain2 (receivedSpineToQuotient q ρ u hrho)
    (receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β) -
      quotientMarkingCorrections q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i)))

/-- Starting with the actual B2 coordinate equation now gives an actual
old two-chain whose boundary lies on the attaching surface with exactly the
original marked coefficients. No absolute-cycle assumption is added. -/
theorem quotientCorrectedRelativeChain_boundary
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Comb.bdry2 _ (quotientCorrectedRelativeChain q ρ u hrho β) =
      quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) := by
  have hrel : Comb.bdry2 (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))
      (chain2 (receivedSpineToQuotient q ρ u hrho)
        (receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β)) =
      chain1 (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u))
        (ReceivedTree.geometricMarkedChainMap (markedSpineTree q)
          (markedSpineToNamedQuotient q ρ u) (finiteSpineOldRootReceiver q ρ u hrho)
          (treeMarkedSpineLoop q)
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i)))) := by
    rw [receivedSpineToQuotient, chain2_comp_apply, bdry2_chain2]
    apply congrArg (chain1 (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)))
    apply ReceivedTree.comparison_relative_boundary
      (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
      (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)
      (finiteSpineOldRootReceiver q ρ u hrho) (finiteSpineOldRootReceiver_compatible q ρ u hrho)
      (treeMarkedSpineLoop q) (fun i => β (Sum.inr i))
      (receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β)
    intro z
    let βF : NamedSpineRel q → MonoidAlgebra ℤ
        (PresGroup (substPresF ρ (familyFiniteSpineWordBlock (fun _ : PUnit.{1} => q) (fun _ => u)))) := β
    have hwords : familyFiniteSpineWordBlock (fun _ : PUnit.{1} => q) (fun _ => u) = finiteSpineWordBlock q u :=
      funext fun s => by cases s; rfl
    have hz := receivedSpineFaceChain_relative_boundary ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit βF (by
        intro t
        with_reducible
          convert hβ t using 1
          congr
        all_goals first | exact Subsingleton.elim _ _ | (funext m; with_reducible congr 2; all_goals first | exact Subsingleton.elim _ _ | rfl | exact congrArg (substPresF ρ) hwords)) z
    exact hz.trans (Finset.sum_congr rfl fun i _ => congrArg (βF (Sum.inr i) * ·)
      (receivedSpineWordReceiver_coeff ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit (fox z (spinePresentationMarkedWord q i))).symm)
  rw [quotientCorrectedRelativeChain, map_sub, hrel,
    quotientSpineMarkingChains_eq, quotientMarkingCorrections_boundary]
  abel

end FiniteChains.Davis.Genus

/-! The actual quotient correction stays over the old subposet, before and after
deck translation and conversion to nerve chains. Pending final Lean verification.
-/


namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

/-- Actual cover faces whose projected triangle lies in the chosen subposet. -/
def supportedUniversalFaces (S : P → Prop) :
    Submodule ℤ (UF (orderCx P) a →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {t | t.1.2 ∈ ordTriOn S}

theorem mem_supportedUniversalFaces_iff (S : P → Prop)
    (c : UF (orderCx P) a →₀ ℤ) :
    c ∈ supportedUniversalFaces S ↔ ∀ t ∈ c.support, t.1.2 ∈ ordTriOn S := Iff.rfl

theorem chain2_mem_supportedUniversalFaces {K : Complex2.{u}}
    (S : P → Prop) (f : Hom K (uCover (orderCx P) a))
    (hf : ∀ t, (f.onF t).1.2 ∈ ordTriOn S) (c : K.F →₀ ℤ) :
    chain2 f c ∈ supportedUniversalFaces S := by
  apply Finsupp.supported_comap_lmapDomain ℤ ℤ f.onF {t | t.1.2 ∈ ordTriOn S}
  intro t _
  exact hf t

/-- Deck translation changes the sheet and leaves every projected face unchanged. -/
theorem deck_mem_supportedUniversalFaces (S : P → Prop)
    g c
    (hc : c ∈ supportedUniversalFaces S) :
    (univDeck (orderCx P) a).faceChains g c ∈ supportedUniversalFaces S := by
  apply Finsupp.supported_comap_lmapDomain ℤ ℤ (deckF g) {t | t.1.2 ∈ ordTriOn S}
  exact hc

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem receivedSpineToQuotient_face_old t :
    ((receivedSpineToQuotient q ρ u hrho).onF t).1.2 ∈ ordTriOn InQOld := by tauto

theorem receivedSpineToQuotient_chain_old
    (c : (singleReceivedSpineCover q ρ u).F →₀ ℤ) :
    chain2 (receivedSpineToQuotient q ρ u hrho) c ∈ supportedUniversalFaces InQOld :=
  chain2_mem_supportedUniversalFaces InQOld (receivedSpineToQuotient q ρ u hrho)
    (receivedSpineToQuotient_face_old q ρ u hrho) c

theorem oldCoverToNamedQuotient_face_old
    t :
    ((oldCoverToNamedQuotient q ρ u).onF t).1.2 ∈ ordTriOn InQOld := by tauto

theorem oldCoverToNamedQuotient_chain_old
    (c : (uCover (spineOldCx q) (spineOldBase q)).F →₀ ℤ) :
    chain2 (oldCoverToNamedQuotient q ρ u) c ∈ supportedUniversalFaces InQOld :=
  chain2_mem_supportedUniversalFaces InQOld (oldCoverToNamedQuotient q ρ u)
    (oldCoverToNamedQuotient_face_old q ρ u) c

theorem quotientMarkingCorrection_old
    g i :
    quotientMarkingCorrection q ρ u hrho g i ∈ supportedUniversalFaces InQOld :=
  deck_mem_supportedUniversalFaces InQOld (finiteSpineToQuotient ρ q u hrho g)
    (chain2 (oldCoverToNamedQuotient q ρ u) (spineOldMarkingCorrection q i))
    (oldCoverToNamedQuotient_chain_old q ρ u (spineOldMarkingCorrection q i))

theorem quotientMarkingCorrections_old
    c :
    quotientMarkingCorrections q ρ u hrho c ∈ supportedUniversalFaces InQOld := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [quotientMarkingCorrections, Finsupp.linearCombination_single]
      exact Submodule.smul_mem _ n (quotientMarkingCorrection_old q ρ u hrho x.1 x.2)

  | _ => aesop
/-- Both the received faces and the explicit marking correction are supported on old faces. -/
theorem quotientCorrectedRelativeChain_old
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u)))) :
    quotientCorrectedRelativeChain q ρ u hrho β ∈ supportedUniversalFaces InQOld :=
  Submodule.sub_mem _
    (receivedSpineToQuotient_chain_old q ρ u hrho _)
    (quotientMarkingCorrections_old q ρ u hrho _)

theorem quotientCorrectedRelativeChain_face_support
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u)))) :
    ∀ t ∈ (quotientCorrectedRelativeChain q ρ u hrho β).support,
      t.1.2 ∈ ordTriOn InQOld :=
  (mem_supportedUniversalFaces_iff InQOld _).mp
    (quotientCorrectedRelativeChain_old q ρ u hrho β)

def quotientCorrectedRelativeNerveChain
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u)))) :
    Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)) :=
  universalNerveChain2 (quotientCorrectedRelativeChain q ρ u hrho β)

theorem quotientCorrectedRelativeNerveChain_boundary
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Nerve.bdry (quotientCorrectedRelativeNerveChain q ρ u hrho β) =
      universalNerveChain1 (quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i)))) := by
  rw [quotientCorrectedRelativeNerveChain, universalNerveChain2_bdry,
    quotientCorrectedRelativeChain_boundary q ρ u hrho β hβ]

end FiniteChains.Davis.Genus

/-! Lift the actual surface markings to the genuine attaching cover and apply
the relative old-chain filling theorem. Pending final Lean verification.
-/


namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

theorem universalNerveChain1_uOrderHom (c : OrdEdge (UOrder P a) →₀ ℤ) :
    universalNerveChain1 (chain1 uOrderHom c) = ordNerveChain1 c := by
  change ordNerveChain1
    (Finsupp.mapDomain uOrderHomInv.onE (Finsupp.mapDomain uOrderHom.onE c)) = _
  rw [← Finsupp.mapDomain_comp]
  have h : (uOrderHomInv (P := P) (a := a)).onE ∘ uOrderHom.onE = id := by
    funext e
    exact homInv_onE_comp uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e
  rw [h, Finsupp.mapDomain_id]

end FiniteChains.Comb

namespace FiniteChains.Davis
open RACG Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

/-- The attaching-cover projection reconstructs its actual endpoint in the quotient. -/
theorem qAttachingCoverEnd_spec a p :
    qOldIncl (att := att) (posQCube (qAttachingCoverEnd a p)) = uOrderEnd p.1 :=
  congrArg Subtype.val
    ((qPositiveOldOrderIso (att := att)).symm_apply_apply ⟨uOrderEnd p.1, p.2⟩)

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedAttachingCover := QLiftedAttaching (namedQuotientBase ρ q u)

theorem namedAttachingEnd_isPosetCover :
    IsPosetCover (qAttachingCoverEnd (namedQuotientBase ρ q u)) :=
  qAttachingCoverEnd_isPosetCover (namedAtt ρ q u (gBase q))
    (namedBasePos_isConnected ρ q u)

def namedAttachingProjection :
    Hom (orderCx (namedAttachingCover q ρ u))
      (orderCx (NeSpx (cmpRel (GenusVertex q)))) :=
  orderCxMap (qAttachingCoverEnd (namedQuotientBase ρ q u))
    (namedAttachingEnd_isPosetCover q ρ u).mono

theorem namedAttachingProjection_isCovering :
    IsCovering (namedAttachingProjection q ρ u) :=
  isCovering_orderCxMap (namedAttachingEnd_isPosetCover q ρ u)

def namedAttachingIntoUniversal :
    Hom (orderCx (namedAttachingCover q ρ u))
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  uOrderHom.comp (orderCxMap Subtype.val (fun _ _ h => h))

def namedSurfaceIntoQuotient :
    Hom (orderCx (NeSpx (cmpRel (GenusVertex q)))) (orderCx (namedQuotientPos ρ q u)) :=
  (oldIntoNamedQuotient q ρ u).comp (surfCx (cmpRel (GenusVertex q)))

theorem namedAttachingIntoUniversal_projects :
    (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
      (namedAttachingIntoUniversal q ρ u) =
      (namedSurfaceIntoQuotient q ρ u).comp (namedAttachingProjection q ρ u) := by
  apply Hom.ext'
  · funext p
    exact (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) p).symm
  · funext e
    apply Subtype.ext
    exact Prod.ext
      (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) e.1.1).symm
      (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) e.1.2).symm
  · funext t
    apply Subtype.ext
    exact Prod.ext
      (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) t.1.1).symm
      (Prod.ext
        (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) t.1.2.1).symm
        (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) t.1.2.2).symm)

def namedAttachingReference
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) :
    namedAttachingCover q ρ u :=
  ⟨deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u), by
    change InQOld (endV (deckV (finiteSpineToQuotient ρ q u hrho g)
        (quotientCylinderVertex q ρ u))) ∧
      InQBaseStar (endV (deckV (finiteSpineToQuotient ρ q u hrho g)
        (quotientCylinderVertex q ρ u)))
    simp only [endV_deckV, quotientCylinderVertex_end]
    exact ⟨trivial, rfl⟩⟩

theorem namedAttachingReference_projects
    g :
    (namedAttachingProjection q ρ u).onV (namedAttachingReference q ρ u hrho g) =
      gBase q := by
  apply (qPositiveOldOrderIso (att := namedAtt ρ q u)).symm.injective
  ext
  change qOldIncl (att := namedAtt ρ q u)
    (posQCube (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingReference q ρ u hrho g))) =
    qOldIncl (att := namedAtt ρ q u) (posQCube (gBase q))
  rw [qAttachingCoverEnd_spec]
  change endV (deckV _ (quotientCylinderVertex q ρ u)) = _
  rw [endV_deckV, quotientCylinderVertex_end]
  rfl

theorem exists_namedAttachingMarkingPath
    g (i : Fin q × Bool) :
    ∃ p,
      ∃ b,
        IsPath (orderCx (namedAttachingCover q ρ u)).src
          (orderCx (namedAttachingCover q ρ u)).tgt p
          (namedAttachingReference q ρ u hrho g) b ∧
        mapPath (namedAttachingProjection q ρ u) p = gSig q (i.1.val, i.2) := by
  apply exists_liftPathAt (namedAttachingProjection_isCovering q ρ u)
    (gSig q (i.1.val, i.2)) (namedAttachingReference q ρ u hrho g) (gBase q)
  rw [namedAttachingReference_projects]
  exact isPath_gSig q (i.1.val, i.2)

def namedAttachingMarkingPath
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    List ((orderCx (namedAttachingCover q ρ u)).E × Bool) :=
  Classical.choose (exists_namedAttachingMarkingPath q ρ u hrho g i)

def namedAttachingMarkingEnd
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    namedAttachingCover q ρ u :=
  Classical.choose (Classical.choose_spec (exists_namedAttachingMarkingPath q ρ u hrho g i))

theorem namedAttachingMarkingPath_spec
    g i :
    IsPath (orderCx (namedAttachingCover q ρ u)).src
      (orderCx (namedAttachingCover q ρ u)).tgt (namedAttachingMarkingPath q ρ u hrho g i)
      (namedAttachingReference q ρ u hrho g) (namedAttachingMarkingEnd q ρ u hrho g i) ∧
    mapPath (namedAttachingProjection q ρ u) (namedAttachingMarkingPath q ρ u hrho g i) =
      gSig q (i.1.val, i.2) :=
  Classical.choose_spec (Classical.choose_spec (exists_namedAttachingMarkingPath q ρ u hrho g i))

/-- The image of the path lifted in the attaching cover is the actual universal-cover lift. -/
theorem namedAttachingMarkingPath_image
    g i :
    mapPath (namedAttachingIntoUniversal q ρ u) (namedAttachingMarkingPath q ρ u hrho g i) =
      uLiftPath (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u)) := by
  have hp := isPath_mapPath (namedAttachingIntoUniversal q ρ u)
    (namedAttachingMarkingPath_spec q ρ u hrho g i).1
  have he := eq_uLiftPath_of_isPath _ _ _ hp
  have hproj : mapPath
      (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))
      (mapPath (namedAttachingIntoUniversal q ρ u)
        (namedAttachingMarkingPath q ρ u hrho g i)) =
      mapPath (namedSurfaceIntoQuotient q ρ u) (gSig q (i.1.val, i.2)) := by
    calc
      _ = mapPath
          ((univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
            (namedAttachingIntoUniversal q ρ u))
          (namedAttachingMarkingPath q ρ u hrho g i) := mapPath_comp _ _ _
      _ = mapPath ((namedSurfaceIntoQuotient q ρ u).comp (namedAttachingProjection q ρ u))
          (namedAttachingMarkingPath q ρ u hrho g i) :=
        congrArg (fun f => mapPath f (namedAttachingMarkingPath q ρ u hrho g i))
          (namedAttachingIntoUniversal_projects q ρ u)
      _ = mapPath (namedSurfaceIntoQuotient q ρ u)
          (mapPath (namedAttachingProjection q ρ u)
            (namedAttachingMarkingPath q ρ u hrho g i)) := (mapPath_comp _ _ _).symm
      _ = _ := congrArg (mapPath (namedSurfaceIntoQuotient q ρ u))
        (namedAttachingMarkingPath_spec q ρ u hrho g i).2
  have hsurf :=
    (mapPath_comp (oldIntoNamedQuotient q ρ u) (surfCx _) (gSig q (i.1.val, i.2))).symm
  erw [hproj, hsurf] at he
  exact he

def namedAttachingMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      (OrdEdge (namedAttachingCover q ρ u) →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    (fun x => pathChain (namedAttachingMarkingPath q ρ u hrho x.1 x.2))

theorem namedAttachingMarkingChains_image
    c :
    chain1 (namedAttachingIntoUniversal q ρ u) (namedAttachingMarkingChains q ρ u hrho c) =
      quotientSurfaceMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [namedAttachingMarkingChains, quotientSurfaceMarkingChains,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
      apply congrArg (fun z => n • z)
      change Finsupp.mapDomain (namedAttachingIntoUniversal q ρ u).onE
        (pathChain (namedAttachingMarkingPath q ρ u hrho x.1 x.2)) = _
      rw [← pathChain_map]
      exact congrArg pathChain (namedAttachingMarkingPath_image q ρ u hrho x.1 x.2)

  | _ => simp_all
def namedAttachingNerveBoundary :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      Ch (namedAttachingCover q ρ u) :=
  ordNerveChain1.comp (namedAttachingMarkingChains q ρ u hrho)

theorem namedAttachingNerveBoundary_mem_inc
    c :
    namedAttachingNerveBoundary q ρ u hrho c ∈ Inc (namedAttachingCover q ρ u) :=
  ordNerveChain1_mem_inc _

theorem namedAttachingNerveBoundary_image
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    universalNerveChain1 (quotientSurfaceMarkingChains q ρ u hrho c) =
      cmap Subtype.val (namedAttachingNerveBoundary q ρ u hrho c) := by
  rw [← namedAttachingMarkingChains_image q ρ u hrho c]
  change universalNerveChain1 (chain1
      (uOrderHom.comp (orderCxMap Subtype.val (fun _ _ h => h)))
      (namedAttachingMarkingChains q ρ u hrho c)) =
    cmap Subtype.val (ordNerveChain1 (namedAttachingMarkingChains q ρ u hrho c))
  rw [chain1_comp_apply, universalNerveChain1_uOrderHom, ordNerveChain1_chain1]

end FiniteChains.Davis.Genus

/-! The received spine is mapped into the genuine pulled-back old-cover spine.

-/

namespace FiniteChains.Comb
variable {K Y Z : Complex2}

theorem Hom.comp_left_cancel_of_injective (f : Hom Y Z)
    (hv : Function.Injective f.onV) (he : Function.Injective f.onE)
    (hf : Function.Injective f.onF) (r s : Hom K Y)
    (h : f.comp r = f.comp s) : r = s := by
  apply Hom.ext'
  · funext a
    exact hv (congrArg (fun k => k.onV a) h)
  · funext e
    exact he (congrArg (fun k => k.onE e) h)
  · funext t
    exact hf (congrArg (fun k => k.onF t) h)

theorem uOrderHomInv_projection_square {P : Type} [PartialOrder P] a :
    (orderCxMap uOrderEnd (uOrderEnd_monotone (P := P) (a := a))).comp uOrderHomInv =
      univProj (orderCx P) a := by
  apply Hom.ext'
  · funext x
    change uOrderEnd (uOrderHomInv.onV x) = endV x
    rw [uOrderHomInv_vertex]
    rfl
  · funext e
    exact uOrderHomInv_edge_projection e
  · funext t
    exact uOrderHomInv_face_projection t

theorem deckV_injective_in_group {X} a v :
    Function.Injective (fun g : Pi1 X a => deckV g v) := by
  intro g h he
  obtain ⟨d, _, hu⟩ := (isRegular_univProj (X := X) (x₀ := a)).simply_transitive
    v (deckV g v) (endV_deckV g v).symm
  exact (hu g rfl).trans (hu h he.symm).symm

end FiniteChains.Comb

namespace FiniteChains.Davis
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
  {X : Type} [PartialOrder X] {att : NeSpx A →o X}

theorem qOldCover_projection_square a
    hf :
    (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone).comp
      (orderCxMap (qOldCoverEnd a) hf) =
      (orderCxMap uOrderEnd uOrderEnd_monotone).comp
        (orderCxMap (Subtype.val : QLiftedOld a → UOrder (Qpos A X att) a)
          (fun _ _ h => h)) := by
  apply Hom.ext'
  · funext p
    exact qOldCoverEnd_spec a p
  · funext e
    apply Subtype.ext
    exact Prod.ext (qOldCoverEnd_spec a e.1.1) (qOldCoverEnd_spec a e.1.2)
  · funext t
    apply Subtype.ext
    exact Prod.ext (qOldCoverEnd_spec a t.1.1)
      (Prod.ext (qOldCoverEnd_spec a t.1.2.1) (qOldCoverEnd_spec a t.1.2.2))

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedOldCover := QLiftedOld (namedQuotientBase ρ q u)

def namedOldCoverProjection :
    namedOldCover q ρ u → QOld (cmpRel (GenusVertex q)) :=
  qOldCoverEnd (namedQuotientBase ρ q u)

theorem namedOldCoverProjection_isPosetCover : IsPosetCover (namedOldCoverProjection q ρ u) :=
  qOldCoverEnd_isPosetCover (namedAtt ρ q u (gBase q)) (namedBasePos_isConnected ρ q u)

variable {P : Type} [PartialOrder P] (f : P → QOld (cmpRel (GenusVertex q)))

/-- The fibre product over the surviving spine is precisely the old-cover
spine used by the proved chain-faithfulness theorem. -/
def spinePullbackOldCoverOrderIso :
    PosetCoverPullback f (genusSpineCellToOld q) ≃o OldCoveredSpine q f where
  toFun x := ⟨⟨(x.1.1, x.1.2.1), x.2⟩, x.1.2.2⟩
  invFun x := ⟨(x.1.1.1, ⟨x.1.1.2, x.2⟩), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def coveredSpineToStrictSpine :
    Hom (strictOrderCx (OldCoveredSpine q (namedOldCoverProjection q ρ u)))
      (strictOrderCx (GenusSpineCell q)) :=
  (strictPullbackProjection (namedOldCoverProjection q ρ u)
    (namedOldCoverProjection_isPosetCover q ρ u) (genusSpineCellToOld q)
    (genusSpineCellToOld_monotone q)).comp
      (strictOrderCxMap (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).symm
        (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).symm.strictMono)

end FiniteChains.Davis.Genus

/-! The received spine on every sheet of the actual quotient group.
The change of coefficient group is a cellular map, and old-cover
three-boundaries are reflected before restricting coefficients again.
 -/



namespace FiniteChains.Comb.ReceivedTree
variable {K : Complex2.{u}} (T : SpanningTree K)
  {G H : Type u} [Group G] [Group H]
  (φ : PresGroup (SpanningTree.treeRel T) →* G) (η : G →* H)

/-- Changing the sheet group commutes with every lifted attaching path. -/
theorem liftPath_map_group p g :
    (liftPath T φ p g).map (fun eb => ((η eb.1.1, eb.1.2), eb.2)) =
      liftPath T (η.comp φ) p (η g) := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih =>
      rw [liftPath_cons, List.map_cons, liftPath_cons]
      have he : ((η (liftGerm T φ g e).1.1, (liftGerm T φ g e).1.2),
          (liftGerm T φ g e).2) = liftGerm T (η.comp φ) (η g) e := by
        obtain ⟨e, b⟩ := e
        cases b <;> simp [liftGerm, germValue, map_mul]
      aesop

/-- An actual cellular map, retaining the original cell in each dimension. -/
def changeGroup : Hom (cover T φ) (cover T (η.comp φ)) where
  onV x := (η x.1, x.2)
  onE x := (η x.1, x.2)
  onF x := (η x.1, x.2)
  src_onE _ := rfl
  tgt_onE x := by
    change (η x.1 * η (germValue T φ (x.2, true)), _) =
      (η (x.1 * germValue T φ (x.2, true)), _)
    rw [map_mul]
    rfl
  base_onF _ := rfl
  att_onF x := (liftPath_map_group T φ η (K.att x.2) x.1).symm

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def allQuotientSpineReceiver : PresGroup (spinePresentation q) →*
    Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (finiteSpineToQuotient ρ q u hrho).comp
    (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)

abbrev allQuotientReceivedSpineCover : Complex2 :=
  ReceivedTree.cover (markedSpineTree q) (allQuotientSpineReceiver q ρ u hrho)

def allQuotientReceivedSpineProjection :
    Hom (allQuotientReceivedSpineCover q ρ u hrho) (markedSpineCx q) :=
  ReceivedTree.projection (markedSpineTree q) (allQuotientSpineReceiver q ρ u hrho)

def receivedSpineChangeToAllQuotient :
    Hom (singleReceivedSpineCover q ρ u) (allQuotientReceivedSpineCover q ρ u hrho) :=
  ReceivedTree.changeGroup (markedSpineTree q)
    (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)
    (finiteSpineToQuotient ρ q u hrho)

def allQuotientSpineOldRootReceiver :
    Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →*
      Pi1 (orderCx (namedQuotientPos ρ q u))
        ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) :=
  pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))

theorem allQuotientSpineOldRootReceiver_compatible :
    (allQuotientSpineOldRootReceiver q ρ u).comp (allQuotientSpineReceiver q ρ u hrho) =
      (pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root).comp
        (SpanningTree.presToPi1 (markedSpineTree q)) :=
  finiteSpineOldRootReceiver_compatible q ρ u hrho

def allQuotientReceivedSpineToQuotientOldRoot :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (uCover (orderCx (namedQuotientPos ρ q u))
        ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root)) :=
  ReceivedTree.comparison (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
    (allQuotientSpineReceiver q ρ u hrho) (allQuotientSpineOldRootReceiver q ρ u)
    (allQuotientSpineOldRootReceiver_compatible q ρ u hrho)

def allQuotientReceivedSpineToQuotient :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (allQuotientReceivedSpineToQuotientOldRoot q ρ u hrho)

theorem allQuotientReceivedSpineToQuotient_projects :
    (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
      (allQuotientReceivedSpineToQuotient q ρ u hrho) =
      (markedSpineToNamedQuotient q ρ u).comp
        (allQuotientReceivedSpineProjection q ρ u hrho) := by
  apply Hom.ext'
  · funext x
    change endV (pathTransportV (spineQuotientCylinderPath_isPath q ρ u)
      (ReceivedTree.receiverVertex (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
        (allQuotientSpineOldRootReceiver q ρ u) x.1 x.2)) = _
    rw [endV_pathTransportV, ReceivedTree.receiverVertex_end]
    rfl
  · rfl
  · rfl

theorem allQuotientReceivedSpineToQuotient_changeGroup :
    (allQuotientReceivedSpineToQuotient q ρ u hrho).comp
      (receivedSpineChangeToAllQuotient q ρ u hrho) =
      receivedSpineToQuotient q ρ u hrho := rfl

theorem allQuotientReceivedSpineToQuotient_chain2_changeGroup
    (c : (singleReceivedSpineCover q ρ u).F →₀ ℤ) :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (Finsupp.mapDomain (fun x =>
        (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) =
      chain2 (receivedSpineToQuotient q ρ u hrho) c := by
  change chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
    (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) c) = _
  rw [← chain2_comp_apply, allQuotientReceivedSpineToQuotient_changeGroup]

theorem allQuotientReceivedSpineToQuotient_deckV
    g h
    a :
    (allQuotientReceivedSpineToQuotient q ρ u hrho).onV (g * h, a) =
      deckV g ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV (h, a)) := by
  have hs : ReceivedTree.receiverVertex (markedSpineTree q)
      (markedSpineToNamedQuotient q ρ u) (allQuotientSpineOldRootReceiver q ρ u) (g * h) a =
      deckV (allQuotientSpineOldRootReceiver q ρ u g)
        (ReceivedTree.receiverVertex (markedSpineTree q)
          (markedSpineToNamedQuotient q ρ u) (allQuotientSpineOldRootReceiver q ρ u) h a) := by
    simp [ReceivedTree.receiverVertex, map_mul, deckV_mul]
  change (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).onV
    (ReceivedTree.receiverVertex (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
      (allQuotientSpineOldRootReceiver q ρ u) (g * h) a) = _
  rw [hs, uCoverPathTransport_deckV]
  erw [pi1Conj_cancel_reverse]
  rfl

theorem allQuotientReceivedSpineToQuotient_deckF
    g h
    f :
    (allQuotientReceivedSpineToQuotient q ρ u hrho).onF (g * h, f) =
      deckF g ((allQuotientReceivedSpineToQuotient q ρ u hrho).onF (h, f)) := by
  apply Subtype.ext
  exact Prod.ext (allQuotientReceivedSpineToQuotient_deckV q ρ u hrho g h _) rfl

def allQuotientReceivedSpineOrderMap :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (orderCx (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))) :=
  uOrderHomInv.comp (allQuotientReceivedSpineToQuotient q ρ u hrho)

theorem allQuotientReceivedSpineOrderMap_old a :
    InQOld (uOrderEnd ((allQuotientReceivedSpineOrderMap q ρ u hrho).onV a)) := by
  change InQOld (endV (uOrderHomInv.onV ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV a)))
  rw [uOrderHomInv_vertex]
  have h := congrArg
    (fun k => k.onV a)
    (allQuotientReceivedSpineToQuotient_projects q ρ u hrho)
  change endV ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV a) =
    (markedSpineToNamedQuotient q ρ u).onV a.2 at h
  rw [h]
  trivial

def allQuotientReceivedSpineToOldCover :
    Hom (allQuotientReceivedSpineCover q ρ u hrho) (orderCx (namedOldCover q ρ u)) :=
  orderCxRestrict (allQuotientReceivedSpineOrderMap q ρ u hrho)
    (fun p => InQOld (uOrderEnd p)) (allQuotientReceivedSpineOrderMap_old q ρ u hrho)

def allQuotientReceivedSpineToStrictSpine :
    Hom (allQuotientReceivedSpineCover q ρ u hrho) (strictOrderCx (GenusSpineCell q)) :=
  (componentIncl (genusSpineCx q) (spineBase q)).comp
    (allQuotientReceivedSpineProjection q ρ u hrho)

theorem allQuotientReceivedSpine_old_square :
    (orderCxMap (namedOldCoverProjection q ρ u)
      (namedOldCoverProjection_isPosetCover q ρ u).mono).comp
      (allQuotientReceivedSpineToOldCover q ρ u hrho) =
      (orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).comp
        ((strictOrderIncl (GenusSpineCell q)).comp (allQuotientReceivedSpineToStrictSpine q ρ u hrho)) := by
  let j := orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone
  have hv : Function.Injective j.onV := fun _ _ h => Sum.inl.inj h
  have he : Function.Injective j.onE := by
    intro e f h
    apply Subtype.ext
    exact Prod.ext (Sum.inl.inj (congrArg (fun t => t.1.1) h))
      (Sum.inl.inj (congrArg (fun t => t.1.2) h))
  have ht : Function.Injective j.onF := by
    intro e f h
    apply Subtype.ext
    exact Prod.ext (Sum.inl.inj (congrArg (fun t => t.1.1) h))
      (Prod.ext (Sum.inl.inj (congrArg (fun t => t.1.2.1) h))
        (Sum.inl.inj (congrArg (fun t => t.1.2.2) h)))
  apply Hom.comp_left_cancel_of_injective j hv he ht
  calc
    _ = (orderCxMap uOrderEnd uOrderEnd_monotone).comp
        ((orderCxMap Subtype.val (fun _ _ h => h)).comp
          (allQuotientReceivedSpineToOldCover q ρ u hrho)) := by
      change (j.comp (orderCxMap (namedOldCoverProjection q ρ u)
        (namedOldCoverProjection_isPosetCover q ρ u).mono)).comp _ = _
      dsimp only [j, namedOldCoverProjection]
      rw [qOldCover_projection_square]
      rfl
    _ = (orderCxMap uOrderEnd uOrderEnd_monotone).comp
        (allQuotientReceivedSpineOrderMap q ρ u hrho) := by
      rw [allQuotientReceivedSpineToOldCover, orderCxRestrict_projects]
    _ = (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
        (allQuotientReceivedSpineToQuotient q ρ u hrho) := by
      change ((orderCxMap uOrderEnd uOrderEnd_monotone).comp uOrderHomInv).comp _ = _
      rw [uOrderHomInv_projection_square]
    _ = _ := allQuotientReceivedSpineToQuotient_projects q ρ u hrho

def allQuotientReceivedSpineToPullback :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (strictOrderCx (PosetCoverPullback (namedOldCoverProjection q ρ u) (genusSpineCellToOld q))) :=
  strictOrderPullbackHom (namedOldCoverProjection q ρ u)
    (namedOldCoverProjection_isPosetCover q ρ u) (genusSpineCellToOld q)
    (genusSpineCellToOld_monotone q) (allQuotientReceivedSpineToOldCover q ρ u hrho)
    (allQuotientReceivedSpineToStrictSpine q ρ u hrho) (allQuotientReceivedSpine_old_square q ρ u hrho)

def allQuotientReceivedSpineToCoveredSpine :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (strictOrderCx (OldCoveredSpine q (namedOldCoverProjection q ρ u))) :=
  (strictOrderCxMap (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u))
    (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).strictMono).comp
      (allQuotientReceivedSpineToPullback q ρ u hrho)

theorem allQuotientReceivedSpineToCoveredSpine_first :
    (orderCxMap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
      (oldCoveredSpineToOld_monotone q (namedOldCoverProjection q ρ u))).comp
      ((strictOrderIncl _).comp (allQuotientReceivedSpineToCoveredSpine q ρ u hrho)) =
      allQuotientReceivedSpineToOldCover q ρ u hrho := rfl

theorem allQuotientReceivedSpineToCoveredSpine_vertex_old a :
    (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u)
      ((allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV a)).1 =
      (allQuotientReceivedSpineToQuotient q ρ u hrho).onV a := by
  exact uOrderHomInv_vertex _

/-- Faithfulness of the group receiver preserves the individual sheets over
every spine vertex, including vertices away from the chosen root. -/
theorem allQuotientReceivedSpineToQuotient_sheet_injective a :
    Function.Injective (fun g =>
      (allQuotientReceivedSpineToQuotient q ρ u hrho).onV (g, a)) := by
  intro g h hgh
  apply deckV_injective_in_group (X := orderCx (namedQuotientPos ρ q u))
    (namedQuotientBase ρ q u)
    ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV (1, a))
  have hg := allQuotientReceivedSpineToQuotient_deckV q ρ u hrho g 1 a
  have hh := allQuotientReceivedSpineToQuotient_deckV q ρ u hrho h 1 a
  simp_all

/-- The actual map into the pullback spine is injective on faces: its
spine projection retains the original face, and its old-cover projection
retains the sheet through the proved faithful receiver. -/
theorem allQuotientReceivedSpineToCoveredSpine_onF_injective :
    Function.Injective (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onF := by
  rintro ⟨g, t⟩ ⟨h, s⟩ he
  have hs := congrArg (coveredSpineToStrictSpine q ρ u).onF he
  have hts : t = s := Subtype.ext hs
  subst s
  have hv : (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV
      ((allQuotientReceivedSpineCover q ρ u hrho).base (g, t)) =
      (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV
        ((allQuotientReceivedSpineCover q ρ u hrho).base (h, t)) := by
    rw [← (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).base_onF,
      ← (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).base_onF, he]
  have hv' := congrArg (fun a =>
    (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u) a).1) hv
  rw [allQuotientReceivedSpineToCoveredSpine_vertex_old, allQuotientReceivedSpineToCoveredSpine_vertex_old] at hv'
  have hg := allQuotientReceivedSpineToQuotient_sheet_injective q ρ u hrho
    ((markedSpineCx q).base t) hv'
  grind

theorem allQuotientReceivedSpineToCoveredSpine_chain2_injective :
    Function.Injective (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho)) :=
  Finsupp.mapDomain_injective (allQuotientReceivedSpineToCoveredSpine_onF_injective q ρ u hrho)

/-- A received spine cycle which bounds in the actual old cover is zero
already in the original group-indexed face chain. No abstract identification
of covered chains or extra injectivity hypothesis is used. -/
theorem allQuotientReceivedSpine_cycle_zero_of_old_boundary
    c
    (hc : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) c = 0)
    (hbound : ∃ y ∈ Inc (namedOldCover q ρ u), Nerve.bdry y =
      cmap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
        (ordNerveChain2 (ordStrictInclusion2
          (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c)))) : c = 0 := by
  have hz : chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c = 0 := by
    apply genus_old_cover_spine_chain_zero_of_boundary q (namedOldCoverProjection q ρ u)
      (namedOldCoverProjection_isPosetCover q ρ u) _ _ hbound
    rw [bdry2_chain2, hc, map_zero]
  apply allQuotientReceivedSpineToCoveredSpine_chain2_injective q ρ u hrho
  grind

theorem allQuotientReceivedSpineCoveredChain_nerve_image
    c :
    cmap (Subtype.val : namedOldCover q ρ u →
      UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))
      (cmap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
        (ordNerveChain2 (ordStrictInclusion2
          (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c)))) =
      universalNerveChain2 (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c) := by
  rw [← ordNerveChain2_chain2 _ (oldCoveredSpineToOld_monotone q
    (namedOldCoverProjection q ρ u))]
  rw [← ordNerveChain2_chain2
    (Subtype.val : namedOldCover q ρ u →
      UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))
    (fun _ _ h => h)]
  apply congrArg ordNerveChain2
  have hfirst := congrArg (fun k => chain2 k c)
    (allQuotientReceivedSpineToCoveredSpine_first q ρ u hrho)
  simp [chain2_comp_apply] at hfirst
  erw [hfirst]
  have hrestrict := congrArg (fun k => chain2 k c)
    (orderCxRestrict_projects (allQuotientReceivedSpineOrderMap q ρ u hrho)
      (fun p => InQOld (uOrderEnd p)) (allQuotientReceivedSpineOrderMap_old q ρ u hrho))
  simp [allQuotientReceivedSpineOrderMap, chain2_comp_apply] at hrestrict
  exact hrestrict

/-- This is the precise reflection needed after the old/star relative
filling: a three-boundary supported on actual old cells forces the original
received two-cycle, with its individual sheet coefficients, to vanish. -/
theorem allQuotientReceivedSpine_cycle_zero_of_quotient_old_boundary
    c
    (hc : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) c = 0)
    (hbound : ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
      Nerve.bdry y = universalNerveChain2 (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c)) :
    c = 0 := by
  obtain ⟨y, hy, hdy⟩ := hbound
  obtain ⟨b, hb, hby⟩ := exists_preimage_of_mem_incOn
    (fun p =>
      InQOld (uOrderEnd p)) hy
  apply allQuotientReceivedSpine_cycle_zero_of_old_boundary q ρ u hrho c hc
  refine ⟨b, hb, ?_⟩
  have hne : ∃ p,
      InQOld (uOrderEnd p) :=
    ⟨(allQuotientReceivedSpineOrderMap q ρ u hrho).onV (1, (markedSpineTree q).root),
      allQuotientReceivedSpineOrderMap_old q ρ u hrho _⟩
  apply cmap_val_injective _ hne
  rw [cmap_bdry, hby, hdy]
  exact (allQuotientReceivedSpineCoveredChain_nerve_image q ρ u hrho c).symm

end FiniteChains.Davis.Genus

/-! Exact group-ring coefficient recovery from the original lifted surface
markings in the actual quotient.  -/


namespace FiniteChains.Comb.ReceivedTree
variable {G H I : Type} [Group G] [Group H]

def translateCellChain (g : G) (c : (G × I) →₀ ℤ) : (G × I) →₀ ℤ :=
  Finsupp.mapDomain (fun x => (g * x.1, x.2)) c

def multiplyCellChain (c : (G × I) →₀ ℤ) :
    MonoidAlgebra ℤ G →ₗ[ℤ] ((G × I) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun g => translateCellChain g c)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

theorem cellCoefficient_translate g (c : (G × I) →₀ ℤ) i :
    cellCoefficient i (translateCellChain g c) =
      MonoidAlgebra.single g 1 * cellCoefficient i c := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [translateCellChain, Finsupp.mapDomain_single, cellCoefficient_single,
        cellCoefficient_single]
      by_cases h : x.2 = i
      · simp
      · simp

  | _ => simp_all [translateCellChain, Finsupp.mapDomain_add, map_add, mul_add]
theorem cellCoefficient_multiply w
    (c : (G × I) →₀ ℤ) i :
    cellCoefficient i (multiplyCellChain c w) = w * cellCoefficient i c := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      rw [multiplyCellChain]
      erw [Finsupp.linearCombination_single]
      rw [map_smul, cellCoefficient_translate, ← smul_mul_assoc]
      congr 1
      simp [MonoidAlgebra.smul_single]

  | _ => simp_all [map_add, add_mul]
theorem cellCoefficient_map_group (f : G →* H) (c : (G × I) →₀ ℤ) i :
    cellCoefficient i (Finsupp.mapDomain (fun x => (f x.1, x.2)) c) =
      MonoidAlgebra.mapDomainRingHom ℤ f (cellCoefficient i c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [Finsupp.mapDomain_single, cellCoefficient_single, cellCoefficient_single]
      by_cases h : x.2 = i <;> simp [h, MonoidAlgebra.mapDomainRingHom]

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem namedSurfaceIntoQuotient_onV_injective :
    Function.Injective (namedSurfaceIntoQuotient q ρ u).onV := by
  intro σ τ h
  have ho := Sum.inl.inj h
  exact Subtype.ext (congrArg (fun c => c.1.spx) ho)

theorem namedSurfaceIntoQuotient_onE_injective :
    Function.Injective (namedSurfaceIntoQuotient q ρ u).onE := by
  intro e f h
  apply Subtype.ext
  exact Prod.ext
    (namedSurfaceIntoQuotient_onV_injective q ρ u (congrArg (fun e => e.1.1) h))
    (namedSurfaceIntoQuotient_onV_injective q ρ u (congrArg (fun e => e.1.2) h))

def quotientMarkingFirstEdge (i : Fin q × Bool) : (orderCx (namedQuotientPos ρ q u)).E :=
  (namedSurfaceIntoQuotient q ρ u).onE (markingFirstEdge q i)

def quotientMarkingTail (i : Fin q × Bool) : List ((orderCx (namedQuotientPos ρ q u)).E × Bool) :=
  mapPath (namedSurfaceIntoQuotient q ρ u) (markingTail q i)

theorem quotientSurfaceMarking_first_edge i :
    mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i) =
      (quotientMarkingFirstEdge q ρ u i, true) :: quotientMarkingTail q ρ u i :=
  (mapPath_comp (oldIntoNamedQuotient q ρ u) (surfCx _) _).trans (by
    simpa [namedSurfaceIntoQuotient, quotientMarkingFirstEdge, quotientMarkingTail, mapPath, List.map_cons]
      using congrArg (mapPath (namedSurfaceIntoQuotient q ρ u)) (gSig_first_edge q i))

theorem quotientMarkingFirstEdge_injective :
    Function.Injective (quotientMarkingFirstEdge q ρ u) :=
  (namedSurfaceIntoQuotient_onE_injective q ρ u).comp (markingFirstEdge_injective q)

theorem quotientMarkingTail_avoids i j
    c
    (hc : c ∈ quotientMarkingTail q ρ u j) : c.1 ≠ quotientMarkingFirstEdge q ρ u i := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  intro h
  exact markingTail_avoids_firstEdge q i j d hd
    (namedSurfaceIntoQuotient_onE_injective q ρ u h)

def allQuotientMarkingVertex
    (g : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  deckV g (quotientCylinderVertex q ρ u)

theorem allQuotientMarkingVertex_end (g) :
    endV (allQuotientMarkingVertex q ρ u g) =
      (oldIntoNamedQuotient q ρ u).onV (spineOldBase q) := by
  rw [allQuotientMarkingVertex, endV_deckV, quotientCylinderVertex_end]

theorem quotientSurfaceMarking_isPath i :
    IsPath (orderCx (namedQuotientPos ρ q u)).src (orderCx (namedQuotientPos ρ q u)).tgt
      ((quotientMarkingFirstEdge q ρ u i, true) :: quotientMarkingTail q ρ u i)
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q))
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
  rw [← quotientSurfaceMarking_first_edge]
  exact isPath_mapPath _ (surfaceOldMarking_isPath q i)

def allQuotientSurfaceMarkingChains :
    ((Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ) :=
  liftedMarkingChainMap (quotientMarkingFirstEdge q ρ u) (quotientMarkingTail q ρ u)
    (allQuotientMarkingVertex q ρ u)

/-- Every individual sheet coefficient is retained by the actual geometric
marking chains. -/
theorem allQuotientSurfaceMarkingChains_injective :
    Function.Injective (allQuotientSurfaceMarkingChains q ρ u) :=
  liftedMarkingChainMap_injective _ _ _ (quotientSurfaceMarking_isPath q ρ u)
    _ (allQuotientMarkingVertex_end q ρ u) (quotientMarkingFirstEdge_injective q ρ u)
    (deckV_injective_in_group _ (quotientCylinderVertex q ρ u))
    (quotientMarkingTail_avoids q ρ u)

theorem quotientSurfaceMarkingChains_factor
    c :
    quotientSurfaceMarkingChains q ρ u hrho c =
      allQuotientSurfaceMarkingChains q ρ u
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      simp [Finsupp.mapDomain_single, quotientSurfaceMarkingChains,
        allQuotientSurfaceMarkingChains, liftedMarkingChainMap,
        Finsupp.linearCombination_single, quotientSurfaceMarking_first_edge,
        allQuotientMarkingVertex]
      erw [Finsupp.linearCombination_single]

  | _ => simp_all [map_add, Finsupp.mapDomain_add]
theorem allQuotientSurfaceMarkingChains_translate
    g (c) :
    allQuotientSurfaceMarkingChains q ρ u (ReceivedTree.translateCellChain g c) =
      chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g) (allQuotientSurfaceMarkingChains q ρ u c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [ReceivedTree.translateCellChain, Finsupp.mapDomain_single]
      simp [allQuotientSurfaceMarkingChains, liftedMarkingChainMap]
      erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
      apply congrArg (fun z => n • z)
      have hp := quotientSurfaceMarking_isPath q ρ u x.2
      rw [← allQuotientMarkingVertex_end q ρ u x.1] at hp
      rw [univDeck_pathChain _ _ _ hp]
      simp [allQuotientMarkingVertex, deckV_mul]

  | _ => simp_all [ReceivedTree.translateCellChain, Finsupp.mapDomain_add, map_add]
theorem allQuotientSurfaceMarkingChains_multiply
    w (c) :
    allQuotientSurfaceMarkingChains q ρ u (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
          (namedQuotientBase ρ q u)).cellHom g) (allQuotientSurfaceMarkingChains q ρ u c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      simp only [ReceivedTree.multiplyCellChain, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
      rw [map_smul,
        allQuotientSurfaceMarkingChains_translate]

  | _ => simp_all
end FiniteChains.Davis.Genus

/-! Old-chain corrections with coefficients in the entire quotient deck
group. This keeps the polygon scalar in its original ring until every
spine and marking coordinate has been recovered. Awaiting Lean verification. -/

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)

abbrev QuotientMarkingGroup :=
  Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)

def allQuotientMarkingCorrection (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :
    (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ :=
  (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
    (chain2 (oldCoverToNamedQuotient q ρ u) (spineOldMarkingCorrection q i))

def allQuotientMarkingCorrections :
    ((QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => allQuotientMarkingCorrection q ρ u x.1 x.2)

theorem allQuotientMarkingCorrections_translate g
    c :
    allQuotientMarkingCorrections q ρ u (ReceivedTree.translateCellChain g c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
        (allQuotientMarkingCorrections q ρ u c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [ReceivedTree.translateCellChain, Finsupp.mapDomain_single]
      simp [allQuotientMarkingCorrections, Finsupp.linearCombination_single,
        map_smul, allQuotientMarkingCorrection, DeckAction.faceChains_mul]

  | _ => simp_all [ReceivedTree.translateCellChain, Finsupp.mapDomain_add, map_add]
theorem allQuotientMarkingCorrections_multiply
    w
    c :
    allQuotientMarkingCorrections q ρ u (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (allQuotientMarkingCorrections q ρ u c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      simp only [ReceivedTree.multiplyCellChain, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
      rw [map_smul,
        allQuotientMarkingCorrections_translate]

  | _ => simp_all
variable (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem quotientMarkingCorrections_factor
    c :
    quotientMarkingCorrections q ρ u hrho c =
      allQuotientMarkingCorrections q ρ u
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      simp [Finsupp.mapDomain_single, quotientMarkingCorrections,
        allQuotientMarkingCorrections, Finsupp.linearCombination_single,
        quotientMarkingCorrection, allQuotientMarkingCorrection]

  | _ => simp_all [map_add, Finsupp.mapDomain_add]
end FiniteChains.Davis.Genus

/-! Recover the entire named relation vector from its genuine geometric
relative class. The scalar remains in the full quotient group until the last
coefficient-retraction step. These proof terms are not yet Lean-verified. -/



namespace FiniteChains.Comb.ReceivedTree
open SpanningTree
variable {K : Complex2} (T : SpanningTree K) {G H I : Type} [Group G] [Group H]
  (φ : PresGroup (treeRel T) →* G)

theorem bdry2_translateCellChain g c :
    Comb.bdry2 (cover T φ) (translateCellChain g c) =
      translateCellChain g (Comb.bdry2 (cover T φ) c) :=
  DeckAction.faceChains_boundary (deck T φ) g c

theorem bdry2_multiplyCellChain w (c : (G × K.F) →₀ ℤ) :
    Comb.bdry2 (cover T φ) (multiplyCellChain c w) =
      multiplyCellChain (Comb.bdry2 (cover T φ) c) w := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n => simp [multiplyCellChain, Finsupp.linearCombination_single, map_smul, bdry2_translateCellChain]

  | _ => simp_all
theorem markedChainMap_translate (p : I → List (K.E × Bool))
    g (c : (G × I) →₀ ℤ) :
    markedChainMap T φ p (translateCellChain g c) =
      translateCellChain g (markedChainMap T φ p c) := by
  change markedChainMap T φ p (translateCellChain g c) =
    chain1 ((deck T φ).cellHom g) (markedChainMap T φ p c)
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [translateCellChain, Finsupp.mapDomain_single, markedChainMap_single,
        markedChainMap_single, map_smul]
      congr 1
      rw [liftPath_translate]
      exact pathChain_map ((deck T φ).cellHom g) (liftPath T φ (p x.2) x.1)

  | _ => simp_all [translateCellChain, Finsupp.mapDomain_add, map_add]
theorem markedChainMap_multiply (p : I → List (K.E × Bool))
    w (c : (G × I) →₀ ℤ) :
    markedChainMap T φ p (multiplyCellChain c w) =
      multiplyCellChain (markedChainMap T φ p c) w := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n => simp [multiplyCellChain, Finsupp.linearCombination_single, map_smul, markedChainMap_translate]

  | _ => simp_all
theorem markedChainMap_changeGroup (η : G →* H) (p : I → List (K.E × Bool))
    (c : (G × I) →₀ ℤ) :
    chain1 (changeGroup T φ η) (markedChainMap T φ p c) =
      markedChainMap T (η.comp φ) p
        (Finsupp.mapDomain (fun x => (η x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [Finsupp.mapDomain_single, markedChainMap_single, markedChainMap_single, map_smul]
      congr 1
      change Finsupp.mapDomain (changeGroup T φ η).onE (pathChain _) = _
      rw [← pathChain_map]
      exact congrArg pathChain (liftPath_map_group T φ η (p x.2) x.1)

  | _ => simp_all [map_add, Finsupp.mapDomain_add]
end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem receivedSpineFaceChain_marked_boundary
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Comb.bdry2 (singleReceivedSpineCover q ρ u)
      (receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β) =
      ReceivedTree.markedChainMap (markedSpineTree q)
        (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)
        (fun i => (treeMarkedSpineLoop q i).1)
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) := by
  apply ReceivedTree.bdry2_eq_markedChain_of_coordinates
    (markedSpineTree q)
    (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)
    (treeMarkedSpineLoop q) (fun i => β (Sum.inr i))
    (receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β)
  intro z
  let βF : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ
        (familyFiniteSpineWordBlock (fun _ : PUnit.{1} => q) (fun _ => u)))) := β
  have hz0 := receivedSpineFaceChain_relative_boundary ρ (fun _ : PUnit.{1} => q)
    (fun _ => u) PUnit.unit βF
  have hwords : familyFiniteSpineWordBlock (fun _ : PUnit.{1} => q) (fun _ => u) =
      finiteSpineWordBlock q u := by
    funext s
    cases s
    rfl
  have hz := hz0 (by
    intro t
    with_reducible
      convert hβ t using 1
      apply Finset.sum_congr rfl
      intro m hm
      congr 2
      all_goals first
        | exact Subsingleton.elim _ _
        | rfl
        | exact congrArg (substPresF ρ) hwords) z
  refine hz.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun a => βF (Sum.inr i) * a)
  exact (receivedSpineWordReceiver_coeff ρ (fun _ : PUnit.{1} => q)
    (fun _ => u) PUnit.unit (fox z (spinePresentationMarkedWord q i))).symm

theorem allQuotientReceivedSpineToQuotient_chain2_translate
    g
    c :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (ReceivedTree.translateCellChain g c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
        (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ c) =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply congrArg (fun f => Finsupp.mapDomain f c)
  funext x
  exact allQuotientReceivedSpineToQuotient_deckF q ρ u hrho g x.1 x.2

theorem allQuotientReceivedSpineToQuotient_chain2_multiply
    w
    c :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      simp only [ReceivedTree.multiplyCellChain, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
      rw [map_smul,
        allQuotientReceivedSpineToQuotient_chain2_translate]

  | _ => simp_all
end FiniteChains.Davis.Genus

/-! Polygon reconstruction yields a boundary supported on actual old cells.
All deck coefficients are retained in the actual quotient group.
 -/



namespace FiniteChains.Comb
open Nerve
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

theorem decodeOrdNerve2_cmap_homogeneous (f : P → Q) hf
    c (hc : c ∈ Inc P) (hd : lengthProjection 3 c = c) :
    decodeOrdNerve2 (cmap f c) = chain2 (orderCxMap f hf) (decodeOrdNerve2 c) := by
  have he := (ordNerveChain2_decode hc).trans hd
  calc
    _ = decodeOrdNerve2 (cmap f (ordNerveChain2 (decodeOrdNerve2 c))) := by rw [he]
    _ = _ := by rw [← ordNerveChain2_chain2 f hf, decodeOrdNerve2_encode]

variable {a : P}

theorem uOrderEdge_deck (g : Pi1 (orderCx P) a) (e : OrdEdge (UOrder P a)) :
    uOrderEdge ((orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onE e) =
      deckE g (uOrderEdge e) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (endV (deckV g e.1.1), endV (deckV g e.1.2)) = (endV e.1.1, endV e.1.2)
    simp [endV_deckV]

theorem uOrderHomInv_deckE (g : Pi1 (orderCx P) a) (e : UE (orderCx P) a) :
    uOrderHomInv.onE (deckE g e) =
      (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onE
        (uOrderHomInv.onE e) := by
  have hinv (e : UE (orderCx P) a) : uOrderEdge (uOrderHomInv.onE e) = e :=
    homInv_onE_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e
  apply uOrderEdge_injective
  rw [hinv, uOrderEdge_deck, hinv]

theorem uOrderHomInv_deckF (g : Pi1 (orderCx P) a) (t : UF (orderCx P) a) :
    uOrderHomInv.onF (deckF g t) =
      (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onF
        (uOrderHomInv.onF t) := by
  have hinv (t : UF (orderCx P) a) : uOrderFace (uOrderHomInv.onF t) = t :=
    homInv_onF_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
  apply uOrderFace_injective
  rw [hinv, uOrderFace_deck, hinv]

theorem universalNerveChain1_deck (g : Pi1 (orderCx P) a)
    (c : UE (orderCx P) a →₀ ℤ) :
    universalNerveChain1 (chain1 ((univDeck (orderCx P) a).cellHom g) c) =
      cmap (uOrderDeck g) (universalNerveChain1 c) := by
  have he : chain1 uOrderHomInv (chain1 ((univDeck (orderCx P) a).cellHom g) c) =
      chain1 (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone)
        (chain1 uOrderHomInv c) := by
    change Finsupp.mapDomain uOrderHomInv.onE (Finsupp.mapDomain (deckE g) c) =
      Finsupp.mapDomain _ (Finsupp.mapDomain uOrderHomInv.onE c)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext e
    exact uOrderHomInv_deckE g e
  change ordNerveChain1 (chain1 uOrderHomInv
    (chain1 ((univDeck (orderCx P) a).cellHom g) c)) = _
  rw [he, ordNerveChain1_chain1]
  rfl

theorem universalNerveChain2_deck (g : Pi1 (orderCx P) a)
    (c : UF (orderCx P) a →₀ ℤ) :
    universalNerveChain2 ((univDeck (orderCx P) a).faceChains g c) =
      cmap (uOrderDeck g) (universalNerveChain2 c) := by
  have he : chain2 uOrderHomInv ((univDeck (orderCx P) a).faceChains g c) =
      chain2 (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone)
        (chain2 uOrderHomInv c) := by
    change Finsupp.mapDomain uOrderHomInv.onF (Finsupp.mapDomain (deckF g) c) =
      Finsupp.mapDomain _ (Finsupp.mapDomain uOrderHomInv.onF c)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext t
    exact uOrderHomInv_deckF g t
  change ordNerveChain2 (chain2 uOrderHomInv
    ((univDeck (orderCx P) a).faceChains g c)) = _
  rw [he, ordNerveChain2_chain2]
  rfl

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

def namedAttachingDeck (g : NamedPolygonDeckGroup ρ q u) :
    namedAttachingCover q ρ u ≃o namedAttachingCover q ρ u where
  toFun p := ⟨uOrderDeck g p.1, by rw [uOrderDeck_end]; exact p.2⟩
  invFun p := ⟨uOrderDeck g⁻¹ p.1, by rw [uOrderDeck_end]; exact p.2⟩
  left_inv p := by
    apply Subtype.ext
    change deckV g⁻¹ (deckV g p.1) = p.1
    rw [← deckV_mul, inv_mul_cancel, deckV_one]
  right_inv p := by
    apply Subtype.ext
    change deckV g (deckV g⁻¹ p.1) = p.1
    rw [← deckV_mul, mul_inv_cancel, deckV_one]
  map_rel_iff' := (uOrderDeckOrderIso g).map_rel_iff

theorem namedAttachingIntoUniversal_deck_square (g : NamedPolygonDeckGroup ρ q u) :
    (namedAttachingIntoUniversal q ρ u).comp
      (orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone) =
      ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g).comp (namedAttachingIntoUniversal q ρ u) := by
  apply Hom.ext'
  · funext p; rfl
  · funext e
    exact uOrderEdge_deck g ((orderCxMap (Subtype.val : namedAttachingCover q ρ u → _)
      (fun _ _ h => h)).onE e)
  · funext t
    exact uOrderFace_deck g ((orderCxMap (Subtype.val : namedAttachingCover q ρ u → _)
      (fun _ _ h => h)).onF t)

theorem namedAttachingIntoUniversal_chain1_deck g
    c :
    chain1 (namedAttachingIntoUniversal q ρ u)
      (chain1 (orderCxMap (namedAttachingDeck ρ q u g)
        (namedAttachingDeck ρ q u g).monotone) c) =
      chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g)
          (chain1 (namedAttachingIntoUniversal q ρ u) c) := by
  rw [← chain1_comp_apply, namedAttachingIntoUniversal_deck_square, chain1_comp_apply]

theorem namedAttachingDeck_projection g
    p :
    qAttachingCoverEnd (namedQuotientBase ρ q u) (namedAttachingDeck ρ q u g p) =
      qAttachingCoverEnd (namedQuotientBase ρ q u) p := by
  change qPositiveOldOrderIso ⟨uOrderEnd (uOrderDeck g p.1), _⟩ =
    qPositiveOldOrderIso ⟨uOrderEnd p.1, _⟩
  congr 1
  exact Subtype.ext (uOrderDeck_end g p.1)

theorem namedAttachingSurfaceLowerLift_deck g
    p :
    attachingSurfaceLowerLift (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
      (namedQuotientPos_isConnected ρ q u) (namedAttachingDeck ρ q u g p) =
      uOrderDeck g (attachingSurfaceLowerLift (namedSurfaceLabel ρ q u)
        (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u) p) := by
  have h₁ := attachingSurfaceLowerLift_spec (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
    (namedAttachingDeck ρ q u g p)
  have h₂ := attachingSurfaceLowerLift_spec (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u) p
  apply (uOrderEnd_isPosetCover (namedQuotientPos_isConnected ρ q u)).down_inj
    h₁.1 ((uOrderDeckOrderIso g).monotone h₂.1)
  erw [h₁.2, uOrderDeck_end, h₂.2, namedAttachingDeck_projection]

theorem namedAttachingToSurface_deck g
    p :
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
      (namedQuotientPos_isConnected ρ q u) (namedAttachingDeck ρ q u g p) =
      namedSurfaceDeck ρ q u g
        (attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
          (namedQuotientPos_isConnected ρ q u) p) := by
  apply Subtype.ext
  exact Prod.ext (namedAttachingSurfaceLowerLift_deck ρ q u g p)
    (congrArg chainMax (namedAttachingDeck_projection ρ q u g p))

def namedAttachingNerveSurfaceChain :
    Ch (namedAttachingCover q ρ u) →+
      (StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ) :=
  normalizeOrdChain2.toAddMonoidHom.comp
    ((chain2 (orderCxMap
      (attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
        (namedQuotientPos_isConnected ρ q u))
      (attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
        (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)))).toAddMonoidHom.comp
      decodeOrdNerve2)

theorem namedAttachingNerveSurfaceChain_deck (g : NamedPolygonDeckGroup ρ q u)
    (c : Ch (namedAttachingCover q ρ u)) (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c) :
    namedAttachingNerveSurfaceChain ρ q u (cmap (namedAttachingDeck ρ q u g) c) =
      chain2 (strictOrderCxMap (namedSurfaceDeck ρ q u g)
        (namedSurfaceDeck ρ q u g).strictMono) (namedAttachingNerveSurfaceChain ρ q u c) := by
  let F : namedAttachingCover q ρ u → NamedSurfaceCover ρ q u :=
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
  have hF := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
  have hs : (orderCxMap F hF).comp
      (orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone) =
      (orderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).monotone).comp
        (orderCxMap F hF) := by
    apply Hom.ext'
    · funext p; exact namedAttachingToSurface_deck ρ q u g p
    · funext e
      apply Subtype.ext
      exact Prod.ext (namedAttachingToSurface_deck ρ q u g _)
        (namedAttachingToSurface_deck ρ q u g _)
    · funext t
      apply Subtype.ext
      exact Prod.ext (namedAttachingToSurface_deck ρ q u g _)
        (Prod.ext (namedAttachingToSurface_deck ρ q u g _)
          (namedAttachingToSurface_deck ρ q u g _))
  change normalizeOrdChain2 (chain2 (orderCxMap F hF)
    (decodeOrdNerve2 (cmap (namedAttachingDeck ρ q u g) c))) = _
  rw [decodeOrdNerve2_cmap_homogeneous _ (namedAttachingDeck ρ q u g).monotone c hc hd,
    ← chain2_comp_apply, hs, chain2_comp_apply, normalizeOrdChain2_strict_map]
  rfl

def namedAttachingNerveMultiple (c : Ch (namedAttachingCover q ρ u)) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) →ₗ[ℤ]
      Ch (namedAttachingCover q ρ u) :=
  (Finsupp.linearCombination ℤ (fun g => cmap (namedAttachingDeck ρ q u g) c)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

def namedQuotientNerveMultiple
    (c : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) →ₗ[ℤ]
      Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)) :=
  (Finsupp.linearCombination ℤ (fun g => cmap (uOrderDeck g) c)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[simp] theorem namedAttachingNerveMultiple_single c
    g n :
    namedAttachingNerveMultiple ρ q u c (MonoidAlgebra.single g n) =
      n • cmap (namedAttachingDeck ρ q u g) c := by
  unfold namedAttachingNerveMultiple
  simp [LinearMap.comp_apply, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

@[simp] theorem namedQuotientNerveMultiple_single
    c
    g n :
    namedQuotientNerveMultiple ρ q u c (MonoidAlgebra.single g n) =
      n • cmap (uOrderDeck g) c := by
  unfold namedQuotientNerveMultiple
  simp [LinearMap.comp_apply, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

theorem namedAttachingNerveMultiple_mem_inc c
    (hc : c ∈ Inc _) w :
    namedAttachingNerveMultiple ρ q u c w ∈ Inc _ := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      rw [namedAttachingNerveMultiple_single]
      exact AddSubgroup.zsmul_mem _
        (cmap_mem_inc_of_monotone (namedAttachingDeck ρ q u g).monotone hc) n

  | _ => aesop
theorem namedAttachingNerveMultiple_degree c
    k (hc : lengthProjection k c = c)
    w :
    lengthProjection k (namedAttachingNerveMultiple ρ q u c w) =
      namedAttachingNerveMultiple ρ q u c w := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n => simp_all [namedAttachingNerveMultiple_single, map_zsmul, lengthProjection_cmap]

  | _ => simp_all
theorem namedAttachingNerveSurfaceChain_multiple
    c (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c) v
    (hv : namedAttachingNerveSurfaceChain ρ q u c = namedPolygonFillingAt ρ q u v)
    w :
    namedAttachingNerveSurfaceChain ρ q u (namedAttachingNerveMultiple ρ q u c w) =
      namedPolygonMultipleAt ρ q u v w := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      rw [namedAttachingNerveMultiple_single, map_zsmul,
        namedAttachingNerveSurfaceChain_deck ρ q u g c hc hd, hv,
        namedPolygonMultipleAt]
      let f := fun g => chain2
        (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (namedPolygonFillingAt ρ q u v)
      change n • f g = Finsupp.linearCombination ℤ f (Finsupp.single g n)
      exact (Finsupp.linearCombination_single ℤ n g).symm


  | _ => simp_all
theorem namedQuotientNerveMultiple_add (c d)
    w :
    namedQuotientNerveMultiple ρ q u (c + d) w =
      namedQuotientNerveMultiple ρ q u c w + namedQuotientNerveMultiple ρ q u d w := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n => simp

  | _ => grind
theorem namedQuotientNerveMultiple_bdry (c)
    w :
    namedQuotientNerveMultiple ρ q u (Nerve.bdry c) w =
      Nerve.bdry (namedQuotientNerveMultiple ρ q u c w) := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      simp [namedQuotientNerveMultiple_single,
        map_zsmul, cmap_bdry]

  | _ => simp_all
theorem namedQuotientNerveMultiple_attaching c
    w :
    namedQuotientNerveMultiple ρ q u (cmap Subtype.val c) w =
      cmap Subtype.val (namedAttachingNerveMultiple ρ q u c w) := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      simp [namedQuotientNerveMultiple_single, namedAttachingNerveMultiple_single,
        map_zsmul, cmap_comp]
      rfl

  | _ => simp_all
theorem namedQuotientNerveMultiple_old (c)
    (hc : c ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    w :
    namedQuotientNerveMultiple ρ q u c w ∈ IncOn (fun p => InQOld (uOrderEnd p)) := by
  obtain ⟨d, hd, hdc⟩ := exists_preimage_of_mem_incOn
    (fun p : UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u) =>
      InQOld (uOrderEnd p)) hc
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      rw [namedQuotientNerveMultiple_single]
      apply AddSubgroup.zsmul_mem
      rw [← hdc, cmap_comp]
      exact cmap_mem_incOn_of_maps
        (f := fun p : {p : UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u) //
          InQOld (uOrderEnd p)} => uOrderDeck g p.1)
        ((uOrderDeckOrderIso g).monotone.comp (fun _ _ h => h))
        (fun p => by change InQOld (uOrderEnd (uOrderDeck g p.1)); rw [uOrderDeck_end]; exact p.2)
        hd

  | _ => aesop
theorem namedQuotientNerveMultiple_universal1
    c
    w :
    namedQuotientNerveMultiple ρ q u (universalNerveChain1 c) w =
      universalNerveChain1 (Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
          c) w.coeff) := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      rw [namedQuotientNerveMultiple_single,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, map_smul, universalNerveChain1_deck]

  | _ => simp_all
theorem namedQuotientNerveMultiple_universal2
    c
    w :
    namedQuotientNerveMultiple ρ q u (universalNerveChain2 c) w =
      universalNerveChain2 (Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          c) w.coeff) := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      rw [namedQuotientNerveMultiple_single,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, map_smul, universalNerveChain2_deck]

  | _ => simp_all
end FiniteChains.Davis.Genus

/-! An explicit degree-one polygon in actual pre-substitution old-cover
sheets. No arbitrary surface nullhomotopy is used to select its class.
Pending final Lean verification. -/


namespace FiniteChains.Davis.Genus
open Mirror Comb
variable (q : ℕ) [NeZero q]

local instance : Nonempty (GenusVertex q) := ⟨cV (gc q) (cyc (8 * q) 0)⟩

def universalSpineOldReceiverEquiv :
    PresGroup (namedSpinePresentation q) ≃*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q) :=
  MulEquiv.ofBijective (universalSpineOldReceiver q) (universalSpineOldReceiver_bijective q)

theorem universalSpineOldBase_eq : universalSpineOldBase q = posQCube (gBase q) := by
  change (genusSpineToOld q).onV ((markedSpineTree q).root).1 = _
  rw [markedSpineTree_root]
  rfl

theorem exists_universalOldCocycle :
    ∃ c : OrdCocycle (QOld (cmpRel (GenusVertex q))) (PresGroup (namedSpinePresentation q)),
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q),
        c.readPath p.1 = (universalSpineOldReceiverEquiv q).symm (Pi1.mk p) :=
  OrdCocycle.exists_of_monodromy isConnected_orderCx_qOld (universalSpineOldBase q)
    (universalSpineOldReceiverEquiv q).symm.toMonoidHom

def universalOldCocycle := Classical.choose (exists_universalOldCocycle q)

theorem universalOldCocycle_monodromy :
    (universalOldCocycle q).monodromy (universalSpineOldBase q) =
      (universalSpineOldReceiverEquiv q).symm.toMonoidHom := by
  apply MonoidHom.ext
  intro z
  induction z using Quotient.inductionOn with
  | h p => exact Classical.choose_spec (exists_universalOldCocycle q) p

theorem universalOldCocycle_monodromy_bijective :
    Function.Bijective ((universalOldCocycle q).monodromy (universalSpineOldBase q)) := by
  rw [universalOldCocycle_monodromy]
  exact (universalSpineOldReceiverEquiv q).symm.bijective

abbrev UniversalPolygonCover :=
  DescendedSurfaceCover (posQCube (A := cmpRel (GenusVertex q)))
    posQCube_monotone (universalOldCocycle q)

def universalPolygonProjection : UniversalPolygonCover q → GenusVertex q :=
  descendedSurfaceProjection posQCube posQCube_monotone (universalOldCocycle q)

theorem universalPolygonProjection_isPosetCover : IsPosetCover (universalPolygonProjection q) :=
  descendedSurfaceProjection_isPosetCover posQCube posQCube_monotone (universalOldCocycle q)

def universalPolygonRawPole : PolygonCoverPole (gc q) (universalPolygonProjection q) :=
  ⟨⟨cC (gc q), 1⟩, rfl⟩

def universalPolygonRaw := coveredPolygon (gc q) (universalPolygonProjection q)
  (universalPolygonProjection_isPosetCover q) (universalPolygonRawPole q)

def universalPolygonShift : UniversalPolygonCover q ≃o UniversalPolygonCover q :=
  (descendedSurfaceCocycle posQCube posQCube_monotone (universalOldCocycle q)).coverDeck
    ((universalPolygonRaw q).V (cyc (8 * q) 0)).sheet⁻¹

def universalPolygonPole : PolygonCoverPole (gc q) (universalPolygonProjection q) :=
  CoveredPolygon.mapPole (gc q) (universalPolygonProjection q) (universalPolygonProjection q)
    (universalPolygonShift q) (fun _ => rfl) (v := universalPolygonRawPole q)

/-- All polygon positions are translated together so the first boundary
vertex is in the identity sheet. The actual polygon orientation is retained. -/
def universalPolygon : CoveredPolygon (gc q) (universalPolygonProjection q)
    (universalPolygonPole q) :=
  (universalPolygonRaw q).map (gc q) (universalPolygonProjection q)
    (universalPolygonProjection q) (universalPolygonShift q)
    (universalPolygonShift q).monotone (fun _ => rfl)

theorem universalPolygon_initial_sheet :
    ((universalPolygon q).V (cyc (8 * q) 0)).sheet = 1 :=
  inv_mul_cancel _

def universalPolygonRealization :
    NeSpx (cmpRel (UniversalPolygonCover q)) → universalOldOrder q :=
  barycentricCoverRealization posQCube posQCube_monotone (universalOldCocycle q)
    (universalSpineOldBase q) isConnected_orderCx_qOld
    (universalOldCocycle_monodromy_bijective q)

theorem universalPolygonRealization_monotone : Monotone (universalPolygonRealization q) :=
  barycentricCoverRealization_monotone posQCube posQCube_monotone (universalOldCocycle q)
    (universalSpineOldBase q) isConnected_orderCx_qOld
    (universalOldCocycle_monodromy_bijective q)

def universalPolygonLift :
    Hom (orderCx (NeSpx (cmpRel (UniversalPolygonCover q))))
      (uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)) :=
  uOrderHom.comp (orderCxMap (universalPolygonRealization q) (universalPolygonRealization_monotone q))

theorem universalPolygonRealization_end (σ : NeSpx (cmpRel (UniversalPolygonCover q))) :
    uOrderEnd (universalPolygonRealization q σ) =
      posQCube (barycentricMap (universalPolygonProjection q)
        (universalPolygonProjection_isPosetCover q).mono σ) :=
  barycentricCoverRealization_end posQCube posQCube_monotone (universalOldCocycle q)
    (universalSpineOldBase q) isConnected_orderCx_qOld
    (universalOldCocycle_monodromy_bijective q) σ

theorem universalPolygonLift_projects :
    (univProj (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)).comp
      (universalPolygonLift q) =
      (surfCx (cmpRel (GenusVertex q))).comp
        (orderCxMap (barycentricMap (universalPolygonProjection q)
          (universalPolygonProjection_isPosetCover q).mono)
          (barycentricMap_monotone _ (universalPolygonProjection_isPosetCover q).mono)) := by
  apply Hom.ext'
  · funext σ
    exact universalPolygonRealization_end q σ
  · funext e
    apply Subtype.ext
    exact Prod.ext (universalPolygonRealization_end q e.1.1)
      (universalPolygonRealization_end q e.1.2)
  · funext t
    apply Subtype.ext
    exact Prod.ext (universalPolygonRealization_end q t.1.1)
      (Prod.ext (universalPolygonRealization_end q t.1.2.1)
        (universalPolygonRealization_end q t.1.2.2))

theorem universalPolygonLift_initial :
    (universalPolygonLift q).onV (spx1 ((universalPolygon q).V (cyc (8 * q) 0))) =
      UV.base _ (universalSpineOldBase q) := by
  apply (universalOldCocycle q).readVertex_fibre_injective (universalSpineOldBase q)
    (universalOldCocycle_monodromy_bijective q).1
  · change uOrderEnd (universalPolygonRealization q _) = _
    rw [universalPolygonRealization_end, barycentricMap_spx1,
      (universalPolygon q).projV, endV_base, universalSpineOldBase_eq]
    rfl
  · change (universalOldCocycle q).readVertex (universalSpineOldBase q)
      (barycentricCoverRealization posQCube posQCube_monotone (universalOldCocycle q)
        (universalSpineOldBase q) isConnected_orderCx_qOld
        (universalOldCocycle_monodromy_bijective q) _) = _
    rw [barycentricCoverRealization_read]
    simp [barycentricCoverReading, chainMax_spx1, descendedSurfaceSimplex,
      barycentricMap_spx1, descendedSurfaceProjection, OrdCocycle.val_refl, mul_one,
      universalPolygon_initial_sheet]

/-- The subdivided source polygon, now in actual old universal-cover cells. -/
def universalOldPolygonChain :
    (uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)).F →₀ ℤ :=
  chain2 (universalPolygonLift q)
    (barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental))

theorem universalOldPolygonChain_boundary :
    Comb.bdry2 _ (universalOldPolygonChain q) =
      pathChain (uLiftPath (mapPath (surfCx (cmpRel (GenusVertex q))) (bdPath (gc q) (8 * q)))
        (UV.base _ (universalSpineOldBase q))) := by
  rw [universalOldPolygonChain, bdry2_chain2,
    (universalPolygon q).subdivisionFundamental_boundary (gc q) (universalPolygonProjection q)]
  change Finsupp.mapDomain (universalPolygonLift q).onE (pathChain _) = _
  rw [← pathChain_map]
  apply congrArg pathChain
  have hp := isPath_mapPath (universalPolygonLift q)
    ((universalPolygon q).subdivisionBoundaryPath_isPath (gc q) (universalPolygonProjection q) (8 * q))
  rw [universalPolygonLift_initial] at hp
  have he := eq_uLiftPath_of_isPath _ _ _ hp
  have hproj : mapPath (univProj (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q))
      (mapPath (universalPolygonLift q)
        ((universalPolygon q).subdivisionBoundaryPath (gc q) (universalPolygonProjection q) (8 * q))) =
      mapPath (surfCx (cmpRel (GenusVertex q))) (bdPath (gc q) (8 * q)) := by
    rw [mapPath_comp, universalPolygonLift_projects, ← mapPath_comp,
      (universalPolygon q).subdivisionBoundaryPath_projection (gc q)
        (universalPolygonProjection q) (universalPolygonProjection_isPosetCover q)]
    congr 2 <;> exact Subsingleton.elim _ _
  rw [hproj] at he
  exact he

end FiniteChains.Davis.Genus

/-! Transport of the explicit pre-substitution degree-one polygon to the
actual named quotient. All chains retain their actual cover sheets.
 -/


namespace FiniteChains.Comb
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

theorem cellularOrderHom_vertex_monotone (f : Hom (orderCx P) (orderCx Q)) :
    Monotone (show P → Q from f.onV) := by
  intro a b hab
  let e : OrdEdge P := ⟨(a, b), hab⟩
  have h := (f.onE e).2
  have hs : (f.onE e).1.1 = f.onV a := f.src_onE e
  have ht : (f.onE e).1.2 = f.onV b := f.tgt_onE e
  simp_all

variable {a : P}

theorem universalNerveChain2_uOrderHom (c : OrdTri (UOrder P a) →₀ ℤ) :
    universalNerveChain2 (chain2 uOrderHom c) = ordNerveChain2 c := by
  change ordNerveChain2
    (Finsupp.mapDomain uOrderHomInv.onF (Finsupp.mapDomain uOrderHom.onF c)) = _
  rw [← Finsupp.mapDomain_comp]
  have h : (uOrderHomInv (P := P) (a := a)).onF ∘ uOrderHom.onF = id := by
    funext t
    exact homInv_onF_comp uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
  rw [h, Finsupp.mapDomain_id]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Comb BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

/-- The source old-cover base is the actual spanning-tree root. The same
cylinder path used by the received comparison transports it to the quotient base. -/
def universalOldToNamedQuotient :
    Hom (uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q))
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (univLift (orderCx (QOld (cmpRel (GenusVertex q))))
      (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q))

def universalOldToNamedOrder (p : universalOldOrder q) :
    UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u) :=
  (universalOldToNamedQuotient ρ q u).onV p

theorem universalOldToNamedOrder_monotone : Monotone (universalOldToNamedOrder ρ q u) := by
  have hm := cellularOrderHom_vertex_monotone
    (uOrderHomInv.comp ((universalOldToNamedQuotient ρ q u).comp uOrderHom))
  intro p r hpr
  have h := hm hpr
  change @LE.le (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)) inferInstance
    (uOrderHomInv.onV (universalOldToNamedOrder ρ q u p))
    (uOrderHomInv.onV (universalOldToNamedOrder ρ q u r)) at h
  simpa [uOrderHomInv_vertex] using h

theorem universalOldToNamedOrder_end p :
    uOrderEnd (universalOldToNamedOrder ρ q u p) =
      qOldIncl (att := namedAtt ρ q u) (uOrderEnd p) := by
  change endV (pathTransportV (spineQuotientCylinderPath_isPath q ρ u)
    (univLiftV (universalSpineOldBase q) (oldIntoNamedQuotient q ρ u) p)) = _
  rw [endV_pathTransportV, endV_univLiftV]
  rfl

theorem universalOldToNamedOrder_edge e :
    uOrderEdge ((orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)).onE e) =
      (universalOldToNamedQuotient ρ q u).onE (uOrderEdge e) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact Prod.ext (universalOldToNamedOrder_end ρ q u e.1.1)
      (universalOldToNamedOrder_end ρ q u e.1.2)

theorem universalOldToNamedOrder_face t :
    uOrderFace ((orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)).onF t) =
      (universalOldToNamedQuotient ρ q u).onF (uOrderFace t) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact Prod.ext (universalOldToNamedOrder_end ρ q u t.1.1)
      (Prod.ext (universalOldToNamedOrder_end ρ q u t.1.2.1)
        (universalOldToNamedOrder_end ρ q u t.1.2.2))

theorem universalOldToNamedOrder_square :
    uOrderHom.comp (orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)) =
      (universalOldToNamedQuotient ρ q u).comp uOrderHom := by
  apply Hom.ext'
  · funext p; rfl
  · funext e; exact universalOldToNamedOrder_edge ρ q u e
  · funext t; exact universalOldToNamedOrder_face ρ q u t

theorem universalOldToNamedQuotient_nerve_chain2
    (c : (uCover (orderCx (QOld (cmpRel (GenusVertex q))))
      (universalSpineOldBase q)).F →₀ ℤ) :
    universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u) c) =
      cmap (universalOldToNamedOrder ρ q u) (universalNerveChain2 c) := by
  have hsource : chain2 uOrderHom (chain2 uOrderHomInv c) = c := by
    change Finsupp.mapDomain uOrderHom.onF (Finsupp.mapDomain uOrderHomInv.onF c) = c
    rw [← Finsupp.mapDomain_comp]
    have hi : uOrderHom.onF ∘ (uOrderHomInv
        (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q)).onF = id := by
      funext t
      exact homInv_onF_apply uOrderHom Function.bijective_id
        ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
        ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
    rw [hi, Finsupp.mapDomain_id]
  calc
    _ = universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u)
        (chain2 uOrderHom (chain2 uOrderHomInv c))) := by rw [hsource]
    _ = universalNerveChain2 (chain2 uOrderHom
        (chain2 (orderCxMap (universalOldToNamedOrder ρ q u)
          (universalOldToNamedOrder_monotone ρ q u)) (chain2 uOrderHomInv c))) := by
      rw [← chain2_comp_apply, ← universalOldToNamedOrder_square, chain2_comp_apply]
    _ = _ := by
      rw [universalNerveChain2_uOrderHom, ordNerveChain2_chain2]
      rfl

theorem universalOldToNamedOrder_nerve_old c
    (hc : c ∈ Inc _) :
    cmap (universalOldToNamedOrder ρ q u) c ∈
      IncOn (fun p => InQOld (uOrderEnd p)) := by
  apply cmap_mem_incOn_of_maps (universalOldToNamedOrder_monotone ρ q u) _ hc
  intro p
  rw [universalOldToNamedOrder_end]
  trivial

/-- The entire barycentric source cover maps into the genuine attaching
intersection, before applying the last-vertex projection. -/
def universalPolygonAttachingRealization
    (σ : NeSpx (cmpRel (UniversalPolygonCover q))) : namedAttachingCover q ρ u :=
  ⟨universalOldToNamedOrder ρ q u (universalPolygonRealization q σ), by
    rw [universalOldToNamedOrder_end, universalPolygonRealization_end]
    exact ⟨trivial, rfl⟩⟩

theorem universalPolygonAttachingRealization_monotone :
    Monotone (universalPolygonAttachingRealization ρ q u) :=
  (universalOldToNamedOrder_monotone ρ q u).comp (universalPolygonRealization_monotone q)

theorem universalPolygonAttachingRealization_projection
    (σ : NeSpx (cmpRel (UniversalPolygonCover q))) :
    qAttachingCoverEnd (namedQuotientBase ρ q u)
      (universalPolygonAttachingRealization ρ q u σ) =
      barycentricMap (universalPolygonProjection q)
        (universalPolygonProjection_isPosetCover q).mono σ := by
  have h := qAttachingCoverEnd_spec (namedQuotientBase ρ q u)
    (universalPolygonAttachingRealization ρ q u σ)
  erw [universalOldToNamedOrder_end, universalPolygonRealization_end] at h
  exact Subtype.ext (congrArg (fun t : QOld (cmpRel (GenusVertex q)) => t.1.spx)
    (Sum.inl.inj h))

def universalPolygonToNamedSurface (p : UniversalPolygonCover q) : NamedSurfaceCover ρ q u :=
  attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
      (universalPolygonAttachingRealization ρ q u (spx1 p))

theorem universalPolygonToNamedSurface_projection p :
    namedSurfaceProjection ρ q u (universalPolygonToNamedSurface ρ q u p) =
      universalPolygonProjection q p := by
  change chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
    (universalPolygonAttachingRealization ρ q u (spx1 p))) = _
  rw [universalPolygonAttachingRealization_projection, barycentricMap_spx1, chainMax_spx1]

theorem universalPolygonToNamedSurface_monotone :
    Monotone (universalPolygonToNamedSurface ρ q u) := by
  intro p r hpr
  let T := attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
  have hT := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
  let s := universalPolygonAttachingRealization ρ q u (spx2 hpr)
  have hp :=
    hT (universalPolygonAttachingRealization_monotone ρ q u (spx1_le_spx2_left hpr))
  have hr : universalPolygonToNamedSurface ρ q u r ≤ T s :=
    hT (universalPolygonAttachingRealization_monotone ρ q u (spx1_le_spx2_right hpr))
  have he : universalPolygonToNamedSurface ρ q u r = T s := by
    apply (namedSurfaceProjection_isPosetCover ρ q u).down_inj hr le_rfl
    rw [universalPolygonToNamedSurface_projection]
    change universalPolygonProjection q r =
      chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
        (universalPolygonAttachingRealization ρ q u (spx2 hpr)))
    rw [universalPolygonAttachingRealization_projection,
      barycentricMap_spx2]
    letI : DecidableEq (GenusVertex q) := Classical.decEq _
    exact (chainMax_spx2 ((universalPolygonProjection_isPosetCover q).mono hpr)).symm
  exact he.symm ▸ hp

theorem universalPolygonToNamedSurface_strictMono :
    StrictMono (universalPolygonToNamedSurface ρ q u) := by
  intro p r hpr
  apply lt_of_le_of_ne (universalPolygonToNamedSurface_monotone ρ q u hpr.le)
  intro he
  have hp := congrArg (namedSurfaceProjection ρ q u) he
  rw [universalPolygonToNamedSurface_projection, universalPolygonToNamedSurface_projection] at hp
  exact hpr.ne ((universalPolygonProjection_isPosetCover q).up_inj le_rfl hpr.le hp)

/-- Singleton lifts and general simplex lifts give the same surface sheet
at the maximal original cell. This is stronger than equality after projection. -/
theorem universalPolygonAttachingRealization_lastVertex
    (σ : NeSpx (cmpRel (UniversalPolygonCover q))) :
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
      (namedQuotientPos_isConnected ρ q u) (universalPolygonAttachingRealization ρ q u σ) =
      universalPolygonToNamedSurface ρ q u (chainMax σ) := by
  have hs : spx1 (chainMax σ) ≤ σ := by
    intro p hp
    have he : p = chainMax σ := by simpa using hp
    rw [he]
    exact chainMax_mem σ
  have hm := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
      (universalPolygonAttachingRealization_monotone ρ q u hs)
  apply Eq.symm
  apply (namedSurfaceProjection_isPosetCover ρ q u).down_inj hm le_rfl
  erw [universalPolygonToNamedSurface_projection]
  change universalPolygonProjection q (chainMax σ) =
    chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (universalPolygonAttachingRealization ρ q u σ))
  rw [universalPolygonAttachingRealization_projection]
  erw [chainMax_barycentricMap]

def transportedUniversalPolygonPole : NamedPolygonPole ρ q u :=
  ⟨universalPolygonToNamedSurface ρ q u (universalPolygonPole q).1,
    (universalPolygonToNamedSurface_projection ρ q u _).trans (universalPolygonPole q).2⟩

theorem universalPolygonToNamedSurface_fundamental :
    chain2 (strictOrderCxMap (universalPolygonToNamedSurface ρ q u)
      (universalPolygonToNamedSurface_strictMono ρ q u)) (universalPolygon q).cellularFundamental =
      namedPolygonFillingAt ρ q u (transportedUniversalPolygonPole ρ q u) := by
  have hsource : (universalPolygon q).cellularFundamental =
      polygonCoverFilling (gc q) (universalPolygonProjection q)
        (universalPolygonProjection_isPosetCover q) (universalPolygonPole q) :=
    CoveredPolygon.cellularFundamental_unique (gc q) (universalPolygonProjection q)
      (universalPolygonProjection_isPosetCover q) (universalPolygon q) _
  rw [hsource]
  exact polygonCoverFilling_map (gc q) (universalPolygonProjection q)
    (universalPolygonProjection_isPosetCover q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) (universalPolygonToNamedSurface ρ q u)
    (universalPolygonToNamedSurface_strictMono ρ q u)
    (universalPolygonToNamedSurface_projection ρ q u) (universalPolygonPole q)

def transportedUniversalPolygonAttachingChain : Ch (namedAttachingCover q ρ u) :=
  ordNerveChain2 (chain2 (orderCxMap (universalPolygonAttachingRealization ρ q u)
    (universalPolygonAttachingRealization_monotone ρ q u))
      (barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental)))

theorem transportedUniversalPolygonAttachingChain_mem_inc :
    transportedUniversalPolygonAttachingChain ρ q u ∈ Inc _ := ordNerveChain2_mem_inc _

theorem transportedUniversalPolygonAttachingChain_degree :
    lengthProjection 3 (transportedUniversalPolygonAttachingChain ρ q u) =
      transportedUniversalPolygonAttachingChain ρ q u := ordNerveChain2_lengthProjection _

/-- Exact normalization to the actual lifted degree-one filling, at its
transported pole. No arbitrary nullhomotopy enters this identity. -/
theorem transportedUniversalPolygonAttachingChain_normalized :
    namedAttachingNerveSurfaceChain ρ q u (transportedUniversalPolygonAttachingChain ρ q u) =
      namedPolygonFillingAt ρ q u (transportedUniversalPolygonPole ρ q u) := by
  let F : namedAttachingCover q ρ u → NamedSurfaceCover ρ q u :=
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
  have hF := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
  have hs : (orderCxMap F hF).comp
      (orderCxMap (universalPolygonAttachingRealization ρ q u)
        (universalPolygonAttachingRealization_monotone ρ q u)) =
      (orderCxMap (universalPolygonToNamedSurface ρ q u)
        (universalPolygonToNamedSurface_monotone ρ q u)).comp
          (orderCxMap (chainMax (P := UniversalPolygonCover q)) chainMax_monotone) := by
    apply Hom.ext'
    · funext σ; exact universalPolygonAttachingRealization_lastVertex ρ q u σ
    · funext e
      apply Subtype.ext
      exact Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
        (universalPolygonAttachingRealization_lastVertex ρ q u _)
    · funext t
      apply Subtype.ext
      exact Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
        (Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
          (universalPolygonAttachingRealization_lastVertex ρ q u _))
  change normalizeOrdChain2 (chain2 (orderCxMap F hF)
    (decodeOrdNerve2 (ordNerveChain2 (chain2
      (orderCxMap (universalPolygonAttachingRealization ρ q u)
        (universalPolygonAttachingRealization_monotone ρ q u))
      (barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental)))))) = _
  rw [decodeOrdNerve2_encode]
  rw [← chain2_comp_apply, hs, chain2_comp_apply,
    normalizeOrdChain2_strict_map _ (universalPolygonToNamedSurface_strictMono ρ q u),
    barycentricChain2_lastVertex]
  exact universalPolygonToNamedSurface_fundamental ρ q u

theorem universalPolygonAttachingRealization_square :
    (namedAttachingIntoUniversal q ρ u).comp
      (orderCxMap (universalPolygonAttachingRealization ρ q u)
        (universalPolygonAttachingRealization_monotone ρ q u)) =
      (universalOldToNamedQuotient ρ q u).comp (universalPolygonLift q) := by
  apply Hom.ext'
  · funext σ; rfl
  · funext e
    exact universalOldToNamedOrder_edge ρ q u
      ((orderCxMap (universalPolygonRealization q) (universalPolygonRealization_monotone q)).onE e)
  · funext t
    exact universalOldToNamedOrder_face ρ q u
      ((orderCxMap (universalPolygonRealization q) (universalPolygonRealization_monotone q)).onF t)

/-- The reference in the attaching intersection is the exact image of the
source old-cover polygon, with every sheet and face coefficient unchanged. -/
theorem transportedUniversalPolygonAttachingChain_image :
    cmap (Subtype.val : namedAttachingCover q ρ u → _)
      (transportedUniversalPolygonAttachingChain ρ q u) =
      universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u)
        (universalOldPolygonChain q)) := by
  let b := barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental)
  have he (c : OrdTri (namedAttachingCover q ρ u) →₀ ℤ) :
      universalNerveChain2 (chain2 (namedAttachingIntoUniversal q ρ u) c) =
        cmap Subtype.val (ordNerveChain2 c) := by
    rw [namedAttachingIntoUniversal, chain2_comp_apply,
      universalNerveChain2_uOrderHom, ordNerveChain2_chain2]
  erw [← he, ← chain2_comp_apply, universalPolygonAttachingRealization_square,
    chain2_comp_apply]
  rfl

/-- Any source old-cover chain in the selected polygon class is transported
to the explicit degree-one attaching reference, with an actual old correction. -/
theorem universalOldToNamedQuotient_polygon_reference
    c
    (hgeometry : ∃ y ∈ Inc (universalOldOrder q),
      universalNerveChain2 c = universalNerveChain2 (universalOldPolygonChain q) + Nerve.bdry y) :
    ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
      universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u) c) =
        cmap Subtype.val (transportedUniversalPolygonAttachingChain ρ q u) + Nerve.bdry y := by
  obtain ⟨y, hy, hcy⟩ := hgeometry
  refine ⟨cmap (universalOldToNamedOrder ρ q u) y,
    universalOldToNamedOrder_nerve_old ρ q u y hy, ?_⟩
  rw [universalOldToNamedQuotient_nerve_chain2, hcy, map_add, cmap_bdry,
    ← universalOldToNamedQuotient_nerve_chain2, ← transportedUniversalPolygonAttachingChain_image]

end FiniteChains.Davis.Genus

/-! The pre-substitution correction uses precisely the old marking corrections
already used after substitution. Pending final Lean verification. -/


namespace FiniteChains.Davis.Genus
open Mirror Comb
variable (q : ℕ) [NeZero q]

theorem universalOldBasePath :
    IsPath (spineOldCx q).src (spineOldCx q).tgt []
      (universalSpineOldBase q) (spineOldBase q) := universalSpineOldBase_eq q

def universalOldBaseTransport :
    Hom (uCover (spineOldCx q) (spineOldBase q))
      (uCover (spineOldCx q) (universalSpineOldBase q)) :=
  uCoverPathTransport (universalOldBasePath q)

theorem universalOldBaseTransport_base :
    (universalOldBaseTransport q).onV (UV.base (spineOldCx q) (spineOldBase q)) =
      UV.base (spineOldCx q) (universalSpineOldBase q) := rfl

def universalSpineMarkingChains :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (uLiftPath (spineOldMarking q x.2)
    (deckV (universalSpineOldReceiver q x.1) (UV.base (spineOldCx q) (universalSpineOldBase q)))))

def universalSurfaceMarkingChains :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (uLiftPath (surfaceOldMarking q x.2)
    (deckV (universalSpineOldReceiver q x.1) (UV.base (spineOldCx q) (universalSpineOldBase q)))))

def universalOldMarkingCorrection (g : PresGroup (namedSpinePresentation q)) (i : Fin q × Bool) :
    (uCover (spineOldCx q) (universalSpineOldBase q)).F →₀ ℤ :=
  (univDeck (spineOldCx q) (universalSpineOldBase q)).faceChains
    (universalSpineOldReceiver q g)
    (chain2 (universalOldBaseTransport q) (spineOldMarkingCorrection q i))

theorem universalOldMarkingCorrection_boundary
    g i :
    Comb.bdry2 _ (universalOldMarkingCorrection q g i) =
      pathChain (uLiftPath (spineOldMarking q i)
        (deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)))) -
      pathChain (uLiftPath (surfaceOldMarking q i)
        (deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)))) := by
  rw [universalOldMarkingCorrection, DeckAction.faceChains_boundary, bdry2_chain2,
    spineOldMarkingCorrection_boundary, map_sub, map_sub]
  have hp : IsPath (spineOldCx q).src (spineOldCx q).tgt (spineOldMarking q i)
      (endV (UV.base (spineOldCx q) (universalSpineOldBase q))) (universalSpineOldBase q) := by
    rw [endV_base, universalSpineOldBase_eq]
    exact spineOldMarking_isPath q i
  have hs : IsPath (spineOldCx q).src (spineOldCx q).tgt (surfaceOldMarking q i)
      (endV (UV.base (spineOldCx q) (universalSpineOldBase q))) (universalSpineOldBase q) := by
    rw [endV_base, universalSpineOldBase_eq]
    exact surfaceOldMarking_isPath q i
  rw [universalOldBaseTransport,
    uCoverPathTransport_pathChain _ _ (spineOldMarking_isPath q i),
    uCoverPathTransport_pathChain _ _ (surfaceOldMarking_isPath q i)]
  erw [universalOldBaseTransport_base, univDeck_pathChain _ _ _ hp,
    univDeck_pathChain _ _ _ hs]

def universalOldMarkingCorrections :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => universalOldMarkingCorrection q x.1 x.2)

theorem universalOldMarkingCorrections_boundary
    c :
    Comb.bdry2 _ (universalOldMarkingCorrections q c) =
      universalSpineMarkingChains q c - universalSurfaceMarkingChains q c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [map_add, map_add, hc, hd, map_add, map_add]
    abel
  | single x n =>
    simp [universalOldMarkingCorrections, universalSpineMarkingChains,
      universalSurfaceMarkingChains, Finsupp.linearCombination_single, map_smul,
      universalOldMarkingCorrection_boundary, smul_sub]

theorem universalSpine_marking_path i :
    mapPath (universalSpineToOld q) (treeMarkedSpineLoop q i).1 = spineOldMarking q i := by
  erw [← mapPath_comp, markedSpineLoop_inclusion]
  rfl

theorem universalSpine_receiver_root g :
    ReceivedTree.receiverVertex (markedSpineTree q) (universalSpineToOld q)
      (universalSpineOldReceiver q) g (markedSpineTree q).root =
        deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)) := by simp [ReceivedTree.receiverVertex, SpanningTree.mappedTreeReference, SpanningTree.treePath_root]

theorem universalSpineMarkingChains_eq
    c :
    chain1 (universalNamedSpineComparison q)
      (ReceivedTree.markedChainMap (markedSpineTree q) (universalSpineWordReceiver q)
        (fun i => (treeMarkedSpineLoop q i).1) c) = universalSpineMarkingChains q c := by
  rw [universalNamedSpineComparison, ReceivedTree.comparison_markedChainMap]
  induction c using Finsupp.induction_linear with
  | single x n =>
    simp [ReceivedTree.geometricMarkedChainMap, universalSpineMarkingChains,
      Finsupp.linearCombination_single, universalSpine_marking_path, universalSpine_receiver_root]

  | _ => simp_all
def universalReferenceMarkingCoefficients :
    (PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ :=
  (ReceivedTree.cellCoordinates (Fin q × Bool)).symm (namedSpineSurfaceMarkingCoefficient q)

def universalReferenceOldChain :
    (uCover (spineOldCx q) (universalSpineOldBase q)).F →₀ ℤ :=
  universalOldPolygonChain q + universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)

/-- Once the exact polygon boundary is read in marked Fox coordinates, the
prescribed old class has precisely the original received-spine boundary. -/
theorem universalReferenceOldChain_boundary
    (hpolygon : Comb.bdry2 _ (universalOldPolygonChain q) =
      universalSurfaceMarkingChains q (universalReferenceMarkingCoefficients q)) :
    Comb.bdry2 _ (universalReferenceOldChain q) =
      chain1 (universalNamedSpineComparison q)
        (ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q)) := by
  rw [ReceivedTree.markedChain, universalSpineMarkingChains_eq, universalReferenceOldChain, map_add, hpolygon, universalOldMarkingCorrections_boundary]
  abel

end FiniteChains.Davis.Genus

/-! The explicit degree-one polygon has exactly the prescribed named Fox
boundary in the original universal old cover. Awaiting Lean verification. -/

namespace FiniteChains.Comb
theorem wordPath_map_values {X Y : Complex2.{u}} {a} {b} {I : Type v}
    f (p : I → Loop X a) (r : I → Loop Y b)
    (hr : ∀ i, (r i).1 = mapPath f (p i).1) l :
    wordPath r l = mapPath f (wordPath p l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      obtain ⟨i, t⟩ := x
      cases t <;> simp [wordPath_cons, germLoopPath_pos, germLoopPath_neg,
        hr, ih, mapPath_append, mapPath_revPath]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb
variable (q : ℕ) [NeZero q]

def universalOldSurfaceLoop (i : Fin q × Bool) :
    Loop (spineOldCx q) (universalSpineOldBase q) :=
  ⟨surfaceOldMarking q i, by
    rw [universalSpineOldBase_eq]
    exact surfaceOldMarking_isPath q i⟩

theorem universalSpineOldReceiver_marked i :
    universalSpineOldReceiver q (QuotientGroup.mk (FreeGroup.of (Sum.inr i))) =
      Pi1.mk (universalOldSurfaceLoop q i) := by
  rw [← namedSpinePi1Equiv_marked q i]
  change pi1Map (universalSpineToOld q) (markedSpineTree q).root
    ((namedSpinePi1Equiv q).symm
      ((namedSpinePi1Equiv q) (Pi1.mk (treeMarkedSpineLoop q i)))) = _
  rw [MulEquiv.symm_apply_apply]
  apply Quotient.sound
  change Htpy (spineOldCx q) (universalSpineOldBase q) (universalSpineOldBase q)
    (mapPath (universalSpineToOld q) (treeMarkedSpineLoop q i).1) (surfaceOldMarking q i)
  rw [universalSpine_marking_path, universalSpineOldBase_eq]
  exact spineMarkedLoop_toOld_htpy q i

/-- Internal generators do not occur in the polygon word. Representatives
are chosen only to apply the general word-chain dictionary on the full named
alphabet; the marked loops remain the original explicit surface paths. -/
def universalOldNamedLoop : NamedSpineGen q → Loop (spineOldCx q) (universalSpineOldBase q)
  | .inl z => Classical.choose (Quotient.exists_rep
      (universalSpineOldReceiver q (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))))
  | .inr i => universalOldSurfaceLoop q i

theorem universalOldNamedLoop_class a :
    universalSpineOldReceiver q (qof (relSub (namedSpinePresentation q)) a) =
      Pi1.mk (universalOldNamedLoop q a) := by
  cases a with
  | inl z => exact (Classical.choose_spec (Quotient.exists_rep
      (universalSpineOldReceiver q (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))))).symm
  | inr i => exact universalSpineOldReceiver_marked q i

theorem universalOldNamedLoop_polygon_word :
    wordPath (universalOldNamedLoop q)
      (genusNamedSurfaceLetters (I := SpinePresentationGen q) q) =
    mapPath (surfCx (cmpRel (GenusVertex q))) (bdPath (gc q) (8 * q)) := by
  rw [genusNamedSurfaceLetters, wordPath_map_letters]
  rw [wordPath_map_values (surfCx (cmpRel (GenusVertex q))) (finiteMarkedLoops q)
    (fun i => universalOldNamedLoop q (Sum.inr i)) (fun _ => rfl)]
  rw [genusSurfaceLetters_wordPath]

theorem universalPolygonFoxCoordinates :
    (coords (relSub (namedSpinePresentation q)) (NamedSpineGen q)).symm
      (fun a => proj (relSub (namedSpinePresentation q)) (fox a (namedSpineSurfaceWord q))) =
    Finsupp.mapDomain
      (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) => (x.1, Sum.inr x.2))
      (universalReferenceMarkingCoefficients q) := by
  apply (coords (relSub (namedSpinePresentation q)) (NamedSpineGen q)).injective
  rw [LinearEquiv.apply_symm_apply]
  funext a
  ext g
  rw [coords_apply]
  cases a with
  | inl z => simp [namedSpineSurfaceWord_fox_internal, map_zero, Finsupp.zero_apply, Finsupp.mapDomain_notin_range, Sum.inr_ne_inl]
  | inr i =>
      have hinj : Function.Injective
          (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) =>
            (x.1, Sum.inr (α := SpinePresentationGen q) x.2)) := by
        intro x y h
        exact Prod.ext
          (congrArg (fun z : PresGroup (namedSpinePresentation q) × NamedSpineGen q => z.1) h)
          (Sum.inr.inj (congrArg
            (fun z : PresGroup (namedSpinePresentation q) × NamedSpineGen q => z.2) h))
      erw [Finsupp.mapDomain_apply_of_injective hinj (a := (g, i))]
      erw [← ReceivedTree.cellCoordinates_apply (Fin q × Bool)
        (universalReferenceMarkingCoefficients q) i g]

theorem universalOldNamedLoop_chainMap_marked
    c :
    loopCoefficientChainMap (relSub (namedSpinePresentation q))
      (universalOldNamedLoop q) (universalSpineOldReceiver q)
      (Finsupp.mapDomain (fun x => (x.1, Sum.inr x.2)) c) =
    universalSurfaceMarkingChains q c := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      simp [Finsupp.mapDomain_single, loopCoefficientChainMap,
        universalSurfaceMarkingChains, Finsupp.linearCombination_single,
        universalOldNamedLoop, universalOldSurfaceLoop, loopCoefficientVertex]

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
/-- No degree or boundary hypothesis is left: the explicitly constructed
polygon boundary is exactly the original named surface Fox gradient. -/
theorem universalOldPolygonChain_boundary_marked :
    Comb.bdry2 _ (universalOldPolygonChain q) =
      universalSurfaceMarkingChains q (universalReferenceMarkingCoefficients q) := by
  rw [universalOldPolygonChain_boundary, ← universalOldNamedLoop_polygon_word]
  rw [lifted_wordPath_fox (relSub (namedSpinePresentation q))
    (universalOldNamedLoop q) (universalSpineOldReceiver q) (universalOldNamedLoop_class q)]
  rw [genusNamedSurfaceLetters_mk]
  erw [universalPolygonFoxCoordinates, universalOldNamedLoop_chainMap_marked]


theorem normalizedSpineReference_exists :
    ∃ d,
      Comb.bdry2 (universalNamedSpineCover q) d =
        ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) ∧
      ∃ y ∈ Nerve.Inc (universalOldOrder q),
        universalNerveChain2 (universalReferenceOldChain q) =
          universalNerveChain2 (chain2 (universalNamedSpineComparison q) d) + Nerve.bdry y := by
  obtain ⟨d, hd⟩ := exists_universalNamedSpine_markedFilling q
  have hz : Comb.bdry2 _ (universalReferenceOldChain q) =
      chain1 (universalNamedSpineComparison q) (Comb.bdry2 (universalNamedSpineCover q) d) := by
    rw [hd]
    exact universalReferenceOldChain_boundary q (universalOldPolygonChain_boundary_marked q)
  obtain ⟨d', hd', y, hy, hzy⟩ := universalSpine_adjust_to_chain q d (universalReferenceOldChain q) hz
  grind

/-- Genuine received-spine coordinates of the geometrically normalized
surface filling. This choice uses no core or substituted word. -/
def normalizedSpineReference : (universalNamedSpineCover q).F →₀ ℤ :=
  Classical.choose (normalizedSpineReference_exists q)

theorem normalizedSpineReference_boundary :
    Comb.bdry2 (universalNamedSpineCover q) (normalizedSpineReference q) =
      ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
        (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) :=
  (Classical.choose_spec (normalizedSpineReference_exists q)).1

theorem normalizedSpineReference_geometry :
    ∃ y ∈ Nerve.Inc (universalOldOrder q),
      universalNerveChain2 (universalReferenceOldChain q) =
        universalNerveChain2 (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q)) +
          Nerve.bdry y :=
  (Classical.choose_spec (normalizedSpineReference_exists q)).2

/-- After removing the exact old marking correction, the chosen chain
represents the actual degree-one source polygon modulo an old three-boundary. -/
theorem normalizedSpineReference_corrected_geometry :
    ∃ y ∈ Nerve.Inc (universalOldOrder q),
      universalNerveChain2
        (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q) -
          universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)) =
        universalNerveChain2 (universalOldPolygonChain q) + Nerve.bdry y := by
  obtain ⟨y, hy, hzy⟩ := normalizedSpineReference_geometry q
  refine ⟨-y, (Nerve.Inc _).neg_mem hy, ?_⟩
  rw [universalReferenceOldChain, map_add] at hzy
  rw [map_sub, map_neg]
  grind

end FiniteChains.Davis.Genus

/-!
Finite-support generation for the actual arbitrary family of genus spines.
The surface filling is chosen in the marked spine before substituting any old
words, with the old geometric class of the explicit degree-one polygon.
B1 is proved by Fox naturality. The actual individual factors embed in
the simultaneous group, so principal generation in those factors implies the
family B2 by group-ring base change. The sole remaining geometric input is the
explicit individual B2 for this marked surface filling.

Written proof terms; this source has not been compiled under the current workflow.
-/



namespace FiniteChains

/-- Fox chain rule for a finite source alphabet and an arbitrary target alphabet. -/
theorem fox_wordHom_chainRule {A B : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] (φ : FreeGroup A →* FreeGroup B) b w :
    fox b (φ w) = ∑ i : A,
      MonoidAlgebra.mapDomainRingHom ℤ φ (fox i w) * fox b (φ (FreeGroup.of i)) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => simp [fox_of]
  | inv_of j ih =>
      rw [map_inv, fox_inv, ih]
      simp only [fox_inv, map_neg, map_mul, groupRingMap_grp]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_inv]
      simp
  | mul v w hv hw =>
      rw [map_mul, fox_mul, hv, hw]
      simp only [fox_mul, map_add, map_mul, groupRingMap_grp, add_mul]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)

end FiniteChains

namespace FiniteChains.Davis.Genus

open Mirror PresModel BlockFamily

/-- The genuine marked surface word, prior to any substitution in a core. -/
def markedSpineSurfaceWord n [NeZero n] : FreeGroup (MarkedSpineGen n) :=
  commWord (fun x => FreeGroup.of (Sum.inl x)) (finitePairs n)

/-- Choose the degree-one geometric surface class once in the genuine marked
spine. This choice is independent of the core and all substituted words. -/
def markedSpineFilling n [NeZero n] :
    NamedSpineRel n →₀ MonoidAlgebra ℤ (PresGroup (markedSpineBeta n)) :=
  normalizedMarkedSpineFilling n (normalizedSpineReference n)

theorem markedSpineFilling_boundary n [NeZero n] i :
    (∑ m, markedSpineFilling n m * foxMatrixPres (markedSpineBeta n) i m) =
      quotRingHom ℤ (relSub (markedSpineBeta n)) (fox i (markedSpineSurfaceWord n)) :=
  normalizedMarkedSpineFilling_boundary n (normalizedSpineReference n)
    (normalizedSpineReference_boundary n) i

@[simp] theorem markedSpineFilling_named_coeff n [NeZero n] m :
    markedSpineFilling n m =
      MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom n)
        (normalizedNamedSpineVector n (normalizedSpineReference n) m) :=
  normalizedMarkedSpineFilling_apply n (normalizedSpineReference n) m

variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α)
  (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- The actual marked receiver in an individual substituted factor. -/
def finiteSpineIndividualMarkedHom s :
    PresGroup (markedSpineBeta (q s)) →*
      IndividualGroup ρ (familyFiniteSpineWordBlock q u) s :=
  markedBlockHom (oneRel ρ s) (fun _ : PUnit.{1} => u s)
    (fun _ : PUnit.{1} => markedSpineBeta (q s)) PUnit.unit

/-- The actual marked receiver in the simultaneous substituted group. -/
def finiteSpineFamilyMarkedHom s :
    PresGroup (markedSpineBeta (q s)) →*
      PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  markedBlockHom ρ u (fun s => markedSpineBeta (q s)) s

def finiteSpineIndividualFilling s : NamedSpineRel (q s) →₀
    MonoidAlgebra ℤ (IndividualGroup ρ (familyFiniteSpineWordBlock q u) s) :=
  (markedSpineFilling (q s)).mapRange
    (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s))
    (map_zero _)

def finiteSpineFamilyFilling s : NamedSpineRel (q s) →₀
    MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))) :=
  (markedSpineFilling (q s)).mapRange
    (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s))
    (map_zero _)

include hrho in
theorem finiteSpineFamily_surfaceWord s :
    FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)
      (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s
        (markedSpineSurfaceWord (q s))) =
    FreeGroup.map (Sum.inl (β := Σ s, SpinePresentationGen (q s))) (ρ (Sum.inr s)) := by
  have hm : (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)).comp
      (FreeGroup.map (Sum.inl (β := SpinePresentationGen (q s)))) =
      FreeGroup.map (Sum.inl (α := α) (β := Σ s, SpinePresentationGen (q s))) := by
    apply FreeGroup.ext_hom
    intro a
    simp [genEmb]
  rw [markedSpineSurfaceWord, map_commWord, map_commWord]
  simp [blockSubst_of_inl]
  simp_rw [← MonoidHom.comp_apply, hm]
  rw [← map_commWord, hrho s]

/-- Actual B1 for the arbitrary genus family, with no geometric hypothesis left. -/
theorem finiteSpineFamilyFilling_isFilling :
    IsFillingFS ρ (familyFiniteSpineWordBlock q u)
      (familyFiniteSpineWordBlock_filled ρ q u hrho)
      (finiteSpineFamilyFilling ρ q u) := by
  have hboundary (s : Sx) (b : α ⊕ (Σ s, SpinePresentationGen (q s))) :
      (∑ m, MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s) (markedSpineFilling (q s) m) *
        quotRingHom ℤ (relSub (substPresF ρ (familyFiniteSpineWordBlock q u)))
          (fox b (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)
            (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s (markedSpineBeta (q s) m))))) =
      quotRingHom ℤ (relSub (substPresF ρ (familyFiniteSpineWordBlock q u)))
        (fox b (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)
          (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s (markedSpineSurfaceWord (q s))))) := by
    let φ := (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)).comp
      (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s)
    let C := MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
    let N := relSub (substPresF ρ (familyFiniteSpineWordBlock q u))
    have hcoeff (x : FreeGroupRing (MarkedSpineGen (q s))) :
        C (quotRingHom ℤ (relSub (markedSpineBeta (q s))) x) =
          quotRingHom ℤ N (MonoidAlgebra.mapDomainRingHom ℤ φ x) := by
      change MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
          (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (markedSpineBeta (q s)))) x) =
        MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' N) (MonoidAlgebra.mapDomainRingHom ℤ φ x)
      rw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp',
        show (finiteSpineFamilyMarkedHom ρ q u s).comp (QuotientGroup.mk' (relSub (markedSpineBeta (q s)))) =
          (QuotientGroup.mk' N).comp φ from MonoidHom.ext fun _ => rfl]
    have hfox (v : FreeGroup (MarkedSpineGen (q s))) : quotRingHom ℤ N (fox b (φ v)) =
        ∑ i, C (quotRingHom ℤ (relSub (markedSpineBeta (q s))) (fox i v)) *
          quotRingHom ℤ N (fox b (φ (FreeGroup.of i))) := by
      rw [fox_wordHom_chainRule, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hcoeff]
    change (∑ j, C (markedSpineFilling (q s) j) * quotRingHom ℤ N (fox b (φ (markedSpineBeta (q s) j)))) =
      quotRingHom ℤ N (fox b (φ (markedSpineSurfaceWord (q s))))
    rw [hfox (markedSpineSurfaceWord (q s))]
    simp_rw [hfox (markedSpineBeta (q s) _), Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]; congr 1
    simpa [map_mul, map_sum, MonoidHom.comp_apply, C, foxMatrixPres] using congrArg C (markedSpineFilling_boundary (q s) i)
  apply isFillingFS_of_finite_blocks
  · intro s i
    have h := hboundary s (Sum.inl i)
    erw [finiteSpineFamily_surfaceWord ρ q u hrho,
      fox_map Sum.inl Sum.inl_injective, ← coeffF_quotRingHom ρ
        (familyFiniteSpineWordBlock q u) (familyFiniteSpineWordBlock_filled ρ q u hrho)] at h
    exact h
  · intro s z
    have h := hboundary s (Sum.inr ⟨s, z⟩)
    erw [finiteSpineFamily_surfaceWord ρ q u hrho,
      fox_map_of_not_mem_range Sum.inl (fun _ => Sum.inr_ne_inl), map_zero] at h
    exact h

theorem finiteSpineFactor_marked s :
    (finiteSpineFactorToFamily ρ q u hrho s).comp
      (finiteSpineIndividualMarkedHom ρ q u s) = finiteSpineFamilyMarkedHom ρ q u s := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ w =>
      change QuotientGroup.mk (FreeGroup.map
        (individualGenEmb (α := α) (Zt := fun s => SpinePresentationGen (q s)) s)
        (FreeGroup.map (genEmb (Zt := fun _ : PUnit.{1} => SpinePresentationGen (q s))
          PUnit.unit) (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s w))) = _
      rw [individualGenEmb_block]
      rfl

/-- The reference family filling is the coefficient image of the individual one. -/
theorem finiteSpineFamilyFilling_coeff s m :
    finiteSpineFamilyFilling ρ q u s m =
      finiteSpineFactorRingHom ρ q u hrho s (finiteSpineIndividualFilling ρ q u s m) := by
  change MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
      (markedSpineFilling (q s) m) =
    MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFactorToFamily ρ q u hrho s)
      (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s)
        (markedSpineFilling (q s) m))
  rw [BlockMor.mapDomainRingHom_comp', finiteSpineFactor_marked]

/-- The actual internal Fox matrix commutes with the individual factor inclusion. -/
theorem finiteSpineFactor_internalMatrix s z
    m :
    foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    finiteSpineFactorRingHom ρ q u hrho s
      (foxMatrixPres (substPresF (oneRel ρ s)
        (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) := by
  have hf : foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
      MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
        (foxMatrixPres (markedSpineBeta (q s)) (Sum.inr z) m) := by
    convert foxMatrix_markedBlock_internal ρ u (fun t => markedSpineBeta (q t)) s z m using 1 <;> rfl
  have hi : foxMatrixPres (substPresF (oneRel ρ s)
      (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s))
      (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩) =
      MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s)
        (foxMatrixPres (markedSpineBeta (q s)) (Sum.inr z) m) := by
    convert foxMatrix_markedBlock_internal (oneRel ρ s)
        (fun _ : PUnit.{1} => u s) (fun _ : PUnit.{1} => markedSpineBeta (q s))
        PUnit.unit z m using 1 <;> rfl
  rw [hf, hi]
  change _ = MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFactorToFamily ρ q u hrho s)
    (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s) _)
  rw [BlockMor.mapDomainRingHom_comp', finiteSpineFactor_marked]

/-- The remaining geometric statement, over each actual individual substituted
group and with the fixed genuine marked-surface coefficients. -/
def FiniteSpineIndividualB2 : Prop :=
  ∀ (s : Sx) (v : NamedSpineRel (q s) →
    MonoidAlgebra ℤ (IndividualGroup ρ (familyFiniteSpineWordBlock q u) s)),
    (∀ z, ∑ m, v m *
      foxMatrixPres (substPresF (oneRel ρ s)
        (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩) = 0) →
    ∃ r, ∀ m, v m = r * finiteSpineIndividualFilling ρ q u s m

include hrho in
/-- Individual B2 implies family B2 through the proved injective factor maps.
No finiteness of the old presentation or of the replaced family is imposed. -/
theorem finiteSpineFamilyB2_of_individual (hB2 : FiniteSpineIndividualB2 ρ q u) :
    BlockSurfaceGeneratesFS ρ (familyFiniteSpineWordBlock q u)
      (finiteSpineFamilyFilling ρ q u) := by
  apply blockSurfaceGeneratesFS_of_finite_blocks
  intro s v hv
  obtain ⟨r, hr⟩ := principal_cycles_baseChange
    (finiteSpineFactorToFamily ρ q u hrho s)
    (finiteSpineFactorToFamily_injective ρ q u hrho s)
    (fun z m => foxMatrixPres (substPresF (oneRel ρ s)
      (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s))
      (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩))
    (finiteSpineIndividualFilling ρ q u s) (hB2 s) v (by
      intro z
      simpa [finiteSpineFactor_internalMatrix ρ q u hrho,
        finiteSpineFactorRingHom] using hv z)
  refine ⟨r, fun m => ?_⟩
  rw [finiteSpineFamilyFilling_coeff ρ q u hrho]
  exact hr m

end FiniteChains.Davis.Genus

/-! Exact sheet and marking coordinates of the normalized reference after
arbitrary substitutions. Pending final Lean verification. -/


namespace FiniteChains.Comb.ReceivedTree
variable {G H E : Type u} [Group G] [Group H] (φ : G →* H)

/-- Changing the receiving group retains each cell coordinate and pushes
forward its full group-ring coefficient, including coincident sheets. -/
theorem cellCoefficient_mapSheets e (c : (G × E) →₀ ℤ) :
    cellCoefficient e (Finsupp.mapDomain (fun x => (φ x.1, x.2)) c) =
      MonoidAlgebra.mapDomainRingHom ℤ φ (cellCoefficient e c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
    obtain ⟨g, j⟩ := x
    rw [Finsupp.mapDomain_single, cellCoefficient_single, cellCoefficient_single]
    by_cases hj : j = e
    · simp_all
    · simp_all

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
theorem cellCoordinates_symm_mapSheets [Fintype E] (v : E → MonoidAlgebra ℤ G) :
    (cellCoordinates E).symm (fun e => MonoidAlgebra.mapDomainRingHom ℤ φ (v e)) =
      Finsupp.mapDomain (fun x => (φ x.1, x.2)) ((cellCoordinates E).symm v) := by
  apply (cellCoordinates E).injective
  funext e
  rw [LinearEquiv.apply_symm_apply, ← cellCoefficient_eq_coordinates,
    cellCoefficient_mapSheets, cellCoefficient_coordinates_symm]

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily
variable {α Jr S : Type} (ρ : Jr ⊕ S → FreeGroup α)
  (q : S → ℕ) [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup α)

theorem finiteSpineFamilyFilling_named_coeff s m :
    finiteSpineFamilyFilling ρ q u s m =
      MonoidAlgebra.mapDomainRingHom ℤ (familySpineHom ρ q u s)
        (normalizedNamedSpineVector (q s) (normalizedSpineReference (q s)) m) := by
  change MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
    (markedSpineFilling (q s) m) = _
  rw [markedSpineFilling_named_coeff, BlockMor.mapDomainRingHom_comp']
  rfl

theorem finiteSpineFamilyFilling_faceChain s :
    receivedSpineFaceChain ρ q u s (finiteSpineFamilyFilling ρ q u s) =
      Finsupp.mapDomain
        (fun x : PresGroup (namedSpinePresentation (q s)) × SpinePresentationRel (q s) =>
          (familySpineHom ρ q u s x.1, x.2)) (normalizedSpineReference (q s)) := by
  apply (ReceivedTree.cellCoordinates (SpinePresentationRel (q s))).injective
  funext j
  rw [← ReceivedTree.cellCoefficient_eq_coordinates,
    receivedSpineFaceChain_coefficient, ← ReceivedTree.cellCoefficient_eq_coordinates,
    ReceivedTree.cellCoefficient_mapSheets, finiteSpineFamilyFilling_named_coeff]
  rfl

theorem finiteSpineFamilyFilling_markingChain s :
    (ReceivedTree.cellCoordinates (Fin (q s) × Bool)).symm
      (fun i => finiteSpineFamilyFilling ρ q u s (Sum.inr i)) =
      Finsupp.mapDomain
        (fun x =>
          (familySpineHom ρ q u s x.1, x.2)) (universalReferenceMarkingCoefficients (q s)) := by
  simp [finiteSpineFamilyFilling_named_coeff, normalizedNamedSpineVector, Sum.elim_inr]
  exact ReceivedTree.cellCoordinates_symm_mapSheets (familySpineHom ρ q u s)
    (namedSpineSurfaceMarkingCoefficient (q s))

end FiniteChains.Davis.Genus

/-! The fixed normalized reference in one actual substituted spine, and its
compatibility with the arbitrary-family reference. Awaiting Lean verification. -/

namespace FiniteChains.Davis.Genus
open Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

def singleFiniteSpineReference : NamedSpineRel q →₀
    MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))) :=
  finiteSpineFamilyFilling ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit

theorem singleFiniteSpineReference_internal
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
    z :
    (∑ m, singleFiniteSpineReference ρ q u m *
      foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0 := by
  letI : DecidableEq PUnit.{1} := Classical.decEq _
  have h := (finiteSpineFamilyFilling_isFilling ρ
    (fun _ : PUnit.{1} => q) (fun _ => u) (fun s => by cases s; exact hrho)).internal
      PUnit.unit z
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at h
  have hwords : familyFiniteSpineWordBlock (fun _ : PUnit.{1} => q) (fun _ => u) =
      finiteSpineWordBlock q u := by
    funext s
    cases s
    rfl
  with_reducible
    convert h using 1
    apply Finset.sum_congr rfl
    intro m hm
    congr 2
    all_goals first
      | exact Subsingleton.elim _ _
      | (unfold singleFiniteSpineReference; rfl)
      | exact (congrArg (substPresF ρ) hwords).symm
      | exact congrArg (fun r => NamedSpineRel q →₀ MonoidAlgebra ℤ (PresGroup r))
          (congrArg (substPresF ρ) hwords).symm
      | exact congrArg (fun r => fun _ => MonoidAlgebra ℤ (PresGroup r))
          (congrArg (substPresF ρ) hwords).symm

theorem singleFiniteSpineReference_faceChain :
    receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit
      (singleFiniteSpineReference ρ q u) =
    Finsupp.mapDomain
      (fun x =>
        (familySpineHom ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit x.1, x.2))
      (normalizedSpineReference q) :=
  finiteSpineFamilyFilling_faceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit

theorem singleFiniteSpineReference_markingChain :
    (ReceivedTree.cellCoordinates (Fin q × Bool)).symm
      (fun i => singleFiniteSpineReference ρ q u (Sum.inr i)) =
    Finsupp.mapDomain
      (fun x =>
        (familySpineHom ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit x.1, x.2))
      (universalReferenceMarkingCoefficients q) :=
  finiteSpineFamilyFilling_markingChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit

variable {S : Type} (σ : Jr ⊕ S → FreeGroup α)
  (qs : S → ℕ) [∀ s, NeZero (qs s)] (us : ∀ s, Fin (qs s) × Bool → FreeGroup α)


end FiniteChains.Davis.Genus

/-! The chosen source spine filling and its exact marking corrections map
to the actual substituted reference. This supplies its geometric reference
class, not an additional B2 hypothesis. Awaiting final Lean verification. -/


namespace FiniteChains.Comb
variable {K X Y : Complex2.{u}}

theorem univLiftV_extendList (f : Hom X Y) (a : X.V)
    (v : UV X a) {p : List (X.E × Bool)} {b : X.V}
    (hp : IsPath X.src X.tgt p (endV v) b) :
    univLiftV a f (extendList p v) =
      extendList (mapPath f p) (univLiftV a f v) := by
  induction p generalizing v with
  | nil => rfl
  | cons e p ih =>
      have htail : IsPath X.src X.tgt p (endV (extend e v)) b := by simp_all [endV_extend]
      change univLiftV a f (extendList p (extend e v)) =
        extendList (mapPath f p) (extend (f.onE e.1, e.2) (univLiftV a f v))
      rw [ih (extend e v) htail, univLiftV_extend a f hp.1]

theorem SpanningTree.univLiftV_mappedTreeReference (T : SpanningTree K)
    (f : Hom K X) (j : Hom X Y) (a : K.V) :
    univLiftV (f.onV T.root) j (T.mappedTreeReference f a) =
      T.mappedTreeReference (j.comp f) a := by
  rw [SpanningTree.mappedTreeReference,
    univLiftV_extendList j (f.onV T.root) (UV.base X (f.onV T.root))
      (isPath_mapPath f (T.treePath_isPath a))]
  change extendList (mapPath j (mapPath f (T.treePath a))) (UV.base _ _) =
    extendList (mapPath (j.comp f) (T.treePath a)) (UV.base _ _)
  rw [mapPath_comp]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

/-- Equality on the entire named source group follows from the already
proved compatibility on the surjective tree-presentation inclusion. -/
theorem universalSpineOldReceiver_to_single_old
    g :
    finiteSpineOldRootReceiver q ρ u hrho (singleSpineNamedReceiver ρ q u g) =
      pi1Map (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q)
        (universalSpineOldReceiver q g) := by
  obtain ⟨z, rfl⟩ := (namedSpineGroupEquiv q).surjective g
  have h₁ := DFunLike.congr_fun (finiteSpineOldRootReceiver_compatible q ρ u hrho) z
  have h₂ := DFunLike.congr_fun (universalSpineOldReceiver_compatible q) z
  calc
    _ = pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root
        (SpanningTree.presToPi1 (markedSpineTree q) z) := h₁
    _ = pi1Map (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q)
        (pi1Map (universalSpineToOld q) (markedSpineTree q).root
          (SpanningTree.presToPi1 (markedSpineTree q) z)) :=
      pi1Map_comp_apply (universalSpineToOld q) (oldIntoNamedQuotient q ρ u)
        (markedSpineTree q).root _
    _ = _ := congrArg (pi1Map (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q)) h₂.symm

def universalReceivedSpineToSingle :
    Hom (universalNamedSpineCover q) (singleReceivedSpineCover q ρ u) :=
  ReceivedTree.changeGroup (markedSpineTree q) (universalSpineWordReceiver q)
    (singleSpineNamedReceiver ρ q u)

theorem universalNamedSpineComparison_vertex_factor
    g a :
    (receivedSpineToQuotient q ρ u hrho).onV (singleSpineNamedReceiver ρ q u g, a) =
      (universalOldToNamedQuotient ρ q u).onV
        ((universalNamedSpineComparison q).onV (g, a)) := by
  have he : univLiftV (universalSpineOldBase q) (oldIntoNamedQuotient q ρ u)
      (ReceivedTree.receiverVertex (markedSpineTree q) (universalSpineToOld q)
        (universalSpineOldReceiver q) g a) =
      ReceivedTree.receiverVertex (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
        (finiteSpineOldRootReceiver q ρ u hrho) (singleSpineNamedReceiver ρ q u g) a := by
    rw [ReceivedTree.receiverVertex, univLiftV_deckV,
      SpanningTree.univLiftV_mappedTreeReference,
      ← universalSpineOldReceiver_to_single_old ρ q u hrho g]
    rfl
  exact congrArg (pathTransportV (spineQuotientCylinderPath_isPath q ρ u)) he.symm

/-- The square consists of actual cellular maps, before taking chains. -/
theorem universalNamedSpineComparison_square :
    (receivedSpineToQuotient q ρ u hrho).comp (universalReceivedSpineToSingle ρ q u) =
      (universalOldToNamedQuotient ρ q u).comp (universalNamedSpineComparison q) := by
  apply Hom.ext'
  · funext x
    exact universalNamedSpineComparison_vertex_factor ρ q u hrho x.1 x.2
  · funext e
    apply Subtype.ext
    exact Prod.ext (universalNamedSpineComparison_vertex_factor ρ q u hrho e.1 _ ) rfl
  · funext t
    apply Subtype.ext
    exact Prod.ext (universalNamedSpineComparison_vertex_factor ρ q u hrho t.1 _ ) rfl

theorem universalNamedSpineComparison_chain2_factor
    c :
    chain2 (receivedSpineToQuotient q ρ u hrho)
      (Finsupp.mapDomain (fun x =>
        (singleSpineNamedReceiver ρ q u x.1, x.2)) c) =
      chain2 (universalOldToNamedQuotient ρ q u) (chain2 (universalNamedSpineComparison q) c) := by
  change chain2 (receivedSpineToQuotient q ρ u hrho)
    (chain2 (universalReceivedSpineToSingle ρ q u) c) = _
  rw [← chain2_comp_apply, universalNamedSpineComparison_square, chain2_comp_apply]

theorem universalOldToNamedQuotient_deckV
    g
    v :
    (universalOldToNamedQuotient ρ q u).onV (deckV (universalSpineOldReceiver q g) v) =
      deckV (finiteSpineToQuotient ρ q u hrho (singleSpineNamedReceiver ρ q u g))
        ((universalOldToNamedQuotient ρ q u).onV v) := by
  change (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).onV
    (univLiftV (universalSpineOldBase q) (oldIntoNamedQuotient q ρ u)
      (deckV (universalSpineOldReceiver q g) v)) = _
  rw [univLiftV_deckV, uCoverPathTransport_deckV,
    ← universalSpineOldReceiver_to_single_old ρ q u hrho g]
  erw [pi1Conj_cancel_reverse]
  rfl

theorem universalOldToNamedQuotient_deckF
    g
    t :
    (universalOldToNamedQuotient ρ q u).onF (deckF (universalSpineOldReceiver q g) t) =
      deckF (finiteSpineToQuotient ρ q u hrho (singleSpineNamedReceiver ρ q u g))
        ((universalOldToNamedQuotient ρ q u).onF t) := by
  apply Subtype.ext
  exact Prod.ext (universalOldToNamedQuotient_deckV ρ q u hrho g t.1.1) rfl

theorem universalOldToNamedQuotient_chain2_deck
    g
    c :
    chain2 (universalOldToNamedQuotient ρ q u)
      ((univDeck (spineOldCx q) (universalSpineOldBase q)).faceChains
        (universalSpineOldReceiver q g) c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains
        (finiteSpineToQuotient ρ q u hrho (singleSpineNamedReceiver ρ q u g))
        (chain2 (universalOldToNamedQuotient ρ q u) c) := by
  change Finsupp.mapDomain (universalOldToNamedQuotient ρ q u).onF
      (Finsupp.mapDomain (deckF (universalSpineOldReceiver q g)) c) =
    Finsupp.mapDomain _ (Finsupp.mapDomain (universalOldToNamedQuotient ρ q u).onF c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext t
  exact universalOldToNamedQuotient_deckF ρ q u hrho g t

theorem universalOldToNamedQuotient_baseTransport_vertex
    v :
    (universalOldToNamedQuotient ρ q u).onV ((universalOldBaseTransport q).onV v) =
      (oldCoverToNamedQuotient q ρ u).onV v := by
  induction v using UV.ind with
  | h p => rfl

theorem universalOldToNamedQuotient_baseTransport_square :
    (universalOldToNamedQuotient ρ q u).comp (universalOldBaseTransport q) =
      oldCoverToNamedQuotient q ρ u := by
  apply Hom.ext'
  · funext v
    exact universalOldToNamedQuotient_baseTransport_vertex ρ q u v
  · funext e
    apply Subtype.ext
    exact Prod.ext (universalOldToNamedQuotient_baseTransport_vertex ρ q u e.1.1) rfl
  · funext t
    apply Subtype.ext
    exact Prod.ext (universalOldToNamedQuotient_baseTransport_vertex ρ q u t.1.1) rfl

/-- The correction uses exactly the same old-cell filling after substitution. -/
theorem universalOldMarkingCorrection_factor
    g i :
    chain2 (universalOldToNamedQuotient ρ q u) (universalOldMarkingCorrection q g i) =
      quotientMarkingCorrection q ρ u hrho (singleSpineNamedReceiver ρ q u g) i := by
  rw [universalOldMarkingCorrection, universalOldToNamedQuotient_chain2_deck,
    ← chain2_comp_apply, universalOldToNamedQuotient_baseTransport_square]
  rfl

theorem universalOldMarkingCorrections_factor
    c :
    chain2 (universalOldToNamedQuotient ρ q u) (universalOldMarkingCorrections q c) =
      quotientMarkingCorrections q ρ u hrho
        (Finsupp.mapDomain (fun x =>
          (singleSpineNamedReceiver ρ q u x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [universalOldMarkingCorrections, Finsupp.linearCombination_single, map_smul,
        universalOldMarkingCorrection_factor, Finsupp.mapDomain_single,
        quotientMarkingCorrections, Finsupp.linearCombination_single]

  | _ => simp_all [map_add, Finsupp.mapDomain_add]
theorem singleFiniteSpineReference_corrected_chain :
    quotientCorrectedRelativeChain q ρ u hrho (singleFiniteSpineReference ρ q u) =
      chain2 (universalOldToNamedQuotient ρ q u)
        (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q) -
          universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)) := by
  rw [quotientCorrectedRelativeChain, singleFiniteSpineReference_faceChain,
    singleFiniteSpineReference_markingChain, map_sub]
  rw [show chain2 (receivedSpineToQuotient q ρ u hrho)
      (Finsupp.mapDomain (fun x =>
        (familySpineHom ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit x.1, x.2))
        (normalizedSpineReference q)) =
      chain2 (universalOldToNamedQuotient ρ q u)
        (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q)) from
      universalNamedSpineComparison_chain2_factor ρ q u hrho _]
  rw [universalOldMarkingCorrections_factor]
  rfl

/-- The actual canonical coefficient vector has the actual degree-one
attaching reference modulo a genuine old three-boundary. -/
theorem singleFiniteSpineReference_corrected_geometry :
    ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
      quotientCorrectedRelativeNerveChain q ρ u hrho (singleFiniteSpineReference ρ q u) =
        cmap Subtype.val (transportedUniversalPolygonAttachingChain ρ q u) + Nerve.bdry y := by
  have h := universalOldToNamedQuotient_polygon_reference ρ q u
    (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q) -
      universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q))
    (normalizedSpineReference_corrected_geometry q)
  simpa [quotientCorrectedRelativeNerveChain, singleFiniteSpineReference_corrected_chain]
    using h

end FiniteChains.Davis.Genus

