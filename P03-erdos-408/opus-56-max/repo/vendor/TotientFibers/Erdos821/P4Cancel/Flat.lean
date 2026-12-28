module

public import Erdos821.P4Cancel.Symmetrize
public import Erdos821.P4Probe.RowBridge
public import Erdos821.P4Probe.ProbeContraction
public import Erdos821.P4Probe.RawTailPairing
public import Erdos821.P4Probe.PairingSums

/-! Transport of big label tuples to the flat row world `Fin s × Fin M`
used by `SymmetricFullComponentTask` and `RowBridge`. -/

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Cancel

open Blueprint.Graph P4Probe

noncomputable section

local instance (priority := high) rowSiteDecEq (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _

variable (P : PrimeGroups) (M : ℕ)

abbrev rowCount  := Fintype.card P.BigGroup

def rowEquiv : Fin (rowCount P) ≃ P.BigGroup := (Fintype.equivFin P.BigGroup).symm

attribute [irreducible] rowEquiv

abbrev rowAlpha  := fun g => P.Prime (rowEquiv P g).val

def rowW : ∀ g, rowAlpha P g → ℝ := fun g p => P.mu (rowEquiv P g).val p

abbrev FlatSample := ProductSample (FlatAlphabet (rowAlpha P) M)

abbrev flatW : ∀ z, FlatAlphabet (rowAlpha P) M z → ℝ :=
  flatWeight (rowW P)

def toRows : P.BigLabels M ≃ ProbeSample (rowAlpha P) M :=
  (Equiv.piCongrLeft (fun h => Fin M → P.Prime h.val) (rowEquiv P)).symm

def toFlat : P.BigLabels M ≃ FlatSample P M := (toRows P M).trans flattenRows

variable {P M}

@[simp] lemma toRows_apply (a : P.BigLabels M) (g : Fin (rowCount P)) (i : Fin M) :
    toRows P M a g i = a (rowEquiv P g) i := by
  simp [toRows, Equiv.piCongrLeft_symm_apply]

@[simp] lemma toRows_symm_apply (x : ProbeSample (rowAlpha P) M) (g : Fin (rowCount P)) :
    (toRows P M).symm x (rowEquiv P g) = x g := by
  simp [toRows, Equiv.piCongrLeft_apply_apply]

@[simp] lemma toFlat_apply (a : P.BigLabels M) (z : RowSite (rowCount P) M) :
    toFlat P M a z = a (rowEquiv P z.1) z.2 := by
  simp [toFlat, flattenRows]

section
variable (hV : ∀ g, 0 < P.V g)
include hV

lemma rowW_nonneg : ∀ g a, 0 ≤ rowW P g a :=
  fun _ a => (graph_mu_pos P _ (hV _) a).le

lemma rowW_sum : ∀ g, ∑ a, rowW P g a = 1 :=
  fun _ => graph_mu_sum P _ (hV _)

lemma flatW_sum : ∀ z, ∑ a, flatW P M z a = 1 :=
  fun z => rowW_sum hV z.1

end

lemma flat_weight (a) :
    productWeight (flatW P M) (toFlat P M a) = P.idealMass a := by
  rw [← show sampleWeight (rowW P) (toRows P M a) = P.idealMass a by
      unfold sampleWeight PrimeGroups.idealMass
      exact Equiv.prod_comp (rowEquiv P) (fun g => ∏ i, P.mu g.val (a g i)), ← flatWeight_eq]
  rfl

section
variable (F : P.BigLabels M → ℂ)

/-- A test on big labels, viewed on the flat sample space. -/
def flatTest  :=
  fun x => F ((toFlat P M).symm x)

@[simp] lemma flatTest_toFlat (a : P.BigLabels M) :
    flatTest F (toFlat P M a) = F a := by
  simp [flatTest]

end

lemma flatTest_of (H) :
    flatTest (fun a => H (toFlat P M a)) = H := by
  funext x
  simp [flatTest]

section
variable (F : P.BigLabels M → ℂ)

lemma flat_sqNorm :
    productSqNorm (flatW P M) (flatTest F) = ∑ a, P.idealMass a * ‖F a‖ ^ 2 := by
  unfold productSqNorm
  symm
  exact Fintype.sum_equiv (toFlat P M) (fun a => P.idealMass a * ‖F a‖ ^ 2)
    (fun x => productWeight (flatW P M) x * ‖flatTest F x‖ ^ 2)
    (fun a => by rw [flat_weight, flatTest_toFlat])

lemma idealVectorNorm_flat :
    idealVectorNorm P M F = Real.sqrt (productSqNorm (flatW P M) (flatTest F)) := by
  rw [flat_sqNorm]
  rfl

end

section
variable (T : Finset (RowSite (rowCount P) M))

section
variable (a b : P.BigLabels M)

/-- Mix the coordinates of a flat site set. -/
def siteMix : P.BigLabels M :=
  fun h i => if ((rowEquiv P).symm h, i) ∈ T then b h i else a h i

lemma toFlat_mix :
    mixCoords T (toFlat P M a) (toFlat P M b) = toFlat P M (siteMix T a b) := by
  funext z
  by_cases hz : z ∈ T
  · simp [mixCoords, siteMix, hz]
  · simp [mixCoords, siteMix, hz]

end

section
variable (F : P.BigLabels M → ℂ) (a : P.BigLabels M)

/-- Average over a flat site set, on big labels. -/
def siteAvg  :=
  ∑ b, P.idealMass b * F (siteMix T a b)

lemma flat_average :
    productAverage (flatW P M) T (flatTest F) (toFlat P M a) = siteAvg T F a := by
  unfold productAverage siteAvg
  symm
  apply Fintype.sum_equiv (toFlat P M)
  intro b
  rw [flat_weight, toFlat_mix, flatTest_toFlat]

end

end

section
variable (S : P.BigGroup → Finset (Fin M))

/-- Flat site set of a big-coordinate selection. -/
def siteSet : Finset (RowSite (rowCount P) M) :=
  Finset.univ.filter (fun z => z.2 ∈ S (rowEquiv P z.1))

lemma siteAvg_siteSet (F) :
    siteAvg (siteSet S) F = bigCoordinateAverage P M S F := by
  funext a
  unfold siteAvg bigCoordinateAverage
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  funext h i
  simp [siteMix, siteSet]

end

lemma siteAvg_empty (hV : ∀ g, 0 < P.V g) (F : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    siteAvg ∅ F a = F a := by
  unfold siteAvg
  simp only [show ∀ b, siteMix (∅) a b = a by
      intro b
      funext h i
      simp [siteMix]]
  rw [← Finset.sum_mul]
  have ht : ∑ y : P.BigLabels M, (P.idealMass y : ℂ) = 1 := by
    exact_mod_cast idealMass_sum P M hV
  grind

/-! The two side sets and the tail set, in the exact form of
`SymmetricFullComponentTask`. -/

def blockSet (block : P.BigGroup → Bool) (side)  :=
  Finset.univ.filter (fun g => block (rowEquiv P g) = side)

def sideSites (m) (block) (side)  :=
  Finset.univ.filter (fun z : RowSite (rowCount P) M => z.1 ∈ blockSet block side ∧ z.2.val < m)

def tailSites (J ell)  :=
  Finset.univ.filter (fun z : RowSite (rowCount P) (J + ell) => J ≤ z.2.val)

lemma blockSet_card (block) (side) :
    (blockSet (P := P) block side).card =
      (Finset.univ.filter (fun g => block g = side)).card := by
  unfold blockSet
  apply Finset.card_bij (fun g _ => rowEquiv P g)
  · grind
  · intro g _ h _ hgh; exact (rowEquiv P).injective hgh
  · intro g hg
    exact ⟨(rowEquiv P).symm g, by simpa using hg, by simp⟩

lemma siteSet_tail (J ell) :
    siteSet (P := P) (tailCoordinates P J ell) = tailSites J ell := by
  ext z
  simp [siteSet, tailSites, tailCoordinates]

section
variable (I : Finset (RowSite (rowCount P) M)) (F : P.BigLabels M → ℂ)

/-- Alternating full component on one side, as a big-label test. -/
def sideFull
    (a)  :=
  productFull (flatW P M) I (flatTest F) (toFlat P M a)

lemma flatTest_sideFull :
    flatTest (sideFull I F) = productFull (flatW P M) I (flatTest F) := by
  unfold sideFull
  exact flatTest_of _

end

lemma sub_sideFull (hV : ∀ g, 0 < P.V g) (I : Finset (RowSite (rowCount P) M))
    (F : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    F a - sideFull I F a =
      ∑ U ∈ I.powerset.erase ∅, - (-1 : ℂ) ^ U.card * siteAvg U F a := by
  unfold sideFull productFull
  simp_rw [flat_average]
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)]
  simp only [Finset.card_empty, pow_zero, one_mul, siteAvg_empty hV]
  simp

lemma tail_sideFull (hV : ∀ g, 0 < P.V g) (J ell)
    (I) (F) :
    bigCoordinateAverage P (J + ell) (tailCoordinates P J ell) (sideFull I F) =
      fun a => productProbeProjection (flatW P (J + ell)) (tailSites J ell) I
        (flatTest F) (toFlat P (J + ell) a) := by
  funext a
  rw [← siteAvg_siteSet, siteSet_tail, ← flat_average, flatTest_sideFull]
  unfold productProbeProjection
  rw [productFull_average_commute (flatW P (J + ell)) (flatW_sum hV)]
