module
public import Solution.Observations

@[expose] public section
namespace Glennie.SubmissionR04Quotient
noncomputable section
open SubmissionR03 Compact.Affine20
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev ChartPoint := Fin 20 → ℝ
abbrev TripleCoordinates := Fin 3 → Fin 3 → Albert.Coordinates

def tripleCoordinates (T : Triple) : TripleCoordinates :=
  fun a i => Albert.coordinateEquiv (T a i)

/-- The honest topology from all nine native coordinate vectors. -/
@[instance_reducible] def tripleCoordinateTopology : TopologicalSpace Triple :=
  TopologicalSpace.induced tripleCoordinates inferInstance

private theorem tripleCoordinateTopology_eq_native :
    tripleCoordinateTopology = (inferInstance : TopologicalSpace Triple) :=
  coordinateHomeomorph.isInducing.eq_induced.symm

@[instance_reducible] def tripleTopologicalSpace : TopologicalSpace Triple := tripleCoordinateTopology
/-- Admission requires actual ordered frames and the exact centered chart. -/
abbrev Admitted (V : Set ChartPoint) :=
  {T : Triple // (∀ a : Fin 3, Frame (T a)) ∧
    Glennie.SubmissionR03.encode20 (fullLedger T) ∈ V}

def invariant (V : Set ChartPoint) (T : Admitted V) : V × Bool :=
  (⟨Glennie.SubmissionR03.encode20 (fullLedger T.1), T.2.2⟩,
    decide (0 < phiOf T.1))

/-- One actual simultaneous product-and-trace automorphism, on fixed labels. -/
def orbitSetoid (V : Set ChartPoint) : Setoid (Admitted V) where
  r T S := ∃ g : CompactAutomorphism, Glennie.SubmissionR03.mapAtoms g T.1 = S.1
  iseqv := by
    constructor
    · intro T
      exact ⟨NativeAction.refl, by funext a i; rfl⟩
    · intro T S h
      obtain ⟨g, hg⟩ := h
      refine ⟨NativeAction.symm g, ?_⟩
      rw [← hg]
      funext a i
      exact g.equiv.symm_apply_apply (T.1 a i)
    · intro T S R hTS hSR
      obtain ⟨g, hg⟩ := hTS
      obtain ⟨h, hh⟩ := hSR
      refine ⟨NativeAction.comp h g, ?_⟩
      rw [← hh, ← hg]
      rfl

abbrev OrbitQuotient (V : Set ChartPoint) := Quotient (orbitSetoid V)
local instance (V : Set ChartPoint) : Setoid (Admitted V) := orbitSetoid V

variable (d : Region)

private theorem complete (T S : Admitted d.V) :
    (orbitSetoid d.V).r T S ↔ invariant d.V T = invariant d.V S := by
  change S.1 ∈ autOrbit T.1 ↔ _
  rw [eq_comm, classified S.2.1 T.2.1 (d.sign T.2.1 T.2.2).1]
  simp [invariant, Subtype.mk.injEq,encoded S.2.1 T.2.1]

private theorem cont : Continuous (invariant d.V) := by
  apply Continuous.prodMk
  · exact ((continuous_encode.comp cont_full).comp continuous_subtype_val).subtype_mk _
  · rw [continuous_bool_rng true]
    have hi : Continuous (fun T : Admitted d.V => phiOf T.1) :=
      cont_phi.comp continuous_subtype_val
    simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    refine ⟨?_,isOpen_lt continuous_const hi⟩
    convert isClosed_le (continuous_const (y := (0 : ℝ))) hi using 1
    ext T
    change 0 < phiOf T.1 ↔ 0 ≤ phiOf T.1
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (d.sign T.2.1 T.2.2).1.symm⟩

private def representative (b : d.V × Bool) : Admitted d.V :=
  ⟨d.rep b,(d.data b).1.1, (d.data b).1.2.symm ▸ b.1.2⟩

private def homeo : OrbitQuotient d.V ≃ₜ d.V × Bool where
  toFun := Quotient.lift (invariant d.V) (fun T S => (complete d T S).mp)
  invFun := Quotient.mk' ∘ representative d
  left_inv q := Quotient.inductionOn q fun T => Quotient.sound (d.sign T.2.1 T.2.2).2
  right_inv z := Prod.ext (Subtype.ext (d.data z).1.2) (d.data z).2
  continuous_toFun := (cont d).quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (d.cont.subtype_mk _)

attribute [local instance] tripleTopologicalSpace

theorem admitted_orbit_quotient_homeomorph :
    ∃ V : Set ChartPoint, IsOpen V ∧
      Glennie.SubmissionR03.encode20 (fullLedger flatBase) ∈ V ∧
      ∃ H : OrbitQuotient V ≃ₜ V × Bool,
        (∀ T : Admitted V, H (Quotient.mk' T) = invariant V T) ∧
        (∀ T S : Admitted V,
          (orbitSetoid V).r T S ↔ invariant V T = invariant V S) := by
  unfold tripleTopologicalSpace
  rw [tripleCoordinateTopology_eq_native]
  exact ⟨region.V,region.isOpen,region.base,homeo region,fun _ => rfl,complete region⟩

end
end Glennie.SubmissionR04Quotient
