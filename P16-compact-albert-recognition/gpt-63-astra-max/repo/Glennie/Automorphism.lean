/- Native invariance under an actual product- and trace-preserving linear equivalence.
No automorphism existence or transitivity is assumed or proved here. -/
module
public import Glennie.Native.AlgebraLaws
import Mathlib.Tactic.MkIffOfInductiveProp

@[expose] public section
noncomputable section
namespace Glennie

/-- An actual invertible real-linear map preserving the native product and trace.
No orbit, spectral, pair-reduction, or endpoint conclusion is a structure field. -/
structure CompactAutomorphism where
  equiv : Albert ≃ₗ[ℝ] Albert
  map_jordan : ∀ x y, equiv (jordan x y) = jordan (equiv x) (equiv y)
  map_trace : ∀ x, trace (equiv x) = trace x

def IsDiagonal (x : Albert) : Prop := x.o01 = 0 ∧ x.o02 = 0 ∧ x.o12 = 0

/-- The fixed ordinary complex line is span(1,i) inside the first quaternion. -/
def OctInComplex (x : Octonion) : Prop := x.1.imJ = 0 ∧ x.1.imK = 0 ∧ x.2 = 0

def InComplexSector (x : Albert) : Prop :=
  OctInComplex x.o01 ∧ OctInComplex x.o02 ∧ OctInComplex x.o12

mk_iff_of_inductive_prop Glennie.Frame frame_iff

namespace SubmissionR04Quotient
namespace NativeAction
def refl : CompactAutomorphism where
  equiv := LinearEquiv.refl ℝ Albert
  map_jordan x y := by simp only [LinearEquiv.refl_apply]
  map_trace x := by simp only [LinearEquiv.refl_apply]

def comp (g h : CompactAutomorphism) : CompactAutomorphism where
  equiv := h.equiv.trans g.equiv
  map_jordan x y := by simp only [LinearEquiv.trans_apply, h.map_jordan, g.map_jordan]
  map_trace x := by simp only [LinearEquiv.trans_apply, g.map_trace, h.map_trace]

def symm (g : CompactAutomorphism) : CompactAutomorphism where
  equiv := g.equiv.symm
  map_jordan x y := by
    apply g.equiv.injective
    simp only [LinearEquiv.apply_symm_apply, g.map_jordan]
  map_trace x := by
    simpa only [LinearEquiv.apply_symm_apply] using (g.map_trace (g.equiv.symm x)).symm
end NativeAction
end SubmissionR04Quotient

namespace CompactAutomorphism
export Glennie.SubmissionR04Quotient.NativeAction (comp symm refl)

@[simp] theorem comp_apply (g h : CompactAutomorphism) (x : Albert) :
    (g.comp h).equiv x = g.equiv (h.equiv x) := rfl

@[simp] theorem symm_apply (g : CompactAutomorphism) (x : Albert) :
    g.symm.equiv x = g.equiv.symm x := rfl

theorem map_unit (g : CompactAutomorphism) : g.equiv (1 : Albert) = 1 := by
  have h := g.map_jordan 1 (g.equiv.symm 1)
  simpa using h.symm

theorem inner_map (g : CompactAutomorphism) (x y : Albert) :
    inner (g.equiv x) (g.equiv y) = inner x y := by
  rw [inner, ← g.map_jordan, g.map_trace]
  rfl

theorem map_U (g : CompactAutomorphism) (x z : Albert) :
    g.equiv (U x z) = U (g.equiv x) (g.equiv z) := by
  simp only [U, map_sub, map_smul, g.map_jordan]

theorem phi_map (g : CompactAutomorphism) (x y z : Albert) :
    phi (g.equiv x) (g.equiv y) (g.equiv z) = phi x y z := by
  simp only [phi, ← g.map_U, ← map_sub, ← g.map_jordan, g.inner_map]

theorem map_frame (g : CompactAutomorphism) (p : Fin 3 → Albert) (hp : Frame p) :
    Frame (fun i => g.equiv (p i)) := by
  simp [frame_iff,← g.map_jordan,← map_add,g.map_trace,hp.sum_unit,g.map_unit,
    hp.trace_one,hp.idempotent]
  exact hp.orthogonal

theorem encoder_map (g : CompactAutomorphism) (p : Fin 3 → Albert) :
    encoder (fun i => g.equiv (p i)) = g.equiv (encoder p) := by
  simp [encoder]

end CompactAutomorphism
end Glennie
end
