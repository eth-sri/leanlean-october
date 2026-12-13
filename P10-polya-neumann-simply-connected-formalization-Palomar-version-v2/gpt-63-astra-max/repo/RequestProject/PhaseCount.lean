module

public import RequestProject.NormAttained
public import RequestProject.Phase
public import RequestProject.Unitarity
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

noncomputable section

open scoped Real
open MeasureTheory

namespace PolyaNeumann

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_eq_one_of_eigen {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) {z : ℂ} {v : H}
    (hv : v ≠ 0) (h : U v = z • v) : ‖z‖ = 1 := by
  have hn : ‖U v‖ = ‖v‖ := by
    have := Unitary.norm_map ⟨U, hU⟩ v
    simpa using this
  rw [h, norm_smul] at hn
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  field_simp at hn
  exact hn

end General

open Classical in
/-- The monodromy `U_E` of the boundary transport of `γ` at energy `E` (the identity if no
transport exists; for Lipschitz `γ` the transport exists and `U_E` does not depend on the
choice of transport). -/
def monodromyAt (γ : ℝ → ℂ) (E : ℝ) : Ell2 →L[ℂ] Ell2 :=
  if h : ∃ W, IsTransport γ E W then monodromy h.choose else 1

/-- For Lipschitz `γ`, `monodromyAt γ E` is the monodromy of any transport at energy `E`. -/
lemma monodromyAt_eq {γ : ℝ → ℂ} {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) : monodromyAt γ E = monodromy W := by
  have h : ∃ W, IsTransport γ E W := ⟨W, hW⟩
  rw [monodromyAt, dite_eq_left h, monodromy, monodromy]
  congr 1
  exact sub_eq_zero.mp (by rw [delta_transport h.choose_spec hW stop_mem,sub_self,zero_smul])

end PolyaNeumann
