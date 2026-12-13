module

public import QPBT.Algebra.FieldBasis

/-! # Binary coordinates for the fixed self-dual normal basis

The basis definitions and existence theorem live in the upstream
`FieldBasis` module; this file develops their coordinate consequences.

## References

- Blueprint `def:dual-self-dual-normal-basis` and
  `def:binary-representation`.
- `references/qpbt-paper/04_preliminaries.tex:494-502,669-700`.
-/

@[expose] public section

namespace MIPStarRE.QPBT

open scoped BigOperators Matrix

/-- Coordinates in the fixed model's chosen binary basis;
blueprint `def:binary-representation`, paper
`04_preliminaries.tex:669-700`. -/
noncomputable abbrev FixedFieldModel.binaryCoordinates {q : ℕ}
    (F : FixedFieldModel q) : F.K ≃ₗ[ZMod 2] (Fin F.basisDim → ZMod 2) :=
  kappa F.basis

end MIPStarRE.QPBT
