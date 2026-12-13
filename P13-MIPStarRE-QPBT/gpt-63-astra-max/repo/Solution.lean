module

public import QPBT.Palomar.PauliCompleteness
public import QPBT.Palomar.LowDegreeSoundness
public import QPBT.Palomar.PauliSoundness
meta import Lean

/-! # Verified quantum Pauli basis test

Check the transitive axiom sets of all four registered results and the
fixed-field construction as part of the build.
-/
open Lean MIPStarRE.QPBT in
run_cmd do
  for n in [``Palomar.exists_spcc_value_one, ``Palomar.exists_ld_soundness,
      ``Palomar.pauli_soundness, ``Palomar.pauli_soundness_qubit, ``fixedFieldModel] do
    let axioms ← collectAxioms n
    unless axioms.qsort Name.lt == #[``propext, ``Classical.choice, ``Quot.sound].qsort Name.lt do
      throwError "Unexpected axioms of {n}: {axioms}"
