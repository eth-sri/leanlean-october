module
public import Glennie.Automorphism
public import Glennie.Native.AlgebraLaws
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace Glennie.Compact.Affine20
noncomputable section
set_option autoImplicit false

abbrev Triple := Fin 3 → Fin 3 → Albert

abbrev Ledger54 :=
  (Fin 3 → Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ×
    (Fin 3 → Fin 3 → ℝ)

def ledger54 (T : Triple) : Ledger54 :=
  (ledger (T 0) (T 1) (T 2), fun i j => inner (T 0 i) (T 1 j),
    fun j k => inner (T 1 j) (T 2 k), fun k i => inner (T 2 k) (T 0 i))

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i with | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | 2 => Or.inr (Or.inr rfl)

def mapAtoms (g : CompactAutomorphism) (T : Triple) : Triple :=
  fun a i => g.equiv (T a i)

theorem mapAtoms_slot (g : CompactAutomorphism) (T : Triple) (a : Fin 3) :
    mapAtoms g T a = fun i => g.equiv (T a i) := rfl

theorem ledger54_C (T : Triple) (i j k : Fin 3) :
    (ledger54 T).1 i j k = ledger (T 0) (T 1) (T 2) i j k := rfl

theorem ledger54_P (T : Triple) (i j : Fin 3) :
    (ledger54 T).2.1 i j = inner (T 0 i) (T 1 j) := rfl

theorem ledger54_Q (T : Triple) (j k : Fin 3) :
    (ledger54 T).2.2.1 j k = inner (T 1 j) (T 2 k) := rfl

theorem ledger54_R (T : Triple) (k i : Fin 3) :
    (ledger54 T).2.2.2 k i = inner (T 2 k) (T 0 i) := rfl

theorem ledger54_map (g : CompactAutomorphism) (T : Triple) :
    ledger54 (mapAtoms g T) = ledger54 T :=
  Prod.ext (funext fun i => funext fun j => funext fun k => g.ledger_map (T 0) (T 1) (T 2) i j k)
    (Prod.ext (funext fun i => funext fun j => g.inner_map (T 0 i) (T 1 j))
      (Prod.ext (funext fun j => funext fun k => g.inner_map (T 1 j) (T 2 k))
        (funext fun k => funext fun i => g.inner_map (T 2 k) (T 0 i))))

end
end Glennie.Compact.Affine20
