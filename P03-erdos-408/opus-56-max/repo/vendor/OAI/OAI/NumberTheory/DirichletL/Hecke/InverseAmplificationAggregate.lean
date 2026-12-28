module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationFamily
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationScaleSup

@[expose] public noncomputable section

namespace OAI

open Set

open scoped Classical

namespace SevenEighths.HeckeInverseAmplification

abbrev PrimeIdeal := SmoothMobiusCorrection.PrimeIdeal

def primeRowMap (p : FreeRow×PrimeIdeal)  :=
  amplifiedElement ⟨p.1.val,p.1.property.1⟩ ⟨p.2.val,p.2.property.ne_zero⟩

theorem primeRowMap_injective : Function.Injective primeRowMap := by
  intro p q hpq
  have hh := rowMap_injective (show rowMap (p.1,⟨p.2.val,p.2.property.ne_zero⟩)= rowMap (q.1,⟨q.2.val,q.2.property.ne_zero⟩) from congrArg Subtype.val hpq)
  grind

theorem primeRowMap_norm_bound (p) (U V : ℝ)
    (hU : (Ideal.span {p.1.val}).absNorm≤U) (hV : (p.2.val.absNorm : ℝ)≤V) :
    ((Ideal.span { (primeRowMap p).val }).absNorm : ℝ)≤U*V^6 := by
  have hn := rowMap_norm (p.1,⟨p.2.val,p.2.property.ne_zero⟩)
  change ((Ideal.span {rowMap (p.1,⟨p.2.val,p.2.property.ne_zero⟩)}).absNorm : ℝ)≤_
  rw [hn,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul hU (pow_le_pow_left₀ (Nat.cast_nonneg _) hV 6)
    (by positivity) ((Nat.cast_nonneg _).trans hU)
