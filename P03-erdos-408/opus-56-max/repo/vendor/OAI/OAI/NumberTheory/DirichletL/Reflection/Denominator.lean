module

public import OAI.NumberTheory.DirichletL.Reflection.NormalizedEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open InverseReflectedNormalization InverseKernelSourceUniform

noncomputable section

variable {φ : Type*} [Fintype φ]

lemma sqrt_extraction_identity (A B C r U V)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hr : 0<r) (hU : 0<U) (hV : 0<V) :
    Real.sqrt A*Real.sqrt B/Real.sqrt C /
      (r*Real.sqrt (A*U)*(B*V)) =
      1/(r*Real.sqrt U*V*Real.sqrt (C*B)) := by
  rw [Real.sqrt_mul hA.le,Real.sqrt_mul hC.le]
  grind

def extractedOutsideScalar (F) (jF) (e : φ→Fin 3)
    (r U B R)  :=
  smallScalar R / (r*Real.sqrt (Ideal.absNorm (frozenExtracted F jF e 1) *U)*
    (Ideal.absNorm (frozenExtracted F jF e 2) *B))

lemma power_normalizer {Z } (hZ : 1≤Z) (v ell el S₀ B₀ Td) :
    smallScalar (Z^(v+3*ell+el-Td)) /
      (Z^(el/3)*Real.sqrt (Z^v)*Z^ell*Real.sqrt (Z^S₀*Z^B₀)) =
      outsideScalar Z v ell el S₀ B₀ Td := by
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_add hZ0,
    ← Real.rpow_mul hZ0.le,← Real.rpow_mul hZ0.le,
    ← Real.rpow_add hZ0,← Real.rpow_add hZ0,← Real.rpow_add hZ0]
  unfold outsideScalar
  rw [div_eq_mul_inv,← Real.rpow_neg hZ0.le]
  grind
