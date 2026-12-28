module

public import OAI.NumberTheory.DirichletL.Detector.LowGramFixedCoefficient
public import OAI.NumberTheory.DirichletL.Detector.GramMean

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open CanonicalQuadraticSieve CanonicalRowCompletion

local notation "O" => ActualEisensteinCubic.O

variable (u : Oˣ) (a b : ℕ) (r : O)

def numeratorExtension (hr : Supported (Ideal.span {r}))  :=
  numeratorBadTwist u a b r hr*movingNumeratorRow r hr

lemma numeratorExtension_primary (k n : O)
    (hr : Supported (Ideal.span {r})) (hpr : λ₀^2∣r-1)
    (hk : k=u.val*λ₀^a* 2 ^b*r)
    (hn : Supported (Ideal.span {n})) (hpn : λ₀^2∣n-1) :
    numeratorExtension u a b r hr n=idealRowHom k (Ideal.span {n}) := by
  rw [hk]
  exact (idealRowHom_factor_numerator u a b r n hr hpr hn hpn).symm
