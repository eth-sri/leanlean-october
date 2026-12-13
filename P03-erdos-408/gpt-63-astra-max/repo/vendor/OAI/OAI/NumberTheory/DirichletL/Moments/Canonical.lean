module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing
public import OAI.NumberTheory.DirichletL.Moments.FullCorrelation

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCanonical
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT ConcretePrimeRowBridge
open CenteredMomentCorrelation

section
variable (P : EisIdeal) [P.IsMaximal] (hg : goodLambda ∉ P)

theorem actualSextic_order_six (hchar : ringChar (Eis ⧸ P) ≠ 2) :
    orderOf (actualSextic P hg) = 6 := by
  let Φ : MulChar (Eis ⧸ P) Eis →* MulChar (Eis ⧸ P) ℂ :=
    MulChar.ringHomCompHom eisEmbedding
  have hΦ : Function.Injective Φ := by
    intro x y h
    apply MulChar.ext
    intro t
    apply eisEmbedding_injective
    exact congrArg (fun f : MulChar (Eis ⧸ P) ℂ => f t) h
  exact orderOf_injective Φ hΦ _ |>.trans <| sexticChar_order P hg hchar

variable {c : ℕ} (hc : 1 ≤ c)

def primePowerRow (x : Eis ⧸ P ^ c) : ℂ :=
  (actualSextic P hg ^ c) <| primePowerReduction P hc x

def canonicalPrimePowerCharacter : MulChar (Eis ⧸ P ^ c) ℂ :=
  primePowerCharacter P hc <| actualSextic P hg ^ c

theorem canonicalPrimePowerCharacter_mk (x : Eis) :
    canonicalPrimePowerCharacter P hg hc (Ideal.Quotient.mk (P ^ c) x) =
      CanonicalRowCompletion.idealRowHom x (P ^ c) := by
  change (actualSextic P hg ^ c) (Ideal.Quotient.mk P x) = _
  rw [MulChar.pow_apply' _ <| by omega, map_pow,
    CanonicalRowCompletion.idealRowHom_prime x P hg]

end

variable {ι : Type*}

theorem pairwise_isCoprime_pow (P : ι → EisIdeal) (c : ι → ℕ)
    (hcop : Pairwise <| Function.onFun IsCoprime P) :
    Pairwise <| Function.onFun IsCoprime fun i => P i ^ c i := fun i j hij => hcop hij |>.pow

variable [Fintype ι] (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal] (hg : ∀ i, goodLambda ∉ P i)
  (c : ι → ℕ) (hc : ∀ i, 1 ≤ c i) (hcop : Pairwise <| Function.onFun IsCoprime P)

def canonicalCRTCharacter :
    MulChar (Eis ⧸ ∏ i, P i ^ c i) ℂ :=
  crtCharacter (IdealGaussCRT.quotientProdEquivPi (fun i => P i ^ c i)
    <| pairwise_isCoprime_pow P c hcop)
    fun i => canonicalPrimePowerCharacter (P i) (hg i) <| hc i

theorem canonicalCRTCharacter_mk (x : Eis) :
    canonicalCRTCharacter P hg c hc hcop (Ideal.Quotient.mk (∏ i, P i ^ c i) x) =
      CanonicalRowCompletion.idealRowHom x (∏ i, P i ^ c i) := by
  simp only [canonicalCRTCharacter, crtCharacter_apply,
    IdealGaussCRT.quotientProdEquivPi_mk, canonicalPrimePowerCharacter_mk, map_prod]

theorem canonicalCRTCorrelation
    [Fintype <| Eis ⧸ ∏ i, P i ^ c i] [∀ i, Fintype <| Eis ⧸ P i ^ c i]
    (u v k : Eis ⧸ ∏ i, P i ^ c i) :
    let e := IdealGaussCRT.quotientProdEquivPi (fun i => P i ^ c i)
      <| pairwise_isCoprime_pow P c hcop
    fullCorrelation (v * ·) (u * ·)
      (canonicalCRTCharacter P hg c hc hcop) (canonicalCRTCharacter P hg c hc hcop) k =
      ∏ i, fullCorrelation (e v i * ·) (e u i * ·)
        (primePowerRow (P i) (hg i) <| hc i) (primePowerRow (P i) (hg i) <| hc i)
        (e k i) := by
  dsimp only
  change fullCorrelation (v * ·) (u * ·)
    (fun x => ∏ i, primePowerRow (P i) (hg i) (hc i)
      (IdealGaussCRT.quotientProdEquivPi _ _ x i))
    (fun x => ∏ i, primePowerRow (P i) (hg i) (hc i)
      (IdealGaussCRT.quotientProdEquivPi _ _ x i)) k = _
  rw [fullCorrelation_ringEquiv (IdealGaussCRT.quotientProdEquivPi _ _) u v k
    (fun x => ∏ i, primePowerRow (P i) (hg i) (hc i) (x i))
    fun x => ∏ i, primePowerRow (P i) (hg i) (hc i) (x i), fullCorrelation_pi]

end OAI.SevenEighths.CenteredMomentCanonical
