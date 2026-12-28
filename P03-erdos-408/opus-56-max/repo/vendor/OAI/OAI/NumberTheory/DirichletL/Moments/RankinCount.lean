module

public import OAI.NumberTheory.DirichletL.Moments.Rankin

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRankinCount

open IdealMobiusDivisorSum UniqueFactorizationMonoid

local notation "O" => ActualEisensteinCubic.O

variable (R : Finset (Ideal O))

section
variable (I : Ideal O)

def powerCode (P : R)  :=
  (normalizedFactors I).count (P:Ideal O)-1

theorem powerCode_reconstruct (hI : I ≠ 0)
    (hR : primeSupport I=R) :
    I=∏ P : R,(P:Ideal O)^(powerCode R I P+1) := by
  have he (P : R) : powerCode R I P+1=(normalizedFactors I).count (P:Ideal O) := by
    have hc := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (show (P:Ideal O) ∈ primeSupport I from hR ▸ P.property))
    dsimp only [powerCode]
    omega
  simp_rw [he]
  calc
    I=_ := (Ideal.prod_normalizedFactors_eq_self hI).symm
    _=_ := Finset.prod_multiset_count _
    _=_ := by
      rw [Finset.prod_coe_sort R (fun P => P^(normalizedFactors I).count P)]
      rw [← hR]
      rfl

end

theorem powerCode_injOn (S : Finset (Ideal O))
    (hS : ∀ I ∈ S,I ≠ 0) (hR : ∀ I ∈ S,primeSupport I=R) :
    Set.InjOn (powerCode R) S := by
  intro I hI J hJ he
  rw [powerCode_reconstruct R I (hS I hI) (hR I hI),powerCode_reconstruct R J (hS J hJ) (hR J hJ),he]

theorem ideal_mass_eq (I : Ideal O) (hI : I ≠ 0)
    (hR : primeSupport I=R) (δ : ℝ) :
    (Ideal.absNorm I:ℝ)^(-δ)=
      ∏ P : R,((Ideal.absNorm (P:Ideal O):ℝ)^(powerCode R I P+1))^(-δ) := by
  have he := congrArg (fun J => (Ideal.absNorm J:ℝ)^(-δ))
    (powerCode_reconstruct R I hI hR)
  simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] at he
  rw [he]
  exact (Real.finsetProd_rpow _ _ (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) _).symm
