module

public import OAI.NumberTheory.DirichletL.Detector.GramPrimaryLattice

public section

namespace OAI.SevenEighths.ProbeGramCommon

open CanonicalQuadraticSieve CompletedGauss RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {ι : Type*} [Fintype ι]

variable (S : Finset Id) (hS : ∀p∈S,p.IsMaximal) (hbad : fixedBadPrimes⊆S) (σ : RayRing) (C k d : O) (hCd : λ₀^2∣C*d-1) (u : Oˣ) (a b : ℕ) (r : O) (hr : Supported (Ideal.span {r})) (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)
include hbad hCd

section
variable (n m : O)

lemma jointExtension_zero_off_primary_left (hn : ¬(Supported (Ideal.span {n}) ∧ λ₀^2∣n-1)) :
    jointExtension S hS σ C k u a b r hr P hg c (d*n) (d*m)=0 := by
  simp only [jointExtension,jointFixed,show primaryCoefficient S hS σ (C*(d*n))=0 by
      by_contra h
      apply hn
      apply primaryCoefficient_residual S hS hbad σ (C*d) n hCd
      simpa only [mul_assoc] using h,zero_mul]

lemma jointExtension_zero_off_primary_right (hm : ¬(Supported (Ideal.span {m}) ∧ λ₀^2∣m-1)) :
    jointExtension S hS σ C k u a b r hr P hg c (d*n) (d*m)=0 := by
  simp only [jointExtension,jointFixed,show primaryCoefficient S hS σ (C*(d*m))=0 by
      by_contra h
      apply hm
      apply primaryCoefficient_residual S hS hbad σ (C*d) m hCd
      simpa only [mul_assoc] using h,star_zero,mul_zero,zero_mul]

end

theorem jointExtension_ideal_lattice (W : O→O→ℂ) :
    ∑'I : SupportedIdeal,∑'J : SupportedIdeal,
      jointExtension S hS σ C k u a b r hr P hg c (d*primaryGenerator I.val) (d*primaryGenerator J.val)*
        W (primaryGenerator I.val) (primaryGenerator J.val) =
      ∑'n : O,∑'m : O,jointExtension S hS σ C k u a b r hr P hg c (d*n) (d*m)*W n m := by
  apply primary_ideal_pair_tsum (fun n m=>jointExtension S hS σ C k u a b r hr P hg c (d*n) (d*m)*W n m)
  · grind [jointExtension_zero_off_primary_left]
  grind [jointExtension_zero_off_primary_right]
