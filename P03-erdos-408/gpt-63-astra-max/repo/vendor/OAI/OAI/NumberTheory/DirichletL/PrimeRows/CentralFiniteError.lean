module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralErrorSaving
public import OAI.NumberTheory.DirichletL.PrimeRows.PhysicalDyad

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open ProbePhysical
variable {ι : Type*} [Fintype ι]

lemma central_prime_tuple_count {K : ℕ} (T : Fin K→Finset PrimeIdeal)
    (Z b : ℝ) (hZ : 0<Z) (hb : 0≤b) (length : Fin K→ℝ)
    (hl : ∑j,length j=(1/6:ℝ))
    (hT : ∀j P,P∈T j → (P.val.absNorm:ℝ)≤b*Z^length j) :
    (Fintype.card (∀j,T j):ℝ)≤(128*b)^K*Z ^ᵣ (1/6) := by
  have hc (j : Fin K) : (T j |>.card:ℝ)≤128*b*Z^length j := by
    have hh := ProbeSelectedPrimeSums.finite_ideal_count (T j |>.image Subtype.val) (b*Z^length j) (by positivity)
      (by intro I hI;obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hI;exact p.property.ne_zero)
      <| by grind
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective,mul_assoc] using hh
  rw [Fintype.card_pi,Nat.cast_prod]
  simp only [Fintype.card_coe]
  exact le_of_le_of_eq (Finset.prod_le_prod₀ (fun j _=>Nat.cast_nonneg _) fun j _=>hc j) <| by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.rpow_sum_of_pos hZ,hl]

end OAI.SevenEighths.ProbeHighRowFamily
