module

public import OAI.NumberTheory.DirichletL.MeanSquare.TransformedColumns

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding NumberField Set

open scoped Classical

namespace CanonicalQuadraticSieve

open CompletedGauss IdealMobiusDivisorSum

theorem product_fiber_card (P : Finset (Ideal O×Ideal O)) (I) (hI : I≠0) :
    (P.filter (fun p => p.1*p.2=I)).card≤(idealDivisors I).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    apply (mem_idealDivisors hI).mpr
    rw [←(Finset.mem_filter.mp hp).2]
    simp
  · intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    apply Prod.ext he
    apply mul_left_cancel₀ (show p.1≠0 by
        intro hz
        simp only [hz,zero_mul] at hp'
        exact hI hp'.symm)
    grind

end CanonicalQuadraticSieve

namespace CompletedGauss

section

open CanonicalQuadraticSieve ConcretePrimeRowBridge

variable (H₀ : ℝ)

def shortCubeRange : Finset (Ideal O) :=
  (idealsUpTo ⌈H₀⌉₊).filter (fun H => Ideal.absNorm H <H₀)

theorem mem_shortCubeRange (H) :
    H∈shortCubeRange H₀ ↔ H≠0 ∧ Ideal.absNorm H <H₀ := by
  rw [shortCubeRange,Finset.mem_filter,mem_idealsUpTo]
  constructor
  · grind
  · rintro ⟨hH,hn⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (fun hz => hH (Ideal.absNorm_eq_zero_iff.mp hz)),
      Nat.cast_le.mp (hn.le.trans (Nat.le_ceil H₀))⟩,hn⟩

end

end CompletedGauss

namespace CanonicalQuadraticSieve

open CompletedGauss QuadraticSquarefreeKernel

theorem squarefree_all_column_energy {n } [Fintype n]
    (cols : n → Ideal O) (hinj : Function.Injective cols) (X K : ℝ)
    (hcols : ∀j,Squarefree (cols j) ∧ (Ideal.absNorm (cols j):ℝ)≤X) (a : n → ℂ) :
    ∑k : idealRange K,‖∑j,quadraticRow k.val (primaryGenerator (cols j))*a j‖^2 ≤
      4*sieveNorm X K*∑j,‖a j‖^2 := by
  classical
  let sector (E : fixedBadPrimes.powerset) := {j : n // badPrimeSector (cols j)=E}
  have hsector (E : fixedBadPrimes.powerset) :
      ∑k : idealRange K,‖∑j : sector E,quadraticRow k.val (primaryGenerator (cols j.val))*a j.val‖^2 ≤
        sieveNorm X K*∑j : sector E,‖a j.val‖^2 := by
    let good : sector E → Ideal O := fun j => goodSquarefreePart (cols j.val)
    have hgood (j : sector E) : Admissible (good j) ∧ Ideal.absNorm (good j) ≤X :=
      mem_idealRange.mp (mem_idealRange.mpr ⟨goodSquarefreePart_admissible (cols ↑j), (Nat.cast_le.mpr (goodSquarefreePart_norm_le (cols ↑j) ((hcols j.val).1))).trans ((hcols j.val).2)⟩)
    let B : Matrix (sector E) (idealRange K) ℂ := fun j k => quadraticRow k.val (primaryGenerator (good j))
    have hB := family_squared_norm_le good (fun k : idealRange K => k.val) (by
        intro i j hij
        apply Subtype.ext
        apply hinj
        exact goodSquarefreePart_injective_on_sector _ _ (hcols i.val).1 (hcols j.val).1
          (i.property.trans j.property.symm) hij) Subtype.val_injective X K
      hgood (fun k => mem_idealRange.mp k.property)
    have he := FiniteSieveOperator.energy_bound B.conjTranspose (fun j => a j.val)
    rw [FiniteSieveOperator.operator_conjTranspose_norm,show B.conjTranspose= fun k j => quadraticRow k.val (primaryGenerator (good j)) by
        ext k j
        exact canonical_quadraticRow_star _ (mem_idealRange.mp k.property).1 _] at he
    have hrow (k : idealRange K) :
        ∑j : sector E,quadraticRow k.val (primaryGenerator (cols j.val))*a j.val =
          quadraticRow k.val (primaryGenerator (sectorBadIdeal E))*
          ∑j : sector E,quadraticRow k.val (primaryGenerator (good j))*a j.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show quadraticRow k.val (primaryGenerator (cols j.val))= quadraticRow k.val (primaryGenerator (sectorBadIdeal E))*quadraticRow k.val (primaryGenerator (good j)) by
          conv_lhs => rw [←sector_bad_good_product (cols j.val) (hcols j.val).1 E j.property]
          rw [primaryGenerator_mul,canonical_quadraticRow_argument_mul _ (mem_idealRange.mp k.property).1]]
      ring
    have hpoint (k : idealRange K) :
        ‖∑j : sector E,quadraticRow k.val (primaryGenerator (cols j.val))*a j.val‖^2≤
          ‖∑j : sector E,quadraticRow k.val (primaryGenerator (good j))*a j.val‖^2 := by
      rw [hrow,norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _) (quadraticRow_norm_le_one _ _)
    exact (Finset.sum_le_sum (fun k _ => hpoint k)).trans
      (he.trans (mul_le_mul_of_nonneg_right hB (by positivity)))
  have hpoint (k : idealRange K) :
      ‖∑j,quadraticRow k.val (primaryGenerator (cols j))*a j‖^2≤
        4*∑E : fixedBadPrimes.powerset,‖∑j : sector E,quadraticRow k.val (primaryGenerator (cols j.val))*a j.val‖^2 := by
    rw [←Fintype.sum_fiberwise (fun j => badPrimeSector (cols j))]
    apply (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sum_le Finset.univ (fun E =>
            ∑j : sector E,quadraticRow k.val (primaryGenerator (cols j.val))*a j.val)) 2).trans
    simpa [show Fintype.card fixedBadPrimes.powerset=4 by rw [Fintype.card_coe,fixedBadPrimes_powerset_card],fixedBadPrimes_card] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1)
          (fun E => ‖∑j : sector E,quadraticRow k.val (primaryGenerator (cols j.val))*a j.val‖)
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    _ = _ := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ 4*∑E : fixedBadPrimes.powerset,sieveNorm X K*∑j : sector E,‖a j.val‖^2 := by
      gcongr with E
      exact hsector E
    _ = _ := by
      rw [←Finset.mul_sum,show ∑E : fixedBadPrimes.powerset,∑j : sector E,‖a j.val‖^2 =∑j,‖a j‖^2 from Fintype.sum_fiberwise (fun j => badPrimeSector (cols j)) (fun j => ‖a j‖^2)]
      ring
