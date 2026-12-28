module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.UniformTailBounds

@[expose] public noncomputable section

namespace OAI

open AddChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

namespace InitialMeanSquare

open SecondPassArithmetic

def conjugateMonoid (Ψ : O→*ℂ) : O→*ℂ where
  toFun x := star (Ψ x)
  map_one' := by simp
  map_mul' x y := by simp

variable {ι : Type*} [DecidableEq ι] (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal]

variable (hc : ∀i,ringChar (O⧸Ideal.span {p i})≠2)

include hc

end InitialMeanSquare

namespace CompletedGauss

section

open CanonicalQuadraticSieve QuadraticSquarefreeKernel

variable (I : Ideal O)

def PowerfulIdeal  :=
  I≠0 ∧ ∀P∈normalizedFactors I, 2≤(normalizedFactors I).count P

theorem powerful_exists_square_cube (hI : PowerfulIdeal I) :
    ∃A : Ideal O, A≠0 ∧ A^2*squarefreePart I^3=I := by
  obtain ⟨A,hA⟩ := by
      have ha := squarePart_ne_zero hI.1
      have hb := (squarefree_squarefreePart I).ne_zero
      apply (dvd_iff_normalizedFactors_le_normalizedFactors hb ha).mpr
      apply Multiset.le_iff_count.mpr
      intro P
      have he := congrArg normalizedFactors (squarePart_sq_mul_squarefreePart I)
      rw [normalizedFactors_mul (pow_ne_zero _ ha) hb,normalizedFactors_pow] at he
      have hc := congrArg (Multiset.count P) he
      simp only [Multiset.count_add,Multiset.count_nsmul] at hc
      have hsf := Multiset.nodup_iff_count_le_one.mp
        ((squarefree_iff_nodup_normalizedFactors hb).mp (squarefree_squarefreePart I)) P
      by_cases hzero : (normalizedFactors (squarefreePart I)).count P=0
      · omega
      · have hp := hI.2 P (Multiset.count_pos.mp (by omega))
        omega
  refine ⟨A,by
      intro hz
      have h := squarePart_ne_zero hI.1
      grind,?_⟩
  calc
    _ = (squarefreePart I*A)^2*squarefreePart I := by ring
    _ = squarePart I^2*squarefreePart I := by grind
    _ = I := squarePart_sq_mul_squarefreePart I

def powerfulBase  :=
  if hI : PowerfulIdeal I then (powerful_exists_square_cube I hI).choose else 0

theorem powerfulBase_spec (hI : PowerfulIdeal I) :
    powerfulBase I≠0 ∧ powerfulBase I^2*squarefreePart I^3=I := by
  rw [powerfulBase,dite_eq_left hI]
  grind

theorem powerfulBase_injective_on_fiber (J)
    (hI : PowerfulIdeal I) (hJ : PowerfulIdeal J)
    (hb : squarefreePart I=squarefreePart J) (ha : powerfulBase I=powerfulBase J) : I=J := by
  grind [powerfulBase_spec]

theorem powerfulBase_norm_bound (hI : PowerfulIdeal I) (X : ℝ)
    (hX : (Ideal.absNorm I:ℝ)≤X) :
    1≤(Ideal.absNorm (squarefreePart I):ℝ) ∧
    Ideal.absNorm (squarefreePart I) ≤X ∧
    Ideal.absNorm (powerfulBase I) ≤Real.sqrt X/ Ideal.absNorm (squarefreePart I) := by
  have hb1 : 1≤(Ideal.absNorm (squarefreePart I):ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => ((squarefree_squarefreePart I).ne_zero) (Ideal.absNorm_eq_zero_iff.mp hz))
  have hnorm : (Ideal.absNorm (powerfulBase I):ℝ)^2*(Ideal.absNorm (squarefreePart I):ℝ)^3= Ideal.absNorm I := by
    simpa  using congrArg (fun J => (Ideal.absNorm J:ℝ)) (powerfulBase_spec I hI).2
  have hX0 : 0≤X := by linarith
  have hb2 : (Ideal.absNorm (squarefreePart I):ℝ)≤(Ideal.absNorm (squarefreePart I):ℝ)^3 := by
    simpa  using pow_le_pow_right₀ hb1 (show 1≤3 by decide)
  have hab : ((Ideal.absNorm (powerfulBase I):ℝ)*(Ideal.absNorm (squarefreePart I):ℝ))^2≤X := by
    nlinarith
  refine ⟨hb1,by
      calc
        _ ≤ _ := hb2
        _ ≤ _ :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => ((powerfulBase_spec I hI).1) (Ideal.absNorm_eq_zero_iff.mp hz))))
        _ ≤ X := hnorm.trans_le hX,?_⟩
  apply (le_div_iff₀ (by linarith : 0<(Ideal.absNorm (squarefreePart I):ℝ))).mpr
  nlinarith [Real.sq_sqrt hX0,Real.sqrt_nonneg X]

end

open CanonicalQuadraticSieve QuadraticSquarefreeKernel

theorem powerful_ideal_count (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀ (S : Finset (Ideal O)) (X : ℝ), 1≤X →
      (∀I∈S,PowerfulIdeal I ∧ Ideal.absNorm I ≤X) →
      S.card ≤C*X^(1/2+ε) := by
  let C := 32768*(2+1/(ε*Real.log 2))
  refine ⟨C,by positivity,?_⟩
  intro S X hX hS
  apply (show (S.card:ℝ)≤32768*Real.sqrt X*(columnDyadicLength X+1:ℝ) by
      let B := S.image squarefreePart
      have hBn (J : Ideal O) (hJ : J∈B) : J≠0 ∧ Ideal.absNorm J ≤X := by
        obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ
        exact ⟨(squarefree_squarefreePart I).ne_zero,(powerfulBase_norm_bound I (hS I hI).1 X (hS I hI).2).2.1⟩
      rw [show (S.card:ℝ)=∑J∈B,((S.filter (fun I => squarefreePart I=J)).card:ℝ) by
          calc
            _ = ∑_I∈S,(1:ℝ) := by simp
            _ = ∑J∈B,∑_I∈S.filter (fun I => squarefreePart I=J),(1:ℝ) :=
              (Finset.sum_fiberwise_of_maps_to (fun I hI => Finset.mem_image_of_mem squarefreePart hI) _).symm
            _ = _ := by simp]
      calc
        _ ≤ ∑J∈B,128*Real.sqrt X/(Ideal.absNorm J:ℝ) := Finset.sum_le_sum (fun J hJ => by
            obtain ⟨I,hI,hIB⟩ := Finset.mem_image.mp hJ
            have hi := hS I hI
            have hnorm := powerfulBase_norm_bound I hi.1 X hi.2
            rw [hIB] at hnorm
            have hscale : 1≤Real.sqrt X/ Ideal.absNorm J := (show 1≤(Ideal.absNorm (powerfulBase I):ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => (powerfulBase_spec I hi.1).1 (Ideal.absNorm_eq_zero_iff.mp hz))).trans hnorm.2.2
            let T := S.filter (fun I => squarefreePart I=J)
            have hcard : (T.image powerfulBase).card=T.card := Finset.card_image_iff.mpr (by
                intro J hJ lengthScale hL he
                grind [powerfulBase_injective_on_fiber])
            have hcount := DescentFiberCost.finite_ideal_count_real (T.image powerfulBase)
              (Real.sqrt X/ Ideal.absNorm J) hscale (fun J hJ => by
                obtain ⟨lengthScale,hL,rfl⟩ := Finset.mem_image.mp hJ
                exact (powerfulBase_spec lengthScale (hS lengthScale (Finset.mem_filter.mp hL).1).1).1) (fun J hJ => by
                obtain ⟨lengthScale,hL,rfl⟩ := Finset.mem_image.mp hJ
                have hp := powerfulBase_norm_bound lengthScale (hS lengthScale (Finset.mem_filter.mp hL).1).1 X
                  (hS lengthScale (Finset.mem_filter.mp hL).1).2
                grind)
            grind)
        _ = 128*Real.sqrt X *∑J∈B,1/(Ideal.absNorm J:ℝ) := by rw [Finset.mul_sum]; ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (finite_inverse_norm_sum B X (fun J hJ => (hBn J hJ).1)
            (fun J hJ => (hBn J hJ).2)) (by positivity)
        _ = _ := by ring).trans
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (columnDyadicLength_small_power ε hε X hX) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by linarith),←Real.sqrt_eq_rpow]
      ring
