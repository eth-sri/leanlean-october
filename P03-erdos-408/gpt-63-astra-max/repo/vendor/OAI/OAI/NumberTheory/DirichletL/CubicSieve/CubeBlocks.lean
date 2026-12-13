module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.UniformTailBounds

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal UniqueFactorizationMonoid
open scoped ContDiff

namespace InitialMeanSquare
open SecondPassArithmetic
open FirstCauchyArithmetic (supportMobius supportConjugateSum)

def conjugateMonoid (Ψ : O→*ℂ) : O→*ℂ where
  toFun x := star <| Ψ x
  map_one' := by simp
  map_mul' x y := by simp [map_mul]

end InitialMeanSquare

namespace CompletedGauss

section
open CanonicalQuadraticSieve QuadraticSquarefreeKernel

section
variable (I : Ideal O)

def PowerfulIdeal : Prop :=
  I≠0 ∧ ∀P∈normalizedFactors I, 2≤(normalizedFactors I).count P

theorem powerful_squarefree_dvd_squarePart (hI : PowerfulIdeal I) :
    squarefreePart I ∣ squarePart I := by
  have ha := squarePart_ne_zero hI.1
  have hb := squarefree_squarefreePart I |>.ne_zero
  apply dvd_iff_normalizedFactors_le_normalizedFactors hb ha |>.mpr
  apply Multiset.le_iff_count.mpr
  intro P
  have he := congrArg normalizedFactors <| squarePart_sq_mul_squarefreePart I
  rw [normalizedFactors_mul (pow_ne_zero _ ha) hb,normalizedFactors_pow] at he
  have hc := congrArg (Multiset.count P) he
  simp only [Multiset.count_add,Multiset.count_nsmul] at hc
  have hsf := Multiset.nodup_iff_count_le_one.mp
    (squarefree_iff_nodup_normalizedFactors hb |>.mp <| squarefree_squarefreePart I) P
  by_cases hzero : (normalizedFactors <| squarefreePart I).count P=0
  · omega
  · have hp := hI.2 P <| Multiset.count_pos.mp <| by omega
    omega

theorem powerful_exists_square_cube (hI : PowerfulIdeal I) :
    ∃A : Ideal O, A≠0 ∧ A^2*squarefreePart I^3=I := by
  obtain ⟨A,hA⟩ := powerful_squarefree_dvd_squarePart I hI
  have ha : A≠0 := by
    intro hz
    apply squarePart_ne_zero hI.1
    rw [hA,hz,mul_zero]
  refine ⟨A,ha,?_⟩
  calc
    _ = (squarefreePart I*A)^2*squarefreePart I := by ring
    _ = I := Eq.trans (by rw [←hA]) <| squarePart_sq_mul_squarefreePart I

def powerfulBase : Ideal O :=
  if hI : PowerfulIdeal I then (powerful_exists_square_cube I hI).choose else 0

theorem powerfulBase_spec (hI : PowerfulIdeal I) :
    powerfulBase I≠0 ∧ powerfulBase I^2*squarefreePart I^3=I := by
  rw [powerfulBase,dite_eq_left hI]
  exact powerful_exists_square_cube I hI |>.choose_spec

end

theorem powerfulBase_injective_on_fiber (I J : Ideal O)
    (hI : PowerfulIdeal I) (hJ : PowerfulIdeal J)
    (hb : squarefreePart I=squarefreePart J) (ha : powerfulBase I=powerfulBase J) : I=J := by
  rw [←powerfulBase_spec I hI |>.2,←powerfulBase_spec J hJ |>.2,ha,hb]

theorem powerfulBase_norm_bound (I : Ideal O) (hI : PowerfulIdeal I) (X : ℝ)
    (hX : 𝒩 I≤X) :
    1≤𝒩 (squarefreePart I) ∧
    𝒩 (squarefreePart I)≤X ∧
    𝒩 (powerfulBase I)≤Real.sqrt X/𝒩 (squarefreePart I) := by
  have ha := powerfulBase_spec I hI |>.1
  have hb := squarefree_squarefreePart I |>.ne_zero
  have ha1 : 1≤𝒩 (powerfulBase I) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun hz => ha <| Ideal.absNorm_eq_zero_iff.mp hz
  have hb1 : 1≤𝒩 (squarefreePart I) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun hz => hb <| Ideal.absNorm_eq_zero_iff.mp hz
  have hnorm : 𝒩 (powerfulBase I)^2*𝒩 (squarefreePart I)^3=𝒩 I := by
    have h := congrArg (fun J => 𝒩 J) (powerfulBase_spec I hI).2
    simpa only [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow] using h
  have hX0 := Nat.cast_nonneg _ |>.trans hX
  have hb2 : 𝒩 (squarefreePart I)≤𝒩 (squarefreePart I)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb1 <| show (1:ℕ)≤3 by decide
  have hab : (𝒩 (powerfulBase I)*𝒩 (squarefreePart I))^2≤X := by
    calc
      _ = 𝒩 (powerfulBase I)^2*𝒩 (squarefreePart I)^2 := by ring
      _ ≤ X := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 <| by decide) <| sq_nonneg _) <| hnorm.trans_le hX
  have hbX : 𝒩 (squarefreePart I)≤X := le_trans hb2 <| le_trans (le_mul_of_one_le_left (by positivity) <| one_le_pow₀ ha1) <| hnorm.trans_le hX
  refine ⟨hb1,hbX,?_⟩
  apply le_div_iff₀ (by linarith : 0<𝒩 (squarefreePart I)) |>.mpr
  nlinarith [Real.sq_sqrt hX0,Real.sqrt_nonneg X]

end
open CanonicalQuadraticSieve QuadraticSquarefreeKernel

section
variable (S : Finset <| Ideal O) (X : ℝ) (hX : 1≤X)
  (hS : ∀I∈S,PowerfulIdeal I ∧ 𝒩 I≤X)
include hS

theorem powerful_fiber_count (B : Ideal O) (hB : B∈S.image squarefreePart) :
    ((S.filter (squarefreePart ·=B)).card:ℝ)≤128*Real.sqrt X/𝒩 B := by
  obtain ⟨I,hI,hIB⟩ := Finset.mem_image.mp hB
  have hi := hS I hI
  have hnorm := powerfulBase_norm_bound I hi.1 X hi.2
  rw [hIB] at hnorm
  have hAb : 1≤𝒩 (powerfulBase I) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun hz => powerfulBase_spec I hi.1 |>.1 <| Ideal.absNorm_eq_zero_iff.mp hz
  have hscale := hAb.trans hnorm.2.2
  let T := S.filter (squarefreePart ·=B)
  have hinj : Set.InjOn powerfulBase T := fun J hJ lengthScale hL he => powerfulBase_injective_on_fiber J lengthScale (hS J (Finset.mem_filter.mp hJ).1).1
      (hS lengthScale (Finset.mem_filter.mp hL).1).1
      (Finset.mem_filter.mp hJ |>.2.trans (Finset.mem_filter.mp hL).2.symm) he
  have hcount := DescentFiberCost.finite_ideal_count_real (T.image powerfulBase)
    (Real.sqrt X/𝒩 B) hscale (fun J hJ => by
      obtain ⟨lengthScale,hL,rfl⟩ := Finset.mem_image.mp hJ
      exact powerfulBase_spec lengthScale (hS lengthScale (Finset.mem_filter.mp hL).1).1 |>.1) fun J hJ => by
      obtain ⟨lengthScale,hL,rfl⟩ := Finset.mem_image.mp hJ
      have hp := powerfulBase_norm_bound lengthScale (hS lengthScale (Finset.mem_filter.mp hL).1).1 X
        (hS lengthScale (Finset.mem_filter.mp hL).1).2
      grind
  rw [Finset.card_image_iff.mpr hinj] at hcount
  simpa only [mul_div_assoc] using hcount

include hX in
theorem powerful_ideal_count_log :
    (S.card:ℝ)≤32768*Real.sqrt X*(columnDyadicLength X+1:ℝ) := by
  let B := S.image squarefreePart
  have hBn (J : Ideal O) (hJ : J∈B) : J≠0 ∧ 𝒩 J≤X := by
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ
    exact ⟨squarefree_squarefreePart I |>.ne_zero,powerfulBase_norm_bound I (hS I hI).1 X (hS I hI).2 |>.2.1⟩
  have he : (S.card:ℝ)=∑J∈B,(S.filter (fun I => squarefreePart I=J) |>.card:ℝ) := by
    calc
      _ = ∑_I∈S,(1:ℝ) := by simp
      _ = ∑J∈B,∑_I∈S.filter fun I => squarefreePart I=J,(1:ℝ) :=
        Finset.sum_fiberwise_of_maps_to (fun I hI => Finset.mem_image_of_mem squarefreePart hI) _ |>.symm
      _ = _ := by simp
  rw [he]
  calc
    _ ≤ ∑J∈B,128*Real.sqrt X/𝒩 J := Finset.sum_le_sum <| powerful_fiber_count S X hS
    _ = 128*Real.sqrt X*∑J∈B,1/𝒩 J := by rw [Finset.mul_sum]; congr 1; ext J; ring
    _ ≤ 128*Real.sqrt X*(256*(columnDyadicLength X+1:ℝ)) :=
      mul_le_mul_of_nonneg_left (finite_inverse_norm_sum B X (fun J hJ => hBn J hJ |>.1)
        fun J hJ => hBn J hJ |>.2) <| by positivity
    _ = _ := by ring

end

theorem powerful_ideal_count (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀ (S : Finset (Ideal O)) (X : ℝ), 1≤X →
      (∀I∈S,PowerfulIdeal I ∧ 𝒩 I≤X) →
      (S.card:ℝ)≤C*X^(1/2+ε) := by
  let C := 32768*(2+1/(ε*Real.log 2))
  have hC : 0<C := by have hl : 0<Real.log 2 := Real.log_pos (by norm_num); dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro S X hX hS
  apply powerful_ideal_count_log S X hX hS |>.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (columnDyadicLength_small_power ε hε X hX) (by positivity)) (by
      rw [Real.rpow_add (by linarith : 0<X),←Real.sqrt_eq_rpow]
      ring)

end CompletedGauss

end OAI
