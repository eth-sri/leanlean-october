module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.CoprimeBilinearBound
public import OAI.NumberTheory.DirichletL.CubicSieve.RayExpansion
public import OAI.NumberTheory.DirichletL.GaussSum.ReflectionBrackets

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology FourierTransform SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CanonicalQuadraticSieve

section
open ConcretePrimeRowBridge CompletedGauss

theorem primaryGenerator_admissible (I : Ideal O) (hI : Admissible I) : primaryGenerator I ≠ 0 :=
  PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors I hI.1
    fun P hP => hI.2.2 P hP |>.1

theorem primaryGenerator_inj_on_admissible {I J : Ideal O}
    (hI : Admissible I) (hJ : Admissible J) (heq : primaryGenerator I = primaryGenerator J) : I = J := Eq.trans
    (primaryGenerator_spec I <| primaryGenerator_admissible I hI).1.symm
    <| Eq.trans (by rw [heq]) (primaryGenerator_spec J <| primaryGenerator_admissible J hJ).1

theorem sieveNorm_initial (M N : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    sieveNorm M N ≤ QuadraticInitialBound.initialSieveConstant * (M + (⌈N⌉₊ : ℝ) ^ 2) := by
  let F := idealRange N
  let R := idealRange M |>.image primaryGenerator
  have hF : ∀ I ∈ F, Admissible I := fun I hI => mem_idealRange.mp hI |>.1
  have hFp := fun I hI => hF I hI |>.1
  have hFg :=
    fun I hI P hP => (hF I hI).2.2 P hP |>.1
  have hchar : ∀ i : primePool F, ringChar (O ⧸ i.val) ≠ 2 := by
    intro i
    obtain ⟨I, hI, hP⟩ := mem_primePool_iff.mp i.property
    exact (hF I hI).2.2 i.val hP |>.2
  have hnat : 1 ≤ ⌈N⌉₊ := Nat.one_le_ceil_iff.mpr <| by linarith
  have hnorm : ∀ I ∈ F, Ideal.absNorm I ≤ ⌈N⌉₊ := fun I hI => Nat.cast_le.mp <| mem_idealRange.mp hI |>.2.trans <| Nat.le_ceil N
  have hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M := by
    intro z hz
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hz
    rw [primaryGenerator_norm_sq I <| primaryGenerator_admissible I (mem_idealRange.mp hI).1]
    exact mem_idealRange.mp hI |>.2
  have hgen : Set.InjOn primaryGenerator <| idealRange M := fun I hI J hJ heq => primaryGenerator_inj_on_admissible (mem_idealRange.mp hI).1 (mem_idealRange.mp hJ).1 heq
  apply FiniteSieveOperator.squared_norm_le_of_energy <| matrix M N
  · have hc := (QuadraticInitialBound.initialSieveConstant_pos).le
    positivity
  intro a
  let aext (I : Ideal O) : ℂ := if h : I ∈ F then a ⟨I, h⟩ else 0
  have hinner (z : O) :
      (∑ I ∈ F, aext I * idealSexticRow F hFp hFg I z ^ 3) =
        ∑ J : F, quadraticRow J.val z * a J := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro J _
    rw [quadraticRow_eq F hF J.val J.property z]
    simp only [aext, dite_eq_left J.property]
    change a J * idealSexticRow F hFp hFg J.val z ^ 3 =
      idealSexticRow F hFp hFg J.val z ^ 3 * a J
    exact mul_comm _ _
  have he := QuadraticInitialBound.ideal_initial_quadratic_sieve F hFp hFg
    (fun I hI => hF I hI |>.2.1) hchar ⌈N⌉₊ hnat hnorm aext M hM R hR
  have heR : (∑ z ∈ R, ‖∑ I ∈ F, aext I * idealSexticRow F hFp hFg I z ^ 3‖ ^ 2) =
      ∑ I : idealRange M, ‖∑ J : F, quadraticRow J.val (primaryGenerator I.val) * a J‖ ^ 2 := by
    dsimp only [R]
    rw [Finset.sum_image fun I hI J hJ heq => hgen hI hJ heq]
    simp_rw [hinner]
    exact Finset.sum_coe_sort _ _ |>.symm
  rw [heR, show (∑ I ∈ F, ‖aext I‖ ^ 2) = ∑ J : F, ‖a J‖ ^ 2 by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro J _
    simp only [aext, dite_eq_left J.property]
    rfl] at he
  exact he

end
open CompletedGauss

def idealQuotient (D I : Ideal O) : Ideal O := if h : D ∣ I then h.choose else 0

section
variable {D I : Ideal O} (h : D ∣ I)
include h

theorem idealQuotient_mul : D * idealQuotient D I = I := by
  rw [idealQuotient, dite_eq_left h]
  exact h.choose_spec.symm

theorem idealQuotient_dvd : idealQuotient D I ∣ I := by
  refine ⟨D, ?_⟩
  rw [mul_comm, idealQuotient_mul h]

end

theorem idealQuotient_injective_on (D : Ideal O) :
    Set.InjOn (idealQuotient D) {I | D ∣ I} := by
  intro I hI J hJ heq
  exact Eq.trans (idealQuotient_mul hI).symm <| Eq.trans (by rw [heq]) <| idealQuotient_mul hJ

theorem admissible_of_dvd {I J : Ideal O} (hI : Admissible I) (hJI : J ∣ I) : Admissible J := by
  have hJ := ne_zero_of_dvd_ne_zero hI.1 hJI
  refine ⟨hJ, hI.2.1.squarefree_of_dvd hJI, ?_⟩
  intro P hP
  exact hI.2.2 P <| Multiset.mem_of_le (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ hI.1 |>.mp hJI) hP

section
variable {D I : Ideal O}

theorem admissible_idealQuotient (hI : Admissible I) (hD : D ∣ I) :
    Admissible <| idealQuotient D I := admissible_of_dvd hI <| idealQuotient_dvd hD

theorem idealQuotient_norm_le (hD0 : D ≠ 0) (hD : D ∣ I)
    (N : ℝ) (hN : 𝒩 I ≤ N) :
    𝒩 (idealQuotient D I) ≤ N / 𝒩 D := by
  apply le_div_iff₀ (by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hD0 <| Ideal.absNorm_eq_zero_iff.mp h) |>.mpr
  calc
    _ = 𝒩 (D * idealQuotient D I) := by
      rw [map_mul, Nat.cast_mul, mul_comm]
    _ ≤ N := le_of_eq_of_le (by rw [idealQuotient_mul hD]) hN

end

variable {m n : Type*}

theorem quotient_family_squared_norm_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (D : Ideal O) (hD : D ≠ 0) (rows : m → Ideal O) (cols : n → Ideal O)
    (hr : Function.Injective rows) (hc : Function.Injective cols)
    (hdiv : ∀ j, D ∣ cols j) (M N : ℝ)
    (hrows : ∀ i, Admissible (rows i) ∧ 𝒩 (rows i) ≤ M)
    (hcols : ∀ j, Admissible (cols j) ∧ 𝒩 (cols j) ≤ N) :
    ‖FiniteSieveOperator.operator fun i j =>
      quadraticRow (idealQuotient D <| cols j) <| primaryGenerator <| rows i‖ ^ 2 ≤
      sieveNorm M (N / 𝒩 D) := by
  apply family_squared_norm_le rows (fun j => idealQuotient D <| cols j) hr
  · intro j k heq
    exact hc <| idealQuotient_injective_on D (hdiv j) (hdiv k) heq
  · exact hrows
  · intro j
    exact ⟨admissible_idealQuotient (hcols j).1 <| hdiv j,
      idealQuotient_norm_le hD (hdiv j) N (hcols j).2⟩

def quotientMatrix (D : Ideal O) (rows : m → Ideal O) (cols : n → Ideal O) :
    Matrix m n ℂ := fun i j => if D ∣ cols j then
      quadraticRow (idealQuotient D <| cols j) <| primaryGenerator <| rows i else 0

theorem quotientMatrix_squared_norm_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (D : Ideal O) (hD : D ≠ 0) (rows : m → Ideal O) (cols : n → Ideal O)
    (hr : Function.Injective rows) (hc : Function.Injective cols) (M N : ℝ)
    (hrows : ∀ i, Admissible (rows i) ∧ 𝒩 (rows i) ≤ M)
    (hcols : ∀ j, Admissible (cols j) ∧ 𝒩 (cols j) ≤ N) :
    ‖FiniteSieveOperator.operator <| quotientMatrix D rows cols‖ ^ 2 ≤
      sieveNorm M (N / 𝒩 D) := by
  let S := Finset.univ.filter (D ∣ cols ·)
  let A : Matrix m S ℂ := fun i j =>
    quadraticRow (idealQuotient D <| cols j.val) <| primaryGenerator <| rows i
  have hnorm : ‖FiniteSieveOperator.operator A‖ ^ 2 ≤
      sieveNorm M (N / 𝒩 D) := by
    apply quotient_family_squared_norm_le D hD rows (fun j : S => cols j.val) hr
      <| hc.comp Subtype.val_injective
    · intro j
      exact Finset.mem_filter.mp j.property |>.2
    · exact hrows
    · intro j
      exact hcols j.val
  apply FiniteSieveOperator.squared_norm_le_of_energy _ _ <| sieveNorm_nonneg _ _
  intro a
  have hinner (i : m) : (∑ j, quotientMatrix D rows cols i j * a j) =
      ∑ j : S, A i j * a j.val := by
    change (∑ j, (if D ∣ cols j then
      quadraticRow (idealQuotient D <| cols j) <| primaryGenerator <| rows i else 0) * a j) =
      ∑ j : S, quadraticRow (idealQuotient D <| cols j.val) (primaryGenerator <| rows i) * a j.val
    rw [Finset.sum_coe_sort S fun j =>
      quadraticRow (idealQuotient D <| cols j) (primaryGenerator <| rows i) * a j]
    simp only [S, Finset.sum_filter, ite_mul, zero_mul]
  simp_rw [hinner]
  have henergy := FiniteSieveOperator.energy_bound A fun j => a j.val
  apply henergy.trans
  exact le_trans (mul_le_mul_of_nonneg_right hnorm <| by positivity) (by
      apply mul_le_mul_of_nonneg_left _ <| sieveNorm_nonneg _ _
      rw [Finset.sum_coe_sort S (‖a ·‖ ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg (sq_nonneg ‖a ·‖))

end CanonicalQuadraticSieve

section

namespace FourierBridge

section
variable (k : ℕ) (C : ℝ)

def fourierSeminormBound : ℝ :=
  (2 : ℝ) ^ k * (k + 1) *
    (2 ^ (volume : Measure ℝ).integrablePower *
      ∫ t : ℝ, (1 + ‖t‖) ^ᵣ (-(volume : Measure ℝ).integrablePower)) * C

def fourierPointBound : ℝ :=
  2 ^ k * (fourierSeminormBound 0 C + fourierSeminormBound k C)

theorem fourierPointBound_nonneg (hC : 0 ≤ C) :
    0 ≤ fourierPointBound k C := by unfold fourierPointBound fourierSeminormBound; positivity

end

theorem uniform_fourier_pointwise (g : 𝒮ℂ) (k : ℕ) (S C : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hsource : ∀ i ≤ k,
      S * (SchwartzMap.seminorm ℝ 0 i g +
        SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i g) ≤ C)
    (t : ℝ) :
    S * (1 + ‖t‖) ^ k * ‖𝓕 g t‖ ≤ fourierPointBound k C := by
  have h0 :=
    uniform_fourier_seminorm_transfer g 0 S C hS hC
      fun i hi => hsource i <| hi.trans <| Nat.zero_le k
  have hk :=
    uniform_fourier_seminorm_transfer g k S C hS hC hsource
  have hpow : (1 + ‖t‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖t‖ ^ k) := by
    have h := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (norm_nonneg t) k
    simp only [one_pow] at h
    exact h.trans <| mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) <| Nat.sub_le k 1) <| by positivity
  have hn0 := SchwartzMap.norm_le_seminorm ℝ (𝓕 g) t
  have hnk := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 g) k t
  calc
    _ ≤ S * ((2 : ℝ) ^ k * (1 + ‖t‖ ^ k)) * ‖𝓕 g t‖ := by gcongr
    _ = (2 : ℝ) ^ k * (S * ‖𝓕 g t‖ + S * (‖t‖ ^ k * ‖𝓕 g t‖)) := by ring
    _ ≤ (2 : ℝ) ^ k * (S * SchwartzMap.seminorm ℝ 0 0 (𝓕 g) +
          S * SchwartzMap.seminorm ℝ k 0 (𝓕 g)) := by gcongr
  exact mul_le_mul_of_nonneg_left (add_le_add h0 hk) <| by positivity

end FourierBridge

namespace LocalLogFourier

theorem coupled_positive_log_separation_envelope
    {ι : Type*} [Fintype ι]
    (W : ι → ℝ → ℂ) (F : ℝ → ℂ) (a M : ι → ℝ)
    (hM : ∀ j, 0 ≤ M j)
    (hWwindow : ∀ j z, W j z ≠ 0 → |z| ≤ M j)
    (hFpos : ContDiffOn ℝ ∞ F <| Set.Ioi 0)
    (A J : ℕ) (CF : ℝ) (hCF : 0 ≤ CF)
    (hEuler : ∀ i ≤ J + (volume : Measure ℝ).integrablePower,
      ∀ x : ℝ, 0 < x →
        (1 + x) ^ A * ‖eulerDeriv F i x‖ ≤ CF) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ b : 𝒮ℂ,
        (∀ y : ι → ℝ,
          (∏ j : ι, W j (y j)) *
            F (R * Real.exp (∑ j : ι, a j * y j)) =
          ∫ t : ℝ,
            (∏ j : ι, W j (y j) *
              FourierBridge.logPhase t (a j * y j)) * b t) ∧
        Integrable (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) volume ∧
        (1 + R) ^ A *
          (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) ≤ C ∧
        (∀ t : ℝ, (1 + R) ^ A * (1 + ‖t‖) ^ J * ‖b t‖ ≤ C) := by
  classical
  let T := ∑ j : ι, |a j| * M j
  have hT : 0 ≤ T := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (abs_nonneg _) <| hM j
  let K := J + (volume : Measure ℝ).integrablePower
  let Lwin := T + 1
  let m := Real.exp <| -Lwin
  have hL : 0 ≤ Lwin := by dsimp [Lwin]; linarith
  have hm : 0 < m := Real.exp_pos _
  have hm1 : m ≤ 1 := by
    dsimp [m]
    simpa using (Real.exp_le_exp.mpr <| show -Lwin ≤ 0 by linarith)
  obtain ⟨V, CW, hVc, hVs, hVone, hCW, hVderiv, hwindow⟩ :=
    FourierBridge.exists_complex_smooth_cutoff_with_derivative_bounds T K hT
  let P := momentConstant K Lwin CW CF
  let B := (2 : ℝ) ^ J *
    (FourierBridge.coefficientMomentBound 0 P +
      FourierBridge.coefficientMomentBound J P)
  let Bpoint := FourierBridge.fourierPointBound J P
  let C := (B + Bpoint) / m ^ A
  have hP := momentConstant_nonneg K Lwin CW CF hL hCW hCF
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (by positivity)
      <| add_nonneg
        (FourierBridge.coefficientMomentBound_nonneg 0 P hP)
        <| FourierBridge.coefficientMomentBound_nonneg J P hP
  have hBpoint := FourierBridge.fourierPointBound_nonneg J P hP
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R hR
  let b := 𝓕 <| positiveLogProfile V F R hVc hVs hFpos hR
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro y
    have hactive :=
      FourierBridge.coupled_cutoff_active W V a y M hWwindow
        <| by simpa [T] using hVone
    exact coupled_positive_log_separation W F V R a y
      hVc hVs hFpos hR hactive
  · apply AnalyticBridge.schwartz_fourier_one_plus_integrable
  · have hwindow' : ∀ s,
        (∃ i ≤ K, ‖iteratedFDeriv ℝ i V s‖ ≠ 0) →
          m ≤ Real.exp s ∧ |s| ≤ Lwin := fun s hs => ⟨hwindow s hs |>.1, hwindow s hs |>.2.2⟩
    have hbound := positive_log_fourier_bound V F R m Lwin CW CF A J
      hVc hVs hFpos hR hm hm1 hL hCW hCF
      hVderiv
      hwindow'
      hEuler
    have hb : (1 + R) ^ A * (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) ≤ B / m ^ A := by
      simpa [B, P, b, K, Lwin, m] using hbound
    exact hb.trans <| div_le_div_of_nonneg_right (le_add_of_nonneg_right hBpoint) <| by positivity
  · intro t
    let g := positiveLogProfile V F R hVc hVs hFpos hR
    have hwindow' : ∀ s,
        (∃ i ≤ K, ‖iteratedFDeriv ℝ i V s‖ ≠ 0) →
          m ≤ Real.exp s ∧ |s| ≤ Lwin := fun s hs => ⟨hwindow s hs |>.1, hwindow s hs |>.2.2⟩
    have hsource (n : ℕ) (hn : n ≤ J) :
        m ^ A * (1 + R) ^ A *
          (SchwartzMap.seminorm ℝ 0 n g +
            SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower n g) ≤ P := by
      apply positive_log_source_pair V F R m Lwin CW CF P A K n
        hVc hVs hFpos hR hm hm1 hL hCW hCF
      · omega
      · exact hVderiv
      · exact hwindow'
      · exact hEuler
      · intro i hi
        apply momentConstant_dominates <;> assumption
    have hb : (1 + R) ^ A * (1 + ‖t‖) ^ J * ‖b t‖ ≤ Bpoint / m ^ A := by
      apply le_div_iff₀ (pow_pos hm A) |>.mpr
      simpa only [g, b, Bpoint, mul_assoc, mul_left_comm, mul_comm] using (FourierBridge.uniform_fourier_pointwise g J
        (m ^ A * (1 + R) ^ A) P (by positivity) hP hsource t)
    exact hb.trans <| div_le_div_of_nonneg_right (le_add_of_nonneg_left hB) <| by positivity

end LocalLogFourier

namespace EisensteinSchwartzPoisson

theorem paperRadialFourier_log_separation_envelope
    {ι : Type*} [Fintype ι]
    (W : 𝒮ℂ) (V : ι → ℝ → ℂ) (a M : ι → ℝ)
    (hM : ∀ j, 0 ≤ M j)
    (hVwindow : ∀ j z, V j z ≠ 0 → |z| ≤ M j)
    (A J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ b : 𝒮ℂ,
        (∀ y : ι → ℝ,
          (∏ j : ι, V j (y j)) *
            paperRadialFourier W (R * Real.exp (∑ j : ι, a j * y j)) =
          ∫ t : ℝ,
            (∏ j : ι, V j (y j) *
              FourierBridge.logPhase t (a j * y j)) * b t) ∧
        Integrable (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) volume ∧
        (1 + R) ^ A *
          (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) ≤ C ∧
        (∀ t : ℝ, (1 + R) ^ A * (1 + ‖t‖) ^ J * ‖b t‖ ≤ C) := by
  obtain ⟨CF, hCF, hEuler⟩ := paperRadialFourier_euler_bound W A
    <| J + (MeasureTheory.volume : MeasureTheory.Measure ℝ).integrablePower
  exact LocalLogFourier.coupled_positive_log_separation_envelope V (paperRadialFourier W)
    a M hM hVwindow (paperRadialFourier_contDiffOn W) A J CF hCF hEuler

end EisensteinSchwartzPoisson

end

namespace FirstPassCubeLabels
open FirstCauchyArithmetic (supportMobius supportRay supportIdealFamily supportIdealFamily_pos supportIdealFamily_good recoveredSupport)
open ConcretePrimeRowBridge (conjugateIdealRowSum)
open RayFourExpansion (RayCharacter crossCoeff)

variable {ι : Type*} [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0)
  [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

def rayIdealRow (F : Finset ι) (C : Finset ι → ℂ) (negative : Bool)
    (χ : RayCharacter) (D : Finset ι) (h : O) : ℂ :=
  let P := spans p
  conjugateIdealRowSum (supportIdealFamily P (F \ D))
    (supportIdealFamily_pos P (F \ D)) (supportIdealFamily_good P hg (F \ D))
    (fun I => (if negative then star <| supportRay p χ <| recoveredSupport P (F \ D) I
      else supportRay p χ <| recoveredSupport P (F \ D) I) *
        C (D ∪ recoveredSupport P (F \ D) I)) h

def cubeLogCoefficient (B : Finset ι)
    (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (negative : Bool)
    (C : Finset ι → ℂ) (V : ℝ → ℂ) (y : Finset ι → ℝ) (t : ℝ) (d : O) :
    Finset ι → ℂ :=
  if negative then cubeMinusCoefficient p hp hcop hg B v ε₁ ε₂ (logTwistMinus C V y t) d
  else cubePlusCoefficient p hp hcop hg B v ε₁ ε₂ (logTwistPlus C V y t) d

end FirstPassCubeLabels

end OAI
