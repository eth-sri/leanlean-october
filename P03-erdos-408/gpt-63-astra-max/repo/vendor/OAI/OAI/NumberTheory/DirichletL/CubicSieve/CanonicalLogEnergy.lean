module

public import OAI.NumberTheory.DirichletL.RowCompletion.SupportBounds
public import OAI.NumberTheory.DirichletL.CubicSieve.ReopeningSeparation

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology SchwartzMap Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CanonicalCubeSeparation
open JointLogSeparation

lemma cube_log_bin (B n : ℝ) (hB : 0 < B) (hn : B ≤ n)
    (hn' : n ≤ Real.exp 1 * B) : Real.log (n/B) ∈ Set.Icc (0:ℝ) 1 := by
  have hn0 := lt_of_lt_of_le hB hn
  constructor
  · exact Real.log_nonneg <| le_div_iff₀ hB |>.mpr <| by simpa using hn
  · have := Real.log_le_log (div_pos hn0 hB) <| div_le_iff₀ hB |>.mpr hn'
    simpa using this

lemma cube_log_argument (B ell n q : ℝ) (hB : 0 < B) (hell : 0 < ell)
    (hn : 0 < n) (hq : 0 < q) :
    Real.exp (Real.log (q/ell) + 3*Real.log (n/B)) = q*n^3/(B^3*ell) := by
  rw [Real.exp_add, Real.exp_log <| div_pos hq hell]
  have he : Real.exp (3*Real.log (n/B)) = (n/B)^3 := by
    rw [show (3:ℝ)*Real.log (n/B) =
      Real.log (n/B)+Real.log (n/B)+Real.log (n/B) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log <| div_pos hn hB]
    ring
  rw [he]
  field_simp

section
variable (B ell n : ℝ) (hB : 0 < B) (hell : 0 < ell) (hn : 0 < n)
include hB hell hn

lemma cube_half_normalization :
    (Real.sqrt <| B^3*ell)⁻¹ * Real.sqrt n =
      (B*Real.sqrt ell)⁻¹ * Real.exp (Real.log (n/B)/2) := by
  have hb0 := Real.sqrt_pos.mpr hB |>.ne'
  have he0 := Real.sqrt_pos.mpr hell |>.ne'
  have hs : Real.sqrt (B^3*ell) = B*Real.sqrt B*Real.sqrt ell := by
    rw [show B^3*ell=B^2*(B*ell) by ring,
      Real.sqrt_mul <| sq_nonneg B, Real.sqrt_sq hB.le, Real.sqrt_mul hB.le]
    ring
  rw [hs, show Real.exp (Real.log (n/B)/2) = Real.sqrt n/Real.sqrt B by
    rw [← sqrt_exp_half, Real.exp_log <| div_pos hn hB, Real.sqrt_div hn.le]]
  field_simp

lemma cube_half_normalization_complex :
    (Real.sqrt <| B^3*ell : ℂ)⁻¹ * (Real.sqrt n : ℂ) =
      ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * (Real.exp <| Real.log (n/B)/2 : ℂ) := by
  exact_mod_cast cube_half_normalization B ell n hB hell hn

end

theorem reopening_norm_separation (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (V : 𝒮ℂ) (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (B ell X n q : ℝ) (hB : 0 < B) (hell : 0 < ell) (hX : X = B^3*ell)
    (hn : B ≤ n) (hn' : n ≤ Real.exp 1*B) (hq : 0 < q) :
    (Real.sqrt X : ℂ)⁻¹ * (Real.sqrt n : ℂ) * W (q*n^3/X) =
      ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, reopeningCoefficient W a b ha hs hW ξ *
          cubeFrequencyFactor (Real.log <| n/B) ξ * frequencyTwist V ξ (Real.log <| q/ell) := by
  have hn0 := lt_of_lt_of_le hB hn
  have hsep := reopening_separation_with_window W a b ha hs hW V hV
    (Real.log <| n/B) (Real.log <| q/ell) <| cube_log_bin B n hB hn hn'
  rw [cube_log_argument B ell n q hB hell hn0 hq] at hsep
  rw [hX, cube_half_normalization_complex B ell n hB hell hn0, mul_assoc, hsep]

section
variable (X n : ℝ) (hX : 0 < X) (hn : 0 < n)
include hX hn

lemma completed_cube_half_weight :
    n⁻¹ * (Real.sqrt <| X/n^3)⁻¹ = (Real.sqrt X)⁻¹ * Real.sqrt n := by
  rw [Real.sqrt_div hX.le, show Real.sqrt (n^3) = n*Real.sqrt n by
    rw [show n^3=n^2*n by ring, Real.sqrt_mul <| sq_nonneg n, Real.sqrt_sq hn.le], inv_div]
  field_simp

lemma completed_cube_half_weight_complex :
    (n : ℂ)⁻¹ * (Real.sqrt <| X/n^3 : ℂ)⁻¹ =
      (Real.sqrt X : ℂ)⁻¹ * (Real.sqrt n : ℂ) := by
  exact_mod_cast completed_cube_half_weight X n hX hn

end

theorem completed_cube_norm_separation (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (V : 𝒮ℂ) (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (B ell X n q : ℝ) (hB : 0 < B) (hell : 0 < ell) (hX : X = B^3*ell)
    (hn : B ≤ n) (hn' : n ≤ Real.exp 1*B) (hq : 0 < q) :
    (n : ℂ)⁻¹ * (Real.sqrt <| X/n^3 : ℂ)⁻¹ * W (q/(X/n^3)) =
      ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, reopeningCoefficient W a b ha hs hW ξ *
          cubeFrequencyFactor (Real.log <| n/B) ξ * frequencyTwist V ξ (Real.log <| q/ell) := by
  rw [completed_cube_half_weight_complex X n (hX ▸ mul_pos (pow_pos hB _) hell) <| lt_of_lt_of_le hB hn, div_div_eq_mul_div]
  apply reopening_norm_separation <;> assumption

section
variable {κ : Type*} (β : κ → ℂ) (n : κ → ℝ)

def separatedCubeCoefficient
    (B ξ : ℝ) (v : κ) : ℂ := β v * cubeFrequencyFactor (Real.log <| n v/B) ξ

lemma separatedCubeCoefficient_bound
    (B ξ Γ : ℝ) (hB : 0 < B) (hΓ : 0 ≤ Γ) (v : κ)
    (hn : B ≤ n v) (hn' : n v ≤ Real.exp 1*B) (hβ : ‖β v‖ ≤ Γ) :
    ‖separatedCubeCoefficient β n B ξ v‖ ≤ Γ*Real.exp (1/2) := by
  unfold separatedCubeCoefficient
  rw [norm_mul]
  exact mul_le_mul hβ (cubeFrequencyFactor_bound _ ξ (cube_log_bin B _ hB hn hn').2)
    (norm_nonneg _) hΓ

end

theorem reopening_finite_sum_integrable {κ τ : Type*}
    (Q : Finset κ) (S : Finset τ) (β : κ → ℂ) (A : κ → τ → ℂ)
    (n : κ → ℝ) (q : τ → ℝ) (B ell : ℝ) (b V : 𝒮ℂ) :
    Integrable fun ξ : ℝ => b ξ * ∑v∈Q,∑j∈S,
      separatedCubeCoefficient β n B ξ v * A v j * frequencyTwist V ξ (Real.log <| q j/ell) := by
  have hi : Integrable fun ξ : ℝ => ∑v∈Q,∑j∈S,
      β v*A v j*(b ξ*cubeFrequencyFactor (Real.log <| n v/B) ξ*
        frequencyTwist V ξ (Real.log <| q j/ell)) := by
    apply integrable_finsetSum
    intro v hv
    apply integrable_finsetSum
    intro j hj
    exact reopening_integrable b V _ _ |>.const_mul _
  convert hi using 1
  funext ξ
  simp only [Finset.mul_sum, separatedCubeCoefficient]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem reopening_finite_sum {κ τ : Type*}
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (V : 𝒮ℂ) (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (Q : Finset κ) (S : Finset τ) (β : κ → ℂ) (A : κ → τ → ℂ)
    (n : κ → ℝ) (q : τ → ℝ) (B ell X : ℝ)
    (hB : 0 < B) (hell : 0 < ell) (hX : X = B^3*ell)
    (hn : ∀v∈Q,B ≤ n v) (hn' : ∀v∈Q,n v ≤ Real.exp 1*B)
    (hq : ∀j∈S,0 < q j) :
    (∑v∈Q,∑j∈S, β v*A v j*
      ((n v : ℂ)⁻¹ * (Real.sqrt <| X/n v^3 : ℂ)⁻¹ * W (q j/(X/n v^3)))) =
    ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, reopeningCoefficient W a b ha hs hW ξ * ∑v∈Q,∑j∈S,
        separatedCubeCoefficient β n B ξ v * A v j *
          frequencyTwist V ξ (Real.log <| q j/ell) := by
  let G := fun ξ v j => β v*A v j*
    (reopeningCoefficient W a b ha hs hW ξ * cubeFrequencyFactor (Real.log <| n v/B) ξ *
      frequencyTwist V ξ (Real.log <| q j/ell))
  have hi (v : κ) (j : τ) : Integrable (G · v j) :=
    reopening_integrable _ V _ _ |>.const_mul _
  have hterm (v : κ) (hv : v∈Q) (j : τ) (hj : j∈S) :
      β v*A v j*((n v : ℂ)⁻¹ * (Real.sqrt <| X/n v^3 : ℂ)⁻¹ * W (q j/(X/n v^3))) =
        ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ,G ξ v j := by
    rw [completed_cube_norm_separation W a b ha hs hW V hV B ell X (n v) (q j)
      hB hell hX (hn v hv) (hn' v hv) <| hq j hj,
      show (∫ ξ : ℝ,G ξ v j) = β v*A v j*∫ ξ : ℝ,
        reopeningCoefficient W a b ha hs hW ξ * cubeFrequencyFactor (Real.log <| n v/B) ξ *
          frequencyTwist V ξ (Real.log <| q j/ell) from integral_const_mul _ _]
    ring
  calc
    _ = ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∑v∈Q,∑j∈S,∫ ξ : ℝ,G ξ v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl <| hterm v hv
    _ = ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ,∑v∈Q,∑j∈S,G ξ v j := by
      congr 1
      rw [integral_finsetSum _ fun v hv => integrable_finsetSum _ fun j hj => hi v j]
      apply Finset.sum_congr rfl
      intro v hv
      exact integral_finsetSum _ (fun j hj => hi v j) |>.symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      simp only [Finset.mul_sum, separatedCubeCoefficient]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro j hj
      ring

end CanonicalCubeSeparation

namespace CanonicalRowCompletion

section
open CompletedGauss hiding O
open ConcretePrimeRowBridge hiding O

section
variable (Ψ : ActualEisensteinCubic.O →* ℂ) (m f z : ActualEisensteinCubic.O)
  {P B : EisIdeal} (hP : Prime P) (hPB : P∣B) (hm : m∈P)
include hP hPB hm

theorem rowTwist_primary_zero_of_mask :
    rowTwist Ψ m f z (primaryGenerator B) = 0 := by
  have hx : m^6*f^4*z∈P := by
    have hm6 : m^6∈P := by
      rw [show m^6=m^5*m by ring]
      exact P.mul_mem_left (m^5) hm
    exact P.mul_mem_right z <| P.mul_mem_right (f^4) hm6
  by_cases hg : primaryGenerator B=0
  · rw [hg]
    change Ψ 0 * idealRowHom _ ⟮(0:ActualEisensteinCubic.O)⟯ = 0
    rw [Ideal.span_singleton_zero]
    change Ψ 0 * idealRowHom _ (0:EisIdeal) = 0
    rw [map_zero <| idealRowHom _,mul_zero]
  · change Ψ (primaryGenerator B) * idealRowHom _ ⟮primaryGenerator B⟯ = 0
    rw [primaryGenerator_spec B hg |>.1,idealRowHom_zero_of_dvd _ hP hPB hx,mul_zero]

theorem cubeWeight_zero_of_prime_mask :
    cubeWeight (rowTwist Ψ m f z) B = 0 :=
  cubeWeight_zero_of_mask _ B <| rowTwist_primary_zero_of_mask Ψ m f z hP hPB hm

end

theorem summand_cube_support (S : EisIdeals) (D : ℕ)
    (hSp : ∀P∈S,Prime P) (Ψ : ActualEisensteinCubic.O →* ℂ) (m f z : ActualEisensteinCubic.O) (hm : ∀P∈S,m∈P)
    (W : ℝ → ℂ) (b X : ℝ) (hX : 0<X)
    (hW : ∀t,W t≠0 → t≤b) (hD : b*X ≤ D)
    (I B : EisIdeal) (hn : summand (rowTwist Ψ m f z) W X I B≠0) :
    B∈outsideIdealsUpTo S D := by
  have hI : I≠0 := fun h=>hn <| by rw [h,summand_zero_left]
  have hB : B≠0 := fun h=>hn <| by rw [h,summand_zero_right]
  have hsize := div_le_iff₀ hX |>.mp <| hW _ fun h=>hn <| summand_zero_window _ W X I B h
  have hb := triple_scale_bounds 𝒩 I 𝒩 B 1
    (norm_at_least_one I hI) (norm_at_least_one B hB) (by norm_num) |>.2.1
  simp only [one_pow,mul_one] at hb
  apply mem_outsideIdealsUpTo.mpr
  refine ⟨?_,?_,?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr fun h=>hB <| Ideal.absNorm_eq_zero_iff.mp h
  · exact_mod_cast hb.trans hsize |>.trans hD
  · intro P hP hPB
    exact hn <| by simp only [summand,cubeWeight_zero_of_prime_mask Ψ m f z (hSp P hP) hPB <| hm P hP,mul_zero,zero_mul]

end
open CompletedGauss hiding O

section
variable (Ψ : ActualEisensteinCubic.O →* ℂ)

theorem cubeWeight_norm_le (hΨ : ∀z,‖Ψ z‖≤1) (B : EisIdeal) :
    ‖cubeWeight Ψ B‖ ≤ 1/𝒩 B := by
  have hang : ‖FiniteGaussPhase.angularFactor <| primaryGenerator B‖ ≤ 1 := by
    by_cases hz : primaryGenerator B=0
    · simp [hz,FiniteGaussPhase.angularFactor]
    · exact FiniteGaussPhase.norm_angularFactor _ hz |>.le
  change ‖star (FiniteGaussPhase.angularFactor <| primaryGenerator B)^3*
    Ψ (primaryGenerator B)^3/(Ideal.absNorm B:ℂ)‖ ≤ _
  rw [norm_div,norm_mul,norm_pow,norm_pow,norm_star,Complex.norm_natCast]
  bound

def cubePhase (B : EisIdeal) : ℂ :=
  (Ideal.absNorm B:ℂ)*cubeWeight Ψ B

theorem cubePhase_norm_le (hΨ : ∀z,‖Ψ z‖≤1) (B : EisIdeal) :
    ‖cubePhase Ψ B‖ ≤ 1 := by
  by_cases hB : B=0
  · simp [hB,cubePhase]
  have hN := lt_of_lt_of_le zero_lt_one <| norm_at_least_one B hB
  rw [cubePhase,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ 𝒩 B*(1/𝒩 B) :=
      mul_le_mul_of_nonneg_left (cubeWeight_norm_le Ψ hΨ B) hN.le
    _ = 1 := by field_simp

end

def reopenedCubeCoefficient (H₀ : ℝ) (Ψ : ActualEisensteinCubic.O →* ℂ) (B : EisIdeal) : ℂ :=
  largeCubeCoefficient H₀ B * cubePhase Ψ B

theorem reopenedCubeCoefficient_small_power (ε : ℝ) (hε : 0<ε) :
    ∃C:ℝ,0<C ∧ ∀(H₀:ℝ) (Ψ:ActualEisensteinCubic.O →* ℂ), (∀z,‖Ψ z‖≤1) →
      ∀B:EisIdeal,B≠0 → ‖reopenedCubeCoefficient H₀ Ψ B‖ ≤ C*𝒩 B^ε := by
  obtain ⟨C,hC,hbound⟩ := largeCubeCoefficient_small_power ε hε
  refine ⟨C,hC,?_⟩
  intro H₀ Ψ hΨ B hB
  rw [reopenedCubeCoefficient,norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (cubePhase_norm_le Ψ hΨ B) <| norm_nonneg _) <| by simpa using hbound H₀ B hB

end CanonicalRowCompletion
open Finset

namespace CanonicalRowCompletion

section

section
open SecondPassArithmetic hiding O
open FirstPassCubeLabels hiding O
variable {ι : Type*} [DecidableEq ι]
  (p : ι → ActualEisensteinCubic.O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

theorem fixedChildRow_coefficient_expansion
    (pool : Finset ι) (Ψ : ActualEisensteinCubic.O →* ℂ) (m f z : ActualEisensteinCubic.O) (H : Finset ι → ℂ) :
    fixedChildRow p hp hcop hg pool Ψ m H f z =
      ∑ T ∈ pool.powerset,
        canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _ => 1) T *
          finiteSquarefreeRow (spans p) hg T z * H T := by
  unfold fixedChildRow
  apply Finset.sum_congr rfl
  intro T hT
  simp only [secondChildColumn, canonicalSourceCoefficient]
  ring

end
open CompletedGauss hiding O
open ConcretePrimeRowBridge hiding O
open CanonicalQuadraticSieve hiding O
open SecondPassArithmetic hiding O
open FirstPassCubeLabels hiding O

theorem cube_coefficient_restore (H₀ : ℝ) (Ψ : ActualEisensteinCubic.O →* ℂ) (I : EisIdeal)
    (hI : I ≠ 0) :
    reopenedCubeCoefficient H₀ Ψ I * (Ideal.absNorm I : ℂ)⁻¹ =
      largeCubeCoefficient H₀ I * cubeWeight Ψ I := by
  have hN : (Ideal.absNorm I : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt <| lt_of_lt_of_le zero_lt_one <| norm_at_least_one I hI)
  unfold reopenedCubeCoefficient cubePhase
  field_simp

theorem cubeIdeal_row (F : EisIdeals) (hF : ∀ I ∈ F, Admissible I)
    (v : primePool F →₀ ℕ) (z : ActualEisensteinCubic.O) :
    letI : ∀ i : primePool F, ⟮poolPrimary F i⟯.IsMaximal :=
      fun i => by rw [poolPrimary_span F hF i]; infer_instance
    idealRowHom z (cubeIdeal F v) =
      multiplicityRow (⟮poolPrimary F ·⟯) (poolPrimary_good F hF)
        Finset.univ v z := by
  let : ∀ i : primePool F, ⟮poolPrimary F i⟯.IsMaximal :=
    fun i => by rw [poolPrimary_span F hF i]; infer_instance
  rw [show cubeIdeal F v = ∏ i : primePool F, ⟮poolPrimary F i⟯ ^ v i by
    unfold cubeIdeal
    exact Finset.prod_congr rfl fun i _ => by rw [poolPrimary_span F hF i], idealRowHom_prime_powers]

end

section
open CompletedGauss hiding O
open ConcretePrimeRowBridge hiding O
open CanonicalQuadraticSieve hiding O
open SecondPassArithmetic hiding O
open FirstPassCubeLabels hiding O

variable (S : EisIdeals) (D : ℕ) (b X : ℝ)

def activeCubeExponents :
    Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ) :=
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  (outsideIdealsUpTo S D |>.image <| cubeIndex F).filter
    (fun v => 𝒩 (cubeIdeal F v)^3 ≤ b*X)

theorem activeCubeExponents_norm_bound
    (v : primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ)
    (hv : v ∈ activeCubeExponents S D b X) :
    𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ≤ max 1 (b*X) := by
  have hcube := Finset.mem_filter.mp hv |>.2
  have hN := norm_at_least_one _ <| cubeIdeal_ne_zero (InitialMeanSquare.outsideSquarefreeIdeals S D) v
  let n := 𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)
  have hnn : n ≤ n^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ n^2+n by positivity)]
  bound

end
open CompletedGauss hiding O
open ConcretePrimeRowBridge hiding O
open CanonicalQuadraticSieve hiding O
open SecondPassArithmetic hiding O

def cubeLogIndex (S : EisIdeals) (D : ℕ)
    (v : primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ) : ℕ :=
  normLogBin 𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)

def cubeLogRange (b X : ℝ) : Finset ℕ :=
  Finset.range <| normLogBin (max 1 <| b*X) + 1

section
variable (S : EisIdeals) (D : ℕ) (b X : ℝ)

def activeCubeLogBin (j : ℕ) :
    Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ) :=
  activeCubeExponents S D b X |>.filter fun v => cubeLogIndex S D v = j

theorem activeCubeLogIndex_mem
    (v : primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ)
    (hv : v ∈ activeCubeExponents S D b X) : cubeLogIndex S D v ∈ cubeLogRange b X := by
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  exact normLogBin_mono
    (lt_of_lt_of_le zero_lt_one <| norm_at_least_one _ <| cubeIdeal_ne_zero _ v)
    <| activeCubeExponents_norm_bound S D b X v hv

theorem activeCubeLogBin_norms (j : ℕ)
    (v : primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ)
    (hv : v ∈ activeCubeLogBin S D b X j) :
    normLogScale j ≤ 𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ∧
    𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ≤ Real.exp 1*normLogScale j := by
  rw [← Finset.mem_filter.mp hv |>.2]
  have hh := normLogBin_scale_bounds
    𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)
    <| norm_at_least_one _ <| cubeIdeal_ne_zero _ v
  exact ⟨hh.1,by simpa only [mul_comm,cubeLogIndex] using hh.2⟩

end

theorem cubeLogRange_card (b X : ℝ) :
    (cubeLogRange b X).card = normLogBin (max 1 <| b*X) + 1 := Finset.card_range _

theorem sum_activeCubeLogBins {M : Type*} [AddCommMonoid M]
    (S : EisIdeals) (D : ℕ) (b X : ℝ)
    (a : (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ) → M) :
    (∑ v ∈ activeCubeExponents S D b X, a v) =
      ∑ j ∈ cubeLogRange b X, ∑ v ∈ activeCubeLogBin S D b X j, a v := by
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (activeCubeLogIndex_mem S D b X) a

end CanonicalRowCompletion

namespace SecondPassArithmetic
open FirstPassCubeLabels

theorem nonzeroRowMajorantSum_exact_disk (P : ActualEisensteinCubic.O → ℂ) (K : ℝ) (hK : 0<K) :
    nonzeroRowMajorantSum P K=
      ∑z∈firstFrequencyDisk (2*K) |>.erase 0,
        rowMajorant (‖eisEmbedding z‖^2/K)*(‖P z‖^2:ℝ) := by
  unfold nonzeroRowMajorantSum
  have hz (z : ActualEisensteinCubic.O) (hz : z∉(firstFrequencyDisk <| 2*K).erase 0) :
      (if z=0 then 0 else rowMajorant (‖eisEmbedding z‖^2/K)*(‖P z‖^2:ℝ))=0 := by
    by_cases hzero : z=0
    · simp [hzero]
    have hn : z∉firstFrequencyDisk (2*K) := fun hm => hz <| Finset.mem_erase.mpr ⟨hzero,hm⟩
    rw [ite_eq_right hzero,rowMajorant_zero _ <| lt_div_iff₀ hK |>.mpr <| outside_firstFrequencyDisk (2*K) z hn,zero_mul]
  rw [tsum_eq_sum hz]
  apply Finset.sum_congr rfl
  intro z hz
  rw [ite_eq_right (Finset.mem_erase.mp hz).1]

end SecondPassArithmetic

end OAI
