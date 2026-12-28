module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.MiddleWindows

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped SchwartzMap Classical

namespace CanonicalQuadraticSieve

open EisensteinSchwartzPoisson

theorem norm_double_sum_real_factor_fun {n p } [Fintype n] [Fintype p]
    (u z : n → p → ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ‖∑ j, ∑ k, u j k * ((c : ℂ) * z j k)‖ = c * ‖∑ j, ∑ k, u j k * z j k‖ := by
  rw [show ∑ j, ∑ k, u j k * (c * z j k) = c * ∑ j, ∑ k, u j k * z j k by
      simp only [Finset.mul_sum]
      grind, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

section
variable (W : 𝓢(ℝ, ℂ))

def dualPrincipalKernel (rows : m → Ideal O)
    (left : n → Ideal O) (right : p → Ideal O) (M F) (h : O)
    (d : Ideal O) (i) (j) (k)  :=
  (Real.sqrt (M / F / Ideal.absNorm (rows i)) / Ideal.absNorm d : ℝ) *
    paperRadialFourier W (Real.sqrt (F * Ideal.absNorm (left j) * Ideal.absNorm (right k) /
      (M * Ideal.absNorm (rows i))) * ‖eisEmbedding h‖ ^ 2 / Ideal.absNorm d)

section
variable (K : Finset (Ideal O)) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ) (M F : ℝ) (P : Ideal O → m → Prop) (h : O)

def dualProductDivisorMiddleAt : ℝ := by
  classical
  exact ∑ i, ∑ d ∈ K, if P d i then
    ‖∑ j, ∑ k, if d ∣ left j * right k then
      originalTerm rows left right a b 1 1 i j k * dualPrincipalKernel W rows left right M F h d i j k else 0‖ else 0

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem dualProductDivisorMiddleAt_nonneg :
    0 ≤ dualProductDivisorMiddleAt W K rows left right a b M F P h := by
  classical
  unfold dualProductDivisorMiddleAt
  positivity

end

end

theorem HasSieveExponent.dual_product_divisor_middle {α } (hexp : HasSieveExponent α)
    (deltaLoss) (hδ : 0 < deltaLoss) (ε) (hε : 0 < ε)
    (K : Finset (Ideal O)) (B N M F U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hF : 0 < F) (hU : 0 ≤ U)
    (rows : m → Ideal O) (left) (right)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ B / 2 ≤ Ideal.absNorm (rows i) ∧ Ideal.absNorm (rows i) ≤ B)
    (a₀) (b₀) (a : O → n → ℂ) (b : O → p → ℂ)
    (ha : ∀ h j, ‖a h j‖ ≤ ‖a₀ j‖) (hb : ∀ h k, ‖b h k‖ ≤ ‖b₀ k‖)
    (W : 𝓢(ℝ, ℂ)) (P)
    (hleft : ∀ j, Admissible (left j) ∧ N / 2 ≤ Ideal.absNorm (left j) ∧ Ideal.absNorm (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ N / 2 ≤ Ideal.absNorm (right k) ∧ Ideal.absNorm (right k) ≤ N)
    (hP : ∀ d ∈ K, ∀ i, P d i →
      Ideal.absNorm d ≤ U * (N * Real.sqrt (F / (M * Ideal.absNorm (rows i))))) :
    Summable (fun h : {h : O // h ≠ 0} =>
      dualProductDivisorMiddleAt W K rows left right (a h.val) (b h.val) M F P h.val) ∧
    ∑' h : {h : O // h ≠ 0},
      dualProductDivisorMiddleAt W K rows left right (a h.val) (b h.val) M F P h.val ≤
      ((columnDyadicLength N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * nonzeroLatticeEnvelopeConstant * dualMiddleDecayConstant W *
          divisorEnergyFactor ε hε N a₀ b₀ * (divisorExponentConstant hexp deltaLoss hδ * (B * N) ^ deltaLoss) *
            (M / F + 2 * U * Real.sqrt (M / F) * B ^ (α - 1 / 2))) := by
  let S := columnDivisorPool left
  let T := columnDivisorPool right
  have hl0 : ∀ j, left j ≠ 0 := fun j => (hleft j).1.1
  have hr0 : ∀ k, right k ≠ 0 := fun k => (hright k).1.1
  have hs := hexp.dual_middle_pool deltaLoss hδ ε hε S T B N M F U hB hN hM hF hU
    (columnDivisorPool_norm_bounds left hl0 N (fun j => (hleft j).2.2))
    (columnDivisorPool_norm_bounds right hr0 N (fun k => (hright k).2.2))
    rows left right hr hl hri hrows a₀ b₀ a b ha hb W (fun d i => d ∈ K ∧ P d i) hleft hright
    (fun D E i hp => hP _ hp.1 i hp.2)
  have hdom (h : {h : O // h ≠ 0}) := show dualProductDivisorMiddleAt W K rows left right (a h.val) (b h.val) M F P h.val ≤ dualMiddleWindowAt W S T rows left right (a h.val) (b h.val) M F (fun d i => d ∈ K ∧ P d i) h.val by
      classical
      have hp (i : m) := originalColumnSum_divisor_rectangles K S T rows left right (a h.val) (b h.val) i
        hl0 hr0 (mem_columnDivisorPool_of_dvd left hl0) (mem_columnDivisorPool_of_dvd right hr0) P (fun d i j k => dualPrincipalKernel W rows left right M F h.val d i j k)
      apply (Finset.sum_le_sum (fun i _ => hp i)).trans_eq
      rw [dualMiddleWindowAt_eq_finset, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D hD
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro E hE
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hd : D * E ∈ K
      · by_cases hpi : P (D * E) i
        · simp only [hd, hpi, and_self, ite_true]
          unfold dualPrincipalKernel
          simp only [map_mul, Nat.cast_mul]
          exact norm_double_sum_real_factor_fun _ _ _ (by positivity)
        · simp only [hd, hpi, and_false, ite_false, ite_true]
      · simp only [hd, false_and, ite_false]
  have ht := Summable.of_nonneg_of_le
    (fun h : {h : O // h ≠ 0} => dualProductDivisorMiddleAt_nonneg W K rows left right
      _ _ M F P h.val) hdom hs.1
  exact ⟨ht, (ht.tsum_le_tsum hdom hs.1).trans hs.2⟩

end CanonicalQuadraticSieve

namespace DescentFiberCost

open ActualEisensteinCoordinates

theorem finite_element_count_real (S : Finset O) (K) (hK : 1 ≤ K)
    (hS : ∀ z ∈ S, ‖eisEmbedding z‖^2 ≤ K) : (S.card : ℝ) ≤ 128*K := by
  have hcard := actual_eisenstein_count S ⌊K⌋₊ (by
      intro z hz
      have hn := Nat.le_floor (show (qNat z : ℝ) ≤ K by
          rw [qNat_eq_absNorm_span, ← eisEmbedding_norm_sq_eq_absNorm_span]
          grind)
      have he : qNat z = q (coords z) := Int.toNat_of_nonneg (qO_nonneg z)
      omega)
  have hr : S.card ≤ 64*((⌊K⌋₊ : ℝ)+1) := by exact_mod_cast hcard
  have hf : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
  linarith

end DescentFiberCost

namespace CubicEisenstein

lemma axisSlice_update (f) (p : SpatialCoordinates) (j) (t) :
    axisSlice f (Function.update p j t) j = axisSlice f p j := by
  funext z
  simp only [axisSlice,Function.update_idem]
