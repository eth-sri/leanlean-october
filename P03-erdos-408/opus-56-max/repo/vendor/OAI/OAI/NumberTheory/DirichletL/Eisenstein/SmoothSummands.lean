module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.SpatialDerivatives
public import OAI.NumberTheory.DirichletL.CubicSieve.FirstCoreCutoff

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField Set

open scoped Topology Classical

namespace CubicEisenstein

section
variable (s : ℂ) (p : SpatialCoordinates)

def smoothEisenstein  := ∑'r, smoothSummand s r p

lemma smoothEisenstein_eq_actual (hv : 0<p 2) :
    smoothEisenstein s p = upperEisenstein (p 0 + p 1 *Complex.I) (p 2) hv s := by
  exact tsum_congr (fun r => smoothSummand_eq_actual s r p hv)

end

theorem eisenstein_axis_termwise (s) (hs : 2<s.re)
    (p) (hv : 0<p 2) (j) :
    Summable (fun r => deriv (axisSlice (smoothSummand s r) p j) (p j)) ∧
    Summable (fun r => deriv (deriv (axisSlice (smoothSummand s r) p j)) (p j)) ∧
    HasDerivAt (axisSlice (smoothEisenstein s) p j)
      (∑'r,deriv (axisSlice (smoothSummand s r) p j) (p j)) (p j) ∧
    HasDerivAt (deriv (axisSlice (smoothEisenstein s) p j))
      (∑'r,deriv (deriv (axisSlice (smoothSummand s r) p j)) (p j)) (p j) := by
  obtain ⟨ε,hε,M₀,M₁,M₂,hM₀,hM₁,hM₂,hbound⟩ := show ∃ ε : ℝ, 0<ε ∧ ∃ M₀ M₁ M₂ : CuspCosets → ℝ, Summable M₀ ∧ Summable M₁ ∧ Summable M₂ ∧ ∀ t ∈ Metric.ball (p j) ε, 0 < (Function.update p j t) 2 ∧ ∀ r : CuspCosets, ‖axisSlice (smoothSummand s r) p j t‖≤M₀ r ∧ ‖deriv (axisSlice (smoothSummand s r) p j) t‖≤M₁ r ∧ ‖deriv (deriv (axisSlice (smoothSummand s r) p j)) t‖≤M₂ r by
      let deltaLoss : ℝ := p 2/2
      have hδ : 0<deltaLoss := by positivity
      let path := fun t => clampedCoordinates deltaLoss hδ (Function.update p j t)
      let C := rowBound (coordinateSection (path (p j)))+1
      obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp ((show ∀ᶠ t in 𝓝 (p j), deltaLoss < (Function.update p j t) 2 by
          apply ((continuous_apply 2).comp (continuous_axis_update p j)).continuousAt.eventually_const_lt
          grind).and (show ∀ᶠ t in 𝓝 (p j), rowBound (coordinateSection (path t))<C from (continuous_coordinate_rowBound.comp ((continuous_clampedCoordinates deltaLoss hδ).comp (continuous_axis_update p j))).continuousAt.eventually_lt_const (by grind)))
      obtain ⟨M,hM,hMnonneg,hbound⟩ := coordinate_summable_majorant C s.re s.re (by linarith [rowBound_pos (coordinateSection (path (p j)))]) hs hs
      let c₁ := ‖s‖*(1/deltaLoss)
      let c₂ := ‖s‖^2*(1/deltaLoss)^2 + ‖s‖*(7/deltaLoss^2)
      refine ⟨ε,hε,M,fun r => M r*c₁,fun r => M r*c₂,hM,hM.mul_right _,hM.mul_right _,?_⟩
      intro t ht
      obtain ⟨hht,hbt⟩ := hball t ht
      have hpos := lt_trans hδ hht
      refine ⟨hpos,fun r => ?_⟩
      have hm : ‖smoothSummand s r (Function.update p j t)‖≤M r := by
        rw [smoothSummand_eq_clamped s r _ deltaLoss hδ hht.le]
        exact hbound (path t,s) hbt.le le_rfl le_rfl r
      have hfrac₂ : 7 / (Function.update p j t) 2 ^2 ≤ 7/deltaLoss^2 := by
        gcongr
      have hd₁ := norm_smooth_axis_deriv s r _ hpos j
      have hd₂ := norm_smooth_axis_deriv2 s r _ hpos j
      rw [smoothSummand_axis_update,Function.update_self] at hd₁ hd₂
      refine ⟨hm,hd₁.trans ?_,hd₂.trans ?_⟩
      · apply mul_le_mul hm _ (by positivity) (hMnonneg r)
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hδ hht.le) (norm_nonneg s)
      · apply mul_le_mul hm _ (by positivity) (hMnonneg r)
        dsimp [c₂]
        gcongr
  have hx : p j ∈ Metric.ball (p j) ε := Metric.mem_ball_self hε
  have hs₀ := Summable.of_norm_bounded hM₀ (fun r => ((hbound _ hx).2 r).1)
  have hd₁ (r : CuspCosets) (t : ℝ) (ht : t∈Metric.ball (p j) ε) :
      DifferentiableAt ℝ (axisSlice (smoothSummand s r) p j) t :=
    by simpa only [smoothSummand_axis_update,Function.update_self] using smooth_axis_differentiable s r (Function.update p j t) ((hbound t ht).1) j
  have hd₂ (r : CuspCosets) (t : ℝ) (ht : t∈Metric.ball (p j) ε) :
      DifferentiableAt ℝ (deriv (axisSlice (smoothSummand s r) p j)) t :=
    by simpa only [smoothSummand_axis_update,Function.update_self] using smooth_axis_deriv_differentiable s r (Function.update p j t) ((hbound t ht).1) j
  refine ⟨Summable.of_norm_bounded hM₁ (fun r => ((hbound _ hx).2 r).2.1),Summable.of_norm_bounded hM₂ (fun r => ((hbound _ hx).2 r).2.2),?_,?_⟩
  · exact hasDerivAt_tsum_of_isPreconnected hM₁ Metric.isOpen_ball Metric.isPreconnected_ball
      (fun r t ht => (hd₁ r t ht).hasDerivAt) (fun r t ht => ((hbound t ht).2 r).2.1) hx hs₀ hx
  · exact hasDerivAt_deriv_tsum_of_bounds (fun r => axisSlice (smoothSummand s r) p j)
      M₁ M₂ _ (p j) Metric.isOpen_ball Metric.isPreconnected_ball hx hM₁ hM₂ hd₁ hd₂
      (fun r t ht => ((hbound t ht).2 r).2.1) (fun r t ht => ((hbound t ht).2 r).2.2) hs₀

def axisLaplacian (f) (p)  :=
  p 2 ^2 * ∑ j : Fin 3, deriv (deriv (axisSlice f p j)) (p j) -
    p 2 *deriv (axisSlice f p 2) (p 2)

section
variable (f : ℝ → ℝ → ℝ → ℂ) (p : SpatialCoordinates)

lemma axisSlice_zero :
    axisSlice (fun q => f (q 0) (q 1) (q 2)) p 0 = fun t => f t (p 1) (p 2) := by
  funext t
  simp [axisSlice,Function.update]

lemma axisSlice_one :
    axisSlice (fun q => f (q 0) (q 1) (q 2)) p 1 = fun t => f (p 0) t (p 2) := by
  funext t
  simp [axisSlice,Function.update]

lemma axisSlice_two :
    axisSlice (fun q => f (q 0) (q 1) (q 2)) p 2 = fun t => f (p 0) (p 1) t := by
  funext t
  simp [axisSlice,Function.update]

lemma axisLaplacian_eq_hyperbolicLaplacian :
    axisLaplacian (fun q => f (q 0) (q 1) (q 2)) p =
      hyperbolicLaplacian f (p 0) (p 1) (p 2) := by
  simp only [axisLaplacian,Fin.sum_univ_three,axisSlice_zero,axisSlice_one,axisSlice_two,
    hyperbolicLaplacian]

end

lemma smoothSummand_axisLaplacian (s) (r) (p) (hv : 0<p 2) :
    axisLaplacian (smoothSummand s r) p = s*(s-2)*smoothSummand s r p := by
  unfold smoothSummand rowSmoothPower
  rw [axisLaplacian_eq_hyperbolicLaplacian
    (fun x y v => (cosetCharacter r)⁻¹ *
      spatialHeightPower s (Complex.normSq (embeddedRow r 0))
        ((embeddedRow r 0*star (embeddedRow r 1)).re)
        (-(embeddedRow r 0*star (embeddedRow r 1)).im)
        (Complex.normSq (embeddedRow r 1)) x y v) p,
    hyperbolicLaplacian_const_mul,spatialHeightPower_eigenfunction]
  · ring
  · exact complex_row_quadratic_relation _ _
  · exact hv.ne'
  · exact (row_denominator_pos _ (embeddedRow_ne_zero r) p hv).ne'

variable (f g : SpatialCoordinates → ℂ) (heq : ∀ q, 0<q 2 → f q=g q) (p : SpatialCoordinates) (hv : 0<p 2)
include heq hv

lemma axisSlice_eventuallyEq_of_positive (j) :
    axisSlice f p j =ᶠ[𝓝 (p j)] axisSlice g p j := by
  filter_upwards [show ∀ᶠ t in 𝓝 (p j), 0<(Function.update p j t) 2 by
      apply ((continuous_apply 2).comp (continuous_axis_update p j)).continuousAt.eventually_const_lt
      grind] with t ht
  exact heq _ ht

lemma axisLaplacian_congr_positive :
    axisLaplacian f p = axisLaplacian g p := by
  have h (j : Fin 3) := axisSlice_eventuallyEq_of_positive f g heq p hv j
  unfold axisLaplacian
  rw [(h 2).deriv_eq]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  exact (h j).deriv.deriv_eq

end CubicEisenstein

namespace SecondPassArithmetic

section

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hg : ∀ i, lambda ∉ Ideal.span {p i})

omit [DecidableEq ι] in
lemma residualPairWeight_test_ne_zero
    (Ψ₁ Ψ₂) (m c d) (H₁ H₂) (S T)
    (hw : residualPairWeight p hg Ψ₁ Ψ₂ m c d H₁ H₂ S T ≠ 0) :
    H₁ S ≠ 0 ∧ H₂ T ≠ 0 := by
  constructor
  · intro hz
    apply hw
    simp only [residualPairWeight, secondInputCoefficient, hz, mul_zero, star_zero, zero_mul]
  · intro hz
    apply hw
    simp only [residualPairWeight, secondInputCoefficient, hz, mul_zero]

end

end SecondPassArithmetic

namespace CanonicalQuadraticSieve

section

open IdealMobiusDivisorSum IdealCoprimeSieveOperator

lemma divisorPool_filter (S : Finset (Ideal O)) (B) (hB : B ≠ 0)
    (hS : ∀ D, D ∣ B → D ∈ S) :
    S.filter (fun D => D ∣ B) = idealDivisors B := by
  ext D
  simp only [Finset.mem_filter, mem_idealDivisors hB]
  grind

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

omit [Fintype m] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem originalColumnSum_divisor_rectangles (K S T)
    (rows) (left : n → Ideal O) (right : p → Ideal O)
    (a) (b) (i)
    (hleft : ∀ j, left j ≠ 0) (hright : ∀ k, right k ≠ 0)
    (hS : ∀ j D, D ∣ left j → D ∈ S) (hT : ∀ k E, E ∣ right k → E ∈ T)
    (P : Ideal O → m → Prop) [DecidablePred (fun d => P d i)]
    (F : Ideal O → m → n → p → ℂ) :
    (∑ d ∈ K, if P d i then ‖∑ j, ∑ k, if d ∣ left j*right k then
      originalTerm rows left right a b 1 1 i j k * F d i j k else 0‖ else 0) ≤
    ∑ D ∈ S, ∑ E ∈ T, if D*E ∈ K then if P (D*E) i then
      ‖∑ j, ∑ k, originalTerm rows left right a b D E i j k * F (D*E) i j k‖ else 0 else 0 := by
  let B := fun D E => ∑ j, ∑ k, originalTerm rows left right a b D E i j k * F (D*E) i j k
  have hpoint (d : Ideal O) :
      (if P d i then ‖∑ j, ∑ k, if d ∣ left j*right k then
        originalTerm rows left right a b 1 1 i j k * F d i j k else 0‖ else 0) ≤
      ∑ D ∈ S, ∑ E ∈ T, if D*E=d ∧ P d i then ‖B D E‖ else 0 := by
    by_cases hp : P d i
    · simp only [hp, and_true]
      rw [show (∑ j, ∑ k, if d ∣ left j*right k then originalTerm rows left right a b 1 1 i j k * F d i j k else 0) = ∑ D ∈ S, ∑ E ∈ T, if D*E=d then ∑ j, ∑ k, originalTerm rows left right a b D E i j k * F (D*E) i j k else 0 by
          calc
            _ = _ := by
              apply Finset.sum_congr rfl
              intro j hj
              apply Finset.sum_congr rfl
              intro k hk
              exact (show (∑ D ∈ S, ∑ E ∈ T, if D*E=d then originalTerm rows left right a b D E i j k * F (D*E) i j k else 0) = if d ∣ left j*right k then originalTerm rows left right a b 1 1 i j k * F d i j k else 0 by
                  by_cases hc : IsCoprime (left j) (right k)
                  · have hd := by
                      have hB := (hleft j)
                      have hC := (hright k)
                      have hs := QuadraticDivisorSplit.sum_divisors_coprime_product (left j) (right k) hB hC hc
                        (fun q => if q=d then (fun q => star (quadraticRow (left j) (CompletedGauss.primaryGenerator (rows i)) * a j) * (quadraticRow (right k) (CompletedGauss.primaryGenerator (rows i)) * b k) * F q i j k) q else 0)
                      have hleft : (∑ q ∈ idealDivisors (left j * right k), if q=d then (fun q => star (quadraticRow (left j) (CompletedGauss.primaryGenerator (rows i)) * a j) * (quadraticRow (right k) (CompletedGauss.primaryGenerator (rows i)) * b k) * F q i j k) q else 0) =
                          if d ∣ left j * right k then (fun q => star (quadraticRow (left j) (CompletedGauss.primaryGenerator (rows i)) * a j) * (quadraticRow (right k) (CompletedGauss.primaryGenerator (rows i)) * b k) * F q i j k) d else 0 := by
                        simp [mem_idealDivisors (mul_ne_zero hB hC)]
                      rw [hleft] at hs
                      rw [← divisorPool_filter S (left j) hB (hS j), ← divisorPool_filter T (right k) hC (hT k)] at hs
                      simpa only [Finset.sum_filter] using hs.symm
                    calc
                      _ = ∑ D ∈ S, if D ∣ left j then ∑ E ∈ T, if E ∣ right k then
                          if D*E=d then
                            star (quadraticRow (left j) (CompletedGauss.primaryGenerator (rows i)) * a j) *
                              (quadraticRow (right k) (CompletedGauss.primaryGenerator (rows i)) * b k) * F (D*E) i j k
                          else 0 else 0 else 0 := by
                        apply Finset.sum_congr rfl
                        intro D hD
                        by_cases hd : D ∣ left j
                        · simp only [ite_eq_left hd]
                          apply Finset.sum_congr rfl
                          intro E hE
                          by_cases he : E ∣ right k <;> by_cases hde : D*E=d <;>
                            simp [originalTerm,hc,hd,he,hde]
                        · simp [originalTerm,hc,hd]
                      _ = _ := by simpa [originalTerm,hc] using hd
                  · simp [originalTerm,hc]).symm
            _ = _ :=
              by
                  have h : ∑ ab ∈ Finset.univ ×ˢ Finset.univ, ∑ cd ∈ S ×ˢ T, (fun j k c d_1 => if c * d_1 = d then OAI.CanonicalQuadraticSieve.originalTerm rows left right a b c d_1 i j k * F (c * d_1) i j k else 0) ab.1 ab.2 cd.1 cd.2 =
                      ∑ cd ∈ S ×ˢ T, ∑ ab ∈ Finset.univ ×ˢ Finset.univ, (fun j k c d_1 => if c * d_1 = d then OAI.CanonicalQuadraticSieve.originalTerm rows left right a b c d_1 i j k * F (c * d_1) i j k else 0) ab.1 ab.2 cd.1 cd.2 := Finset.sum_comm
                  simpa only [Finset.sum_product] using h
            _ = _ := by
              apply Finset.sum_congr rfl
              intro D hD
              apply Finset.sum_congr rfl
              simp]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro D hD
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro E hE
      by_cases h : D*E=d <;> simp [h,B]
    · simp [hp]
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun d hd => hpoint d)
    _ = _ :=
      by
          have h : ∑ a ∈ K, ∑ bc ∈ S ×ˢ T, (fun i_1 D E => if D * E = i_1 ∧ P i_1 i then ‖B D E‖ else 0) a bc.1 bc.2 =
              ∑ bc ∈ S ×ˢ T, ∑ a ∈ K, (fun i_1 D E => if D * E = i_1 ∧ P i_1 i then ‖B D E‖ else 0) a bc.1 bc.2 := Finset.sum_comm
          simpa only [Finset.sum_product] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro D hD
      apply Finset.sum_congr rfl
      intro E hE
      have heq (d : Ideal O) : (if D*E=d ∧ P d i then ‖B D E‖ else 0) =
          if d=D*E then if P (D*E) i then ‖B D E‖ else 0 else 0 := by
        grind
      simp_rw [heq]
      simp only [Finset.sum_ite_eq', B]

end

section
variable (N : ℝ) (D : Ideal O)

lemma positive_ideal_dyadic_exists
    (hD : 1 ≤ (Ideal.absNorm D : ℝ)) (hDN : Ideal.absNorm D ≤ N) :
    ∃ j ∈ Finset.range (columnDyadicLength N + 1),
      2 ^j/2 < (Ideal.absNorm D : ℝ) ∧ Ideal.absNorm D ≤ (2 : ℝ)^j := exists_dyadic_shell (Ideal.absNorm D) (columnDyadicLength N) (by exact_mod_cast hD)
    (hDN.trans (columnDyadicLength_cover N))

def divisorDyadicLabel : Fin (columnDyadicLength N+1) :=
  if h : 1 ≤ (Ideal.absNorm D : ℝ) ∧ (Ideal.absNorm D : ℝ) ≤ N then
    ⟨(positive_ideal_dyadic_exists N D h.1 h.2).choose,
      Finset.mem_range.mp (positive_ideal_dyadic_exists N D h.1 h.2).choose_spec.1⟩
  else ⟨0,by omega⟩

end

def divisorDyadicBin (S : Finset (Ideal O)) (N)
    (j)  :=
  S.filter (fun D => divisorDyadicLabel N D = j)

def divisorDyadicScale (j)  := max 1 ((2 : ℝ)^j/2)

lemma divisorDyadicLabel_bounds (N : ℝ) (D)
    (hD : 1 ≤ (Ideal.absNorm D : ℝ)) (hDN : (Ideal.absNorm D : ℝ) ≤ N) :
    2 ^(divisorDyadicLabel N D).val/2 < (Ideal.absNorm D : ℝ) ∧
      Ideal.absNorm D ≤ (2 : ℝ)^(divisorDyadicLabel N D).val := by
  unfold divisorDyadicLabel
  grind

lemma divisorDyadicScale_ge_one (j) : 1 ≤ divisorDyadicScale j := le_max_left _ _

section
variable (S : Finset (Ideal O)) (N : ℝ) (hS : ∀ D ∈ S, 1 ≤ (Ideal.absNorm D : ℝ) ∧ (Ideal.absNorm D : ℝ) ≤ N) (j : Fin (columnDyadicLength N+1))
include hS

theorem divisorDyadicBin_bounds (D) (hD : D ∈ divisorDyadicBin S N j) :
    divisorDyadicScale j.val ≤ Ideal.absNorm D ∧
      Ideal.absNorm D ≤ 2 * divisorDyadicScale j.val := by
  obtain ⟨hDS,hj⟩ := Finset.mem_filter.mp hD
  have hd := hS D hDS
  have hb := divisorDyadicLabel_bounds N D hd.1 hd.2
  rw [hj] at hb
  refine ⟨max_le hd.1 hb.1.le, ?_⟩
  have hm : (2 : ℝ)^j.val/2 ≤ divisorDyadicScale j.val := le_max_right _ _
  linarith

theorem divisorDyadicBin_scale_le (hj : (divisorDyadicBin S N j).Nonempty) :
    divisorDyadicScale j.val ≤ N := by
  obtain ⟨D,hD⟩ := hj
  exact (divisorDyadicBin_bounds S N hS j D hD).1.trans (hS D (Finset.mem_filter.mp hD).1).2

end

section
variable {A : Type*} [AddCommMonoid A] (S : Finset (Ideal O))

theorem sum_divisorDyadicBins (N) (f : Ideal O → A) :
    ∑ D ∈ S, f D = ∑ j : Fin (columnDyadicLength N+1), ∑ D ∈ divisorDyadicBin S N j, f D := by
  simp only [divisorDyadicBin,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem sum_divisorDyadicRectangles (T) (N) (f : Ideal O → Ideal O → A) :
    ∑ D ∈ S, ∑ E ∈ T, f D E =
      ∑ j : Fin (columnDyadicLength N+1), ∑ k : Fin (columnDyadicLength N+1),
        ∑ D ∈ divisorDyadicBin S N j, ∑ E ∈ divisorDyadicBin T N k, f D E := by
  calc
    _ = _ := sum_divisorDyadicBins S N _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro D hD
      exact sum_divisorDyadicBins T N _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm

end

variable {n : Type*} [Fintype n] (left : n → Ideal O)

def columnDivisorPool : Finset (Ideal O) :=
  Finset.univ.biUnion (fun j => IdealMobiusDivisorSum.idealDivisors (left j))

variable (hleft : ∀ j, left j ≠ 0)
include hleft

theorem mem_columnDivisorPool_of_dvd (j) (D)
    (hD : D ∣ left j) : D ∈ columnDivisorPool left := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,(IdealMobiusDivisorSum.mem_idealDivisors (hleft j)).mpr hD⟩

theorem columnDivisorPool_norm_bounds (N : ℝ)
    (hN : ∀ j, (Ideal.absNorm (left j) : ℝ) ≤ N)
    (D) (hD : D ∈ columnDivisorPool left) :
    1 ≤ (Ideal.absNorm D : ℝ) ∧ Ideal.absNorm D ≤ N := by
  obtain ⟨j,hj,hDj⟩ := Finset.mem_biUnion.mp hD
  have hd := (IdealMobiusDivisorSum.mem_idealDivisors (hleft j)).mp hDj
  refine ⟨?_,(Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr (fun h => hleft j (Ideal.absNorm_eq_zero_iff.mp h)))
        (map_dvd Ideal.absNorm hd))).trans (hN j)⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => (show D ≠ 0 by
      intro hz
      rw [hz,zero_dvd_iff] at hd
      grind) (Ideal.absNorm_eq_zero_iff.mp h))
