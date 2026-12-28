module

public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.Construction.BarrierCauchyCompatibility
import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Correlations.ComplexifyNCharges

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

/-- For two arbitrary compatible admissible regularizations, a finite coarse-barrier mixed
two-root kernel converges uniformly off the spatial diagonal to the same kernel for every choice
of fine-cutoff family. This is the finite-barrier comparison used before removing the growing
barrier tail. -/
theorem compatible_finite_mixed_pair_kernel_tendsto_uniformly {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [Nonempty (Fin n)] {P : Measure Ω} {U : Set ℂ} {dens : ℂ → ℝ} {ε₀ ε₁ : ℝ} {Y Z : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z) (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {S : Set (ℂ × ℂ)} (hS : IsCompact S) (hSK : S ⊆ K ×ˢ K) {s : ℝ} (hs : 0 < s) (hsep : ∀ p ∈ S, s ≤ ‖p.1 - p.2‖) (scale : Fin n → ℕ) (hscale : ∀ i, Real.exp (-(scale i)) ≤ min ε₀ ε₁) (center : (ℂ × ℂ) → Fin n → ℂ) (hcenter : ∀ p ∈ S, ∀ i, center p i ∈ K) (hv : ∀ p ∈ S, ∀ i, 1 ≤ gaussianVariance P
      (fun ω => Y ω (Real.exp (-(scale i))) (center p i))) (barrier : Fin n → ℝ) (b₁ b₂ : Bool) (Γ : Set ℝ) {B : ℝ} (hB : 0 ≤ B) (hΓ : ∀ γ ∈ Γ, |γ| ≤ B) :
    ∃ H , ContinuousOn (Function.uncurry H) (U ×ˢ U) ∧
    ∃ coarseKernel : ℕ → ℂ → ℂ → ℝ, ∀ η , 0 < η →
      ∃ δ , 0 < δ ∧ ∀ ε ε' ,
        0 < ε → ε ≤ min δ (min ε₀ ε₁) →
        0 < ε' → ε' ≤ min δ (min ε₀ ε₁) →
        ∀ γ ∈ Γ, ∀ p ∈ S,
          |Real.exp (γ ^ 2 * gaussianCovariance P
              (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
              (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)) *
              (∫ ω, gaussianRectangleIndicator
                (fun ω i => Y ω (Real.exp (-(scale i))) (center p i)) barrier
                (fun i => γ * gaussianCovariance P
                    (fun ω => Y ω (Real.exp (-(scale i))) (center p i))
                    (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1) +
                  γ * gaussianCovariance P
                    (fun ω => Y ω (Real.exp (-(scale i))) (center p i))
                    (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)) ω ∂P) -
            Real.exp (γ ^ 2 * (Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2)) *
              (∫ ω, gaussianRectangleIndicator
                (fun ω i => Y ω (Real.exp (-(scale i))) (center p i)) barrier
                (fun i => γ * coarseKernel (scale i) p.1 (center p i) +
                  γ * coarseKernel (scale i) p.2 (center p i)) ω ∂P)| < η := by
  obtain ⟨H, hH, hwick⟩ := compatible_mixed_off_diagonal_wick_factor_tendsto_uniformly hY hYZ hK hKU hΓ hZ hs hS (fun p hp => ⟨(hSK hp).1, (hSK hp).2, hsep p hp⟩) b₁ b₂
  have hrootX : ∀ p ∈ S, _ := fun p hp => (hSK hp).1
  have hrootY : ∀ p ∈ S, _ := fun p hp => (hSK hp).2
  obtain ⟨coarseKernel, hprob⟩ :=
    (show ∃ coarseKernel : ℕ → ℂ → ℂ → ℝ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε' : ℝ, 0 < ε → ε ≤ min δ (min ε₀ ε₁) → 0 < ε' → ε' ≤ min δ (min ε₀ ε₁) → ∀ γ ∈ Γ, ∀ a ∈ S, |(∫ ω, gaussianRectangleIndicator (fun ω i => Y ω (Real.exp (-(scale i))) (center a i)) barrier (fun i => γ * gaussianCovariance P (fun ω => Y ω (Real.exp (-(scale i))) (center a i)) (fun ω => if b₁ then Y ω ε ((Prod.fst) a) else Z ω ε ((Prod.fst) a)) + γ * gaussianCovariance P (fun ω => Y ω (Real.exp (-(scale i))) (center a i)) fun ω => if b₂ then Y ω ε' ((Prod.snd) a) else Z ω ε' ((Prod.snd) a)) ω ∂P) - (∫ ω, gaussianRectangleIndicator (fun ω i => Y ω (Real.exp (-(scale i))) (center a i)) barrier (fun i => γ * coarseKernel (scale i) ((Prod.fst) a) (center a i) + γ * coarseKernel (scale i) ((Prod.snd) a) (center a i)) ω ∂P)| < η by
      let q : (ℂ × ℂ) → Fin n → ℝ × ℂ := fun a i =>
        (Real.exp (-(scale i)), center a i)
      let W : (ℂ × ℂ) → Ω → Fin n → ℝ := fun a ω i => Y ω (q a i).1 (q a i).2
      have hshift := compatible_finite_coarse_two_root_shift_tendsto_uniformly hY hYZ hK hKU hΓ hZ hrootX hrootY hcenter hscale b₁ b₂ hB
      obtain ⟨coarseKernel, hshift⟩ := hshift
      refine ⟨coarseKernel, ?_⟩
      intro η hη
      obtain ⟨δ₀, hδ₀, hprob'⟩ := finite_gaussian_rectangle_probability_two_shift_tendsto_uniformly barrier Γ (by
                         intro a ha
                         apply hY.gaussian n (q a)
                         grind [Real.exp_pos]) hv (fun ε ε' γ a i =>
                                                                 γ * gaussianCovariance P (fun ω => W a ω i)
                                                                     (fun ω => if b₁ then Y ω ε ((Prod.fst) a) else Z ω ε ((Prod.fst) a)) +
                                                                   γ * gaussianCovariance P (fun ω => W a ω i)
                                                                     fun ω => if b₂ then Y ω ε' ((Prod.snd) a) else Z ω ε' ((Prod.snd) a)) (fun γ a i =>
                                                                           γ * coarseKernel (scale i) ((Prod.fst) a) (center a i) +
                                                                             γ * coarseKernel (scale i) ((Prod.snd) a) (center a i)) (by
                         intro η hη
                         obtain ⟨δ₀, hδ₀, hshift'⟩ := hshift η hη
                         have hδ  := lt_min hδ₀ (lt_min hY.cutoffPositive hZ.cutoffPositive)
                         grind) η hη
      let δ  := min δ₀ (min ε₀ ε₁)
      refine ⟨δ, lt_min hδ₀ (lt_min hY.cutoffPositive hZ.cutoffPositive), ?_⟩
      intro ε ε' hε hεcut hε' hε'cut γ hγ a ha
      have hεδ  := (hεcut.trans (min_le_left δ (min ε₀ ε₁))).trans (min_le_left δ₀ (min ε₀ ε₁))
      have hε'δ  := (hε'cut.trans (min_le_left δ (min ε₀ ε₁))).trans (min_le_left δ₀ (min ε₀ ε₁))
      grind)
  let limCov : ℂ × ℂ → ℝ := fun p =>
    Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2
  let F : ℝ → ℝ → ℝ × (ℂ × ℂ) → ℝ := fun ε ε' q =>
    Real.exp (q.1 ^ 2 * gaussianCovariance P
      (fun ω => if b₁ then Y ω ε q.2.1 else Z ω ε q.2.1)
      fun ω => if b₂ then Y ω ε' q.2.2 else Z ω ε' q.2.2)
  let F₀ : ℝ → ℝ → ℝ × (ℂ × ℂ) → ℝ := fun _ _ q =>
    Real.exp (q.1 ^ 2 * limCov q.2)
  let G : ℝ → ℝ → ℝ × (ℂ × ℂ) → ℝ := fun ε ε' q =>
    ∫ ω, gaussianRectangleIndicator
      (fun ω i => Y ω (Real.exp (-(scale i))) (center q.2 i)) barrier
      (fun i => q.1 * gaussianCovariance P
          (fun ω => Y ω (Real.exp (-(scale i))) (center q.2 i))
          (fun ω => if b₁ then Y ω ε q.2.1 else Z ω ε q.2.1) +
        q.1 * gaussianCovariance P
          (fun ω => Y ω (Real.exp (-(scale i))) (center q.2 i))
          fun ω => if b₂ then Y ω ε' q.2.2 else Z ω ε' q.2.2) ω ∂P
  let G₀ : ℝ → ℝ → ℝ × (ℂ × ℂ) → ℝ := fun _ _ q =>
    ∫ ω, gaussianRectangleIndicator
      (fun ω i => Y ω (Real.exp (-(scale i))) (center q.2 i)) barrier
      (fun i => q.1 * coarseKernel (scale i) q.2.1 (center q.2 i) +
        q.1 * coarseKernel (scale i) q.2.2 (center q.2 i)) ω ∂P
  have hdistpos : ∀ p ∈ S, 0 < ‖_‖ := fun p hp => lt_of_lt_of_le hs (hsep p hp)
  have hinv : ContinuousOn (fun p : _ => _⁻¹) S :=
    (show Continuous _ by fun_prop).continuousOn.inv₀ fun p hp => ne_of_gt (hdistpos p hp)
  have harg : ContinuousOn (fun p  => 1 / ‖p.1 - p.2‖) S := by
    simpa using hinv
  obtain ⟨R, hR⟩ := hS.bddAbove_image ((ContinuousOn.comp' Real.continuousOn_log harg (by
                                          intro p hp
                                          rw [Set.mem_compl_iff, Set.mem_singleton_iff]
                                          exact ne_of_gt (one_div_pos.mpr (hdistpos p hp)))).add (hH.mono (fun p hp => ⟨hKU (hrootX p hp), hKU (hrootY p hp)⟩))).abs
  let C  := max 0 R
  refine ⟨H, hH, coarseKernel, ?_⟩
  intro η hη
  obtain ⟨δ', hδ', hprod'⟩ := tendsto_uniformlyOn_product_of_tendsto_uniformlyOn
    (Γ ×ˢ S) (Real.exp (B ^ 2 * C)) (by positivity) F F₀ G G₀ (by
      intro η hη
      obtain ⟨δ, hδ, hclose⟩ := hwick η hη
      refine ⟨min δ (min ε₀ ε₁), lt_min hδ (lt_min hY.cutoffPositive hZ.cutoffPositive), ?_⟩
      intro ε ε' hε hεcut hε' hε'cut q hq
      rcases q with ⟨γ, p⟩
      rcases hq with ⟨hγ, hp⟩
      exact (hclose ε ε' hε (by simpa using hεcut) hε' (by simpa using hε'cut) γ hγ p hp)) (by
      intro η hη
      obtain ⟨δ, hδ, hclose⟩ := hprob η hη
      refine ⟨min δ (min ε₀ ε₁), lt_min hδ (lt_min hY.cutoffPositive hZ.cutoffPositive), ?_⟩
      intro ε ε' hε hεcut hε' hε'cut q hq
      rcases q with ⟨γ, p⟩
      rcases hq with ⟨hγ, hp⟩
      exact (hclose ε ε' hε (by simpa using hεcut) hε' (by simpa using hε'cut) γ hγ p hp)) (by
      intro q hq
      rcases q with ⟨γ, p⟩
      rcases hq with ⟨hγ, hp⟩
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((show ∀ p ∈ S, |limCov p| ≤ C by
                                                 intro p hp
                                                 exact (hR ⟨p, hp, rfl⟩).trans (le_max_right _ _)) p hp)) (sq_nonneg γ)).trans (mul_le_mul_of_nonneg_right (by
          apply sq_le_sq.2
          simpa [abs_of_nonneg hB] using hΓ γ hγ) (by positivity)))) (by
      intro q hq
      rcases q with ⟨γ, p⟩
      let W : Ω → Fin n → ℝ := fun ω i => Y ω (Real.exp (-(scale i))) (center p i)
      simpa using integral_gaussianRectangleIndicator_abs_le_one  W (by
          apply hY.gaussian n fun i => (Real.exp (-(scale i)), center p i)
          intro i
          exact ⟨Real.exp_pos _, le_trans (hscale i) (by simp)⟩) barrier) η hη
  refine ⟨δ', hδ', ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ p hp
  exact hprod' ε ε' hε (le_trans hεcut (by simp)) hε' (le_trans hε'cut (by simp)) (γ, p) ⟨hγ, hp⟩

end DOZZ.Proofs
