module

public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Correlations.ComplexifyNCharges

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Set ℂ} {dens : ℂ → ℝ} {ε₀ ε₁ : ℝ}
  {Y Z : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
  (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z) {K : Set ℂ} (hK : IsCompact K)
  (hKU : K ⊆ U) {Γ : Set ℝ} {B : ℝ} (hΓ : ∀ γ ∈ Γ, |γ| ≤ B)

include hY hYZ hK hKU hΓ

/-- For any choices of the two admissible regularization families, the finite coarse Gaussian
rectangle sees the same limiting two-root tilt shift. The first family supplies the coarse
barrier coordinates; compatibility transfers the fixed-coarse limit for every `Z` root to the
same kernel as for `Y`. -/
theorem compatible_finite_coarse_two_root_shift_tendsto_uniformly {α ι : Type*} [Fintype ι] [Nonempty ι] (_hZ : IsAdmissibleLogRegularization P U dens ε₁ Z) {S : Set α} {rootX rootY : α → ℂ} (hrootX : ∀ a ∈ S, rootX a ∈ K) (hrootY : ∀ a ∈ S, rootY a ∈ K) {scale : ι → ℕ} {center : α → ι → ℂ} (hcenter : ∀ a ∈ S, ∀ i, center a i ∈ K) (hscale : ∀ i, Real.exp (- scale i ) ≤ min ε₀ ε₁) (b₁ b₂ : Bool) (hB : 0 ≤ B) :
    ∃ coarseKernel : ℕ → ℂ → ℂ → ℝ, ∀ η , 0 < η →
      ∃ δ , 0 < δ ∧ ∀ ε ε' ,
        0 < ε → ε ≤ min δ (min ε₀ ε₁) →
        0 < ε' → ε' ≤ min δ (min ε₀ ε₁) →
        ∀ γ ∈ Γ, ∀ a ∈ S, ∀ i,
          |γ * gaussianCovariance P
                (fun ω => Y ω (Real.exp (- scale i )) (center a i))
                (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) +
            γ * gaussianCovariance P
                (fun ω => Y ω (Real.exp (- scale i )) (center a i))
                (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a)) -
            (γ * coarseKernel (scale i) (rootX a) (center a i) +
              γ * coarseKernel (scale i) (rootY a) (center a i))| < η := by
  rcases hYZ with ⟨_hJoint, _hCov, _hCoarse, _hOffDiagonal, hFixedCoarse⟩
  obtain ⟨coarseKernel, hfixedY⟩ := hY.fixedCoarseLimit
  refine ⟨coarseKernel, ?_⟩
  intro η hη
  let η'  := η / (8 * (B + 1))
  have hη' : 0 < η' := by positivity
  have hcovComm : ∀ (f g : Ω → ℝ),
      gaussianCovariance P f g = gaussianCovariance P g f := by
    intro f g
    unfold gaussianCovariance
    grind
  have hrootCov (i : ι) (root coarse : α → ℂ)
      (hroot : ∀ a ∈ S, root a ∈ K) (hcoarse : ∀ a ∈ S, coarse a ∈ K) :
      ∃ δi : ℝ, 0 < δi ∧ ∀ ε : ℝ, 0 < ε →
        ε ≤ min δi (min ε₀ ε₁) → ∀ b : Bool, ∀ a ∈ S,
        |gaussianCovariance P
            (fun ω => Y ω (Real.exp (-(scale i))) (coarse a))
            (fun ω => if b then Y ω ε (root a) else Z ω ε (root a)) -
          coarseKernel (scale i) (root a) (coarse a)| < 2 * η' := by
    obtain ⟨δY, hδY, hYlimit⟩ := hfixedY K hK hKU (scale i)
      (le_trans (hscale i) (by simp)) η' hη'
    obtain ⟨δZ, hδZ, hZlimit⟩ := hFixedCoarse K hK hKU (scale i)
      (hscale i) η' hη'
    let δi  := min δY δZ
    have hδi  := lt_min hδY hδZ
    refine ⟨δi, hδi, ?_⟩
    intro ε hε hεcut b a ha
    have hεY : ε ≤ min δY ε₀ := by
      apply le_min
      · exact (hεcut.trans (min_le_left _ _)).trans (min_le_left _ _)
      grind [min_le_left]
    have hεZ : ε ≤ min δZ (min ε₀ ε₁) := by
      apply le_min
      · exact (hεcut.trans (min_le_left _ _)).trans (min_le_right _ _)
      grind [min_le_right]
    have hYlim := hYlimit ε hε hεY (root a) (hroot a ha) (coarse a) (hcoarse a ha)
    have hYlim' : |gaussianCovariance P
          (fun ω => Y ω (Real.exp (-(scale i))) (coarse a))
          (fun ω => Y ω ε (root a)) - coarseKernel (scale i) (root a) (coarse a)| < η' := by
      simpa only [hcovComm] using hYlim
    cases b
    · have hZlim := hZlimit ε hε hεZ (root a) (hroot a ha) (coarse a) (hcoarse a ha)
      have hZlim' : |gaussianCovariance P
            (fun ω => Y ω (Real.exp (-(scale i))) (coarse a))
            (fun ω => Z ω ε (root a)) - gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(scale i))) (coarse a))
              (fun ω => Y ω ε (root a))| < η' := by
        simpa only [hcovComm] using hZlim
      calc
        |gaussianCovariance P (fun ω => Y ω (Real.exp (-(scale i))) (coarse a))
              (fun ω => Z ω ε (root a)) - coarseKernel (scale i) (root a) (coarse a)|
            = |(gaussianCovariance P
                  (fun ω => Y ω (Real.exp (-(scale i))) (coarse a))
                  (fun ω => Z ω ε (root a)) - gaussianCovariance P
                    (fun ω => Y ω (Real.exp (-(scale i))) (coarse a))
                    fun ω => Y ω ε (root a)) +
                (gaussianCovariance P
                  (fun ω => Y ω (Real.exp (-(scale i))) (coarse a))
                  (fun ω => Y ω ε (root a)) - coarseKernel (scale i) (root a) (coarse a))| := by
                    congr 1
                    ring
        _ < 2 * η' := (abs_add_le _ _).trans_lt (by linarith)
    grind
  have hlocal i : ∃ δi , 0 < δi ∧
      ∀ ε ε' : ℝ, 0 < ε → ε ≤ min δi (min ε₀ ε₁) →
        0 < ε' → ε' ≤ min δi (min ε₀ ε₁) →
        ∀ γ ∈ Γ, ∀ a ∈ S,
          |γ * gaussianCovariance P
                (fun ω => Y ω (Real.exp (-(scale i))) (center a i))
                (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) +
            γ * gaussianCovariance P
                (fun ω => Y ω (Real.exp (-(scale i))) (center a i))
                (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a)) -
            (γ * coarseKernel (scale i) (rootX a) (center a i) +
              γ * coarseKernel (scale i) (rootY a) (center a i))| < η := by
    obtain ⟨δ₁, hδ₁, hfirst⟩ := hrootCov i rootX (fun a => center a i)
      hrootX fun a ha => hcenter a ha i
    obtain ⟨δ₂, hδ₂, hsecond⟩ := hrootCov i rootY (fun a => center a i)
      hrootY fun a ha => hcenter a ha i
    let δi  := min δ₁ δ₂
    have hδi  := lt_min hδ₁ hδ₂
    refine ⟨δi, hδi, ?_⟩
    intro ε ε' hε hεcut hε' hε'cut γ hγ a ha
    have hεfirst : ε ≤ min δ₁ (min ε₀ ε₁) := by
      apply le_min
      · exact (hεcut.trans (min_le_left _ _)).trans (min_le_left _ _)
      grind [min_le_right]
    have hε'second : ε' ≤ min δ₂ (min ε₀ ε₁) := by
      apply le_min
      · exact (hε'cut.trans (min_le_left _ _)).trans (min_le_right _ _)
      grind [min_le_right]
    have hcov₁ := hfirst ε hε hεfirst b₁ a ha
    have hcov₂ := hsecond ε' hε' hε'second b₂ a ha
    have hγbound  := hΓ γ hγ
    let c₁  := gaussianCovariance P
      (fun ω => Y ω (Real.exp (-(scale i))) (center a i))
      fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)
    let c₂  := gaussianCovariance P
      (fun ω => Y ω (Real.exp (-(scale i))) (center a i))
      fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a)
    let k₁  := coarseKernel (scale i) (rootX a) (center a i)
    let k₂  := coarseKernel (scale i) (rootY a) (center a i)
    have hc₁ : |c₁ - k₁| < 2 * η' := by simpa [c₁, k₁] using hcov₁
    have hc₂ : |c₂ - k₂| < 2 * η' := by simpa [c₂, k₂] using hcov₂
    have hsumBound :
        |γ * (c₁ - k₁)| + |γ * (c₂ - k₂)| ≤
          4 * B * η' := by
      calc
        _ ≤ B * (2 * η') + B * (2 * η') := Eq.trans_le (by rw [abs_mul, abs_mul]) ((add_le_add
(mul_le_mul_of_nonneg_left hc₁.le (abs_nonneg γ))
(mul_le_mul_of_nonneg_left hc₂.le (abs_nonneg γ))).trans (by gcongr))
        _ = 4 * B * η' := by ring
    have hηeq : η' * (8 * (B + 1)) = η := by
      dsimp [η']
      field_simp
    have hsum : |γ * (c₁ - k₁) + γ * (c₂ - k₂)| ≤
        |γ * (c₁ - k₁)| + |γ * (c₂ - k₂)| := abs_add_le _ _
    grind

  choose δi hδi hshift using hlocal
  obtain ⟨i₀, hmin⟩ := Finite.exists_min δi
  let δ  := δi i₀
  have hδ : 0 < δ := hδi i₀
  refine ⟨δ, hδ, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ a ha i
  have hδle : δ ≤ δi i := hmin i
  have hεcut' : ε ≤ min (δi i) (min ε₀ ε₁) := by
    apply le_min
    · exact (hεcut.trans (by simp)).trans hδle
    grind [min_le_right]
  have hε'cut' : ε' ≤ min (δi i) (min ε₀ ε₁) := by
    apply le_min
    · exact (hε'cut.trans (by simp)).trans hδle
    grind [min_le_right]
  grind

/-- The mixed two-root Wick prefactor converges uniformly to the common GMC kernel on compact
separated spatial sets, for all four choices of Y/Z families and bounded charges. -/
theorem compatible_mixed_off_diagonal_wick_factor_tendsto_uniformly (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z) {s : ℝ} (hs : 0 < s) {S : Set (ℂ × ℂ)} (hS : IsCompact S) (hSxy : ∀ p ∈ S, p.1 ∈ K ∧ p.2 ∈ K ∧ s ≤ ‖p.1 - p.2‖) (b₁ b₂ : Bool) :
    ∃ H , ContinuousOn (Function.uncurry H) (U ×ˢ U) ∧
      ∀ η , 0 < η → ∃ δ , 0 < δ ∧
        ∀ ε ε' , 0 < ε → ε ≤ min δ (min ε₀ ε₁) →
          0 < ε' → ε' ≤ min δ (min ε₀ ε₁) →
          ∀ γ ∈ Γ, ∀ p ∈ S,
            |Real.exp (γ ^ 2 * gaussianCovariance P
                (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
                (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)) -
              Real.exp (γ ^ 2 * (Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2))| < η := by
  obtain ⟨H, hH, hcovlim⟩ := (show ∃ H : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry H) (U ×ˢ U) ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε' : ℝ, 0 < ε → ε ≤ min δ (min ε₀ ε₁) → 0 < ε' → ε' ≤ min δ (min ε₀ ε₁) → ∀ x ∈ K, ∀ y ∈ K, s ≤ ‖x - y‖ → |gaussianCovariance P (fun ω => if b₁ then Y ω ε x else Z ω ε x) (fun ω => if b₂ then Y ω ε' y else Z ω ε' y) - (Real.log (1 / ‖x - y‖) + H x y)| < η by
      rcases hYZ with ⟨_hJoint, _hCov, _hCoarse, hOffDiagonal, _hFixedCoarse⟩
      obtain ⟨H, hH, hYoff⟩ := hY.offDiagonalLimit
      refine ⟨H, hH, ?_⟩
      intro η hη
      let η'  := η / 3
      have hη' : 0 < η' := by positivity
      obtain ⟨δY, hδY, hYclose⟩ := hYoff K hK hKU s hs η' hη'
      obtain ⟨δC, hδC, hCclose⟩ := hOffDiagonal K hK hKU s hs η' hη'
      have hcovComm f g :
          gaussianCovariance P f g = gaussianCovariance P g f := by
        unfold gaussianCovariance
        grind
      refine ⟨min δY δC, by positivity, ?_⟩
      intro ε ε' hε hεcut hε' hε'cut x hx y hy hxy
      have hεC : ε ≤ min δC (min ε₀ ε₁) := by
        apply le_min
        · exact (hεcut.trans (min_le_left _ _)).trans (min_le_right _ _)
        · exact hεcut.trans (by simp)
      have hε'C : ε' ≤ min δC (min ε₀ ε₁) := by
        apply le_min
        · exact (hε'cut.trans (min_le_left _ _)).trans (min_le_right _ _)
        · exact hε'cut.trans (by simp)
      have hbase  :=
        hYclose ε ε' hε (by
          apply le_min
          · exact (hεcut.trans (min_le_left _ _)).trans (min_le_left _ _)
          · exact le_trans (hεcut.trans (min_le_right _ _)) (min_le_left _ _)) hε' (by
          apply le_min
          · exact (hε'cut.trans (min_le_left _ _)).trans (min_le_left _ _)
          · exact le_trans (hε'cut.trans (min_le_right _ _)) (min_le_left _ _)) x hx y hy hxy
      have hcombine {A B L : ℝ} (hAB : |A - B| < η') (hBL : |B - L| < η') :
          |A - L| < η := (Eq.trans_le (by congr 1; ring) (abs_add_le _ _)).trans_lt ((add_lt_add hAB hBL).trans (by dsimp [η']; linarith))
      cases b₁ <;> cases b₂
      · exact hcombine (hCclose ε ε' hε hεC hε' hε'C x hx y hy hxy).2 hbase
      · have hcomp' : |gaussianCovariance P (fun ω => Z ω ε x) (fun ω => Y ω ε' y) -
            gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω ε' y)| < η' := by
          simpa only [hcovComm] using (hCclose ε' ε hε' hε'C hε hεC y hy x hx
                           (by simpa [norm_sub_rev] using hxy)).1
        exact hcombine hcomp' hbase
      · exact hcombine (hCclose ε ε' hε hεC hε' hε'C x hx y hy hxy).1 hbase
      grind)
  refine ⟨H, hH, ?_⟩
  intro η hη
  let lim : ℂ × ℂ → ℝ := fun p => Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2
  have hsep (p : ℂ × ℂ) (hp : p ∈ S) : 0 < ‖p.1 - p.2‖ :=
    lt_of_lt_of_le hs (hSxy p hp).2.2
  have hdist : Continuous fun p : ℂ × ℂ => ‖p.1 - p.2‖ := by fun_prop
  have hinv : ContinuousOn (fun p : ℂ × ℂ => (‖p.1 - p.2‖)⁻¹) S :=
    hdist.continuousOn.inv₀ fun p hp => ne_of_gt (hsep p hp)
  have harg : ContinuousOn (fun p  => 1 / ‖p.1 - p.2‖) S := by
    simpa [one_div] using hinv
  have hargNe : ∀ p ∈ S, 1 / ‖p.1 - p.2‖ ∈ ({0} : Set ℝ)ᶜ := by
    grind
  have hlog  :=
    ContinuousOn.comp' Real.continuousOn_log harg hargNe
  have hHsub : S ⊆ U ×ˢ U := by
    grind
  have hH'  := hH.mono hHsub
  have hlim : ContinuousOn lim S := by fun_prop
  have habs  := hlim.abs
  obtain ⟨R₀, hR₀⟩ := hS.bddAbove_image habs
  let R  := max 0 R₀
  have hlimBound p (hp : p ∈ S) : |lim p| ≤ R := by
    have hmem : |lim p| ∈ (fun p  => |lim p|) '' S := ⟨p, hp, rfl⟩
    bound
  let D  := Set.Icc (-B) B
  let T  := Set.Icc (-(R + 1)) (R + 1)
  have hD : IsCompact D := isCompact_Icc
  have hT : IsCompact T := isCompact_Icc
  let E : ℝ × ℝ → ℝ := fun z => Real.exp (z.1 ^ 2 * z.2)
  have hE : Continuous E := by fun_prop
  have hET  := hD.prod hT
  have hUC  := hET.uniformContinuousOn_of_continuous hE.continuousOn
  obtain ⟨δE, hδE, hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
  let ηcov  := min δE 1
  have hηcov  := lt_min hδE one_pos
  have hηcovE : ηcov ≤ δE := min_le_left _ _
  have hηcovOne : ηcov ≤ 1 := min_le_right _ _
  obtain ⟨δ, hδ, hcov⟩ := hcovlim ηcov hηcov
  refine ⟨δ, hδ, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ p hp
  have hpK := hSxy p hp
  have hcovErr  :=
    hcov ε ε' hε hεcut hε' hε'cut p.1 hpK.1 p.2 hpK.2.1 hpK.2.2
  have hgammaD : γ ∈ D := by
    apply abs_le.mp <;> grind
  have hlimD : lim p ∈ T := by
    have hb := abs_le.mp (hlimBound p hp)
    grind
  have hcovD : gaussianCovariance P
      (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
      (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2) ∈ T := by
    have hcovAbs : |gaussianCovariance P
        (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
        (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)| ≤ R + 1 := by
      calc
        _ = |(gaussianCovariance P
              (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
              (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2) - lim p) + lim p| := by
                congr 1
                ring
        _ ≤ R + 1 := (abs_add_le _ _).trans (by linarith [hlimBound p hp, hcovErr.le, hηcovOne])
    exact abs_le.mp hcovAbs
  have hpairDist : dist (γ, lim p) (γ, gaussianCovariance P
      (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
      fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2) < δE := by
    have hsecond : dist (lim p) (gaussianCovariance P
        (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
        fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2) < δE := by
      grind [Real.dist_eq, abs_sub_comm]
    simpa [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using hsecond
  have hEclose := hmod (γ, lim p) (Set.mem_prod.mpr ⟨hgammaD, hlimD⟩)
    (γ, gaussianCovariance P
      (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
      fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)
    (Set.mem_prod.mpr ⟨hgammaD, hcovD⟩) hpairDist
  grind [Real.dist_eq, abs_sub_comm]

end DOZZ.Proofs
