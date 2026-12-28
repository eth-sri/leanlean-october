module

public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Distributions

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (Z : Fin m → Ω → ℝ) (hmem : ∀ i, MemLp (Z i) 2 P)
  (f : Fin m → ℕ → TestFn) (hf : ∀ i n, tsupport (f i n : ℂ → ℝ) ⊆ inversionChart)
  (hlim : ∀ i, Tendsto (fun n => eLpNorm (fun ω => X ω (inversionTest (f i n) (hf i n)) - Z i ω) 2 P) atTop (𝓝 0))

include hX hmem hf hlim

/-- Any family of coupled inverted-test limits is jointly Gaussian with the source circle
family. Thus the mixed law required by regularization uniqueness uses the original coupling. -/
theorem inversionCircle_source_jointly_gaussian {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {q : Fin m → Bool × ℂ × ℝ} :
    IsCenteredJointlyGaussian P  fun ω i =>
      if (q i).1 then Xc ω (q i).2.1 (q i).2.2 else Z i ω  := by
  let  := hX.1
  have hex i := exists_testFn_circleEnergyGap_tendsto_zero (q i).2.1 (q i).2.2
  choose g _hgs _hga hgap using hex
  let F : Fin m → ℕ → TestFn := fun i n =>
    if (q i).1 then g i n else inversionTest (f i n) (hf ..)
  let V : Fin m → Ω → ℝ := fun i ω =>
    if (q i).1 then Xc ω (q i).2.1 (q i).2.2 else Z i ω
  have hv i : MemLp (V i) 2 P := by
    dsimp [V]
    split
    · exact hXc.2.1 _ _
    · exact hmem i
  have hl i : Tendsto (fun n => eLpNorm (fun ω => X ω (F i n) - V i ω) 2 P)
      atTop (𝓝 0) := by
    dsimp [F, V]
    split
    · exact hXc.2.2 _ _ (g i) (hgap i)
    · exact hlim i
  exact centeredJointlyGaussian_of_isGaussianProcess V (by
      apply isGaussianProcess_of_eLpNorm_sub (fun n i ω => X ω (F i n)) V
      · intro n
        exact equatorGFF_test_family_isGaussianProcess X hX _
      · assumption
      assumption) fun i =>
   integral_eq_zero_of_eLpNorm_sub
     (fun n => equatorGFF_test_memLp X hX _) (hv i)
     (fun n => equatorGFF_test_integral X hX _) (hl i)

/-- The measurable transformed circles have the ordinary circle law on every finite family,
with no equality assertion for the two source cutoff profiles at a fixed scale. -/
theorem inversionCircle_fdd_law {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {X' : Ω' → Distr} (hX' : IsEquatorGFF P' X') {Xc' : Ω' → ℂ → ℝ → ℝ} (hXc' : IsCircleAverage P' X' Xc') (q : Fin m → ℂ × ℝ) (hgap : ∀ i, Tendsto (fun n => circleEnergyGap (q i).1 (q i).2 (f i n))
      atTop (𝓝 0)) :
    P.map (fun ω i => Z i ω) = P'.map (fun ω i => Xc' ω (q i).1 (q i).2) := by
  let  := hX.1
  let  := hX'.1
  apply gmc_limit_test_vector_law (fun n ω i => X ω (inversionTest (f i n) (hf ..))) fun n ω i => X' ω (f i n)
  · intro n
    exact (measurable_pi_iff.mpr fun i => (hX.2 _).1).aemeasurable
  · intro n
    exact (measurable_pi_iff.mpr fun i => (hX'.2 _).1).aemeasurable
  · exact AEMeasurable.of_eval fun i => (hmem i).aemeasurable
  · exact AEMeasurable.of_eval fun i => (hXc'.2.1 _ _).aemeasurable
  · intro n
    apply equatorGFF_inversion_local_test_fdd_law <;> assumption
  · intro i
    exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim i)
  · intro i
    exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (hXc'.2.2 _ _ _ (hgap i))

end DOZZ.Proofs
