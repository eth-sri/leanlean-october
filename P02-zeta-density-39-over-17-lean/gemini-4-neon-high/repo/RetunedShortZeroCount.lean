module
public import RetunedLongMeanCover
public import QuadraticPolynomialCount
public import DensityWindowBudgets
public import MathCollab.Density.Stronger.ConditionalDensity

@[expose] public section

open Real Complex Filter MeasureTheory Finset Set
open scoped BigOperators Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Montgomery.RationalMoment.RightDetector
open MathCollab.Density.Stronger MathCollab.Density GuthMaynard.Improvement

/-- The actual analytic-multiplicity subset detected by the retuned short family. -/
def smoothShortZeroFinset (η σ a δ T : ℝ) : Finset ℂ := by
  classical
  exact (zetaZeroFinset σ T (2*T)).filter (fun ρ =>
    ∃ q ∈ smoothPoweredIndices a δ T,
      (smoothPoweredFamilyScale q:ℝ)^σ*T^(-2*η) ≤
        ‖detectingPolynomial (smoothPoweredFamilyScale q)
          (smoothPoweredFamilyCoefficient η a δ T q) ρ.im‖)

def smoothShortZeroCount (η σ a δ T : ℝ) : ℕ :=
  ∑ ρ ∈ smoothShortZeroFinset η σ a δ T, zetaMultiplicity ρ

theorem smoothShortZeroFinset_subset (η σ a δ T : ℝ) :
    smoothShortZeroFinset η σ a δ T ⊆ zetaZeroFinset σ T (2*T) := by
  classical
  exact filter_subset _ _

theorem smoothShortZeroCount_of_eventually_poly_bound {σ a η Kloss C : ℝ}
    (hσ : 1/2 < σ) (hη : 0 < η) (hC : 0 < C) (δ : ℝ)
    (hadm : ∀ᶠ T : ℝ in atTop, ∀ q ∈ smoothPoweredIndices a δ T,
      T^a ≤ (smoothPoweredFamilyScale q:ℝ) ∧
      (smoothPoweredFamilyScale q:ℝ) ≤ (2:ℝ)^(smoothPowerBound a δ)*T^(smoothingExponent a) ∧
      (∀ n, ‖smoothPoweredFamilyCoefficient η a δ T q n‖ ≤ 1))
    (hJev : ∀ᶠ T : ℝ in atTop,
      ((smoothPoweredIndices a δ T).card:ℝ) ≤ (144*(smoothPowerBound a δ:ℝ)^2)*(Real.log T)^2)
    (hquad : ∀ᶠ T : ℝ in atTop, ∀ N t₀ : ℝ, T^a ≤ N → N ≤ T^(3*a/2+η) →
      ∀ b : ℕ → ℂ, (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*η) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(3*a*(1-σ)+Kloss*η)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ T : ℝ in atTop,
      (smoothShortZeroCount η σ a δ T:ℝ) ≤ C'*T^(3*a*(1-σ)+(Kloss+1)*η) := by
  classical
  obtain ⟨Cb,hCb,hlocal⟩ := zeta_local_multiplicity_bound
  let K := smoothPowerBound a δ
  let D : ℝ := 144*(K:ℝ)^2
  have hD : 0 ≤ D := by positivity
  refine ⟨1+4*Cb*D*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hquad,hadm,hJev,
    (tendsto_rpow_atTop hη).eventually_ge_atTop ((2:ℝ)^K),
    log_pow_eventually_le_rpow 3 hη] with T hT hq hadmT hJ hconst hlogloss
  have hTp : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogs : Real.log (2*T) ≤ 2*Real.log T := by
    rw [Real.log_mul (by norm_num) hTp.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hT]
  let S := smoothShortZeroFinset η σ a δ T
  have hbin (k : ℤ) : (∑ ρ ∈ S.filter (fun ρ => ordinateBin ρ=k), (zetaMultiplicity ρ:ℝ)) ≤
      Cb*Real.log (2*T) :=
    (sum_le_sum_of_subset_of_nonneg (fun ρ hρ =>
      mem_filter.mpr ⟨smoothShortZeroFinset_subset η σ a δ T (mem_filter.mp hρ).1,(mem_filter.mp hρ).2⟩)
      (fun _ _ _ => by positivity)).trans (hlocal σ T hσ.le hT k)
  obtain ⟨R,hR,hcard,hsep,hrestore⟩ := weighted_separated_extraction S
    (fun ρ => (zetaMultiplicity ρ:ℝ)) (by have : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith); positivity) hbin
  let W := R.image Complex.im
  let J := smoothPoweredIndices a δ T
  let Wj := fun q => W.filter (fun t =>
    (smoothPoweredFamilyScale q:ℝ)^σ*T^(-2*η) ≤
      ‖detectingPolynomial (smoothPoweredFamilyScale q) (smoothPoweredFamilyCoefficient η a δ T q) t‖)
  have hWloc : ∀ t ∈ W, t ∈ Icc T (T+T) := fun t ht => by
    obtain ⟨ρ,hρ,rfl⟩ := mem_image.mp ht
    obtain ⟨_,_,hlo,hhi⟩ := mem_zetaZeroFinset.mp (smoothShortZeroFinset_subset η σ a δ T (hR hρ))
    exact ⟨hlo,by linarith⟩
  have hper : ∀ q ∈ J, ((Wj q).card:ℝ) ≤ C*T^(3*a*(1-σ)+Kloss*η) := fun q hmem => by
    obtain ⟨hlo,hhi,hcoeff⟩ := hadmT q hmem
    have hu : (smoothPoweredFamilyScale q:ℝ) ≤ T^(3*a/2+η) := by
      calc _ ≤ (2:ℝ)^K*T^(smoothingExponent a) := hhi
        _ ≤ T^η*T^(smoothingExponent a) := mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = _ := by rw [← Real.rpow_add hTp]; unfold smoothingExponent; congr 1; ring
    exact hq (smoothPoweredFamilyScale q:ℝ) T hlo hu (smoothPoweredFamilyCoefficient η a δ T q)
      (fun n _ => hcoeff n) (Wj q)
      (fun t ht => hWloc t (mem_filter.mp ht).1)
      (fun t ht u hu hne => hsep t (mem_filter.mp ht).1 u (mem_filter.mp hu).1 hne)
      (fun t ht => by simpa only [← detectingPolynomial_eq_boundedPolynomial] using (mem_filter.mp ht).2)
  have hcover : W ⊆ J.biUnion Wj := fun t ht => by
    obtain ⟨ρ,hρ,rfl⟩ := mem_image.mp ht
    obtain ⟨q,hq,hl⟩ := (mem_filter.mp (hR hρ)).2
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_image.mpr ⟨ρ,hρ,rfl⟩,hl⟩⟩
  have hWcard : (W.card:ℝ) ≤ (J.card:ℝ)*(C*T^(3*a*(1-σ)+Kloss*η)) := by
    calc _ ≤ ∑ q ∈ J, ((Wj q).card:ℝ) := by exact_mod_cast (Finset.card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ _q ∈ J, C*T^(3*a*(1-σ)+Kloss*η) := sum_le_sum hper
      _ = _ := by simp
  have hrestore' : (smoothShortZeroCount η σ a δ T:ℝ) ≤ 2*(Cb*Real.log (2*T))*(W.card:ℝ) := by
    rw [← hcard] at hrestore; simpa only [smoothShortZeroCount,Nat.cast_sum,S,W] using hrestore
  have hWcard' := hWcard.trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  calc _ ≤ 2*(Cb*Real.log (2*T))*(W.card:ℝ) := hrestore'
    _ ≤ 2*(Cb*(2*Real.log T))*((D*(Real.log T)^2)*(C*T^(3*a*(1-σ)+Kloss*η))) := by gcongr
    _ = (4*Cb*D*C)*((Real.log T)^3*T^(3*a*(1-σ)+Kloss*η)) := by ring
    _ ≤ (4*Cb*D*C)*(T^η*T^(3*a*(1-σ)+Kloss*η)) := by gcongr
    _ = (4*Cb*D*C)*T^(3*a*(1-σ)+(Kloss+1)*η) := by rw [← Real.rpow_add hTp]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem smoothShortZeroCount_bound {σ a η : ℝ}
    (hw : QuadraticWindow σ a) (hη : 0 < η)
    (hηa : η ≤ (1-3*a/2)/2) (hηg : 9*η < a*(4*σ-3)) (δ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (smoothShortZeroCount η σ a δ T:ℝ) ≤ C*T^(3*a*(1-σ)+52*η) := by
  obtain ⟨C,hC,hquad⟩ := quadratic_polynomial_count_loss hw hη hηa hηg
  simpa only [show (51:ℝ)+1 = 52 by norm_num] using
    smoothShortZeroCount_of_eventually_poly_bound (Kloss := 51) hw.sigma_low hη hC δ
      ((smoothPoweredFamily_admissible hw hη δ).mono fun _ h q hq =>
        let ⟨h1,h2,_,h4⟩ := h q hq; ⟨h1,h2,h4⟩)
      (smoothPoweredIndices_card_eventually hw δ) hquad

end Montgomery.RationalMoment.RightDetector
