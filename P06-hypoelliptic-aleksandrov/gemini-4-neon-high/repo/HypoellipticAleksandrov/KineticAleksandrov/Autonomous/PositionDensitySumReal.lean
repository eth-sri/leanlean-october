module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionOverlapSupport
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open ProbabilityTheory
open scoped Classical
open MeasureTheory Set
open scoped ENNReal

variable (nu : Measure Point) (c : Clock)

/-- Support inside a larger observation set transfers the positive Lq norm bound. -/
theorem positionPositiveNorm_restrict_le {X : Type*} [MeasurableSpace X]
    (m : Measure X) (F : X → ℝ≥0∞) (q : ℝ) (hq : 0 < q)
    (E T : Set X) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hs : ∀ᵐ x ∂m, x ∈ E → F x ≠ 0 → x ∈ T) :
    positionPositiveNorm (m.restrict E) q F ≤ positionPositiveNorm (m.restrict T) q F := by
  unfold positionPositiveNorm
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
  rw [← lintegral_indicator hE, ← lintegral_indicator hT]
  apply lintegral_mono_ae
  filter_upwards [hs] with x hx
  by_cases he : x ∈ E
  · rw [indicator_of_mem he]
    by_cases hf : F x = 0
    · rw [hf, ENNReal.zero_rpow_of_pos hq]
      exact zero_le
    · rw [indicator_of_mem (hx he hf)]
  · rw [indicator_of_notMem he]
    exact zero_le

/-- The elapsed tail used on output bin `i` after source bin `j`. -/
def positionOverlapDelay (i j : ℕ) : ℝ := max ((i : ℝ) - (j : ℝ) - 1) 0

/-- Strict future support converts the grid delay to an elapsed-time lower bound. -/
theorem positionOverlapDelay_le (c : Clock) (s x : ℝ) (j i : ℕ) (k ell : ℤ)
    (e z : Point) (he : e ∈ enlargedStartCell c s x j k)
    (hz : z ∈ enlargedStartCell c s x i ell) (ht : e.time < z.time) :
    e.time + positionOverlapDelay i j * c.r ^ 2 ≤ z.time := by
  unfold positionOverlapDelay
  by_cases h : 0 ≤ (i : ℝ) - (j : ℝ) - 1
  · rw [max_eq_left h]
    have heup := (enlargedTimeBin_bounds c.r s e.time j he.1).2
    have hzlo := (enlargedTimeBin_bounds c.r s z.time i hz.1).1
    nlinarith
  · rw [max_eq_right (le_of_not_ge h), zero_mul, add_zero]
    exact ht.le

section
variable (hpush : PushforwardStatement) (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (hc : |c.vbar| = 2 * c.r) (s x : ℝ) (j i : ℕ) (k ell : ℤ) (e : Point) (he : e ∈ enlargedStartCell c s x j k) (hv : e.velocity 0 ∈ c.active)
include hpush hc ell he hv

/-- A source pole obeys the restarted-tail norm bound on any output cell. -/
theorem positionActiveDensity_output_tail
    (q : ℝ) (hq : 0 < q) (K : ℝ≥0∞)
    (htail : positionPositiveNorm
      (volume.restrict {z | e.time + positionOverlapDelay i j * c.r ^ 2 ≤ z.time ∧
        z.velocity 0 ∈ c.active}) q
      (positionActiveDensity hH hLE hlam hLam A c e) ≤ K) :
    positionPositiveNorm (volume.restrict (enlargedOutputCell c s x i ell)) q
      (positionActiveDensity hH hLE hlam hLam A c e) ≤ K := by
  apply LE.le.trans _ htail
  apply positionPositiveNorm_restrict_le volume _ q hq _ _
    (measurableSet_enlargedOutputCell c s x i ell)
    ((isClosed_le continuous_const continuous_time).measurableSet.inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable))
  filter_upwards [positionActiveDensity_support hpush hH hLE hlam hLam A c hc e hv]
    with z hz hcell hnonzero
  have hs := hz hnonzero
  exact ⟨positionOverlapDelay_le c s x j i k ell e z he hcell.1 hs.1, hs.2.1⟩

/-- Cells outside the finite-speed overlap region receive no density contribution. -/
theorem positionActiveDensity_output_zero
    (hno : ¬(j ≤ i ∧ |((ell - k : ℤ) : ℝ)| ≤ 5 * ((i : ℝ) - (j : ℝ) + 1))) :
    ∀ᵐ z ∂volume.restrict (enlargedOutputCell c s x i ell),
      positionActiveDensity hH hLE hlam hLam A c e z = 0 := by
  filter_upwards [ae_restrict_of_ae
    (positionActiveDensity_support hpush hH hLE hlam hLam A c hc e hv),
    ae_restrict_mem (measurableSet_enlargedOutputCell c s x i ell)] with z hz hcell
  by_contra hnonzero
  have hs := hz hnonzero
  apply hno
  exact ⟨positionOverlap_time_index c s x j i k ell e z he hcell.1 hs.1,
    positionOverlap_position_index c s x j i k ell e z he hcell.1 hs.1 hs.2.2⟩

end

/-- The literal exponential delay and finite-speed position overlap kernel. -/
def positionOverlapWeight (c₀ : ℝ) (i j : ℕ) (ell k : ℤ) : ℝ≥0∞ :=
  if j ≤ i ∧ |((ell - k : ℤ) : ℝ)| ≤ 5 * ((i : ℝ) - (j : ℝ) + 1) then
    ENNReal.ofReal (Real.exp (-c₀ * positionOverlapDelay i j)) else 0

section
variable (hpush : PushforwardStatement) (htail : RestartTailStatement) (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (q : ℝ) (hq : 1 < q ∧ q < 3 / 2)
include hpush htail hq

/-- Each starting cell has its mass times the source exponential tail on an output cell. -/
theorem position_source_cell_norm :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (_hc : |c.vbar| = 2 * c.r) (s x : ℝ)
      (nu : Measure Point) [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) →
      ∀ (i j : ℕ) (ell k : ℤ),
      positionPositiveNorm (volume.restrict (enlargedOutputCell c s x i ell)) q
        (positionMixtureDensity hH hLE hlam hLam A c
          (nu.restrict (enlargedStartCell c s x j k))) ≤
        ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
          positionOverlapWeight c₀ i j ell k * nu (enlargedStartCell c s x j k) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := positionActiveDensity_tail hpush htail hH hLE hlam hLam q hq
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c hc s x nu hfinite hnu i j ell k
  let E := enlargedOutputCell c s x i ell
  let B := enlargedStartCell c s x j k
  let F := positionActiveDensity hH hLE hlam hLam A c
  have hF := measurable_positionActiveDensity hH hLE hlam hLam A c
  have hq0 : 0 < q := by linarith [hq.1]
  by_cases hover : j ≤ i ∧ |((ell - k : ℤ) : ℝ)| ≤ 5 * ((i : ℝ) - (j : ℝ) + 1)
  · let K := ENNReal.ofReal (C * Real.exp (-c₀ * positionOverlapDelay i j) *
      c.r ^ (6 / q - 4))
    have hpole : ∀ᵐ e ∂nu.restrict B, positionPositiveNorm (volume.restrict E) q (F e) ≤ K := by
      filter_upwards [ae_restrict_of_ae hnu,
        ae_restrict_mem (measurableSet_enlargedStartCell c s x j k)] with e hv he
      have hdelay : 0 ≤ positionOverlapDelay i j * c.r ^ 2 :=
        mul_nonneg (le_max_right _ _) (sq_nonneg _)
      have h := hd A c e hv (positionOverlapDelay i j * c.r ^ 2) hdelay
      have hexp : -c₀ * (positionOverlapDelay i j * c.r ^ 2) / c.r ^ 2 =
          -c₀ * positionOverlapDelay i j := by field_simp [c.positive.ne']
      rw [hexp] at h
      exact positionActiveDensity_output_tail hpush hH hLE hlam hLam A c hc s x j i k ell
        e he hv q hq0 K h
    have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
      F hF q hq.1 K hpole
    change positionPositiveNorm (volume.restrict E) q
      (positionMixtureDensity hH hLE hlam hLam A c (nu.restrict B)) ≤
        (nu.restrict B) univ * K at hn
    apply hn.trans_eq
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    unfold K positionOverlapWeight
    rw [ite_eq_left hover]
    rw [show C * Real.exp (-c₀ * positionOverlapDelay i j) * c.r ^ (6 / q - 4) =
      (C * c.r ^ (6 / q - 4)) * Real.exp (-c₀ * positionOverlapDelay i j) by ring,
      ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _))]
    exact mul_comm _ _
  · have hpole : ∀ᵐ e ∂nu.restrict B, positionPositiveNorm (volume.restrict E) q (F e) ≤ 0 := by
      filter_upwards [ae_restrict_of_ae hnu,
        ae_restrict_mem (measurableSet_enlargedStartCell c s x j k)] with e hv he
      have hz := positionActiveDensity_output_zero hpush hH hLE hlam hLam A c hc s x j i k ell
        e he hv hover
      unfold positionPositiveNorm
      have hi : (∫⁻ z, F e z ^ q ∂volume.restrict E) = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [hz] with z hz
        simp only [F, hz, ENNReal.zero_rpow_of_pos hq0]
      rw [hi, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]
    have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
      F hF q hq.1 0 hpole
    change positionPositiveNorm (volume.restrict E) q
      (positionMixtureDensity hH hLE hlam hLam A c (nu.restrict B)) ≤
        (nu.restrict B) univ * 0 at hn
    simpa only [positionOverlapWeight, ite_eq_right hover, mul_zero, zero_mul] using hn

/-- The canonical mixture satisfies the source exponential two-index overlap convolution. -/
theorem position_density_convolution_positive :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (_hc : |c.vbar| = 2 * c.r) (s x : ℝ)
      (nu : Measure Point) [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) →
      ∀ (i : ℕ) (ell : ℤ),
      positionPositiveNorm (volume.restrict (enlargedOutputCell c s x i ell)) q
        (positionMixtureDensity hH hLE hlam hLam A c nu) ≤
        ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
          ∑' a : ℕ × ℤ, positionOverlapWeight c₀ i a.1 ell a.2 *
            nu (enlargedStartCell c s x a.1 a.2) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := position_source_cell_norm hpush htail hH hLE hlam hLam q hq
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c hc s x nu hfinite hnu i ell
  have ht := hnu.mono (fun _ h => h.1)
  have hv := hnu.mono (fun _ h => h.2)
  rw [positionMixtureDensity_sum_cells hH hLE hlam hLam A c nu s x ht]
  apply (positionPositiveNorm_tsum (volume.restrict (enlargedOutputCell c s x i ell))
    q hq.1.le
    (fun a : ℕ × ℤ => positionMixtureDensity hH hLE hlam hLam A c
      (nu.restrict (enlargedStartCell c s x a.1 a.2)))
    (fun a : ℕ × ℤ => measurable_positionMixtureDensity hH hLE hlam hLam A c
      (nu.restrict (enlargedStartCell c s x a.1 a.2)))).trans
  calc
    _ ≤ ∑' a : ℕ × ℤ, ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
        positionOverlapWeight c₀ i a.1 ell a.2 * nu (enlargedStartCell c s x a.1 a.2) :=
      ENNReal.tsum_le_tsum (fun a => hd A c hc s x nu hv i a.1 ell a.2)
    _ = _ := by simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left]

end

/-- Include the nonnegative time-bin lattice in the full two-index group. -/
def positionIndexEmbedding (a : ℕ × ℤ) : ℤ × ℤ := ((a.1 : ℤ), a.2)

/-- The source grid embedding is injective. -/
theorem positionIndexEmbedding_injective : Function.Injective positionIndexEmbedding := by
  intro a b h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    change (a.1 : ℤ) = (b.1 : ℤ) at he
    exact_mod_cast he
  · exact congrArg (fun a : ℤ × ℤ => a.2) h

/-- Extend the source starting masses by zero to negative time indices. -/
def positionMassSequence (nu : Measure Point) (c : Clock) (s x : ℝ) (a : ℤ × ℤ) : ℝ≥0∞ :=
  if 0 ≤ a.1 then nu (enlargedStartCell c s x a.1.toNat a.2) else 0

/-- On the source grid the extended mass sequence is exactly the starting-cell mass. -/
theorem positionMassSequence_embed (s x : ℝ) (a : ℕ × ℤ) :
    positionMassSequence nu c s x (positionIndexEmbedding a) =
      nu (enlargedStartCell c s x a.1 a.2) := by
  simp only [positionMassSequence, positionIndexEmbedding, Int.natCast_nonneg,
    ite_true, Int.toNat_natCast]

/-- The extension by zero preserves the q-power sum of the starting masses. -/
theorem positionMassSequence_power_sum (s x q : ℝ)
    (hq : 0 < q) :
    (∑' a : ℤ × ℤ, positionMassSequence nu c s x a ^ q) =
      ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod',
    tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  have hpos : (∑' n : ℕ, ∑' k : ℤ, positionMassSequence nu c s x ((n : ℤ), k) ^ q) =
      ∑' n : ℕ, ∑' k : ℤ, nu (enlargedStartCell c s x n k) ^ q := by
    simp only [positionMassSequence, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  have hneg : (∑' n : ℕ, ∑' k : ℤ,
      positionMassSequence nu c s x (-((n : ℤ) + 1), k) ^ q) = 0 := by
    have hn (n : ℕ) : ¬(0 ≤ -((n : ℤ) + 1)) := by omega
    simp only [positionMassSequence, hn, ite_false, ENNReal.zero_rpow_of_pos hq, tsum_zero]
  rw [hpos, hneg, add_zero]

/-- The source overlap weight is bounded by the same summable two-index majorant. -/
theorem positionOverlapWeight_le (c₀ : ℝ) (hc₀ : 0 < c₀) (i j : ℕ) (ell k : ℤ) :
    positionOverlapWeight c₀ i j ell k ≤ ENNReal.ofReal (Real.exp (2 * c₀)) *
      ENNReal.ofReal (positionYoungKernel (c₀ / 12)
        (positionIndexEmbedding (i, ell) - positionIndexEmbedding (j, k))) := by
  unfold positionOverlapWeight
  split
  · rename_i hover
    have hj : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hover.1
    have hh := sub_nonneg.mpr hj
    have h := position_overlap_majorant c₀ ((i : ℝ) - (j : ℝ))
      ((ell - k : ℤ) : ℝ) hc₀ hh hover.2
    apply (ENNReal.ofReal_le_ofReal h).trans_eq
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [positionYoungKernel, positionIndexEmbedding, Prod.fst_sub, Prod.snd_sub,
      Int.cast_sub, Int.cast_natCast]
  · exact zero_le

/-- Young's inequality in the source-index rather than displacement-index convention. -/
theorem position_two_index_young_source (w a : ℤ × ℤ → ℝ≥0∞) (q : ℝ) (hq : 1 < q) :
    (∑' g, (∑' h, w (g - h) * a h) ^ q) ≤
      (∑' h, w h) ^ q * ∑' g, a g ^ q := by
  have he (g : ℤ × ℤ) : (∑' h, w (g - h) * a h) =
      ∑' h, w h * a (g - h) := by
    have h := (Equiv.subLeft g).tsum_eq (fun h => w (g - h) * a h)
    simpa using h.symm
  simp_rw [he]
  exact position_two_index_young w a q hq

/-- The source overlap q-power sum is bounded by the starting-mass q-power sum. -/
theorem position_overlap_power_sum (c₀ : ℝ) (hc₀ : 0 < c₀)
    (nu : Measure Point) (c : Clock) (s x q : ℝ) (hq : 1 < q) :
    (∑' b : ℕ × ℤ, (∑' a : ℕ × ℤ,
      positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
        nu (enlargedStartCell c s x a.1 a.2)) ^ q) ≤
      (ENNReal.ofReal (Real.exp (2 * c₀)) *
        ∑' h, ENNReal.ofReal (positionYoungKernel (c₀ / 12) h)) ^ q *
      ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
  let w := fun h => ENNReal.ofReal (positionYoungKernel (c₀ / 12) h)
  let a := positionMassSequence nu c s x
  let D := ENNReal.ofReal (Real.exp (2 * c₀))
  have hcell (b : ℕ × ℤ) : (∑' z : ℕ × ℤ,
      positionOverlapWeight c₀ b.1 z.1 b.2 z.2 *
        nu (enlargedStartCell c s x z.1 z.2)) ≤
      D * ∑' h, w (positionIndexEmbedding b - h) * a h := by
    calc
      _ ≤ ∑' z : ℕ × ℤ, D * w (positionIndexEmbedding b - positionIndexEmbedding z) *
          a (positionIndexEmbedding z) := by
        apply ENNReal.tsum_le_tsum
        intro z
        change _ ≤ D * w (positionIndexEmbedding b - positionIndexEmbedding z) *
          positionMassSequence nu c s x (positionIndexEmbedding z)
        rw [positionMassSequence_embed]
        exact mul_le_mul_left (positionOverlapWeight_le c₀ hc₀ b.1 z.1 b.2 z.2) _
      _ = D * ∑' z : ℕ × ℤ,
          w (positionIndexEmbedding b - positionIndexEmbedding z) *
            a (positionIndexEmbedding z) := by
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        positionIndexEmbedding_injective
        (fun h => w (positionIndexEmbedding b - h) * a h)) D
  calc
    _ ≤ ∑' b : ℕ × ℤ, (D * ∑' h, w (positionIndexEmbedding b - h) * a h) ^ q :=
      ENNReal.tsum_le_tsum (fun b => ENNReal.rpow_le_rpow (hcell b) (by linarith))
    _ = D ^ q * ∑' b : ℕ × ℤ,
        (∑' h, w (positionIndexEmbedding b - h) * a h) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]
      rw [ENNReal.tsum_mul_left]
    _ ≤ D ^ q * ∑' g, (∑' h, w (g - h) * a h) ^ q :=
      mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        positionIndexEmbedding_injective (fun g => (∑' h, w (g - h) * a h) ^ q)) _
    _ ≤ D ^ q * ((∑' h, w h) ^ q * ∑' g, a g ^ q) :=
      mul_le_mul_right (position_two_index_young_source w a q hq) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q),
        positionMassSequence_power_sum nu c s x q (by linarith)]

/-- Raising the positive norm to its exponent recovers the power integral. -/
theorem positionPositiveNorm_rpow {X : Type*} [MeasurableSpace X]
    (m : Measure X) (q : ℝ) (hq : 0 < q) (f : X → ℝ≥0∞) :
    positionPositiveNorm m q f ^ q = ∫⁻ z, f z ^ q ∂m := by
  rw [positionPositiveNorm, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

section
variable (c : Clock) (s x : ℝ)

/-- The output cells partition the region after the grid origin in the active interval. -/
theorem enlargedOutputCell_iUnion :
    (⋃ a : ℕ × ℤ, enlargedOutputCell c s x a.1 a.2) =
      {p | s ≤ p.time ∧ p.velocity 0 ∈ c.active} := by
  unfold enlargedOutputCell
  rw [← iUnion_inter, enlargedStartCell_iUnion]
  rfl

/-- The output-cell partition is pairwise disjoint. -/
theorem enlargedOutputCell_pairwiseDisjoint :
    Pairwise (fun a b : ℕ × ℤ =>
      Disjoint (enlargedOutputCell c s x a.1 a.2) (enlargedOutputCell c s x b.1 b.2)) := by
  intro a b hab
  exact (enlargedStartCell_pairwiseDisjoint c s x hab).mono inter_subset_left inter_subset_left

end

section
variable (hpush : PushforwardStatement) (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (hc : |c.vbar| = 2 * c.r) (nu : Measure Point)
include hpush hc

/-- A mixture started after the origin stays after the origin in the active interval. -/
theorem positionMixtureDensity_support [SFinite nu] (s : ℝ)
    (hnu : ∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) :
    ∀ᵐ z ∂(volume : Measure Point),
      positionMixtureDensity hH hLE hlam hLam A c nu z ≠ 0 →
        s ≤ z.time ∧ z.velocity 0 ∈ c.active := by
  have hm := measurable_positionMixtureDensity hH hLE hlam hLam A c nu
  apply (ae_withDensity_iff hm).mp
  rw [withDensity_positionMixtureDensity hpush hH hLE hlam hLam]
  have hS : MeasurableSet {z : Point | s ≤ z.time ∧ z.velocity 0 ∈ c.active} :=
    (measurableSet_Ici.preimage continuous_time.measurable).inter
      (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Measure.ae_comp_of_ae_ae hS
  filter_upwards [hnu] with e he
  rw [← withDensity_positionActiveDensity hpush hH hLE hlam hLam]
  apply (ae_withDensity_iff ((measurable_positionActiveDensity hH hLE hlam hLam A c).comp
    (measurable_const.prodMk measurable_id))).mpr
  filter_upwards [positionActiveDensity_support hpush hH hLE hlam hLam A c hc e he.2]
    with z hz hnonzero
  exact ⟨he.1.trans (hz hnonzero).1.le, (hz hnonzero).2.1⟩

/-- Summing output-cell q-power norms recovers the full density power integral. -/
theorem positionMixtureDensity_power_partition [SFinite nu] (s x q : ℝ) (hq : 0 < q)
    (hnu : ∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) :
    (∫⁻ z, positionMixtureDensity hH hLE hlam hLam A c nu z ^ q ∂volume) =
      ∑' a : ℕ × ℤ,
        positionPositiveNorm (volume.restrict (enlargedOutputCell c s x a.1 a.2)) q
          (positionMixtureDensity hH hLE hlam hLam A c nu) ^ q := by
  let F := positionMixtureDensity hH hLE hlam hLam A c nu
  let U := {z : Point | s ≤ z.time ∧ z.velocity 0 ∈ c.active}
  have hU : MeasurableSet U := (measurableSet_Ici.preimage continuous_time.measurable).inter
    (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
  have he : (∫⁻ z, F z ^ q ∂volume) = ∫⁻ z in U, F z ^ q ∂volume := by
    rw [← lintegral_indicator hU]
    apply lintegral_congr_ae
    filter_upwards [positionMixtureDensity_support hpush hH hLE hlam hLam A c hc nu s hnu]
      with z hz
    by_cases h : z ∈ U
    · simp only [indicator_of_mem h]
    · have hf : F z = 0 := by by_contra hn; exact h (hz hn)
      simp only [indicator_of_notMem h, hf, ENNReal.zero_rpow_of_pos hq]
  rw [he]
  dsimp only [U]
  rw [← enlargedOutputCell_iUnion c s x,
    lintegral_iUnion (fun a : ℕ × ℤ => measurableSet_enlargedOutputCell c s x a.1 a.2)
      (enlargedOutputCell_pairwiseDisjoint c s x)]
  apply tsum_congr
  intro a
  exact (positionPositiveNorm_rpow _ q hq F).symm

end

/-- The starting-cell masses sum to the total starting mass. -/
theorem enlargedStartCell_mass_sum (s x : ℝ)
    (hnu : ∀ᵐ e ∂nu, s ≤ e.time) :
    (∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2)) = nu univ := by
  have h := congrArg (fun m : Measure Point => m univ)
    (enlargedStartCell_measure_sum nu c s x hnu)
  simpa using h.symm

/-- A finite starting measure has a finite q-power sum, bounded by its total mass to q. -/
theorem enlargedStartCell_power_sum_le (s x q : ℝ)
    (hq : 1 ≤ q) (hnu : ∀ᵐ e ∂nu, s ≤ e.time) :
    (∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q) ≤ (nu univ) ^ q := by
  calc
    _ ≤ ∑' a : ℕ × ℤ, (nu univ) ^ (q - 1) *
        nu (enlargedStartCell c s x a.1 a.2) := by
      apply ENNReal.tsum_le_tsum
      intro a
      rw [← position_rpow_sub_one_mul _ q hq]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono (subset_univ _))
        (sub_nonneg.mpr hq)) _
    _ = (nu univ) ^ (q - 1) * nu univ := by
      rw [ENNReal.tsum_mul_left, enlargedStartCell_mass_sum nu c s x hnu]
    _ = _ := position_rpow_sub_one_mul _ q hq

/-- The overlap convolution gives the source global density power bound. -/
theorem position_density_power_sum (hpush : PushforwardStatement)
    (htail : RestartTailStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (_hc : |c.vbar| = 2 * c.r) (s x : ℝ)
      (nu : Measure Point) [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) →
      (∫⁻ z, positionMixtureDensity hH hLE hlam hLam A c nu z ^ q ∂volume) ≤
        ENNReal.ofReal (C * c.r ^ (6 - 4 * q)) *
          ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
  obtain ⟨C, c₀, hC, hc₀, hd⟩ :=
    position_density_convolution_positive hpush htail hH hLE hlam hLam q hq
  let W := ∑' h, positionYoungKernel (c₀ / 12) h
  have hs := positionYoungKernel_summable (c₀ / 12) (by linarith)
  have hw (h : ℤ × ℤ) : 0 ≤ positionYoungKernel (c₀ / 12) h :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hW : 0 < W := hs.tsum_pos (fun _ => hw _) (0, 0) (by
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hWe := (ENNReal.ofReal_tsum_of_nonneg hw hs).symm
  let D := C * Real.exp (2 * c₀) * W
  have hD : 0 < D := mul_pos (mul_pos hC (Real.exp_pos _)) hW
  refine ⟨D ^ q, Real.rpow_pos_of_pos hD q, ?_⟩
  intro A c hc s x nu hfinite hnu
  have hq0 : 0 < q := by linarith [hq.1]
  rw [positionMixtureDensity_power_partition hpush hH hLE hlam hLam A c hc nu s x q hq0 hnu]
  calc
    _ ≤ ∑' b : ℕ × ℤ, (ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
        ∑' a : ℕ × ℤ, positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
          nu (enlargedStartCell c s x a.1 a.2)) ^ q :=
      ENNReal.tsum_le_tsum (fun b => ENNReal.rpow_le_rpow
        (hd A c hc s x nu hnu b.1 b.2) hq0.le)
    _ = ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
        ∑' b : ℕ × ℤ, (∑' a : ℕ × ℤ, positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
          nu (enlargedStartCell c s x a.1 a.2)) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
        ((ENNReal.ofReal (Real.exp (2 * c₀)) * ENNReal.ofReal W) ^ q *
          ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q) := by
      rw [← hWe]
      exact mul_le_mul_right (position_overlap_power_sum c₀ hc₀ nu c s x q hq.1) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)),
        ENNReal.ofReal_rpow_of_pos
          (mul_pos (mul_pos hC (Real.rpow_pos_of_pos c.positive _))
            (mul_pos (Real.exp_pos _) hW))]
      congr 2
      have hbase : C * c.r ^ (6 / q - 4) * (Real.exp (2 * c₀) * W) =
          D * c.r ^ (6 / q - 4) := by dsimp [D]; ring
      rw [hbase, Real.mul_rpow hD.le (Real.rpow_nonneg c.positive.le _),
        ← Real.rpow_mul c.positive.le]
      congr 2
      field_simp

/-- A finite measure's positive density is finite almost everywhere. -/
theorem position_density_finite {X : Type*} [MeasurableSpace X]
    (m mu : Measure X) [IsFiniteMeasure mu] (F : X → ℝ≥0∞) (hF : Measurable F)
    (hd : m.withDensity F = mu) : ∀ᵐ x ∂m, F x ≠ ⊤ := by
  have hi : (∫⁻ x, F x ∂m) ≠ ⊤ := by
    have he : (m.withDensity F) univ = ∫⁻ x, F x ∂m := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← he, hd]
    exact measure_ne_top _ _
  exact (ae_lt_top hF hi).mono (fun _ h => h.ne)

/-- The real representative has exactly the original positive density and power integral. -/
theorem position_density_real {X : Type*} [MeasurableSpace X]
    (m mu : Measure X) [IsFiniteMeasure mu] (F : X → ℝ≥0∞) (hF : Measurable F)
    (hd : m.withDensity F = mu) (q : ℝ) :
    Measurable (fun x => (F x).toReal) ∧ (∀ x, 0 ≤ (F x).toReal) ∧
      mu = m.withDensity (fun x => ENNReal.ofReal (F x).toReal) ∧
      (∫⁻ x, ‖(F x).toReal‖ₑ ^ q ∂m) = ∫⁻ x, F x ^ q ∂m := by
  have hf := position_density_finite m mu F hF hd
  refine ⟨hF.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [← hd]
    apply withDensity_congr_ae
    exact hf.mono (fun _ h => (ENNReal.ofReal_toReal h).symm)
  · apply lintegral_congr_ae
    filter_upwards [hf] with x hx
    rw [Real.enorm_toReal hx]

/-- The actual active mixture has a real density with precisely the source power bound. -/
theorem position_density_sum (hpush : PushforwardStatement) (htail : RestartTailStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (_hc : |c.vbar| = 2 * c.r) (s x : ℝ)
      (nu : Measure Point) [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        enlargedActiveGreen hH hLE hlam hLam A c nu =
          volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (∫⁻ z, ‖G z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal (C * c.r ^ (6 - 4 * q)) *
          ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
  obtain ⟨C, hC, hd⟩ := position_density_power_sum hpush htail hH hLE hlam hLam q hq
  refine ⟨C, hC, ?_⟩
  intro A c hc s x nu hfinite hnu
  have hq0 : 0 < q := by linarith [hq.1]
  let F := positionMixtureDensity hH hLE hlam hLam A c nu
  have hF := measurable_positionMixtureDensity hH hLE hlam hLam A c nu
  have hm := withDensity_positionMixtureDensity hpush hH hLE hlam hLam A c nu
  have : IsFiniteMeasure (enlargedActiveGreen hH hLE hlam hLam A c nu) := by
    unfold enlargedActiveGreen
    infer_instance
  obtain ⟨hG, hG0, hGd, hGi⟩ := position_density_real volume
    (enlargedActiveGreen hH hLE hlam hLam A c nu) F hF hm q
  have hbound := hd A c hc s x nu hnu
  have hsum := enlargedStartCell_power_sum_le nu c s x q hq.1.le
    (hnu.mono (fun _ h => h.1))
  have hsumfinite : (∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q) < ⊤ :=
    hsum.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith [hq.1]) (measure_ne_top _ _))
  have hi : (∫⁻ z, ‖(F z).toReal‖ₑ ^ q ∂volume) < ⊤ := by
    rw [hGi]
    exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsumfinite)
  refine ⟨fun z => (F z).toReal, hG, hG0, hGd, ?_, ?_⟩
  · change eLpNorm (fun z => (F z).toReal) (ENNReal.ofReal q) volume < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal 
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) ENNReal.ofReal_ne_top
      hG.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hi.ne
  · rwa [hGi]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
