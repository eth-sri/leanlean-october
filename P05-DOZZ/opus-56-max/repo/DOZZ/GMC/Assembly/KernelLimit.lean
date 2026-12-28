module

public import DOZZ.GMC.Assembly.KernelTail
public import DOZZ.GMC.Construction.BarrierCauchyFiniteKernel
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Reindexing a finite family preserves centered joint Gaussianity. -/
theorem centeredJointlyGaussian_reindex {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ι] {P : Measure Ω} (e : κ ≃ ι) {Z : Ω → ι → ℝ} (hZ : DOZZ.IsCenteredJointlyGaussian P Z) :
    DOZZ.IsCenteredJointlyGaussian P  fun ω k => Z ω (e k)  := by
  refine ⟨hZ.1, ?_, ?_⟩
  · intro k
    exact hZ.2.1 _
  · intro a
    let b (i : ι) := a (e.symm i)
    have hsum ω :
         _  = ∑ i, b i * Z ω i := (e.symm.sum_comp fun k => a k * Z ω (e k)).symm.trans (by grind)
    have hsumFun  := funext hsum
    obtain ⟨v, hmap⟩ := (hZ.2.2 b).2
    refine ⟨hsumFun ▸ (hZ.2.2 b).1, v, ?_⟩
    grind

end DOZZ.Proofs

namespace DOZZ.Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Set ℂ} {dens : ℂ → ℝ}
  {Y : Ω → ℝ → ℂ → ℝ} {ε₀ : ℝ} {ι : Type*} (k₀ : ℕ)
  (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (m : ℕ) [Fintype ι]
  (hk₀cut : Real.exp (-(k₀ : ℝ)) ≤ ε₀)

include hY in
/-- An admissible regularization is jointly Gaussian along any finite family of admissible
cutoffs and points, indexed by an arbitrary finite type. -/
theorem admissible_isCenteredJointlyGaussian_fintype {q : ι → ℝ × ℂ} (hq : ∀ i, 0 < (q i).1 ∧ (q i).1 ≤ ε₀) :
    IsCenteredJointlyGaussian P  fun ω i => Y ω (q i).1 (q i).2  := by
  let e := Fintype.equivFin ι
  have h2 := Proofs.centeredJointlyGaussian_reindex e (hY.gaussian _ (fun j => q (e.symm j)) fun j => hq _)
  grind

/-- Number of coarse barrier coordinates for two roots between levels `k₀` and `m`. -/
def pairCoarseCount (k₀ m : ℕ) : ℕ := (m + 1 - k₀) * 2

/-- The integer scale of a coarse barrier coordinate. -/
def pairCoarseScale (k₀ m : ℕ) (i : Fin (pairCoarseCount k₀ m)) : ℕ :=
  k₀ + ((finProdFinEquiv.symm i).1 : ℕ)

/-- The root carrying a coarse barrier coordinate. -/
def pairCoarseCenter (k₀ m : ℕ) (p : ℂ × ℂ) (i : Fin (pairCoarseCount k₀ m)) : ℂ :=
  if (finProdFinEquiv.symm i).2 = 0 then p.1 else p.2

theorem pairCoarseScale_ge (i : Fin (pairCoarseCount k₀ m)) :
    k₀ ≤ pairCoarseScale k₀ m i := Nat.le_add_right _ _

theorem pairCoarseCenter_mem (k₀ m : ℕ) (p : ℂ × ℂ) (K : Set ℂ) (hp : p ∈ K ×ˢ K)
    (i : Fin (pairCoarseCount k₀ m)) : pairCoarseCenter k₀ m p i ∈ K := by
  unfold pairCoarseCenter
  grind

/-- The level-`m` barrier at both roots is the finite coarse rectangle. -/
theorem pair_barrier_iff {Ω : Type*} (Y : Ω → ℝ → ℂ → ℝ) (a : ℝ) (k₀ m : ℕ) (ω : Ω)
    (p : ℂ × ℂ) :
     (ω, p.1) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ m ∧
        (ω, p.2) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ m  ↔
      ∀ i, Y ω (Real.exp (- pairCoarseScale k₀ m i )) (pairCoarseCenter k₀ m p i) ≤
        a *  pairCoarseScale k₀ m i  := by
  constructor
  · rintro ⟨hx, hy⟩ i
    have hge := pairCoarseScale_ge k₀ m i
    have hle : ((pairCoarseScale k₀ m i : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast  by
          unfold pairCoarseScale
          omega 
    unfold pairCoarseCenter
    split_ifs
    · exact hx _ hge hle
    · exact hy _ hge hle
  · intro h
    have hcoord (k : ℕ) (hk₀ : k₀ ≤ k) (hkm : k ≤ m) (c : Fin 2) :
        Y ω (Real.exp (-k)) (if c = 0 then p.1 else p.2) ≤ a * k := by
      have hlt : k - k₀ < m + 1 - k₀ := by omega
      let i  := finProdFinEquiv (⟨k - k₀, hlt⟩, c)
      have hi := h i
      have hsymm : finProdFinEquiv.symm i = (⟨k - k₀, hlt⟩, c) := by
        grind
      simp_all [pairCoarseScale, pairCoarseCenter]
    refine ⟨fun k hk₀ hkm => ?_, fun k hk₀ hkm => ?_⟩
    · simp_all
    simp_all

/-- The rectangle indicator of a measurable finite family is measurable. -/
theorem gaussianRectangleIndicator_measurable {Z : Ω → ι → ℝ} (hZ : ∀ i, Measurable  fun ω => Z ω i ) (b c : ι → ℝ) :
    Measurable (Proofs.gaussianRectangleIndicator Z b c) := by
  classical
  exact Measurable.ite (by measurability) measurable_const measurable_const

include hY hk₀cut in
/-- The finite-barrier kernel of two roots is the Wick covariance factor times a shifted Gaussian
rectangle probability. -/
theorem finiteBarrierPairKernel_eq_rectangle [IsProbabilityMeasure P] (g a : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hεcut : ε ≤ ε₀) (hδ : 0 < δ) (hδcut : δ ≤ ε₀) (p : ℂ × ℂ) :
    Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m ε δ p.1 p.2
        true true =
      ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
          (fun ω => Y ω ε p.1) (fun ω => Y ω δ p.2)) *
        ∫ ω, Proofs.gaussianRectangleIndicator
          (fun ω i => Y ω (Real.exp (-(pairCoarseScale k₀ m i)))
            (pairCoarseCenter k₀ m p i))
          (fun i => a * (pairCoarseScale k₀ m i))
          (fun i => g * gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(pairCoarseScale k₀ m i)))
                (pairCoarseCenter k₀ m p i)) (fun ω => Y ω ε p.1) +
            g * gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(pairCoarseScale k₀ m i)))
                (pairCoarseCenter k₀ m p i)) (fun ω => Y ω δ p.2)) ω ∂P) := by
  classical
  let n := pairCoarseCount k₀ m
  let scale := pairCoarseScale k₀ m
  let center := pairCoarseCenter k₀ m p
  let tup (i : Fin n ⊕ Bool) := match i with
                                | .inl j => (Real.exp (-(scale j)), center j)
                                | .inr false => (ε, p.1)
                                | .inr true => (δ, p.2)
  let V : Ω → Fin n ⊕ Bool → ℝ := fun ω i => Y ω (tup i).1 (tup i).2
  have hscalecut j : Real.exp (-(scale j)) ≤ ε₀ := by
    have hge : k₀ ≤ (scale j : ℝ) := by exact_mod_cast pairCoarseScale_ge ..
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut
  let barrier (j : Fin n) := a * (scale j)
  let Z : Ω → Fin n → ℝ := fun ω j => Y ω (Real.exp (-(scale j : ℝ))) (center j)
  let shift (j : Fin n) := g * gaussianCovariance P (fun ω => Z ω j) (fun ω => Y ω ε p.1) +
                             g * gaussianCovariance P (fun ω => Z ω j) fun ω => Y ω δ p.2
  have hZmeas j : Measurable (fun ω => Z ω j) :=
    admissible_field_measurable_sample hY ..
  rw [show Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m ε δ p.1 p.2
      true true =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (g * V ω (.inr false) - g ^ 2 / 2 *
          gaussianVariance P fun ω => V ω (.inr false))) *
        ENNReal.ofReal (Real.exp (g * V ω (.inr true) - g ^ 2 / 2 *
          gaussianVariance P fun ω => V ω (.inr true))) *
        Set.indicator _
          _ _ ∂P by
      apply lintegral_congr
      intro ω
      rw [show ∀ u v w z : ℝ≥0∞, u * v * w * z = u * v * (w * z) from
        fun u v w z => by ring, show Set.indicator .. *
          Set.indicator .. =
          Set.indicator {z  | ∀ i, z (Sum.inl i) ≤ barrier i}
            (fun _ => (1 : ℝ≥0∞)) (V ω) by
          by_cases hbar : ∀ i, V ω (Sum.inl i) ≤ barrier i
          · have hboth := (pair_barrier_iff ..).mpr hbar
            simp_all
          · rw [Set.indicator_of_notMem (show V ω ∉ {z : Fin n ⊕ Bool → ℝ |
                ∀ i, z (Sum.inl i) ≤ barrier i} from hbar)]
            have hnot : ¬ ((ω, p.1) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ m ∧
                (ω, p.2) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ m) :=
              fun h => hbar ((pair_barrier_iff ..).mp h)
            by_cases hx : (ω, p.1) ∈ Proofs.admissibleGrowingBarrierSet Y a k₀ m
            · simp_all
            simp_all]
      rfl, Proofs.finite_gaussian_wick_pair_tilt_with_coarse_rectangle P V (by
    apply admissible_isCenteredJointlyGaussian_fintype hY
    intro i
    rcases i with j | b
    · grind [Real.exp_pos]
    grind) (.inr false)
  (.inr true) g Sum.inl barrier, show (∫⁻ ω, Set.indicator _
      _ _ ∂P) =
      ENNReal.ofReal (∫ ω, Proofs.gaussianRectangleIndicator Z barrier shift ω ∂P) by
      rw [ofReal_integral_eq_lintegral_ofReal (by
          refine Integrable.of_bound (gaussianRectangleIndicator_measurable hZmeas barrier shift).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
          unfold Proofs.gaussianRectangleIndicator
          split_ifs <;> simp) (ae_of_all _ fun ω => by
        unfold Proofs.gaussianRectangleIndicator; positivity)]
      apply lintegral_congr
      intro ω
      have hiff : (∀ i, V ω (Sum.inl i) + g * gaussianCovariance P (fun ω => V ω (Sum.inl i))
          (fun ω => V ω (.inr false)) + g * gaussianCovariance P
            (fun ω => V ω (Sum.inl i)) (fun ω => V ω (.inr true)) ≤ barrier i) ↔
          (∀ i, Z ω i + shift i ≤ barrier i) := by
        grind
      by_cases hc : ∀ i, Z ω i + shift i ≤ barrier i
      · simp_all [Proofs.gaussianRectangleIndicator]
      · rw [Set.indicator_of_notMem (show (fun i => V ω i + g *
            gaussianCovariance P (fun ω => V ω i) _ + g *
            gaussianCovariance P (fun ω => V ω i) fun ω => V ω (.inr true)) ∉
            {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i} from
              fun h => hc (hiff.mp h))]
        unfold Proofs.gaussianRectangleIndicator
        simp [hc], show Real.exp (g ^ 2 / 2 *
      (gaussianCovariance P (fun ω => V ω (.inr false)) (fun ω => V ω (.inr true)) +
        gaussianCovariance P (fun ω => V ω (.inr true)) fun ω => V ω (.inr false))) =
      Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Y ω ε p.1) fun ω => Y ω δ p.2) by
      grind [gaussianCovariance], ← ENNReal.ofReal_mul (by positivity)]

/-- Pairs of points of `K` at distance at least `s₀`. -/
def separatedPairs (K : Set ℂ) (s₀ : ℝ) : Set (ℂ × ℂ) :=
  (K ×ˢ K) ∩ {p | s₀ ≤ ‖p.1 - p.2‖}

/-- The two-root growing-barrier Wick kernel of one admissible regularization. -/
abbrev growingPairKernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (g a : ℝ) (k₀ : ℕ) (r s : ℝ) (p : ℂ × ℂ) : ℝ≥0∞ :=
  Proofs.compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s p.1 p.2 true true

/-- A real distance bound for two extended reals squeezed by an additive error. -/
theorem abs_toReal_sub_le_of_le_add {x y t : ℝ≥0∞} (hyx : y ≤ x) (hx : x ≤ y + t)
    (hxtop : x ≠ ⊤) (ht : t ≠ ⊤) : |x.toReal - y.toReal| ≤ t.toReal := by
  rw [← ENNReal.toReal_sub_of_le hyx hxtop, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ht (tsub_le_iff_left.mpr hx)

include hY hk₀cut

/-- Off-diagonal uniform Cauchy property of the growing-barrier kernels, uniformly for charges in
`[gLo, gHi]` with `gHi < a`. The kernels are finite there. -/
theorem growingPairKernel_offDiagonal_uniform_cauchy [IsProbabilityMeasure P] {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {gLo gHi a : ℝ} (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a) (hvar : ∀ k , k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P  fun ω => Y ω (Real.exp (-k)) x ) (s₀ : ℝ) (hs₀ : 0 < s₀) {η : ℝ} (hη : 0 < η) :
    ∃ R , ∀ r s r' s' , R ≤ r → R ≤ s → R ≤ r' → R ≤ s' →
      ∀ g ∈ Icc gLo gHi, ∀ p ∈ separatedPairs K s₀,
        growingPairKernel P Y g a k₀ r s p ≠ ⊤ ∧
        |(growingPairKernel P Y g a k₀ r s p).toReal -
          (growingPairKernel P Y g a k₀ r' s' p).toReal| < η := by
  obtain ⟨C, hC, htail⟩ := finiteBarrierPairKernel_le_growing_add_tail hY hK hKU
  let L  := Real.log (1 / s₀)
  have hL (p : ℂ × ℂ) (hp : p ∈ separatedPairs K s₀) :
      0 < ‖p.1 - p.2‖ ∧ Real.log (1 / ‖p.1 - p.2‖) ≤ L := by
    have hsep : s₀ ≤ _ := hp.2
    have hpos : 0 < ‖_‖ := lt_of_lt_of_le hs₀ hsep
    refine ⟨hpos, Real.log_le_log (one_div_pos.mpr hpos) ?_⟩
    gcongr
  let cHi  := ENNReal.ofReal (Real.exp (gHi ^ 2 * max (L + C) 0))
  let THi (N : ℕ) := ∑' j : ℕ,
ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * (j + N : ℕ) / 16)))
  have hTHi : Tendsto THi atTop _ :=
    Proofs.tendsto_compatible_mixed_double_root_barrier_tail_sum a hga
  have herr : Tendsto (fun m  => 2 * (cHi * THi (m + 1))) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (hTHi.comp (tendsto_add_atTop_nat 1)) (Or.inr (ENNReal.ofReal_ne_top : cHi ≠ ⊤))
    rw [mul_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    grind
  have hev : ∀ᶠ m : ℕ in atTop, k₀ ≤ m ∧ C < m ∧
      gHi * (|L| + 2 * C) ≤ (a - gHi) * m / 2 ∧
      2 * (cHi * THi (m + 1)) < ENNReal.ofReal (η / 4) := by
    have hlin : ∀ᶠ m : ℕ in atTop, gHi * (|L| + 2 * C) ≤ (a - gHi) * m / 2 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (gHi * (|L| + 2 * C)) / (a - gHi))
      filter_upwards [eventually_ge_atTop N] with m hm
      have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
      have h := (div_lt_iff₀ (sub_pos.mpr hga)).mp (lt_of_lt_of_le hN hmN)
      nlinarith
    have hC' : ∀ᶠ m : ℕ in atTop, C < m := by
      obtain ⟨N, hN⟩ := exists_nat_gt C
      filter_upwards [eventually_ge_atTop N] with m hm
      exact lt_of_lt_of_le hN (by exact_mod_cast hm)
    filter_upwards [eventually_ge_atTop k₀, hC', hlin, herr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith) : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 4)))]
      with m h1 h2 h3 h4
    grind
  obtain ⟨m, hk₀m, hCm, hlinm, herrm⟩ := hev.exists
  have hmcut : Real.exp (-m) ≤ ε₀ := by
    have : (k₀ : ℝ) ≤ m := by exact_mod_cast hk₀m
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut
  obtain ⟨R, hR⟩ := (show ∃ R : ℝ, ∀ r s r' s' : ℝ, R ≤ r → R ≤ s → R ≤ r' → R ≤ s' → ∀ g ∈ (Icc gLo gHi), ∀ p ∈ separatedPairs K s₀, |(Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true).toReal - (Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m (Real.exp (-r')) (Real.exp (-s')) p.1 p.2 true true).toReal| < (η / 2) by
      have : Nonempty (Fin (pairCoarseCount k₀ m)) :=
        ⟨⟨0, by unfold pairCoarseCount; omega⟩⟩
      have hscalecut i :
          Real.exp (-(pairCoarseScale k₀ m i)) ≤ ε₀ := by
        have hge : k₀ ≤ (pairCoarseScale k₀ m i : ℝ) := by
          exact_mod_cast pairCoarseScale_ge k₀ m i
        exact le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut
      obtain ⟨H, _hH, coarseKernel, hconv⟩ := Proofs.compatible_finite_mixed_pair_kernel_tendsto_uniformly hY hY (isCompatibleAdmissibleRegularizations_self hY) hK hKU ((hK.prod hK).inter_right
           (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)) inter_subset_left hs₀ (fun p hp => hp.2) _ (fun i => by grind) _ (fun p hp => pairCoarseCenter_mem k₀ m p K hp.1) (fun p hp i => hvar _ (pairCoarseScale_ge k₀ m i) _ (pairCoarseCenter_mem k₀ m p K hp.1 i)) (fun i => a * (pairCoarseScale k₀ m i)) true true (Icc gLo gHi) (hgLo.le.trans hgLoHi) fun g hg => by grind
      obtain ⟨δ, hδ, hδconv⟩ := hconv ((η / 2) / 2) (by positivity)
      refine ⟨-Real.log (min δ ε₀), ?_⟩
      intro r s r' s' hr hs hr' hs' g hg p hp
      have hexp t (ht : -Real.log (min δ ε₀) ≤ t) :
          Real.exp (-t) ≤ min δ (min ε₀ ε₀) := by
        rw [min_self]
        exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (lt_min hδ hY.cutoffPositive))
      have hle t (ht : -Real.log (min δ ε₀) ≤ t) : Real.exp (-t) ≤ ε₀ := by
        simp_all
      have h2 := hδconv _ _ (Real.exp_pos _) (hexp r' hr')
        (Real.exp_pos _) (hexp s' hs') g hg p hp
      have hnonneg ε δ' : 0 ≤ Real.exp (g ^ 2 * gaussianCovariance P
              (fun ω => Y ω ε p.1) fun ω => Y ω δ' p.2) *
            ∫ ω, Proofs.gaussianRectangleIndicator
              (fun ω i => Y ω (Real.exp (-(pairCoarseScale k₀ m i)))
                (pairCoarseCenter k₀ m p i))
              (fun i => a * (pairCoarseScale k₀ m i))
              (fun i => g * gaussianCovariance P
                  (fun ω => Y ω (Real.exp (-(pairCoarseScale k₀ m i)))
                    (pairCoarseCenter k₀ m p i)) (fun ω => Y ω ε p.1) +
                g * gaussianCovariance P
                  (fun ω => Y ω (Real.exp (-(pairCoarseScale k₀ m i)))
                    (pairCoarseCenter k₀ m p i)) fun ω => Y ω δ' p.2) ω ∂P := by
        apply mul_nonneg (by positivity)
        apply integral_nonneg
        intro ω
        unfold Proofs.gaussianRectangleIndicator
        split_ifs <;> norm_num
      rw [finiteBarrierPairKernel_eq_rectangle k₀ hY m hk₀cut g a (Real.exp_pos _) (hle r hr) (Real.exp_pos _) (hle s hs) p,
        finiteBarrierPairKernel_eq_rectangle k₀ hY m hk₀cut g a (Real.exp_pos _) (hle r' hr') (Real.exp_pos _) (hle s' hs') p,
        ENNReal.toReal_ofReal (hnonneg _ _), ENNReal.toReal_ofReal (hnonneg _ _)]
      exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hδconv _ _ (Real.exp_pos _) (hexp r hr)
                                                                                                           (Real.exp_pos _) (hexp s hs) g hg p hp) (by rwa [abs_sub_comm])).trans_eq (by ring)))
  -- the truncation estimate at one cutoff pair
  have htrunc (r s : ℝ) (hmr : m ≤ r) (hms : m ≤ s) (g : ℝ) (hg : g ∈ Icc gLo gHi)
      (p : ℂ × ℂ) (hp : p ∈ separatedPairs K s₀) :
      growingPairKernel P Y g a k₀ r s p ≠ ⊤ ∧
      Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true ≠ ⊤ ∧
      |(Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true).toReal -
        (growingPairKernel P Y g a k₀ r s p).toReal| < η / 4 := by
    have hgpos  := lt_of_lt_of_le hgLo hg.1
    obtain ⟨hpos, hLp⟩ := hL p hp
    have hfin : Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
        (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true ≠ ⊤ := by
      rw [finiteBarrierPairKernel_eq_rectangle k₀ hY m hk₀cut g a (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut) (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut) p]
      exact ENNReal.ofReal_ne_top
    have hle := Proofs.compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel_le_finiteBarrier (P := P) (Y := Y) (a := a) g Y p.1 r k₀ p.2 true true hmr hms
    have hup := htail k₀ m hCm hmcut r s hmr hms p.1 hp.1.1 p.2 hp.1.2 L hpos hLp g a hgpos
      (lt_of_le_of_lt hg.2 hga) (by
        have hA : 0 ≤ |L| + 2 * C := by positivity
        have h1  := mul_le_mul_of_nonneg_right hg.2 hA
        have h2 : (a - gHi) * m / 2 ≤ (a - g) * m / 2 := by
          grind [mul_le_mul_of_nonneg_right]
        linarith)
    have hcg : ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) ≤ cHi := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (by simp) (sq_nonneg g)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgpos.le hg.2 2) (by positivity))
    have hTg : ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * (j + (m + 1) : ℕ) / 16))) ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * (j + (m + 1) : ℕ) / 16))) := by
        have hg := hg.2
        gcongr
    have herrfin  := ne_top_of_lt herrm
    refine ⟨ne_top_of_le_ne_top hfin hle, hfin, ?_⟩
    refine lt_of_le_of_lt (abs_toReal_sub_le_of_le_add hle (hup.trans (add_le_add_right (by gcongr) _)) hfin
                herrfin) ?_
    have := (ENNReal.toReal_lt_toReal herrfin ENNReal.ofReal_ne_top).mpr herrm
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  refine ⟨max R m, ?_⟩
  intro r s r' s' hr hs hr' hs' g hg p hp
  obtain ⟨htop, -, h1⟩ := htrunc r s (le_trans (by simp) hr) (le_trans (by simp) hs) g hg p hp
  obtain ⟨-, -, h2⟩ := htrunc r' s' (le_trans (by simp) hr') (le_trans (by simp) hs') g hg p hp
  have h3 := hR r s r' s' (le_trans (by simp) hr) (le_trans (by simp) hs)
    (le_trans (by simp) hr') (le_trans (by simp) hs') g hg p hp
  refine ⟨htop, ?_⟩
  set A := (growingPairKernel P Y g a k₀ r s p).toReal
  set A' := (growingPairKernel P Y g a k₀ r' s' p).toReal
  set F := (Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
    _ (Real.exp (-s)) p.1 p.2 true true).toReal
  set F' := (Proofs.compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
    _ _ p.1 p.2 true true).toReal
  calc |A - A'| ≤ |F - A'| + |F - A| := Eq.trans_le (by ring_nf) (abs_sub _ _)
    _ ≤  |F - F'| + |F' - A'|  + |F - A| := by
        gcongr
        exact abs_sub_le _ _ _
    _ <  η / 2 + η / 4  + η / 4 := by gcongr
    _ = η := by ring

end DOZZ.Assembly
