module

public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierOccupation
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Transport of the slab measure to the regrouped carrier

Bookkeeping for `Green.SlabDensity`: the regrouping `(τ,(w,z)) ↦ ((τ,w),z)` carries the slab
restriction of `Γ` to `slabMeasure`, carries Lebesgue measure on the slab to `m ⊗ Leb`, and
transfers densities and the regrouped marginal and Fourier-marginal identities.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal

/-- Density transport along a measure-preserving measurable equivalence. -/
lemma eq_withDensity_of_map_eq {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (e : X ≃ᵐ Z) {ν : Measure X} {ρ : Measure Z} (he : MeasurePreserving e ν ρ)
    {Γ' : Measure X} {G' : Z → ℝ≥0∞} (hG : Γ'.map e = ρ.withDensity G') :
    Γ' = ν.withDensity (fun x => G' (e x)) := by
  ext B hB
  have h1 : Γ' B = (Γ'.map e) (e.symm ⁻¹' B) := by
    rw [e.map_apply]
    congr 1
    ext x
    simp
  rw [h1, hG, withDensity_apply _ (e.symm.measurable hB), withDensity_apply _ hB]
  have := he.setLIntegral_comp_preimage_emb e.measurableEmbedding G' (e.symm ⁻¹' B)
  rw [← this]
  congr 2
  ext x
  simp

/-- The regrouping carries Lebesgue measure on the slab to `slabBase ⊗ Leb`. -/
lemma measurePreserving_slabRegroup (d : ℕ) (T : ℝ) :
    MeasurePreserving (slabRegroup d) ((greenLebesgue d).restrict (slabSet T))
      ((slabBase d T).prod volume) := by
  have h : (greenLebesgue d).restrict (slabSet T) =
      ((elapsedVolume ⊤).restrict (slabTimeSet T)).prod
        (volume : Measure (EvolutionAmbientState d)) := by
    have := Measure.prod_restrict (μ := elapsedVolume ⊤)
      (ν := (volume : Measure (EvolutionAmbientState d))) (slabTimeSet T) univ
    rw [Measure.restrict_univ, Set.prod_univ] at this
    exact this.symm
  rw [h]
  exact (measurePreserving_prodAssoc _ _ _).symm

section
variable {d : ℕ} (T : ℝ)

/-- The preimage of a base set under the regrouping, intersected with the slab. -/
lemma regroup_preimage_prod (E : Set (SlabBase d)) :
    (slabRegroup d) ⁻¹' (E ×ˢ (univ : Set (PDE.Vec d))) ∩ slabSet T =
      {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
  ext p
  simp [slabRegroup, slabSet, slabTimeSet, MeasurableEquiv.prodAssoc, and_comm]

section
variable (Γ : Measure (GreenCarrier d))

/-- Total mass of the regrouped slab measure. -/
lemma slabMeasure_univ :
    slabMeasure d T Γ univ = Γ (slabSet T) := by
  unfold slabMeasure
  rw [MeasurableEquiv.map_apply, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]

/-- The marginal identity of Lemma 5.1 for the regrouped slab measure. -/
lemma slabMeasure_fst
    (g : SlabBase d → ℝ≥0∞)
    (hg : ∀ E : Set (SlabBase d), MeasurableSet E →
      Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
        ∫⁻ y in E, g y ∂slabBase d T) :
    (slabMeasure d T Γ).fst = (slabBase d T).withDensity g := by
  ext E hE
  rw [Measure.fst_apply hE, withDensity_apply _ hE]
  unfold slabMeasure
  rw [MeasurableEquiv.map_apply, Measure.restrict_apply
    ((slabRegroup d).measurable (measurable_fst hE)), ← hg E hE,
    ← regroup_preimage_prod]
  congr 2
  ext p
  simp

/-- The Fourier-marginal identity of Lemma 5.1 for the regrouped slab measure. -/
lemma slabMeasure_fourier
    (ξ : PDE.Vec d) (k : SlabBase d → ℂ)
    (hk : ∀ E : Set (SlabBase d), MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((PDE.vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ)
    (E : Set (SlabBase d)) (hE : MeasurableSet E) :
    ∫ y in E, k y ∂slabBase d T =
      ∫ p in E ×ˢ (univ : Set (PDE.Vec d)),
        Complex.exp (-((PDE.vecDot ξ p.2 : ℝ) * Complex.I)) ∂slabMeasure d T Γ := by
  rw [hk E hE]
  unfold slabMeasure
  rw [MeasureTheory.setIntegral_map_equiv, Measure.restrict_restrict
    ((slabRegroup d).measurable (hE.prod MeasurableSet.univ)), regroup_preimage_prod]
  rfl

end

end

end HypoellipticAleksandrov.KineticAleksandrov.Green

/-!
# Density on one elapsed-time slab, from the outputs of Lemma 5.1 (case W)

Conditional form of the companion paper, Proposition 5.3 (case W).  The premise is exactly the
conjunction `SlabFourierBounds` of the conclusions of Lemma 5.1; the proof applies the
`Reconstruction.reconstruction` (Lemma 5.2) with `Y = (0,∞) × ℝ^d`,
`m = Lebesgue on (T,2T) × ℝ^d`, `γ = (q + γ₀)/2` and `q₁` from `(q-1)/γ + 1/q₁ = 1`, and then
computes the power of `T`.  The Green measure enters only through its finiteness on the slab
((2.6), mass `≤ M T`).

The theorem is named `slab_density_of_fourier_marginals`, not Proposition 5.3: it gives
Proposition 5.3 once Lemma 5.1 discharges the premise `hbounds`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal

/-- The intermediate exponent `γ = (q + γ₀)/2` chosen in the proof of Proposition 5.3. -/
def slabGamma (d : ℕ) (q : ℝ) : ℝ := (q + slabGamma0 d) / 2

/-- The dual exponent `q₁` with `(q-1)/γ + 1/q₁ = 1`. -/
def slabQ1 (d : ℕ) (q : ℝ) : ℝ := slabGamma d q / (slabGamma d q - q + 1)

/-- The constant of Proposition 5.3, in terms of the constants `C_γ` of Lemma 5.1. -/
def slabConstant (d : ℕ) (q : ℝ) (C : ℝ → ℝ≥0) : ℝ≥0 :=
  C (slabGamma d q) ^ (q - 1) * C (slabQ1 d q)

section Numerics

variable {d : ℕ} {q : ℝ}

lemma slab_d_pos (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) : 0 < (d : ℝ) := by
  grind

lemma slabGamma0_eq {d : ℕ} (hd : 0 < (d : ℝ)) : slabGamma0 d = 1 + 1 / (d : ℝ) := by
  unfold slabGamma0
  field_simp

section
variable (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ))
include hq hqd

lemma slab_q_lt_gamma :
    q < slabGamma d q ∧ slabGamma d q < slabGamma0 d := by
  unfold slabGamma
  rw [slabGamma0_eq (slab_d_pos hq hqd)]
  constructor <;> linarith [hqd]

lemma slab_gamma_one_lt : 1 < slabGamma d q :=
  hq.trans (slab_q_lt_gamma hq hqd).1

lemma slab_hq₁ :
    (q - 1) / slabGamma d q + 1 / slabQ1 d q = 1 := by
  have hγ := slab_gamma_one_lt hq hqd
  unfold slabQ1
  field_simp
  ring

lemma slab_q1_bounds :
    1 ≤ slabQ1 d q ∧ slabQ1 d q ≤ slabGamma0 d := by
  have hd := slab_d_pos hq hqd
  have hlt := (slab_q_lt_gamma hq hqd).1
  have hpos : 0 < slabGamma d q - q + 1 := by linarith
  unfold slabQ1
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos, slabGamma0_eq hd]
    have h1 := by
      have := mul_lt_mul_of_pos_left (sub_lt_sub_right hqd 1) hd
      rw [show 1 + 1 / (d : ℝ) - 1 = 1 / (d : ℝ) by ring, mul_one_div_cancel hd.ne'] at this
      exact this
    have : d * slabGamma d q ≤ (d + 1) * (slabGamma d q - q + 1) := by
      nlinarith
    have h4 : (1 + 1 / (d : ℝ)) * (slabGamma d q - q + 1) =
        ((d : ℝ) + 1) * (slabGamma d q - q + 1) / d := by field_simp
    rw [h4, le_div_iff₀ hd]
    linarith

/-- The power of `T` in Proposition 5.3. -/
lemma slab_exponent :
    (q - 1) * (slabBeta d (slabGamma d q) - 3 * (d : ℝ) / 2) +
        slabBeta d (slabQ1 d q) = 1 - 2 * d * (q - 1) := by
  have hq1 := slab_hq₁ hq hqd
  unfold slabBeta
  have key : ((d : ℝ) + 2) / (2 * slabGamma d q) * (q - 1) +
      ((d : ℝ) + 2) / (2 * slabQ1 d q) = ((d : ℝ) + 2) / 2 := by
    grind
  nlinarith [key]

end

end Numerics

/-- Exact `ℝ≥0∞` arithmetic of the final step of Proposition 5.3. -/
lemma slab_arith (a b : ℝ≥0) (M : ℝ≥0∞) {T e₁ e₂ s q : ℝ} (hT : 0 < T) (hq : 1 < q)
    (hs : (q - 1) * e₁ + e₂ = s) :
    ((a : ℝ≥0∞) * M * ENNReal.ofReal (T ^ e₁)) ^ (q - 1) *
        ((b : ℝ≥0∞) * M * ENNReal.ofReal (T ^ e₂)) =
      ((a ^ (q - 1) * b : ℝ≥0) : ℝ≥0∞) * M ^ q * ENNReal.ofReal (T ^ s) := by
  have hq0 : 0 ≤ q - 1 := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.mul_rpow_of_nonneg _ _ hq0,
    ← ENNReal.coe_rpow_of_nonneg _ hq0, ENNReal.ofReal_rpow_of_nonneg ((Real.rpow_pos_of_pos hT _).le) hq0,
    ← Real.rpow_mul hT.le, ENNReal.coe_mul]
  have hMq : M ^ q = M ^ (q - 1) * M := by
    conv_lhs => rw [show q = q - 1 + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ hq0 zero_le_one, ENNReal.rpow_one]
  have hTs : ENNReal.ofReal (T ^ (e₁ * (q - 1))) * ENNReal.ofReal (T ^ e₂) =
      ENNReal.ofReal (T ^ s) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hT _).le, ← Real.rpow_add hT]
    congr 2
    linarith
  rw [hMq, ← hTs]
  ring

end HypoellipticAleksandrov.KineticAleksandrov.Green

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal

/-!
# Gluing the slab densities (Theorem 2.4)

If `Γ_μ^∞` has a Lebesgue density `G_T` on every slab `(T,2T) × ℝ^d × ℝ^d` (`T > 0`), then it
has one global density `G` on `(0,∞) × ℝ^d × ℝ^d`, and `G = G_T` almost everywhere on the slab
`T`.  The slabs `T ∈ ℚ_{>0}` cover the positive elapsed times, so `Γ ≪ Leb`, `Γ` is σ-finite,
and `G` is the Radon-Nikodym derivative; uniqueness of densities on the finite slab measures
identifies `G` with every `G_T`.
-/

instance greenLebesgue_sigmaFinite (d : ℕ) : SigmaFinite (greenLebesgue d) := by
  unfold greenLebesgue; infer_instance

section
variable {d : ℕ}

/-- Every point with positive time lies in a slab with rational parameter. -/
lemma exists_rat_slab (p : GreenCarrier d) :
    ∃ r : ℚ, 0 < (r : ℝ) ∧ p ∈ slabSet (d := d) (r : ℝ) := by
  have hp := p.1.2.1
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show p.1.1 / 2 < p.1.1 by linarith)
  refine ⟨r, by linarith, ?_⟩
  constructor <;> linarith

/-- Slabs with non-positive parameter are empty. -/
lemma slabSet_eq_empty {T : ℝ} (hT : T ≤ 0) : slabSet (d := d) T = ∅ := by
  ext p
  have := p.1.2.1
  simp
  rintro ⟨h1, h2⟩
  linarith

/-- Slab gluing: local slab densities give one global density, equal to each of them a.e. -/
theorem exists_global_density {Ω} {γ}
    (K : MovingFiberKernel Ω γ) σ₀ μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    (Gl : ℝ → GreenCarrier d → ℝ≥0∞)
    (hGm : ∀ T, 0 < T → Measurable (Gl T))
    (hGl : ∀ T, 0 < T →
      Γ.restrict (slabSet T) = ((greenLebesgue d).restrict (slabSet T)).withDensity (Gl T)) :
    ∃ G, Measurable G ∧ Γ = (greenLebesgue d).withDensity G ∧
      ∀ T, 0 < T → ∀ᵐ p ∂((greenLebesgue d).restrict (slabSet T)), G p = Gl T p := by
  have hslab_fin : ∀ T, 0 < T → Γ (slabSet T) < ⊤ := fun T hT =>
    (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt (ENNReal.mul_lt_top (measure_lt_top μ _) ENNReal.ofReal_lt_top)
  have hsf : SigmaFinite Γ := by
    refine Measure.sigmaFinite_of_countable (S := Set.range fun r : ℚ => slabSet r)
      (Set.countable_range _) ?_ ?_
    · rintro _ ⟨r, rfl⟩
      by_cases hr : 0 < (r : ℝ)
      · exact hslab_fin _ hr
      · show Γ (slabSet r) < ⊤
        rw [slabSet_eq_empty (not_lt.1 hr)]; simp
    · ext p
      simp only [mem_sUnion, mem_range, mem_univ, iff_true]
      obtain ⟨r, -, hr⟩ := exists_rat_slab p
      exact ⟨_, ⟨r, rfl⟩, hr⟩
  have hac : Γ ≪ greenLebesgue d := by
    intro A hA
    have hA' : MeasurableSet (toMeasurable (greenLebesgue d) A) := measurableSet_toMeasurable _ _
    refine measure_mono_null (subset_toMeasurable (greenLebesgue d) A) ?_
    set B := toMeasurable (greenLebesgue d) A
    have hcov : B ⊆ ⋃ r : ℚ, (B ∩ slabSet r) := by
      intro p hp
      obtain ⟨r, -, hr⟩ := exists_rat_slab p
      exact mem_iUnion.2 ⟨r, hp, hr⟩
    refine measure_mono_null hcov (measure_iUnion_null fun r => ?_)
    by_cases hr : 0 < (r : ℝ)
    · have h1 : (Γ.restrict (slabSet r)) B = 0 := by
        rw [hGl _ hr, withDensity_apply _ hA', Measure.restrict_restrict hA']
        have : (greenLebesgue d).restrict (B ∩ slabSet r) = 0 :=
          Measure.restrict_eq_zero.2 (measure_mono_null inter_subset_left (by
            rwa [measure_toMeasurable]))
        rw [this]; simp
      rwa [Measure.restrict_apply] at h1
    · rw [slabSet_eq_empty (not_lt.1 hr)]; simp
  refine ⟨Γ.rnDeriv (greenLebesgue d), Measure.measurable_rnDeriv _ _,
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm, ?_⟩
  intro T hT
  have hrest : Γ.restrict (slabSet T) =
      ((greenLebesgue d).restrict (slabSet T)).withDensity (Γ.rnDeriv (greenLebesgue d)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Γ (greenLebesgue d) hac]
    exact restrict_withDensity (measurableSet_slabSet T) _
  refine (withDensity_eq_iff (Measure.measurable_rnDeriv _ _).aemeasurable
    (hGm T hT).aemeasurable ?_).1 (hrest.symm.trans (hGl T hT))
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hrest,
    Measure.restrict_apply_univ]
  exact (hslab_fin T hT).ne

end

/-!
# Logarithmic integration over dyadic slabs

The averaging step of the proof of the companion paper, Theorem 2.4: for a non-negative
function `F`, `∫_0^S F ≤ (1/log 2) ∫_0^S (dT/T) ∫_T^{2T} F`, because each `τ ∈ (0,S)` is counted
for `τ/2 < T < τ`, a set of logarithmic length `log 2`.  Here this is proved for a measure `ν`
and a measurable positive height `h` (`τ = h`): `log 2 · ν{h < S} ≤ ∫_0^S ν{T < h < 2T} dT/T`.
We also record the power integral `∫_0^S T^{δ-1} dT = S^δ/δ`.
-/

/-- The inner logarithmic integral of the indicator of `T < h < 2T` over `(0,S]`. -/
lemma lintegral_inv_indicator {h S : ℝ} (hh : 0 < h) (hhS : h < S) :
    ∫⁻ T in Ioc 0 S, ENNReal.ofReal T⁻¹ *
        ({p : ℝ | p < h ∧ h < 2 * p}.indicator (fun _ => (1 : ℝ≥0∞)) T) =
      ENNReal.ofReal (Real.log 2) := by
  have lintegral_inv_Ioo_half : ∫⁻ T in Ioo (h / 2) h, ENNReal.ofReal T⁻¹ = ENNReal.ofReal (Real.log 2) := by
    have ha2 : 0 < h / 2 := by positivity
    have hle : h / 2 ≤ h := by linarith
    have hint : IntervalIntegrable (·⁻¹) volume (h / 2) h :=
      intervalIntegral.intervalIntegrable_inv (fun x hx => by
        rw [Set.uIcc_of_le hle] at hx
        exact (lt_of_lt_of_le ha2 hx.1).ne') continuousOn_id
    rw [(setLIntegral_congr Ioo_ae_eq_Ioc), ← ofReal_integral_eq_lintegral_ofReal
      (hint.1)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun T hT =>
        inv_nonneg.2 (by linarith [hT.1])))]
    congr 1
    rw [← intervalIntegral.integral_of_le hle, integral_inv_of_pos ha2 hh]
    congr 1
    field_simp
  rw [← lintegral_inv_Ioo_half]
  have hset : {p : ℝ | p < h ∧ h < 2 * p} = Ioo (h / 2) h := by
    grind
  rw [hset]
  have hB : MeasurableSet (Ioo (h / 2) h) := measurableSet_Ioo
  have hfun : ∀ T, ENNReal.ofReal T⁻¹ *
      (Ioo (h / 2) h).indicator (fun _ => 1) T =
      (Ioo (h / 2) h).indicator (ENNReal.ofReal ·⁻¹) T := by
    intro T
    by_cases hT : T ∈ Ioo (h / 2) h <;> simp [hT]
  simp_rw [hfun]
  rw [lintegral_indicator hB, Measure.restrict_restrict hB]
  congr 2
  ext p
  constructor
  · exact fun hp => hp.1
  · intro hp
    grind

/-- Logarithmic averaging: `log 2 · ν{h < S} ≤ ∫_0^S ν{T < h < 2T} dT/T`. -/
lemma log_mul_measure_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {h : X → ℝ} (hh : Measurable h) (hpos : ∀ x, 0 < h x) (S : ℝ) :
    ENNReal.ofReal (Real.log 2) * ν {x | h x < S} ≤
      ∫⁻ T in Ioc 0 S, ENNReal.ofReal T⁻¹ * ν {x | T < h x ∧ h x < 2 * T} := by
  set f : X → ℝ → ℝ≥0∞ := fun x T => ENNReal.ofReal T⁻¹ *
    {p : ℝ | p < h x ∧ h x < 2 * p}.indicator (fun _ => 1) T with hf
  have hfm : Measurable (Function.uncurry f) := by
    have : Function.uncurry f = fun q => ENNReal.ofReal q.2⁻¹ *
        {q : X × ℝ | q.2 < h q.1 ∧ h q.1 < 2 * q.2}.indicator (fun _ => 1) q := rfl
    exact (ENNReal.measurable_ofReal.comp measurable_snd.inv).mul
      (measurable_const.indicator ((measurableSet_lt measurable_snd (hh.comp measurable_fst)).inter
        (measurableSet_lt (hh.comp measurable_fst) (measurable_const.mul measurable_snd))))
  calc ENNReal.ofReal (Real.log 2) * ν {x | h x < S}
      = ∫⁻ x, {x | h x < S}.indicator (fun _ => ENNReal.ofReal (Real.log 2)) x ∂ν := by
        rw [lintegral_indicator_const (measurableSet_lt hh measurable_const), mul_comm]
    _ ≤ ∫⁻ x, (∫⁻ T in Ioc 0 S, f x T) ∂ν := by
        refine lintegral_mono fun x => ?_
        by_cases hx : h x < S
        · rw [Set.indicator_of_mem (show x ∈ {x | h x < S} from hx)]
          exact (lintegral_inv_indicator (hpos x) hx).ge
        · rw [Set.indicator_of_notMem (show x ∉ {x | h x < S} from hx)]
          exact zero_le
    _ = ∫⁻ T in Ioc 0 S, (∫⁻ x, f x T ∂ν) :=
        lintegral_lintegral_swap hfm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun T => ?_
        have : ∀ x, f x T = ENNReal.ofReal T⁻¹ *
            {x | T < h x ∧ h x < 2 * T}.indicator (fun _ => 1) x := by
          intro x; rfl
        simp_rw [this]
        have hs : MeasurableSet {x | T < h x ∧ h x < 2 * T} :=
          (measurableSet_lt measurable_const hh).inter (measurableSet_lt hh measurable_const)
        rw [lintegral_const_mul _ (measurable_const.indicator hs)]
        congr 1
        exact lintegral_indicator_one hs

/-- `∫_0^S T^{-1} (K T^δ) dT = K S^δ / δ`. -/
lemma lintegral_inv_mul_rpow {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ) (K : ℝ≥0∞) :
    ∫⁻ T in Ioc 0 S, ENNReal.ofReal T⁻¹ * (K * ENNReal.ofReal (T ^ δ)) =
      K * ENNReal.ofReal (S ^ δ / δ) := by
  have h1 : ∀ T ∈ Ioc 0 S, ENNReal.ofReal T⁻¹ * (K * ENNReal.ofReal (T ^ δ)) =
      K * ENNReal.ofReal (T ^ (δ - 1)) := by
    intro T hT
    have hT0 := hT.1
    have : T ^ (δ - 1) = T⁻¹ * T ^ δ := by
      rw [Real.rpow_sub hT0, Real.rpow_one]; field_simp
    rw [this, ENNReal.ofReal_mul (inv_nonneg.2 hT0.le), mul_left_comm]
  have hmeas : Measurable fun x => ENNReal.ofReal (x ^ (δ - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [setLIntegral_congr_fun measurableSet_Ioc h1, lintegral_const_mul K hmeas]
  congr 1
  have hint := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := S)
      (by linarith : -1 < δ - 1)).1
    simpa using this
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun T hT =>
      (Real.rpow_pos_of_pos hT.1 _).le))]
  congr 1
  rw [← intervalIntegral.integral_of_le hS.le, integral_rpow (Or.inl (by linarith))]
  have : δ - 1 + 1 = δ := by ring
  rw [this, Real.zero_rpow hδ.ne']
  ring

/-!
# Restricting the global density to a finite horizon

If `Γ_μ^∞ = Leb.withDensity G` on `(0,∞) × ℝ^d × ℝ^d`, then the finite-horizon Green measure
`Γ_μ^S` has the density `G ∘ ι` with respect to Lebesgue measure on `(0,S) × ℝ^d × ℝ^d`, where
`ι` is the literal inclusion of carriers; integrals of `G^q ∘ ι` over the finite carrier are the
integrals of `G^q` over the time-restricted infinite carrier.  This uses the proved horizon
restriction `SectionTwo.greenMeasure_horizonRestriction`.
-/

/-- The literal inclusion of the finite-horizon carrier into the infinite-horizon one. -/
def horizonInclusion (d : ℕ) (S : ℝ≥0∞) :
    ElapsedTime S × EvolutionAmbientState d → GreenCarrier d :=
  fun q => (elapsedInclusion le_top q.1, q.2)

lemma measurableEmbedding_elapsedInclusion {T S : ℝ≥0∞} (hTS : T ≤ S) :
    MeasurableEmbedding (elapsedInclusion hTS) := by
  refine ⟨?_, measurable_elapsedInclusion hTS, ?_⟩
  · intro a b hab
    exact Subtype.ext (by simpa [elapsedInclusion] using congrArg Subtype.val hab)
  · intro B hB
    have : elapsedInclusion hTS '' B = (Subtype.val : ElapsedTime S → ℝ) ⁻¹'
        (Subtype.val '' B) := by
      ext τ
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        exact ⟨σ, hσ, rfl⟩
      · rintro ⟨σ, hσ, h⟩
        exact ⟨σ, hσ, Subtype.ext h⟩
    rw [this]
    exact measurable_subtype_coe ((MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime T)).measurableSet_image.2 hB)

/-- Density transport along a measurable embedding. -/
lemma eq_withDensity_of_map_eq_emb {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {f : X → Z} (hf : MeasurableEmbedding f) {ν Γ' : Measure X} {G' : Z → ℝ≥0∞}
    (h : Γ'.map f = (ν.map f).withDensity G') :
    Γ' = ν.withDensity (fun x => G' (f x)) := by
  ext B hB
  have h1 : Γ' B = (Γ'.map f) (f '' B) := by
    rw [hf.map_apply, Set.preimage_image_eq _ hf.injective]
  rw [h1, h, withDensity_apply _ (hf.measurableSet_image.2 hB), withDensity_apply _ hB]
  exact ((MeasurePreserving.mk hf.measurable rfl).setLIntegral_comp_emb hf G' B).symm

/-- Lebesgue measure on the finite carrier pushes forward to the time-restricted one. -/
lemma map_horizonInclusion_lebesgue (d : ℕ) (S : ℝ≥0∞) :
    ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))).map
        (horizonInclusion d S) =
      (greenLebesgue d).restrict {p | ENNReal.ofReal p.1.1 < S} := by
  have h1 := Measure.map_prod_map (elapsedVolume S) (volume : Measure (EvolutionAmbientState d))
    (measurable_elapsedInclusion le_top) measurable_id
  rw [Measure.map_id, elapsedInclusion_map] at h1
  have h2 := Measure.prod_restrict (μ := elapsedVolume ⊤)
    (ν := (volume : Measure (EvolutionAmbientState d))) {τ : ElapsedTime ⊤ | ENNReal.ofReal τ.1 < S}
    univ
  rw [Measure.restrict_univ, Set.prod_univ] at h2
  have h3 : (greenLebesgue d).restrict {p | ENNReal.ofReal p.1.1 < S} =
      ((elapsedVolume ⊤).restrict {τ : ElapsedTime ⊤ | ENNReal.ofReal τ.1 < S}).prod
        (volume : Measure (EvolutionAmbientState d)) := h2.symm
  rw [h3]
  exact h1.symm

/-!
# Green density in the whole-space branch, from the outputs of Lemma 5.1

Conditional form of the companion paper, Theorem 2.4(i).
The premise is exactly the family (over all `T > 0`) of the conclusions `SlabFourierBounds` of
Lemma 5.1 for the infinite-horizon Green measure; the proof is

1. `slab_density_of_fourier_marginals` (conditional Proposition 5.3) on every slab `(T,2T)`;
2. gluing (Theorem 2.4): `Green.Gluing.exists_global_density`;
3. logarithmic integration (Theorem 2.4): `Green.LogIntegration` and the
   power integral `∫_0^S T^{δ-1} dT = S^δ/δ`;
4. restriction of the global density from the horizon `∞` to the horizon `S`
   (`SectionTwo.greenMeasure_horizonRestriction`, `Green.Horizon`).

The theorem is named `green_density_of_slab_marginals`; it gives Theorem 2.4
(case W) once Lemma 5.1 discharges the premise `hbounds`.
-/

/-- The exponent `δ_q = 1 - 2d(q-1)`. -/
def greenDelta (d : ℕ) (q : ℝ) : ℝ := 1 - 2 * (d : ℝ) * (q - 1)

/-- The constant `C_{d,λ,Λ,q}` of Theorem 2.4: `(C_q / (δ_q log 2))^{1/q}`, with `C_q` the
constant of Proposition 5.3. -/
def greenConstant (d : ℕ) (q : ℝ) (C : ℝ → ℝ≥0) : ℝ≥0 :=
  (((slabConstant d q C : ℝ≥0∞) * (ENNReal.ofReal (Real.log 2))⁻¹ *
    ENNReal.ofReal (1 / greenDelta d q)) ^ (1 / q)).toNNReal

/-- The final `ℝ≥0∞` arithmetic: `(c₁ · M^q · (log 2)⁻¹ · S^δ/δ)^{1/q} = C_g · M · S^{δ/q}`. -/
lemma green_arith (a : ℝ≥0) (M : ℝ≥0∞) {S δ q : ℝ} (hS : 0 < S) (hδ : 0 < δ) (hq : 1 < q) :
    ((a : ℝ≥0∞) * M ^ q * (ENNReal.ofReal (Real.log 2))⁻¹ * ENNReal.ofReal (S ^ δ / δ)) ^
        (1 / q) =
      ((a : ℝ≥0∞) * (ENNReal.ofReal (Real.log 2))⁻¹ * ENNReal.ofReal (1 / δ)) ^ (1 / q) * M *
        ENNReal.ofReal (S ^ (δ / q)) := by
  have hq0 : 0 < q := by linarith
  have h1q : 0 ≤ 1 / q := by positivity
  have e1 : ENNReal.ofReal (S ^ δ / δ) = ENNReal.ofReal (1 / δ) * ENNReal.ofReal (S ^ δ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have e2 : ENNReal.ofReal (S ^ (δ / q)) = ENNReal.ofReal (S ^ δ) ^ (1 / q) := by
    rw [ENNReal.ofReal_rpow_of_nonneg ((Real.rpow_pos_of_pos hS _).le) h1q, ← Real.rpow_mul hS.le]
    congr 2
    ring
  have e3 : (M ^ q) ^ (1 / q) = M := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  calc (a * M ^ q * (ENNReal.ofReal (Real.log 2))⁻¹ * ENNReal.ofReal (S ^ δ / δ)) ^
        (1 / q)
      = (a * (ENNReal.ofReal (Real.log 2))⁻¹ * ENNReal.ofReal (1 / δ) * M ^ q *
          ENNReal.ofReal (S ^ δ)) ^ (1 / q) := by
        rw [e1]; congr 1; ring
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1q, ENNReal.mul_rpow_of_nonneg _ _ h1q, e3, e2]

/-- **Conditional Theorem 2.4 (case W).**  Let `μ` be a finite measure of mass `M = μ univ` and
suppose the infinite-horizon Green measure `Γ_μ^∞` has the outputs `SlabFourierBounds` of
Lemma 5.1 on every slab `(T,2T)`, `T > 0`.  Then for every `S > 0` and
`1 < q < 1 + 1/(2d)` the finite-horizon Green measure `Γ_μ^S` has a Lebesgue density `G` on
`(0,S) × ℝ^d × ℝ^d` with `‖G‖_{L^q} ≤ C M S^{(1-2d(q-1))/q}`, `C = greenConstant d q C_γ`.

The only premise besides the two Green measures ((2.6)) is `hbounds`, which
Lemma 5.1 must discharge. -/
theorem green_density_of_slab_marginals {d} C c
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)) σ₀
    μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    (hbounds : ∀ T, 0 < T → SlabFourierBounds d C c (μ univ) T Γ)
    {q S} (hq : 1 < q) (hqd : q < 1 + 1 / (2 * (d : ℝ))) (hS : 0 < S)
    ΓS
    (hΓS : IsGreenMeasure K σ₀ (ENNReal.ofReal S) μ ΓS) :
    ∃ G, Measurable G ∧
      ΓS = ((elapsedVolume (ENNReal.ofReal S)).prod
        volume).withDensity G ∧
      eLpNorm G (ENNReal.ofReal q) ((elapsedVolume (ENNReal.ofReal S)).prod
        volume) ≤
        (greenConstant d q C) * μ univ *
          ENNReal.ofReal (S ^ (greenDelta d q / q)) := by
  have hδ : 0 < greenDelta d q := by
    have hd : 0 < (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; linarith
      · exact_mod_cast h
    unfold greenDelta
    have h1 : q - 1 < 1 / (2 * (d : ℝ)) := by linarith
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hq0 : 0 < q := by linarith
  -- local densities on every slab (conditional Proposition 5.3)
  have hloc : ∀ T : ℝ, ∃ G, 0 < T →
      Measurable G ∧
        Γ.restrict (slabSet T) = ((greenLebesgue d).restrict (slabSet T)).withDensity G ∧
        ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d ≤
          (slabConstant d q C) * μ univ ^ q *
            ENNReal.ofReal (T ^ (1 - 2 * (d : ℝ) * (q - 1))) := by
    intro T
    by_cases hT : 0 < T
    · have hqd : q < 1 + 1 / (d : ℝ) := by
        have : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) :=
          one_div_le_one_div_of_le (by
            rcases Nat.eq_zero_or_pos d with h | h
            · subst h; linarith
            · exact_mod_cast h) (by linarith)
        linarith
      obtain ⟨⟨g, hgm, hgmarg, hgnorm⟩, ⟨k, hk, hkb⟩⟩ := hbounds T hT
      have hq0 : 0 ≤ q - 1 := by linarith
      obtain ⟨hqγ, hγ0⟩ := slab_q_lt_gamma hq hqd
      obtain ⟨hq1a, hq1b⟩ := slab_q1_bounds hq hqd
      have hMfin : μ univ < ⊤ := measure_lt_top μ _
      have hfin : IsFiniteMeasure (slabMeasure d T Γ) := ⟨by
        rw [slabMeasure_univ]
        exact (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt
          (ENNReal.mul_lt_top hMfin ENNReal.ofReal_lt_top)⟩
      have hgn := hgnorm (slabQ1 d q) hq1a hq1b
      obtain ⟨-, hkγ⟩ := hkb (slabGamma d q) (slab_gamma_one_lt hq hqd).le hγ0.le
      obtain ⟨G', hG'm, hΓG', hbd, -⟩ := Reconstruction.reconstruction
        (slabMeasure d T Γ) hgm (slabMeasure_fst T Γ g hgmarg) hq hqγ (slab_hq₁ hq hqd)
          (hgn.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
            ENNReal.ofReal_lt_top)) k
        (fun ξ => ⟨(hk ξ).1, slabMeasure_fourier T Γ ξ (k ξ) (hk ξ).2⟩)
          (hkγ.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
            ENNReal.ofReal_lt_top))
      let G := fun p => G' (slabRegroup d p)
      have h1 := hG'm.comp (slabRegroup d).measurable
      have h2 := eq_withDensity_of_map_eq (slabRegroup d) (measurePreserving_slabRegroup d T) hΓG'
      refine ⟨G, fun _ => ⟨h1, h2, ?_⟩⟩
      calc ∫⁻ p in slabSet T, G' (slabRegroup d p) ^ q ∂greenLebesgue d
          = ∫⁻ y, G' y ^ q ∂(slabBase d T).prod volume :=
            (measurePreserving_slabRegroup d T).lintegral_comp_emb
              (slabRegroup d).measurableEmbedding (G' · ^ q)
        _ ≤ _ := hbd
        _ ≤ ((C (slabGamma d q)) * μ univ *
              ENNReal.ofReal (T ^ (slabBeta d (slabGamma d q) - 3 * (d : ℝ) / 2))) ^ (q - 1) *
            ((C (slabQ1 d q)) * μ univ * ENNReal.ofReal (T ^ slabBeta d (slabQ1 d q))) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hkγ hq0) hgn
        _ = _ := by
            rw [slab_arith _ _ _ hT hq (slab_exponent hq hqd)]
            rfl
    · exact ⟨0, fun h => absurd h hT⟩
  choose Gl hGl using hloc
  -- gluing
  obtain ⟨G, hGm, hΓG, hGae⟩ := exists_global_density K σ₀ μ Γ hΓ Gl
    (fun T hT => (hGl T hT).1) (fun T hT => (hGl T hT).2.1)
  -- logarithmic integration
  set M := μ univ with hM
  set Kq : ℝ≥0∞ := (slabConstant d q C) * M ^ q with hKq
  have hν_slab : ∀ T, 0 < T →
      ((greenLebesgue d).withDensity (G · ^ q)) (slabSet T) ≤
        Kq * ENNReal.ofReal (T ^ greenDelta d q) := by
    intro T hT
    rw [withDensity_apply _ (measurableSet_slabSet T)]
    calc ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d
        = ∫⁻ p in slabSet T, Gl T p ^ q ∂greenLebesgue d := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGae T hT] with p hp
          rw [hp]
      _ ≤ _ := (hGl T hT).2.2
  have hint : ENNReal.ofReal (Real.log 2) *
      ((greenLebesgue d).withDensity (G · ^ q)) {p : GreenCarrier d | p.1.1 < S} ≤
        Kq * ENNReal.ofReal (S ^ greenDelta d q / greenDelta d q) := by
    refine (log_mul_measure_le ((greenLebesgue d).withDensity (G · ^ q))
      (measurable_subtype_coe.comp measurable_fst) (fun p => p.1.2.1) S).trans ?_
    rw [← lintegral_inv_mul_rpow hS hδ Kq]
    refine setLIntegral_mono' measurableSet_Ioc fun T hT => ?_
    exact mul_le_mul_right (hν_slab T hT.1) _
  -- restriction to the horizon `S`
  have hR : MeasurableSet {p : GreenCarrier d | ENNReal.ofReal p.1.1 < ENNReal.ofReal S} :=
    (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_fst))
      measurableSet_Iio
  have hRset : {p : GreenCarrier d | ENNReal.ofReal p.1.1 < ENNReal.ofReal S} =
      {p : GreenCarrier d | p.1.1 < S} := by
    ext p
    simp [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff hS]
  have hemb : MeasurableEmbedding (horizonInclusion d (ENNReal.ofReal S)) :=
    (measurableEmbedding_elapsedInclusion (le_top : ENNReal.ofReal S ≤ ⊤)).prodMap MeasurableEmbedding.id
  have hlint : ∫⁻ x, G (horizonInclusion d (ENNReal.ofReal S) x) ^ q
      ∂(elapsedVolume (ENNReal.ofReal S)).prod volume =
        ((greenLebesgue d).withDensity (G · ^ q)) {p : GreenCarrier d | p.1.1 < S} := by
    rw [← hRset, withDensity_apply _ hR, ← map_horizonInclusion_lebesgue,
      hemb.lintegral_map]
  refine ⟨fun x => G (horizonInclusion d (ENNReal.ofReal S) x), hGm.comp hemb.measurable,
    by
      refine eq_withDensity_of_map_eq_emb hemb ?_
      rw [map_horizonInclusion_lebesgue, ← restrict_withDensity hR, ← hΓG]
      exact greenMeasure_horizonRestriction K σ₀ (ENNReal.ofReal S) ⊤ le_top μ ΓS Γ hΓS hΓ, ?_⟩
  have hmeasGS : Measurable (fun x => G (horizonInclusion d (ENNReal.ofReal S) x)) :=
    hGm.comp hemb.measurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
    hmeasGS.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  simp only [enorm_eq_self]
  rw [hlint]
  have hL0 := (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'
  have h1q : 0 ≤ 1 / q := by positivity
  have hcg : (greenConstant d q C) =
      ((slabConstant d q C) * (ENNReal.ofReal (Real.log 2))⁻¹ *
        ENNReal.ofReal (1 / greenDelta d q)) ^ (1 / q) := by
    refine ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg h1q ?_)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.2 hL0)) ENNReal.ofReal_ne_top
  rw [hcg, ← green_arith (slabConstant d q C) M hS hδ hq]
  refine (ENNReal.rpow_le_rpow ((ENNReal.mul_le_iff_le_inv hL0 ENNReal.ofReal_ne_top).1 hint) h1q).trans (le_of_eq ?_)
  congr 1
  ring

end HypoellipticAleksandrov.KineticAleksandrov.Green
