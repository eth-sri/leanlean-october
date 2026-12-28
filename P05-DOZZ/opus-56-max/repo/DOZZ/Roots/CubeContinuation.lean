module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Instances.Complex
public import DOZZ.Roots.Normalization
public import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.Complex.Identity
import Mathlib.Topology.Connected.LocallyConnected
import DOZZ.Roots.ChargeGeometry
import DOZZ.ShiftEquations.Strip.Representative
import Mathlib.Analysis.Convex.Basic
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open Filter Topology Set MeasureTheory

namespace DOZZ.Proofs

/-- A local equality of meromorphic functions continues to every regular point of a connected domain. -/
theorem roots_eq_of_meromorphic_continuation {V : Set ℂ} (hV : IsPreconnected V) {f g : ℂ → ℂ} (hf : MeromorphicOn f V) (hg : MeromorphicOn g V) {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) (he : f =ᶠ[nhds a] g) (hfc : ContinuousAt f b) (hgc : ContinuousAt g b) : f b = g b := by
  have hfg  := hf.sub hg
  have horder := meromorphicOrderAt_eq_top_iff.mpr ((he.filter_mono nhdsWithin_le_nhds).mono fun z => sub_eq_zero.mpr)
  have heqb : (fun z => _ - _) =ᶠ[nhdsWithin b _]  fun _ => (0 : ℂ)  := meromorphicOrderAt_eq_top_iff.mp (hfg.meromorphicOrderAt_eq_top_of_isPreconnected hV ha hb horder)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hfc.sub hgc).tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' heqb.symm))

/-- A calibrated near-Q cube determines the unit-volume moment at every pole-free extended triple. -/
theorem roots_unitVolume_of_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {γ μ η : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hη : 0 < η) (hηQ : 3 * η < Q γ) {U : ℂ → ℂ} (hU : IsUpsilon γ U) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hcube : ∀ a b c : ℝ, Q γ - η < a → a < Q γ → Q γ - η < b → b < Q γ →
      Q γ - η < c → c < Q γ → (unitVolumeStructureConstant P M γ a b c : ℂ) =
        ((μ : ℂ) ^ (sExp γ a b c : ℂ) / Complex.Gamma (sExp γ a b c)) * dozzFormula γ μ U a b c) {a b c : ℝ} (hα : ExtendedSeiberg3 γ a b c) (hs : ∀ n : ℕ, sExp γ a b c ≠ -(n : ℝ)) :
    (unitVolumeStructureConstant P M γ a b c : ℂ) =
      ((μ : ℂ) ^ (sExp γ a b c : ℂ) / Complex.Gamma (sExp γ a b c)) * dozzFormula γ μ U a b c := by
  let q := Q γ - η / 2
  let α : Fin 3 → ℝ := ![a, b, c]
  let A : ℂ → Fin 3 → ℂ := fun z i => q + z * (α i - q : ℝ)
  let G := fun z  => (μ ^ ((A z 0 + A z 1 + A z 2 - 2 * Q γ) / γ) /
    Complex.Gamma ((A z 0 + A z 1 + A z 2 - 2 * Q γ) / γ)) * dozzFormula γ μ U (A z 0) (A z 1) (A z 2)
  have hqlo : Q γ - η < q := by grind
  have hqhi : q < Q γ := by grind
  have hqα := roots_extended_cube hγ hηQ hqlo hqhi hqlo hqhi hqlo hqhi
  have hqs : 0 < sExp γ q q q := by
    apply div_pos _ hγ
    linarith
  have hA : Differentiable ℂ A := by
    fun_prop
  have hAr (t : ℝ) : A t = complexifyNCharges (fun i => q + t * (α i - q)) := by
    ext i
    simp only [A, complexifyNCharges]
    simp
  obtain ⟨V, hVo, hVα, f, hfd, hfv⟩ := unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  let W := A ⁻¹' V
  have hWo  := hVo.preimage hA.continuous
  have hWpath : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ W := by
    intro t ht
    change A _ ∈ V
    rw [hAr]
    apply hVα
    convert (by
        have hmix x y L (hx : x < L) (hy : y < L) : t * x + (1 - t) * y < L := by
          exact (convex_Iio L) hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring : t + (1 - t) = 1)
        obtain ⟨ha0, ha1, ha2, ha3⟩ := roots_extended_linear_bounds hγ hα
        obtain ⟨hb0, hb1, hb2, hb3⟩ := roots_extended_linear_bounds hγ hqα
        apply extendedSeiberg3_of_lt hγ (hmix _ _ _ hα.1 hqα.1) (hmix _ _ _ hα.2.1 hqα.2.1)
          (hmix _ _ _ hα.2.2.1 hqα.2.2.1)
        · grind
        · obtain ⟨h1, _, _⟩ := roots_extended_triangle hγ hα
          obtain ⟨h2, _, _⟩ := roots_extended_triangle hγ hqα
          have h := hmix (a - b - c) (q - q - q) 0 (by linarith only [h1]) (by linarith only [h2])
          linarith
        · obtain ⟨_, h1, _⟩ := roots_extended_triangle hγ hα
          obtain ⟨_, h2, _⟩ := roots_extended_triangle hγ hqα
          linarith only [ hmix (b - a - c) (q - q - q) 0 (by linarith only [h1]) (by linarith only [h2]) ]
        · obtain ⟨_, _, h1⟩ := roots_extended_triangle hγ hα
          obtain ⟨_, _, h2⟩ := roots_extended_triangle hγ hqα
          linarith only [ hmix (c - a - b) (q - q - q) 0 (by linarith only [h1]) (by linarith only [h2]) ]) using 1 <;> simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  have hW0 : (0 : ℂ) ∈ W := by exact hWpath 0 ⟨le_rfl, zero_le_one⟩
  let T := connectedComponentIn W (0 : ℂ)
  have hT1 : (1 : ℂ) ∈ T := by
    have hsub := ((show IsPreconnected (Icc (0 : ℝ) 1) from isPreconnected_Icc).image (fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn (mem_image_of_mem Complex.ofReal ⟨le_rfl, zero_le_one⟩) (by rintro _ ⟨t, ht, rfl⟩; exact hWpath t ht)
    exact hsub (mem_image_of_mem Complex.ofReal ⟨zero_le_one, le_rfl⟩)
  have hFdiff  :=
    hfd.comp hA.differentiableOn fun _ hz => hz
  have hF0  := hFdiff.analyticAt (hWo.mem_nhds hW0)
  have hG0  := roots_formula_line_analyticAt hγ2 hγ hμ hU (fun i z => A z i) (fun n hn => not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n)) (hn ▸ hqs)) 0 (fun i => ((differentiable_const _).add (differentiable_id.mul_const _)).analyticAt 0) (by simp only [A, zero_mul, add_zero]) (by simp only [A, zero_mul, add_zero]) (by simp only [A, zero_mul, add_zero]) hqα
  have hreal : ∀ᶠ t : ℝ in nhds 0, f (A t) = G t := by
    have hlo : ∀ᶠ t : ℝ in nhds 0, ∀ i : Fin 3, Q γ - η < q + t * (α i - q) := by
      rw [eventually_all]
      intro i
      exact continuousAt_const.eventually_lt (by fun_prop) (by simpa using hqlo)
    have hhi : ∀ᶠ t : ℝ in nhds 0, ∀ i : Fin 3, q + t * (α i - q) < Q γ := by
      rw [eventually_all]
      intro i
      exact (show ContinuousAt (fun t  => q + t * (α i - q)) 0 by fun_prop).tendsto.eventually_lt_const (by simpa using hqhi)
    filter_upwards [hlo, hhi] with t htlo hthi
    let β := fun i  => q + t * (α i - q)
    have hβ := roots_extended_cube hγ hηQ (htlo 0) (hthi 0) (htlo 1) (hthi 1) (htlo 2) (hthi 2)
    rw [hAr, hfv β hβ, hcube (β 0) (β 1) (β 2) (htlo 0) (hthi 0) (htlo 1) (hthi 1) (htlo 2) (hthi 2)]
    dsimp only [G]
    rw [hAr]
    simp only [complexifyNCharges, sExp, β]
    push_cast
    rfl
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hreal
  have he := roots_eq_of_meromorphic_continuation isPreconnected_connectedComponentIn (fun z hz => (hFdiff.analyticAt (hWo.mem_nhds (connectedComponentIn_subset W 0 hz))).meromorphicAt) ((roots_formula_line_meromorphic hγ2 hγ hμ hU (fun i z => A z i) fun i => (differentiable_const _).add (differentiable_id.mul_const _)).mono_set (subset_univ T)) (mem_connectedComponentIn hW0) hT1 ((hF0.frequently_eq_iff_eventually_eq hG0).mp (frequently_eq_of_real_interval 0 R hR _ G
                                                                                                                                                                                                           fun t ht => hball (by exact ht))) (hFdiff.analyticAt (hWo.mem_nhds (by exact hWpath 1 ⟨zero_le_one, le_rfl⟩))).continuousAt (roots_formula_line_analyticAt hγ2 hγ hμ hU (fun i z => A z i) hs 1 (fun i => ((differentiable_const _).add (differentiable_id.mul_const _)).analyticAt 1) (by simp only [A, α, Matrix.cons_val_zero, one_mul]; push_cast; ring) (by simp only [A, α, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]; push_cast; ring) (by simp only [A, α, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul]; push_cast; ring) hα).continuousAt
  have hA1 : A 1 = complexifyNCharges α := by ext i; simp only [A, complexifyNCharges, one_mul]; push_cast; ring
  rw [Function.comp_apply, hA1, hfv α hα] at he
  simpa only [G, hA1, complexifyNCharges, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    sExp, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using he

end DOZZ.Proofs
