module

public import Erdos821.Classical.FourierSeparation
public import Erdos821.P5Mellin.MellinCutoff
public import Erdos408.OneSided.Major.Arcs
public import Erdos408.TwoSided.Endpoint.Tuple.Sparse
public import Erdos821.P5MarkedEnergy.Weights

/-!
# Separation of the cutoff piece (tuple part)

S13 of `blueprint/two_sided_correlation.md` §6.3 (E6, separation; PD (6.32)).

* `exists_mellin_piece`: a piece `ψ₁` supported in `[1, 2]` with derivative bounds `M₁` has a
  Mellin density `a` with `∫ |a| ≤ L^{K₁}` and tail `∫_{|ξ| > L^{C_sep}} |a| ≤ K_A L^{-A_t}`,
  from the vendored `Erdos821.P5Mellin.mellinCutoffTask_proof` at `C = 1`, `lo = 1`, `hi = 2`,
  `bounds j = max (M₁ j) 0`; the density is transported from `Fin 1 → ℝ` to `ℝ` as in
  `exists_mellinCutoff` (`Erdos408/TwoSided/Graph/Insertion.lean`).
* `integral_sq_le_of_le_integral_split`: the energy of an average
  `F(τ) ≤ c ∫ w(ξ) h(ξ, τ) dξ`, with the inner energies bounded by `E₁` for `|ξ| ≤ R` and by
  `E₂` everywhere: `∫ F² ≤ c² (∫ w) (E₁ ∫ w + E₂ ∫_{|ξ| > R} w)`. This is
  `OneSided.integral_sq_le_of_le_integral` (`Erdos408/OneSided/Major/Energy/Average.lean`)
  with the tail kept apart.
-/

@[expose] public section

namespace Erdos408.TwoSided.TupleHigh

section
open Filter MeasureTheory

/-- **Mellin density of a piece.** For the class of pieces `ψ₁` supported in `[1, 2]` with
`|ψ₁^{(j)}| ≤ M₁ j` there are `C_sep > 0` and `K₁ > 0` such that, for every tail saving
`A_t > 0`, there is `K_A` with: eventually, every piece has a density `a` with
`∫ |a| ≤ L^{K₁}`, `ψ₁(y) = ∫ a(ξ) y^{2πiξ} dξ` for `y > 0` and
`∫_{|ξ| > L^{C_sep}} |a| ≤ K_A L^{-A_t}`. -/
theorem exists_mellin_piece (M₁ : ℕ → ℝ) :
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧ ∀ At : ℝ, 0 < At → ∃ KA : ℝ, 0 < KA ∧ ∀ᶠ x : ℝ in atTop,
      ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
        (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
        (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∃ a : ℝ → ℂ, Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ Real.log x ^ K ∧
          (∀ y : ℝ, 0 < y →
            ψ₁ y = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) ∧
          (∫ ξ in {ξ : ℝ | Real.log x ^ Cf < |ξ|}, ‖a ξ‖) ≤ KA * Real.log x ^ (-At) := by
  obtain ⟨Cf, K, hCf, hK, hmel⟩ := Erdos821.P5Mellin.mellinCutoffTask_proof
    Erdos821.Classical.blueprint_lem_fourier_separation 1 1 2 (fun j => max (M₁ j) 0)
    one_pos one_pos one_lt_two fun j => le_max_right _ _
  refine ⟨Cf, K, hCf, hK, fun At hAt => ?_⟩
  obtain ⟨KA, hKA, hx⟩ := hmel At hAt
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hx, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  intro ψ₁ hψ hψs hψd
  obtain ⟨a, hai, ha₁, harep, hat⟩ := hx ψ₁ ⟨hψ,
    fun y hy => hψs y <| Function.mem_support.1 hy,
    fun j y => hψd j y |>.trans <| le_trans (le_max_left _ _) <| le_mul_of_one_le_right
      (le_max_right _ _) <| Real.one_le_rpow hL <| by positivity⟩
  -- transport along `t ↦ (fun _ => t)`
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ |>.symm with he
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ |>.symm
  have he₀ : ∀ t, e t 0 = t := fun t => rfl
  refine ⟨fun t => a <| e t, hmp.integrable_comp_emb e.measurableEmbedding |>.2 hai, ?_, ?_, ?_⟩
  · rw [hmp.integral_comp' fun ξ => ‖a ξ‖]
    exact ha₁
  · intro y hy
    rw [harep y hy, ← hmp.integral_comp' fun ξ => a ξ * Erdos821.Blueprint.Analytic.mellin y
      (2 * Real.pi * ξ 0)]
    refine integral_congr_ae <| Eventually.of_forall fun t => ?_
    simp only [he₀, mellin_eq_cpow hy]
  · have hpre : e ⁻¹' {ξ : Fin 1 → ℝ | Erdos821.Blueprint.Analytic.L x ^ Cf < ‖ξ‖} =
        {ξ : ℝ | Real.log x ^ Cf < |ξ|} := by
      ext t
      have : ‖e t‖ = |t| := by
        change ‖fun _ : Fin 1 => t‖ = |t|
        rw [pi_norm_const, Real.norm_eq_abs]
      change Real.log x ^ Cf < ‖e t‖ ↔ Real.log x ^ Cf < |t|
      rw [this]
    rw [← hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding fun ξ => ‖a ξ‖]
    exact hat

/-- The energy of an average, with the tail kept apart: if `0 ≤ F(τ) ≤ c ∫ w(ξ) h(ξ, τ) dξ`
with `w ≥ 0` integrable and `0 ≤ h ≤ M` continuous, `∫_a^b h(ξ, ·)² ≤ E₁` for `|ξ| ≤ R` and
`∫_a^b h(ξ, ·)² ≤ E₂` for every `ξ`, then
`∫_a^b F² ≤ c² (∫ w) (E₁ ∫ w + E₂ ∫_{|ξ| > R} w)`. -/
theorem integral_sq_le_of_le_integral_split {a b c M E₁ E₂ R : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ ξ, 0 ≤ w ξ) {h : ℝ → ℝ → ℝ}
    (hh : Continuous <| Function.uncurry h) (hh0 : ∀ ξ τ, 0 ≤ h ξ τ)
    (hhM : ∀ ξ τ, h ξ τ ≤ M) (hE₁0 : 0 ≤ E₁) (hE₁ : ∀ ξ, |ξ| ≤ R → ∫ τ in a..b, h ξ τ ^ 2 ≤ E₁)
    (hE₂ : ∀ ξ, ∫ τ in a..b, h ξ τ ^ 2 ≤ E₂) {F : ℝ → ℝ}
    (hF0 : ∀ τ, 0 ≤ F τ) (hF : ∀ τ, F τ ≤ c * ∫ ξ, w ξ * h ξ τ) :
    ∫ τ in a..b, F τ ^ 2 ≤
      c ^ 2 * (∫ ξ, w ξ) * (E₁ * (∫ ξ, w ξ) + E₂ * ∫ ξ in {ξ : ℝ | R < |ξ|}, w ξ) := by
  set μ := volume.restrict <| Set.Ioc a b
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set W := ∫ ξ, w ξ
  have hW : 0 ≤ W := integral_nonneg hw0
  -- the integrand `w(ξ) h(ξ, τ)²` is integrable on `(a, b] × ℝ`
  set f : ℝ → ℝ → ℝ := fun τ ξ => w ξ * h ξ τ ^ 2
  have hf : Integrable (Function.uncurry f) <| μ.prod volume := by
    refine Integrable.mono' (integrable_const (M ^ 2) |>.mul_prod hw) ?_
      <| Filter.Eventually.of_forall fun p => ?_
    · exact hw.aestronglyMeasurable.comp_snd.mul
        (hh.comp continuous_swap |>.pow 2).aestronglyMeasurable
    · simp only [Function.uncurry, f, Real.norm_eq_abs]
      rw [abs_of_nonneg <| mul_nonneg (hw0 _) <| sq_nonneg _, mul_comm <| M ^ 2]
      gcongr
      · exact hw0 _
      · exact hh0 _ _
      · exact hhM _ _
  -- pointwise Cauchy–Schwarz in `ξ`
  have hCS : ∀ τ, F τ ^ 2 ≤ c ^ 2 * W * ∫ ξ, f τ ξ := by
    intro τ
    have hM : ∀ ξ, |h ξ τ| ≤ M := fun ξ => by
      grind
    have h₁ := OneSided.sq_integral_mul_le hw hw0
      (hh.comp <| continuous_id.prodMk continuous_const).aestronglyMeasurable hM
    calc _ ≤ (c * ∫ ξ, w ξ * h ξ τ) ^ 2 := pow_le_pow_left₀ (hF0 τ) (hF τ) 2
      _ = c ^ 2 * (∫ ξ, w ξ * h ξ τ) ^ 2 := by ring
      _ ≤ c ^ 2 * (W * ∫ ξ, w ξ * h ξ τ ^ 2) := by gcongr; exact h₁
      _ = _ := by ring
  -- the inner energies are at most `E₁ w(ξ) + E₂ 1_{|ξ| > R} w(ξ)`
  have hs : MeasurableSet {ξ : ℝ | R < |ξ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hin : ∀ ξ, ∫ τ in Set.Ioc a b, f τ ξ ≤
      E₁ * w ξ + E₂ * {ξ : ℝ | R < |ξ|}.indicator w ξ := by
    intro ξ
    simp only [f]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hab]
    by_cases hξ : R < |ξ|
    · rw [Set.indicator_of_mem <| show ξ ∈ {ξ : ℝ | R < |ξ|} from hξ]
      nlinarith [mul_le_mul_of_nonneg_left (hE₂ ξ) (hw0 ξ), mul_nonneg hE₁0 (hw0 ξ)]
    · rw [Set.indicator_of_notMem <| show ξ ∉ {ξ : ℝ | R < |ξ|} from hξ, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (hE₁ ξ <| not_lt.1 hξ) (hw0 ξ)]
  have hi₂ :=
    hw.const_mul E₁ |>.add <| hw.indicator hs |>.const_mul E₂
  rw [intervalIntegral.integral_of_le hab]
  calc _ ≤ ∫ τ in Set.Ioc a b, c ^ 2 * W * ∫ ξ, f τ ξ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ => sq_nonneg _)
          (hf.integral_prod_left.const_mul _) <| Filter.Eventually.of_forall hCS
    _ = c ^ 2 * W * ∫ ξ, ∫ τ in Set.Ioc a b, f τ ξ := by
        rw [integral_const_mul, integral_integral_swap hf]
    _ ≤ c ^ 2 * W * ∫ ξ, (E₁ * w ξ + E₂ * {ξ : ℝ | R < |ξ|}.indicator w ξ) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
          integral_nonneg fun τ => mul_nonneg (hw0 ξ) <| sq_nonneg _) hi₂
          <| Filter.Eventually.of_forall hin) <| by positivity
    _ = _ := by
        rw [integral_add (hw.const_mul E₁) <| hw.indicator hs |>.const_mul E₂, integral_const_mul,
          integral_const_mul, integral_indicator hs]

end

/-!
# Boxes, classes, characters and separation (tuple part)

E6 of `blueprint/two_sided_correlation.md` §6.3 (PD (6.32); WD §§5.4–5.5).
The twisted polynomial of the tuple part is a sum over `w = p_s p_l u` (`twistedSum_eq`); fix
the dyadic boxes `p_s ∈ (2^i, 2^{i+1}]`, `p_l ∈ (2^j, 2^{j+1}]`, `u ∈ (2^l, 2^{l+1}]` and the
classes `p_s ≡ α`, `u ≡ β` mod `k`, and expand `e(hαβ p_l/k)` over the characters of `p_l`
with the vendored `Erdos821.P5Marked.e_eq_sum_cchi` (`phase_eq_sum_boxSet`,
`tripleSum_eq_sum_boxSet`). The cutoff `ψ₁(p_s p_l u/Y)` is
separated by its Mellin density (`boxSum_eq_integral`).
-/

/-! ### The tuple sum -/

open Finset MeasureTheory

/-- `w ↦ (w/p_s/p_l)` is a bijection from the `w ∈ [⌈Y⌉, ⌊2Y⌋]` with `p_s ∣ w`, `p_l ∣ w/p_s`
onto the `u ∈ (1, ⌊2Y⌋]` with `p_s p_l u ∈ [⌈Y⌉, ⌊2Y⌋]`, when `p_s p_l < Y`. -/
theorem sum_filter_dvd_eq {Y : ℝ} {ps pl : ℕ} (hps : 0 < ps) (hpl : 0 < pl)
    (hY : ((ps * pl : ℕ) : ℝ) < Y) (G : ℕ → ℕ → ℂ) :
    ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, (if ps ∣ w ∧ pl ∣ w / ps then G w <| w / ps / pl else 0) =
      ∑ u ∈ Ioc 1 ⌊2 * Y⌋₊ |>.filter (ps * pl * · ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊),
        G (ps * pl * u) u := by
  rw [← sum_filter]
  refine sum_nbij' (· / ps / pl) (ps * pl * ·) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_Icc] at hw
    obtain ⟨⟨hw₁, hw₂⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hw
    have hb' : w / ps / pl = b := by
      rw [hb, Nat.mul_div_cancel_left _ hpl]
    have hw : w = ps * pl * b := by
      rw [ha, Nat.mul_div_cancel_left _ hps] at hb
      rw [ha, hb]
      ring
    simp only [mem_filter, mem_Ioc, mem_Icc, hb']
    have hYw := Nat.ceil_le.1 hw₁
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · by_contra h
      have hb1 : b ≤ 1 := by omega
      have : ((ps * pl * b : ℕ) : ℝ) ≤ ((ps * pl : ℕ) : ℝ) := by
        have := Nat.mul_le_mul_left (ps * pl) hb1
        rw [mul_one] at this
        exact_mod_cast this
      rw [← hw] at this
      linarith
    · exact le_trans (Nat.le_mul_of_pos_left b <| Nat.mul_pos hps hpl) <| le_of_eq_of_le hw.symm hw₂
    · omega
    omega
  · intro u hu
    simp only [mem_filter] at hu ⊢
    refine ⟨hu.2, dvd_mul_of_dvd_left (dvd_mul_right ps pl) u, ?_⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ hps]
    exact dvd_mul_right pl u
  · intro w hw
    simp only [mem_filter] at hw
    obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hw
    rw [ha, Nat.mul_div_cancel_left _ hps] at hb ⊢
    rw [hb, Nat.mul_div_cancel_left _ hpl]
    ring
  · intro u _
    rw [mul_assoc, Nat.mul_div_cancel_left _ hps, Nat.mul_div_cancel_left _ hpl]
  · intro w hw
    simp only [mem_filter] at hw
    obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hw
    have hb' : w / ps / pl = b := by rw [hb, Nat.mul_div_cancel_left _ hpl]
    rw [hb', ← show w = ps * pl * b by
      rw [ha, Nat.mul_div_cancel_left _ hps] at hb
      rw [ha, hb]
      ring]

/-- **The tuple sum.** For a cutoff `ψ₁` supported in `[1, 2]`, sets `s`, `sp` of positive
integers with `p_s p_l < Y`:
`∑_{w ∈ [⌈Y⌉, ⌊2Y⌋]} ψ₁(w/Y) F(w) ∑_{p_s ∣ w} ∑_{p_l ∣ w/p_s} c(w/p_s/p_l) =
∑_{p_s, p_l} ∑_{u ∈ (1, ⌊2Y⌋]} ψ₁(p_s p_l u/Y) F(p_s p_l u) c(u)`. -/
theorem twistedSum_eq {Y : ℝ} (s sp : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) (hsp : ∀ p ∈ sp, 0 < p)
    (hsmall : ∀ ps ∈ s, ∀ pl ∈ sp, ((ps * pl : ℕ) : ℝ) < Y) (ψ₁ : ℝ → ℂ)
    (hψ : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (F cf : ℕ → ℂ) (hY : 0 < Y) :
    ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ₁ (w / Y) * F w *
        ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl) =
      ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ Ioc 1 ⌊2 * Y⌋₊,
        ψ₁ ((ps * pl * u : ℕ) / Y) * F (ps * pl * u) * cf u := by
  have h₁ : ∀ w : ℕ, ψ₁ (w / Y) * F w *
      ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl) =
      ∑ ps ∈ s, ∑ pl ∈ sp, if ps ∣ w ∧ pl ∣ w / ps then
        ψ₁ ((ps * pl * (w / ps / pl) : ℕ) / Y) * F (ps * pl * (w / ps / pl)) *
          cf (w / ps / pl) else 0 := by
    intro w
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun ps _ => ?_
    split_ifs with hps
    · rw [mul_sum, sum_filter]
      refine sum_congr rfl fun pl _ => ?_
      by_cases hpl : pl ∣ w / ps
      · rw [ite_eq_left hpl, ite_eq_left ⟨hps, hpl⟩]
        rw [show ps * pl * (w / ps / pl) = w by
          rw [mul_assoc, Nat.mul_div_cancel' hpl, Nat.mul_div_cancel' hps]]
      grind
    · exact (sum_eq_zero fun pl _ => ite_eq_right fun h => hps h.1).symm
  simp_rw [h₁]
  rw [sum_comm]
  refine sum_congr rfl fun ps hps => ?_
  rw [sum_comm]
  refine sum_congr rfl fun pl hpl => ?_
  rw [sum_filter_dvd_eq (hs ps hps) (hsp pl hpl) (hsmall ps hps pl hpl)
    fun _ u => ψ₁ ((ps * pl * u : ℕ) / Y) * F (ps * pl * u) * cf u,
    sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rfl
  · -- outside `[⌈Y⌉, ⌊2Y⌋]` the cutoff vanishes
    have hψ0 : ψ₁ ((ps * pl * u : ℕ) / Y) = 0 := by
      by_contra h
      obtain ⟨h₁, h₂⟩ := hψ _ h
      apply hu
      rw [mem_Icc]
      constructor
      · exact Nat.ceil_le.2 <| by rwa [le_div_iff₀ hY, one_mul] at h₁
      · exact Nat.le_floor <| by rwa [div_le_iff₀ hY] at h₂
    rw [hψ0, zero_mul, zero_mul]

/-! ### Boxes, classes and characters -/

/-- The dyadic box of `p ≥ 2`: `p ∈ (2^i, 2^{i+1}]` for `i = boxIndex p`. -/
def boxIndex (p : ℕ) : ℕ := Nat.log 2 <| p - 1

/-- `boxIndex p = i` iff `p ∈ (2^i, 2^{i+1}]`, for `p ≥ 2`. -/
theorem boxIndex_eq_iff {p i : ℕ} (hp : 2 ≤ p) : boxIndex p = i ↔ 2 ^ i < p ∧ p ≤ 2 ^ (i + 1) := by
  rw [boxIndex, Nat.log_eq_iff <| Or.inr ⟨one_lt_two, by omega⟩]
  constructor
  · grind
  grind

/-- The boxes below `N₀ ≥ 1` cover `[1, 2^{N₀}]`. -/
theorem boxIndex_lt {p N₀ : ℕ} (hN₀ : 1 ≤ N₀) (hp : p ≤ 2 ^ N₀) : boxIndex p < N₀ := by
  rw [boxIndex]
  rcases Nat.eq_zero_or_pos <| p - 1 with h | h
  · rw [h, Nat.log_zero_right]
    omega
  · exact Nat.log_lt_of_lt_pow h.ne' <| by omega

/-- The index set of boxes, classes and characters. -/
noncomputable def boxSet (N₀ k : ℕ) :
    Finset (((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × DirichletCharacter ℂ k) :=
  ((range N₀ ×ˢ range N₀) ×ˢ range N₀) ×ˢ ((range k ×ˢ range k) ×ˢ univ)

/-- There are at most `N₀³ k³` boxes, classes and characters. -/
theorem card_boxSet_le (N₀ k : ℕ) [NeZero k] : #(boxSet N₀ k) ≤ N₀ ^ 3 * k ^ 3 := by
  rw [boxSet, card_product, card_product, card_product, card_product, card_product,
    card_range, card_range, card_univ]
  have := OneSided.card_dirichletCharacter_le k
  calc _ ≤
      N₀ * N₀ * N₀ * (k * k * k) := by gcongr
    _ = _ := by ring

/-- The condition that `(p_s, p_l, u)` lies in the box and classes of `m`. -/
def InBox {k : ℕ} (m : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × DirichletCharacter ℂ k)
    (ps pl u : ℕ) : Prop :=
  (boxIndex ps = m.1.1.1 ∧ ps % k = m.2.1.1) ∧ boxIndex pl = m.1.1.2 ∧
    boxIndex u = m.1.2 ∧ u % k = m.2.1.2

/-- `InBox` is decidable. -/
instance {k : ℕ} (m : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × DirichletCharacter ℂ k) (ps pl u : ℕ) :
    Decidable <| InBox m ps pl u := by
  unfold InBox
  infer_instance

/-- The rational phase by boxes, classes and characters: for `p_l` coprime to `k` and
`p_s, p_l, u` in the boxes below `N₀`,
`e(h p_s p_l u/k) = ∑_m [(p_s, p_l, u) ∈ m] c_χ(h, αβ) χ(p_l)`. -/
theorem phase_eq_sum_boxSet {k : ℕ} (hk : 1 ≤ k) (h : ℤ) {N₀ ps pl u : ℕ}
    (hps : boxIndex ps < N₀) (hpl : boxIndex pl < N₀) (hu : boxIndex u < N₀)
    (hcop : Nat.Coprime pl k) :
    Erdos821.Blueprint.Analytic.e (h * (ps * pl * u : ℕ) / k) =
      ∑ m ∈ boxSet N₀ k, if InBox m ps pl u then
        Erdos821.P5Marked.cchi k h m.2.2 (m.2.1.1 * m.2.1.2) * m.2.2 pl else 0 := by
  rw [← sum_filter]
  have hfil : (boxSet N₀ k).filter (InBox · ps pl u) =
      (({boxIndex ps} ×ˢ {boxIndex pl}) ×ˢ {boxIndex u}) ×ˢ
        (({ps % k} ×ˢ {u % k}) ×ˢ univ) := by
    ext ⟨⟨⟨i, j⟩, l⟩, ⟨⟨α, β⟩, χ⟩⟩
    rw [mem_filter]
    simp only [boxSet, InBox, mem_product, mem_range, mem_singleton, mem_univ, and_true]
    have h₁ : ps % k < k := Nat.mod_lt _ <| by omega
    have h₂ : u % k < k := Nat.mod_lt _ <| by omega
    constructor
    · simp_all
    · simp_all
  rw [hfil, singleton_product_singleton, singleton_product_singleton,
    singleton_product_singleton, sum_product, sum_singleton, sum_product, sum_singleton,
    ← Erdos821.P5Marked.e_eq_sum_cchi k hk h pl (ps % k * (u % k)) hcop]
  -- periodicity: `p_s u ≡ αβ mod k`
  set a := ps * u
  set b := ps % k * (u % k)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hdecomp : (h : ℝ) * ((ps * pl * u : ℕ) : ℝ) / k =
      (h : ℝ) * ((pl * b : ℕ) : ℝ) / k +
        ((h * pl * (((a / k : ℕ) : ℤ) - ((b / k : ℕ) : ℤ)) : ℤ) : ℝ) := by
    have ha : (a : ℝ) = ((a % k : ℕ) : ℝ) + k * ((a / k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mod_add_div a k |>.symm
    have hb : (b : ℝ) = ((b % k : ℕ) : ℝ) + k * ((b / k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mod_add_div b k |>.symm
    have hn : ((ps * pl * u : ℕ) : ℝ) = (pl : ℝ) * a := by
      simp only [a]
      push_cast
      ring
    have hq : ((h * pl * (((a / k : ℕ) : ℤ) - ((b / k : ℕ) : ℤ)) : ℤ) : ℝ) =
        (h : ℝ) * pl * (((a / k : ℕ) : ℝ) - ((b / k : ℕ) : ℝ)) := by
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [hq, hn, ha, Nat.mul_mod ps u k, Nat.cast_mul pl b, hb]
    field_simp
    ring
  rw [hdecomp, Erdos821.P5Marked.e_periodic]

/-- Splitting a triple sum by boxes, classes and characters. -/
theorem tripleSum_eq_sum_boxSet {ι : Type*} (M : Finset ι) (C : ι → ℕ → ℕ → ℕ → Prop)
    [∀ m ps pl u, Decidable <| C m ps pl u] (γ : ι → ℂ) (χ : ι → ℕ → ℂ) (s sp U : Finset ℕ)
    (Φ : ℕ → ℕ → ℕ → ℂ) :
    ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U,
        Φ ps pl u * ∑ m ∈ M, (if C m ps pl u then γ m * χ m pl else 0) =
      ∑ m ∈ M, γ m * ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U,
        if C m ps pl u then χ m pl * Φ ps pl u else 0 := by
  have h₁ : ∀ ps pl u, Φ ps pl u * ∑ m ∈ M, (if C m ps pl u then γ m * χ m pl else 0) =
      ∑ m ∈ M, γ m * (if C m ps pl u then χ m pl * Φ ps pl u else 0) := by
    intro ps pl u
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs
    · ring
    · ring
  exact Eq.trans
    (Eq.trans
      (sum_congr rfl fun ps _ => sum_congr rfl fun pl _ => sum_congr rfl fun u _ => h₁ ps pl u)
      <| sum_congr rfl fun ps _ => sum_congr rfl fun pl _ => sum_comm)
    <| Eq.trans (sum_congr rfl fun ps _ => sum_comm) <| Eq.trans sum_comm <| sum_congr rfl fun m _ => by simp only [mul_sum]

/-! ### Separation and Cauchy–Schwarz -/

/-- `(y : ℂ)^{is} = exp(i s log y)` for `y > 0`. -/
theorem ofReal_cpow_mul_I {y : ℝ} (hy : 0 < y) (s : ℝ) :
    (y : ℂ) ^ ((s : ℂ) * Complex.I) = Complex.exp (((Real.log y * s : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero <| by exact_mod_cast hy.ne', ← Complex.ofReal_log hy.le]
  push_cast
  ring_nf

/-- `(n/Y)^{iξ} n^{iτ} = Y^{-iξ} n^{i(τ + ξ)}` for `n, Y > 0`. -/
theorem div_cpow_mul_cpow {n : ℕ} (hn : 0 < n) {Y : ℝ} (hY : 0 < Y) (ξ τ : ℝ) :
    (((n : ℝ) / Y : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I) * (n : ℂ) ^ ((τ : ℂ) * Complex.I) =
      (Y : ℂ) ^ (((-ξ : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ (((τ + ξ : ℝ) : ℂ) * Complex.I) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ofReal_cpow_mul_I <| div_pos hn' hY, ofReal_cpow_mul_I hn', ofReal_cpow_mul_I hY,
    ofReal_cpow_mul_I hn', ← Complex.exp_add, ← Complex.exp_add, Real.log_div hn'.ne' hY.ne']
  congr 1
  push_cast
  ring

/-- `(∑ f)(z (∑ g)(∑ h)) = ∑∑∑ f (z (g h))`. -/
theorem sum_mul_mul_sum_mul_sum (A B C : Finset ℕ) (f g h : ℕ → ℂ) (z : ℂ) :
    (∑ a ∈ A, f a) * (z * ((∑ b ∈ B, g b) * ∑ c ∈ C, h c)) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a * (z * (g b * h c)) := by
  rw [Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- The box polynomial as a triple sum: `G(τ) = (YV)⁻¹ ∑ χ(p_l) c_u (p_s p_l u)^{iτ}`. -/
theorem boxPoly_eq_tripleSum {Y P V : ℝ} (hP : P ≠ 0) (sP spN uR : Finset ℕ) {k : ℕ}
    (χ : DirichletCharacter ℂ k) (c : ℕ → ℂ) (τ : ℝ) :
    boxPoly Y P V sP spN uR χ c τ =
      (((Y * V)⁻¹ : ℝ) : ℂ) * ∑ ps ∈ sP, ∑ pl ∈ spN, ∑ u ∈ uR,
        χ pl * (c u * ((ps * pl * u : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)) := by
  rw [boxPoly, sum_mul_mul_sum_mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun ps _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun pl _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.cast_mul (ps * pl) u, Complex.natCast_mul_natCast_cpow, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  push_cast
  field_simp

/-- The integral of a triple sum of integrable functions is the triple sum of the
integrals. -/
theorem integral_tripleSum {A B C : Finset ℕ} {f : ℕ → ℕ → ℕ → ℝ → ℂ}
    (hf : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, Integrable (f a b c)) :
    ∫ ξ, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c ξ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∫ ξ, f a b c ξ := by
  rw [integral_finsetSum _ fun a ha => integrable_finsetSum _ fun b hb =>
    integrable_finsetSum _ fun c hc => hf a ha b hb c hc]
  refine sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum _ fun b hb => integrable_finsetSum _ fun c hc => hf a ha b hb c hc]
  refine sum_congr rfl fun b hb => ?_
  rw [integral_finsetSum _ fun c hc => hf a ha b hb c hc]

/-- **Separation.** With a Mellin density `a` of `ψ₁`,
`(YV)⁻¹ ∑ χ(p_l) ψ₁(p_s p_l u/Y) c_u (p_s p_l u)^{i(t + σ)} =
∫ a(ξ) Y^{-2πiξ} G(t + σ + 2πξ) dξ`. -/
theorem boxSum_eq_integral {a : ℝ → ℂ} (ha : Integrable a) {ψ₁ : ℝ → ℂ}
    (hrep : ∀ y : ℝ, 0 < y →
      ψ₁ y = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
    {Y P V : ℝ} (hY : 0 < Y) (hP : P ≠ 0) {sP spN uR : Finset ℕ} (hsP : ∀ n ∈ sP, 0 < n)
    (hspN : ∀ n ∈ spN, 0 < n) (huR : ∀ n ∈ uR, 0 < n) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (c : ℕ → ℂ) (σ t : ℝ) :
    (((Y * V)⁻¹ : ℝ) : ℂ) * ∑ ps ∈ sP, ∑ pl ∈ spN, ∑ u ∈ uR,
        χ pl * (ψ₁ ((ps * pl * u : ℕ) / Y) *
          (c u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I))) =
      ∫ ξ, a ξ * (Y : ℂ) ^ (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I) *
        boxPoly Y P V sP spN uR χ c (t + σ + 2 * Real.pi * ξ) := by
  -- each term is integrable
  have hterm : ∀ (z : ℂ) (n : ℕ), 0 < n → Integrable fun ξ : ℝ =>
      z * (a ξ * ((n / Y : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) := by
    intro z n hn
    refine Integrable.const_mul ?_ z
    have hcont : Continuous fun ξ : ℝ =>
        ((n / Y : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
      simp_rw [ofReal_cpow_mul_I <| div_pos (Nat.cast_pos.2 hn) hY]
      fun_prop
    simpa only [mul_comm] using (ha.bdd_mul (c := 1) hcont.aestronglyMeasurable
      <| Filter.Eventually.of_forall fun ξ => by
        rw [ofReal_cpow_mul_I <| div_pos (Nat.cast_pos.2 hn) hY, Complex.norm_exp_ofReal_mul_I])
  have hn := fun ps hps pl hpl u hu =>
    Nat.mul_pos (Nat.mul_pos (hsP ps hps) <| hspN pl hpl) <| huR u hu
  -- expand `ψ₁` and exchange the sums with the integral
  have h₁ : (((Y * V)⁻¹ : ℝ) : ℂ) * ∑ ps ∈ sP, ∑ pl ∈ spN, ∑ u ∈ uR,
        χ pl * (ψ₁ ((ps * pl * u : ℕ) / Y) *
          (c u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I))) =
      ∑ ps ∈ sP, ∑ pl ∈ spN, ∑ u ∈ uR, ∫ ξ,
        (((Y * V)⁻¹ : ℝ) : ℂ) * χ pl * c u *
          ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I) *
        (a ξ * ((((ps * pl * u : ℕ) : ℝ) / Y : ℝ) : ℂ) ^
          (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sum]
    refine sum_congr rfl fun ps hps => ?_
    rw [mul_sum]
    refine sum_congr rfl fun pl hpl => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [integral_const_mul, ← hrep _ <| div_pos (by exact_mod_cast hn ps hps pl hpl u hu) hY]
    ring
  rw [h₁]
  rw [← integral_tripleSum fun ps hps pl hpl u hu => hterm _ _ <| hn ps hps pl hpl u hu]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun ξ => ?_
  simp only
  rw [boxPoly_eq_tripleSum hP]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun ps hps => sum_congr rfl fun pl hpl => sum_congr rfl fun u hu => ?_
  have h₃ := div_cpow_mul_cpow (hn ps hps pl hpl u hu) hY (2 * Real.pi * ξ) <| t + σ
  push_cast at h₃ ⊢
  grind

end Erdos408.TwoSided.TupleHigh
