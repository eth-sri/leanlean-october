module

public import Erdos408.TwoSided.Endpoint.Constant
public import Erdos408.TwoSided.Comparison.Arcs
public import Erdos408.TwoSided.Graph.Restore

/-!
# Package E: the endpoint mean square

Interface E of `blueprint/two_sided_correlation.md` §3.3 (PD §§6.4–6.6, S11–S19): the Mellin
mean square (6.24) of the first endpoint of a comparison, with any additive twist `e(hw/k)`,
`k ≤ L^{C_m}`, is `O(L^{-A₀})` under the premises AP1 and AP2. Split `|t| ≤ T₀ = x L^{C_m + 2}`
at `L^{B'}`, with `B' = max(B_min, B_con) + |E|`:

* `|t| ≤ L^{B'}`: Lemma E2 with the divisor model E1 (`exists_integral_lowFrequency_le`).
* `L^{B'} ≤ |t| ≤ T₀`: `𝒰 = 𝒰_tup - 𝒰_con + (𝒰 - 𝒰_tup + 𝒰_con)`. The tuple part uses AP1
  and AP2 (`exists_integral_tuple_high_le`), the constant part is unconditional
  (`exists_integral_const_high_le`), and the remainder lives on the exceptional positions
  of E3–E4 (`exists_integral_removal_le`).

The premise precision `A'` comes from the tuple part and does not depend on `E` (§1.3).
-/

@[expose] public section

namespace Erdos408.TwoSided

section
open Filter

/-- **Interface E.** For the fixed data, `m₀`, `C_m`, `A₀` and the derivative bounds `M₁` of
the pieces there is `A'` such that for every `E, κ'` there is `C_E` with: eventually, under
`PrimeTwistBound x A' E C_m κ'` and `IntegerKernelBound x C_m κ'`, for all admissible data,
every pattern `C` with at most `m₀` free slots in the big groups, every test `b` that ignores
the small groups, every piece `ψ₁` supported in `[1, 2]`, scale
`Y ∈ [x e^{L^{0.38}}, x e^{L^{0.47}}]`, twist `|σ| ≤ L^{C_m}` and centre `h/k`, `k ≤ L^{C_m}`,
`∫_{|t| ≤ T₀} |Y⁻¹ ∑_w 𝒰(w) e(hw/k) w^{it}|² dt ≤ C_E L^{-A₀}`. -/
theorem exists_endpoint_meanSquare
    (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ)
    (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hc₀ : 0 < c₀)
    (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c)
    (m₀ : ℕ) (Cm A₀ : ℝ) (M₁ : ℕ → ℝ) :
    ∃ A' : ℝ, ∀ E κ' : ℝ, ∃ CE : ℝ, ∀ᶠ x : ℝ in atTop,
      PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
          (∀ g, (C g).card ≤ m₀) → (∀ g ∉ big, C g = ∅) → (∀ p, ‖b p‖ ≤ 1) →
          (∀ p p', (∀ g ∈ big, p g = p' g) → b p = b p') →
        ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
          (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) → (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∀ (Y σ : ℝ) (k : ℕ) (h : ℤ),
          x * Real.exp (Real.log x ^ᵣ 0.38) ≤ Y →
          Y ≤ x * Real.exp (Real.log x ^ᵣ 0.47) →
          |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
          ∫ t in -(x * Real.log x ^ (Cm + 2))..(x * Real.log x ^ (Cm + 2)),
              ‖(Y : ℂ)⁻¹ * ∑ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
                  endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w *
                    Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
                    (w : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
            CE * Real.log x ^ (-A₀) := by
  obtain ⟨A', Bmin, htup⟩ := exists_integral_tuple_high_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d
    hq hq₁ hq₀ hq₀₁ hvlo halo hal hahi hc m₀ Cm A₀ M₁
  obtain ⟨Bcon, hcon⟩ := exists_integral_const_high_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d
    hq hq₁ hq₀ hq₀₁ hvlo halo hal hahi hc m₀ Cm A₀ M₁
  obtain ⟨CR, herr⟩ := exists_integral_removal_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d hq hq₁
    hq₀ hq₀₁ hvlo halo hal hahi hc m₀ Cm M₁
  refine ⟨A', fun E κ' => ?_⟩
  -- the split point `L^{B'}`
  set B' : ℝ := max Bmin Bcon + |E| with hB'
  have hB₁ : Bmin ≤ B' := by linarith [le_max_left Bmin Bcon, abs_nonneg E]
  have hB₂ : E + Bmin ≤ B' := by linarith [le_max_left Bmin Bcon, le_abs_self E]
  have hB₃ : Bcon ≤ B' := by linarith [le_max_right Bmin Bcon, abs_nonneg E]
  obtain ⟨CT, htupx⟩ := htup E κ' B' hB₁ hB₂
  obtain ⟨CK, hconx⟩ := hcon B' hB₃
  obtain ⟨CL, hlowx⟩ := exists_integral_lowFrequency_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d hq
    hq₁ hq₀ hq₀₁ hvlo halo hal hahi hc m₀ Cm A₀ M₁ B'
  refine ⟨CL + 6 * (|CT| + |CK| + 2), ?_⟩
  filter_upwards [htupx, hconx, hlowx, herr,
    OneSided.eventually_mul_rpow_mul_exp_le (by norm_num : (0 : ℝ) < 0.27) 1 CR A₀,
    eventually_exp_neg_margin_le hc (A₀ + CR), eventually_log_rpow_le_self B',
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop 0]
    with x htupx hconx hlowx herr he₁ he₂ hxB hT hL hx0
  intro hAP1 hAP2 ι _ _ P big hadm r a u v Bc hin hsl hBc J C b hC hCb hb hbb ψ₁ hψ hψs hψd Y σ
    k h hY₁ hY₂ hσ hk₁ hk₂
  simp only [Function.comp_apply] at hT
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hY0 := lt_of_lt_of_le (by positivity) hY₁
  -- a small group
  obtain ⟨gs, hgs⟩ : ∃ gs, gs ∉ big := by
    obtain ⟨gs, hgs⟩ := Finset.card_pos.1 <| by
      have := hadm.2.1
      exact_mod_cast lt_of_lt_of_le (mul_pos hc₀ hT) this
    exact ⟨gs, Finset.mem_sdiff.1 hgs |>.2⟩
  -- the pieces
  set U := endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ
  set Ut := tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ
  set Uc := constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ
  set Ue : ℕ → ℂ := fun w => U w - Ut w + Uc w
  set T₀ := x * L ^ (Cm + 2)
  have hT₀ : L ^ B' ≤ T₀ := by
    exact le_trans hxB <| le_of_eq_of_le (mul_one x).symm <| mul_le_mul_of_nonneg_left (by
        have hCm : 0 ≤ Cm := by
          by_contra hneg
          have : L ^ Cm < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL <| by linarith
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
          linarith
        exact Real.one_le_rpow hL.le <| by linarith) hx0.le
  have hLB : 0 ≤ L ^ B' := by positivity
  have hdec : U = fun w => Ut w - Uc w + Ue w := by
    funext w
    simp only [Ue]
    ring
  obtain ⟨ht₁, ht₂⟩ := htupx hAP1 hAP2 P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC hCb hb
    hbb ψ₁ hψ hψs hψd Y σ k h hY₁ hY₂ hσ hk₁ hk₂
  obtain ⟨hc₁, hc₂⟩ := hconx P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC hCb hb hbb ψ₁ hψ
    hψs hψd Y σ k h hY₁ hY₂ hσ hk₁ hk₂
  have hlo := hlowx P big hadm r a u v Bc hin hsl hBc J C b hC hb ψ₁ hψ hψs hψd Y σ k h hY₁
    hY₂ hσ hk₁ hk₂
  have he := herr P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC hCb hb hbb ψ₁ hψ hψs hψd Y
    σ k h hY₁ hY₂ hσ hk₁ hk₂
  rw [one_mul] at he₁
  -- the remainder is at most `2 L^{-A₀}`
  have hemar := he₂
  have hR : ∫ t in -T₀..T₀, ‖twistedPoly Y Ue h k t‖ ^ 2 ≤ 2 * L ^ (-A₀) := by
    refine he.trans ?_
    rw [mul_add]
    have : L ^ CR * Real.exp (-(c * L / Real.log L ^ 20)) ≤ L ^ (-A₀) := by
      calc L ^ CR * Real.exp (-(c * L / Real.log L ^ 20)) ≤ L ^ CR * L ^ (-(A₀ + CR)) := by
            gcongr
        _ = L ^ (-A₀) := by rw [← Real.rpow_add hL0]; ring_nf
    linarith
  -- each high range
  have hhigh : ∀ t₁ t₂ : ℝ, -T₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T₀ →
      (∫ t in t₁..t₂, ‖twistedPoly Y Ut h k t‖ ^ 2) ≤ CT * L ^ (-A₀) →
      (∫ t in t₁..t₂, ‖twistedPoly Y Uc h k t‖ ^ 2) ≤ CK * L ^ (-A₀) →
      ∫ t in t₁..t₂, ‖twistedPoly Y U h k t‖ ^ 2 ≤ 3 * (|CT| + |CK| + 2) * L ^ (-A₀) := by
    intro t₁ t₂ h₁ h₁₂ h₂ hTt hCt
    rw [hdec]
    refine integral_norm_twistedPoly_sub_add_le hY0 Ut Uc Ue h k h₁₂ |>.trans ?_
    have hEt := integral_norm_twistedPoly_sq_mono hY0 Ue h k h₁ h₁₂ h₂ |>.trans hR
    have hp : 0 < L ^ (-A₀) := by positivity
    nlinarith [le_abs_self CT, le_abs_self CK]
  -- split `[-T₀, T₀]` at `±L^{B'}`
  have hi : ∀ t₁ t₂ : ℝ,
      IntervalIntegrable (‖twistedPoly Y U h k ·‖ ^ 2) MeasureTheory.volume t₁ t₂ :=
    continuous_norm_twistedPoly_sq hY0 U h k |>.intervalIntegrable
  show ∫ t in -T₀..T₀, ‖twistedPoly Y U h k t‖ ^ 2 ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-T₀) <| -(L ^ B'))
    <| hi (-(L ^ B')) T₀, ← intervalIntegral.integral_add_adjacent_intervals
    (hi (-(L ^ B')) <| L ^ B') <| hi (L ^ B') T₀]
  have h₁ := hhigh (-T₀) (-(L ^ B')) le_rfl (by linarith) (by linarith) ht₂ hc₂
  have h₂ := hhigh (L ^ B') T₀ (by linarith) hT₀ le_rfl ht₁ hc₁
  linarith

end

/-!
# The comparison bound

Interface C of `blueprint/two_sided_correlation.md` §3.3 (PD §6.3, S5–S10): each stripped
comparison correlation is `O(L^{-A''})` under the premises AP1 and AP2.

* §5.1 (`Comparison/Separation.lean`): a second Mellin separation and a partition of unity
  write `strippedComparison = ∫ a(ξ) x^{-iσ} ∑_m y_m Y_m⁻¹ 𝔅_m dξ`, and `|Y_m⁻¹ 𝔅_m| ≤ L^{C₅}`.
* §§5.2–5.4 (`Comparison/Multiplier.lean`, `Comparison/Arcs.lean`): for `|ξ| ≤ L^{C_f}`, the
  minor arcs and the local Mellin energy bound `|Y_m⁻¹ 𝔅_m|` by the mean square (6.24), which
  interface E (`Endpoint.lean`) bounds by `C_E L^{-A_SM}`.

The constants: `A_m = A'' + K_Ψ`, the arc exponents `(C_arc, C_cost)`,
`C_m = max(C_arc, C_f + 3)` (so `|σ| = 2π|ξ| ≤ L^{C_m}`), `A_SM = 2(A'' + K_Ψ + C_cost)`; the
witness `A'` is interface E's at `(m₀, C_m, A_SM, M₁)`, and none of them depends on `E` (§1.3).
-/

open Filter

/-- **Interface C.** For the fixed data, `m₀` and `A''` there are `A'` and `C_m` such that for
every `E, κ'` there is `C_C` with: eventually, under `PrimeTwistBound x A' E C_m κ'` and
`IntegerKernelBound x C_m κ'`, for groups as in (6.1), all admissible data and every
comparison pattern, `|strippedComparison| ≤ C_C L^{-A''}`. -/
theorem exists_comparison_bound
    (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ) (M : ℕ → ℝ)
    (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hc₀ : 0 < c₀)
    (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c)
    (hκ : 1 < κ) (m₀ : ℕ) (A'' : ℝ) :
    ∃ A' Cm : ℝ, ∀ E κ' : ℝ, ∃ CC : ℝ, ∀ᶠ x : ℝ in atTop,
      PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
          (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
          CoreAdmissible B₀ x P G → CutoffAdmissible κ CΨ M x Ψ →
          ∀ (J : ℕ) (Aν Bν : ι → Finset (Fin J)) (φ φ' ψ ψ' : ℕ → ℂ) (U U' : ℝ),
            ComparisonPattern m₀ big Aν Bν φ φ' ψ ψ' U U' →
            ‖strippedComparison x q₀ P Aν Bν φ φ' ψ ψ' (centeredCore x q a u v Bc) G Ψ‖ ≤
              CC * Real.log x ^ (-A'') := by
  obtain ⟨n, ψ₁, y, M₁, hψ, hy, hsum⟩ := exists_partition κ hκ
  obtain ⟨Cf, KΨ, -, hmel⟩ := exists_mellinCutoff κ CΨ M hκ
  obtain ⟨C₅, habs⟩ := exists_norm_comparisonBilinear_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d
    B₀ κ hq hq₁ hq₀ hq₀₁ hvlo halo hc hκ m₀ <| M₁ 0
  obtain ⟨Carc, Ccost, harc⟩ := exists_norm_comparisonBilinear_le_arcs q q₀ c₀ C₀ vlo vhi alo
    ahi K₀ CN c d B₀ κ hq hq₁ hq₀ hq₀₁ hvlo halo hc hκ m₀ M₁ <| A'' + KΨ
  set Cm : ℝ := max Carc <| Cf + 3 with hCm
  obtain ⟨A', hE⟩ := exists_endpoint_meanSquare q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d hq hq₁ hq₀
    hq₀₁ hc₀ hvlo halo hal hahi hc m₀ Cm (2 * (A'' + KΨ + Ccost)) M₁
  refine ⟨A', Cm, fun E κ' => ?_⟩
  obtain ⟨CE, hEx⟩ := hE E κ'
  obtain ⟨Karc, harcx⟩ := harc Cm (le_max_left _ _) <| A'' + KΨ + Ccost
  obtain ⟨KA, hKA, hmelx⟩ := hmel (|A''| + |C₅| + 1) <| by positivity
  set yb : ℝ := 2 * κ * Real.exp 2 with hyb
  refine ⟨n * yb * (|Karc| * (2 + Real.sqrt |CE|) + KA), ?_⟩
  filter_upwards [hEx, harcx, habs, hmelx,
    eventually_strippedComparison_eq q q₀ c₀ C₀ vlo vhi κ hκ m₀ (fun m => hψ m |>.2.1) hy hsum,
    Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with x hEx harcx habs hmelx hsep hL hx0
  intro hAP1 hAP2 ι _ _ P big hadm r a u v Bc G Ψ hin hsl hBc hco hcu J Aν Bν φ φ' ψ ψ' U U'
    hpat
  obtain ⟨α, hαi, hα₁, hαrep, hαt⟩ := hmelx Ψ hcu
  rw [hsep P big hadm a u v Bc G Ψ J Aν Bν φ φ' ψ ψ' U U' hpat α hαi hcu.2.1 hαrep]
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hyb0 : 0 ≤ yb := by positivity
  -- the source test reads only the big groups
  have hCcard := fun g => hpat.1 g |>.2
  have hCbig : ∀ g ∉ big, Aν g ∪ Bν g = ∅ := fun g hg => by
    rw [hpat.2.1 g hg |>.1, hpat.2.1 g hg |>.2, Finset.empty_union]
  have hb₁ : ∀ p : ι → Fin (J + 1) → ℕ, ‖ψ' <| slotProduct Bν fun g i => p g i.castSucc‖ ≤ 1 :=
    fun p => hpat.2.2.2.1 _ |>.2.2.2
  have hbb : ∀ p p' : ι → Fin (J + 1) → ℕ, (∀ g ∈ big, p g = p' g) →
      ψ' (slotProduct Bν fun g i => p g i.castSucc) =
        ψ' (slotProduct Bν fun g i => p' g i.castSucc) := by
    intro p p' hpp
    congr 1
    refine Finset.prod_congr rfl fun g _ => ?_
    show ∏ i ∈ Bν g, p g i.castSucc = ∏ i ∈ Bν g, p' g i.castSucc
    by_cases hg : g ∈ big
    · rw [hpp g hg]
    · rw [hpat.2.1 g hg |>.2, Finset.prod_empty, Finset.prod_empty]
  -- the bound at frequencies `|ξ| ≤ L^{C_f}`
  have hσL : ∀ ξ : ℝ, |ξ| ≤ L ^ Cf → |2 * Real.pi * ξ| ≤ L ^ Cm := by
    intro ξ hξ
    have hL3 : 2 * Real.pi ≤ L ^ᵣ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [Real.pi_le_four, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3]
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact le_trans
      (mul_le_mul hL3 hξ (abs_nonneg _) <| by positivity)
      <| le_of_eq_of_le (by rw [Real.rpow_add hL0]; ring) <| Real.rpow_le_rpow_of_exponent_le hL1 <| le_max_right _ _
  have hsq : Real.sqrt (CE * L ^ (-(2 * (A'' + KΨ + Ccost)))) ≤
      Real.sqrt |CE| * L ^ (-(A'' + KΨ + Ccost)) := le_of_le_of_eq (Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_right (le_abs_self _) <| by positivity) <| by
          rw [Real.sqrt_mul <| abs_nonneg _, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hL0.le]
          congr 2
          ring
  have hpiece : ∀ ξ : ℝ, |ξ| ≤ L ^ Cf → ∀ m,
      ‖(((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
          comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m) (y m * (x * U * U'))
            (2 * Real.pi * ξ)‖ ≤
        |Karc| * (2 + Real.sqrt |CE|) * L ^ (-(A'' + KΨ)) := by
    intro ξ hξ m
    have h := harcx P big hadm r a u v Bc G hin hsl hBc hco J Aν Bν φ φ' ψ ψ' U U' hpat (ψ₁ m)
      (hψ m).1 (hψ m).2.1 (hψ m).2.2 (y m) (2 * Real.pi * ξ)
      (CE * L ^ (-(2 * (A'' + KΨ + Ccost)))) (hy m).1 (hy m).2
      fun hY₁ hY₂ k h hk₁ hk₂ => hEx hAP1 hAP2 P big hadm r a u v Bc hin hsl hBc J
        (fun g => Aν g ∪ Bν g) (fun p => ψ' <| slotProduct Bν fun g i => p g i.castSucc) hCcard
        hCbig hb₁ hbb (ψ₁ m) (hψ m).1 (hψ m).2.1 (hψ m).2.2 (y m * (x * U * U'))
        (2 * Real.pi * ξ) k h hY₁ hY₂ (hσL ξ hξ) hk₁ hk₂
    refine h.trans ?_
    have e₁ : L ^ Ccost * L ^ (-(A'' + KΨ + Ccost)) = L ^ (-(A'' + KΨ)) := by
      rw [← Real.rpow_add hL0]
      ring_nf
    have hp : 0 ≤ L ^ (-(A'' + KΨ)) := by positivity
    calc _
        ≤ |Karc| * (L ^ (-(A'' + KΨ)) + L ^ Ccost * (Real.sqrt |CE| *
            L ^ (-(A'' + KΨ + Ccost)) + L ^ (-(A'' + KΨ + Ccost)))) := by
          refine mul_le_mul (le_abs_self _) ?_ (by positivity) <| abs_nonneg _
          gcongr
      _ = _ := by
          rw [show L ^ Ccost * (Real.sqrt |CE| * L ^ (-(A'' + KΨ + Ccost)) +
              L ^ (-(A'' + KΨ + Ccost))) = (Real.sqrt |CE| + 1) *
              (L ^ Ccost * L ^ (-(A'' + KΨ + Ccost))) by ring, e₁]
          ring
  -- the sum over the pieces
  have hsum_le : ∀ ξ B : ℝ, 0 ≤ B →
      (∀ m, ‖(((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
          comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m) (y m * (x * U * U'))
            (2 * Real.pi * ξ)‖ ≤ B) →
      ‖(x : ℂ) ^ (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) *
          ∑ m, (y m : ℂ) * ((((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
            comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m)
              (y m * (x * U * U')) (2 * Real.pi * ξ))‖ ≤ n * yb * B := by
    intro ξ B hB0 hB
    rw [norm_mul, show ∀ ξ : ℝ, ‖(x : ℂ) ^ (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))‖ = 1 by
      intro ξ
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp, one_mul]
    refine norm_sum_le _ _ |>.trans ?_
    calc _
        ≤ ∑ _m : Fin n, yb * B := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg <| le_trans (by positivity) (hy m).1]
          exact mul_le_mul (hy m).2 (hB m) (norm_nonneg _) hyb0
      _ = _ := by
          simp <;> ring
  have h₁ :=
    fun ξ hξ => hsum_le ξ _ (by positivity) <| hpiece ξ hξ
  have h₂ :=
    fun ξ => hsum_le ξ _ (by positivity) fun m => habs P big hadm r a u v Bc G hin hsl hBc hco
      J Aν Bν φ φ' ψ ψ' U U' hpat (ψ₁ m) (y m) (2 * Real.pi * ξ) (hψ m).2.1
      (fun z => by simpa using hψ m |>.2.2 0 z) (hy m).1 (hy m).2
  refine norm_integral_mul_le_of_split hαi (by positivity) h₁ h₂ |>.trans ?_
  have e₁ : L ^ (-(A'' + KΨ)) * L ^ KΨ = L ^ (-A'') := by
    rw [← Real.rpow_add hL0]
    ring_nf
  have e₂ : L ^ C₅ * L ^ (-(|A''| + |C₅| + 1)) ≤ L ^ (-A'') := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 <| by linarith [le_abs_self A'', le_abs_self C₅]
  calc _ ≤ n * yb * (|Karc| * (2 + Real.sqrt |CE|) * (L ^ (-(A'' + KΨ)) * L ^ KΨ) +
          KA * (L ^ C₅ * L ^ (-(|A''| + |C₅| + 1)))) :=
      le_of_le_of_eq (add_le_add (mul_le_mul_of_nonneg_left hα₁ <| by positivity)
          <| mul_le_mul_of_nonneg_left hαt <| by positivity) <| by ring
    _ ≤ n * yb * (|Karc| * (2 + Real.sqrt |CE|) * L ^ (-A'') + KA * L ^ (-A'')) := by
        rw [e₁]
        gcongr
    _ = _ := by ring

end Erdos408.TwoSided
