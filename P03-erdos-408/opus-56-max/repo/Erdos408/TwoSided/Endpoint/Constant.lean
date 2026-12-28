module

public import Erdos408.TwoSided.Endpoint.Constant.Bounds
public import Erdos408.TwoSided.Endpoint.Constant.Growth
public import Erdos408.TwoSided.Endpoint.Tuple

/-!
# The constant part at high times

S19 of `blueprint/two_sided_correlation.md` §6.6 (E10), in place of PD (6.40)–(6.42). The
constant residual `N(t') = R⁻¹ ∑_{n ≡ β} c'(n) n^{it'}` has scale `R ≍ Y/P > x`, so its
progression sums at scales `R/d > x` are beyond the premise `IntegerKernelBound`; the
unconditional `IntegerKernel.norm_sum_filter_modEq_le` has no upper scale bound and covers
them.

* `eventually_norm_modelProgression_le`: the model part `N₀` of the constant residual is
  `≤ L^{C₈} (12/|t'| + x^{-1/150})` pointwise.
* `exists_integral_const_high_le`: the part of the mean square (6.24) of `𝒰_con` over
  `L^{B'} ≤ |t| ≤ T₀` is `O(L^{-A₀})` for `B' ≥ B_con`, unconditionally.

The proof lives in `Constant/`: E10.2 on intervals (`Kernel`), the boxes of E6 with an
elementary separation along a geometric grid in place of the Mellin cutoff (`Boxes`), one box
(`Piece`, `High`), the size facts U6 (`Bounds`), elementary facts (`Glue`) and the exponents
(`Growth`); U7 and U9 are in `Setup.lean`.
-/

public section

namespace Erdos408.TwoSided

open Filter

namespace ConstHigh

open scoped Classical in
/-- **S19 on one side, for fixed `x`.** The inputs of `exists_integral_const_high_le` at a fixed
`x` (the growth facts, E10.2, U6, U7, U9, S16 and a divisor model of the marks), for an interval
`[t₁, t₂]` of times `L^{B'} ≤ |t| ≤ T₀`: the mean square of `𝒰_con` is at most
`256 (8 M₁(0)² c₁ + 2 c₂) L^{-A₀}`. -/
theorem integral_constCoeff_side_le {q q₀ c₀ C₀ vlo vhi alo ahi } {K₀ } {CN c }
    {d : ℕ} (halo : 1 / 10 < alo) {Cm A₀ C₈ CW CNN KJ B' D As G : ℝ} {N : ℕ}
    {M₁ : ℕ → ℝ} (hD : 1 ≤ D) (hB'1 : 1 ≤ B') (hB'Cm : Cm + 1 ≤ B')
    (eA : -(2 * As) + 3 - D + 2 * CW ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm))
    (eB : -(2 * D) + 2 * C₈ - B' ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm))
    (eC : -(2 * D) + 2 * C₈ - G ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm))
    (eE : -(2 * D) + 1 - N ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm))
    (eF : -(5 * D) + 2 * ((d : ℝ) + 3) + 2 * (CW + 1) + 1 ≤ -(A₀ + 4 + 4 * D)) {x : ℝ}
    (hsc : 2 ≤ x ∧ 4 ≤ Real.log x ∧ x ^ (-(1 / 100 : ℝ)) ≤ Real.log x ^ (-G) ∧
      Real.exp (KJ * (Real.log x ^ (0.36 : ℝ) + Real.log x ^ (0.73 : ℝ) *
        Real.log (Real.log x))) * x ^ (-(1 / 150 : ℝ)) ≤ Real.log x ^ (-G) ∧
      Real.log x ^ (Cm + 2) * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
        Real.exp (Real.log x ^ (0.38 : ℝ)) ∧
      16 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x ∧
      2 * Real.log x ^ D ≤ Real.exp (Real.log x ^ (0.27 : ℝ)) ∧
      4 * Real.log x ^ D ≤ x ∧ Real.log x ^ B' ≤ x * Real.log x ^ (Cm + 2))
    (hE10 : ∀ (A : ℕ → ℂ) (R : ℝ) (k β lo hi : ℕ) (t : ℝ),
      (∀ d, A d ≠ 0 →
        1 ≤ d ∧ d ≤ Real.exp (2 * Real.log x ^ (0.47 : ℝ)) ∧ Nat.Coprime d k) →
      ∑ d ∈ Finset.Icc 1 ⌊Real.exp (2 * Real.log x ^ (0.47 : ℝ))⌋₊, ‖A d‖ / d ≤
        Real.log x ^ C₈ →
      x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 → hi ≤ 2 * R → 1 ≤ k →
      k ≤ Real.log x ^ Cm → 1 ≤ |t| → |t| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A d) * n ^ (t * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |t| + x ^ (-(1 / 150 : ℝ))))
    (h𝒲 : ∀ (r : ℕ) (a : Fin r → ℝ), InertAdmissible K₀ CN alo ahi x a →
      ∀ n, 0 ≤ markedWeight Finset.univ q (fun i => band x (a i)) n ∧
        markedWeight Finset.univ q (fun i => band x (a i)) n ≤ Real.log x)
    (hκ : ∀ (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
      AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) → ∀ V : ℝ, vlo ≤ V →
        |slotMean x u v Bc / V| ≤ Real.log x ^ ((d + 3 : ℕ) : ℝ))
    (hcop : ∀ d k : ℕ, d ≠ 0 → 1 ≤ k → k ≤ Real.log x ^ Cm →
      (∀ p ∈ d.primeFactors, Real.exp (Real.log x ^ (1 / 10 : ℝ)) ≤ p) → Nat.Coprime d k)
    (hS16 : ∀ (Y P Tmax : ℝ) (s : Finset ℕ) (coeff : ℕ → ℂ),
        x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ 2 → 0 ≤ Tmax → Tmax ≤ Y →
        Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P → P ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) →
        (∀ p ∈ s, p.Prime ∧ P ≤ p ∧ p ≤ 2 * P) → (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
        ((Finset.Icc (-⌈Tmax⌉ - 1) ⌈Tmax⌉).filter fun j : ℤ =>
            ∃ t : ℝ, j ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ Tmax ∧
              Real.log x ^ (-As) <
                ‖(P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * p ^ (t * Complex.I)‖).card ≤
          Real.exp (KJ * (Real.log x ^ (0.36 : ℝ) +
            Real.log x ^ (0.73 : ℝ) * Real.log (Real.log x))))
    {ι } [Fintype ι] [DecidableEq ι] {P } {big }
    (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big) {gs } (hgs : gs ∉ big) {r }
    {a : Fin r → ℝ} {u v : Fin (d + 1) → ℝ} {Bc : (Fin d → ℕ) → ℝ}
    (hin : InertAdmissible K₀ CN alo ahi x a) (hsl : AdmissibleSlots c x u v)
    (hBc : ∀ Q, |Bc Q| ≤ 1) {J } {C : ι → Finset (Fin J)} {b }
    (hW : ∀ n, ‖markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b n‖ ≤
      Real.log x ^ CW)
    {ψ₁ } (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ₁)
    (hψs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ∀ j y, ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j)
    {Y σ : ℝ} {k : ℕ} {h : ℤ} (hY₁ : x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y)
    (hY₂ : Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ))) (hσ : |σ| ≤ Real.log x ^ Cm)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Real.log x ^ Cm) {A }
    (hA : DivisorModel x q q₀ a P (Function.update (unsharedSlots C) gs ∅) b C₈ CNN N A)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hint : ∀ t ∈ Set.Icc t₁ t₂, Real.log x ^ B' ≤ |t| ∧ |t| ≤ x * Real.log x ^ (Cm + 2))
    (hlen : t₂ - t₁ ≤ x * Real.log x ^ (Cm + 2)) :
    ∫ t in t₁..t₂, ‖twistedPoly Y (constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
      256 * (8 * M₁ 0 ^ 2 * (195 + 18 * (2304 + 629 + 65 * CNN)) +
        2 * (3888 * 258 * M₁ 1 ^ 2)) * Real.log x ^ (-A₀) := by
  obtain ⟨hx2, hL4, hxC, hxD, h38, h47, h27, h4D, -⟩ := hsc
  have hL0 : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  rw [show constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ = fun w => ψ₁ _ * w ^ (σ * Complex.I) * (slotMean x u v Bc / harmonicMass (P gs) : ℝ) * ∑ p ∈ (P gs).filter (· ∣ w), (fun n => (markedWeight Finset.univ q (fun i => band x (a i)) n : ℂ) * markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b n) (w / p) from rfl]
  obtain ⟨hYx, hYx3, hxh, hYsq, hT₀E, hT₀0, hT₀Y, h2Y⟩ :=
    show x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y ∧ 8 * Y ≤ x ^ 3 ∧ x ^ (1 / 2 : ℝ) ≤ Y ∧ Y ≤ x ^ 2 ∧ x * Real.log x ^ (Cm + 2) * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y ∧ 0 ≤ x * Real.log x ^ (Cm + 2) ∧ x * Real.log x ^ (Cm + 2) ≤ Y ∧ 2 * Y + 1 ≤ x ^ 3 by
        set L := Real.log x with hL
        have hx0 : 0 < x := by linarith
        have hE36 : Real.exp (L ^ (0.36 : ℝ)) ≤ Real.exp (L ^ (0.38 : ℝ)) :=
          Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
        have h1E : 1 ≤ Real.exp (L ^ (0.36 : ℝ)) := Real.one_le_exp (by positivity)
        have hYx : x * Real.exp (L ^ (0.36 : ℝ)) ≤ Y := by nlinarith
        have hxY : x ≤ Y := by nlinarith
        have h16 : 16 * Y ≤ x ^ 2 := by
          nlinarith
        have hx3 : 2 * x ^ 2 ≤ x ^ 3 := by
          nlinarith
        have hT : x * L ^ (Cm + 2) * Real.exp (L ^ (0.36 : ℝ)) ≤ Y := by
          calc _ =
                _ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h38 hx0.le
            _ ≤ Y := hY₁
        have hT0 : 0 ≤ x * L ^ (Cm + 2) := mul_nonneg hx0.le (Real.rpow_nonneg (show 0 < L by linarith).le _)
        refine ⟨hYx, by linarith, ?_, by linarith, hT, hT0,
          (le_mul_of_one_le_right hT0 h1E).trans hT, by linarith⟩
        have : x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num)
        rw [Real.rpow_one] at this
        linarith
  obtain ⟨hδ0, hδ, hδx, hδx'⟩ := show 0 < Real.log x ^ (-D) ∧ Real.log x ^ (-D) ≤ 1 / 2 ∧ 1 ≤ Real.log x ^ (-D) * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2) ∧ 4 ≤ Real.log x ^ (-D) * x by
      set L := Real.log x with hL
      have hL0 : 0 < L := by linarith
      have hLD := Real.rpow_pos_of_pos hL0 D
      have hδdef := Real.rpow_neg hL0.le D
      refine ⟨Real.rpow_pos_of_pos hL0 _, ?_, ?_, ?_⟩
      · rw [hδdef]
        have : L ≤ L ^ D := by
          calc L = _ := (Real.rpow_one L).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hD
        rw [inv_le_comm₀ hLD (by norm_num)]
        linarith
      · rw [hδdef, ← div_eq_inv_mul, le_div_iff₀ hLD]
        linarith
      · rw [hδdef, ← div_eq_inv_mul, le_div_iff₀ hLD]
        linarith
  have hcB : 4 ≤ Real.log x ^ B' := by
    calc _ ≤ _ := hL4
      _ = _ := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 hB'1
  exact ConstHigh.integral_twistedPoly_const_le_rpow (x := x) (Y := Y) (σ := σ)
    (T₀ := x * Real.log x ^ (Cm + 2)) (C₈ := C₈) (CNN := CNN) (Nexp := N) (D := D)
    (As := As) (B' := B') (G := G) (CW := CW) (d' := d + 3) (Cm := Cm) (A₀ := A₀)
    (M₀ := M₁ 0) (M₁ := M₁ 1) (h := h) (k := k) (Ps := P gs) (A₀' := A) (ψ := ψ₁)
    (κ := (slotMean x u v Bc / harmonicMass (P gs) : ℝ))
    (H := fun n => markedWeight Finset.univ q (fun i => band x (a i)) n *
      markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b n) h12 (by linarith)
    hint hlen (by
        have h1 : Real.log x ^ (Cm + 1) ≤ Real.log x ^ B' :=
          Real.rpow_le_rpow_of_exponent_le hL1 hB'Cm
        rw [Real.rpow_add hL0, Real.rpow_one] at h1
        linarith [mul_le_mul_of_nonneg_left hL4 (show 0 ≤ Real.log x ^ Cm from Real.rpow_nonneg hL0.le _)]) hx2 hL1 hδ0
    hδ (by linarith) hψs hψ (fun y => by simpa using hψd 0 y) (hψd 1) (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have := hκ u v Bc hsl hBc _ (hadm.2.2.2.2.2.1 gs).1
        push_cast at this
        exact this)
    (ConstHigh.mem_smallGroup_bounds hadm hgs) hk₁ hk₂ (by
        intro n
        obtain ⟨h0, h1⟩ := h𝒲 r a hin n
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Real.rpow_add hL0, Real.rpow_one,
          mul_comm (Real.log x ^ CW)]
        exact mul_le_mul h1 (hW n) (norm_nonneg _) hL0.le) hYx hYx3 hT₀E hδx hδx'
    (fun R β lo hi t h1 h2 h3 h4 h5 => hE10 A R k β lo hi t (by
        intro d hd
        obtain ⟨hsq, hdE, hpr⟩ := hA.1 d hd
        exact ⟨Nat.pos_of_ne_zero hsq.ne_zero, hdE, hcop d k hsq.ne_zero hk₁ hk₂ fun p hp =>
          ConstHigh.exp_le_of_mem_active_or_band hadm hin halo.le hL1 (hpr p hp)⟩) hA.2.1 h1 h2 h3 hk₁ hk₂ h4 h5)
    hA.2.2 (fun s cs N cq _ _ _ hab => TupleHigh.setIntegral_ordinary_le s cs N cq hab)
    (Real.exp_pos _).le
    (fun Pr s coeff h1 h2 h3 h4 => hS16 Y Pr _ s coeff hxh hYsq hT₀0 hT₀Y h1 h2 h3 h4)
    h2Y (by
        have h2 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hA.2.2 1 le_rfl)
        rw [mul_one] at h2
        exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos hL0 _)) hxC hxD eA eB eC eE eF

end ConstHigh

/-- **The constant part at high times (S13–S16, S19).** There is `B_con` such that for every
`B' ≥ B_con` there is `C_K` with: eventually, for all data as in package E and a small group
`g_s`, the mean square of `𝒰_con` over `L^{B'} ≤ t ≤ T₀` and over `-T₀ ≤ t ≤ -L^{B'}` is at
most `C_K L^{-A₀}`. Split `p_s` and `n = w/p_s` along the geometric grid of step
`δ = L^{-D}` and fix the class of `n` mod `k`. In each box, E7 bounds the ordinary times
`|A_β| ≤ L^{-A_s}`; elsewhere the marks are replaced by their divisor model (E1), whose error
is bounded in mean square (E10.1) and whose main part pointwise (E10.2), integrated as `t^{-2}`
on the medium range `|t| ≤ x^{1/300}` and over the exceptional intervals of S16 beyond. The
corner error of the grid is `O(δ)` per box, and `|C_B/V| ≤ L^{d+3}` (U6) is absorbed. -/
theorem exists_integral_const_high_le (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ)
    (d : ℕ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo)
    (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c) (m₀ : ℕ)
    (Cm A₀ : ℝ) (M₁ : ℕ → ℝ) :
    ∃ Bcon : ℝ, ∀ B' : ℝ, Bcon ≤ B' → ∃ CK : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big → ∀ gs ∉ big,
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
          (∀ g, (C g).card ≤ m₀) → (∀ g ∉ big, C g = ∅) → (∀ p, ‖b p‖ ≤ 1) →
          (∀ p p', (∀ g ∈ big, p g = p' g) → b p = b p') →
        ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
          (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
          (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∀ (Y σ : ℝ) (k : ℕ) (h : ℤ),
          x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y →
          Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
          |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
          (∫ t in (Real.log x ^ B')..(x * Real.log x ^ (Cm + 2)),
              ‖twistedPoly Y (constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
            CK * Real.log x ^ (-A₀)) ∧
          ∫ t in -(x * Real.log x ^ (Cm + 2))..-(Real.log x ^ B'),
              ‖twistedPoly Y (constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
            CK * Real.log x ^ (-A₀) := by
  obtain ⟨C₈, hE1⟩ := exists_divisorModel q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN hq hq₁ hq₀ hq₀₁ hvlo
    halo hahi m₀
  obtain ⟨CW, hU9⟩ := exists_norm_markedListWeight_le_rpow q₀ c₀ C₀ vlo vhi hq₀ hq₀₁ hvlo
    m₀
  -- the exponents: `δ = L^{-D}`, `θ = L^{-A_s}`, the saving `L^{-G}` and the model precision
  set D : ℝ := |A₀| + 2 * (d + 3) + 2 * |CW| + 10 with hD
  set Z : ℝ := A₀ + 4 + 4 * D + 2 * (d + 3) + 2 * Cm with hZ
  set As : ℝ := |Z| + 2 * |CW| + 4 with hAs
  set G : ℝ := |Z| + 2 * |C₈| with hG
  set N : ℕ := ⌈|Z| + 1⌉₊ with hN
  obtain ⟨CNN, hE1N⟩ := hE1 N
  obtain ⟨KJ, hKJ, hS16⟩ := TupleHigh.exists_card_exceptional_le As (by positivity)
  refine ⟨|Z| + 2 * |C₈| + |Cm| + 2, fun B' hB' => ⟨256 * (8 * M₁ 0 ^ 2 *
    (195 + 18 * (2304 + 629 + 65 * CNN)) + 2 * (3888 * 258 * M₁ 1 ^ 2)), ?_⟩⟩
  have hZa := le_abs_self Z
  have hZb := neg_abs_le Z
  have hCW := le_abs_self CW
  have hC8 := le_abs_self C₈
  have hCm := le_abs_self Cm
  have hA0 := le_abs_self A₀
  have hD1 : 1 ≤ D := by grind
  have hNZ : |Z| + 1 ≤ N := Nat.le_ceil _
  have eA : -(2 * As) + 3 - D + 2 * CW ≤ -(A₀ + 4 + 4 * D + 2 * (d + 3) + 2 * Cm) := by
    grind
  have eB : -(2 * D) + 2 * C₈ - B' ≤ -(A₀ + 4 + 4 * D + 2 * (d + 3) + 2 * Cm) := by
    grind
  have eC : -(2 * D) + 2 * C₈ - G ≤ -(A₀ + 4 + 4 * D + 2 * (d + 3) + 2 * Cm) := by
    grind
  have eE : -(2 * D) + 1 - N ≤ -(A₀ + 4 + 4 * D + 2 * (d + 3) + 2 * Cm) := by
    grind
  have eF : -(5 * D) + 2 * (d + 3) + 2 * (CW + 1) + 1 ≤ -(A₀ + 4 + 4 * D) := by
    grind
  have hB'1 : 1 ≤ B' := by linarith [abs_nonneg C₈, abs_nonneg Cm]
  have hB'Cm : Cm + 1 ≤ B' := by grind
  filter_upwards [hE1N, hU9, hS16, ConstHigh.eventually_norm_modelProgression_Ioc_le Cm C₈,
    eventually_markedWeight_band_le q alo ahi K₀ CN hq hq₁ halo,
    ConstHigh.eventually_abs_slotMean_div_le c vlo d hc hvlo, (show ∀ᶠ x : ℝ in atTop, ∀ d k : ℕ, d ≠ 0 → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm → (∀ p ∈ d.primeFactors, Real.exp (Real.log x ^ (1 / 10 : ℝ)) ≤ p) → Nat.Coprime d k by
        filter_upwards [Real.tendsto_log_atTop.eventually
            (IntegerKernel.eventually_log_le_mul_rpow (b := 1 / 10) (by norm_num)
              (ε := 1 / (|Cm| + 1)) (by positivity)),
          Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hlog hL1
        intro d k hd hk1 hk hp
        set L := Real.log x with hL
        have hL0 : 0 < L := by linarith
        have hlt : L ^ Cm < Real.exp (L ^ (1 / 10 : ℝ)) := by
          rw [Real.rpow_def_of_pos hL0]
          refine Real.exp_lt_exp.2 ?_
          have h1 : Real.log L * Cm ≤ |Cm| * Real.log L := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_pos hL1).le
          have h2 : |Cm| * Real.log L ≤ |Cm| * (1 / (|Cm| + 1) * L ^ (1 / 10 : ℝ)) :=
            by gcongr
          have h3 : |Cm| * (1 / (|Cm| + 1) * L ^ (1 / 10 : ℝ)) < L ^ (1 / 10 : ℝ) := by
            have hp10 : 0 < L ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hL0 _
            rw [show |Cm| * (1 / (|Cm| + 1) * L ^ (1 / 10 : ℝ)) =
              |Cm| / (|Cm| + 1) * L ^ (1 / 10 : ℝ) by field_simp]
            have : |Cm| / (|Cm| + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
            nlinarith
          linarith
        refine Nat.coprime_of_dvd fun p hpr hpd hpk => ?_
        have hk0 : k ≠ 0 := by omega
        have hpk' : (p : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpk
        grind),
    ConstHigh.eventually_constScales Cm D G KJ B' hKJ.le]
    with x hE1x hU9x hS16x hE10x h𝒲x hκx hcopx hsc
  intro ι _ _ P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC _ hb _ ψ₁ hψ hψs hψd Y σ k h
    hY₁ hY₂ hσ hk₁ hk₂
  have hS' : ∀ g, (Function.update (unsharedSlots C) gs ∅ g).card ≤ m₀ + 1 := by
    intro g
    by_cases hg : g = gs
    · subst hg
      simp
    · rw [Function.update_of_ne hg, card_unsharedSlots]
      exact Nat.add_le_add_right (hC g) 1
  obtain ⟨A, hA⟩ := hE1x P big hadm r a hin _ _ b hS' hb
  have hW := hU9x P big hadm _ _ b hS' hb
  have hLB : 0 ≤ Real.log x ^ B' := Real.rpow_nonneg (by linarith) _
  constructor
  · refine ConstHigh.integral_constCoeff_side_le halo hD1 hB'1 hB'Cm eA eB eC eE eF hsc hE10x
      h𝒲x hκx hcopx hS16x hadm hgs hin hsl hBc hW hψ hψs hψd hY₁ hY₂ hσ hk₁ hk₂ hA (hsc.2.2.2.2.2.2.2.2)
      (fun t ht => ?_) (by linarith)
    rw [abs_of_nonneg (hLB.trans ht.1)]
    exact ⟨ht.1, ht.2⟩
  · refine ConstHigh.integral_constCoeff_side_le halo hD1 hB'1 hB'Cm eA eB eC eE eF hsc hE10x
      h𝒲x hκx hcopx hS16x hadm hgs hin hsl hBc hW hψ hψs hψd hY₁ hY₂ hσ hk₁ hk₂ hA
      (by linarith) (fun t ht => ?_) (by linarith)
    rw [abs_of_nonpos (ht.2.trans (by linarith))]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

