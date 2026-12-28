module

public import Erdos408.TwoSided.Endpoint.Tuple.Exceptional
public import Erdos408.TwoSided.Graph.Absolute
public import Erdos408.TwoSided.Graph.Insertion.Identity
public import Erdos408.TwoSided.Graph.Insertion.MellinAdapter

/-!
# Mellin insertion, dyads and transference

S2 of `blueprint/two_sided_correlation.md` §4.2 (PD §6.2, (6.13); WD §5.2; X6).

* `exists_mellinCutoff`: the cutoff class has a Mellin density `a` with `∫ |a| ≤ L^{K_Ψ}`
  and tail `∫_{|ξ| > L^{C_f}} |a| ≤ K_A L^{-A_t}`, the cutoff frequency `C_f` fixed before the
  tail saving `A_t` (WD's upstream `MellinCutoffTask`).
* `cutoffPairing` is the pattern pairing with `f` replaced by `Ψ(n/(xD)) F(n) h(n)/n` and
  `ζ = 0`, the quantity `Π_C^Ψ` of Lemma G2; `comparisonKernel` is the coefficient of one
  comparison pattern of `GraphTransference`'s family.
* Lemma G2 (`eventually_cutoffPairing_eq`): `Π^Ψ` is `N_F ∑_X X⁻¹ ∫ a(ξ) ⟨f_{X,ξ}, 𝒜 g_X⟩ dξ`
  at `ζ = -2πξ`, exactly.
* Lemma G3 (`eventually_norm_cutoffPairing_family_le`): split each `ξ`-integral at
  `|ξ| = L^{C_f}`. Inside, `GraphTransference` applies by G1; the tail is bounded by G2a.
-/

@[expose] public section

namespace Erdos408.TwoSided

open Filter MeasureTheory

/-- **Mellin cutoff (X6).** For the cutoff class there are `C_f > 0` and `K_Ψ` such that,
for every tail saving `A_t > 0`, there is `K_A` with: eventually, every admissible `Ψ` has a
density `a` with `∫ |a| ≤ L^{K_Ψ}`, `Ψ(y) = ∫ a(ξ) y^{2πiξ} dξ` for `y > 0` and
`∫_{|ξ| > L^{C_f}} |a| ≤ K_A L^{-A_t}`. The class satisfies upstream's `CutoffBound` at
`C = 1`, `lo = κ⁻¹`, `hi = κ`, `bounds j = max (M j) 0` eventually, uniformly in `j`, since
`T^{C_Ψ j} ≤ L^{j+1}` once `max(C_Ψ, 0) log T ≤ T`. The densities are upstream's
(`mellinCutoffTask_proof`, from `blueprint_lem_fourier_separation`), transported from
`Fin 1 → ℝ` frequencies and `ℂ`-valued cutoffs. -/
theorem exists_mellinCutoff (κ CΨ) (M) (hκ : 1 < κ) :
    ∃ Cf KΨ : ℝ, 0 < Cf ∧ ∀ At : ℝ, 0 < At → ∃ KA : ℝ, 0 < KA ∧ ∀ᶠ x : ℝ in atTop,
      ∀ Ψ : ℝ → ℝ, CutoffAdmissible κ CΨ M x Ψ →
        ∃ a : ℝ → ℂ, Integrable a ∧ ∫ ξ, ‖a ξ‖ ≤ Real.log x ^ KΨ ∧
          (∀ y : ℝ, 0 < y →
            Ψ y = ∫ ξ, a ξ * y ^ ((2 * Real.pi * ξ : ℝ) * Complex.I)) ∧
          ∫ ξ in {ξ : ℝ | Real.log x ^ Cf < |ξ|}, ‖a ξ‖ ≤ KA * Real.log x ^ (-At) := by
  obtain ⟨Cf, KΨ, hCf, -, hmel⟩ := Erdos821.P5Mellin.mellinCutoffTask_proof
    Erdos821.Classical.blueprint_lem_fourier_separation 1 κ⁻¹ κ (fun j => max (M j) 0)
    one_pos (inv_pos.2 (by linarith)) ((inv_lt_one_of_one_lt₀ hκ).trans hκ) (fun j => le_max_right _ _)
  refine ⟨Cf, KΨ, hCf, fun At hAt => ?_⟩
  obtain ⟨KA, hKA, hx⟩ := hmel At hAt
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hx, show ∀ᶠ x : ℝ in atTop, ∀ (Ψ : ℝ → ℝ) (k : ℕ) (y : ℝ), |iteratedDeriv k Ψ y| ≤ M k * Real.log (Real.log x) ^ (CΨ * k) → |iteratedDeriv k Ψ y| ≤ max (M k) 0 * Real.log x ^ ((1 : ℝ) * ((k : ℝ) + 1)) by
      set c : ℝ := max CΨ 0
      have hc0 : 0 ≤ c := le_max_right _ _
      have hT : Tendsto (fun x => Real.log (Real.log x)) atTop atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      filter_upwards [hT.eventually (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1 / (c + 1))), hT.eventually_ge_atTop 1,
        Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hlx hT1 hL0
      intro Ψ k y hk
      set T := Real.log (Real.log x)
      have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1
      rw [Real.norm_of_nonneg hlT, id, Real.norm_of_nonneg (by linarith)] at hlx
      have hcT : c * Real.log T ≤ T := by
        calc _ ≤ _ := mul_le_mul_of_nonneg_left hlx hc0
          _ = c / (c + 1) * T := by ring
          _ ≤ 1 * T := by
              gcongr
              rw [div_le_one (by positivity)]
              linarith
          _ = T := one_mul T
      calc _ ≤ _ := hk
        _ ≤ _ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left (by
                calc _ ≤ _ :=
                      Real.rpow_le_rpow_of_exponent_le hT1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k))
                  _ = _ := Real.rpow_def_of_pos (by linarith) _
                  _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
                  _ = _ := (Real.rpow_def_of_pos hL0 _).symm) (le_max_right _ _)] with x hx hder
  intro Ψ hΨ
  obtain ⟨hsm, hsupp, hbd⟩ := hΨ
  obtain ⟨a, hai, ha₁, harep, hat⟩ := hx (fun y => (Ψ y)) ⟨
    Complex.ofRealCLM.contDiff.comp hsm,
    fun y hy => by
      obtain ⟨h₁, h₂⟩ := hsupp y (by simpa using Function.mem_support.1 hy)
      grind,
    fun k y => by
      rw [InsertionMellin.norm_iteratedDeriv_ofReal hsm]
      exact hder Ψ k y (hbd k y)⟩
  -- transport along `t ↦ (fun _ => t)`
  set e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he₀ : ∀ t, e t 0 = t := fun t => rfl
  refine ⟨fun t => a (e t), (hmp.integrable_comp_emb e.measurableEmbedding).2 hai, ?_, ?_, ?_⟩
  · rw [hmp.integral_comp' (fun ξ => ‖a ξ‖)]
    exact ha₁
  · intro y hy
    rw [harep y hy, ← hmp.integral_comp' (fun ξ => a ξ * Erdos821.Blueprint.Analytic.mellin y
      (2 * Real.pi * ξ 0))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [he₀, TupleHigh.mellin_eq_cpow hy]
  · rwa [← show e ⁻¹' {ξ : Fin 1 → ℝ | Erdos821.Blueprint.Analytic.L x ^ Cf < ‖ξ‖} = {ξ : ℝ | Real.log x ^ Cf < |ξ|} by
        ext t
        have : ‖e t‖ = |t| := by
          change ‖fun _ => t‖ = |t|
          simp
        change Real.log x ^ Cf < ‖e t‖ ↔ Real.log x ^ Cf < |t|
        grind, hmp.setIntegral_preimage_emb e.measurableEmbedding (fun ξ => ‖a ξ‖)]

section
variable {ι : Type} [Fintype ι] {J : ℕ}

/-- The coefficient `β φ(D_A) φ'(D_B) ψ(X_A) ψ'(X_B)` of one comparison pattern, as in
`GraphTransference`. -/
def comparisonKernel (A B : ι → Finset (Fin J)) (β : ℂ)
    (φ φ' ψ ψ' : ℕ → ℂ) :
    (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ :=
  fun p p' a => β * φ (slotProduct A a) * φ' (slotProduct B a) *
    ψ (slotProduct A fun h i => p' h i.castSucc) * ψ' (slotProduct B fun h i => p h i.castSucc)

/-- The comparison coefficient is at most `|β|` when the tests are bounded by `1`. -/
theorem norm_comparisonKernel_le {A B : ι → Finset (Fin J)}
    {β } {φ φ' ψ ψ' } (h : ∀ n, ‖φ n‖ ≤ 1 ∧ ‖φ' n‖ ≤ 1 ∧ ‖ψ n‖ ≤ 1 ∧ ‖ψ' n‖ ≤ 1)
    (p p') (a) :
    ‖comparisonKernel A B β φ φ' ψ ψ' p p' a‖ ≤ ‖β‖ := by
  unfold comparisonKernel
  simp only [norm_mul]
  have h₁ := (h (slotProduct A a)).1
  have h₂ := (h (slotProduct B a)).2.1
  have h₃ := (h (slotProduct A fun h i => p' h i.castSucc)).2.2.1
  have h₄ := (h (slotProduct B fun h i => p h i.castSucc)).2.2.2
  calc _ ≤ ‖β‖ * 1 * 1 * 1 * 1 := by gcongr
    _ = ‖β‖ := by ring

end

/-- `Π_C^Ψ` of Lemma G2: the pattern pairing of `C` with kernel `K`, with the source endpoint
`Ψ(n/(xD)) F(n) h(n)/n`, the target endpoint `G(n') h(n')` and `ζ = 0`, over positions
`n ≤ x²`. The two dampings `h` and the pairing's `√q₀` factors combine to `q₀^{ω - M s_P}`. -/
noncomputable def cutoffPairing (x q₀) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P) {J } (C)
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ)  :=
  ∑ n ∈ Finset.Icc 1 ⌊x ^ 2⌋₊, ∑ p ∈ physicalLists P (J + 1) n, ∑ a ∈ auxLabels P C,
    ∑ p' ∈ (physicalLists P (J + 1) (n + edgeProduct C p a)).filter (fun p' =>
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j),
      (∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
          (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
          (harmonicMass (P h))⁻¹ ^ ((C h).card + 1)) * K p p' a *
        (Ψ (n / (x * edgeProduct C p a)) / n * F n * G (n + edgeProduct C p a) *
          q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
          q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) - (J + 1) * Fintype.card ι) : ℝ)

/-- **Lemma G2 (insertion identity, exact).** Eventually, for groups as in (6.1), every
family of patterns `(C_ν, K_ν)`, all `F, G` and every `Ψ` supported in `[κ⁻¹, κ]` with a
Mellin density `a`, the raw plus comparison cutoff pairings equal
`N_F ∑_{X dyadic} X⁻¹ ∫ a(ξ) (⟨f_{X,ξ}, 𝒜_raw g_X⟩ + ∑_ν ⟨f_{X,ξ}, 𝒜_ν g_X⟩) dξ` at
`ζ = -2πξ`, with `N_F = L`. The dyads `[X, 2X)` partition the support `n ∈ [x/κ, x²]`,
since `1 ≤ D ≤ x/κ` (U10); for such `n` every target `n + D` lies in `[X, 3X)`; and
`(n/x)^{2πiξ} D^{-2πiξ} = (n/(xD))^{2πiξ}`. -/
theorem eventually_cutoffPairing_eq (q₀ c₀ C₀ vlo vhi κ) (hq₀ : 0 < q₀) (hκ : 1 < κ)
    (J) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (N : ℕ) (C : Fin N → ι → Finset (Fin J))
          (K : Fin N → (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
          (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) (a : ℝ → ℂ),
          (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) → Integrable a →
          (∀ y : ℝ, 0 < y →
            Ψ y = ∫ ξ, a ξ * y ^ ((2 * Real.pi * ξ : ℝ) * Complex.I)) →
          cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ +
              ∑ ν, cutoffPairing x q₀ P (C ν) (K ν) F G Ψ =
            Real.log x * ∑ m ∈ dyads x, ((2 ^ m : ℝ) : ℂ)⁻¹ *
              ∫ ξ, a ξ *
                (patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
                    (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
                    (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)) +
                  ∑ ν, patternPairing P q₀ (C ν) (K ν) (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
                    (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m))) :=
  InsertionIdentity.eventually_sum_cutoffTerm_eq q₀ c₀ C₀ vlo vhi κ hq₀ hκ J

/-- **Lemma G3 (residual pairing).** There are `m₀, J, C₁` (from `GraphTransference` at
`(E_G, C₃, C₄) = (A + 2C₃ + K_Ψ + 2, max B₀ 0 + 1, C_f + 3)`) and `C_res` such that,
eventually, for groups as in (6.1), the family supplied by `GraphTransference` satisfies
`|Π^Ψ_raw + ∑_ν Π^Ψ_ν| ≤ C_res L^{-A}` for all admissible data. By G2, split each
`ξ`-integral at `|ξ| = L^{C_f}`: inside, `|ζ| = 2π|ξ| ≤ L^{C₄}` and G1 gives the norm
hypotheses of `GraphTransference`; the tail is bounded by G2a and the Mellin tail at
`A_t = |A| + |C₁| + |C_abs| + 4`. There are at most `4L` dyads, and `N_F = L`. -/
theorem eventually_norm_cutoffPairing_family_le (hG : GraphTransference)
    (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ)
    (M : ℕ → ℝ) (A : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1)
    (hc₀ : 0 < c₀) (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hc : 0 < c) (hκ : 1 < κ) :
    ∃ (m₀ J : ℕ) (C₁ Cres : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∃ (N : ℕ) (Aν Bν : Fin N → ι → Finset (Fin J)) (β : Fin N → ℂ)
          (φ φ' ψ ψ' : Fin N → ℕ → ℂ) (U U' : Fin N → ℝ),
          (∀ ν, ComparisonPattern m₀ big (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν) (U ν)
            (U' ν)) ∧
          ∑ ν, ‖β ν‖ ≤ Real.log x ^ C₁ ∧
          ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
            (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
            InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
            (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G → CutoffAdmissible κ CΨ M x Ψ →
            ‖cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
                  (centeredCore x q a u v Bc) G Ψ +
                ∑ ν, cutoffPairing x q₀ P (fun h => Aν ν h ∪ Bν ν h)
                  (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν))
                  (centeredCore x q a u v Bc) G Ψ‖ ≤
              Cres * Real.log x ^ (-A) := by
  obtain ⟨Cf, KΨ, -, hmel⟩ := exists_mellinCutoff κ CΨ M hκ
  set C₃ : ℝ := max B₀ 0 + 1 with hC₃
  obtain ⟨m₀, J, C₁, Cgr, hGx⟩ :=
    hG q₀ c₀ C₀ vlo vhi hq₀ hq₀₁ hc₀ hvlo (A + 2 * C₃ + KΨ + 2) C₃ (Cf + 3)
  obtain ⟨Cabs, habs⟩ := exists_norm_patternPairing_le q₀ c₀ C₀ vlo vhi B₀ hq₀ hq₀₁ hvlo J
  obtain ⟨KA, hKA, hmelx⟩ := hmel (|A| + |C₁| + |Cabs| + 4) (by positivity)
  refine ⟨m₀, J, C₁, 4 * |Cgr| + 8 * KA, ?_⟩
  filter_upwards [hGx, habs, hmelx,
    (show ∀ᶠ x : ℝ in atTop, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι), GroupAdmissible c₀ C₀ vlo vhi x P big → ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ) (G : ℕ → ℝ), InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G → ∀ m ∈ dyads x, ∀ ξ : ℝ, (∀ n, ‖sourceEndpoint x q₀ P J (centeredCore x q a u v Bc) (2 ^ m) ξ n‖ ≤ 1) ∧ physicalNormSq P (J + 1) (dyadSource (2 ^ m)) (sourceEndpoint x q₀ P J (centeredCore x q a u v Bc) (2 ^ m) ξ) ≤ 2 * 2 ^ m ∧ physicalNormSq P (J + 1) (dyadTarget (2 ^ m)) (targetEndpoint q₀ P J G (2 ^ m)) ≤ 2 ^ m * Real.log x ^ (2 * (max B₀ 0 + 1)) by
        filter_upwards [eventually_abs_centeredCore_le_log q alo ahi K₀ CN c d hq hq₁
            halo hc, GraphBounds.eventually_two_mul_prod_card_le_sqrt c₀ C₀ vlo vhi hvlo (J + 1),
          Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop 2]
          with x hF hcount hL2 hx2 ι _ _ P big hP r a u v Bc G ha hslot hB hG m hm ξ
        obtain ⟨hX₁, hX₂⟩ := mem_dyads hm
        set X : ℝ := 2 ^ m with hXdef
        set L := Real.log x
        have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
        have hL0 : 0 < L := by linarith
        have hdisj := hP.1
        have hprime : ∀ g, ∀ p ∈ P g, p.Prime := by
          intro g p hp
          by_cases hg : g ∈ big
          · exact (Finset.mem_filter.1 (hP.2.2.2.2.2.2.2.1 g hg hp)).2
          · exact (Finset.mem_filter.1 (hP.2.2.2.2.2.2.1 g hg hp)).2
        have hV : ∀ g, 0 < harmonicMass (P g) := fun g => hvlo.trans_le (hP.2.2.2.2.2.1 g).1
        have hcount' : 2 * ∏ g, ((Finset.card (P g)) * (harmonicMass (P g))⁻¹) ^ (J + 1) ≤ X :=
          by grind
        have hh : ∀ n, 0 ≤ physicalDamping q₀ P (J + 1) n ∧ physicalDamping q₀ P (J + 1) n ≤ 1 :=
          fun n => ⟨pow_nonneg (Real.sqrt_nonneg _) _,
            pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hq₀₁.le)⟩
        have hf : ∀ n, ‖sourceEndpoint x q₀ P J (centeredCore x q a u v Bc) X ξ n‖ ≤ 1 := by
          intro n
          unfold sourceEndpoint
          split_ifs with hn
          · obtain ⟨hXn, hn2⟩ := mem_dyadSource hn
            have hn0 : (0 : ℝ) < n := by linarith
            have hFn := hF r a u v Bc ha hslot hB n (by exact_mod_cast hX1.trans hXn) (by nlinarith)
            rw [Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
              Complex.I_im, mul_one, sub_self, Real.rpow_zero]
            rw [show Real.log x = L from rfl, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hh n).1,
              abs_of_pos (inv_pos.2 hL0), abs_of_nonneg (div_nonneg (by linarith) hn0.le)]
            have hXn' : X / n ≤ 1 := (div_le_one hn0).2 hXn
            calc _
                ≤ L⁻¹ * L * 1 * 1 := by
                  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hFn (by positivity)) hXn'
                    (div_nonneg (by linarith) hn0.le) (by positivity)) (hh n).2 (hh n).1
                    (by positivity)
              _ = 1 := by field_simp
          · simp
        refine ⟨hf, ?_, ?_⟩
        · -- the source norm: `X + 2 ∏ (|P| V⁻¹)^M ≤ 2X`
          have h := GraphBounds.physicalNormSq_Ico_le hdisj hprime hV (J + 1) (show ⌈X⌉₊ ≤ ⌈2 * X⌉₊ from Nat.ceil_mono (by linarith)) (show ((⌈2 * X⌉₊) : ℝ) - ⌈X⌉₊ ≤ X + 1 by
              have h₁ := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * X by linarith)
              have h₂ := Nat.le_ceil X
              linarith)
            (fun n _ => hf n)
          unfold dyadSource
          linarith
        · -- the target norm: `L^{2B₀} (2X + 2 ∏ (|P| V⁻¹)^M) ≤ 3X L^{2B₀} ≤ X L^{2C₃}`
          have h := GraphBounds.physicalNormSq_Ico_le hdisj hprime hV (J + 1) (show ⌈X⌉₊ ≤ ⌈3 * X⌉₊ from Nat.ceil_mono (by linarith)) (show ((⌈3 * X⌉₊) : ℝ) - ⌈X⌉₊ ≤ 2 * X + 1 by
              have h₁ := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * X by linarith)
              have h₂ := Nat.le_ceil X
              linarith)
            fun n _ => norm_targetEndpoint_le (by linarith) hq₀₁ hG J X n
          unfold dyadTarget
          have hL4 : 4 ≤ L ^ 2 := by nlinarith
          have hP0 : 0 ≤ L ^ (2 * max B₀ 0) := Real.rpow_nonneg hL0.le _
          have hprod0 : 0 ≤ ∏ g, ((Finset.card (P g)) * (harmonicMass (P g))⁻¹) ^ (J + 1) :=
            Finset.prod_nonneg fun g _ =>
              pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (hV g).le)) _
          refine h.trans ?_
          rw [show L ^ (2 * (max B₀ 0 + 1)) = L ^ (2 * max B₀ 0) * L ^ 2 by
              rw [show 2 * (max B₀ 0 + 1) = 2 * max B₀ 0 + (2 : ℕ) by push_cast; ring,
                Real.rpow_add hL0, Real.rpow_natCast]]
          calc _
              ≤ L ^ (2 * max B₀ 0) * (3 * X) :=
                mul_le_mul (by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
                    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
                    grind) (by linarith) (by grind) hP0
            _ ≤ L ^ (2 * max B₀ 0) * (L ^ 2 * X) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hP0
            _ = X * (L ^ (2 * max B₀ 0) * L ^ 2) := by ring),
    eventually_cutoffPairing_eq q₀ c₀ C₀ vlo vhi κ hq₀ hκ J, eventually_card_dyads_le,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with x hGx habs hmelx hG1 hG2 hcard hL
  intro ι _ _ P big hadm
  obtain ⟨hdisj, hs₁, hs₂, hb₁, hb₂, hV, hSm, hBg, hBi⟩ := hadm
  obtain ⟨N, Aν, Bν, β, φ, φ', ψ, ψ', U, U', hp₁, hp₂, hp₃, hp₄, hp₅, hp₆, hβ, hpair⟩ :=
    hGx P big hdisj hs₁ hs₂ hb₁ hb₂ hV hSm hBg hBi
  have hadm : GroupAdmissible c₀ C₀ vlo vhi x P big :=
    ⟨hdisj, hs₁, hs₂, hb₁, hb₂, hV, hSm, hBg, hBi⟩
  refine ⟨N, Aν, Bν, β, φ, φ', ψ, ψ', U, U',
    fun ν => ⟨hp₁ ν, hp₂ ν, hp₃ ν, hp₄ ν, hp₅ ν, hp₆ ν⟩, hβ, ?_⟩
  intro r a u v Bc G Ψ hin hsl hBc hco hcu
  obtain ⟨α, hαi, hα₁, hαrep, hαt⟩ := hmelx Ψ hcu
  set F := centeredCore x q a u v Bc
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- the comparison kernels are bounded by `|β_ν|`
  have hL3 : 2 * Real.pi ≤ L ^ (3 : ℝ) := by
    rw [show 3 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [Real.pi_le_four, pow_le_pow_left₀ (by norm_num) hL 3]
  have hL2C : 2 ≤ L ^ (2 * C₃) := by
    calc 2 ≤ _ := by rwa [Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by
          linarith [le_max_right B₀ 0])
  -- the bound at one dyad
  set b₀ : ℝ := |Cgr| * L ^ (-A - 2) + 2 * KA * L ^ (-|A| - 4) with hb₀
  rw [hG2 P big hadm N _
    _ F G Ψ α
    hcu.2.1 hαi hαrep]
  have hA : L ^ (-|A| - 2) ≤ L ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_abs_self A])
  calc _ ≤ L * ∑ m ∈ dyads x, b₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0.le]
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (by
            intro m hm
            obtain ⟨hX₁, hX₂⟩ := mem_dyads hm
            have hX : (0 : ℝ) < 2 ^ m := by positivity
            have hend := fun ξ => hG1 P big hadm r a u v Bc G hin hsl hBc hco m hm ξ
            have hin₁ : ∀ ξ : ℝ, |ξ| ≤ L ^ Cf →
                ‖patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
                      (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
                      (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)) +
                    ∑ ν, patternPairing P q₀ (fun h => Aν ν h ∪ Bν ν h)
                      (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν))
                      (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
                      (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m))‖ ≤
                  |Cgr| * 2 ^ m * L ^ (-A - 2 - KΨ) := by
              intro ξ hξ
              obtain ⟨hf, hnf, hng⟩ := hend ξ
              have h := hpair _ (show |-(2 * Real.pi * ξ)| ≤ L ^ (Cf + 3) by
                  rw [abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, Real.rpow_add hL0]
                  calc 2 * Real.pi * |ξ| ≤ L ^ (3 : ℝ) * L ^ Cf :=
                        mul_le_mul hL3 hξ (abs_nonneg _) (by positivity)
                    _ = L ^ Cf * L ^ (3 : ℝ) := mul_comm _ _) _ hX₁ hX₂ (dyadSource (2 ^ m))
                _ _
                _ (fun n hn => mem_dyadSource hn) hf
                (fun n hn => targetEndpoint_eq_zero q₀ P J G _ hn)
                (hnf.trans (by nlinarith)) hng
              refine h.trans ?_
              rw [show -(A + 2 * C₃ + KΨ + 2) + 2 * C₃ = -A - 2 - KΨ by ring]
              gcongr
              exact le_abs_self _
            have hsplit := norm_integral_mul_le_of_split hαi (by positivity) hin₁ (by
                intro ξ
                have hf := (hend ξ).1
                have hν := fun ν => habs P big hadm (fun h => Aν ν h ∪ Bν ν h)
                  _ _ ((show ∀ ν p p' l, ‖comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν) p p' l‖ ≤ ‖β ν‖ from fun ν => norm_comparisonKernel_le (hp₄ ν)) ν) G hco m
                  hm (-(2 * Real.pi * ξ)) _ hf
                have hC₁' : 1 ≤ L ^ |C₁| := Real.one_le_rpow hL1 (abs_nonneg _)
                have hCa : L ^ Cabs ≤ L ^ |Cabs| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
                calc _ ≤ _ := norm_add_le _ _
                  _ ≤ _ :=
                      add_le_add (habs P big hadm (fun _ => ∅) (fun _ _ _ => 1) 1 (fun _ _ _ => by simp) G hco
                            m hm (-(2 * Real.pi * ξ)) _ hf) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hν ν))
                  _ = (1 + ∑ ν, ‖β ν‖) * (2 ^ m * L ^ Cabs) := by
                      rw [add_mul, Finset.sum_mul]
                      ring
                  _ ≤ (L ^ |C₁| + L ^ |C₁|) * (2 ^ m * L ^ |Cabs|) := by
                      gcongr
                      exact hβ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _))
                  _ = 2 * L ^ |C₁| * 2 ^ m * L ^ |Cabs| := by ring)
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hX.le]
            calc _
                ≤ (2 ^ m)⁻¹ * (|Cgr| * 2 ^ m * L ^ (-A - 2 - KΨ) * L ^ KΨ +
                    2 * L ^ |C₁| * 2 ^ m * L ^ |Cabs| * (KA * L ^ (-(|A| + |C₁| + |Cabs| + 4)))) := by
                  gcongr
                  refine hsplit.trans (add_le_add ?_ ?_)
                  · exact mul_le_mul_of_nonneg_left hα₁ (by positivity)
                  gcongr
              _ = |Cgr| * (L ^ (-A - 2 - KΨ) * L ^ KΨ) +
                    2 * KA * (L ^ |C₁| * L ^ |Cabs| * L ^ (-(|A| + |C₁| + |Cabs| + 4))) := by
                  field_simp
              _ = b₀ := by
                  rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, hb₀]
                  ring))
    _ = L * (dyads x).card * b₀ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ L * (4 * L) * b₀ := by gcongr
    _ = 4 * |Cgr| * (L * L * L ^ (-A - 2)) + 8 * KA * (L * L * L ^ (-|A| - 4)) := by
        ring
    _ ≤ _ := by
        rw [show L * L * L ^ (-A - 2) = L ^ (-A) by
            have h := Real.rpow_add hL0 (-A - 2) 2
            rw [show -A - 2 + 2 = -A by ring, Real.rpow_two] at h
            rw [h]
            ring, show L * L * L ^ (-|A| - 4) = L ^ (-|A| - 2) by
            have h := Real.rpow_add hL0 (-|A| - 4) 2
            rw [show -|A| - 4 + 2 = -|A| - 2 by ring, Real.rpow_two] at h
            rw [h]
            ring]
        nlinarith [abs_nonneg Cgr]

