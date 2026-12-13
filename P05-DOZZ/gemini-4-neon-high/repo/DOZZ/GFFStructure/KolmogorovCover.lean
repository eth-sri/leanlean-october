/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import DOZZ.GFFStructure.CoveringBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.CompleteLattice.Group
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.EMetricSpace.PairReduction

/-! # Kolmogorov moment bounds along finite metric covers -/

@[expose] public section

open MeasureTheory _root_.ProbabilityTheory _root_.Metric _root_.Finset
open scoped ENNReal NNReal Finset

namespace DOZZ.Proofs

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E] {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

private lemma finset_iSup_sum_le {α ι : Type*} {β : Sort*} [CompleteLattice α] [AddCommMonoid α]
    [IsOrderedAddMonoid α] {I : Finset ι} (f : ι → β → α) :
    ⨆ (b), ∑ i ∈ I, f i b ≤ ∑ i ∈ I, ⨆ (b), f i b := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih => simpa only [Finset.sum_insert hi] using (iSup_add_le _ _).trans (by gcongr)

lemma IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero' (hX : IsAEKolmogorovProcess X P p q M)
    {J : Set T} (hJ : J.Countable) {δ : ℝ≥0∞}
    (h : ∀ (s : J) (t : { t : J // edist s t ≤ δ }), edist s t = 0) :
    ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P = 0 := by
  have : Countable J := by simp [hJ]
  refine (lintegral_eq_zero_iff' (.iSup fun _ => .iSup fun _ => hX.aemeasurable_edist.pow_const _)).2 ?_
  filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 fun t => hX.edist_eq_zero (h s t)] with ω hω
  simp [hω, hX.p_pos]

private lemma lintegral_sup_rpow_edist_le_card_mul_rpow (hX : IsAEKolmogorovProcess X P p q M)
    {ε : ℝ≥0∞} (C : Finset (T × T)) (hC : ∀ u ∈ C, edist u.1 u.2 ≤ ε) :
    ∫⁻ ω, ⨆ u : C, edist (X u.1.1 ω) (X u.1.2 ω) ^ p ∂P ≤ #C * M * ε ^ q := calc
  _ = ∫⁻ ω, C.sup (fun u => edist (X u.1 ω) (X u.2 ω) ^ p) ∂P := by
        simp only [iSup_subtype, Finset.sup_eq_iSup]
  _ ≤ ∫⁻ ω, ∑ u ∈ C, edist (X u.1 ω) (X u.2 ω) ^ p ∂P := by
        gcongr; exact Finset.sup_le_iff.2 fun _ hb =>
          Finset.single_le_sum (f := fun u => edist (X u.1 ω) (X u.2 ω) ^ p) (fun _ _ => bot_le) hb
  _ = ∑ u ∈ C, ∫⁻ ω, edist (X u.1 ω) (X u.2 ω) ^ p ∂P :=
        lintegral_finsetSum' _ fun _ _ => hX.aemeasurable_edist.pow_const _
  _ ≤ ∑ u ∈ C, M * edist u.1 u.2 ^ q := by gcongr; exact hX.kolmogorovCondition _ _
  _ ≤ ∑ u ∈ C, M * ε ^ q := by gcongr; exact hX.q_pos.le; exact hC _ ‹_›
  _ = #C * M * ε ^ q := by simp [mul_assoc]

lemma lintegral_sup_rpow_edist_cover_rescale {J : Set T} (hX : IsAEKolmogorovProcess X P p q M)
    (hJ : J.Finite) {C : ℕ → Finset T} {ε₀ : ℝ≥0}
    (hC : ∀ i, IsCover (ε₀ * 2⁻¹ ^ i) J (C i)) (hC_subset : ∀ i, (C i : Set T) ⊆ J)
    (hC_card : ∀ i, #(C i) = coveringNumber (ε₀ * 2⁻¹ ^ i) J)
    {δ : ℝ≥0} (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ ε₀ * 4)
    {k m : ℕ} (hm₁ : ε₀ * 2⁻¹ ^ m ≤ δ) (hm₂ : δ ≤ ε₀ * 4 * 2⁻¹ ^ m) (hmk : m ≤ k) :
    ∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
        edist (X (chainingSequence C s k m) ω) (X (chainingSequence C t k m) ω) ^ p ∂P
      ≤ 2 ^ (p + 1) * M
        * (16 * δ * Nat.log2 (coveringNumber (δ/4) J).toNat) ^ q
        * coveringNumber (δ/4) J := by
  refine (Set.eq_empty_or_nonempty J).elim (fun hJe => ?_) (fun hJ' => ?_)
  · have hCk : C k = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp (hJe ▸ hC_subset k))
    have : IsEmpty (C k) := ⟨fun x => by simpa [hCk] using x.2⟩
    simp
  simp only [iSup_sigma']
  have hf (p : (s : { s // s ∈ C k }) × { t : { t // t ∈ C k } // edist s t ≤ δ }) :
      edist (chainingSequence C p.1 k m) (chainingSequence C p.2 k m) ≤ ε₀ * 8 * 2⁻¹ ^ m := by
    refine (edist_chainingSequence_pow_two_le hC hC_subset p.1.2 p.2.1.2 _ hmk hmk).trans ?_
    rw [(show (8 : ℝ≥0∞) = 4 + 4 by norm_num), mul_add, add_mul]
    exact add_le_add_left (p.2.2.trans (by
      have hm₂' : (δ : ℝ≥0∞) ≤ ((ε₀ * 4 * 2⁻¹ ^ m : ℝ≥0) : ℝ≥0∞) := mod_cast hm₂
      simpa [ENNReal.inv_pow] using hm₂')) _
  let f : (s : C k) × { t : C k // edist s t ≤ δ } →
      (s : C m) × { t : C m // edist s t ≤ ε₀ * 8 * 2⁻¹ ^ m } :=
    fun p => ⟨⟨chainingSequence C p.1 k m, chainingSequence_mem hC hJ' p.1.2 _ hmk⟩,
      ⟨⟨chainingSequence C p.2 k m, chainingSequence_mem hC hJ' p.2.1.2 _ hmk⟩, hf _⟩⟩
  refine (lintegral_mono
    (fun ω => iSup_comp_le (fun st => edist (X st.1 ω) (X st.2 ω) ^ p) f)).trans ?_
  simp only [iSup_sigma]
  set c : ℝ≥0∞ := ε₀ * 8 * 2⁻¹ ^ m
  have hcov : ∫⁻ ω, ⨆ (s : C m) (t : { t : C m // edist s t ≤ c }), edist (X s ω) (X t ω) ^ p ∂P ≤
      2 ^ (p + 1) * M * (2 * c * Nat.log2 (coveringNumber (ε₀ * 2⁻¹ ^ m) J).toNat) ^ q *
        coveringNumber (ε₀ * 2⁻¹ ^ m) J := by
    refine (eq_or_ne #(C m) 0).elim (fun h => by
      have h0 := Finset.card_eq_zero.mp h
      have : IsEmpty (C m) := ⟨fun x => by simpa [h0] using x.2⟩
      simp) fun hC₀ => ?_
    by_cases hC₁ : #(C m) = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hC₁
      simp [ha, iSup_subtype, ENNReal.zero_rpow_of_pos hX.p_pos]
    let rbar := 1 + Nat.log2 #(C m)
    have h₀' : (#(C m) : ℝ≥0∞) ≤ 2 ^ rbar := by
      exact_mod_cast (by simpa [rbar, add_comm 1] using le_of_lt Nat.lt_log2_self : #(C m) ≤ 2 ^ rbar)
    have h₁ : rbar ≤ 2 * Nat.log2 #(C m) := by
      have : 1 ≤ Nat.log2 #(C m) := (Nat.le_log2 (by omega)).2 (by omega)
      omega
    obtain ⟨K, ⟨-, _, hKeps, hKle⟩⟩ := EMetric.pair_reduction h₀' c E
    have hpair : ∫⁻ ω, ⨆ (s : C m) (t : { t : C m // edist s t ≤ c }), edist (X s ω) (X t ω) ^ p ∂P ≤
        2 ^ p * 2 * #(C m) * M * (c * rbar) ^ q := by
      calc _ = ∫⁻ ω, (⨆ (s : C m) (t : { t : C m // edist s t ≤ c }), edist (X s ω) (X t ω)) ^ p ∂P := by
              simp only [← (ENNReal.monotone_rpow_of_nonneg hX.p_pos.le).map_iSup_of_continuousAt
                ENNReal.continuous_rpow_const.continuousAt (by simp [hX.p_pos])]
        _ ≤ ∫⁻ ω, (2 * ⨆ u : K, edist (X u.1.1 ω) (X u.1.2 ω)) ^ p ∂P := by
              gcongr with ω; exact hX.p_pos.le; exact hKle (X · ω)
        _ = 2 ^ p * ∫⁻ ω, (⨆ u : K, edist (X u.1.1 ω) (X u.1.2 ω)) ^ p ∂P := by
              simp only [ENNReal.mul_rpow_of_nonneg _ _ hX.p_pos.le]
              rw [lintegral_const_mul'' _ ((AEMeasurable.iSup fun _ => hX.aemeasurable_edist).pow_const _)]
        _ ≤ 2 ^ p * (#K * M * (rbar * c) ^ q) := by
              gcongr
              simp only [(ENNReal.monotone_rpow_of_nonneg hX.p_pos.le).map_iSup_of_continuousAt
                ENNReal.continuous_rpow_const.continuousAt (by simp [hX.p_pos])]
              exact lintegral_sup_rpow_edist_le_card_mul_rpow hX K fun u hu => hKeps u.1 u.2 hu
        _ ≤ 2 ^ p * 2 * #(C m) * M * (c * rbar) ^ q := by
              simp only [← mul_assoc]; rw [mul_assoc _ 2, mul_comm _ c]; gcongr
    refine hpair.trans ?_
    simp only [← hC_card m, ENat.toNat_natCast, ENat.toENNReal_coe]
    calc 2 ^ p * 2 * #(C m) * M * (c * rbar) ^ q = 2 ^ (p + 1) * M * (c * rbar) ^ q * #(C m) := by
          rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]; ring
      _ ≤ 2 ^ (p + 1) * M * (2 * c * Nat.log2 #(C m)) ^ q * #(C m) := by
          rw [mul_comm 2 c, mul_assoc c 2]; gcongr; exact hX.q_pos.le; norm_cast
  refine hcov.trans ?_
  have hint : coveringNumber (ε₀ * 2⁻¹ ^ m) J ≤ coveringNumber (δ / 4) J :=
    coveringNumber_anti (by rw [div_le_iff₀ (by simp)]; convert hm₂ using 1; ring)
  gcongr _ * _ * (?_ * ?_) ^ q * ?_
  · exact hX.q_pos.le
  · dsimp only [c]; rw [mul_comm _ 8, ← mul_assoc, ← mul_assoc, mul_assoc]
    gcongr
    · norm_num
    · have hm₁' : ((ε₀ * 2⁻¹ ^ m : ℝ≥0) : ℝ≥0∞) ≤ δ := mod_cast hm₁
      simpa [ENNReal.inv_pow] using hm₁'
  · rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; simp only [Nat.cast_le]
    exact Nat.log_mono_right (ENat.toNat_le_toNat hint
      (ne_top_of_le_ne_top (by simpa) (IsCover.coveringNumber_le_encard (subset_rfl : J ⊆ J) (by simp))))
  · simpa only [ENat.toENNReal_le]

noncomputable def Cp (d p q : ℝ) : ℝ≥0∞ :=
  max (1 / ((2 ^ ((q - d) / p)) - 1) ^ p) (1 / (2 ^ (q - d) - 1))

lemma second_term_bound {J : Set T} {C : ℕ → Finset T} {k m : ℕ}
    (hX : IsAEKolmogorovProcess X P p q M) {ε₀ : ℝ≥0} (hε : ε₀ ≤ Metric.ediam J)
    (hC : ∀ n, IsCover (ε₀ * 2⁻¹ ^ n) J (C n)) (hC_subset : ∀ n, (C n : Set T) ⊆ J)
    (hC_card : ∀ n, #(C n) = coveringNumber (ε₀ * 2⁻¹ ^ n) J)
    {c₁ : ℝ≥0∞} {d : ℝ} (hdq : d < q) (h_cov : HasBoundedCoveringNumber J c₁ d)
    (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSequence C t k m) ω) ^ p ∂P
      ≤ 2 ^ d * M * c₁ * (2 * ε₀ * 2⁻¹ ^ m) ^ (q - d) * Cp d p q := by
  have hsucc : ∀ {j}, j < k →
      ∫⁻ ω, ⨆ (t : C k),
          edist (X (chainingSequence C t k j) ω) (X (chainingSequence C t k (j + 1)) ω) ^ p ∂P
        ≤ #(C (j + 1)) * M * (ε₀ * 2⁻¹ ^ j : ℝ≥0) ^ q := fun {j} hjk => by
    refine (Set.eq_empty_or_nonempty J).elim (fun hJe => ?_) (fun hJ => ?_)
    · have hCk : C k = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp (hJe ▸ hC_subset k))
      have : IsEmpty (C k) := ⟨fun x => by simpa [hCk] using x.2⟩
      simp
    let f₀ : { x : T // x ∈ C (j + 1) } → T × T := fun x => (chainingSequence C x (j + 1) j, x.1)
    let C' : Finset (T × T) := (C (j + 1)).attach.map ⟨f₀, fun _ _ h => Subtype.ext (congrArg Prod.snd h)⟩
    have hle := lintegral_mono (μ := P) fun ω => iSup_comp_le
      (fun x : { x : T × T // x ∈ C' } => edist (X x.1.1 ω) (X x.1.2 ω) ^ p)
      (fun x : C k => ⟨f₀ ⟨chainingSequence C x k (j + 1),
        chainingSequence_mem hC hJ x.2 (j + 1) (by omega)⟩,
        Finset.mem_map_of_mem _ (Finset.mem_attach _ _)⟩)
    simp only [f₀] at hle
    conv_lhs at hle => right; ext ω; congr; ext x; rw [chainingSequence_chainingSequence (j + 1) (by omega) j (by omega)]
    refine hle.trans ((by simp [C'] : #C' = #(C (j + 1))) ▸
      lintegral_sup_rpow_edist_le_card_mul_rpow hX (ε := (ε₀ * 2⁻¹ ^ j : ℝ≥0)) C' fun u hu => ?_)
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hu
    exact edist_chainingSequence_add_one_self hC hC_subset u.2
  -- Unified geometric-series bound for any exponent r > 0 (applied with r = 1 for p ≤ 1 and r = p for 1 ≤ p)
  have hgeom : ∀ (r : ℝ), 0 < r →
      (∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSequence C t k m) ω) ^ p ∂P ≤
        (∑ i ∈ Finset.range (k - m), (∫⁻ ω, ⨆ (t : C k),
          edist (X (chainingSequence C t k (m + i)) ω)
            (X (chainingSequence C t k (m + i + 1)) ω) ^ p ∂P) ^ (1 / r)) ^ r) →
      ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSequence C t k m) ω) ^ p ∂P ≤
        2 ^ d * M * c₁ * (2 * (ε₀ : ℝ≥0∞) * 2⁻¹ ^ m) ^ (q - d) / (2 ^ ((q - d) / r) - 1) ^ r := fun r hr hsum => by
    have hεn : ∀ n, ((ε₀ * 2⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) ≤ Metric.ediam J := fun n => by
      rw [← mul_one (Metric.ediam J), ENNReal.coe_mul]
      gcongr; norm_cast; exact pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : (∑ i ∈ Finset.range (k - m), (∫⁻ ω, ⨆ (t : C k),
        edist (X (chainingSequence C t k (m + i)) ω)
          (X (chainingSequence C t k (m + i + 1)) ω) ^ p ∂P) ^ (1 / r)) ^ r ≤
        M * c₁ * (∑ j ∈ Finset.range (k - m),
          ((ε₀ * 2⁻¹ ^ (m + j + 1) : ℝ≥0) : ℝ≥0∞) ^ (-d / r) *
            ((ε₀ * 2⁻¹ ^ (m + j) : ℝ≥0) : ℝ≥0∞) ^ (q / r)) ^ r := by
      calc _ ≤ (∑ i ∈ Finset.range (k - m),
              (#(C (m + i + 1)) * M * ((ε₀ * 2⁻¹ ^ (m + i) : ℝ≥0) : ℝ≥0∞) ^ q) ^ (1 / r)) ^ r := by
            gcongr with i hi; exact (hsucc (by simp at hi; omega)).trans_eq (by ring)
        _ = M * (∑ i ∈ Finset.range (k - m),
              (#(C (m + i + 1)) : ℝ≥0∞) ^ (1 / r) * ((ε₀ * 2⁻¹ ^ (m + i) : ℝ≥0) : ℝ≥0∞) ^ (q / r)) ^ r := by
            have hfac : ∀ i, (#(C (m + i + 1)) * M * ((ε₀ * 2⁻¹ ^ (m + i) : ℝ≥0) : ℝ≥0∞) ^ q) ^ (1 / r) =
                (M : ℝ≥0∞) ^ (1 / r) * ((#(C (m + i + 1)) : ℝ≥0∞) ^ (1 / r) *
                  ((ε₀ * 2⁻¹ ^ (m + i) : ℝ≥0) : ℝ≥0∞) ^ (q / r)) := fun i => by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul]; ring_nf
            simp_rw [hfac, ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hr.ne', ENNReal.rpow_one]
        _ ≤ M * (∑ i ∈ Finset.range (k - m),
              (c₁ * ((ε₀ * 2⁻¹ ^ (m + i + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ d) ^ (1 / r) *
                ((ε₀ * 2⁻¹ ^ (m + i) : ℝ≥0) : ℝ≥0∞) ^ (q / r)) ^ r := by
            gcongr with i _; rw [show (#(C (m + i + 1)) : ℝ≥0∞) = coveringNumber _ J by exact_mod_cast hC_card _]
            exact h_cov.coveringNumber_le _ (hεn _)
        _ = M * c₁ * (∑ j ∈ Finset.range (k - m),
              ((ε₀ * 2⁻¹ ^ (m + j + 1) : ℝ≥0) : ℝ≥0∞) ^ (-d / r) *
                ((ε₀ * 2⁻¹ ^ (m + j) : ℝ≥0) : ℝ≥0∞) ^ (q / r)) ^ r := by
            rw [mul_assoc]; congr 1
            have hc1 : c₁ = (c₁ ^ (1 / r)) ^ r := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
            conv_rhs => rw [hc1]
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le, Finset.mul_sum]
            congr with i
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_assoc,
              ENNReal.inv_rpow, neg_div, ENNReal.rpow_neg]; field_simp
    refine (hsum.trans h1).trans ?_
    rw [mul_comm _ c₁]; conv_rhs => rw [mul_comm _ c₁]
    simp only [mul_assoc, mul_div_assoc]; gcongr c₁ * ?_
    simp only [← mul_assoc]; rw [mul_comm (2 ^ d), mul_assoc]; gcongr M * ?_
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      ENNReal.coe_inv, ENNReal.coe_ofNat]
    have hterm : ∀ j, ((ε₀ : ℝ≥0∞) * 2⁻¹ ^ (m + j + 1)) ^ (-d / r) * ((ε₀ : ℝ≥0∞) * 2⁻¹ ^ (m + j)) ^ (q / r) =
        ((ε₀ : ℝ≥0∞) * 2⁻¹ ^ m) ^ ((q - d) / r) * (2⁻¹ ^ ((q - d) / r)) ^ j * 2⁻¹ ^ (-d / r) := fun j => by
      rw [pow_add (2⁻¹ : ℝ≥0∞) (m + j) 1, ← mul_assoc,
        ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp),
        mul_comm, ← mul_assoc,
        ← ENNReal.rpow_add_of_add_pos (x := (ε₀ : ℝ≥0∞) * 2⁻¹ ^ (m + j)) (y := q / r) (z := -d / r)
          (ENNReal.mul_ne_top (by simp) (by simp))
          (by rw [← add_div]; exact div_pos (by linarith) hr), pow_one]
      congr 1
      rw [← add_div, show q + -d = q - d by ring, pow_add, ← mul_assoc,
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg (by linarith) hr.le)]
      congr 1; rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul_natCast, mul_comm]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    have h2d : ((2⁻¹ : ℝ≥0∞) ^ (-d / r)) ^ r = 2 ^ d := by
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hr.ne', ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
    rw [h2d, mul_comm _ (2 ^ d)]; gcongr
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hr.ne', mul_assoc 2, mul_comm 2,
      ENNReal.mul_rpow_of_nonneg _ 2 (by linarith), mul_div_assoc]
    gcongr _ * ?_
    rw [div_eq_mul_inv]
    calc (∑ i ∈ Finset.range (k - m), ((2⁻¹ : ℝ≥0∞) ^ ((q - d) / r)) ^ i) ^ r
        ≤ (∑' (i : ℕ), ((2⁻¹ : ℝ≥0∞) ^ ((q - d) / r)) ^ i) ^ r := by gcongr; exact ENNReal.sum_le_tsum _
      _ = ((1 - (2⁻¹ : ℝ≥0∞) ^ ((q - d) / r))⁻¹) ^ r := by congr 1; exact ENNReal.tsum_geometric _
      _ = 2 ^ (q - d) * ((2 ^ ((q - d) / r) - 1) ^ r)⁻¹ := by
          have hsub : (1 - (2⁻¹ : ℝ≥0∞) ^ ((q - d) / r))⁻¹ =
              2 ^ ((q - d) / r) * (2 ^ ((q - d) / r) - 1)⁻¹ := by
            calc (1 - (2⁻¹ : ℝ≥0∞) ^ ((q - d) / r))⁻¹
                = ((2⁻¹ : ℝ≥0∞) ^ ((q - d) / r) * 2 ^ ((q - d) / r) - (2⁻¹ : ℝ≥0∞) ^ ((q - d) / r))⁻¹ := by
                    congr 2; rw [← ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg (by linarith) hr.le),
                      ENNReal.inv_mul_cancel (by simp) (by simp), ENNReal.one_rpow]
              _ = ((2⁻¹ : ℝ≥0∞) ^ ((q - d) / r) * (2 ^ ((q - d) / r) - 1))⁻¹ := by simp [ENNReal.mul_sub]
              _ = _ := by rw [ENNReal.mul_inv (.inr (by finiteness)) (.inl (by simp)), ENNReal.inv_rpow, inv_inv]
          rw [hsub, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
            div_mul_cancel₀ _ hr.ne', ENNReal.inv_rpow]
  rw [Cp, mul_max, mul_one_div, mul_one_div]
  rcases le_total p 1 with hp | hp
  · refine ((hgeom 1 zero_lt_one ?_).trans_eq (by simp)).trans (le_max_right _ _)
    simp only [div_one, ENNReal.rpow_one]
    rw [← lintegral_finsetSum' _ fun _ _ => .iSup fun _ => hX.aemeasurable_edist.pow_const _]
    gcongr with ω
    refine le_trans ?_ (finset_iSup_sum_le _)
    gcongr with t
    exact (ENNReal.rpow_le_rpow (edist_chainingSequence_le_sum_edist (X · ω) hm) hX.p_pos.le).trans
      (ENNReal.rpow_finsetSum_le_finsetSum_rpow hX.p_pos hp)
  · refine (hgeom p hX.p_pos ?_).trans (le_max_left _ _)
    simp only [← (ENNReal.monotone_rpow_of_nonneg hX.p_pos.le).map_iSup_of_continuousAt
      ENNReal.continuous_rpow_const.continuousAt (by simp [hX.p_pos])]
    refine le_trans ?_ (ENNReal.monotone_rpow_of_nonneg hX.p_pos.le
      (ENNReal.lintegral_Lp_finsum_le (fun _ _ => .iSup fun _ => hX.aemeasurable_edist) hp))
    dsimp only; rw [one_div, ENNReal.rpow_inv_rpow hX.p_pos.ne']
    gcongr with ω
    simp only [Finset.sum_apply]
    refine le_trans ?_ (finset_iSup_sum_le _)
    gcongr; exact edist_chainingSequence_le_sum_edist (X · ω) hm

end DOZZ.Proofs
