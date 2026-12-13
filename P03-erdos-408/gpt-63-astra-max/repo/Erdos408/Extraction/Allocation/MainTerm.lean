module

public import Erdos408.Analytic.IntegerKernel
public import Erdos408.Analytic.PrimeTwist
public import Erdos408.Extraction.Allocation.Endpoint

/-!
# Applying the two-sided correlation

`TwoSidedCorrelation` holds for large `x` under its two analytic premises.
`eventually_primeTwistBound` and `eventually_integerKernelBound` supply them
at the precision `A'` and modulus exponent `C_m` it asks for, with the
larger of their two constants `κ'` (both premises are monotone in `κ'`).

Each term of the signed expansion is then a two-sided correlation with:
the active groups `S = P ∪ Q`, split into small and big; the bands of an
inert monomial, enumerated by `Fin |S|`; the given slots and coefficient;
the clipped core `min(G_j, L^{B₀})`, invariant under all candidate primes;
and the cutoff `Ψ(y) = y Φ(y)`, which turns `Ψ(w/x)/w` into `Φ(w/x)/x`.
-/

@[expose] public noncomputable section

namespace Erdos408

section
open Finset Filter Real

/-- The conclusion of `TwoSidedCorrelation` for large `x`, after its
premises. -/
def TwoSidedBody (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ)
    (M : ℕ → ℝ) (A Cstar x : ℝ) : Prop :=
  ∀ (Sg Bg : Finset <| Finset ℕ) (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
    Disjoint Sg Bg → (Sg ∪ Bg : Set (Finset ℕ)).PairwiseDisjoint id →
    c₀ * Real.log (Real.log x) ≤ Sg.card → (Sg.card : ℝ) ≤ C₀ * Real.log (Real.log x) →
    c₀ * Real.log (Real.log x) ≤ Bg.card → (Bg.card : ℝ) ≤ C₀ * Real.log (Real.log x) →
    (∀ P ∈ Sg ∪ Bg, vlo ≤ harmonicMass P ∧ harmonicMass P ≤ vhi) →
    (∀ P ∈ Sg, P ⊆ primesIcc (Real.exp (Real.log x ^ᵣ 0.27))
      (Real.exp (Real.log x ^ᵣ 0.36))) →
    (∀ P ∈ Bg, P ⊆ primesIcc (Real.exp (Real.log x ^ᵣ 0.39))
      (Real.exp (Real.log x ^ᵣ 0.46))) →
    (∀ P ∈ Bg, ∃ y z : ℝ, P = primesIcc y z) →
    (r : ℝ) ≤ K₀ + CN * Real.log (Real.log <| Real.log x) →
    (∀ i, alo ≤ a i ∧ a i ≤ ahi) →
    (∀ i j, i ≠ j → Disjoint (band x <| a i) (band x <| a j)) →
    (∀ i, c / Real.log (Real.log x) ^ 20 ≤ u i) →
    ∑ i, v i ≤ 1 - c / Real.log (Real.log x) ^ 20 →
    (∀ Q, |Bc Q| ≤ 1) →
    (∀ n, G n = G (stripPrimes ((Sg ∪ Bg).biUnion id) n)) →
    (∀ n, 0 ≤ G n ∧ G n ≤ Real.log x ^ B₀) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) →
    (∀ (k : ℕ) (y : ℝ), |iteratedDeriv k Ψ y| ≤ M k * Real.log (Real.log x) ^ (CΨ * k)) →
    |∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊,
        Ψ (w / x) / w *
          (markedWeight Finset.univ q (fun i => band x <| a i) w *
            ((∑ Q ∈ slotTuples x u v with ∏ i, Q i ∣ w, Bc (Fin.init Q)) -
              ∑ Q ∈ slotTuples x u v, Bc (Fin.init Q) / ∏ i, (Q i : ℝ))) *
          G (w + 1) * markedWeight (Sg ∪ Bg) q₀ id w *
          markedWeight (Sg ∪ Bg) q₀ id (w + 1)| ≤
      Cstar * Real.log x ^ (-A)

/-- `PrimeTwistBound` is monotone in its constant when `L ≥ 0`. -/
lemma PrimeTwistBound.mono {x A E Cm κ κ' : ℝ} (h : PrimeTwistBound x A E Cm κ) (hκ : κ ≤ κ')
    (hx : 0 ≤ Real.log x) : PrimeTwistBound x A E Cm κ' :=
  fun H lo hi h1 h2 h3 h4 k hk1 hk2 χ u hu1 hu2 =>
    h H lo hi h1 h2 h3 h4 k hk1 hk2 χ u hu1 hu2 |>.trans
      <| mul_le_mul_of_nonneg_right hκ <| rpow_nonneg hx _

/-- `IntegerKernelBound` is monotone in its constant. -/
lemma IntegerKernelBound.mono {x Cm κ κ' : ℝ} (h : IntegerKernelBound x Cm κ) (hκ : κ ≤ κ') :
    IntegerKernelBound x Cm κ' :=
  fun H lo hi h1 h2 h3 h4 k a hk1 hk2 u hu1 hu2 =>
    h H lo hi h1 h2 h3 h4 k a hk1 hk2 u hu1 hu2 |>.trans
      <| mul_le_mul_of_nonneg_right hκ <| by positivity

/-- `TwoSidedCorrelation` with its premises discharged by
`eventually_primeTwistBound` and `eventually_integerKernelBound`. -/
theorem exists_twoSidedBody (h₂ : TwoSidedCorrelation) (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ)
    (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ) (M : ℕ → ℝ) (A : ℝ) (hq : 0 < q) (hq₁ : q < 1)
    (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hc₀ : 0 < c₀) (hvlo : 0 < vlo) (halo : 1 / 10 < alo)
    (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c) (hd : d ≤ 2) (hκ : 1 < κ) :
    ∃ Cstar : ℝ, ∀ᶠ x : ℝ in atTop,
      TwoSidedBody q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d B₀ κ CΨ M A Cstar x := by
  obtain ⟨A', Cm, h⟩ := h₂ q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d B₀ κ CΨ M A hq hq₁ hq₀ hq₀₁
    hc₀ hvlo halo hal hahi hc hd hκ
  obtain ⟨E, κ₁, hP⟩ := eventually_primeTwistBound A' Cm
  obtain ⟨κ₂, hI⟩ := eventually_integerKernelBound Cm
  obtain ⟨Cstar, hC⟩ := h E <| max κ₁ κ₂
  refine ⟨Cstar, ?_⟩
  filter_upwards [hC, hP, hI, eventually_le_log 0] with x hC hP hI hx
  exact hC (hP.mono (le_max_left _ _) hx) <| hI.mono <| le_max_right _ _

/-! ### The terms of the signed expansion -/

/-- The bands of the monomial `S`, enumerated by `Fin |S|`. -/
def monomialExponents (K : ℕ) (x : ℝ) (S : Finset (ℕ × ℕ)) (i : Fin S.card) : ℝ :=
  inertExponent K x (S.equivFin.symm i).1.1 (S.equivFin.symm i).1.2

/-- One term of the signed expansion: the two-sided correlation sum of the
active set `Act`, the bands of the monomial `S` and the core `G`. -/
def twoSidedSum (q : ℝ) (K : ℕ) (x κ : ℝ) (Φ : ℝ → ℝ) (S : Finset (ℕ × ℕ)) {k : ℕ}
    (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (G : ℕ → ℝ) (Act : Finset <| Finset ℕ) : ℝ :=
  ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊,
    (fun y => y * Φ y) (w / x) / w *
      (markedWeight Finset.univ q (fun i => band x <| monomialExponents K x S i) w *
        ((∑ Q ∈ slotTuples x u v with ∏ i, Q i ∣ w, B (Fin.init Q)) -
          ∑ Q ∈ slotTuples x u v, B (Fin.init Q) / ∏ i, (Q i : ℝ))) *
      G (w + 1) * markedWeight Act (1 / 2) id w * markedWeight Act (1 / 2) id (w + 1)

/-- The facts about the inert bands at a large `x` (`eventually_inertBands`). -/
def BandFacts (K : ℕ) (CN x : ℝ) : Prop :=
  (∀ p ∈ range K ×ˢ range (inertPerCluster K CN x),
      11 / 100 ≤ inertExponent K x p.1 p.2 ∧ inertExponent K x p.1 p.2 ≤ 39 / 200) ∧
    (∀ p ∈ range K ×ˢ range (inertPerCluster K CN x),
      ∀ p' ∈ range K ×ˢ range (inertPerCluster K CN x), p ≠ p' →
        Disjoint (band x <| inertExponent K x p.1 p.2) (band x <| inertExponent K x p'.1 p'.2)) ∧
    ((K * inertPerCluster K CN x : ℕ) : ℝ) ≤ K + max CN 0 * logLogLog x

/-- Each term of the signed expansion is a two-sided correlation, so it is
at most `C* L^{-A}`. -/
theorem abs_twoSidedSum_le {q c₂ c B₀ κ CΦ A Cstar x γ CN : ℝ} {K d j : ℕ} {M : ℕ → ℝ}
    (hbody : TwoSidedBody q (1 / 2) c₂ 1 (1 / 2) 3 (11 / 100) (39 / 200) K (max CN 0) c d B₀ κ
      (max CΦ 0) (fun r => κ * M r + r * M (r - 1)) A Cstar x)
    (hgroups : GroupFacts x) (hbands : BandFacts K CN x) (hx : 1 < x) (hT : 1 ≤ logLog x)
    (hγ : 1 ≤ x ^ γ) (hj : 1 ≤ j) (hκ : 1 < κ) {u v : Fin (d + 1) → ℝ}
    (hadm : AdmissibleSlots c x u v) {B : (Fin d → ℕ) → ℝ} (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1)
    {Φ : ℝ → ℝ} (hΦ : IsCutoff κ CΦ M x Φ) {Act : Finset <| Finset ℕ}
    (hAct : Act ⊆ candidateGroups x) (hS₁ : c₂ * logLog x ≤ (Act ∩ smallGroups x).card)
    (hS₂ : c₂ * logLog x ≤ (Act ∩ bigGroups x).card) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ range K ×ˢ range (inertPerCluster K CN x)) :
    |twoSidedSum q K x κ Φ S u v B (fun n => min (proxyCore x γ j n) <| Real.log x ^ B₀) Act| ≤
      Cstar * Real.log x ^ (-A) := by
  obtain ⟨hmass, hdisj, hsmall, hbig, hcs, hcb, -⟩ := hgroups
  obtain ⟨hexp, hbdisj, hcount⟩ := hbands
  have hunion : Act ∩ smallGroups x ∪ Act ∩ bigGroups x = Act := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.2 hAct
  have hsub : Act ∩ smallGroups x ∪ Act ∩ bigGroups x ⊆ candidateGroups x := by
    rw [hunion]
    exact hAct
  have hL := Real.log_pos hx
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_sub_one_of_pos hL
    rw [logLog] at hT
    linarith
  have hcut := isCutoff_mul_id hκ hT hΦ
  have h := hbody (Act ∩ smallGroups x) (Act ∩ bigGroups x) S.card (monomialExponents K x S) u v
    B (fun n => min (proxyCore x γ j n) <| Real.log x ^ B₀) (fun y => y * Φ y)
    (disjoint_of_subset_left inter_subset_right <| disjoint_of_subset_right inter_subset_right hdisj)
    (pairwiseDisjoint_candidateGroups hL1 |>.subset
        <| by rw [← coe_union]; exact coe_subset.2 hsub)
    hS₁
    (by
      have := card_le_card <| inter_subset_right (s₁ := Act) (s₂ := smallGroups x)
      have : ((Act ∩ smallGroups x).card : ℝ) ≤ (smallGroups x).card := by exact_mod_cast this
      simp only [one_mul]
      exact this.trans hcs)
    hS₂
    (by
      have := card_le_card <| inter_subset_right (s₁ := Act) (s₂ := bigGroups x)
      have : ((Act ∩ bigGroups x).card : ℝ) ≤ (bigGroups x).card := by exact_mod_cast this
      simp only [one_mul]
      exact this.trans hcb)
    (fun P hP => hmass P <| hsub hP)
    (fun P hP => hsmall P (mem_inter.1 hP).2)
    (fun P hP => hbig P (mem_inter.1 hP).2)
    (fun P hP => exists_eq_primesIcc_of_mem_bigGroups (mem_inter.1 hP).2)
    (by
      have h1 : (S.card : ℝ) ≤ ((K * inertPerCluster K CN x : ℕ) : ℝ) := by
        have := card_le_card hS
        rw [card_product, card_range, card_range] at this
        exact_mod_cast this
      exact h1.trans hcount)
    (fun i => hexp _ <| hS (S.equivFin.symm i).2)
    (fun i i' hii' => hbdisj _ (hS (S.equivFin.symm i).2) _ (hS (S.equivFin.symm i').2)
      fun h => hii' <| S.equivFin.symm.injective <| Subtype.ext h)
    hadm.1 hadm.2 (fun Q => abs_le.2 ⟨by linarith [(hB Q).1], hB Q |>.2⟩)
    (fun n => by
      rw [proxyCore_stripPrimes]
      intro p hp
      obtain ⟨g, hg, hpg⟩ := mem_biUnion.1 hp
      exact mem_biUnion.2 ⟨g, hsub hg, hpg⟩)
    (fun n => ⟨le_min (proxyCore_nonneg hj hγ n) <| rpow_nonneg hL.le _, min_le_right _ _⟩)
    hcut.1 hcut.2.1 hcut.2.2
  rw [hunion] at h
  exact h

end

/-!
# The signed expansion of the retained patterns

On the retained patterns the clipped-core sum
`∑_w Φ(w/x) P(w) (f_𝔟 - C_𝔟)(w) G(w + 1) S(w)` expands into
`∑_{(P, Q)} ∑_{(U, S)} ± c₁^{|P ∪ Q|} c_w^{|S|} x · Σ(P ∪ Q, S)`, where
`(P, Q)` runs over the retained patterns `P` and the expanded failure sets
`Q ⊆ 𝒞 ∖ P`, `(U, S)` over the monomials of the inert polynomial, and
`Σ(Act, S)` is the two-sided correlation sum of `TwoSidedCorrelation`. There
are at most `4^{|𝒞|} · 2^K 2^{K N/K}` terms, each with coefficient at most
`1` in absolute value.
-/

open Finset

/-- The pairs `(P, Q)`: a retained pattern `P` and a set `Q ⊆ 𝒞 ∖ P` of
expanded failure factors. -/
def patternIndex (c₂ x : ℝ) : Finset (Σ _ : Finset (Finset ℕ), Finset (Finset ℕ)) :=
  candidateGroups x |>.powerset.filter (ManySuccesses c₂ x) |>.sigma
    fun P => (candidateGroups x \ P).powerset

/-- The monomials `(U, S)` of the inert polynomial. -/
def monomialIndex (K : ℕ) (CN x : ℝ) : Finset (Σ _ : Finset ℕ, Finset (ℕ × ℕ)) :=
  range K |>.powerset.sigma fun U => (U ×ˢ range (inertPerCluster K CN x)).powerset

/-- The coefficient `(-1)^{|Q|} c₁^{|P ∪ Q|} (-1)^{|U| + |S|} c_w^{|S|}` of a
term. -/
def expansionCoeff (c₁ cw : ℝ) (i : Σ _ : Finset (Finset ℕ), Finset (Finset ℕ))
    (m : Σ _ : Finset ℕ, Finset (ℕ × ℕ)) : ℝ :=
  (-1) ^ i.2.card * c₁ ^ (i.1 ∪ i.2).card * ((-1) ^ (m.1.card + m.2.card) * cw ^ m.2.card)

/-- The signed expansion of the clipped-core sum on the retained patterns. -/
theorem sum_mul_successProb_eq (q cw : ℝ) (hq : q ≠ 0) (K : ℕ) (CN : ℝ) {x : ℝ} (hx : 0 < x)
    (κ : ℝ) (Φ : ℝ → ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (G : ℕ → ℝ)
    (c₁ c₂ : ℝ) :
    ∑ w ∈ Icc 1 ⌊κ * x⌋₊,
        Φ (w / x) * endpoint q cw K CN x u v B w * G (w + 1) * successProb c₁ c₂ x w =
      ∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x,
        expansionCoeff c₁ cw i m * x * twoSidedSum q K x κ Φ m.2 u v B G (i.1 ∪ i.2) := by
  have hterm : ∀ w ∈ Icc 1 ⌊κ * x⌋₊,
      Φ (w / x) * endpoint q cw K CN x u v B w * G (w + 1) * successProb c₁ c₂ x w =
        ∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x, expansionCoeff c₁ cw i m * x *
          ((fun y => y * Φ y) (w / x) / w *
            (markedWeight Finset.univ q (fun i => band x <| monomialExponents K x m.2 i) w *
              (slotCount x u v B w - slotMean x u v B)) *
            G (w + 1) * markedWeight (i.1 ∪ i.2) (1 / 2) id w *
            markedWeight (i.1 ∪ i.2) (1 / 2) id (w + 1)) := by
    intro w hw
    have hw0 : (w : ℝ) ≠ 0 := by
      have := mem_Icc.1 hw |>.1
      positivity
    have hΦw : Φ (w / x) = x * (w / x * Φ (w / x) / w) := by
      field_simp
    rw [successProb_eq, sum_sigma', endpoint, inertPoly_eq_sum, sum_sigma']
    simp only [sum_mul, mul_sum]
    rw [patternIndex, monomialIndex]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro m _
    rw [inertMonomial_eq q hq, expansionCoeff]
    conv_lhs => rw [hΦw]
    simp only [monomialExponents]
    ring
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [twoSidedSum, mul_sum]
  rfl

/-- There are at most `4^{|𝒞|}` pairs `(P, Q)`. -/
lemma card_patternIndex_le (c₂ x : ℝ) :
    (patternIndex c₂ x).card ≤ 4 ^ (candidateGroups x).card := by
  rw [patternIndex, card_sigma]
  calc _
      ≤ ∑ _P ∈ candidateGroups x |>.powerset, 2 ^ (candidateGroups x).card := by
        refine sum_le_sum_of_subset (filter_subset _ _) |>.trans <| sum_le_sum fun P _ => ?_
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by norm_num) <| card_le_card sdiff_subset
    _ = _ := by
        rw [sum_const, card_powerset, smul_eq_mul, ← mul_pow]
        norm_num

/-- There are at most `2^K 2^{K N/K}` monomials. -/
lemma card_monomialIndex_le (K : ℕ) (CN x : ℝ) :
    (monomialIndex K CN x).card ≤ 2 ^ K * 2 ^ (K * inertPerCluster K CN x) := by
  rw [monomialIndex, card_sigma]
  calc _
      ≤ ∑ _U ∈ range K |>.powerset, 2 ^ (K * inertPerCluster K CN x) := by
        refine sum_le_sum fun U hU => ?_
        rw [card_powerset, card_product, card_range]
        refine Nat.pow_le_pow_right (by norm_num) <| Nat.mul_le_mul_right _ ?_
        simpa using card_le_card <| mem_powerset.1 hU
    _ = _ := by simp

/-- With `0 ≤ c₁, c_w ≤ 1`, the coefficients are at most `1`. -/
lemma abs_expansionCoeff_le {c₁ cw : ℝ} (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1) (hcw : 0 ≤ cw)
    (hcw' : cw ≤ 1) (i : Σ _ : Finset (Finset ℕ), Finset (Finset ℕ))
    (m : Σ _ : Finset ℕ, Finset (ℕ × ℕ)) : |expansionCoeff c₁ cw i m| ≤ 1 := by
  simp only [expansionCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hc₁, abs_of_nonneg hcw]
  have h1 := pow_le_one₀ (n := (i.1 ∪ i.2).card) hc₁ hc₁'
  have h2 := pow_le_one₀ (n := m.2.card) hcw hcw'
  have h3 : 0 ≤ cw ^ m.2.card := by positivity
  nlinarith

/-- The signed expansion is at most the number of terms times `x C* L^{-A}`. -/
theorem abs_sum_expansion_le {c₁ cw c₂ x : ℝ} {K : ℕ} {CN : ℝ} (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1)
    (hcw : 0 ≤ cw) (hcw' : cw ≤ 1) (hx : 0 ≤ x) {F : (Σ _ : Finset (Finset ℕ), Finset (Finset ℕ)) →
      (Σ _ : Finset ℕ, Finset (ℕ × ℕ)) → ℝ} {R : ℝ}
    (hF : ∀ i ∈ patternIndex c₂ x, ∀ m ∈ monomialIndex K CN x, |F i m| ≤ R) :
    |∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x, expansionCoeff c₁ cw i m * x * F i m| ≤
      (patternIndex c₂ x).card * (monomialIndex K CN x).card * (x * R) := by
  refine abs_sum_le_sum_abs _ _ |>.trans ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => abs_sum_le_sum_abs _ _ |>.trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun m hm => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx]
  have h1 := abs_expansionCoeff_le hc₁ hc₁' hcw hcw' i m
  have h2 := hF i hi m hm
  calc _ ≤ 1 * x * R := by gcongr
    _ = _ := by ring

end Erdos408
