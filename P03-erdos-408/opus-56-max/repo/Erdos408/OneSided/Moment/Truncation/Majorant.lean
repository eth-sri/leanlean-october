module

public import Erdos408.OneSided.Moment.Phased.Ghost
public import Erdos408.OneSided.Moment.Phased.HighRank
public import Erdos408.OneSided.Moment.Phased.Edge
public import Erdos408.OneSided.Moment.Phased.Rows
public import Erdos408.OneSided.Moment.Truncation.Cap

/-!
# The absolute majorant of the truncation error

The second step of M3 (`eventually_distinctSum_truncation` in `Moment/Memory.lean`, PD
`mem:truncation-error`). By `distinctSum_sub_eq`, the difference of the distinct-birth history
sums with caps `B ≤ B'` runs over histories that leave the memories of size at most `B`. From
an empty memory such a history has more than `B - K N` ghost births
(`lt_of_not_staysBelow`). Inserting a factor `2` at every ghost birth therefore gains
`2^{-(B + 1 - KN)}` on these histories, and the inserted majorant is bounded over *all*
histories by a weighted row iteration (`sum_history_le_of_rows`), with no use of distinctness.

* `dblGhostCoef`: the ghost coefficient with the creation coefficient doubled. Its modulus is
  `2^{|batch|}` times the modulus of the ghost coefficient (`norm_dblGhostCoef`), so
  `‖w(s, h)‖ 2^{ghost births} = ∏ ‖dblGhost‖ ∏ ‖edge‖` (`norm_chainWeight_mul_two_pow`).
* `sum_dblGhostCoef_le`: the doubled ghost has weighted row sums at most
  `exp(v₀ · 4K/ρ)` against `v₀^{size}`, with `v₀ = 1/(ρ(1 - ρ²))` (`ghost_row`).
* `sum_chainEdgeCoef_weight_le`: an edge stores at most `K` particles, so a row bound for the
  edge gives a row bound against `v₀^{size}` at the cost of `v₀^K`.
* `norm_distinctSum_sub_mul_le`: if the doubled ghosts and the edges have weighted row sums at
  most `R_G` and `R_E`, then
  `‖distinctSum(B') - distinctSum(B)‖ 2^{B+1} ≤ 2^{KN} R_G^{N+1} R_E^N ∑_s μ(s) |𝐛(s)|`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Finset Real

variable {K : ℕ}

section

variable (q x : ℝ) (d : Data K) (Y d₀ u v r : ℝ) (B : ℕ)

open scoped Classical in
/-- The doubled ghost coefficient: `chainGhostCoef` with the creation coefficient
`cre(p, ℓ) = -η'_j V(p)/ρ` replaced by `2 cre(p, ℓ)`. -/
def dblGhostCoef (N j : ℕ) (s : ChainState x d Y d₀ u v r B)
    (c : (Particle x d → ℕ) × (Particle x d → ℕ)) : ℂ :=
  ghostCoef (HitsAt x d s.1.1) (fun xp : Particle x d => primeWeight q x d N xp.1.1)
      (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
    (fun xp : Particle x d => 2 * (-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q))
    B s.2.2 c

/-- The weight `v₀ = 1/(ρ(1 - ρ²))` of the ghost row bound. -/
def truncV  := 1 / (pendingWeight q * (1 - pendingWeight q ^ 2))

variable {q x d Y d₀ u v r B}

/-- Doubling the creation coefficient multiplies the modulus by `2^{|batch|}`. -/
theorem norm_dblGhostCoef (N j) (s) (c : GhostChoice x d) :
    ‖dblGhostCoef q x d Y d₀ u v r B N j s c‖ =
      2 ^ memSize c.2 * ‖chainGhostCoef q x d Y d₀ u v r B N j s c‖ := by
  by_cases hv : GhostValid (HitsAt x d s.1.1) B s.2.2.1 c
  · rw [dblGhostCoef, chainGhostCoef, ghostCoef, ghostCoef, ite_eq_left hv, ite_eq_left hv,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, show ∏ xp : Particle x d, ghostFactor (fun xp => primeWeight q x d N xp.1.1)
        (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
        (fun xp => 2 * (-dampDefect q N j * primeMass x d xp.1.1 /
          pendingWeight q)) xp (hitPart (HitsAt x d s.1.1) s.2.2.1 xp) (c.1 xp) (c.2 xp) =
        2 ^ memSize c.2 * ∏ xp : Particle x d, ghostFactor
          (fun xp => primeWeight q x d N xp.1.1)
          (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
          (fun xp => -dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q)
          xp (hitPart (HitsAt x d s.1.1) s.2.2.1 xp) (c.1 xp) (c.2 xp) by
      rw [memSize, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun xp _ => ?_
      simp only [ghostFactor, mul_pow]
      ring, abs_mul, abs_of_nonneg (pow_nonneg zero_le_two _)]
  · rw [dblGhostCoef, chainGhostCoef, ghostCoef, ghostCoef, ite_eq_right hv, ite_eq_right hv,
      norm_zero, mul_zero]

/-- **The inserted factors**: `‖w(s, h)‖ 2^{ghost births} = ∏_j ‖dblGhost_j‖ ∏_j ‖edge_j‖`. -/
theorem norm_chainWeight_mul_two_pow {A₀ } {N } (s)
    (h : History x d Y d₀ u v r N) :
    ‖chainWeight q A₀ s h‖ * 2 ^ ghostBirths x d Y d₀ u v r h =
      (∏ j : Fin (N + 1), ‖dblGhostCoef q x d Y d₀ u v r B N j (chainVisit s h j) (h.1 j)‖) *
        ∏ j : Fin N, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N
          (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc))
            (h.2 j)‖ := by
  simp only [chainWeight, ghostBirths, norm_mul, norm_prod, norm_dblGhostCoef,
    prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

/-! ### Band facts -/

/-- The hitting particles have one line per band prime, so a sum over them of a nonnegative
function of the prime is at most the sum over the band primes. -/
private theorem sum_hits_le_sum_bandPrimes' (z) {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ xp with HitsAt x d z xp, f xp.1.1 ≤ ∑ p ∈ bandPrimes x d, f p := by
  rw [← sum_image (f := f) (g := fun xp : Particle x d => xp.1.1)]
  · exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.2 fun xp _ => Erdos408.OneSided.fst_mem_bandPrimes xp) fun p _ _ => hf p
  · intro xp hxp yp hyp h
    have hxp' : lineOf xp.1.1 z = xp.1.2 := (mem_filter.1 (mem_coe.1 hxp)).2
    have hyp' : lineOf yp.1.1 z = yp.1.2 := (mem_filter.1 (mem_coe.1 hyp)).2
    grind

section
variable (hq : 0 < q) (hq₁ : q < 1)
include hq hq₁

/-- `v₀ ≥ 1`. -/
theorem one_le_truncV : 1 ≤ truncV q := by
  have hρ0 : 0 < pendingWeight q := Real.rpow_pos_of_pos hq _
  have hρ1 : pendingWeight q < 1 := Real.rpow_lt_one hq.le hq₁ (by norm_num)
  have hρ2 : pendingWeight q ^ 2 < 1 := by nlinarith
  rw [truncV, le_div_iff₀ (mul_pos hρ0 (by linarith)), one_mul]
  exact by nlinarith

/-! ### The row bounds -/

/-- **The doubled ghost row bound**: against `v₀^{size}` with `v₀ = 1/(ρ(1 - ρ²))`, the doubled
ghost has row sums at most `exp(v₀ · 4K/ρ)`. The hitting particles carry
`∑ |2 cre| ν ≤ (4/ρ) ∑_p 1/p ≤ 4K/ρ`, since `V(p) ν(p) ≤ 2/p`. -/
theorem sum_dblGhostCoef_le {N }
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hVν : ∀ p ∈ bandPrimes x d, primeMass x d p * primeWeight q x d N p ≤ 2 * (1 / p))
    (hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1) (j) (t) :
    ∑ c ∈ multBox B ×ˢ multBox B, ‖dblGhostCoef q x d Y d₀ u v r B N j t c‖ *
        truncV q ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
      Real.exp (truncV q * (4 * K / pendingWeight q)) * truncV q ^ memSize t.2.2.1 := by
  set ρ := pendingWeight q with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hv₀ := lt_of_lt_of_le zero_lt_one (one_le_truncV hq hq₁)
  obtain ⟨hη0, hη1⟩ := dampDefect_mem_Icc' hq hq₁ N j
  -- `0 ≤ surv ≤ ρ²`, since `q_j ≤ √q = ρ⁴`
  have hcre : ∑ xp with HitsAt x d t.1.1 xp,
      |2 * (-dampDefect q N j * primeMass x d xp.1.1 / ρ)| * primeWeight q x d N xp.1.1 ≤
        4 * K / ρ :=
    calc _
        ≤ _ := by
          refine sum_le_sum fun xp _ => ?_
          have h := hVν _ (Erdos408.OneSided.fst_mem_bandPrimes xp)
          rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_nonneg hη0,
            abs_of_nonneg (Erdos408.OneSided.primeMass_nonneg' _), abs_of_pos hρ0, abs_two]
          calc _
              = 2 * dampDefect q N j / ρ *
                  (primeMass x d xp.1.1 * primeWeight q x d N xp.1.1) := by ring
            _ ≤ 2 * 1 / ρ * (2 * (1 / (xp.1.1 : ℝ))) :=
                mul_le_mul (div_le_div_of_nonneg_right (by linarith) hρ0.le) h
                  (mul_nonneg (Erdos408.OneSided.primeMass_nonneg' _) (hν _)) (by positivity)
            _ = 4 / ρ * (1 / (xp.1.1 : ℝ)) := by ring
      _ ≤ _ :=
          sum_hits_le_sum_bandPrimes' t.1.1 
            fun p => by positivity
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Erdos408.OneSided.sum_one_div_bandPrimes_le hV₁) (by positivity)
      _ = 4 * K / ρ := by ring
  calc _
      ≤ _ :=
        ghost_row (fun xp => hν _) (by positivity) hv₀ (by
            calc _
                ≤ _ :=
                  add_le_add (show (1 - dampDefect q N j) / ρ ^ 2 ≤ ρ ^ 2 by
                      have hqs : q ≤ Real.sqrt q := by
                        calc q = _ := (Real.mul_self_sqrt hq.le).symm
                          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hq₁.le) (Real.sqrt_nonneg q)
                          _ = _ := mul_one _
                      have hqj : 1 - dampDefect q N j ≤ ρ ^ 4 := by
                        rw [hρ, Erdos408.OneSided.pendingWeight_pow_four hq]
                        unfold dampDefect
                        split_ifs <;> linarith
                      rw [div_le_iff₀ (by positivity)]
                      linarith) (div_le_div_of_nonneg_right (show |-dampDefect q N j / ρ| ≤ 1 / ρ by
                      rw [abs_div, abs_neg, abs_of_nonneg hη0, abs_of_pos hρ0]
                      gcongr) hv₀.le)
              _ = 1 := by rw [show 1 / ρ / truncV q = 1 - ρ ^ 2 by
                  rw [truncV, ← hρ]
                  field_simp]; ring) t.2.2
    _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcre hv₀.le)) (pow_nonneg hv₀.le _)

end

/-- **The weighted edge row bound**: an edge stores at most `K` particles, so for `v₀ ≥ 1` a
bound `R` on its absolute row sums gives the bound `v₀^K R` against `v₀^{size}`. -/
theorem sum_chainEdgeCoef_weight_le {A₀ v₀ R } {N } (hv₀ : 1 ≤ v₀)
    (t)
    (hR : ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖ ≤ R) :
    ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖ *
        v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B t c).2.2.1 ≤
      v₀ ^ K * R * v₀ ^ memSize t.2.2.1 :=
  calc _
      ≤ ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖ *
          (v₀ ^ K * v₀ ^ memSize t.2.2.1) := by
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← pow_add, add_comm K]
        exact pow_le_pow_right₀ hv₀ (memSize_chainEdgeOut_le_add t c)
    _ = (∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖) *
          (v₀ ^ K * v₀ ^ memSize t.2.2.1) := (sum_mul _ _ _).symm
    _ ≤ R * (v₀ ^ K * v₀ ^ memSize t.2.2.1) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
    _ = v₀ ^ K * R * v₀ ^ memSize t.2.2.1 := by ring

/-! ### The majorant -/

open scoped Classical in
/-- **The truncation majorant**: for caps `B ≤ B'`, if the doubled ghosts and the edges of the
cap-`B'` chain have row sums at most `R_G` and `R_E` against `v₀^{size}` with `v₀ ≥ 1`, then
`‖distinctSum(B') - distinctSum(B)‖ 2^{B+1} ≤ 2^{KN} R_G^{N+1} R_E^N ∑_s μ(s) |𝐛(s)|`. -/
theorem norm_distinctSum_sub_mul_le {A₀ v₀ RG RE } {B' N } (hB : B ≤ B') (hv₀ : 1 ≤ v₀)
    (hRG : 0 ≤ RG) (hRE : 0 ≤ RE) (hμ : ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B' N s)
    (hG : ∀ j t,
      ∑ c ∈ multBox B' ×ˢ multBox B', ‖dblGhostCoef q x d Y d₀ u v r B' N j t c‖ *
          v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B' t c).2.2.1 ≤
        RG * v₀ ^ memSize t.2.2.1)
    (hE : ∀ t,
      ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B' N t c‖ *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B' t c).2.2.1 ≤
        RE * v₀ ^ memSize t.2.2.1) :
    ‖distinctSum q A₀ x d Y d₀ u v r B' N - distinctSum q A₀ x d Y d₀ u v r B N‖ *
        2 ^ (B + 1) ≤
      2 ^ (K * N) * RG ^ (N + 1) * RE ^ N *
        ∑ s, chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ := by
  set C := 2 ^ (K * N) * RG ^ (N + 1) * RE ^ N with hC
  have hrow : ∀ s : ChainState x d Y d₀ u v r B',
      ∑ h ∈ histories x d Y d₀ u v r B' N,
        (∏ j : Fin (N + 1), ‖dblGhostCoef q x d Y d₀ u v r B' N j (chainVisit s h j) (h.1 j)‖) *
          (∏ j : Fin N, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B' N
            (chainGhostOut x d Y d₀ u v r B' (chainVisit s h j.castSucc) (h.1 j.castSucc))
              (h.2 j)‖) * 1 ≤
        RG ^ (N + 1) * RE ^ N * v₀ ^ memSize s.2.2.1 := by
    intro s
    have := sum_history_le_of_rows (h := fun t => v₀ ^ memSize t.2.2.1) (f := fun _ => 1)
      (fun t => one_le_pow₀ hv₀) N
      (fun j t c => ‖dblGhostCoef q x d Y d₀ u v r B' N j t c‖)
      (fun _ t e => ‖chainEdgeCoef q A₀ x d Y d₀ u v r B' N t e‖) (fun _ => RG) (fun _ => RE)
      (fun _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) (fun _ => hRG) (fun _ => hRE)
      (fun j t => hG j t) (fun _ t => hE t) s
    simpa  using this
  -- one state
  rw [show distinctSum q A₀ x d Y d₀ u v r B' N - distinctSum q A₀ x d Y d₀ u v r B N = ∑ s, (chainMeasure q x d Y d₀ u v r B' N s : ℂ) * chainInit x d Y d₀ u v r B' s * ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter (fun h => BirthsDistinct (births s h))).filter (fun h => ¬ StaysBelow B s h), chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h) by
      rw [show distinctSum q A₀ x d Y d₀ u v r B N = ∑ s, chainMeasure q x d Y d₀ u v r B' N s * chainInit x d Y d₀ u v r B' s * ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter (fun h => BirthsDistinct (births s h))).filter (StaysBelow B s), chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h) by
          unfold distinctSum
          refine Fintype.sum_of_injective (capEmbed hB) (by
              rintro ⟨z, l, S⟩ ⟨z', l', S'⟩ h
              simp only [capEmbed, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, h⟩ := h
              rw [Subtype.ext (Subtype.mk.inj h)]) _ _ (fun s hs => ?_)
            (fun s => ?_)
          · rw [show chainInit x d Y d₀ u v r B' s = 0 by
                unfold chainInit
                refine ite_eq_right fun h => absurd (mem_range_capEmbed hB ?_) hs
                omega, mul_zero, zero_mul]
          · rw [show ∑ h ∈ (histories x d Y d₀ u v r B N).filter (fun h => BirthsDistinct (births s h)), chainWeight q A₀ s h * chainInit x d Y d₀ u v r B (chainEnd s h) = ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter (fun h => BirthsDistinct (births (capEmbed hB s) h))).filter (fun h => StaysBelow B (capEmbed hB s) h), chainWeight q A₀ (capEmbed hB s) h * chainInit x d Y d₀ u v r B' (chainEnd (capEmbed hB s) h) by
              set F : History x d Y d₀ u v r N → ℂ := fun h =>
                if BirthsDistinct (births (capEmbed hB s) h) ∧ StaysBelow B (capEmbed hB s) h then
                  chainWeight q A₀ (capEmbed hB s) h *
                    chainInit x d Y d₀ u v r B' (chainEnd (capEmbed hB s) h)
                else 0 with hF
              rw [filter_filter, sum_filter, sum_filter]
              rw [sum_congr rfl (show ∀ h ∈ histories x d Y d₀ u v r B N, (if BirthsDistinct (births s h) then chainWeight q A₀ s h * chainInit x d Y d₀ u v r B (chainEnd s h) else 0) = F h by
                  intro h _
                  by_cases hw : chainWeight q A₀ s h = 0
                  · rw [hF]
                    dsimp only
                    split_ifs with h₁ h₂ h₂
                    · rw [(chainWeight_capEmbed_of_staysBelow hB h₂.2).1, hw, zero_mul, zero_mul]
                    · rw [hw, zero_mul]
                    · rw [(chainWeight_capEmbed_of_staysBelow hB h₂.2).1, hw, zero_mul]
                    · rfl
                  · have hs := staysBelow_capEmbed_of_ne_zero hB hw
                    obtain ⟨hw', he'⟩ := chainWeight_capEmbed_of_staysBelow (q := q) (A₀ := A₀) hB hs
                    have hbatch : ∀ j, memSize (h.1 j).2 ≤ B := fun j =>
                      (ghostValid_of_chainGhostCoef_ne_zero
                        ((coef_ne_zero_of_chainWeight_ne_zero hw).1 j)).memSize_le
                    rw [hF]
                    dsimp only
                    rw [show BirthsDistinct (births (capEmbed hB s) h) ↔ BirthsDistinct (births s h) by
                        set φ : BirthAddr (K := K) x B N → BirthAddr (K := K) x B' N :=
                          Sum.map id (Sum.map id (Prod.map id (Fin.castLE hB))) with hφ
                        rw [← show births (capEmbed hB s) h ∘ φ = births s h by
                            funext a
                            rcases a with ⟨i, k⟩ | ⟨j, i⟩ | ⟨j, k⟩ <;> rfl, birthsDistinct_comp_iff (Function.Injective.sumMap Function.injective_id
                              (Function.Injective.sumMap Function.injective_id
                                (Function.Injective.prodMap Function.injective_id (Fin.castLE_injective hB))))]
                        rintro (⟨i, k⟩ | ⟨j, i⟩ | ⟨j, k⟩) ha
                        · exact absurd ⟨Sum.inl (i, k), rfl⟩ ha
                        · exact absurd ⟨Sum.inr (Sum.inl (j, i)), rfl⟩ ha
                        · show (batchPrimes x d (h.1 j).2)[k.1]? = none
                          rw [List.getElem?_eq_none_iff, batchPrimes_length_eq_memSize]
                          exact (hbatch j).trans (by
                              by_contra hk
                              exact ha ⟨Sum.inr (Sum.inr (j, ⟨k.1, by omega⟩)), rfl⟩), hw', he']
                    simp only [hs, and_true]
                    rfl)]
              refine sum_subset (by
                  intro h hh
                  simp only [histories, mem_product, Fintype.mem_piFinset, multBox, mem_range] at hh ⊢
                  exact ⟨fun j => ⟨fun xp => by have := (hh.1 j).1 xp; omega,
                    fun xp => by have := (hh.1 j).2 xp; omega⟩, hh.2⟩) fun h hh hh' => ?_
              split_ifs with h₁
              · by_contra hne
                have hw := left_ne_zero_of_mul hne
                rw [(chainWeight_capEmbed_of_staysBelow hB h₁.2).1] at hw
                refine hh' (mem_histories_of_ne_zero hw fun j => ?_)
                exact (Fintype.mem_piFinset.1 (mem_product.1 hh).2) j
              · rfl]
            rfl]
      unfold distinctSum
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← sum_filter_add_sum_filter_not _ (StaysBelow B s), add_sub_cancel_left]]
  calc _
      ≤ _ :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun s _ => (show ∀ s : ChainState x d Y d₀ u v r B', ‖(chainMeasure q x d Y d₀ u v r B' N s : ℂ) * chainInit x d Y d₀ u v r B' s * ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter (fun h => BirthsDistinct (births s h))).filter (fun h => ¬ StaysBelow B s h), chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ * 2 ^ (B + 1) ≤ C * (chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖) by
            intro s
            by_cases h0 : chainInit x d Y d₀ u v r B' s = 0
            · simp [h0]
            have hs : memSize s.2.2.1 = 0 := by
              by_contra hs
              exact h0 (by rw [chainInit]; exact ite_eq_right fun h => hs h.2)
            set H := ((histories x d Y d₀ u v r B' N).filter
              (fun h => BirthsDistinct (births s h))).filter (fun h => ¬ StaysBelow B s h) with hH
            set P : History x d Y d₀ u v r N → ℝ := fun h =>
              (∏ j : Fin (N + 1), ‖dblGhostCoef q x d Y d₀ u v r B' N j (chainVisit s h j) (h.1 j)‖) *
                ∏ j : Fin N, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B' N
                  (chainGhostOut x d Y d₀ u v r B' (chainVisit s h j.castSucc) (h.1 j.castSucc))
                    (h.2 j)‖ with hP
            have hP0 : ∀ h, 0 ≤ P h := fun h =>
              mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
            have hh : ∀ h ∈ H, ‖chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
                2 ^ (B + 1) ≤ 2 ^ (K * N) * P h := by
              intro h hh
              have hlt := show B < K * N + ghostBirths x d Y d₀ u v r h by
                  have hh := (mem_filter.1 hh).2
                  unfold StaysBelow at hh
                  push Not at hh
                  obtain ⟨j, hj⟩ := hh
                  have hv := memSize_chainVisit_le s h j
                  have hg := memSize_chainGhostOut_le_add (chainVisit s h j) (h.1 j)
                  have hsum : (∑ i : Fin (N + 1), if i.1 < j.1 then memSize (h.1 i).2 else 0) +
                      memSize (h.1 j).2 ≤ ghostBirths x d Y d₀ u v r h := by
                    unfold ghostBirths
                    calc _
                        = ∑ i : Fin (N + 1), ((if i.1 < j.1 then memSize (h.1 i).2 else 0) +
                            if i = j then memSize (h.1 i).2 else 0) := by
                          simp [sum_add_distrib]
                      _ ≤ ∑ i, memSize (h.1 i).2 := by
                          refine sum_le_sum fun i _ => ?_
                          by_cases h₁ : i = j
                          · subst h₁
                            simp
                          · split_ifs <;> omega
                  have hjN : K * j.1 ≤ K * N := Nat.mul_le_mul_left K (Nat.lt_succ_iff.1 j.2)
                  omega
              have hb : ‖chainInit x d Y d₀ u v r B' (chainEnd s h)‖ ≤ 1 := by
                unfold chainInit
                split_ifs <;> simp
              have h2 : (2 : ℝ) ^ (B + 1) ≤ 2 ^ (K * N) * 2 ^ ghostBirths x d Y d₀ u v r h := by
                rw [← pow_add]
                exact pow_le_pow_right₀ one_le_two (by omega)
              calc ‖chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ * 2 ^ (B + 1)
                  ≤ ‖chainWeight q A₀ s h‖ * 1 * (2 ^ (K * N) * 2 ^ ghostBirths x d Y d₀ u v r h) := by
                    rw [norm_mul]
                    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) h2 (by positivity)
                      (by positivity)
                _ = 2 ^ (K * N) * P h := by
                    rw [mul_one, mul_left_comm, norm_chainWeight_mul_two_pow]
            have hX : ‖∑ h ∈ H, chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
                2 ^ (B + 1) ≤ C :=
              calc ‖∑ h ∈ H, chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
                    2 ^ (B + 1)
                  ≤ (∑ h ∈ H, ‖chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖) *
                      2 ^ (B + 1) :=
                    mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
                _ ≤ ∑ h ∈ H, 2 ^ (K * N) * P h := by
                    rw [sum_mul]
                    exact sum_le_sum hh
                _ ≤ ∑ h ∈ histories x d Y d₀ u v r B' N, 2 ^ (K * N) * P h :=
                    sum_le_sum_of_subset_of_nonneg
                      ((filter_subset _ _).trans (filter_subset _ _))
                      fun h _ _ => mul_nonneg (by positivity) (hP0 h)
                _ = 2 ^ (K * N) * ∑ h ∈ histories x d Y d₀ u v r B' N, P h * 1 := by
                    rw [mul_sum]
                    simp
                _ ≤ 2 ^ (K * N) * (RG ^ (N + 1) * RE ^ N * v₀ ^ memSize s.2.2.1) :=
                    mul_le_mul_of_nonneg_left (hrow s) (by positivity)
                _ = C := by rw [hs, pow_zero, mul_one, hC]; ring
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ s)]
            calc chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ *
                  ‖∑ h ∈ H, chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
                  2 ^ (B + 1)
                = chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ *
                    (‖∑ h ∈ H, chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
                      2 ^ (B + 1)) := by ring
              _ ≤ chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ * C :=
                  mul_le_mul_of_nonneg_left hX (mul_nonneg (hμ s) (norm_nonneg _))
              _ = C * (chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖) := by
                  ring) s
    _ = _ :=
        (mul_sum _ _ _).symm
