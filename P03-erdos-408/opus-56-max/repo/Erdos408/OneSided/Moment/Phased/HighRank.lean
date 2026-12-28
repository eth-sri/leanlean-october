module

public import Erdos408.OneSided.Moment.Edge.DirtyComp
public import Erdos408.OneSided.Moment.Phased.Ghost
public import Erdos408.OneSided.Bands
public import Erdos408.OneSided.Moment.Phased.EdgeAtoms
public import Erdos408.OneSided.Moment.Phased.GhostAtoms

/-!
# The high-rank absolute bound

M10 at high rank (`exists_realized_history_le` in `Moment/Phased.lean`, PD `mem:atom`,
`mem:rank-absolute`). For a block system `𝒞` of rank `r`,
`∑_s μ(s) |𝐛(s)| ∑_h |w(s, h)| |𝐛(end)| ∏_C [C realized] ≤ L^{C₁(N+1)} (C₁ exp(-L^{α₋}))^r`.

Instead of conditioning chronologically on the pivot values, sum over them. A realized block
`C` has one common band prime `p_C`, so
`∏_C [C realized] ≤ ∑_{(p_C)} ∏_C ∏_{a ∈ C} [β_a = p_C]`, and for fixed values every address
of every block carries a prescription (`blockPres`).

* `sum_chainInit_pres_le`: the initial slots carry the measure `∏ ν(act)`, so a prescribed
  slot costs an atom and a free slot at most `∑_{p ∈ 𝒫_i} ν(p) ≤ 4`. The initial vector needs
  `z = e₁` and the empty memory.
* `sum_history_pres_le`: for a fixed prescription `π`, the row iteration of
  `Moment/Phased/Rows.lean` with the prescribed ghost and edge rows bounds the absolute history
  sum by `4^{KM} R_G^{N+1} R_E^N ∏_a atomCost(π_a)`. The final return is dropped:
  `|𝐛(end)| ≤ 1 ≤ v₀^{size}`.
* `sum_history_realized_le`: summing over the pivot values, a block of size `n` costs
  `∑_p (c ν(p))^n ≤ (c² (4K + 1) Δ)^{n - 1}` with `Δ = sup ν`.
* `exists_realized_history_le_aux`: the constants. Band primes exceed `exp(L^{α₋})`, so
  `Δ ≤ 4 exp(-L^{α₋})`; with `B ≤ L³` the edge rows are `L^{O(1)}`, the ghost rows `O(1)`, and
  the initial slots `4^{K(M+1)}` with `M ≤ N`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Filter Finset

variable {K : ℕ}

section

variable {q x : ℝ} {d : Data K}

/-! ### Band facts -/

/-- With band masses at least `1/2`, a prime of a band has `V(p) ≥ 1/2`. -/
private theorem half_le_primeMass (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) {i }
    {p } (hpi : p ∈ band x (d.a i)) : 1 / 2 ≤ primeMass x d p :=
  calc _ ≤ _ := hV i
    _ = _ := (ite_eq_left hpi).symm
    _ ≤ _ :=
        single_le_sum (f := fun i => if p ∈ band x (d.a i) then harmonicMass (band x (d.a i))
          else 0) (fun j _ => by grind)
          (mem_univ i)

/-- At a band prime, `ν(p) ≤ 4/p` and `V(p) ν(p) ≤ 2/p`. -/
private theorem primeWeight_le {N } (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) {p } (hp : p ∈ bandPrimes x d) :
    primeWeight q x d N p ≤ 4 * (1 / p) ∧
      primeMass x d p * primeWeight q x d N p ≤ 2 * (1 / p) := by
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hV₁ := half_le_primeMass hV hpi
  have hb₁ := hb p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (TypeII.band_prime hpi).pos
  unfold primeWeight
  constructor
  · calc 1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p)
        ≤ 1 / (1 / 2 * p * (1 / 2)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (mul_le_mul hV₁ (by linarith) hp0.le (by linarith)) hb₁ (by norm_num)
              (mul_nonneg (by linarith) (by linarith)))
      _ = 4 * (1 / p) := by field_simp; norm_num
  · have hV0 : primeMass x d p ≠ 0 := by linarith
    have hb0 : baseline q N p ≠ 0 := by linarith
    calc _
        = 1 / ((p + 1) * baseline q N p) := by field_simp
      _ ≤ 1 / (p * (1 / 2)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (by linarith) hb₁ (by norm_num) (by linarith))
      _ = 2 * (1 / p) := by field_simp

/-- The hitting particles have one line per band prime, so a sum over them of a nonnegative
function of the prime is at most the sum over the band primes. -/
private theorem sum_hits_le_sum_bandPrimes (z) {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ xp with HitsAt x d z xp, f xp.1.1 ≤ ∑ p ∈ bandPrimes x d, f p := by
  rw [← sum_image (f := f) (g := fun xp : Particle x d => xp.1.1)]
  · exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.2 fun xp _ => fst_mem_bandPrimes xp) fun p _ _ => hf p
  · intro xp hxp yp hyp h
    exact hitsAt_eq_of_prime (mem_filter.1 (mem_coe.1 hxp)).2 (mem_filter.1 (mem_coe.1 hyp)).2 h

/-- `ρ⁴ = √q`. -/
theorem pendingWeight_pow_four (hq : 0 < q) : pendingWeight q ^ 4 = Real.sqrt q := by
  unfold pendingWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, Real.sqrt_eq_rpow]
  norm_num

/-- The births of a history are band primes. -/
private theorem births_mem_bandPrimes {Y d₀ u v r } {B N } (s)
    {hh : History x d Y d₀ u v r N} (hhh : hh ∈ histories x d Y d₀ u v r B N)
    (a : BirthAddr (K := K) x B N) {p } (hp : births s hh a = some p) : p ∈ bandPrimes x d := by
  simp only [histories, mem_product, Fintype.mem_piFinset] at hhh
  rcases a with ⟨i, k⟩ | ⟨j, i⟩ | ⟨j, k⟩
  · simp only [births, Option.some.injEq] at hp
    subst hp
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_band_of_mem_lists s.2.1.2 i k⟩
  · simp only [births] at hp
    split_ifs at hp
    simp only [Option.some.injEq] at hp
    subst hp
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_band_of_mem_edgeChoices (hhh.2 j) i⟩
  · have hmem := List.mem_of_getElem? hp
    rw [batchPrimes, Multiset.mem_sort, Multiset.mem_sum] at hmem
    obtain ⟨xp, -, hxp⟩ := hmem
    rw [Multiset.eq_of_mem_replicate hxp]
    exact fst_mem_bandPrimes xp

end

section

variable {q A₀ x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B N : ℕ}

/-! ### A fixed prescription -/

/-- **A fixed prescription** (PD `mem:rank-absolute`): if the prescribed ghost rows are at most
`R_G ∏ atomCost` and the prescribed edge rows at most `R_E ∏ atomCost`, against the weight
`v₀^{size}`, then the absolute history sum against `∏_a [β_a = π_a]` is at most
`4^{K(M+1)} R_G^{N+1} R_E^N ∏_a atomCost(π_a)`. The final return is dropped. -/
theorem sum_history_pres_le (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4) {v₀ c₀ RG RE }
    (hv₀ : 1 ≤ v₀) (hc₀ : 1 ≤ c₀) (hRG : 0 ≤ RG) (hRE : 0 ≤ RE)
    (hG : ∀ (j : Fin (N + 1)) (πg : Fin B → Option ℕ) (t : ChainState x d Y d₀ u v r B),
      ∑ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
          (∏ k : Fin B, presInd (πg k) (batchPrimes x d c.2)[k.1]?) *
          v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
        RG * (∏ k, atomCost c₀ (primeWeight q x d N) (πg k)) * v₀ ^ memSize t.2.2.1)
    (hE : ∀ (πe : Fin K → Option ℕ) (t : ChainState x d Y d₀ u v r B),
      ∑ e ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t e‖ *
          (∏ i, presInd (πe i) (if (e.2.2.2.1 i).2 then none else some (e.2.2.2.1 i).1)) *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B t e).2.2.1 ≤
        RE * (∏ i, atomCost c₀ (primeWeight q x d N) (πe i)) * v₀ ^ memSize t.2.2.1)
    (π : BirthAddr (K := K) x B N → Option ℕ) :
    ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ * ∏ a, presInd (π a) (births s hh a) ≤
      4 ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N *
        ∏ a, atomCost c₀ (primeWeight q x d N) (π a) := by
  classical
  set ν := primeWeight q x d N with hνdef
  set G : Fin (N + 1) → ChainState x d Y d₀ u v r B → GhostChoice x d → ℝ := fun j t c =>
    ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
      ∏ k : Fin B, presInd (π (.inr (.inr (j, k)))) (batchPrimes x d c.2)[k.1]? with hGdef
  set E : Fin N → ChainState x d Y d₀ u v r B → EdgeChoice x d Y d₀ u v r → ℝ := fun j t e =>
    ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t e‖ *
      ∏ i, presInd (π (.inr (.inl (j, i))))
        (if (e.2.2.2.1 i).2 then none else some (e.2.2.2.1 i).1) with hEdef
  set ag : Fin (N + 1) → ℝ := fun j => RG * ∏ k, atomCost c₀ ν (π (.inr (.inr (j, k))))
    with hag
  set be : Fin N → ℝ := fun j => RE * ∏ i, atomCost c₀ ν (π (.inr (.inl (j, i)))) with hbe
  set ini : ChainState x d Y d₀ u v r B → ℝ := fun s =>
    ∏ a : Fin K × Fin (padCount x + 1), presInd (π (.inl a)) (some (s.2.1.1 a.1 a.2)) with hini
  have hμ : ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B N s := fun s =>
    mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  have hini0 : ∀ s, 0 ≤ ini s := fun s => prod_nonneg fun a _ => presInd_nonneg _ _
  have hagb : 0 ≤ (∏ j, ag j) * ∏ j, be j :=
    mul_nonneg (prod_nonneg fun j _ => mul_nonneg hRG (prod_nonneg fun k _ =>
      atomCost_nonneg (by linarith) hν _))
      (prod_nonneg fun j _ => mul_nonneg hRE (prod_nonneg fun k _ =>
        atomCost_nonneg (by linarith) hν _))
  -- the row iteration
  have hrow : ∀ s, ∑ hh ∈ histories x d Y d₀ u v r B N,
      (∏ j : Fin (N + 1), G j (chainVisit s hh j) (hh.1 j)) *
        (∏ j : Fin N, E j (chainGhostOut x d Y d₀ u v r B (chainVisit s hh j.castSucc)
          (hh.1 j.castSucc)) (hh.2 j)) *
        ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ ≤
      (∏ j, ag j) * (∏ j, be j) * v₀ ^ memSize s.2.2.1 :=
    sum_history_le_of_rows (h := fun t => v₀ ^ memSize t.2.2.1)
      (f := fun t => ‖chainInit x d Y d₀ u v r B t‖)
      (fun t => by
        refine le_trans ?_ (one_le_pow₀ hv₀)
        unfold chainInit
        split_ifs <;> simp) N G E ag be
      (fun j t c => mul_nonneg (norm_nonneg _) (prod_nonneg fun k _ => presInd_nonneg _ _))
      (fun j t e => mul_nonneg (norm_nonneg _) (prod_nonneg fun k _ => presInd_nonneg _ _))
      (fun j => mul_nonneg hRG (prod_nonneg fun k _ => atomCost_nonneg (by linarith) hν _))
      (fun j => mul_nonneg hRE (prod_nonneg fun k _ => atomCost_nonneg (by linarith) hν _))
      (fun j t => hG j _ t) (fun j t => hE _ t)
  -- the prescriptions split by operation
  have hfac : ∀ s hh, ‖chainWeight q A₀ s hh‖ * ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ *
      ∏ a, presInd (π a) (births s hh a) =
      ini s * ((∏ j : Fin (N + 1), G j (chainVisit s hh j) (hh.1 j)) *
        (∏ j : Fin N, E j (chainGhostOut x d Y d₀ u v r B (chainVisit s hh j.castSucc)
          (hh.1 j.castSucc)) (hh.2 j)) *
        ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖) := by
    intro s hh
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [births, Fintype.prod_prod_type, chainWeight, norm_mul, norm_prod, hGdef, hEdef,
      hini, prod_mul_distrib]
    ring
  -- the initial vector needs the empty memory
  have hstart : ∀ s, ‖chainInit x d Y d₀ u v r B s‖ * v₀ ^ memSize s.2.2.1 =
      ‖chainInit x d Y d₀ u v r B s‖ := by
    intro s
    unfold chainInit
    split_ifs with h
    · rw [h.2, pow_zero, mul_one]
    simp
  calc ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ * ∏ a, presInd (π a) (births s hh a)
      = _ := by
        refine sum_congr rfl fun s _ => ?_
        rw [sum_congr rfl fun hh _ => hfac s hh, ← mul_sum]
    _ ≤ ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
          (ini s * ((∏ j, ag j) * (∏ j, be j) * v₀ ^ memSize s.2.2.1)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hrow s) (hini0 s))
          (mul_nonneg (hμ s) (norm_nonneg _))
    _ = (∏ j, ag j) * (∏ j, be j) * ∑ s, chainMeasure q x d Y d₀ u v r B N s *
          ‖chainInit x d Y d₀ u v r B s‖ * ini s := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        calc chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
              (ini s * ((∏ j, ag j) * (∏ j, be j) * v₀ ^ memSize s.2.2.1))
            = (∏ j, ag j) * (∏ j, be j) * (chainMeasure q x d Y d₀ u v r B N s *
              (‖chainInit x d Y d₀ u v r B s‖ * v₀ ^ memSize s.2.2.1) * ini s) := by ring
          _ = _ := by rw [hstart s]
    _ ≤ (∏ j, ag j) * (∏ j, be j) *
          (4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν (π (.inl a))) :=
        mul_le_mul_of_nonneg_left (by
            classical
            set ν := primeWeight q x d N with hνdef
            set g : Lists K (padCount x) → ℝ := fun l =>
              ∏ i, ∏ h, ν (l i h) * presInd ((fun a => π (Sum.inl a)) (i, h)) (some (l i h))
              with hg
            set k : MemState (Particle x d) B → ℝ := fun S => if memSize S.1 = 0 then 1 else 0 with hk
            set f : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → ℝ :=
              fun z => if z.1 = (1, 0) then 1 else 0 with hf
            have hg0 : ∀ l, 0 ≤ g l := fun l =>
              prod_nonneg fun i _ => prod_nonneg fun h _ => mul_nonneg (hν _) (presInd_nonneg _ _)
            -- the summand factors over the position, the lists and the memory
            have hterm : ∀ s : ChainState x d Y d₀ u v r B, chainMeasure q x d Y d₀ u v r B N s *
                ‖chainInit x d Y d₀ u v r B s‖ * ∏ a, presInd ((fun a => π (Sum.inl a)) a) (some (s.2.1.1 a.1 a.2)) =
                f s.1 * (g s.2.1.1 * k s.2.2) := by
              intro s
              have hw : memSize s.2.2.1 = 0 →
                  memWeight (fun xp : Particle x d => ν xp.1.1) s.2.2.1 = 1 := by
                intro h0
                have : ∀ xp, s.2.2.1 xp = 0 := fun xp => by have := le_memSize s.2.2.1 xp; omega
                simp [memWeight, this]
              have hsplit : chainMeasure q x d Y d₀ u v r B N s *
                  ∏ a, presInd ((fun a => π (Sum.inl a)) a) (some (s.2.1.1 a.1 a.2)) =
                  g s.2.1.1 * memWeight (fun xp : Particle x d => ν xp.1.1) s.2.2.1 := by
                simp only [chainMeasure, hg, Fintype.prod_prod_type, prod_mul_distrib]
                ring
              unfold chainInit
              by_cases h₁ : s.1.1 = (1, 0) <;> by_cases h₂ : memSize s.2.2.1 = 0
              · rw [ite_eq_left ⟨h₁, h₂⟩, norm_one, mul_one, hsplit, hw h₂]
                simp only [hf, hk, h₁, h₂, ↓reduceIte]
                ring
              all_goals
                rw [ite_eq_right (by tauto), norm_zero, mul_zero, zero_mul]
                simp only [hf, hk, h₁, h₂, ↓reduceIte]
                ring
            -- the three factors
            have hslot : ∀ πa : Option ℕ, ∀ i, ∑ p ∈ band x (d.a i), ν p * presInd πa (some p) ≤
                4 * atomCost c₀ ν πa := by
              intro πa i
              cases πa with
              | none =>
                simp only [presInd_none, mul_one, atomCost, Option.elim]
                grind
              | some p₀ =>
                simp only [presInd_some, Option.some.injEq, mul_ite, mul_one, mul_zero, sum_ite_eq',
                  atomCost, Option.elim]
                calc (if p₀ ∈ band x (d.a i) then ν p₀ else 0) ≤ ν p₀ := by
                      grind
                  _ ≤ _ := le_mul_of_one_le_left (hν p₀) (by linarith)
                  _ = _ := mul_assoc _ _ _
            have hgl : ∑ l : ↥(lists x d (padCount x)), g l.1 ≤
                4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν ((fun a => π (Sum.inl a)) a) := by
              rw [sum_coe_sort (lists x d (padCount x)) g]
              calc ∑ l ∈ lists x d (padCount x), g l
                  ≤ ∑ l ∈ Fintype.piFinset (fun i => Fintype.piFinset fun _ =>
                      band x (d.a i)), g l :=
                    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ => hg0 l
                _ = ∏ i, ∏ h : Fin (padCount x + 1),
                      ∑ p ∈ band x (d.a i), ν p * presInd ((fun a => π (Sum.inl a)) (i, h)) (some p) := by
                    simp only [hg, prod_univ_sum]
                _ ≤ ∏ i, ∏ h : Fin (padCount x + 1), 4 * atomCost c₀ ν ((fun a => π (Sum.inl a)) (i, h)) :=
                    prod_le_prod₀ (fun i _ => prod_nonneg fun h _ => sum_nonneg fun p _ =>
                      mul_nonneg (hν _) (presInd_nonneg _ _))
                      fun i _ => prod_le_prod₀ (fun h _ => sum_nonneg fun p _ =>
                        mul_nonneg (hν _) (presInd_nonneg _ _)) fun h _ => hslot _ i
                _ = 4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν ((fun a => π (Sum.inl a)) a) := by
                    rw [Fintype.prod_prod_type]
                    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
                    ring
            calc _ = ∑ s : ChainState x d Y d₀ u v r B, f s.1 * (g s.2.1.1 * k s.2.2) :=
                  sum_congr rfl fun s _ => hterm s
              _ = (∑ z, f z) * ((∑ l : ↥(lists x d (padCount x)), g l.1) * ∑ S, k S) := by
                  rw [Fintype.sum_prod_type]
                  simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
              _ ≤ 1 * ((4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν ((fun a => π (Sum.inl a)) a)) * 1) := by
                  have hf0 : 0 ≤ ∑ z, f z := sum_nonneg fun z _ => by positivity
                  have hk0 : 0 ≤ ∑ S, k S := sum_nonneg fun S _ => by simp only [hk]; split_ifs <;> norm_num
                  have hg' : 0 ≤ ∑ l : ↥(lists x d (padCount x)), g l.1 := sum_nonneg fun l _ => hg0 _
                  have hX : 0 ≤ 4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν ((fun a => π (Sum.inl a)) a) :=
                    by linarith
                  exact mul_le_mul (by
                      rw [hf, sum_boole]
                      exact_mod_cast show (univ.filter fun z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) => z.1 = (1, 0)).card ≤ 1 from card_le_one.2 fun a ha b hb =>
                            Subtype.ext (((mem_filter.1 ha).2).trans ((mem_filter.1 hb).2).symm)) (mul_le_mul hgl (by
                      rw [hk, sum_boole]
                      exact_mod_cast card_le_one.2 fun a ha b hb => Subtype.ext (funext fun xp => by
                        have h₁ := (mem_filter.1 ha).2
                        have h₂ := (mem_filter.1 hb).2
                        have := le_memSize a.1 xp
                        have := le_memSize b.1 xp
                        omega)) hk0 hX) (mul_nonneg hg' hk0) zero_le_one
              _ = 4 ^ (K * (padCount x + 1)) * ∏ a, atomCost c₀ ν ((fun a => π (Sum.inl a)) a) := by ring) hagb
    _ = 4 ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N * ∏ a, atomCost c₀ ν (π a) := by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp only [hag, hbe, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          Fintype.prod_prod_type]
        ring

end

section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Block systems -/

open scoped Classical in
/-- The prescription of a block system with values `p`: every address of a block `C` is
prescribed to `p_C`, and the other addresses are free. -/
def blockPres (𝒞 : Finset (Finset α)) (p : ↥𝒞 → ℕ) (a)  :=
  if h : ∃ C, a ∈ C.1 then some (p h.choose) else none

/-- For disjoint blocks, a product over the addresses of a function that is one on free
addresses is the product over the blocks of its values at the block primes. -/
theorem prod_blockPres {𝒞 : Finset (Finset α)}
    (h𝒞 : (𝒞 : Set (Finset α)).PairwiseDisjoint id) (p) (Φ : α → Option ℕ → ℝ)
    (hΦ : ∀ a, Φ a none = 1) :
    ∏ a, Φ a (blockPres 𝒞 p a) = ∏ C : ↥𝒞, ∏ a ∈ C.1, Φ a (some (p C)) := by
  classical
  have hval : ∀ C : ↥𝒞, ∀ a ∈ C.1, blockPres 𝒞 p a = some (p C) := by
    intro C a ha
    have h : ∃ C : ↥𝒞, a ∈ C.1 := by grind
    rw [blockPres, dite_eq_left h]
    by_contra hne
    exact disjoint_left.1 (h𝒞 h.choose.2 C.2 fun e => (show h.choose ≠ C by grind) (Subtype.ext e)) h.choose_spec ha
  rw [← prod_subset (subset_univ _) (by
      intro a _ ha
      rw [blockPres, dite_eq_right (fun ⟨C, hC⟩ => ha (mem_biUnion.2 ⟨C, mem_univ _, hC⟩)), hΦ]), prod_biUnion (show ((univ : Finset ↥𝒞) : Set ↥𝒞).PairwiseDisjoint fun C : ↥𝒞 => C.1 from fun C _ C' _ hne => h𝒞 C.2 C'.2 fun h => hne (Subtype.ext h))]
  exact prod_congr rfl fun C _ => prod_congr rfl fun a ha => by grind

/-- A block of size `n ≥ 2` with a summed common prime costs
`∑_p (c ν(p))^n ≤ (c² (S + 1) Δ)^{n - 1}`, for `ν ≤ Δ` and `∑ ν ≤ S`. -/
theorem sum_pow_atom_le {ν : ℕ → ℝ} {P } {c Δ S } (hc : 1 ≤ c)
    (hν : ∀ p, 0 ≤ ν p) (hΔ : ∀ p ∈ P, ν p ≤ Δ) (hΔ0 : 0 ≤ Δ) (hS : ∑ p ∈ P, ν p ≤ S)
    (hS0 : 0 ≤ S) {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ P, (c * ν p) ^ n ≤ (c ^ 2 * (S + 1) * Δ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc0 : 0 ≤ c := by linarith
  rw [show m + 2 - 1 = m + 1 by omega]
  calc _
      ≤ _ := by
        refine sum_le_sum fun p hp => ?_
        rw [show (c * ν p) ^ (m + 2) = c ^ (m + 2) * ν p ^ (m + 1) * ν p by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hν p) (hΔ p hp) _) (pow_nonneg hc0 _)) (hν p)
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ _ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (show c ^ (m + 2) ≤ (c ^ 2) ^ (m + 1) by
            rw [← pow_mul]
            exact pow_le_pow_right₀ hc (by omega)) (pow_nonneg hΔ0 _)) (show S ≤ (S + 1) ^ (m + 1) from (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith) (by omega))) hS0
          (mul_nonneg (pow_nonneg (pow_nonneg hc0 _) _) (pow_nonneg hΔ0 _))
    _ = (c ^ 2 * (S + 1) * Δ) ^ (m + 1) := by rw [mul_pow, mul_pow]; ring

end

section

variable {q A₀ x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B N : ℕ}

/-! ### The realized blocks -/

open scoped Classical in
/-- **The high-rank absolute bound at fixed rows** (PD `mem:rank-absolute`): under the
prescribed row bounds of `sum_history_pres_le`, the absolute history sum constrained by a
block system of rank `r` is at most `4^{K(M+1)} R_G^{N+1} R_E^N (c² (4K + 1) Δ)^r`, where
`Δ ≥ ν` on the band primes and `∑ ν ≤ 4K`. The common prime of each block is summed over. -/
theorem sum_history_realized_le (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4)
    (hνS : ∑ p ∈ bandPrimes x d, primeWeight q x d N p ≤ 4 * K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ p ∈ bandPrimes x d, primeWeight q x d N p ≤ Δ) {v₀ c₀ RG RE : ℝ}
    (hv₀ : 1 ≤ v₀) (hc₀ : 1 ≤ c₀) (hRG : 0 ≤ RG) (hRE : 0 ≤ RE)
    (hG : ∀ (j : Fin (N + 1)) (πg : Fin B → Option ℕ) (t : ChainState x d Y d₀ u v r B),
      ∑ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
          (∏ k : Fin B, presInd (πg k) (batchPrimes x d c.2)[k.1]?) *
          v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
        RG * (∏ k, atomCost c₀ (primeWeight q x d N) (πg k)) * v₀ ^ memSize t.2.2.1)
    (hE : ∀ (πe : Fin K → Option ℕ) (t : ChainState x d Y d₀ u v r B),
      ∑ e ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t e‖ *
          (∏ i, presInd (πe i) (if (e.2.2.2.1 i).2 then none else some (e.2.2.2.1 i).1)) *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B t e).2.2.1 ≤
        RE * (∏ i, atomCost c₀ (primeWeight q x d N) (πe i)) * v₀ ^ memSize t.2.2.1)
    {𝒞 : Finset (Finset (BirthAddr (K := K) x B N))}
    (h𝒞 : 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N)) :
    ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ *
          ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ *
            ∏ C ∈ 𝒞, (if BlockRealized (births s hh) C then 1 else 0) ≤
      4 ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N *
        (c₀ ^ 2 * (4 * K + 1) * Δ) ^ blockRank 𝒞 := by
  set ν := primeWeight q x d N with hνdef
  have h𝒞' := h𝒞
  simp only [blockSystems, mem_filter, mem_univ, true_and] at h𝒞'
  obtain ⟨hdisj, h2⟩ := h𝒞'
  set Ps := Fintype.piFinset fun _ : ↥𝒞 => bandPrimes x d with hPs
  set T := 4 ^ (K * (padCount x + 1)) * RG ^ (N + 1) * RE ^ N with hT
  have hμ : ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B N s := fun s =>
    mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  -- the realized blocks against the summed block primes
  calc _
      ≤ _ :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (sum_le_sum fun hh hhh =>
          mul_le_mul_of_nonneg_left ((show ∀ s, ∀ hh ∈ histories x d Y d₀ u v r B N, ∏ C ∈ 𝒞, (if BlockRealized (births s hh) C then (1 : ℝ) else 0) ≤ ∑ p ∈ Ps, ∏ a, presInd (blockPres 𝒞 p a) (births s hh a) by
              intro s hh hhh
              rw [← prod_coe_sort 𝒞 fun C => if BlockRealized (births s hh) C then (1 : ℝ) else 0]
              calc ∏ C : ↥𝒞, (if BlockRealized (births s hh) C.1 then (1 : ℝ) else 0)
                  ≤ ∏ C : ↥𝒞, ∑ p ∈ bandPrimes x d, ∏ a ∈ C.1, presInd (some p) (births s hh a) :=
                    prod_le_prod₀ (fun C _ => by positivity) fun C _ =>
                      by
                          have h0 : ∀ p, 0 ≤ ∏ a ∈ (↑C), presInd (some p) ((Erdos408.OneSided.births s hh) a) := fun p =>
                            prod_nonneg fun a _ => presInd_nonneg _ _
                          split_ifs with h
                          · obtain ⟨p, hp⟩ := h
                            obtain ⟨a₀, ha₀⟩ := (card_pos.1 (lt_of_lt_of_le two_pos (h2 C.1 C.2)))
                            calc _ = _ :=
                                  (prod_eq_one fun a ha => by rw [presInd_some, hp a ha, ite_eq_left rfl]).symm
                              _ ≤ _ := single_le_sum (fun p _ => h0 p) ((fun a p hp => births_mem_bandPrimes s hhh a hp) a₀ p (hp a₀ ha₀))
                          · exact sum_nonneg fun p _ => h0 p
                _ = ∑ p ∈ Ps, ∏ C : ↥𝒞, ∏ a ∈ C.1, presInd (some (p C)) (births s hh a) :=
                    prod_univ_sum _ _
                _ = ∑ p ∈ Ps, ∏ a, presInd (blockPres 𝒞 p a) (births s hh a) :=
                    sum_congr rfl fun p _ =>
                      (prod_blockPres hdisj p (fun a o => presInd o (births s hh a))
                        fun a => presInd_none _).symm) s hh hhh)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (mul_nonneg (hμ s) (norm_nonneg _))
    _ = _ := by
        simp only [mul_sum]
        exact (sum_congr rfl fun s _ => sum_comm).trans sum_comm
    _ ≤ _ := sum_le_sum fun p _ => (show ∀ p : ↥𝒞 → ℕ, ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ * ∑ hh ∈ histories x d Y d₀ u v r B N, ‖chainWeight q A₀ s hh‖ * ‖chainInit x d Y d₀ u v r B (chainEnd s hh)‖ * ∏ a, presInd (blockPres 𝒞 p a) (births s hh a) ≤ T * ∏ C : ↥𝒞, (c₀ * ν (p C)) ^ (C.1.card) by
        intro p
        refine (sum_history_pres_le hν hνi hv₀ hc₀ hRG hRE hG hE _).trans
          (le_of_eq ?_)
        rw [prod_blockPres hdisj p (fun _ o => atomCost c₀ ν o) fun _ => rfl]
        simp only [atomCost, Option.elim, prod_const, hT]) p
    _ = T * ∏ C : ↥𝒞, ∑ p ∈ bandPrimes x d, (c₀ * ν p) ^ (C.1.card) := by
        rw [← mul_sum, prod_univ_sum]
    _ ≤ T * ∏ C : ↥𝒞, (c₀ ^ 2 * (4 * K + 1) * Δ) ^ (C.1.card - 1) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun C _ => sum_nonneg fun p _ =>
          pow_nonneg (mul_nonneg (by linarith) (hν _)) _) fun C _ => ?_)
          (by positivity)
        exact sum_pow_atom_le hc₀ hν hΔ hΔ0 hνS (by positivity) (h2 C.1 C.2)
    _ = T * (c₀ ^ 2 * (4 * K + 1) * Δ) ^ blockRank 𝒞 := by
        rw [prod_pow_eq_pow_sum, blockRank, sum_coe_sort 𝒞 fun C => C.card - 1]

end

/-! ### The constants -/

open scoped Classical in
/-- **M10, high rank** (PD `mem:rank-absolute`): for `B ≤ L³` and `N = 2R`, the absolute history
sum constrained by a block system of rank `r` is at most `L^{C₁(N+1)} (C₁ exp(-L^{α₋}))^r`.
Here `v₀ = (K + 1)/(ρ (1 - ρ²))` is the Schur weight of the ghost bound, the ghost atoms cost
`v₀ K ν/ρ`, and the edge rows are at most `(2 v₀)^K (2B + 4)^K 16 (1 + 52 L^{3A₀})`. -/
theorem exists_realized_history_le_aux {q C CX alo ahi g A₀ : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (halo : 1 / 10 < alo) :
    ∃ C₁ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N),
        ∑ s, chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s *
            ‖chainInit x d (2 ^ j) (2 ^ k) u v r B s‖ *
          ∑ h ∈ histories x d (2 ^ j) (2 ^ k) u v r B N,
            ‖chainWeight q A₀ s h‖ * ‖chainInit x d (2 ^ j) (2 ^ k) u v r B (chainEnd s h)‖ *
              ∏ C ∈ 𝒞, (if BlockRealized (births s h) C then 1 else 0) ≤
          Real.log x ^ (C₁ * (N + 1)) *
            (C₁ * Real.exp (-Real.log x ^ alo)) ^ blockRank 𝒞 := by
  set ρ := pendingWeight q with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hq.le hq₁ (by norm_num)
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  set w := 1 - ρ ^ 2 with hw
  have hw0 : 0 < w := by linarith
  have hw1 : w ≤ 1 := by nlinarith
  set v₀ := ((K : ℝ) + 1) / (ρ * w) with hv
  have hv₀ : 0 < v₀ := by positivity
  have hv₁ : 1 ≤ v₀ := by
    rw [hv, le_div_iff₀ (by positivity)]
    nlinarith
  -- `M/ρ/v₀ ≤ w` for `M ≤ K + 1`
  have hdiv : ∀ M : ℝ, 0 ≤ M → M ≤ K + 1 → M / ρ / v₀ ≤ w := by
    intro M hM0 hM
    rw [div_div, show ρ * v₀ = ((K : ℝ) + 1) / w by grind, div_div_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  set cG := v₀ * K / ρ with hcG
  have hcG0 : 0 ≤ cG := by positivity
  set c₀ := 1 + cG with hc₀def
  have hc₀ : 1 ≤ c₀ := by linarith
  set RG := Real.exp (v₀ * (2 * K / ρ)) with hRG
  set A₁ := (2 * v₀) ^ K * 6 ^ K * 848 with hA₁
  set e := 3 * (K : ℝ) + 3 * |A₀| + 1 with he
  have he0 : 0 ≤ e := by positivity
  refine ⟨max (e + 2) (4 * c₀ ^ 2 * (4 * K + 1)), ?_⟩
  filter_upwards [eventually_harmonicMass_band halo.le, Erdos408.OneSided.eventually_two_mul_add_one_le' halo,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (max 1 (4 ^ K)) (max RG A₁)),
    eventually_gt_atTop 0]
    with x hV hbig hL hx0 d hd j k u v r _ _ _ _ _ _ B N hB hN 𝒞 h𝒞
  set C₁ := max (e + 2) (4 * c₀ ^ 2 * (4 * K + 1)) with hC₁
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by grind
  have hL0 : 0 < L := by linarith
  -- the band facts
  have hV₀ := fun i => (hV _ (hd.window i).1).1
  have hV₁ := fun i => (hV _ (hd.window i).1).2
  have hb := fun p hp =>
    half_le_baseline hq hq₁ (hN ▸ hbig d hd p hp)
  have hν := primeWeight_nonneg hb
  have hνi := fun i =>
    calc _
        ≤ _ :=
          sum_le_sum fun p hp => (primeWeight_le hV₀ hb (mem_biUnion.2 ⟨i, mem_univ i, hp⟩)).1
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hV₁ i) (by norm_num)
      _ = 4 := mul_one 4
  have hVp : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p := fun i p hp =>
    half_le_primeMass hV₀ hp
  have hνS : ∑ p ∈ bandPrimes x d, primeWeight q x d N p ≤ 4 * K :=
    calc _
        ≤ _ :=
          sum_le_sum fun p hp => (primeWeight_le hV₀ hb hp).1
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ 4 * K := mul_le_mul_of_nonneg_left (sum_one_div_bandPrimes_le hV₁) (by norm_num)
  -- the atom: band primes exceed `exp(L^{α₋})`
  set Δ := 4 * Real.exp (-L ^ alo) with hΔdef
  set RE := v₀ ^ K * 2 ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))) with hRE
  have hRE0 : 0 ≤ RE := by positivity
  have hU : 0 < 2 ^ k * 2 ^ j * d.Hm := by
    have h₁ := hd.Hm_ge
    have h₂ : 0 < x ^ d.γ := Real.rpow_pos_of_pos hx0 _
    have : 0 < d.Hm := by linarith
    positivity
  refine (sum_history_realized_le hν hνi hνS (by positivity) (show ∀ p ∈ bandPrimes x d, primeWeight q x d N p ≤ Δ by
      intro p hp
      obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
      have hp1 : Real.exp (L ^ alo) ≤ p :=
        (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL1 (hd.window i).1)).trans
          (exp_le_of_mem_band hpi)
      calc primeWeight q x d N p ≤ 4 * (1 / p) := (primeWeight_le hV₀ hb hp).1
        _ ≤ 4 * (1 / Real.exp (L ^ alo)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.exp_pos _) hp1)
              (by norm_num)
        _ = Δ := by rw [hΔdef, Real.exp_neg, one_div]) hv₁ hc₀ (Real.exp_pos _).le
    hRE0 (by
        intro jj πg t
        obtain ⟨hη0, hη1⟩ := Erdos408.OneSided.dampDefect_mem_Icc' hq hq₁ N jj
        have hsurv0 : 0 ≤ (1 - dampDefect q N jj) / ρ ^ 2 := by positivity
        have hsurv1 : (1 - dampDefect q N jj) / ρ ^ 2 ≤ ρ ^ 2 := by
          have hqs : q ≤ Real.sqrt q := by
            have h₁ := Real.mul_self_sqrt hq.le
            have h₂ : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
            calc q = Real.sqrt q * Real.sqrt q := h₁.symm
              _ ≤ Real.sqrt q * 1 := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg q)
              _ = Real.sqrt q := mul_one _
          have hqj : 1 - dampDefect q N jj ≤ ρ ^ 4 := by
            rw [hρ, pendingWeight_pow_four hq]
            unfold dampDefect
            split_ifs <;> linarith
          rw [div_le_iff₀ (by positivity)]
          calc 1 - dampDefect q N jj ≤ ρ ^ 4 := hqj
            _ = ρ ^ 2 * ρ ^ 2 := by ring
        have hdel : |-dampDefect q N jj / ρ| ≤ 1 / ρ := by
          rw [abs_div, abs_neg, abs_of_nonneg hη0, abs_of_pos hρ0]
          exact div_le_div_of_nonneg_right hη1 hρ0.le
        have hdelj : (1 - dampDefect q N jj) / ρ ^ 2 + |-dampDefect q N jj / ρ| / v₀ ≤ 1 :=
          calc (1 - dampDefect q N jj) / ρ ^ 2 + |-dampDefect q N jj / ρ| / v₀
              ≤ ρ ^ 2 + 1 / ρ / v₀ := add_le_add hsurv1 (div_le_div_of_nonneg_right hdel hv₀.le)
            _ ≤ ρ ^ 2 + w := add_le_add le_rfl (hdiv 1 zero_le_one (by linarith))
            _ = 1 := by ring
        have hcre : ∀ p, |-dampDefect q N jj * primeMass x d p / ρ| =
            dampDefect q N jj / ρ * primeMass x d p := by
          intro p
          rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hη0, abs_of_nonneg (primeMass_nonneg p),
            abs_of_pos hρ0]
          ring
        have hη : dampDefect q N jj / ρ ≤ 1 / ρ := div_le_div_of_nonneg_right hη1 hρ0.le
        have hcGj : ∀ xp : Particle x d, |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| *
            primeWeight q x d N xp.1.1 * v₀ ≤ cG * primeWeight q x d N xp.1.1 := by
          intro xp
          have hcreK : |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| ≤ K / ρ := by
            rw [hcre]
            calc dampDefect q N jj / ρ * primeMass x d xp.1.1 ≤ 1 / ρ * K :=
                  mul_le_mul hη (primeMass_le hV₁ _) (primeMass_nonneg _) (by positivity)
              _ = K / ρ := by ring
          calc |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1 * v₀
              ≤ K / ρ * primeWeight q x d N xp.1.1 * v₀ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcreK (hν _)) hv₀.le
            _ = cG * primeWeight q x d N xp.1.1 := by ring
        have hsum : Real.exp (v₀ * ∑ xp with HitsAt x d t.1.1 xp,
            |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1) ≤ RG := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hv₀.le)
          calc ∑ xp with HitsAt x d t.1.1 xp,
                |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1
              ≤ ∑ xp with HitsAt x d t.1.1 xp, 2 / ρ * (1 / (xp.1.1 : ℝ)) := by
                refine sum_le_sum fun xp _ => ?_
                have h := (primeWeight_le hV₀ hb (fst_mem_bandPrimes xp)).2
                rw [hcre]
                calc dampDefect q N jj / ρ * primeMass x d xp.1.1 * primeWeight q x d N xp.1.1
                    = dampDefect q N jj / ρ * (primeMass x d xp.1.1 * primeWeight q x d N xp.1.1) :=
                      mul_assoc _ _ _
                  _ ≤ 1 / ρ * (2 * (1 / (xp.1.1 : ℝ))) :=
                      mul_le_mul hη h (mul_nonneg (primeMass_nonneg _) (hν _)) (by positivity)
                  _ = 2 / ρ * (1 / (xp.1.1 : ℝ)) := by ring
            _ ≤ ∑ p ∈ bandPrimes x d, 2 / ρ * (1 / (p : ℝ)) :=
                sum_hits_le_sum_bandPrimes t.1.1 (f := fun p => 2 / ρ * (1 / (p : ℝ)))
                  fun p => by positivity
            _ = 2 / ρ * ∑ p ∈ bandPrimes x d, (1 : ℝ) / p := (mul_sum _ _ _).symm
            _ ≤ 2 / ρ * K := mul_le_mul_of_nonneg_left (sum_one_div_bandPrimes_le hV₁) (by positivity)
            _ = 2 * K / ρ := by ring
        refine (show ∑ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d (2 ^ j) (2 ^ k) u v r B N (↑jj) t c‖ * (∏ k : Fin B, presInd (πg k) (batchPrimes x d c.2)[k.1]?) * v₀ ^ memSize (chainGhostOut x d (2 ^ j) (2 ^ k) u v r B t c).2.2.1 ≤ (∏ k, atomCost cG (primeWeight q x d N) (πg k)) * (Real.exp (v₀ * ∑ xp with HitsAt x d t.1.1 xp, |-dampDefect q N (↑jj) * primeMass x d xp.1.1 / pendingWeight q| * primeWeight q x d N xp.1.1) * v₀ ^ memSize t.2.2.1) by
            classical
            set z := t.1.1 with hz
            set ν : ℕ → ℝ := primeWeight q x d N with hνdef
            set cre : Particle x d → ℝ :=
              fun xp => -dampDefect q N (↑jj) * primeMass x d xp.1.1 / pendingWeight q with hcre
            have hmet : ∀ c : GhostChoice x d, GhostValid (HitsAt x d z) B t.2.2.1 c →
                (∏ k : Fin B, presInd (πg k) (batchPrimes x d c.2)[k.1]?) ≠ 0 →
                ∀ p, (univ.filter fun k => πg k = some p).card ≤ (batchPrimes x d c.2).count p := by
              intro c _ hW p
              rw [← card_image_of_injective _ Fin.val_injective]
              refine card_le_count_of_getElem _ _ fun k hk => ?_
              obtain ⟨k', hk', rfl⟩ := mem_image.1 hk
              have hne := (prod_ne_zero_iff.1 hW) k' (mem_univ _)
              rw [(mem_filter.1 hk').2] at hne
              by_contra h
              exact hne (ite_eq_right (by simp [h]))
            by_cases hall : ∀ k p, πg k = some p → ∃ xp, HitsAt x d z xp ∧ xp.1.1 = p
            · -- the required multiplicities on the hitting particles
              set m : Particle x d → ℕ := fun xp =>
                if HitsAt x d z xp then (univ.filter fun k => πg k = some xp.1.1).card else 0
                with hm
              calc _ ≤ _ := sum_le_sum (by
                          intro c _
                          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hv₀.le _)
                          by_cases hc : GhostValid (HitsAt x d z) B t.2.2.1 c
                          · by_cases hW : (∏ k : Fin B, presInd (πg k) (batchPrimes x d c.2)[k.1]?) = 0
                            · rw [hW, mul_zero]
                              exact mul_nonneg (norm_nonneg _) (prod_nonneg fun xp _ => by positivity)
                            · -- every requirement holds, and the prescriptions are at most one
                              have hreq : ∀ xp, m xp ≤ c.2 xp := by
                                intro xp
                                simp only [hm]
                                split_ifs with hxp
                                · have h₁ := hmet c hc hW xp.1.1
                                  rcases count_batchPrimes_of_valid hc xp.1.1 with h₂ | ⟨yp, hyp, hp, h₂⟩
                                  · omega
                                  · have hxy := hitsAt_eq_of_prime hxp hyp hp.symm
                                    subst hxy
                                    omega
                                omega
                              rw [prod_eq_one fun xp _ => ite_eq_left (hreq xp), mul_one]
                              exact mul_le_of_le_one_right (norm_nonneg _)
                                (prod_le_one₀ (fun k _ => presInd_nonneg _ _) fun k _ => by
                                    unfold presInd
                                    grind)
                          · change ‖ghostCoef (HitsAt x d z) _ _ _ _ B t.2.2 c‖ * _ ≤ _
                            rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul])
                _ ≤ _ :=
                    ghost_row_req (fun xp => hν _) hsurv0 hv₀ hdelj m t.2.2
                _ ≤ _ := mul_le_mul_of_nonneg_right (by
                    have hk : ∀ k, atomCost cG ν (πg k) = ∏ xp : Particle x d,
                        if HitsAt x d z xp ∧ πg k = some xp.1.1 then cG * ν xp.1.1 else 1 := by
                      intro k
                      cases hπ : πg k with
                      | none => simp [atomCost]
                      | some p =>
                        obtain ⟨x₀, hx₀, rfl⟩ := hall k _ hπ
                        rw [prod_eq_single x₀]
                        · simp [atomCost, hx₀]
                        · intro xp _ hne
                          refine ite_eq_right fun h => absurd (hitsAt_eq_of_prime h.1 hx₀ ?_) hne
                          exact (Option.some_injective _ h.2).symm
                        simp
                    simp only [hk]
                    rw [Finset.prod_comm]
                    have he0 : ∀ xp : Particle x d, 0 ≤ |cre xp| * ν xp.1.1 * v₀ := fun xp =>
                      mul_nonneg (mul_nonneg (abs_nonneg _) (hν _)) hv₀.le
                    refine prod_le_prod₀ (fun xp _ => by
                      split_ifs
                      exacts [pow_nonneg (he0 xp) _, zero_le_one]) fun xp _ => ?_
                    by_cases hxp : HitsAt x d z xp
                    · simp only [hxp, true_and, ite_true, hm]
                      rw [prod_ite, prod_const, prod_const_one, mul_one]
                      exact pow_le_pow_left₀ (he0 xp) (hcGj xp) _
                    · simp [hxp])
                    (mul_nonneg (Real.exp_pos _).le (pow_nonneg hv₀.le _))
            · -- some prescribed prime has no hitting particle, so every valid choice misses it
              push Not at hall
              obtain ⟨k₀, p, hk₀, hp⟩ := hall
              refine le_trans (le_of_eq (sum_eq_zero fun c _ => ?_)) (mul_nonneg (prod_nonneg fun k _ => atomCost_nonneg hcG0 hν _)
                    (mul_nonneg (Real.exp_pos _).le (pow_nonneg hv₀.le _)))
              by_cases hc : GhostValid (HitsAt x d z) B t.2.2.1 c
              · by_cases hW : (∏ k : Fin B, presInd (πg k) (batchPrimes x d c.2)[k.1]?) = 0
                · rw [hW, mul_zero, zero_mul]
                · have h₁ := hmet c hc hW p
                  have h₀ : 1 ≤ (univ.filter fun k => πg k = some p).card :=
                    card_pos.2 ⟨k₀, mem_filter.2 ⟨mem_univ _, hk₀⟩⟩
                  rcases count_batchPrimes_of_valid hc p with h₂ | ⟨yp, hyp, hyp', -⟩
                  · omega
                  · exact absurd hyp' (hp yp hyp)
              · change ‖ghostCoef (HitsAt x d z) _ _ _ _ B t.2.2 c‖ * _ * _ = 0
                rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul]).trans ?_
        have hprod : ∏ kk, atomCost cG (primeWeight q x d N) (πg kk) ≤
            ∏ kk, atomCost c₀ (primeWeight q x d N) (πg kk) :=
          prod_le_prod₀ (fun kk _ => atomCost_nonneg hcG0 hν _)
            fun kk _ => by
                cases (πg kk) with
                | none => exact le_rfl
                | some p => exact mul_le_mul_of_nonneg_right (by linarith) (hν p)
        calc (∏ kk, atomCost cG (primeWeight q x d N) (πg kk)) *
              (Real.exp (v₀ * ∑ xp with HitsAt x d t.1.1 xp,
                |-dampDefect q N jj * primeMass x d xp.1.1 / ρ| * primeWeight q x d N xp.1.1) *
                v₀ ^ memSize t.2.2.1)
            ≤ (∏ kk, atomCost c₀ (primeWeight q x d N) (πg kk)) * (RG * v₀ ^ memSize t.2.2.1) :=
              mul_le_mul hprod (mul_le_mul_of_nonneg_right hsum (pow_nonneg hv₀.le _))
                (mul_nonneg (Real.exp_pos _).le (pow_nonneg hv₀.le _))
                (prod_nonneg fun kk _ => atomCost_nonneg (by linarith) hν _)
          _ = RG * (∏ kk, atomCost c₀ (primeWeight q x d N) (πg kk)) * v₀ ^ memSize t.2.2.1 := by
              ring) (fun πe t => sum_chainEdge_pres_le hq hq₁ (by positivity) (one_le_pow₀ (by norm_num)) hU hL0
          hν hνi hVp hv₁ hc₀ πe t) h𝒞).trans ?_
  -- the numerics: `M ≤ N`, `B ≤ L³`, and the constants below `L`
  have hMN : padCount x ≤ N := by
    have h₁ : (padCount x) ≤ L ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
    have h₂ : L ^ (1 / 100 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h₃ : L ^ (1 / 2 : ℝ) / 2 ≤ momentPower x := Nat.le_ceil _
    have : (padCount x : ℝ) ≤ N := by
      rw [hN]
      push_cast
      linarith
    exact_mod_cast this
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hA0 : 1 ≤ L ^ (3 * |A₀|) := Real.one_le_rpow hL1 (by positivity)
  have hA1 : L ^ (3 * A₀) ≤ L ^ (3 * |A₀|) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_abs_self A₀])
  have hREe : RE ≤ L ^ e :=
    calc RE = (2 * v₀) ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))) := by
          rw [hRE, mul_pow]
          ring
      _ ≤ _ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (show (2 * (B : ℝ) + 4) ^ K ≤ (6 * L ^ 3) ^ K from pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)) (show 16 * (1 + 52 * L ^ (3 * A₀)) ≤ 16 * (53 * L ^ (3 * |A₀|)) by linarith) (by positivity)
            (by positivity)
      _ = A₁ * ((L ^ 3) ^ K * L ^ (3 * |A₀|)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (show A₁ ≤ L by grind) (by positivity)
      _ = _ := by
          rw [he, Real.rpow_add hL0, Real.rpow_add hL0, ← pow_mul,
            show 3 * K = ((3 * K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            Real.rpow_one]
          ring
  have hEN : RE ^ N ≤ L ^ (e * N) := by
    rw [Real.rpow_mul_natCast hL0.le]
    exact pow_le_pow_left₀ hRE0 hREe _
  exact mul_le_mul (by
      calc _
          ≤ _ :=
            mul_le_mul (mul_le_mul (show 4 ^ (K * (padCount x + 1)) ≤ L ^ (N + 1) from calc _ = _ := pow_mul _ _ _
                  _ ≤ _ := pow_le_pow_left₀ (by positivity) (by grind) _
                  _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)) (pow_le_pow_left₀ (Real.exp_pos _).le (show RG ≤ L from le_of_max_le_left (le_of_max_le_right hL)) _) (pow_nonneg (Real.exp_pos _).le _) (by positivity))
              hEN (pow_nonneg hRE0 _) (by positivity)
        _ = _ := by
            rw [show (L ^ (N + 1) : ℝ) = L ^ ((N : ℝ) + 1) by
                rw [← Real.rpow_natCast]
                push_cast
                ring_nf, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
        _ ≤ L ^ (C₁ * (N + 1)) := by
            refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
            have h₂ : (e + 2) * ((N : ℝ) + 1) ≤ C₁ * (N + 1) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            linarith) (by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [hΔdef, show c₀ ^ 2 * (4 * K + 1) * (4 * Real.exp (-L ^ alo)) =
        (4 * c₀ ^ 2 * (4 * K + 1)) * Real.exp (-L ^ alo) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (by positivity) (by positivity)

