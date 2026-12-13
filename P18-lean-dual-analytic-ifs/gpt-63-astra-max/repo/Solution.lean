module

public import AnalyticESC.Example
public import AnalyticESC.Generic
public import AnalyticESC.Conjugation

@[expose] public section

/-! # The audited theorems of Bárány, Kolossváry and Troscheit

`AnalyticESC.Defs` introduces the definitions of `Challenge.lean` independently of that
module. In particular the cited results are propositions, not axioms.
-/

open AnalyticESC Set Metric Filter Topology MeasureTheory Real
namespace Challenge

variable {N : ℕ}
variable (hM : RapaportMeasureStatement) (hS : RapaportSetStatement)

-- Lean's quotation precheck does not handle the ∀ binders in these local notations.
set_option quotPrecheck false

/- The asserted property holds on a relatively open dense subset for `d₂`. -/
local notation "Generic " N:arg P:arg =>
  ∃ U : Set (Family N), (∀ f ∈ U, InUnionClass f ∧ P f) ∧
    (∀ f ∈ U, ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → g ∈ U) ∧
    (∀ f, InUnionClass f → ∀ r > 0, ∃ g ∈ U, d2 f g < r)

variable {ε : ℝ} (hε : 0 < ε) (f : Family N) (hf : ∀ i, InClass ε (f i))

local notation "bundle" => IFS.mk f ε hε hf

section
variable (hd : NonzeroDerivatives f)

local notation "FiniteSep" => ∀ n, ∀ i j : Block N n, i ≠ j →
  0 < ⨆ x : I, ‖dualProjFin f hd (List.ofFn i) x - dualProjFin f hd (List.ofFn j) x‖

local notation "InfiniteSep" => ∀ i j : Addr N, i ≠ j →
  0 < ⨆ x : I, ‖dualProjInf f hd i x - dualProjInf f hd j x‖

include hε hf

/-- Theorem 1.5. Let `Φ = (f_i)_{i ∈ Fin N}` be an analytic IFS in `𝔖_N`. If
`sup_{x ∈ [0,1]} |H_i(x) - H_j(x)| > 0` for all distinct `i, j ∈ Σ ∪ Σ_*` with `|i| = |j|`, then `Φ`
satisfies the strong exponential separation condition. Words of equal length are either both
finite of the same length or both infinite. -/
theorem audit_sesc_of_dualProj
    (_hfin : FiniteSep)
    (hinf : InfiniteSep) :
    SESC f := by
  -- In fact the infinite-word hypothesis suffices, by padding on the left.
  let Φ := bundle
  apply Φ.sesc
  rintro ⟨⟨u,v⟩,h,e⟩
  have hp : 0 < ⨆ x : I, ‖Φ.H u x - Φ.H v x‖ := hinf u v (fun a => h (congrFun a 0))
  simp [e] at hp

/-- Proposition 1.8. Let `Φ = (f_i)_{i ∈ Fin N}` be an analytic IFS in `𝔖_N` with `N ≥ 2` maps.
Suppose that there is `α > 0` such that for all `i ≠ j` there is `x ∈ [0,1]` with
`|f_i''/f_i'(x) - f_j''/f_j'(x)| ≥ α`. Then `β > 0`, and if `α > 2β c_max/(1 - c_max)`, then
`sup_{x ∈ [0,1]} |H_i(x) - H_j(x)| > 0` for all distinct `i, j ∈ Σ ∪ Σ_*` with `|i| = |j|`, and `Φ`
satisfies the strong exponential separation condition. The hypothesis `N ≥ 2` ensures `β > 0`,
which can fail for a singleton IFS. -/
theorem audit_example_criterion (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α)
    (hc : 1 - cmax ε f ≠ 0)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ x : I, α ≤ ‖nonlin (f i) x (hd i [] x) - nonlin (f j) x (hd j [] x)‖) :
    0 < beta f hd ∧ (divide (2 * beta f hd * cmax ε f) (1 - cmax ε f) hc < α →
      FiniteSep ∧
      InfiniteSep ∧
      SESC f) := by
  let Φ := bundle
  have hb i (x : I) : ‖Φ.D [i] x‖ ≤ beta f hd := by
    have h : Continuous fun p : I × Fin N => ‖Φ.D [p.2] p.1‖ :=
      continuous_prod_of_discrete_right.mpr fun j => (Φ.contI (Φ.holD [j])).norm
    exact (le_sup h (x,i)).trans_eq (ciSup_prod (isCompact_range h).bddAbove)
  have hβ : 0 < beta f hd := by
    obtain ⟨x,hx⟩ := hsep ⟨0,by omega⟩ ⟨1,hN⟩ (by simp [Fin.ext_iff])
    linarith [hx.trans (norm_sub_le_of_le (hb _ x) (hb _ x))]
  refine ⟨hβ, fun h => ?_⟩
  obtain ⟨se,fin,inf⟩ := Φ.criterion hβ.le hb fun i j e =>
    (hsep i j e).imp fun _ hx => lt_of_lt_of_le h hx
  refine ⟨?_, fun u v e => Φ.positive (Φ.series u).1 (Φ.series v).1 (fun a => e (inf u v a)),
    se⟩
  intro n u v e
  conv_rhs => enter [1,x]; erw [Φ.dualFin hd,Φ.dualFin hd]
  exact Φ.positive (Φ.holD _) (Φ.holD _) fun a => e (List.ofFn_injective (fin _ _ (by simp) a))

/-- Individual-map linearisation for Theorem 1.12: an analytic coordinate with nonvanishing
derivative conjugates the chosen map `f_i` to a contracting similarity. -/
theorem audit_conj_similarity (i : Fin N) :
    ∃ g, IsAnalyticCoord g ∧ (∀ x ∈ I, deriv g x ≠ 0) ∧
      ∃ lam t : ℝ, lam ≠ 0 ∧ |lam| < 1 ∧ ∀ x ∈ I, g (f i x).re = lam * g x + t := by
  let Φ := bundle
  obtain ⟨g,hg,hn,l⟩ := Φ.coordinate fun _ => i
  exact ⟨g,hg,hn,(Φ.sim_cycle hg hn (fun _ => i) one_pos rfl).mpr l⟩

/-- Theorem 1.12 (a). If the attractor of `Φ` is not a singleton, then `Φ` is conjugated to a
self-similar IFS if and only if `H_i ≡ H_j` on `[0,1]` for all `i, j ∈ Σ`. -/
theorem audit_conj_iff
    (hnd : ¬ ∃ x, attractor f = {x}) :
    ConjSelfSimilar (fun i (x : ℝ) => (f i x).re) ↔
      ∀ i j : Addr N, ∀ x : I, dualProjInf f hd i x = dualProjInf f hd j x := by
  let Φ := bundle
  constructor
  · rintro ⟨g,hg,a,t,e⟩ i j x
    have hn z (hz : z ∈ I) : deriv g z ≠ 0 := fun h =>
      Φ.free (i 0).pos hnd ⟨⟨z,hz⟩,fun k => Φ.critical_fixed (v := [k]) one_pos hg ⟨_,_,e k⟩ hz h⟩
    have eq := Φ.unique hg hn one_pos univ (fun w _ => ⟨⟨_,_,e (w 0)⟩,trivial⟩)
    exact (eq i trivial x).symm.trans (eq j trivial x)
  · intro h
    rcases isEmpty_or_nonempty (Fin N) with he|hi
    · exact ⟨id,⟨analyticOnNhd_id,injOn_id _⟩,0,0,fun k => isEmptyElim k⟩
    let w : Addr N := fun _ => Classical.choice hi
    obtain ⟨g,hg,hn,l⟩ := Φ.coordinate w
    have each j : Φ.Sim [j] g := (Φ.sim_cycle hg hn (fun _ => j) one_pos rfl).mpr
      fun x => (l x).trans (h w _ x)
    unfold IFS.Sim at each
    choose a t e using each
    exact ⟨g,hg,a,t,e⟩

/-- Theorem 1.12 (b). If the attractor of `Φ` is not a singleton, then `Φ` is sub-conjugated to a
self-similar IFS, that is, `(f_i, f_j)` is conjugated to a self-similar IFS for some distinct
`i, j ∈ Σ_*` of the same length, if and only if `H_{(i)^∞} ≡ H_{(j)^∞}` on `[0,1]` for some distinct
`i, j ∈ Σ_*` of the same length. -/
theorem audit_subconj_iff
    (_hnd : ¬ ∃ x, attractor f = {x}) :
    (∃ (m : ℕ) (i j : Block N m), i ≠ j ∧
      ConjSelfSimilar ![fun x : ℝ => (comp f (List.ofFn i) x).re,
        fun x : ℝ => (comp f (List.ofFn j) x).re]) ↔
      ∃ (m : ℕ) (hm : 0 < m) (i j : Block N m), i ≠ j ∧
        ∀ x : I, dualProjInf f hd (periodic hm i) x = dualProjInf f hd (periodic hm j) x := by
  let Φ := bundle
  constructor
  · rintro ⟨m,i,j,hne₀,g,hg,a,t,e⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hne₀ (Subsingleton.elim ..))
    have hi : Φ.Sim (List.ofFn i) g := ⟨_,_,e 0⟩
    have hj : Φ.Sim (List.ofFn j) g := ⟨_,_,e 1⟩
    clear a t e
    -- A critical conjugacy makes the maps commute, so we can instead
    -- use ij and ji with a regular conjugacy.
    wlog hn : ∀ x ∈ I, deriv g x ≠ 0 generalizing m g
    · push Not at hn
      obtain ⟨p,hp,hz⟩ := hn
      have f := Φ.critical_fixed (by simpa) hg hi hp hz
      have f' := Φ.critical_fixed (by simpa) hg hj hp hz
      obtain ⟨a,s,-,-,ei⟩ := hi
      obtain ⟨b,t,-,-,ej⟩ := hj
      have hs := ei p hp; rw [f] at hs
      have ht := ej p hp; rw [f'] at ht
      have hne : Fin.append i j ≠ Fin.append j i :=
        (Fin.appendEquiv m m).injective.ne (show (i,j) ≠ (j,i) by simp [hne₀])
      have hm' := add_pos hm hm
      obtain ⟨G,hG,hN,l⟩ := Φ.coordinate (periodic hm' (Fin.append i j ∘ Fin.rev))
      have u := (Φ.sim_period hG hN hm' _).mpr l
      refine this _ _ _ hne G hG hm' u ?_ hN
      obtain ⟨c,d,hc,hd,eq⟩ := u
      refine ⟨c,d,hc,hd,fun x hx => ?_⟩
      rw [← eq x hx,List.ofFn_fin_append,List.ofFn_fin_append,Φ.R_append _ _ hx,Φ.R_append _ _ hx]
      apply congrArg G
      apply hg.2 (Φ.toI _ (Φ.toI _ hx)) (Φ.toI _ (Φ.toI _ hx))
      rw [ei _ (Φ.toI _ hx), ej _ (Φ.toI _ hx), ei x hx, ej x hx]
      linear_combination (1 - b) * hs - (1 - a) * ht
    have t := Φ.sim_period hg hn hm
    exact ⟨m,hm,_,_,Fin.rev_surjective.injective_comp_right.ne hne₀, fun x => ((t i).mp hi x).symm.trans ((t j).mp hj x)⟩
  · rintro ⟨m,hm,i,j,h,e⟩
    refine ⟨m,_,_,Fin.rev_surjective.injective_comp_right.ne h,?_⟩
    obtain ⟨g,hg,hn,l⟩ := Φ.coordinate (periodic hm i)
    have c (u : Block N m) := Φ.sim_period hg hn hm (u ∘ Fin.rev)
    simp only [Function.comp_def,Fin.rev_rev] at c
    obtain ⟨a,s,ha⟩ := (c i).mpr l
    obtain ⟨b,t,hb⟩ := (c j).mpr fun x => (l x).trans (e x)
    exact ⟨g,hg,![a,b],![s,t],by intro k; fin_cases k; exact ha; exact hb⟩

end

/-- The polynomial example of Section 1.2.2: the system `x/8`, `x/8 + x²/32`, `x/16 + x²/32 + 29/32` lies in
`𝔖_3` for some `ε > 0` and satisfies the strong exponential separation condition. -/
theorem audit_example_sesc : ∃ ε > 0, (∀ i, InClass ε (exampleMaps i)) ∧ SESC exampleMaps :=
  ⟨_,poly.ε_pos,poly.inClass,poly_sesc⟩

private lemma generic {P : Family N → Prop}
    (h : ∀ Φ : IFS N, Φ.Apart → (2 ≤ N → Φ.Free) → P Φ.f) : Generic N P := by
  refine ⟨good N,?_,good_open,good_dense⟩
  rintro _ ⟨Φ,rfl,ha,hf⟩
  exact ⟨⟨_,Φ.ε_pos,Φ.inClass⟩,h Φ ha hf⟩

/-- Theorem 1.4. The IFSs in `𝔖_N` that satisfy the strong exponential separation condition
contain a subset `U` of `𝔖_N` that is open and dense in `𝔖_N` for the `𝒞²` metric `d₂`. -/
theorem audit_sesc_open_dense (N : ℕ) :
    Generic N SESC := generic fun Φ h _ => Φ.sesc h

local notation "ExampleZero " s:arg => ∀ t, Tendsto (pressureRatio exampleMaps t) atTop (𝓝 0) ↔ t = s

section
include hM hS

include hε hf in

/-- Theorem 1.6 (Rapaport), from Rapaport's Theorem 1.2 and Corollary 1.3. Let
`Φ = (f_i)_{i ∈ Fin N}`, `N ≥ 1`, be an analytic IFS in `𝔖_N` whose attractor is not a singleton.
If `Φ` satisfies the ESC, then there is equality in (1.6). -/
theorem audit_dim_of_esc
    (hN : 0 < N) (hnd : ¬ ∃ x, attractor f = {x}) (hesc : ESC f) : DimEquality f := by
  let Φ := bundle
  exact Φ.dim hM hS hN (Φ.free hN hnd) hesc

/-- Corollary 1.7, from Rapaport's Theorem 1.2 and Corollary 1.3. For `N ≥ 2`, the IFSs in `𝔖_N`
with equality in (1.6) contain a subset `U` of `𝔖_N` that is open and dense in `𝔖_N` for the `𝒞²`
metric `d₂`. Corollary 1.7 is stated for every `N`; its `N = 1` case is omitted here. -/
theorem audit_dim_open_dense
    (hN : 2 ≤ N) :
    Generic N DimEquality :=
  generic fun Φ ha hf => Φ.dim hM hS (by omega) (hf hN) (esc (Φ.sesc ha))

/-- The polynomial example of Section 1.2.2, from Rapaport's Theorem 1.2 and Corollary 1.3:
`dim_H Λ = s(Φ) < 1`, where `s(Φ)` is the unique zero of the pressure, and `dim μ_p = H(p)/χ < 1` at
`μ_p`-almost every point, for every positive probability vector `p`, by Theorem 1.6. -/
theorem audit_example_dim :
    ∃ s : ℝ,
      ExampleZero s ∧
      s < 1 ∧ dimH (attractor exampleMaps) = ENNReal.ofReal s ∧
      ∀ p : Fin 3 → ℝ, IsProbVec p → ∀ μ : Measure ℝ, IsSelfConformal exampleMaps p μ →
        ∀ hχ : lyapunov exampleMaps p μ ≠ 0,
        entropy p < lyapunov exampleMaps p μ ∧
        ∀ᵐ x ∂μ, LocalDim μ x (divide (entropy p) (lyapunov exampleMaps p μ) hχ) := by
  have free : poly.Free := by
    rintro ⟨x,h⟩
    norm_num [Fin.forall_fin_succ,poly, exampleMaps,sq] at h
    nlinarith
  have hN : 0 < 3 := by decide
  have hc := poly.posC hN
  have neg := neg_pos.mpr (Real.log_neg hc poly.cmax_lt_one)
  have gap : Real.log (↑(3:ℕ) : ℝ) < -Real.log poly.cmax := by
    rw [← Real.log_inv]
    apply Real.log_lt_log (by norm_num)
    rw [lt_inv_comm₀ (by norm_num) hc]
    push_cast; linarith [poly_max]
  obtain ⟨⟨s,hs,hd⟩,hl⟩ := poly.dim hM hS hN free (esc poly_sesc)
  obtain ⟨r,_,hr,e⟩ := poly.pressure hN
  obtain rfl := (hs r).mp ((e r).mpr rfl)
  have hs1 := hr.trans_lt ((div_lt_one neg).mpr gap)
  refine ⟨_,hs,hs1,by rwa [min_eq_right hs1.le] at hd,fun p hp μ hμ hχ => ?_⟩
  have h := poly.lyap hp hμ
  have h' := (entropy_bound hp).trans_lt (gap.trans_le h)
  refine ⟨h',?_⟩
  simpa only [divide, min_eq_right ((div_lt_one (neg.trans_le h)).mpr h').le] using! hl p hp μ hμ hχ

end

/-- The natural measure of the polynomial example in Section 1.2.2, from Bowen's theorem:
the pressure has a unique zero `s = s(Φ)`, the potential `s log|f'_{ω₀}(π(σω))|` has a Gibbs measure,
and for every such Gibbs measure `ν` the natural measure `μ = ν ∘ π⁻¹` has local dimension `s(Φ) - 1/3 < s(Φ)`
at `0`. -/
theorem audit_example_localDim (hB : BowenGibbsStatement) :
    ∃ s : ℝ,
      ExampleZero s ∧
      (∃ ν : Measure (Addr 3), IsProbabilityMeasure ν ∧
        IsGibbsMeasure (potential exampleMaps s) ν) ∧
      ∀ ν : Measure (Addr 3), IsProbabilityMeasure ν →
        IsGibbsMeasure (potential exampleMaps s) ν →
        LocalDim (ν.map (natProj exampleMaps)) 0 (s - 1 / 3) := by
  obtain ⟨s,hs,-,e⟩ := poly.pressure (by decide)
  refine ⟨s,e,poly.gibbs_exists hB (by decide) hs,fun ν _ hg => ?_⟩
  exact (mass hs ((e s).mpr rfl) hg (fun r => closedBall 0 r.val) fun r => ⟨cell_sub r,Subset.rfl⟩).2

/-- `L^q` dimensions of the polynomial example in Section 1.2.2, from Bowen's theorem:
for every Gibbs measure `ν` of the potential `s(Φ) log|f'_{ω₀}(π(σω))|` and every `q > 1`,
the natural measure `μ = ν ∘ π⁻¹` has `D_μ(q) ≤ q (s(Φ) - 1/3) / (q - 1)`, which is smaller than `s(Φ)` for `q > 3 s(Φ)`. -/
theorem audit_example_lq (_hB : BowenGibbsStatement) :
    ∃ s : ℝ,
      ExampleZero s ∧
      ∀ ν : Measure (Addr 3), IsProbabilityMeasure ν →
        IsGibbsMeasure (potential exampleMaps s) ν → ∀ q > 1, ∀ hq : q - 1 ≠ 0,
        lqDim (ν.map (natProj exampleMaps)) q hq ≤ divide q (q - 1) hq * (s - 1 / 3) ∧
        (3 * s < q → lqDim (ν.map (natProj exampleMaps)) q hq < s) := by
  obtain ⟨s,hs,-,e⟩ := poly.pressure (by decide)
  refine ⟨s,e,fun ν _ hg q hq h => ?_⟩
  obtain ⟨hp,ht⟩ := mass hs ((e s).mpr rfl) hg (fun r => Ico 0 r.val) fun r => ⟨Subset.rfl,cell_sub r⟩
  let μ := ν.map poly.natProj
  have : scaleZero.NeBot := comap_coe_neBot_of_le_principal (s := Ioo (0:ℝ) 1)
    (le_principal_iff.mpr (Ioo_mem_nhdsGT one_pos))
  let S (r : Scale) (k : ℤ) := Ico (k*r.val) ((k+1)*r.val)
  let m r k := μ.real (S r k) ^ q
  have cost r : 0 ≤ logRatio (∑' k, m r k) r ∧
      logRatio (∑' k, m r k) r ≤ q * logRatio (μ.real (Ico 0 r.val)) r := by
    have nonneg : 0 ≤ m r := by intro i; unfold m; positivity
    have bd (u : Finset ℤ) : ∑ k ∈ u, m r k ≤ 1 := by
      have dis : Pairwise (Function.onFun Disjoint (S r)) := by
        simpa [zsmul_eq_mul,S] using pairwise_disjoint_Ico_zsmul r.val
      unfold m
      grw [rpow_le_self_of_le_one measureReal_nonneg measureReal_le_one hq.le]
      rw [← measureReal_biUnion_finset (dis.set_pairwise _) (fun _ _ => measurableSet_Ico)]
      exact measureReal_le_one
    have neg := (log_neg r.2.1 r.2.2).le
    refine ⟨div_nonneg_of_nonpos (log_nonpos (tsum_nonneg nonneg) (tsum_le_of_sum_le nonneg bd)) neg, ?_⟩
    unfold logRatio divide
    rw [← mul_div_assoc, ← log_rpow (hp r)]
    refine div_le_div_of_nonpos_of_le neg (log_le_log (rpow_pos_of_pos (hp r) q) ?_)
    simpa [m,S] using (summable_of_sum_le nonneg bd).le_tsum 0 fun i _ => nonneg i
  have hq' := sub_pos.mpr hq
  have le : lqDim μ q h ≤ q/(q-1)*(s-1/3) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hq'.le
    exact liminf_le_of_le (isBoundedUnder_of_eventually_ge (.of_forall fun r => (cost r).1))
      fun _ he => ge_of_tendsto (ht.const_mul q) (he.mono fun r hr => hr.trans (cost r).2)
  exact ⟨le, fun e => le.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hq']; linarith)⟩

end Challenge
