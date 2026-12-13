module

public import GradedNear.Basic

/-!
# Mertens and the first Cauchy–Schwarz factor

Use the **cumulative weights as the mesh**: place the value at `t_n` on
`(M(n-1)/log q, M(n)/log q]`, where `M(n) = ∑_{k≤n} Λ(k)/k`.
The integral is exactly the desired sum. Mertens says that every point
of this interval is within `O(1/log q)` of `t_n`, so dominated convergence
works for any bounded, compactly supported, a.e. continuous integrand.
-/

noncomputable section
open Finset Real MeasureTheory Topology Filter
open scoped ArithmeticFunction.vonMangoldt
open ArithmeticFunction (vonMangoldt_le_log)

namespace GradedNear

def M (n : ℕ) := ∑ k ∈ Ioc 0 n, Λ k / k

lemma mertens (n : ℕ) : log n - 1 ≤ M n ∧ M n ≤ log n + 8 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [M]
  have hp : (0 : ℝ) < n := by positivity
  have e := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (R := ℝ) Λ n
  simp [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] at e
  have hu := sum_log_le' (Nat.one_le_cast.mpr hn)
  rw [Nat.floor_natCast] at hu
  constructor <;> apply le_of_mul_le_mul_left _ hp
  · rw [mul_sub, mul_one]
    grw [le_sum_log_nat, e, M, mul_sum]
    simp_rw [mul_div_left_comm (n : ℝ)]
    gcongr; exact Nat.cast_div_le
  · refine le_trans (b := ∑ i ∈ Ioc 0 n, log i + Chebyshev.psi n) ?_ ?_
    · unfold M Chebyshev.psi
      rw [e, Nat.floor_natCast, mul_sum, ← sum_add_distrib]
      gcongr with i
      have hi := Nat.lt_floor_add_one ((n : ℝ) / i)
      rw [Nat.floor_div_natCast, Nat.floor_natCast] at hi
      rw [mul_div_left_comm]
      grw [hi.le, mul_add,mul_one]
    grw [hu, Chebyshev.psi_le_const_mul_self hp.le, log_four_eq]
    nlinarith [log_two_lt_d9]

lemma step (n : ℕ) : M n - M (n-1) = Λ n / n := by
  cases n <;> simp [M, sum_Ioc_succ_top]

lemma monoM : Monotone M := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) (by intros; positivity)

lemma weighted_limit {φ : ℝ → ℝ} {X B : ℝ} (hv : ∀ t, X ≤ t → φ t = 0)
    (hb : ∀ t ∈ Set.Icc 0 X, ‖φ t‖ ≤ B)
    (hc : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ContinuousAt φ t) :
    Tendsto (fun q : ℕ => (∑ n ∈ Cut q X, Λ n / n * φ (tn q n)) / log q)
      atTop (𝓝 (∫ t in Set.Ioi 0, φ t)) := by
  let I (q n : ℕ) := Set.Ioc (M (n-1) / log q) (M n / log q)
  let F (q : ℕ) (x : ℝ) := ∑ n ∈ Cut q X,
    (I q n).indicator (fun _ => φ (tn q n)) x
  have hi (a b c : ℝ) : IntegrableOn ((Set.Ioc a b).indicator (fun _ => c)) (Set.Ioi 0) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have rep (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : 0 < x) :
      ∃ t, 0 ≤ t ∧ |t - x| ≤ 8 / log q ∧ F q x = φ t := by
    have hL := log_q_pos hq
    obtain ⟨N,he⟩ := (log_limit.eventually_ge_atTop (x * log q + 1)).exists
    obtain ⟨i,_,hl,hr⟩ := Set.mem_iUnion₂.mp (@Ioc_subset_biUnion_Ioc _ _ N M (x*log q)
      ⟨by simpa [M] using mul_pos hx hL, by linarith [(mertens N).1]⟩)
    let n := i+1
    have hI : x ∈ I q n := ⟨(div_lt_iff₀ hL).mpr hl, (le_div_iff₀ hL).mpr hr⟩
    refine ⟨tn q n, tn_nonneg _ _, ?_, ?_⟩
    · have hs : Λ n / n ≤ 1 := div_le_one_of_le₀
        (vonMangoldt_le_log.trans (log_le_self (by positivity))) (by positivity)
      rw [tn, abs_le]; constructor <;> field_simp <;> linarith! [step n, mertens n]
    · unfold F
      rw [sum_eq_single n, Set.indicator_of_mem hI]
      · intro m hm ne
        exact Set.indicator_of_notMem
          (Set.disjoint_right.mp ((monoM.div_const hL.le).pairwise_disjoint_on_Ioc_pred ne) hI) _
      · intro hnot
        rw [Set.indicator_of_mem hI, hv]
        exact outside_cut hq (Nat.succ_pos _) hnot
  refine Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence (F := F)
    ((Set.Ioc 0 (X+8)).indicator (fun _ => |B|)) ?_ ?_ (hi ..) ?_)
  · filter_upwards with q
    unfold F
    rw [integral_finsetSum _ (fun _ _ => hi ..), sum_div]
    congr 1; ext n
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Set.Ioc_inter_Ioi,
      max_eq_left (by unfold M; positivity), setIntegral_const, volume_real_Ioc,
      ← sub_div, step, max_eq_left (by positivity), smul_eq_mul]
    ring
  · exact Eventually.of_forall fun q => (integrable_finsetSum _ fun _ _ => hi ..).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 2, log_limit.eventually_ge_atTop 1] with q hq hL
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨t,h₀,he,ht⟩ := rep q hq x hx
    rw [ht]
    have := he.trans (div_le_self (by norm_num) hL)
    simp only [Set.indicator, norm_eq_abs] at hb ⊢
    grind
  · filter_upwards [hc, ae_restrict_mem measurableSet_Ioi] with x hx hx'
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hx ε hε
    filter_upwards [eventually_ge_atTop 2,
      ((tendsto_const_nhds (x := 8)).div_atTop log_limit).eventually_lt_const hδ] with q hq h
    obtain ⟨t,_,he,ht⟩ := rep q hq x hx'
    rw [ht]; exact hd (by simpa [dist_eq] using he.trans_lt h)

/-- The integrand of `IB` is a.e. continuous: on the positive axis one may
replace the denominator by `max c ω`, even where both numerator and
denominator vanish. The sieve indicators jump only at the cell endpoints. -/
public lemma first_factor (D : NearData) (hD : D.Valid) :
    Tendsto (fun q : ℕ => (∑ n ∈ Cut q D.X, Λ n / n *
      (exp (2*D.s*tn q n) * D.f (tn q n)^2 / D.omega (tn q n))) / log q) atTop (𝓝 D.IB) := by
  obtain ⟨c,hc,hω⟩ := hD.omega_lb
  let F t := exp (2*D.s*t) * D.f t^2
  have he t (ht : 0 ≤ t) : F t / max c (D.omega t) = F t / D.omega t := by
    grind
  have hf := hD.f_cond.cont
  have h := hf.mono (Set.Icc_subset_Ici_self (a := D.X))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => F t / c) (Set.Icc 0 D.X) by fun_prop)
  refine weighted_limit (φ := fun t => F t / D.omega t) (B := B)
    (fun t ht => by simp [F, hD.f_cond.vanish _ ((le_max_left ..).trans ht)]) ?_ ?_
  · intro t ht
    refine le_trans ?_ (hB t ht)
    simp only [← he t ht.1, norm_div, norm_eq_abs, abs_of_pos hc]
    gcongr; grind
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (Set.countable_range D.t).ae_notMem _]
      with t ht ht'
    have hH : ContinuousAt D.sieveH t := by
      refine tendsto_finsetSum _ fun k hk => ?_
      have hx : t ∉ frontier (Set.Ico (D.t k) (D.t (k+1))) := by
        rw [frontier_Ico (hD.t_lt k (mem_range.mp hk))]
        grind
      simpa +unfoldPartialApp [ContinuousAt,Set.indicator] using (continuousOn_const (c := D.h k)).continuousAt_indicator hx
    have h₁ := Ici_mem_nhds ht
    have := hf.continuousAt h₁
    have := hD.g_cond1.cont.continuousAt h₁
    refine ContinuousAt.congr ?_ (Eventually.mono (Ici_mem_nhds ht) he)
    unfold F NearData.omega
    fun_prop (disch := positivity)

end GradedNear
