module

public import AnalyticESC.Projection

@[expose] public section

/-!
# Pressure and dimension for an exponentially separated system
-/

noncomputable section
open Challenge Set Filter Topology MeasureTheory Real
namespace AnalyticESC

variable {N : ℕ}

lemma esc {f : Family N} (h : SESC f) : ESC f := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,Frequently.of_forall h⟩

lemma entropy_bound {p : Fin N → ℝ} (hp : IsProbVec p) : entropy p ≤ log N := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := fun i => (p i)⁻¹)
    (fun i _ => (hp.1 i).le) hp.2 (fun i _ => inv_pos.mpr (hp.1 i))
  simpa [smul_eq_mul,log_inv,Finset.sum_neg_distrib,entropy, fun i => (hp.1 i).ne'] using h

namespace IFS
variable (Φ : IFS N)

/-!
## The pressure zero

Fekete's lemma gives convergence for nonnegative arguments. A single
finite-level comparison gives strict decrease and continuity, and excludes
other zeros even outside that half-line.
-/

def B v := ⨆ x : I, ‖Φ.jac v x‖

lemma maxB v : ∃ x : I, ‖Φ.jac v x‖ = Φ.B v :=
  (isCompact_range (Φ.contI (Φ.hol v).deriv).norm).sSup_mem (range_nonempty _)

lemma leB v {x} (hx : x ∈ I) : ‖Φ.jac v x‖ ≤ Φ.B v :=
  le_sup (Φ.contI (Φ.hol v).deriv).norm ⟨x,hx⟩

lemma posB v : 0 < Φ.B v := (norm_pos_iff.mpr (Φ.nz _ (Φ.mem unitInterval.zero_mem))).trans_le (Φ.leB v unitInterval.zero_mem)

section
variable (hN : 0 < N)
include hN

lemma posSum s n : 0 < pressureSum Φ.f s n :=
  Finset.sum_pos (fun _ _ => rpow_pos_of_pos (Φ.posB _) _) ⟨fun _ => ⟨0,hN⟩,Finset.mem_univ _⟩

lemma subadd {s : ℝ} (hs : 0 ≤ s) :
    Subadditive fun n => log (pressureSum Φ.f s n) := by
  intro m n
  rw [← log_mul (Φ.posSum hN s m).ne' (Φ.posSum hN s n).ne']
  apply log_le_log (Φ.posSum hN ..)
  unfold pressureSum
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv m n).sum_comp]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [funext (Fin.appendEquiv_apply m n p), List.ofFn_fin_append]
  erw [← mul_rpow (Φ.posB _).le (Φ.posB _).le]
  apply rpow_le_rpow (Φ.posB _).le _ hs
  unfold B; apply ciSup_le
  intro x
  change ‖Φ.jac (_ ++ _) x‖ ≤ _
  rw [Φ.deriv_append _ _ (Φ.mem x.2), Φ.real _ x.2]
  exact norm_mul_le_of_le (Φ.leB _ (Φ.toI _ x.2)) (Φ.leB _ x.2)

lemma slope {s t : ℝ} (h : s ≤ t) n :
    pressureRatio Φ.f t n - pressureRatio Φ.f s n ∈ Icc ((t-s)*log Φ.cmin) ((t-s)*log Φ.cmax) := by
  have lo := Φ.cmin_pos
  have hi := Φ.posC hN
  have e {c : ℝ} (hc : 0 < c) : pressureRatio Φ.f s n + (t-s)*log c =
      log (pressureSum Φ.f s (n+1) * (c ^ (n+1)) ^ (t-s)) / (↑(n+1:ℕ) : ℝ) := by
    rw [log_mul (Φ.posSum hN ..).ne' (by positivity), log_rpow (by positivity), log_pow]
    unfold pressureRatio divide
    field_simp
  rw [mem_Icc, le_sub_iff_add_le', sub_le_iff_le_add', e lo,e hi]
  have := Φ.posSum hN s (n+1)
  have := Φ.posSum hN t (n+1)
  constructor <;> unfold pressureRatio divide <;> gcongr
  all_goals
    rw [pressureSum,pressureSum,Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have b := Φ.posB (List.ofFn v)
    obtain ⟨x,ex⟩ := Φ.maxB (List.ofFn v)
    have ⟨a,b'⟩ := Φ.bounds (List.ofFn v) (Φ.mem x.2)
    simp only [List.length_ofFn] at a b'
    unfold B jac comp at *
    rw [← add_sub_cancel s t,add_sub_cancel_left,rpow_add b,← ex]
    gcongr

lemma pressure : ∃ s : ℝ, 0 ≤ s ∧ s ≤ log N / -log Φ.cmax ∧
    ∀ t, Tendsto (pressureRatio Φ.f t) atTop (𝓝 0) ↔ t = s := by
  let F := pressureRatio Φ.f
  let P t := limUnder atTop (F t)
  have e n : pressureRatio Φ.f 0 n = log N := by
    simp [pressureRatio,divide,pressureSum,log_pow]
    field_simp
  have lim t (ht : 0 ≤ t) : Tendsto (F t) atTop (𝓝 (P t)) := by
    apply tendsto_nhds_limUnder
    refine ⟨_, ((Φ.subadd hN ht).tendsto_lim ?_).comp (tendsto_add_atTop_nat 1)⟩
    refine ⟨min 0 (log N + t * log Φ.cmin), ?_⟩
    rintro _ ⟨_|n,rfl⟩
    · simp
    · exact (min_le_right ..).trans (by simpa only [e,sub_zero,le_sub_iff_add_le'] using! (Φ.slope hN ht n).1)
  have compare {s t a b} (u : Tendsto (F s) atTop (𝓝 a)) (v : Tendsto (F t) atTop (𝓝 b)) (h : s ≤ t) :
      b - a ∈ Icc ((t-s)*log Φ.cmin) ((t-s)*log Φ.cmax) :=
    isClosed_Icc.mem_of_tendsto (v.sub u) (.of_forall (Φ.slope hN h))
  have neg := log_neg (Φ.posC hN) Φ.cmax_lt_one
  have cont : ContinuousOn P (Ici 0) := by
    refine (LipschitzOnWith.of_dist_le' (K := -log Φ.cmin) fun x hx y hy => ?_).continuousOn
    wlog h : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x]; exact this y hy x hx (le_of_not_ge h)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h), abs_le]
    obtain ⟨l,r⟩ := compare (lim x hx) (lim y hy) h
    constructor <;> nlinarith
  have h0 : P 0 = log N := by simp [P,F,funext e]; exact tendsto_const_nhds.limUnder_eq
  have hn : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  let u := log N / -log Φ.cmax
  have hu : 0 ≤ u := div_nonneg hn (neg_nonneg.mpr neg.le)
  have pu : P u ≤ 0 := by
    apply (sub_le_iff_le_add'.mp (compare (lim 0 le_rfl) (lim u hu) hu).2).trans
    simp [u,h0,neg.ne,div_neg]
  obtain ⟨s,hs,h⟩ : (0:ℝ) ∈ P '' Icc 0 u := intermediate_value_Icc' hu
    (cont.mono fun _ hx => hx.1) ⟨pu,hn.trans h0.ge⟩
  have root : Tendsto (F s) atTop (𝓝 0) := h ▸ lim _ hs.1
  refine ⟨s,hs.1,hs.2,fun t => ⟨fun ht => ?_, fun e => e.symm ▸ root⟩⟩
  rcases le_total t s with l|l
  · nlinarith [(compare ht root l).2]
  · nlinarith [(compare root ht l).2]

end

/-! ## Real restrictions and Rapaport's hypotheses
-/

lemma absR v {x} (hx : x ∈ I) : |deriv (Φ.R v) x| = ‖Φ.jac v x‖ := by
  rw [(Φ.hasR v hx).deriv, Φ.realD_norm v hx]

lemma absR_pos v x (hx : x ∈ I) : 0 < |deriv (Φ.R v) x| := by
  rw [(Φ.hasR v hx).deriv]; exact abs_pos.mpr (Φ.nzR _ hx)

lemma lyap {p} (hp : IsProbVec p) {μ} (hμ : IsSelfConformal Φ.f p μ) :
    -log Φ.cmax ≤ lyapunov Φ.f p μ := by
  have := hμ.1
  have ae : ∀ᵐ x ∂μ, x ∈ I := ae_iff.mpr hμ.2.1
  rw [lyapunov, neg_le_neg_iff]
  conv_rhs => rw [← one_mul (log _), ← hp.2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i).le
  have a := Φ.analyticR [i]
  have p := Φ.absR_pos [i]
  have hint : Integrable (fun x => log |deriv (Φ.R [i]) x|) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae]
    exact (a.deriv.continuousOn.abs.log (fun x hx => (p x hx).ne')).integrableOn_Icc
  have e := integral_mono_ae hint (integrable_const (log Φ.cmax)) (ae.mono fun x hx =>
    log_le_log (p x hx) ((Φ.absR _ hx).trans_le (Φ.letter i (Φ.mem hx)).2))
  simpa using! e

lemma dim (hM : RapaportMeasureStatement) (hS : RapaportSetStatement) (hN : 0 < N)
    (hf : Φ.Free) (he : ESC Φ.f) : DimEquality Φ.f := by
  let φ i := Φ.R [i]
  have hyp : RapaportHyp φ := by
    refine ⟨fun i => Φ.toI [i], fun i => Φ.analyticR [i], fun i => Φ.absR_pos [i], ?_, fun ⟨x,hx,e⟩ => hf ⟨⟨x,hx⟩,e⟩, ?_⟩
    · exact fun i x hx => (Φ.absR [i] hx).trans_lt ((Φ.letter i (Φ.mem hx)).2.trans_lt Φ.cmax_lt_one)
    obtain ⟨c,hc,h⟩ := he
    refine ⟨c,hc,h.mono fun n hn u v hne => (hn _ _ hne).trans_eq (iSup_congr fun x => ?_)⟩
    simp [φ,← comp.eq_def, Φ.restrict _ (Φ.mem x.2), ← Complex.ofReal_sub]
  obtain ⟨s,-,-,hs⟩ := Φ.pressure hN
  refine ⟨⟨s,hs,hS φ hyp (attractor Φ.f) ⟨_,⟨fun _ => ⟨0,hN⟩,rfl⟩⟩ (isCompact_range Φ.contProj)
    (range_subset_iff.mpr Φ.proj) Φ.invariant s ?_⟩,fun p hp μ hμ => hM φ hyp _ hp.1 hp.2 _ hμ.1 hμ.2.1 hμ.2.2⟩
  refine ((hs s).mpr rfl).congr fun n => ?_
  have e w (x : I) : |deriv (realComp φ w) x| = ‖deriv (Challenge.comp Φ.f w) x‖ := by
      have t : realComp φ w =ᶠ[𝓝 (x:ℝ)] Φ.R w :=
        (Complex.continuous_ofReal.continuousAt.eventually ((isOpen_nbhd _).eventually_mem
          (Φ.mem x.2))).mono fun y hy => congrArg Complex.re (Φ.restrict w hy).symm
      rw [t.deriv_eq]; exact Φ.absR _ x.2
  simp only [e,pressureRatio,pressureSum]

end IFS
end AnalyticESC
