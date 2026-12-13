module

public import AnalyticESC.Basic

@[expose] public section

/-!
# Distortion and the two projections

The chain rule makes the terms of the dual series telescope. Thus we can work with
ordinary lists and infinite addresses, with no intermediate space of dual operators.
-/

noncomputable section
open Challenge Set Filter Topology
namespace AnalyticESC

variable {N : ℕ}

section
variable {α : Type} {l : Filter α} {u : α → Addr N} {v : Addr N} (h : Tendsto u l (𝓝 v))
include h

lemma ev_letter (i : ℕ) : ∀ᶠ k in l, u k i = v i := by
  simpa [nhds_discrete, tendsto_pure] using tendsto_pi_nhds.mp h i

lemma ev_front (n : ℕ) : ∀ᶠ k in l, front (u k) n = front v n := by
  filter_upwards [eventually_all.mpr fun i : Fin n => ev_letter h i] with k hk
  exact congrArg List.ofFn (funext hk)

end

lemma diamI {x y} (hx : x ∈ I) (hy : y ∈ I) : |x-y| ≤ 1 :=
  by rw [abs_sub_le_iff]; grind

/-- Equality of complex functions on the real interval. -/
abbrev EqI (g h : ℂ → ℂ) := ∀ x : I, g x = h x

namespace IFS

variable (Φ : IFS N) {z : ℂ}

def D v z := deriv (Φ.jac v) z / Φ.jac v z

/-- Affine pullback of a distortion by a word. -/
def T v (h : ℂ → ℂ) z := Φ.D v z + h (Φ.comp v z) * Φ.jac v z

def term (w : Addr N) n z :=
  Φ.D [w n] (Φ.comp (front w n).reverse z) * Φ.jac (front w n).reverse z

def H w z := ∑' n, Φ.term w n z

lemma holD v : AnalyticOnNhd ℂ (Φ.D v) Φ.tube :=
  (Φ.hol v).deriv.deriv.div (Φ.hol v).deriv fun _ => Φ.nz v

@[simp] lemma D_nil z : Φ.D [] z = 0 := by simp [D]

lemma D_add u v (hz : z ∈ Φ.tube) : Φ.D (u ++ v) z = Φ.T v (Φ.D u) z := by
  have he : Φ.jac (u ++ v) =ᶠ[𝓝 z] (Φ.jac u ∘ Φ.comp v) * Φ.jac v :=
    ((isOpen_nbhd Φ.ε).eventually_mem hz).mono fun _ => Φ.deriv_append u v
  have hv := Φ.hol v z hz
  have hu := (Φ.hol u _ (Φ.maps v hz)).deriv.differentiableAt
  apply (logDeriv_congr_nhds he).eq_of_nhds.trans
  rw [logDeriv_mul, logDeriv_comp hu hv.differentiableAt,add_comm]
  · rfl
  · exact Φ.nz u (Φ.maps v hz)
  · exact Φ.nz v hz
  · exact hu.comp z hv.differentiableAt
  · exact hv.deriv.differentiableAt

lemma dualFin (hd : NonzeroDerivatives Φ.f) v (x : I) :
    dualProjFin Φ.f hd v x = Φ.D v.reverse x := by
  have e := Finset.sum_range_sub (fun n => Φ.D (v.take n).reverse x) v.length
  rw [← Fin.sum_univ_eq_sum_range] at e
  simp [-Finset.sum_sub_distrib] at e
  rw [← e, dualProjFin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.take_succ_eq_append_getElem i.isLt, List.reverse_append, Φ.D_add _ _ (Φ.mem x.2),T,add_sub_cancel_left]
  rfl

lemma telescopes w n (hz : z ∈ Φ.tube) :
    ∑ k ∈ Finset.range n, Φ.term w k z = Φ.D (front w n).reverse z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, front_succ, List.reverse_append, Φ.D_add _ _ hz]
    rfl

/-- Use the sup norm for jets, also in the C² estimates. -/
def data (f : ℂ → ℂ) z := (f z, deriv f z, deriv (deriv f) z)

lemma contData {f : ℂ → ℂ} (a : AnalyticAt ℂ f z) : ContinuousAt (data f) z :=
  a.continuousAt.prodMk (a.deriv.continuousAt.prodMk a.deriv.deriv.continuousAt)

/-- One compactness argument bounds both the jets and the distortion. -/
lemma bound : ∃ M ≥ 0, ∀ i, ∀ z ∈ Φ.tube, ‖data (Φ.f i) z‖ ≤ M ∧ ‖Φ.D [i] z‖ ≤ M := by
  have h := isCompact_iUnion fun i => (compactB Φ.ε).image_of_continuousOn
    (f := fun z => (data (Φ.f i) z,Φ.D [i] z)) fun z hz =>
      let a := Φ.analyticF i hz
      ((contData a).prodMk (a.deriv.deriv.div a.deriv
        ((Φ.inClass i).deriv_ne_zero z hz)).continuousAt).continuousWithinAt
  obtain ⟨M,hM,b⟩ := h.isBounded.exists_pos_norm_le
  exact ⟨M,hM.le,fun i z hz => max_le_iff.mp (b _ (mem_iUnion.mpr ⟨i,z,subset_closure hz,rfl⟩))⟩

/-- Normal convergence on the whole tube by the geometric majorant. -/
lemma series w : AnalyticOnNhd ℂ (Φ.H w) Φ.tube ∧
    ∀ z ∈ Φ.tube, HasSum (fun n => Φ.term w n z) (Φ.H w z) := by
  obtain ⟨M,-,h⟩ := Φ.bound
  have b := (summable_geometric_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one).mul_left M
  have d n z (hz : z ∈ Φ.tube) : ‖Φ.term w n z‖ ≤ M * Φ.cmax ^ n := by
    apply norm_mul_le_of_le (h _ _ (Φ.maps _ hz)).2
    simpa using (Φ.bounds (front w n).reverse hz).2
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm b (fun n =>
    (((Φ.holD [w n]).comp (Φ.hol _) (Φ.maps _)).mul (Φ.hol _).deriv).differentiableOn)
    (isOpen_nbhd Φ.ε) d).analyticOnNhd (isOpen_nbhd Φ.ε),
    fun z hz => (Summable.of_norm_bounded b fun n => d n z hz).hasSum⟩

lemma limD w (hz : z ∈ Φ.tube) :
    Tendsto (fun n => Φ.D (front w n).reverse z) atTop (𝓝 (Φ.H w z)) :=
  ((Φ.series w).2 z hz).tendsto_sum_nat.congr fun n => Φ.telescopes w n hz

lemma splitH w n (hz : z ∈ Φ.tube) :
    Φ.H w z = Φ.T (front w n).reverse (Φ.H (shift w n)) z := by
  rw [T]
  apply tendsto_nhds_unique ((Φ.limD w hz).comp (tendsto_add_atTop_nat n))
  refine (((Φ.limD _ (Φ.maps _ hz)).mul_const _).const_add _).congr fun k => ?_
  rw [Function.comp_apply, add_comm k, front_add, List.reverse_append, Φ.D_add _ _ hz,T]

/-- A geometric-series bound, also usable on the real interval alone. -/
lemma boundD {M : ℝ} (hM : 0 ≤ M) v (hz : z ∈ Φ.tube)
    (h : ∀ i u, ‖Φ.D [i] (Φ.comp u z)‖ ≤ M) : ‖Φ.D v z‖ ≤ M / (1 - Φ.cmax) := by
  have hp := sub_pos.mpr Φ.cmax_lt_one
  have h0 := div_nonneg hM hp.le
  induction v using List.reverseRecOn generalizing z with
  | nil => simpa using h0
  | append_singleton v i ih =>
    rw [Φ.D_add v [i] hz, T]
    refine (norm_add_le_of_le (h i []) (norm_mul_le_of_le (ih (Φ.maps [i] hz) ?_)
      (Φ.letter i hz).2)).trans_eq ?_
    · intro j u; simpa [comp_append] using h j (u ++ [i])
    · field_simp; ring

lemma boundDH : ∃ C ≥ 0, (∀ v, ∀ z ∈ Φ.tube, ‖Φ.D v z‖ ≤ C) ∧ ∀ w, ∀ z ∈ Φ.tube, ‖Φ.H w z‖ ≤ C := by
  obtain ⟨M,hM,h⟩ := Φ.bound
  have a := fun v z hz => Φ.boundD hM v (z := z) hz fun i u => (h i _ (Φ.maps u hz)).2
  exact ⟨_, div_nonneg hM (sub_nonneg.mpr Φ.cmax_lt_one.le), a, fun w z hz =>
    le_of_tendsto (Φ.limD w hz).norm (Eventually.of_forall fun _ => a _ _ hz)⟩

/- An open subinterval already determines the whole real restriction. -/
lemma agree {g h : ℂ → ℂ} (ag : AnalyticOnNhd ℂ g Φ.tube) (ah : AnalyticOnNhd ℂ h Φ.tube)
    {p q} (hp : p ∈ I) (lt : p < q) (e : ∀ x ∈ Ioo p q, g x = h x) :
    EqI g h := by
  have a {g : ℂ → ℂ} (h : AnalyticOnNhd ℂ g Φ.tube) : AnalyticOnNhd ℝ (fun x : ℝ => g x) I :=
    h.restrictScalars.comp (Complex.ofRealCLM.analyticOnNhd _) (fun _ => Φ.mem)
  exact fun x => (a ag).eqOn_of_preconnected_of_frequently_eq (a ah) isPreconnected_Icc hp
    (((eventually_mem_set.mpr (Ioo_mem_nhdsGT lt)).mono e).frequently.filter_mono (nhdsGT_le_nhdsNE _)) x.2

/-! ## The natural projection and the attractor
-/

lemma dist_R v {x y} (hx : x ∈ I) (hy : y ∈ I) : dist (Φ.R v x) (Φ.R v y) ≤ Φ.cmax ^ v.length :=
  (Φ.lip v hx hy).trans (mul_le_of_le_one_right (pow_nonneg Φ.cmax_nonneg _) (diamI hx hy))

lemma limR w : Tendsto (fun n => Φ.R (front w n) 0) atTop (𝓝 (Φ.natProj w)) := by
  have hc : CauchySeq (fun n => Φ.R (front w n) 0) := by
    apply cauchySeq_of_le_geometric _ 1 Φ.cmax_lt_one
    intro n
    rw [front_succ, Φ.R_append _ _ unitInterval.zero_mem, one_mul]
    simpa using Φ.dist_R (front w n) unitInterval.zero_mem (Φ.toI [w n] unitInterval.zero_mem)
  exact hc.tendsto_limUnder

lemma proj w : Φ.natProj w ∈ I := isClosed_Icc.mem_of_tendsto (Φ.limR w)
  (Eventually.of_forall fun _ => Φ.toI _ unitInterval.zero_mem)

lemma splitProj w n :
    Φ.natProj w = Φ.R (front w n) (Φ.natProj (shift w n)) := by
  apply tendsto_nhds_unique ((Φ.limR w).comp (tendsto_add_atTop_nat n))
  apply ((Φ.hasR _ (Φ.proj _)).continuousAt.tendsto.comp (Φ.limR _)).congr
  intro k; rw [Function.comp_apply, Function.comp_apply, add_comm k, front_add, Φ.R_append _ _ unitInterval.zero_mem]

lemma proj_lip {u v : Addr N} {n} (h : front u n = front v n) :
    dist (Φ.natProj u) (Φ.natProj v) ≤ Φ.cmax ^ n := by
  rw [Φ.splitProj u n, Φ.splitProj v n, h]
  simpa using Φ.dist_R (front v n) (Φ.proj (shift u n)) (Φ.proj (shift v n))

lemma contProj : Continuous Φ.natProj := by
  refine continuous_iff_continuousAt.mpr fun w => Metric.tendsto_nhds.mpr fun r hr => ?_
  obtain ⟨n,hn⟩ := (Φ.decay.eventually_lt_const hr).exists
  exact (ev_front (tendsto_id (x := 𝓝 w)) n).mono fun _ h => (Φ.proj_lip h).trans_lt hn

lemma invariant : attractor Φ.f = ⋃ i, Φ.R [i] '' attractor Φ.f := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w 0,_,⟨_,rfl⟩,(Φ.splitProj w 1).symm⟩
  · rintro ⟨i,_,⟨w,rfl⟩,rfl⟩
    exact ⟨_,Φ.splitProj (fun | 0 => i | k+1 => w k) 1⟩

lemma free (hN : 0 < N) (h : ¬ ∃ x, attractor Φ.f = {x}) : Φ.Free := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  rintro ⟨⟨x,hx⟩,e⟩
  refine h ⟨x, range_eq_singleton (f := Φ.natProj) fun w => ?_⟩
  have eq (v : Word N) : Φ.R v x = x := by
    induction v with
    | nil => rfl
    | cons i v ih =>
      have h := Φ.R_append [i] v hx
      rw [ih] at h; exact h.trans (e i)
  refine dist_le_zero.mp (le_of_tendsto_of_tendsto' ((Φ.limR w).dist tendsto_const_nhds) Φ.decay ?_)
  intro n; simpa [eq] using Φ.dist_R (front w n) unitInterval.zero_mem hx

end IFS
end AnalyticESC
