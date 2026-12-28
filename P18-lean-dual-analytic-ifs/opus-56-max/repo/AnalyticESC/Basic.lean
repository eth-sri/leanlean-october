import AnalyticESC.Defs

noncomputable section
namespace Challenge
open Set Metric MeasureTheory Filter Topology

theorem I0 : (0 : ℝ) ∈ I := by simp

instance : Nonempty I := ⟨0, I0⟩

theorem nb_eq (e : ℝ) : nbhd e = thickening e ((↑) '' I) := by
  ext
  simp [nbhd, mem_thickening_iff, dist_eq_norm]

theorem nb_open : IsOpen (nbhd e) :=
  nb_eq e ▸ isOpen_thickening

theorem nb_convex : Convex ℝ (nbhd e) :=
  nb_eq e ▸ ((convex_Icc 0 1).linear_image Complex.ofRealCLM.toLinearMap).thickening e

theorem nb_mono (h : r ≤ e) : nbhd r ⊆ nbhd e :=
  fun _ ⟨x, hx, h'⟩ => ⟨x, hx, h'.trans_le h⟩

theorem cl_nb (h : 0 < r) (hz : z ∈ closure (nbhd r)) : ∃ x ∈ I, ‖z - x‖ ≤ r := by
  simpa [nb_eq, h, dist_eq_norm,
    (isCompact_Icc.image Complex.continuous_ofReal).cthickening_eq_biUnion_closedBall h.le] using hz

theorem cl_sub (h : 0 < r) (h' : r < e) : closure (nbhd r) ⊆ nbhd e :=
  fun _ hz =>
  let ⟨x, hx, h⟩ := cl_nb h hz; ⟨x, hx, h.trans_lt h'⟩

/-- `Q g = g''/g'` -/
abbrev Q [NontriviallyNormedField 𝕜] (g : 𝕜 → 𝕜) := logDeriv (deriv g)

theorem Q_comp [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {g h : 𝕜 → 𝕜}
    (hg : AnalyticAt 𝕜 g (h z)) (hh : AnalyticAt 𝕜 h z) (g0 : deriv g (h z) ≠ 0) (h0 : deriv h z ≠ 0) :
    Q (g ∘ h) z = Q h z + deriv h z * Q g (h z) := by
  rw [Q, (logDeriv_congr_nhds (by
    filter_upwards [hh.eventually_analyticAt, hh.continuousAt.eventually hg.eventually_analyticAt]
      with w h1 h2 using deriv_comp w h2.differentiableAt h1.differentiableAt : _ =ᶠ[𝓝 z] deriv g ∘ h * deriv h)).eq_of_nhds, logDeriv_mul z g0 h0
    (by fun_prop) hh.deriv.differentiableAt,
    logDeriv_comp hg.deriv.differentiableAt hh.differentiableAt]
  ring

/-- prefix of an infinite word -/
abbrev pre (w : ℕ → Fin N) n := List.ofFn fun k : Fin n => w k

/-- shift -/
abbrev sh n (w : ℕ → Fin N) k := w (k + n)

/-- first letter `j` in front of `w` -/
abbrev cs (j : Fin N) (w : ℕ → Fin N) (k : ℕ) : Fin N := k.casesOn j w

/-- `F f w n = f_{w_{n-1}} ∘ ⋯ ∘ f_{w_0}` -/
abbrev F (f : Fin N → ℂ → ℂ) w n := comp f (pre w n).reverse

/-- the dual natural projection -/
def H (f : Fin N → ℂ → ℂ) w z := ∑' n, Q (f (w n)) (F f w n z) * deriv (F f w n) z

/-- pull-back of `h` by `f_l` -/
abbrev C (f : Fin N → ℂ → ℂ) l (h : ℂ → ℂ) z := Q (comp f l) z + deriv (comp f l) z * h (comp f l z)

theorem comp_append : comp f (u ++ v) = comp f u ∘ comp f v := by
  induction u with
  | nil => rfl
  | cons i u ih => exact congrArg _ ih

theorem F_congr (h : ∀ t < n, v t = w t) : F f v n = F f w n := by grind

theorem F_succ : F f w (n + 1) = f (w n) ∘ F f w n := by
  rw [F, pre, List.ofFn_succ_last, List.reverse_append]
  rfl

theorem F_add k : F f w (k + n) = F f (sh n w) k ∘ F f w n := by
  induction k with
  | zero => aesop
  | succ k ih => rw [add_right_comm, F_succ, ih, F_succ]
                 rfl

/-- A fixed-point inequality. -/
theorem geo {δ : κ → ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (hB : ∀ k, δ k ≤ B)
    (h : ∀ k, ∃ k', δ k ≤ (1 - c) * ω + c * δ k') k : δ k ≤ ω := by
  have hb : BddAbove _ := ⟨B, forall_mem_range.2 hB⟩
  have : Nonempty κ := ⟨k⟩
  have : ⨆ k, δ k ≤ (1 - c) * ω + c * ⨆ k, δ k := ciSup_le fun k =>
    let ⟨k', h'⟩ := h k; h'.trans (by gcongr
                                      exact le_ciSup hb k')
  exact (le_ciSup hb k).trans (by nlinarith)

theorem agree n (v : ℕ → Fin N) : ∀ᶠ w in 𝓝 v, ∀ i < n, w i = v i :=
  (PiNat.isOpen_cylinder _ v n).mem_nhds (by simp)

/-- A system on `B_e` that is real on the reals and preserves `I`, with `m ≤ |f_i'| ≤ c < 1` and
distortion at most `(1 - c) K`. -/
structure Sys (f : Fin N → ℂ → ℂ) (e c K m : ℝ) : Prop where
  e0 : 0 < e
  m0 : 0 < m
  c1 : c < 1
  K0 : 0 ≤ K
  d i : AnalyticOnNhd ℂ (f i) (nbhd e)
  im i (x : ℝ) : ↑x ∈ nbhd e → (f i x).im = 0
  re i : ∀ x ∈ I, (f i x).re ∈ I
  b i : ∀ z ∈ nbhd e, m ≤ ‖deriv (f i) z‖ ∧ ‖deriv (f i) z‖ ≤ c ∧ ‖Q (f i) z‖ ≤ (1 - c) * K

theorem mem_nb (he : 0 < e) (hx : x ∈ I) : ↑x ∈ nbhd e :=
  ⟨x, hx, by simpa⟩

theorem le_sup (he : 0 < e) {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u (nbhd e)) (hx : x ∈ I) : ‖u x‖ ≤ ⨆ x : I, ‖u x‖ :=
  le_ciSup (f := fun x : I => ‖u x‖) (isCompact_range (hu.continuousOn.comp_continuous (by fun_prop)
    fun x => mem_nb he x.2).norm).bddAbove ⟨x, hx⟩

variable {f : Fin N → ℂ → ℂ} {e c K m : ℝ} (S : Sys f e c K m)
include S

theorem Sys.nb (hx : x ∈ I) : ↑x ∈ nbhd e :=
  mem_nb S.e0 hx

theorem Sys.z0 : 0 ∈ nbhd e := by simpa using S.nb I0

theorem Sys.c0 (i : Fin N) : 0 ≤ c :=
  (norm_nonneg _).trans (S.b i 0 S.z0).2.1

theorem Sys.ofReal i {x : ℝ} (hx : ↑x ∈ nbhd e) : f i x = (f i x).re :=
  Complex.ext rfl (S.im i x hx)

theorem Sys.mp : z ∈ nbhd e → f i z ∈ nbhd e :=
  fun ⟨x, hx, h⟩ => ⟨_, S.re i x hx, by
  have := nb_convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (S.d i z hz).differentiableAt)
    (fun z hz => (S.b i z hz).2.1) (S.nb hx) (by omega)
  rw [← S.ofReal i (S.nb hx)]
  nlinarith [S.c1, norm_nonneg (z - x)]⟩

theorem Sys.cp (hz : z ∈ nbhd e) : comp f l z ∈ nbhd e := by
  induction l with
  | nil => assumption
  | cons i l ih => exact S.mp ih

theorem Sys.an l : AnalyticOnNhd ℂ (comp f l) (nbhd e) := by
  induction l with
  | nil => exact analyticOnNhd_id
  | cons i l ih => exact (S.d i).comp ih fun _ => S.cp

theorem Sys.dc l (hz : z ∈ nbhd e) : m ^ l.length ≤ ‖deriv (comp f l) z‖ ∧ ‖deriv (comp f l) z‖ ≤ c ^ l.length := by
  induction l with
  | nil => simp [comp]
  | cons i l =>
    have h := S.cp (l := l) hz
    have := S.b i _ h
    have := S.m0
    rw [show comp f _ = f i ∘ comp f l from rfl, deriv_comp z (S.d i _ h).differentiableAt
      (S.an l z hz).differentiableAt, norm_mul, List.length_cons, pow_succ', pow_succ']
    bound

theorem Sys.dF n (hz : z ∈ nbhd e) : ‖deriv (F f w n) z‖ ≤ c ^ n := by simpa using (S.dc (pre w n).reverse hz).2

theorem Sys.ne l (hz : z ∈ nbhd e) : deriv (comp f l) z ≠ 0 :=
  norm_pos_iff.1 ((pow_pos S.m0 _).trans_le (S.dc l hz).1)

theorem Sys.n1 i (hz : z ∈ nbhd e) : deriv (f i) z ≠ 0 :=
  S.ne [i] hz

theorem Sys.Q_app u v (hz : z ∈ nbhd e) : Q (comp f (u ++ v)) z = C f v (Q (comp f u)) z :=
  have h := S.cp hz
  comp_append ▸ Q_comp (S.an u _ h) (S.an v z hz) (S.ne u h) (S.ne v hz)

theorem Sys.C_app u v h (hz : z ∈ nbhd e) : C f (u ++ v) h z = C f v (C f u h) z := by
  rw [C, S.Q_app _ _ hz, comp_append, deriv_comp _ (S.an _ _ (S.cp hz)).differentiableAt (S.an _ z hz).differentiableAt]
  grind

theorem Sys.Q_le l (hz : z ∈ nbhd e) : ‖Q (comp f l) z‖ ≤ K := by
  induction l using List.reverseRecOn generalizing z with
  | nil => simpa [comp, logDeriv_apply] using S.K0
  | append_singleton l i ih =>
    rw [S.Q_app l [i] hz]
    exact (norm_add_le_of_le (S.b i z hz).2.2 (norm_mul_le_of_le (S.b i z hz).2.1 (ih (S.mp hz)))).trans_eq (by ring)

/-- one more letter -/
theorem Sys.QF k (hz : z ∈ nbhd e) : Q (F f w (k + n)) z = Q (F f w n) z + deriv (F f w n) z * Q (F f (sh n w) k) (F f w n z) :=
  have h := S.cp hz
  F_add k ▸ Q_comp (S.an _ _ h) (S.an _ z hz) (S.ne _ h) (S.ne _ hz)

theorem Sys.tH w (hz : z ∈ nbhd e) : Tendsto (fun n => Q (F f w n) z) atTop (𝓝 (H f w z)) := by
  refine (Summable.tendsto_sum_tsum_nat (.of_norm_bounded ((summable_geometric_of_lt_one (S.c0 (w 0)) S.c1).mul_left
    _) fun n => norm_mul_le_of_le (S.b _ _ (S.cp hz)).2.2 (S.dF n hz))).congr fun n => ?_
  induction n with
  | zero => simp [ comp, logDeriv_apply]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, F_succ, Q_comp (S.d _ _ (S.cp hz)) (S.an _ z hz) (S.n1 _ (S.cp hz)) (S.ne _ hz), mul_comm]

theorem Sys.H_le w (hz : z ∈ nbhd e) : ‖H f w z‖ ≤ K :=
  le_of_tendsto (S.tH w hz).norm (.of_forall fun _ => S.Q_le _ hz)

/-- cocycle identity -/
theorem Sys.coc w n (hz : z ∈ nbhd e) : H f w z = C f (pre w n).reverse (H f (sh n w)) z :=
  tendsto_nhds_unique ((S.tH w hz).comp (tendsto_add_atTop_nat n))
    ((((S.tH _ (S.cp hz)).const_mul _).const_add _).congr fun k => (S.QF k hz).symm)

theorem Sys.cv {v : ι → ℕ → Fin N} (hv : Tendsto v L (𝓝 w)) (hq : Tendsto q L atTop) :
    TendstoUniformlyOn (fun k => Q (F f (v k) (q k))) (H f w) L (nbhd e) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨r, hr⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (S.c0 (w 0)) S.c1).mul_const
    (K + K)).eventually_lt_const (by simpa)).exists
  filter_upwards [hv.eventually (agree r w), hq.eventually_ge_atTop r] with k h1 h2 z hz
  obtain ⟨s, h2⟩ := Nat.exists_eq_add_of_le' h2
  rw [S.coc w r hz, h2, S.QF s hz, F_congr h1, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub]
  exact (norm_mul_le_of_le (S.dF r hz) (norm_sub_le_of_le (S.H_le _ (S.cp hz)) (S.Q_le _ (S.cp hz)))).trans_lt hr

theorem Sys.anQ l : AnalyticOnNhd ℂ (Q (comp f l)) (nbhd e) :=
  (S.an l).deriv.deriv.div (S.an l).deriv fun _ => S.ne l

theorem Sys.anC l (h : AnalyticOnNhd ℂ g (nbhd e)) : AnalyticOnNhd ℂ (C f l g) (nbhd e) :=
  (S.anQ l).add ((S.an l).deriv.mul (h.comp (S.an l) fun _ => S.cp))

theorem Sys.anH w : AnalyticOnNhd ℂ (H f w) (nbhd e) :=
  ((S.cv tendsto_const_nhds tendsto_id).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ => (S.anQ _).differentiableOn) nb_open).analyticOnNhd nb_open

/-- identity theorem along `f_l` -/
theorem Sys.ident {D : ℂ → ℂ} (hD : AnalyticOnNhd ℂ D (nbhd e)) l (h : ∀ x ∈ I, D (comp f l x) = 0) : ∀ z ∈ nbhd e, D z = 0 := by
  refine hD.eqOn_zero_of_preconnected_of_frequently_eq_zero nb_convex.isPreconnected (S.cp S.z0)
    ((HasDerivAt.comp_ofReal (S.an l 0 S.z0).differentiableAt.hasDerivAt).tendsto_nhdsNE (S.ne l S.z0)
      |>.frequently (.filter_mono (Eventually.frequently ?_) (nhdsGT_le_nhdsNE 0)))
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx using h x (Ioo_subset_Icc_self hx)

omit S in
theorem rd {u : ℂ → ℂ} {ρ : ℝ → ℝ} (hu : AnalyticOnNhd ℂ u (nbhd e)) (h : ∀ t : ℝ, ↑t ∈ nbhd e → u t = ρ t)
    (t : ℝ) (ht : ↑t ∈ nbhd e) : deriv u t = deriv ρ t := by
  have h1 := (hu t ht).differentiableAt.hasDerivAt
  have h2 : ∀ᶠ s : ℝ in 𝓝 t, u s = ρ s := by
    filter_upwards [(nb_open.preimage Complex.continuous_ofReal).mem_nhds ht] using h
  have h3 : HasDerivAt ρ (deriv u t).re t := h1.real_of_complex.congr_of_eventuallyEq (h2.mono fun hs => by simp_all)
  rw [h3.deriv]
  exact h1.comp_ofReal.unique (h3.ofReal_comp.congr_of_eventuallyEq h2)

/-- real compositions -/
abbrev R (f : Fin N → ℂ → ℂ) := realComp fun i x => (f i x).re

theorem Sys.rI l (hx : x ∈ I) : R f l x ∈ I := by
  induction l with
  | nil => assumption
  | cons i l ih => exact S.re i _ ih

theorem Sys.rl l (t : ℝ) (ht : ↑t ∈ nbhd e) : comp f l t = R f l t := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg _ ih).trans (S.ofReal i (ih ▸ S.cp ht))

theorem Sys.lip l (hz : z ∈ nbhd e) (hw : w ∈ nbhd e) : ‖comp f l z - comp f l w‖ ≤ c ^ l.length * ‖z - w‖ :=
  nb_convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (S.an l z hz).differentiableAt)
    (fun _ hz => (S.dc l hz).2) hw hz

theorem Sys.cls l (hl : l ≠ []) : InClass (e / 2) (comp f l) := by
  have he := half_pos S.e0
  have h0 := S.c0 (l.head hl)
  have hc := pow_lt_one₀ h0 S.c1 (mt List.length_eq_zero_iff.1 hl)
  have h2 := nb_mono (by linarith : 2 * (e / 2) ≤ e)
  have h := cl_sub he (half_lt_self S.e0)
  refine ⟨(S.an l).differentiableOn.mono h2, fun x hx => by simp [S.rl l x (h2 hx)], fun x hx => by simpa [S.rl l x (S.nb hx)] using S.rI l hx,
    fun z hz => ?_, fun z hz => S.ne l (h hz), fun z hz => (S.dc l (h hz)).2.trans_lt hc⟩
  obtain ⟨x, hx, h'⟩ := cl_nb he hz
  refine ⟨_, S.rI l hx, ?_⟩
  rw [← S.rl l x (S.nb hx)]
  nlinarith [S.lip l (h hz) (S.nb hx), pow_nonneg h0 l.length]

omit S
/-- Uniform constants from compactness of `cl B_e`. -/
theorem exSys' (he : 0 < e) (h : e < r) (hd : ∀ i, AnalyticOnNhd ℂ (f i) (nbhd r))
    (im : ∀ i, ∀ x : ℝ, ↑x ∈ nbhd r → (f i x).im = 0) (re : ∀ i, ∀ x ∈ I, (f i x).re ∈ I)
    (h1 : ∀ i, ∀ z ∈ closure (nbhd e), deriv (f i) z ≠ 0 ∧ ‖deriv (f i) z‖ < 1) :
    ∃ c K m, Sys f e c K m := by
  have hm := nb_mono h.le
  obtain ⟨m, m0, h⟩ := (isCompact_univ.prod (by
    rw [nb_eq, closure_thickening he]
    exact (isCompact_Icc.image Complex.continuous_ofReal).cthickening : IsCompact (closure (nbhd e)))).exists_forall_le' (a := 0)
    (f := fun p : Fin N × ℂ => min (min ‖deriv (f p.1) p.2‖ (1 - ‖deriv (f p.1) p.2‖)) (1 + ‖Q (f p.1) p.2‖)⁻¹)
    (continuousOn_prod_of_discrete_left.2 fun i z hz => ContinuousAt.continuousWithinAt (by
      have h2 := (hd i z (cl_sub he h hz.2)).deriv
      have h3 := (h2.deriv.div h2 (h1 i z hz.2).1).continuousAt.norm
      have h2 := h2.continuousAt.norm
      exact (h2.min (h2.const_sub 1)).min ((h3.const_add 1).inv₀ (by positivity))))
    fun p hp => by
      have := h1 p.1 p.2 hp.2
      exact lt_min (lt_min (norm_pos_iff.2 this.1) (sub_pos.2 this.2)) (by positivity)
  refine ⟨1 - m, m⁻¹ * m⁻¹, m, he, m0, by linarith, by positivity, fun i => (hd i).mono hm, fun i x hx => im i x (hm hx), re, fun i z hz => ?_⟩
  have h := h (i, z) ⟨trivial, subset_closure hz⟩
  simp at h
  refine ⟨h.1.1, by linarith, ?_⟩
  have := (le_inv_comm₀ m0 (by positivity)).1 h.2
  field_simp at this ⊢
  nlinarith

theorem exSys (he : 0 < e) (hf : ∀ i, InClass e (f i)) : ∃ c K m, Sys f e c K m :=
  exSys' he (by linarith) (fun i => (hf i).1.analyticOnNhd nb_open) (fun i => (hf i).2) (fun i => (hf i).3)
    fun i z hz => ⟨(hf i).5 z hz, (hf i).6 z hz⟩
