module

public import AnalyticESC.Projection

@[expose] public section

/-!
# Exponential separation via the dual projections
-/

noncomputable section
open Challenge Set Filter Topology Metric
namespace AnalyticESC

/-!
## Propagation of super-exponential smallness

On intervals of at least exponential length we can take any fixed number of derivatives
without losing super-exponential smallness. Cauchy's estimate supplies all the uniform
bounds from a single bound in a complex neighbourhood.
-/

/-- First-order Taylor estimate: apply the mean value inequality to `f(t) + (y-t) f'(t)`. -/
private lemma small_step {f : ℂ → ℂ} {a b r M : ℝ} (hr : 0 < r) (hl : 2*r ≤ b-a)
    (hf : ∀ x ∈ Icc a b, AnalyticAt ℂ f x)
    (hd : ∀ x ∈ Icc a b, ‖deriv (deriv f) x‖ ≤ M)
    (h : ∀ x ∈ Icc a b, ‖f x‖ ≤ r^2) x (hx : x ∈ Icc a b) :
    ‖deriv f x‖ ≤ (2+M)*r := by
  obtain ⟨y,hy,e⟩ : ∃ y ∈ Icc a b, |y-x| = r := by
    by_cases x-r < a <;> [use x+r; use x-r] <;> grind [abs_eq_max_neg]
  have hs := uIcc_subset_Icc hx hy
  have key := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht =>
    let a := hf t (hs ht)
    (a.differentiableAt.hasDerivAt.comp_ofReal.add (((hasDerivAt_id' t).const_sub y).smul
      a.deriv.differentiableAt.hasDerivAt.comp_ofReal)).hasDerivWithinAt) (C := r*M) (fun t ht => ?_) left_mem_uIcc right_mem_uIcc
  · simp [sub_add_eq_sub_sub] at key
    have h' := (norm_le_norm_add_norm_sub ..).trans (add_le_add (norm_sub_le_of_le (h _ hy) (h _ hx)) key)
    simp [← Complex.ofReal_sub,e] at h'
    nlinarith
  · simp [-Complex.ofReal_sub]
    grw [abs_sub_right_of_mem_uIcc ht,e,hd _ (hs ht)]

abbrev L := Ultrafilter.of (atTop : Filter ℕ)

lemma along : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

lemma compact_limit {X : Type} [TopologicalSpace X] [CompactSpace X]
    (u : ℕ → X) : ∃ x, Tendsto u L (𝓝 x) :=
  ⟨_, (L.map u).le_nhds_lim⟩

variable {N : ℕ}

structure Window (Φ : IFS N) where
  n : ℕ → ℕ
  large : Tendsto n L atTop
  p : ℕ → I
  q : ℕ → I
  size : ∀ k, Φ.cmin ^ n k ≤ (q k : ℝ) - p k

namespace Window

variable {Φ : IFS N} (J : Window Φ)

lemma sub k : Icc (J.p k : ℝ) (J.q k) ⊆ I := Icc_subset_Icc (J.p k).2.1 (J.q k).2.2

lemma shrink {a b : ℝ} (ha : 0 < a) (h : a < b) (M : ℝ) :
    ∀ᶠ k in L, M*a^(J.n k) ≤ b^(J.n k) := by
  simp_rw [← le_div_iff₀ (pow_pos ha _), ← div_pow]
  exact ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr h)).comp J.large).eventually_ge_atTop _

def Tiny (f : ℕ → ℂ → ℂ) := ∀ c > (0 : ℝ), ∀ᶠ k in L,
  ∀ x ∈ Icc (J.p k : ℝ) (J.q k), ‖f k x‖ ≤ c ^ J.n k

lemma jets {f : ℕ → ℂ → ℂ} (a : ∀ k, AnalyticOnNhd ℂ (f k) Φ.tube)
    {R : ℝ} (hb : ∀ k, ∀ z ∈ Φ.tube, ‖f k z‖ ≤ R) (h : J.Tiny f) (r : ℕ) :
    J.Tiny (deriv^[r] ∘ f) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro c hc
    let M := (r+2).factorial * R / (Φ.ε/2)^(r+2)
    obtain ⟨t,ht,hb'⟩ := exists_between (lt_min Φ.cmin_pos hc)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
    filter_upwards [ih (t^2) (by positivity), J.shrink ht h₁ 2, J.shrink ht h₂ (2+M)] with k hk hl hu x hx
    rw [Function.comp_apply, Function.iterate_succ_apply']
    refine (small_step (pow_pos ht _) (hl.trans (J.size k)) ?_ ?_ ?_ _ hx).trans hu
    · exact fun y hy => ((a k).iterated_deriv r) _ (Φ.mem (J.sub k hy))
    · intro y hy
      have b : closedBall (y : ℂ) (Φ.ε/2) ⊆ Φ.tube :=
        (closedBall_subset_ball (half_lt_self Φ.ε_pos)).trans (ballB (J.sub k hy))
      simpa only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply'] using!
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (r+2) (half_pos Φ.ε_pos)
          ((a k).differentiableOn.diffContOnCl_ball b) (fun _ hz =>
            hb _ _ (b (sphere_subset_closedBall hz)))
    · intro y hy
      simpa only [← pow_mul, Nat.mul_comm 2] using! hk y hy

end Window

/-!
## The separation implication

Strip the common suffix of a close pair, but also put the same long word on the **left**
of both compositions. This preserves closeness while ensuring the two reversed words tend
(subsequentially) to infinite addresses, even for exact overlaps. There is just one limit
argument, independent of the length of the common suffix.
-/

namespace IFS

variable (Φ : IFS N)

/-- Disjoint first-letter images for the coding by dual projections. -/
def Apart := ¬ ∃ p : Addr N × Addr N, p.1 0 ≠ p.2 0 ∧ EqI (Φ.H p.1) (Φ.H p.2)

lemma image_interval w : ∃ p q : I,
    Φ.cmin ^ w.length ≤ (q:ℝ) - p ∧ Icc (p : ℝ) q ⊆ Φ.R w '' I := by
  have a := (Φ.analyticR w).continuousOn
  have him := (isPreconnected_Icc.image _ a).ordConnected.uIcc_subset
    (mem_image_of_mem _ unitInterval.zero_mem) (mem_image_of_mem _ unitInterval.one_mem)
  have hI := him.trans (Φ.toI w).image_subset
  refine ⟨⟨_,hI (left_mem_Icc.mpr inf_le_sup)⟩, ⟨_,hI (right_mem_Icc.mpr inf_le_sup)⟩, ?_, him⟩
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one a
    (fun _ h => Φ.hasR w (Ioo_subset_Icc_self h))
  replace hx : x ∈ I := Ioo_subset_Icc_self hx
  have h := (Φ.bounds w (Φ.mem hx)).1
  rw [← Φ.realD_norm _ hx, e, sub_zero, div_one] at h
  exact h.trans_eq (max_sub_min_eq_abs ..).symm

private lemma decomp {u v : Word N} (hl : u.length = v.length) (hn : u ≠ v) :
    ∃ p i j a b, i ≠ j ∧ u = p ++ i :: a ∧ v = p ++ j :: b := by
  replace hn := (List.Lex.ne_iff hl.le).mpr hn
  induction hn with
  | nil => simp at hl
  | rel e => exact ⟨[],by simpa using e⟩
  | @cons i _ _ _ ih =>
    obtain ⟨p,h⟩ := ih (Nat.succ.inj hl)
    exact ⟨i::p,by simpa using h⟩

private lemma counter (h : ¬ SESC Φ.f) (k : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ (m : ℕ) (u v : Addr N) (p q : I), k < m ∧ u 0 ≠ v 0 ∧
      Φ.cmin^m ≤ (q:ℝ) - p ∧ ∀ x ∈ Icc (p : ℝ) q,
        ‖Φ.comp (front u m).reverse x - Φ.comp (front v m).reverse x‖ ≤ t^m := by
  unfold SESC at h
  push Not at h
  obtain ⟨n,u,v,hne,hlt⟩ := h _ (pow_pos ht (k+2))
  obtain ⟨w,i,j,a,b,hij,h₁,h₂⟩ := decomp (by simp) (List.reverse_injective.ne (List.ofFn_injective.ne hne))
  have hn := congrArg List.length h₁; have hn' := congrArg List.length h₂
  simp at hn hn'
  let l := List.replicate (k+n) i
  let A := i :: a ++ l
  let B := j :: b ++ l
  have he : A.length = B.length := by simp [A,B]; omega
  obtain ⟨p,q,hp,hI⟩ := Φ.image_interval w.reverse
  let pad (v : Word N) (r : ℕ) := v.getD r i
  have fr v : front (pad v) v.length = v := by simp [pad]
  refine ⟨A.length,pad A,pad B,p,q,?_,hij,?_,?_⟩
  · simp [A,l]; omega
  · exact (pow_le_pow_of_le_one Φ.cmin_pos.le Φ.cmin_le_one
      (by simp [A,l]; omega)).trans hp
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hI hx
  have hxy : ‖Φ.comp (List.ofFn u) y - Φ.comp (List.ofFn v) y‖ ≤ t^A.length := by
    refine le_trans (le_sup (Φ.contI ((Φ.hol _).sub (Φ.hol _))).norm ⟨y,hy⟩) (hlt.le.trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ht.le ht' (by simp [A,l]; nlinarith)
  rw [fr, he, fr, ← he, ← Φ.real w.reverse hy]
  have hL := Φ.lipC l.reverse (Φ.maps (List.ofFn u) (Φ.mem hy)) (Φ.maps (List.ofFn v) (Φ.mem hy))
  rw [List.reverse_eq_iff] at h₁ h₂
  simpa [h₁, h₂, A, B, comp_append] using hL.trans ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ Φ.cmax_nonneg Φ.cmax_lt_one.le)).trans hxy)

/-- Only separation of infinite addresses with different first letters is needed. -/
theorem sesc (hs : Φ.Apart) : SESC Φ.f := by
  by_contra h
  obtain ⟨t,-,ht,ht0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0:ℝ) < 1)
  choose n a b p q hn hne hp hclose using
    fun k => Φ.counter h k (ht k).1 (ht k).2.le
  let J : Window Φ := ⟨n, tendsto_atTop_mono (fun k => (hn k).le) (tendsto_id.mono_left along),
    p,q,hp⟩
  let words (a : ℕ → Addr N) k := (front (a k) (J.n k)).reverse
  have sm : J.Tiny (Φ.comp ∘ words a - Φ.comp ∘ words b) := by
    intro c hc
    filter_upwards [(ht0.mono_left along).eventually_le_const hc] with k hk x hx
    exact (hclose k _ hx).trans (pow_le_pow_left₀ (ht k).1.le hk _)
  obtain ⟨u,hu⟩ := compact_limit a
  obtain ⟨v,hv⟩ := compact_limit b
  obtain ⟨x,hx⟩ := compact_limit J.p
  obtain ⟨k,ha,hb⟩ := ((ev_letter hu 0).and (ev_letter hv 0)).exists
  refine hs ⟨(u,v),by simpa [ha,hb] using hne k,?_⟩
  obtain ⟨C,-,hD,hH⟩ := Φ.boundDH
  let F a := Φ.D ∘ words a
  have tiny : J.Tiny (F a - F b) := by
    obtain ⟨R,hR⟩ := (compactB Φ.ε).isBounded.exists_norm_le
    have bd v z (hz : z ∈ Φ.tube) := hR _ (subset_closure (Φ.maps v hz))
    have j := J.jets (fun _ => (Φ.hol _).sub (Φ.hol _))
      (fun _ z hz => norm_sub_le_of_le (bd _ z hz) (bd _ z hz)) sm
    intro c hc
    obtain ⟨t,ht,ht'⟩ := exists_between (mul_pos hc Φ.cmin_pos)
    filter_upwards [j 1 t ht, j 2 t ht, J.shrink ht ht' (1+C)] with k hj hk hC' x hx
    have hz := Φ.mem (J.sub k hx)
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (Φ.nz (words a k) hz))
    rw [← norm_mul]
    refine le_trans ?_ (hC'.trans (by rw [mul_pow]; gcongr; simpa [words] using (Φ.bounds (words a k) hz).1))
    rw [one_add_mul]
    convert! norm_sub_le_of_le (hk x hx) (norm_mul_le_of_le (hD (words b k) _ hz) (hj x hx)) using 2
    simp only [← iteratedDeriv_eq_iterate,Function.comp_apply,iteratedDeriv_sub (Φ.hol (words a k) _ hz).contDiffAt
      (Φ.hol (words b k) _ hz).contDiffAt]
    simp [F,D,iteratedDeriv_eq_iterate]
    field_simp [Φ.nz (words a k) hz, Φ.nz (words b k) hz]
    ring
  have lim {w a} (ha : Tendsto a L (𝓝 w)) :
      TendstoLocallyUniformlyOn (F a) (Φ.H w) L Φ.tube := by
    refine (Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_).tendstoLocallyUniformlyOn
    obtain ⟨n,hn⟩ := ((Φ.decay.const_mul
      (C+C)).eventually_lt_const (show (C+C)*0 < δ by simpa)).exists
    filter_upwards [ev_front ha n, J.large.eventually_ge_atTop n] with k hk hnk y hy
    dsimp [F,words]
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hnk
    rw [dist_eq_norm,hj,front_add,hk,
      List.reverse_append,Φ.D_add _ _ hy,Φ.splitH w n hy,T,T,add_sub_add_left_eq_sub,← sub_mul]
    exact lt_of_le_of_lt (norm_mul_le_of_le (norm_sub_le_of_le (hH _ _ (Φ.maps _ hy)) (hD _ _ (Φ.maps _ hy)))
      (by simpa using (Φ.bounds (front w n).reverse hy).2)) hn
  have hol := (Φ.series u).1.sub (Φ.series v).1
  have app k : AnalyticOnNhd ℂ ((F a - F b) k) Φ.tube := (Φ.holD _).sub (Φ.holD _)
  -- The limiting difference has infinite order at x, so vanishes on the whole tube.
  have z := Φ.mem x.2
  refine fun y => sub_eq_zero.mp (hol.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_nbhd Φ.ε).isPreconnected z (analyticOrderAt_eq_top.mp ?_) (Φ.mem y.2))
  simp_rw [ENat.eq_top_iff_forall_ge, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hol _ z),
    iteratedDeriv_eq_iterate]
  rintro _ r -
  have ht : TendstoLocallyUniformlyOn (deriv^[r] ∘ (F a - F b)) (deriv^[r] (Φ.H u - Φ.H v)) L Φ.tube := by
    induction r with
    | zero => exact (lim hu).sub (lim hv)
    | succ r ih =>
      rw [Function.iterate_succ']
      exact ih.deriv (.of_forall fun k => ((app k).iterated_deriv r).differentiableOn) (isOpen_nbhd _)
  apply tendsto_nhds_unique (ht.tendsto_comp ((hol.iterated_deriv r).continuousOn _ z) z
    (g := fun k => (J.p k : ℂ)) (by rw [(isOpen_nbhd _).nhdsWithin_eq z]; exact (tendsto_subtype_rng.mp hx).ofReal))
  refine squeeze_zero_norm' ?_ (Φ.decay.comp J.large)
  have j := J.jets app (fun k _ hz => norm_sub_le_of_le (hD _ _ hz) (hD _ _ hz)) tiny r
  filter_upwards [j _ (Φ.posC (u 0).pos)] with i hi
  exact hi _ (left_mem_Icc.mpr (sub_nonneg.mp ((pow_nonneg Φ.cmin_pos.le _).trans (hp i))))

/-! ## Separation by the first term of the dual series (Proposition 1.8)
-/

lemma criterion {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i, ∀ x : I, ‖Φ.D [i] x‖ ≤ M)
    (hs : ∀ i j, i ≠ j → ∃ x : I,
      2*M*Φ.cmax/(1-Φ.cmax) < ‖Φ.D [i] x - Φ.D [j] x‖) :
    SESC Φ.f ∧ (∀ u v : Word N, u.length = v.length → EqI (Φ.D u.reverse) (Φ.D v.reverse) → u = v) ∧
    (∀ u v : Addr N, EqI (Φ.H u) (Φ.H v) → u = v) := by
  let K := M / (1-Φ.cmax)
  let Ok (f : ℂ → ℂ) := AnalyticOnNhd ℂ f Φ.tube ∧ ∀ x : I, ‖f x‖ ≤ K
  have fd v : Ok (Φ.D v) := by
    refine ⟨Φ.holD v,fun x => ?_⟩
    apply Φ.boundD hM v (Φ.mem x.2)
    intro i w
    rw [Φ.real w x.2]
    exact hb i ⟨_, Φ.toI w x.2⟩
  have inf u : Ok (Φ.H u) := ⟨(Φ.series u).1,fun x =>
    le_of_tendsto (Φ.limD _ (Φ.mem x.2)).norm (.of_forall fun _ => (fd _).2 x)⟩
  -- A coincidence determines both the initial letter and the whole analytic tail.
  have peel i j {g h} (ag : Ok g) (ah : Ok h)
      (e : EqI (Φ.T [i] g) (Φ.T [j] h)) : i = j ∧ EqI g h := by
    unfold EqI T at e
    have ij : i = j := by
      by_contra hij
      obtain ⟨x,hx⟩ := hs i j hij
      have b i {f} (hf : Ok f) :
          ‖f (Φ.comp [i] x) * deriv (Φ.f i) x‖ ≤ K * Φ.cmax := by
        apply norm_mul_le_of_le _ ((Φ.letter i (Φ.mem x.2)).2)
        rw [Φ.real [i] x.2]; exact hf.2 ⟨_, Φ.toI [i] x.2⟩
      apply hx.not_ge
      rw [sub_eq_sub_iff_add_eq_add.mpr ((e x).trans (add_comm ..))]
      exact (norm_sub_le_of_le (b j ah) (b i ag)).trans_eq (by unfold K; ring)
    subst j
    refine ⟨rfl, ?_⟩
    obtain ⟨p,q,hp,him⟩ := Φ.image_interval [i]
    apply Φ.agree ag.1 ah.1 p.2 (sub_pos.mp ((pow_pos Φ.cmin_pos _).trans_le hp))
    intro z hz
    obtain ⟨t,ht,rfl⟩ := him (Ioo_subset_Icc_self hz)
    rw [← Φ.real _ ht]
    exact mul_right_cancel₀ (Φ.nz [i] (Φ.mem ht)) (add_left_cancel (e ⟨t,ht⟩))
  have hi : ∀ u v : Addr N, EqI (Φ.H u) (Φ.H v) → u = v := by
    intro u v e
    funext n
    induction n generalizing u v with
    | _ =>
      obtain ⟨h₀,h⟩ := peel (u 0) (v 0) (inf (shift u 1)) (inf (shift v 1))
        (fun x => (Φ.splitH u 1 (Φ.mem x.2)).symm.trans
          ((e x).trans (Φ.splitH v 1 (Φ.mem x.2))))
      first | exact h₀ | apply_assumption; exact h
  refine ⟨Φ.sesc (by rintro ⟨_,e,h⟩; exact e (congrFun (hi _ _ h) 0)), ?_, hi⟩
  intro u
  induction u with
  | nil => grind
  | cons i u ih =>
    rintro (_|⟨j,v⟩) he eq
    · simp at he
    obtain ⟨rfl,e⟩ := peel i j (fd u.reverse) (fd v.reverse) (fun x => by
      simpa only [List.reverse_cons, Φ.D_add _ _ (Φ.mem x.2)] using! eq x)
    rw [ih v (Nat.succ.inj he) e]

lemma positive {g h : ℂ → ℂ} (ag : AnalyticOnNhd ℂ g Φ.tube) (ah : AnalyticOnNhd ℂ h Φ.tube)
    (ne : ¬EqI g h) : 0 < ⨆ x : I, ‖g x - h x‖ := by
  by_contra! h
  exact ne fun x => sub_eq_zero.mp (norm_le_zero_iff.mp ((le_sup (Φ.contI (ag.sub ah)).norm x).trans h))

end IFS
end AnalyticESC
