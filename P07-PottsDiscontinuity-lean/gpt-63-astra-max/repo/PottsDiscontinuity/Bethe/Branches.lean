module

public import PottsDiscontinuity.AnalyticTools.Continuity
public import PottsDiscontinuity.Bethe.Counting

@[expose] public section
noncomputable section
namespace PottsDiscontinuity.Bethe
open Real Finset Filter Topology Set
open scoped Classical

variable {n N r : ℕ} {t T C δ : ℝ} {x : Fin n → ℝ}

/-- In rapidity coordinates the kernel contributes a positive semidefinite matrix. -/
lemma kernel_posSemidef (ht : 0 ≤ t) (ht' : t < 1) (x v : Fin n → ℝ) :
    0 ≤ ∑ i, v i * ∑ j, kernel t (x i - x j) * v j := by
  have h (f : Fin n → ℝ) : 0 ≤ ∑ i, v i * ∑ j, cos (f i - f j) * v j := by
    simp only [cos_sub, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, mul_add]
    simp_rw [← mul_assoc]
    rw [← sum_mul,← sum_mul]
    simpa [sq,mul_comm] using add_nonneg (sq_nonneg (∑ i, v i * cos (f i))) (sq_nonneg (∑ i, v i * sin (f i)))
  have hh := hasSum_sum (s:=univ) fun i _ =>
    (hasSum_sum (s:=univ) fun j _ => (kernel_series (t:=t) (by rwa [abs_of_nonneg ht]) (x i-x j)).mul_right (v j)).mul_left (v i)
  have hs : 0 ≤ ∑ i, v i * ∑ j, (kernel t (x i - x j)-1)*v j := by
    apply hh.nonneg
    intro k
    simpa only [mul_sub, mul_assoc,← mul_sum,mul_left_comm (v _) 2,mul_left_comm (v _) (t^(k+1))] using
      mul_nonneg (show 0 ≤ 2*t^(k+1) by positivity) (h (fun i => ↑(k+1:ℕ) * x i))
  simp only [sub_mul,one_mul,sum_sub_distrib,mul_sub,← sum_mul] at hs
  linarith [sq_nonneg (∑ j, v j)]

lemma residual_analytic (ht : |t| < 1) (N : ℕ) (x : Fin n → ℝ) :
    AnalyticAt ℝ (Function.uncurry (residual (n:=n) N)) (t,x) := by
  have he (i : Fin n) : AnalyticAt ℝ (fun z : ℝ × (Fin n → ℝ) => z.2 i) (t,x) :=
    ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  apply AnalyticAt.pi
  intro i
  exact ((analyticAt_const.mul (twist_analytic analyticAt_fst (he i) ht)).sub
    (Finset.analyticAt_fun_sum _ fun j _ => twist_analytic (analyticAt_fst.pow 2)
      ((he i).sub (he j)) (sq_param ht))).sub analyticAt_const

lemma residual_regular (h : Fit N n r) (ht : 0 ≤ t) (ht' : t < 1)
    (hp : ∀ i, 0 < slopeMap N x t (x i)) :
    ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      (fderiv ℝ (Function.uncurry (residual (n:=n) N)) (t,x)).comp
      (ContinuousLinearMap.inr ℝ ℝ _) = (e : _ →L[ℝ] _) := by
  let J := (fderiv ℝ (Function.uncurry (residual (n:=n) N)) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ _)
  suffices hi : Function.Injective J.toLinearMap by
    exact ⟨ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩
  apply (injective_iff_map_eq_zero J).mpr
  intro v hv
  let X (y : ℝ) i := x i + y * v i
  have hX (i) : HasDerivAt (fun y => X y i) (v i) 0 := by
    simpa [X] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
  have hf : HasDerivAt (fun y => (t,X y)) (0,v) 0 := (hasDerivAt_const 0 t).prodMk (hasDerivAt_pi.mpr hX)
  have h0 : X 0 = x := by ext; simp [X]
  have hJ : HasDerivAt (fun y => residual N t (X y)) (J v) 0 := by
    have ha := (residual_analytic (show |t| < 1 by rwa [abs_of_nonneg ht]) N x).differentiableAt.hasFDerivAt
    rw [← h0] at ha
    have hu := ha.comp_hasDerivAt 0 hf
    rw [h0] at hu
    exact hu
  have hD (i) : (↑(N-n:ℕ):ℝ) * slopeMap N x t (x i) * v i +
      ∑ j, kernel (t^2) (x i - x j)*v j = 0 := by
    have hd := hasDerivAt_pi.mp hJ i
    have h1 := twist_deriv ht ht' (x i)
    have h2 : HasDerivAt (fun y => ∑ j, twist (t^2) (X y i-X y j))
        (∑ j, kernel (t^2) (x i - x j) * (v i - v j)) 0 := by
      refine HasDerivAt.fun_sum (fun j _ => ?_)
      exact (twist_deriv (sq_nonneg _) (pow_lt_one₀ ht ht' (by decide)) _).comp 0 ((hX i).sub (hX j)) |>.congr_deriv
        (by simp [h0])
    have h3 : HasDerivAt (fun y => twist t (X y i)) (kernel t (x i)*v i) 0 := by
      rw [← h0] at h1
      exact (h1.comp 0 (hX i)).congr_deriv (by rw [h0])
    have he := hd.unique (((h3.const_mul (N:ℝ)).sub h2).sub_const (2*π*discreteBetheIndex n i))
    rw [hv,Pi.zero_apply] at he
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at he
    unfold slopeMap superpose
    rw [mul_div_cancel₀ _ h.mpos.ne']
    linarith
  have hs := kernel_posSemidef (sq_nonneg t) (pow_lt_one₀ ht ht' (by decide)) x v
  have hq (i) := mul_nonneg (mul_pos h.mpos (hp i)).le (sq_nonneg (v i))
  have hz : ∑ i, (↑(N-n:ℕ):ℝ) * slopeMap N x t (x i) * (v i)^2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg (fun i _ => hq i))
    rw [← add_le_add_iff_right (∑ i, v i * ∑ j, kernel (t^2) (x i - x j)*v j),← sum_add_distrib,zero_add]
    apply le_trans _ hs
    exact sum_nonpos (fun i _ => by linarith [congrArg (v i * ·) (hD i)])
  funext i
  have hv := (sum_eq_zero_iff_of_nonneg (fun i _ => hq i)).mp hz i (mem_univ _)
  simpa [(mul_pos h.mpos (hp i)).ne'] using hv

/-- Local analytic sections of a compact relation continue uniquely along the
interval, starting from a single point in the initial fiber. -/
theorem continue_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 < T) {R : ℝ → E → Prop}
    (hc : IsCompact {p : ℝ × E | p.1 ∈ Icc 0 T ∧ R p.1 p.2})
    (h0 : ∃! x, R 0 x)
    (hl : ∀ t ∈ Icc 0 T, ∀ x, R t x → ∃ φ : ℝ → E, φ t = x ∧ AnalyticAt ℝ φ t ∧
      (∀ᶠ s in 𝓝[Icc 0 T] t, R s (φ s)) ∧
      ∃ W : Set (ℝ × E), IsOpen W ∧ (t,x) ∈ W ∧ ∀ s y, (s,y) ∈ W → R s y → y = φ s) :
    ∃ X : ℝ → E, (∀ t ∈ Icc 0 T, R t (X t)) ∧ AnalyticOnNhd ℝ X (Ioo 0 T) ∧
      ContinuousWithinAt X (Icc 0 T) 0 := by
  let U t := ∃! x, R t x
  have hu (t) (ht : t ∈ Icc 0 T) : ∀ᶠ s in 𝓝[Icc 0 T] t, U t ↔ U s := by
    by_cases h : U t
    · obtain ⟨x,hx,huni⟩ := h
      obtain ⟨φ,hφ,_,hr,W,ho,hm,hw⟩ := hl t ht x hx
      have ha : t ∉ Prod.fst '' ({p : ℝ × E | p.1 ∈ Icc 0 T ∧ R p.1 p.2} ∩ Wᶜ) := by
        rintro ⟨⟨s,y⟩,⟨⟨_,hy⟩,he⟩,rfl⟩
        exact he (huni y hy ▸ hm)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (((hc.inter_right ho.isClosed_compl).image continuous_fst).isClosed.isOpen_compl.mem_nhds ha
        ), self_mem_nhdsWithin, hr] with s hs hi he
      exact iff_of_true ⟨x,hx,huni⟩ ⟨φ s,he,fun y hy => hw _ _ (by
        by_contra hn;exact hs ⟨(s,y),⟨⟨hi,hy⟩,hn⟩,rfl⟩) hy⟩
    by_cases hx : ∃ x, R t x
    · obtain ⟨x,hx⟩ := hx
      have h' : ¬∀ y, R t y → y = x := fun hn => h ⟨x,hx,hn⟩
      push Not at h'
      obtain ⟨y,hy,he⟩ := h'
      obtain ⟨φ,hφ,hp,hr,_⟩ := hl t ht x hx
      obtain ⟨ψ,hψ,hq,hs,_⟩ := hl t ht y hy
      have hn := (hq.continuousAt.ne_iff_eventually_ne hp.continuousAt).mp (by rwa [hψ,hφ])
      filter_upwards [hr,hs,hn.filter_mono nhdsWithin_le_nhds] with s hp hq hn
      exact iff_of_false h (fun h' => hn (h'.unique hq hp))
    have ha : t ∉ Prod.fst '' {p : ℝ × E | p.1 ∈ Icc 0 T ∧ R p.1 p.2} := by
      rintro ⟨⟨s,x⟩,⟨_,hr⟩,rfl⟩; exact hx ⟨x,hr⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds ha),
      self_mem_nhdsWithin] with s hs hi
    exact iff_of_false h (fun ⟨x,hx,_⟩ => hs ⟨(s,x),⟨hi,hx⟩,rfl⟩)
  have h0' : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have un (s) (hs : s ∈ Icc 0 T) : ∃! x, R s x :=
    (isPreconnected_Icc.induction₂ (fun t s => U t ↔ U s) hu (by grind) (by grind) h0' hs).mp h0
  choose! X hX using fun s hs => (un s hs).exists
  have hloc (t) (ht : t ∈ Icc 0 T) : ∃ φ : ℝ → E, AnalyticAt ℝ φ t ∧ φ =ᶠ[𝓝[Icc 0 T] t] X := by
    obtain ⟨φ,_,hp,hr,_⟩ := hl t ht _ (hX t ht)
    refine ⟨φ,hp,?_⟩
    filter_upwards [hr,self_mem_nhdsWithin] with s hr hs
    exact (un s hs).unique hr (hX s hs)
  refine ⟨X,hX,fun t ht => ?_,?_⟩
  · obtain ⟨φ,hp,he⟩ := hloc t (Ioo_subset_Icc_self ht)
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at he
    exact hp.congr he
  obtain ⟨φ,hp,he⟩ := hloc 0 h0'
  exact hp.continuousAt.continuousWithinAt.congr_of_eventuallyEq he.symm (he.eq_of_nhdsWithin h0').symm

def mirror (x : Fin n → ℝ) (i : Fin n) := -x i.rev

lemma mirror_eq : mirror x = x ↔ Sym x := by
  simp [mirror,funext_iff,Sym,neg_eq_iff_eq_neg]

lemma mirror_cont : Continuous (mirror (n:=n)) := by unfold mirror;fun_prop

lemma residual_mirror (h : residual N t x = 0) : residual N t (mirror x) = 0 := by
  funext i
  have he := congrFun h i.rev
  have hm := Equiv.sum_comp (Fin.revPerm (n:=n)) (fun j => twist (t^2) (x i.rev-x j))
  simp only [Fin.revPerm_apply] at hm
  simp only [residual,mirror,neg_sub_neg,twist_neg,Pi.zero_apply,discreteBetheIndex_rev] at *
  simp_rw [← neg_sub (x i.rev),twist_neg,sum_neg_distrib,hm]
  linarith

lemma slope_cont {E : Type*} [TopologicalSpace E] {z : E} {X : E → Fin n → ℝ} {f g : E → ℝ}
    (hX : ContinuousAt X z) (hf : ContinuousAt f z) (hg : ContinuousAt g z) (ht : |f z| < 1) :
    ContinuousAt (fun p => slopeMap N (X p) (f p) (g p)) z := by
  unfold slopeMap superpose
  apply ContinuousAt.div_const
  apply ContinuousAt.sub
  · apply continuousAt_const.mul
    exact (kernel_joint ht (g z)).continuousAt.comp (f:=fun p => (f p,g p)) (hf.prodMk hg)
  apply tendsto_finsetSum
  intro i _
  exact (kernel_joint (sq_param ht) (g z-X z i)).continuousAt.comp (f:=fun p => ((f p)^2,g p-X p i))
    ((hf.pow 2).prodMk (hg.sub ((continuous_apply i).continuousAt.comp hX)))

def Admissible (N : ℕ) (δ t : ℝ) (x : Fin n → ℝ) :=
  (∀ i, x i ∈ band) ∧ Sym x ∧ residual N t x = 0 ∧ ∀ a ∈ band, δ ≤ slopeMap N x t a

lemma admissible_compact (N n : ℕ) (δ : ℝ) (hT : T < 1) :
    IsCompact {p : ℝ × (Fin n → ℝ) | p.1 ∈ Icc 0 T ∧ Admissible N δ p.1 p.2} := by
  let B := Set.univ.pi (fun _ : Fin n => band)
  let S := (Icc 0 T) ×ˢ (B ∩ {x | mirror x = x})
  have h : IsCompact S := isCompact_Icc.prod ((isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
      (isClosed_eq mirror_cont continuous_id))
  let F (p : ℝ × (Fin n → ℝ)) := (residual N p.1 p.2,slopeMap N p.2 p.1)
  have hF : ContinuousOn F S := by
    intro p hp
    have ht : |p.1| < 1 := by rw [abs_of_nonneg hp.1.1];exact hp.1.2.trans_lt hT
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.prodMk ((residual_analytic ht N _).continuousAt) ?_
    exact continuousAt_pi.mpr (fun a => slope_cont continuousAt_snd continuousAt_fst continuousAt_const ht)
  have hc := hF.preimage_isClosed_of_isClosed h.isClosed
    ((isClosed_singleton (x:=(0 : Fin n → ℝ))).prod (isClosed_set_pi (i:=band) (s:=fun _ => Ici δ) (fun _ _ => isClosed_Ici)))
  convert h.of_isClosed_subset hc inter_subset_left using 1
  ext p
  simp [Admissible,S,F,B,Set.mem_pi,mirror_eq,and_assoc, Pi.le_def, forall_and]

lemma Admissible.roots (h : Admissible N δ t x) (hN : Fit N n r) (hδ : 0 < δ)
    (hT : T < 1) (ht : t ∈ Icc 0 T) (hC : KernelBound T C) : Roots N n r t δ (3*C) x := by
  obtain ⟨ha,hb⟩ := smooth_bounds hN h.1 hT ht hC
  refine ⟨hN,h.1,h.2.1,hN.eqn.mp h.2.2.1,⟨ha,hδ,?_,?_,count_pi h.2.1 hN.lt⟩,hb⟩
  · rw [deriv_countMap N x ht.1 (ht.2.trans_lt hT)];exact h.2.2.2
  · rw [count_odd h.2.1,count_pi h.2.1 hN.lt]

lemma count_zero_param (h : Fit N n r) (hx : Sym x) : countMap N x 0 = id := by
  have hs := Equiv.sum_comp (Fin.revPerm (n:=n)) x
  simp only [Fin.revPerm_apply,hx _,sum_neg_distrib] at hs
  have he : ∑ i, x i = 0 := by linarith
  funext a
  have hp := h.mpos
  simp [countMap,superpose,twist,sum_sub_distrib,he]
  field_simp
  rw [Nat.cast_sub h.lt.le]

lemma base_case (h : Fit N n r) (hδ : δ < 1) : ∃! x : Fin n → ℝ, Admissible N δ 0 x := by
  have hs : Sym (discreteBaseSolution N n) := fun i => by simp [discreteBaseSolution,discreteBetheIndex_rev,neg_div]
  refine ⟨discreteBaseSolution N n, ⟨fun i => ?_, hs,h.eqn.mpr ?_,?_⟩,?_⟩
  · rw [← h.grid_eq]; exact Ioo_subset_Icc_self (grid_mem (by rw [h.diff];omega))
  · intro i;rw [count_zero_param h hs,h.grid_eq];rfl
  · rw [slope_zero h];exact fun _ _ => hδ.le
  intro y hy
  ext i
  simpa [count_zero_param h hy.2.1,h.grid_eq] using h.eqn.mp hy.2.2.1 i

/-- Regularity and the bootstrap give a compact branch starting at the filled grid. -/
theorem rapidities (r : ℕ) (hT₀ : 0 < T) (hT : T < 1) :
    ∃ δ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n, Fit N n r → ∃ X : ℝ → Fin n → ℝ,
      (∀ t ∈ Icc 0 T, Roots N n r t δ C (X t)) ∧ AnalyticOnNhd ℝ X (Ioo 0 T) ∧
      Tendsto X (𝓝[Icc 0 T] 0) (𝓝 (discreteBaseSolution N n)) := by
  obtain ⟨C,hC⟩ := kernel_bound hT
  obtain ⟨δ,hδ,hδ',hb⟩ := bootstrap r hT hC
  refine ⟨δ,3*C,?_⟩
  filter_upwards [hb] with N hB n h
  suffices hex : ∃ X : ℝ → Fin n → ℝ, (∀ t ∈ Icc 0 T, Admissible N δ t (X t)) ∧
      AnalyticOnNhd ℝ X (Ioo 0 T) ∧ ContinuousWithinAt X (Icc 0 T) 0 by
    obtain ⟨X,hX,hA,hL⟩ := hex
    refine ⟨X,fun t ht => (hX t ht).roots h hδ hT ht hC,hA,?_⟩
    have hx := hX 0 ⟨le_rfl,hT₀.le⟩
    have he : X 0 = discreteBaseSolution N n := by
      ext i;simpa [count_zero_param h hx.2.1,h.grid_eq] using h.eqn.mp hx.2.2.1 i
    exact he ▸ hL
  apply continue_analytic hT₀ (admissible_compact N n δ hT) (base_case h hδ')
  intro t ht x hx
  have hR := hx.roots h hδ hT ht hC
  have ha := hB ht hR
  have hab : |t| < 1 := by rw [abs_of_nonneg ht.1];exact ht.2.trans_lt hT
  obtain ⟨e,he⟩ := residual_regular h ht.1 (ht.2.trans_lt hT) fun i => hδ.trans (ha _ (hx.1 i))
  obtain ⟨φ,hφ,hp,W,V,hw,hv,hw',hv',hr,hu⟩ :=
    AnalyticTools.exists_analytic_implicitFunction_with_local_uniqueness
      (residual_analytic hab N x) hx.2.2.1 e he
  refine ⟨φ,hφ,hp,?_,W,hw,hw',fun s y hy hy' => hu _ _ hy hy'.2.2.1⟩
  have hm : ∀ᶠ s in 𝓝 t, (s,mirror (φ s)) ∈ W := by
    apply ((continuousAt_id.prodMk (mirror_cont.continuousAt.comp hp.continuousAt)).preimage_mem_nhds)
    simpa [hφ,mirror_eq.mpr hx.2.1] using hw.mem_nhds hw'
  have hi : ∀ᶠ s in 𝓝 t, ∀ i, φ s i ∈ Ioo (-π) π := by
    refine eventually_all.mpr fun i => ((continuous_apply i).continuousAt.comp hp.continuousAt).preimage_mem_nhds ?_
    rw [Function.comp_apply,hφ];exact isOpen_Ioo.mem_nhds (hR.interior i)
  have hl : ∀ᶠ s in 𝓝 t, ∀ a ∈ band, δ < slopeMap N (φ s) s a := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro a ha'
    apply continuousAt_const.eventually_lt
      (slope_cont (N:=N) (hp.continuousAt.comp continuousAt_fst) continuousAt_fst continuousAt_snd hab)
    simpa [hφ] using ha a ha'
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hi,hm,hl,hv.mem_nhds hv'] with s hi hm hl hv
  have he : residual N s (φ s) = 0 := (hr _ hv).2
  exact ⟨fun i => Ioo_subset_Icc_self (hi i), mirror_eq.mp (hu _ _ hm (residual_mirror he)), he,
    fun a ha => (hl a ha).le⟩

lemma exp_twice (l : ℝ) : exp (-l)^2 = exp (-(2*l)) := by
  rw [sq,← exp_add,show -l + -l = -(2*l) by ring]

lemma Roots.momenta {l d : ℝ} (hl : 0 < l) (hd : cosh l = -d) (h : Roots N n r (exp (-l)) δ C x) :
    kMap l ∘ x ∈ S_n n ∧ DiscreteBetheEquation d N n (kMap l ∘ x) := by
  have hm := strictMono_kMap hl
  refine ⟨⟨?_,hm.comp h.strict,?_⟩,?_⟩
  · intro i
    obtain ⟨a,b⟩ := h.interior i
    simpa [kMap_neg_pi,kMap_pi] using And.intro (hm a) (hm b)
  · intro i; simp [h.sym i,kMap_neg]
  intro i
  have he := congrFun (h.toFit.eqn.mpr h.eqn) i
  simp only [residual,Pi.zero_apply,exp_twice,twist_eq] at he
  simp only [Function.comp_apply,theta_kMap_kMap hl hd,sum_neg_distrib]
  linarith

lemma lamAtBot : Tendsto lamOf atBot atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [eventually_le_atBot (-cosh |a|)] with d hd
  have hp := cosh_pos |a|
  exact (le_abs_self a).trans ((arcosh_cosh (abs_nonneg a)).symm.le.trans
    ((arcosh_le_arcosh hp (by linarith)).mpr (by linarith)))

/-- Bethe roots, analytic for all anisotropies up to the chosen endpoint, with
a uniform quadrature estimate there. -/
theorem bethe_family (r : ℕ) {d₀ : ℝ} (hd₀ : d₀ < -1) :
    ∃ δ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n, Fit N n r → ∃ (p : ℝ → Fin n → ℝ) (x : Fin n → ℝ),
      (∀ d ≤ d₀, p d ∈ S_n n ∧ DiscreteBetheEquation d N n (p d) ∧ AnalyticAt ℝ p d) ∧
      Tendsto p atBot (𝓝 (discreteBaseSolution N n)) ∧
      p d₀ = kMap (lamOf d₀) ∘ x ∧ Roots N n r (exp (-lamOf d₀)) δ C x := by
  let τ d := exp (-lamOf d)
  have h0 : τ d₀ < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (lamOf_pos hd₀))
  obtain ⟨T,hT,hT'⟩ := exists_between h0
  have hT₀ := (exp_pos _).trans hT
  obtain ⟨δ,C,h⟩ := rapidities r hT₀ hT'
  refine ⟨δ,C,?_⟩
  filter_upwards [h] with N h n hn
  obtain ⟨X,hX,hA,hL⟩ := h n hn
  have ht (d) (hd : d ≤ d₀) : τ d ∈ Ioo 0 T :=
    ⟨exp_pos _,lt_of_le_of_lt (exp_le_exp.mpr (neg_le_neg
      ((arcosh_le_arcosh (by linarith : 0 < -d₀) (by linarith : 0 < -d)).mpr (neg_le_neg hd)))) hT⟩
  let p d i := twist (τ d) (X (τ d) i)
  have he d : p d = kMap (lamOf d) ∘ X (τ d) := funext fun i => twist_eq _
  refine ⟨p,X (τ d₀),?_,?_,he _,hX _ (Ioo_subset_Icc_self (ht _ le_rfl))⟩
  · intro d hd
    have h₁ := ht d hd
    have hh := (hX _ (Ioo_subset_Icc_self h₁)).momenta (lamOf_pos (hd.trans_lt hd₀))
      (cosh_lamOf (hd.trans_lt hd₀))
    rw [he]
    refine ⟨hh.1,hh.2,?_⟩
    have hτ : AnalyticAt ℝ τ d :=
      ((Real.analyticAt_arcosh (show -d ∈ Set.Ioi 1 by simp;linarith)).comp analyticAt_id.neg).neg.rexp
    apply AnalyticAt.pi
    intro i
    refine twist_analytic hτ ?_ (by rw [abs_of_pos h₁.1];exact h₁.2.trans hT')
    exact ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _).comp ((hA _ h₁).comp hτ)
  have hτ : Tendsto τ atBot (𝓝 0) := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp lamAtBot)
  have hx := hL.comp (tendsto_nhdsWithin_iff.mpr ⟨hτ,by
    filter_upwards [eventually_le_atBot d₀] with d hd;exact Ioo_subset_Icc_self (ht d hd)⟩)
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hi := (tendsto_pi_nhds.mp hx i)
  let y := discreteBaseSolution N n i
  have ha : AnalyticAt ℝ (Function.uncurry twist) (0,y) := twist_analytic analyticAt_fst analyticAt_snd (by norm_num)
  simpa only [p,Function.comp_def,Function.uncurry,twist,zero_mul,sub_zero,zero_div,arctan_zero,mul_zero,add_zero,y]
    using ha.continuousAt.tendsto.comp (hτ.prodMk_nhds hi)
