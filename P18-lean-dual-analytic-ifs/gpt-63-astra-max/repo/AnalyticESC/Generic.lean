module

public import AnalyticESC.Separation

@[expose] public section

/-!
# Generic separation in the real C² metric

## Stability of the dual coding

Tannery's theorem passes to the limit term by term. For density we need slightly more
than continuity: a sequence can have a jump in its limiting second derivatives at zero,
provided the limiting images avoid zero. Then only the first term can see this jump.
-/

noncomputable section
open Challenge Set Filter Topology
namespace AnalyticESC

variable {N : ℕ}

def Controlled (f : Family N) (c : Scale) (M : ℝ) := ∀ i, ∀ x ∈ I,
  (deriv (f i) x ≠ 0 ∧ ‖deriv (f i) x‖ < c.val) ∧ ‖deriv (deriv (f i)) x / deriv (f i) x‖ ≤ M

/-- Compactness principle for sequences of possible obstructions to openness. -/
lemma obstruction {X : Type} [TopologicalSpace X] [CompactSpace X] {P : ℕ → X → Prop}
    (h : ¬∀ᶠ k in L, ¬∃ x, P k x) :
    ∃ x u, Tendsto u L (𝓝 x) ∧ ∀ᶠ k in L, P k (u k) := by
  push Not at h
  have := h.exists.choose_spec.nonempty
  let u k := Classical.epsilon (P k)
  exact ⟨_, u, (L.map u).le_nhds_lim,
    h.mono fun _ => Classical.epsilon_spec⟩

namespace IFS

variable (Φ : IFS N) (G : ℕ → IFS N)

def act i (x : I) := (⟨_,(Φ.inClass i).re_mem_I x x.2⟩ : I)

lemma term_step w n (x : I) : Φ.term w (n+1) x =
    Φ.term (shift w 1) n (Φ.act (w 0) x) * deriv (Φ.f (w 0)) x := by
  unfold term act
  erw [← Φ.real [w 0] x.2]
  rw [add_comm n 1, front_add, List.reverse_append, Φ.deriv_append _ _ (Φ.mem x.2),
    comp_append, Function.comp_apply, mul_assoc, add_comm 1 n]
  rfl

/-- Convergence of the map, derivative and distortion at moving points,
allowing a specified jump in distortion. -/
def Jet (y : ℕ → I) (x : I) (d : Fin N → ℂ) := ∀ i,
    Tendsto (fun k => ((G k).act i (y k),deriv ((G k).f i) (y k),(G k).D [i] (y k))) L
      (𝓝 (Φ.act i x, deriv (Φ.f i) x, Φ.D [i] x + d i))

lemma jet_of {y} {x : I} {b : Fin N → ℂ} (ty : Tendsto y L (𝓝 x))
    (h : ∀ i, Tendsto (fun k => data ((G k).f i) (y k) - data (Φ.f i) (y k)) L (𝓝 (0,0,b i))) :
    Φ.Jet G y x (fun i => b i / deriv (Φ.f i) x) := by
  intro i
  have j := ((contData (Φ.hol [i] _ (Φ.mem x.2))).tendsto.comp (tendsto_subtype_rng.mp ty).ofReal).add (h i)
  simp [data] at j
  have q := j.snd_nhds
  refine (tendsto_subtype_rng.mpr ((Complex.continuous_re.tendsto _).comp j.fst_nhds)).prodMk_nhds
    (q.fst_nhds.prodMk_nhds ?_)
  simpa only [add_div] using! q.snd_nhds.div q.fst_nhds (Φ.nz [i] (Φ.mem x.2))

lemma persist {c : Scale} {M}
    (hb : ∀ k, Controlled (G k).f c M)
    (tail : ∀ i x y, Tendsto y L (𝓝 (Φ.act i x)) → Φ.Jet G y (Φ.act i x) 0)
    {d : Fin N → ℂ} (init : ∀ x : I, Φ.Jet G (fun _ => x) x (if (x:ℝ) = 0 then d else 0))
    (sep : Φ.Apart ∨ Function.Injective d) : ∀ᶠ k in L, (G k).Apart := by
  have lim {a : ℕ → Addr N} {w} (h : Tendsto a L (𝓝 w)) {x y e} (j : Φ.Jet G y x e) :
      Tendsto (fun k => (G k).H (a k) (y k)) L (𝓝 (Φ.H w x + e (w 0))) := by
    rw [← (((Φ.series w).2 _ (Φ.mem x.2)).add (hasSum_ite_eq 0 (e (w 0)))).tsum_eq]
    refine tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one c.2.1.le c.2.2).mul_left M)
      (fun n => ?_) (.of_forall fun k n => ?_)
    case refine_2 =>
      generalize a k = v, y k = z
      induction n generalizing v z with
      | zero => simpa [term,D] using! (hb k (v 0) _ z.2).2
      | succ n ih =>
        rw [term_step, pow_succ, ← mul_assoc]
        exact norm_mul_le_of_le (ih _ _) (hb k _ z z.2).1.2.le
    induction n generalizing w x y a e with
    | zero =>
      simp [term]
      apply (j (w 0)).snd_nhds.snd_nhds.congr'
      filter_upwards [ev_letter h 0] with k hk; rw [hk]
    | succ n ih =>
      have p := j (w 0)
      have r := ih (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp h (i+1)) (tail _ _ _ p.fst_nhds)
      simp [term_step] at r ⊢
      apply (r.mul p.snd_nhds.fst_nhds).congr'
      filter_upwards [ev_letter h 0] with k hk; rw [hk]; rfl
  by_contra fail
  obtain ⟨⟨u,v⟩,a,ha,e⟩ := obstruction fail
  have hu := ha.fst_nhds
  have hv := ha.snd_nhds
  have ne : u 0 ≠ v 0 := by
    obtain ⟨k,⟨hn,-⟩,h₁,h₂⟩ := (e.and ((ev_letter hu 0).and (ev_letter hv 0))).exists
    simpa [h₁,h₂] using hn
  have eq (x : I) := tendsto_nhds_unique_of_eventuallyEq (lim hu (init x)) (lim hv (init x))
    (e.mono fun _ hk => hk.2 x)
  have same := Φ.agree (Φ.series u).1 (Φ.series v).1 unitInterval.zero_mem zero_lt_one fun x hx => by
    simpa [hx.1.ne'] using eq ⟨x,Ioo_subset_Icc_self hx⟩
  rcases sep with H|H
  · exact H ⟨(u,v),ne,same⟩
  · exact ne (H (by simpa only [ite_true, same ⟨0,unitInterval.zero_mem⟩, add_right_inj] using eq ⟨0,unitInterval.zero_mem⟩))

/-! ## Openness for the real C² metric
-/

def Near (f g : Family N) (r : ℝ) := ∀ i, ∀ x : I,
  ‖data (f i) x - data (g i) x‖ ≤ r

section
variable {f g : Family N} {r} (h : Near f g r)
include h

lemma Near.mono {s} (e : r ≤ s) : Near f g s := fun i x => (h i x).trans e

lemma Near.d2_le (hr : 0 ≤ r) : d2 f g ≤ 3*r := by
  rw [show 3*r = r+r+r by ring]
  apply Real.iSup_le _ (by positivity)
  intro i
  gcongr <;> apply ciSup_le <;> intro x <;> have b := h i x <;> simp [data,Prod.norm_def] at b <;> tauto

end

lemma near (Ψ : IFS N) : Near Φ.f Ψ.f (d2 Φ.f Ψ.f) := by
  intro i x
  unfold d2
  refine Finite.le_ciSup_of_le i ?_
  have b (j : ℕ) := le_sup ((Φ.contI ((Φ.hol [i]).iterated_deriv j)).sub
    (Ψ.contI ((Ψ.hol [i]).iterated_deriv j))).norm x
  refine le_trans ?_ (add_le_add (add_le_add (b 0) (b 1)) (b 2))
  simp [data,Prod.norm_def]
  grind [norm_nonneg]

lemma control : ∃ r > 0, ∃ c : Scale, ∃ M,
    ∀ g, Near Φ.f g r → Controlled g c M := by
  obtain ⟨R,hR,h⟩ := Φ.bound
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min Φ.cmin_pos (sub_pos.mpr Φ.cmax_lt_one))
  obtain ⟨u,v⟩ := lt_min_iff.mp hr'
  have hp := sub_pos.mpr u
  refine ⟨r/2,half_pos hr,⟨Φ.cmax+r, by linarith [Φ.cmax_nonneg], by linarith⟩,
    (R+r)/(Φ.cmin-r), fun g hg i x hx => ?_⟩
  specialize hg i ⟨x,hx⟩
  have h := (h i _ (Φ.mem hx)).1
  simp [data,Prod.norm_def] at hg h
  obtain ⟨lo,hi⟩ := Φ.letter i (Φ.mem hx)
  obtain ⟨p,q⟩ := abs_sub_le_iff.mp ((abs_norm_sub_norm_le ..).trans hg.2.1)
  have m : Φ.cmin-r ≤ ‖deriv (g i) x‖ := by linarith
  refine ⟨⟨norm_pos_iff.mp (hp.trans_le m), by linarith⟩, ?_⟩
  rw [norm_div]; gcongr
  linarith [(norm_le_norm_add_norm_sub ..).trans (add_le_add h.2.2 hg.2.2)]

end IFS

def good (N : ℕ) : Set (Family N) :=
  {f | ∃ Φ : IFS N, Φ.f = f ∧ Φ.Apart ∧ (2 ≤ N → Φ.Free)}

lemma good_open (f : Family N) (h : f ∈ good N) :
    ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → g ∈ good N := by
  obtain ⟨Φ,rfl,ha,hf⟩ := h
  by_contra! bad
  obtain ⟨r,hr,c,M,hb⟩ := Φ.control
  obtain ⟨t,-,ht,ht0⟩ := exists_seq_strictAnti_tendsto' hr
  choose g hg hd hn using fun n => bad _ (ht n).1
  let G k := pack (hg k)
  have near k := (Φ.near (G k)).mono (hd k).le
  have hj {y x} (ty : Tendsto y L (𝓝 x)) : Φ.Jet G y x 0 := by
    simpa using! Φ.jet_of G ty (b := 0) fun i => by
      exact squeeze_zero_norm (fun k => (norm_sub_rev ..).trans_le (near k i (y k))) (ht0.mono_left along)
  have hp := Φ.persist G (fun k => hb _ ((near k).mono (ht k).2.le)) (fun _ _ _ h => hj h) (d := 0)
    (fun x => by simp; exact hj tendsto_const_nhds) (.inl ha)
  have hfree : ∀ᶠ k in L, 2 ≤ N → (G k).Free := by
    refine eventually_imp_distrib_left.mpr fun hN => ?_
    by_contra fail
    obtain ⟨x,y,ty,he⟩ := obstruction fail
    exact hf hN ⟨x,fun i => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_subtype_rng.mp (hj ty i).fst_nhds) (tendsto_subtype_rng.mp ty) (he.mono fun _ h => h i)⟩
  obtain ⟨k,hk⟩ := (hp.and hfree).exists
  exact hn k ⟨G k,rfl,hk⟩

/-!
## A boundary perturbation for density

Move the system slightly into the interior by a common affine change of its outputs.
Add `aᵢ exp(-m z) / m²` to each map. As `m → ∞`, values and first derivatives converge
uniformly on the interval, while second derivatives converge away from zero and acquire
an extra `aᵢ` at zero. Choose the `aᵢ` so the resulting jumps in the logarithmic derivatives
are distinct. By `persist`, this separates *all* pairs with different first letters.
-/

variable {t m : ℝ}

private def spike (m a : ℝ) (z : ℂ) := (a:ℂ) * Complex.exp (-m * z)

private lemma spike_le (hm : 1 ≤ m) {a : ℝ} {x} (ha : ‖a‖ ≤ t) (hx : x ∈ I) :
    ‖spike m a x‖ ≤ t ∧ ‖spike m a x / m‖ ≤ t ∧ ‖spike m a x / m / m‖ ≤ t := by
  have p : 0 < m := by linarith
  have := Real.exp_le_one_iff.mpr (by nlinarith [hx.1] : -(m*x) ≤ 0)
  simp [spike,Complex.norm_exp,abs_of_pos p,div_le_iff₀ p] at ha ⊢
  have := (abs_nonneg _).trans ha
  refine ⟨?_,?_,?_⟩ <;> nlinarith [abs_nonneg a,one_le_pow₀ hm (n:=2)]

namespace IFS

variable (Φ : IFS N)

private def mix (t m : ℝ) (a : Fin N → ℝ) i z :=
  ((1-3*t : ℝ) : ℂ) * Φ.f i z + t + spike m (a i) z / m / m

private lemma mix_data (hm : 1 ≤ m) (a : Fin N → ℝ) i {z} (hz : z ∈ Φ.tube) :
    data (Φ.mix t m a i) z = (1-3*t) • data (Φ.f i) z +
      ((t:ℂ) + spike m (a i) z / m / m, -(spike m (a i) z / m), spike m (a i) z) := by
  have : (m:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hm).ne'
  have d z (hz : z ∈ Φ.tube) :
      deriv (Φ.mix t m a i) z = ((1-3*t : ℝ) : ℂ) * deriv (Φ.f i) z - spike m (a i) z / m := by
    have := (Φ.analyticF i (subset_closure hz)).differentiableAt
    unfold mix spike; simp (disch := fun_prop) [deriv_div_const,deriv_cexp]
    field_simp; ring
  have := (Φ.analyticF i (subset_closure hz)).deriv.differentiableAt
  rw [data,d _ hz,EventuallyEq.deriv_eq (((isOpen_nbhd Φ.ε).eventually_mem hz).mono d)]
  simp (disch := fun_prop) [data,mix,spike,deriv_div_const,deriv_cexp,add_assoc,sub_eq_add_neg,Complex.real_smul]
  field_simp

end IFS

open IFS in
lemma good_dense (f : Family N) (hf : InUnionClass f) r (hr : 0 < r) :
    ∃ g ∈ good N, d2 f g < r := by
  let Φ := pack hf
  obtain ⟨ρ,hρ,c,M,hb⟩ := Φ.control
  obtain ⟨R,hR,hB⟩ := Φ.bound
  obtain ⟨t,ht,ht'⟩ := exists_pos_mul_lt (lt_min one_pos (lt_min hρ (show 0 < r/3 by positivity))) (3*R+3)
  simp only [lt_min_iff] at ht'
  have h3 : 3*t < 1 := by nlinarith [ht'.1]
  have mk m (hm : 1 ≤ m) (a : Fin N → ℝ) (ha : ∀ i, ‖a i‖ ≤ t) :
      ∃ G : IFS N, G.f = Φ.mix t m a ∧ Controlled G.f c M ∧ d2 Φ.f G.f < r := by
    have near : Near Φ.f (Φ.mix t m a) ((3*R+3)*t) := by
      intro i x
      obtain ⟨h,d,e⟩ := spike_le hm (ha i) x.2
      rw [Φ.mix_data hm a i (Φ.mem x.2),sub_smul,one_smul,
        sub_add_eq_sub_sub,sub_sub_cancel]
      refine (norm_sub_le_of_le (r₁ := 3*t*R) (r₂ := 3*t) ?_ ?_).trans_eq (by ring)
      · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 3*t)]
        gcongr; exact (hB i _ (Φ.mem x.2)).1
      · have g := norm_add_le_of_le (Complex.norm_of_nonneg ht.le).le e
        simp only [Prod.norm_def,norm_neg,max_le_iff]; grind
    have b := hb _ (near.mono ht'.2.1.le)
    refine (buildIFS (f := Φ.mix t m a) (isOpen_nbhd (2*Φ.ε)) ?_ c ?_ ?_ ?_
      (fun i x hx => (b i x hx).1)).elim fun _ ⟨hε,hf,_⟩ =>
      ⟨⟨_,_,hε,hf⟩,rfl,b,(near.d2_le (by positivity)).trans_lt (by linarith [ht'.2.2])⟩
    · exact fun _ => memB (mul_pos two_pos Φ.ε_pos)
    · intro i; have := (Φ.inClass i).differentiableOn; unfold mix spike; fun_prop
    · intro i x hx
      simp [mix,spike,(Φ.inClass i).im_eq_zero _ hx,Complex.exp_im]
    intro i x hx
    have b := (Complex.abs_re_le_norm _).trans (spike_le hm (ha i) hx).2.2
    obtain ⟨h0,h1⟩ := (Φ.inClass i).re_mem_I _ hx
    simp [abs_le] at b
    simp [mix]
    constructor <;> nlinarith
  obtain ⟨F,hF,-⟩ := mk 1 le_rfl 0 (by simp [ht.le])
  obtain ⟨b,hd,hd'⟩ := exists_pos_mul_lt ht N
  let a (i : Fin N) := i.val * b * (deriv (F.f i) 0).re
  have z : (0:ℂ) ∈ closure F.tube := subset_closure (F.mem unitInterval.zero_mem)
  have real i : ((deriv (F.f i) 0).re : ℂ) = deriv (F.f i) 0 := (F.realD [i] unitInterval.zero_mem).symm
  have ha i : ‖a i‖ ≤ t := by
    have hi : (i.val : ℝ) < N := by exact_mod_cast i.isLt
    rw [← Complex.norm_real]
    simp [a,real,abs_of_pos hd]
    grw [((F.inClass i).norm_deriv_lt_one 0 z).le,hi.le]
    simpa using hd'.le
  have nz i := (F.inClass i).deriv_ne_zero _ z
  have inj : Function.Injective fun i => a i / deriv (F.f i) 0 := by
    simp [Function.Injective,a,real,nz,hd.ne',Fin.ext_iff]
  let freq (k : ℕ) : ℝ := k+1
  have freq_ge k : 1 ≤ freq k := by simp [freq]
  have freq_lim : Tendsto freq L atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left along
  choose G hG hC hD using fun k => mk _ (freq_ge k) a ha
  have hP i (x : I) : 0 < (F.act i x:ℝ) := by
    simp [act,hF,mix,spike]
    nlinarith [((Φ.inClass i).re_mem_I x x.2).1]
  have jet {x : I} {y} (ty : Tendsto y L (𝓝 x)) {b : Fin N → ℂ}
      (lim : ∀ i, Tendsto (fun k => spike (freq k) (a i) (y k)) L (𝓝 (b i))) :
      F.Jet G y x (fun i => b i / deriv (F.f i) x) := by
    apply F.jet_of G ty
    intro i
    have r := freq_lim.inv_tendsto_atTop.ofReal
    have u := (lim i).mul r
    simpa (disch := first | apply freq_ge | exact le_rfl | exact Φ.mem (y _).2)
      [hG,hF,Φ.mix_data,spike,div_eq_mul_inv] using
      (u.mul r).prodMk_nhds (u.neg.prodMk_nhds (lim i))
  have away {x : I} (p : 0 < (x:ℝ)) {y} (ty : Tendsto y L (𝓝 x)) : F.Jet G y x 0 := by
    have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp (freq_lim.atTop_mul_pos p (tendsto_subtype_rng.mp ty))
    simpa using! jet ty (b := 0) fun i => by
      simpa [spike, Function.comp_def] using e.ofReal.const_mul (a i : ℂ)
  have init (x : I) : F.Jet G (fun _ => x) x
      (if (x:ℝ) = 0 then (fun i => a i / deriv (F.f i) 0) else 0) := by
    rcases x.2.1.eq_or_lt with p|p
    · simpa [← p] using jet (x := x) tendsto_const_nhds (b := fun i => a i)
        (fun i => by simp [spike,← p])
    · simpa [p.ne'] using away p tendsto_const_nhds
  have ap := F.persist G hC (fun i x _ => away (hP i x)) init (.inr inj)
  suffices ∀ᶠ k in L, 2 ≤ N → (G k).Free by
    obtain ⟨k,hk,hk'⟩ := (ap.and this).exists
    exact ⟨_, ⟨G k,rfl,hk,hk'⟩, hD k⟩
  refine eventually_imp_distrib_left.mpr fun hN => ?_
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,hN⟩
  have hi : a i = 0 := by simp [a,i]
  have hj : a j ≠ 0 := by simp [a,j,hd.ne']; exact F.nzR [_] unitInterval.zero_mem
  by_contra! h
  simp only [Free,not_not] at h
  obtain ⟨k,x,u⟩ := h.exists
  have eq : ∀ᶠ n in L, ((G n).f j x).re = x := by
    filter_upwards [h] with n ⟨y,v⟩
    have z : (G k).R [i] y = y := by simpa [IFS.R,hG,mix,hi,spike] using v i
    obtain rfl : x = y := by
      by_contra e
      have := (G k).contract (v := [i]) one_pos x.2 y.2 (Subtype.coe_injective.ne e)
      simp [show (G k).R [i] x = x from u i,z] at this
    exact v j
  have e : (F.f j x).re = x := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_subtype_rng.mp (init x j).fst_nhds) tendsto_const_nhds eq
  have he := (u j).trans e.symm
  simp [hG,hF,mix,spike,hj,Complex.exp_re] at he; linarith [freq_ge k]

end AnalyticESC
