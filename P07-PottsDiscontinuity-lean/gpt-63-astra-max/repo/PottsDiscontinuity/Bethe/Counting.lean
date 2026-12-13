module

public import PottsDiscontinuity.Bethe.Dressing

@[expose] public section
noncomputable section
namespace PottsDiscontinuity.Bethe
open Real Finset Filter Topology Set
open scoped Classical

/-! Rapidity coordinates regular at `t = exp(-λ) = 0`. -/

variable {t s T δ C : ℝ} {N n r m : ℕ}

def twist (t a : ℝ) := a + 2 * arctan (t * sin a / (1 - t*cos a))

lemma twist_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (ht : |f x| < 1) : AnalyticAt ℝ (fun x => twist (f x) (g x)) x := by
  have hd : f x * cos (g x) < 1 := by
    apply (le_abs_self _).trans_lt
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_lt ht
  exact hg.add (analyticAt_const.mul ((analyticAt_real_arctan _).comp
    ((hf.mul (Real.analyticAt_sin.comp hg)).div
    (analyticAt_const.sub (hf.mul (Real.analyticAt_cos.comp hg))) (sub_pos.mpr hd).ne')))

lemma twist_eq {l : ℝ} (a : ℝ) : twist (exp (-l)) a = kMap l a := by
  rw [twist,kMap,Real.exp_neg]
  congr 3
  field_simp

lemma kernel_eq_Xi {l : ℝ} (a : ℝ) : kernel (exp (-l)) a = Xi l a := by
  rw [kernel,Xi,Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
  field_simp
  ring_nf

lemma twist_deriv (ht : 0 ≤ t) (ht' : t < 1) (a) : HasDerivAt (twist t) (kernel t a) a := by
  rcases ht.eq_or_lt with rfl|h
  · rw [show twist 0 = id from by ext; simp [twist]]
    simpa [kernel] using hasDerivAt_id a
  have he : exp (-(-log t)) = t := by simp [Real.exp_log h]
  nth_rw 1 [← he]
  rw [show twist (exp (-(-log t))) = kMap (-log t) from funext twist_eq]
  simpa [← kernel_eq_Xi,Real.exp_log h] using hasDerivAt_kMap (neg_pos.mpr (Real.log_neg h ht')) a

lemma sq_param (ht : |t| < 1) : |t^2| < 1 := by
  rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) ht (by decide)

lemma kernel_joint (ht : |t| < 1) (x) :
    AnalyticAt ℝ (Function.uncurry kernel) (t,x) := by
  have h1 : AnalyticAt ℝ Prod.fst (t,x) := analyticAt_fst
  have h2 : AnalyticAt ℝ Prod.snd (t,x) := analyticAt_snd
  exact (analyticAt_const.sub (h1.pow 2)).div
    ((analyticAt_const.sub ((analyticAt_const.mul h1).mul (Real.analyticAt_cos.comp h2))).add (h1.pow 2))
    (kernel_den ht x).ne'

lemma analytic_partial {F : ℝ → ℝ → ℝ} {x y : ℝ} (h : AnalyticAt ℝ (Function.uncurry F) (x,y)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => deriv (F p.1) p.2) (x,y) := by
  have hf : AnalyticAt ℝ (fun z : ℝ × ℝ => fderiv ℝ (Function.uncurry F) z (0,1)) (x,y) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ×ℝ)).analyticAt _).comp h.fderiv
  refine hf.congr ?_
  filter_upwards [h.eventually_analyticAt] with z hz
  exact ((hz.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun v => (z.1,v)) z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _))).deriv).symm

def kernel₁ (t : ℝ) := deriv (kernel t)
def kernel₂ (t : ℝ) := deriv (kernel₁ t)

structure KernelBound (T C : ℝ) : Prop where
  pos : 0 < C
  val : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ 2*π → |kernel t x| ≤ C
  fst : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ 2*π → |kernel₁ t x| ≤ C
  snd : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ 2*π → |kernel₂ t x| ≤ C

lemma kernel_bound (hT : T < 1) : ∃ C, KernelBound T C := by
  let S := Set.Icc (0:ℝ) T ×ˢ Set.Icc (-(2*π)) (2*π)
  have h : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have h₀ : AnalyticOnNhd ℝ (Function.uncurry kernel) S := fun p hp =>
    kernel_joint (by rw [abs_of_nonneg hp.1.1]; exact hp.1.2.trans_lt hT) _
  have h₁ : AnalyticOnNhd ℝ (Function.uncurry kernel₁) S := fun p hp => analytic_partial (h₀ p hp)
  have h₂ : AnalyticOnNhd ℝ (Function.uncurry kernel₂) S := fun p hp => analytic_partial (h₁ p hp)
  obtain ⟨A,ha⟩ := h.exists_bound_of_continuousOn h₀.continuousOn
  obtain ⟨B,hb⟩ := h.exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨E,he⟩ := h.exists_bound_of_continuousOn h₂.continuousOn
  refine ⟨max 1 (max A (max B E)),by positivity,?_,?_,?_⟩
  all_goals intro t ht x hx; have hs : (t,x) ∈ S := ⟨ht,abs_le.mp hx⟩
  all_goals specialize ha _ hs; specialize hb _ hs; specialize he _ hs
  all_goals simp only [Function.uncurry,norm_eq_abs] at *; grind

structure Fit (N n r : ℕ) : Prop where
  hn : 0 < n
  eq : N = n+n+2*r

lemma Fit.pos (h : Fit N n r) : 0 < N := by obtain ⟨_,_⟩ := h;omega
lemma Fit.N₀ (h : Fit N n r) : (0:ℝ) < N := by exact_mod_cast h.pos
lemma Fit.diff (h : Fit N n r) : N-n = n+2*r := by rw [h.eq];omega
lemma Fit.lt (h : Fit N n r) : n < N := by obtain ⟨_,_⟩ := h;omega
lemma Fit.mpos (h : Fit N n r) : (0:ℝ) < (N-n : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h.lt

/-- Estimate the derivatives of the counting function and its parameter
kernels with the same constants. -/
def superpose (N : ℕ) (x : Fin n → ℝ) (g : ℝ → ℝ → ℝ) (t a : ℝ) :=
  ((N:ℝ) * g t a - ∑ i, g (t^2) (a - x i)) / (↑(N-n : ℕ) : ℝ)

abbrev countMap (N : ℕ) (x : Fin n → ℝ) := superpose N x twist
abbrev slopeMap (N : ℕ) (x : Fin n → ℝ) := superpose N x kernel

lemma superpose_deriv {F G : ℝ → ℝ → ℝ}
    (h : ∀ s ∈ ({t,t^2} : Set ℝ), ∀ a, HasDerivAt (F s) (G s a) a)
    (N : ℕ) (x : Fin n → ℝ) : deriv (superpose N x F t) = superpose N x G t := by
  ext a
  have hs : HasDerivAt (fun z => ∑ i, F (t^2) (z-x i))
      (∑ i, G (t^2) (a-x i)) a := by
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    simpa using! (h (t^2) (by simp) (a-x i)).comp a ((hasDerivAt_id' a).sub_const (x i))
  exact (((h t (by simp) a).const_mul (N:ℝ)).sub hs).div_const _ |>.deriv

lemma deriv_countMap (N : ℕ) (x : Fin n → ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    deriv (countMap N x t) = slopeMap N x t := by
  apply superpose_deriv
  intro s hs
  rcases hs with rfl|h
  · exact twist_deriv ht ht'
  rw [Set.mem_singleton_iff.mp h]
  exact twist_deriv (sq_nonneg _) (pow_lt_one₀ ht ht' (by decide))

lemma analytic_countMap (N : ℕ) (x : Fin n → ℝ) (ht : |t| < 1) (a) :
    AnalyticAt ℝ (countMap N x t) a := by
  have ht₂ := sq_param ht
  have ha : AnalyticAt ℝ (fun z => ∑ i, twist (t^2) (z-x i)) a :=
    Finset.analyticAt_fun_sum _ fun i _ => twist_analytic analyticAt_const
      (analyticAt_id.sub analyticAt_const) ht₂
  exact ((analyticAt_const.mul (twist_analytic analyticAt_const analyticAt_id ht)).sub ha).mul analyticAt_const

lemma le_sq_bound {T : ℝ} (ht : t ∈ Icc 0 T) (hT : T < 1) : t^2 ∈ Icc 0 T := by
  obtain ⟨a,b⟩ := ht
  exact ⟨sq_nonneg _,by nlinarith⟩

lemma superpose_bound (h : Fit N n r) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ band)
    (hT : T < 1) (ht : t ∈ Icc 0 T) {g : ℝ → ℝ → ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ a : ℝ, |a| ≤ 2*π → |g t a| ≤ C)
    {a : ℝ} (ha : a ∈ band) : |superpose N x g t a| ≤ 3*C := by
  obtain ⟨ha,hb⟩ := ha
  have ha' := hC t ht a (abs_le.mpr (by constructor <;> linarith [pi_pos]))
  have hc := (abs_nonneg _).trans ha'
  have hm := h.mpos
  unfold superpose
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos h.N₀]
  have he : |∑ i, g (t^2) (a-x i)| ≤ n*C := by
    apply (abs_sum_le_sum_abs ..).trans
    rw [← nsmul_eq_mul,show n • C = (Finset.univ (α := Fin n)).card • C by simp]
    apply sum_le_card_nsmul
    intro i _
    obtain ⟨hi,hj⟩ := hx i
    exact hC _ (le_sq_bound ht hT) _ (abs_le.mpr (by constructor <;> linarith))
  have h1 : (N:ℝ) + n ≤ 3 * (↑(N-n:ℕ):ℝ) := by exact_mod_cast (show N + n ≤ 3 * (N-n) by rw [h.eq];omega)
  linarith [mul_le_mul_of_nonneg_right h1 hc,mul_le_mul_of_nonneg_left ha' h.N₀.le]

lemma smooth_bounds (h : Fit N n r) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ band)
    (hT : T < 1) (ht : t ∈ Icc 0 T) (hC : KernelBound T C) :
    Smooth (countMap N x t) (3*C) ∧ Smooth (deriv (countMap N x t)) (3*C) := by
  have ht' : |t| < 1 := by rw [abs_of_nonneg ht.1];exact ht.2.trans_lt hT
  have ha := analytic_countMap N x ht'
  have h₀ := deriv_countMap N x ht.1 (ht.2.trans_lt hT)
  have h₁ : deriv (slopeMap N x t) = superpose N x kernel₁ t := by
    apply superpose_deriv
    intro s hs a
    have h : |s| < 1 := by simp at hs; rcases hs with rfl|rfl;exact ht';exact sq_param ht'
    exact (kernel_analytic h a).differentiableAt.hasDerivAt
  have h₂ : deriv (superpose N x kernel₁ t) = superpose N x kernel₂ t := by
    apply superpose_deriv
    intro s hs a
    have h : |s| < 1 := by simp at hs; rcases hs with rfl|rfl;exact ht';exact sq_param ht'
    exact (kernel_analytic h a).deriv.differentiableAt.hasDerivAt
  refine ⟨⟨fun y _ => ha y,?_,?_⟩,⟨fun y _ => (ha y).deriv,?_,?_⟩⟩
  all_goals intro a hax; rw [h₀];try rw [h₁]; try rw [h₂]
  all_goals first |exact superpose_bound h hx hT ht hC.val hax|exact superpose_bound h hx hT ht hC.fst hax|exact superpose_bound h hx hT ht hC.snd hax

lemma param_bound (hT : T < 1) (ht : t ∈ Icc 0 T) (hC : KernelBound T C) {y : ℝ} (hy : y ∈ band) :
    Smooth (fun x => kernel t (y - x)) C := by
  have ha := kernel_analytic (show |t| < 1 by rw [abs_of_nonneg ht.1];exact ht.2.trans_lt hT)
  have h₁ : deriv (fun x => kernel t (y - x)) = fun x => - kernel₁ t (y-x) := by
    ext x
    simpa [kernel₁,Function.comp_def] using
      ((ha (y-x)).differentiableAt.hasDerivAt.comp x ((hasDerivAt_id' x).const_sub y)).deriv
  have h₂ : deriv (fun x => -kernel₁ t (y-x)) = fun x => kernel₂ t (y-x) := by
    ext x
    simpa [kernel₁,kernel₂,Function.comp_def] using
      ((ha (y-x)).deriv.differentiableAt.hasDerivAt.comp x ((hasDerivAt_id' x).const_sub y)).neg.deriv
  refine ⟨fun x _ => (ha (y-x)).comp (analyticAt_const.sub analyticAt_id),?_,?_⟩
  all_goals intro x hx; obtain ⟨h1,h2⟩ := hy;obtain ⟨h3,h4⟩ := hx
  · rw [h₁,abs_neg];exact hC.fst _ ht _ (abs_le.mpr (by constructor <;> linarith))
  · rw [h₁,h₂];exact hC.snd _ ht _ (abs_le.mpr (by constructor <;> linarith))

lemma twist_neg (t x : ℝ) : twist t (-x) = -twist t x := by
  simp [twist,neg_div];ring

lemma twist_turn (t x : ℝ) : twist t (x+2*π) = twist t x + 2*π := by simp [twist];ring

def Sym (x : Fin n → ℝ) := ∀ i, x i.rev = -x i

lemma count_odd {x : Fin n → ℝ} (hx : Sym x) (a) : countMap N x t (-a) = -countMap N x t a := by
  have hsum := Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => twist (t^2) (-a - x i))
  simp only [Fin.revPerm_apply, hx _, show ∀ b : ℝ, -a - -b = -(a-b) from fun b => by ring,
    twist_neg,Finset.sum_neg_distrib] at hsum
  unfold countMap superpose
  rw [twist_neg,← hsum];ring

lemma count_zero {x : Fin n → ℝ} (hx : Sym x) : countMap N x t 0 = 0 := by
  have := count_odd (N:=N) (t:=t) hx 0
  rw [neg_zero] at this;linarith

lemma count_pi {x : Fin n → ℝ} (hx : Sym x) (h : n < N) : countMap N x t π = π := by
  have h1 := count_odd (N:=N) (t:=t) hx π
  have h2 (i) : twist (t^2) (π - x i) = twist (t^2) (-π-x i) + 2*π := by
    rw [← twist_turn];ring_nf
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun i _ => h2 i)
  have hp : 0 < (↑(N-n:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  unfold countMap superpose at *
  rw [twist_neg,show twist t π = π by simp [twist]] at h1
  rw [show twist t π = π by simp [twist], hsum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : (↑(N-n:ℕ):ℝ) = N - (n:ℝ) := Nat.cast_sub h.le
  field_simp at h1 ⊢
  rw [hsum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  rw [this]
  linarith
 
def discreteBetheIndex (n : ℕ) (j : Fin n) : ℝ :=
  (j.val : ℝ) + 1 - ((n : ℝ) + 1) / 2

/-- Reflection of the source index `j` to `n+1-j`. -/
theorem discreteBetheIndex_rev (n : ℕ) (j : Fin n) :
    discreteBetheIndex n (Fin.rev j) = -discreteBetheIndex n j := by
  unfold discreteBetheIndex
  have hv' : ((Fin.rev j).val : ℝ) + (j.val : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast by
      grind
  linarith
/-- The ordered symmetric configuration space `S_n`. -/
def S_n (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ j, -Real.pi < p j ∧ p j < Real.pi) ∧ StrictMono p ∧ Sym p}
/-- The discrete Bethe equations with the source's centered choice of `I_j`. -/
def DiscreteBetheEquation (Δ : ℝ) (N n : ℕ) (p : Fin n → ℝ) : Prop :=
  ∀ j, (N : ℝ) * p j =
    2 * Real.pi * discreteBetheIndex n j - ∑ k : Fin n, theta Δ (p j) (p k)
/-- Explicit solution at `Δ=-∞`: `p_j=2πI_j/(N-n)`. -/
def discreteBaseSolution (N n : ℕ) : Fin n → ℝ :=
  fun j => 2 * Real.pi * discreteBetheIndex n j / ((N - n : ℕ) : ℝ)

def residual (N : ℕ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  N * twist t (x i) - ∑ j, twist (t^2) (x i - x j) - 2*π*discreteBetheIndex n i

lemma Fit.grid_eq (h : Fit N n r) (i : Fin n) : grid (N-n) (i+r) = discreteBaseSolution N n i := by
  have hm := h.mpos
  have eq : (↑(N-n:ℕ):ℝ) = n + 2*(r:ℝ) := by exact_mod_cast h.diff
  unfold grid discreteBaseSolution discreteBetheIndex
  push_cast
  field_simp
  rw [eq];ring

lemma Fit.eqn (h : Fit N n r) {x : Fin n → ℝ} : residual N t x = 0 ↔
    ∀ i, countMap N x t (x i) = grid (N-n) (i+r) := by
  rw [funext_iff]
  simp only [h.grid_eq,discreteBaseSolution,residual,Pi.zero_apply,countMap,superpose,
    div_left_inj' h.mpos.ne',sub_eq_zero]

structure Roots (N n r : ℕ) (t δ C : ℝ) (x : Fin n → ℝ) : Prop extends Fit N n r where
  mem : ∀ i, x i ∈ band
  sym : Sym x
  eqn : ∀ i, countMap N x t (x i) = grid (N-n) (i+r)
  circ : CircleMap (countMap N x t) δ C
  smooth : Smooth (deriv (countMap N x t)) C

variable {x : Fin n → ℝ}

lemma Roots.interior (h : Roots N n r t δ C x) (i) : x i ∈ Ioo (-π) π := by
  obtain ⟨a,b⟩ := grid_mem (m:=N-n) (j:=i.val+r) (by rw [h.diff];omega)
  rw [← h.eqn] at a b
  obtain ⟨c,d⟩ := h.mem i
  exact ⟨c.lt_of_ne fun e => by rw [← e,h.circ.left] at a;exact lt_irrefl _ a,
    d.lt_of_ne fun e => by rw [e,h.circ.right] at b;exact lt_irrefl _ b⟩

lemma Roots.strict (h : Roots N n r t δ C x) : StrictMono x := by
  intro i j hij
  apply lt_of_not_ge
  intro hji
  have h' := h.circ.strict.monotoneOn (h.mem j) (h.mem i) hji
  rw [h.eqn,h.eqn] at h'
  have hl : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  have := h.mpos
  simp only [grid, Nat.cast_add] at h'
  exact (not_lt.mpr h') (by gcongr)

/-- The missing positions on either end of the counting grid. -/
def holes (m n r : ℕ) (G f : ℝ → ℝ) :=
  ∑ j ∈ Finset.range r, (f (G (grid m j)) + f (G (grid m (r+n+j))))

lemma Roots.split (h : Roots N n r t δ C x) {G : ℝ → ℝ}
    (hG : ∀ a ∈ band, G (countMap N x t a) = a) (f : ℝ → ℝ) :
    ∑ j ∈ Finset.range (N-n), f (G (grid (N-n) j)) = (∑ i, f (x i)) + holes (N-n) n r G f := by
  have e : N-n = r+n+r := by rw [h.diff];omega
  nth_rw 1 [e]
  rw [sum_range_add,sum_range_add,holes,sum_add_distrib,add_assoc,add_left_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  ext i
  rw [Nat.add_comm,← h.eqn,hG _ (h.mem _)]

lemma Fit.holes_bound (h : Fit N n r) {G D f : ℝ → ℝ} (hG : ∀ y ∈ band, G y ∈ band ∧ D (G y) = y)
    (hf : ∀ a ∈ band, |f a| ≤ C) : |holes (N-n) n r G f| ≤ 2 * r * C := by
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_comm 2,mul_assoc,← nsmul_eq_mul]
  refine (sum_le_card_nsmul _ _ (2*C) ?_).trans (by simp)
  intro j hj
  have hj' := mem_range.mp hj
  have h' (k) (hk : k < N-n) := hf _ (hG _ (Ioo_subset_Icc_self (grid_mem hk))).1
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add (h' _ (by rw [h.diff];omega)) (h' _ (by rw [h.diff];omega)))

open intervalIntegral

lemma kernel_mass (ht : 0 ≤ t) (ht' : t < 1) (a : ℝ) :
    (∫ y in (-π)..π, kernel t (a-y)) = 2*π := by
  have hc := kernel_cont (t:=t) (by rwa [abs_of_nonneg ht])
  have hd (y) : HasDerivAt (fun y => -twist t (a-y)) (kernel t (a-y)) y := by
    simpa [Function.comp_def] using! ((twist_deriv ht ht' (a-y)).comp y ((hasDerivAt_id' y).const_sub a)).neg
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y) ((hc.comp (show Continuous (fun y => a-y) by fun_prop)).intervalIntegrable _ _)]
  rw [show a - -π = a-π+2*π by ring,twist_turn]; ring

/-- The kernel has a uniform positive part, so averaging contracts oscillations. -/
lemma avg_lower {e : ℝ → ℝ} {κ A : ℝ} (he : Continuous e) (ht : 0 ≤ t) (ht' : t < 1)
    (hκ : 0 < κ) (hk : ∀ x, κ ≤ kernel t x)
    (hb : ∀ a ∈ band, |e a + avg t e a| ≤ A) (a) (ha : a ∈ band) : -A/2-A/κ ≤ e a := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a,ha⟩ he.continuousOn
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha⟩ he.continuousOn
  have hc (b) : Continuous fun y => kernel t (b-y) := (kernel_cont (by rwa [abs_of_nonneg ht])).comp
    (show Continuous (fun y => b-y) by fun_prop)
  have hp : -π ≤ π := by linarith [pi_pos]
  have h1 : avg t e v ≤ e u := by
    have hi : (∫ y in (-π)..π, kernel t (v-y)*e y) ≤ ∫ y in (-π)..π, kernel t (v-y)*e u := by
      exact integral_mono_on hp (((hc v).mul he).intervalIntegrable _ _)
        (((hc v).mul continuous_const).intervalIntegrable _ _)
        (fun y hy => mul_le_mul_of_nonneg_left (hmax hy) (hκ.le.trans (hk (v-y))))
    rw [integral_mul_const,kernel_mass ht ht'] at hi
    rwa [avg,inv_mul_le_iff₀ (by positivity)]
  have h2 : avg t e v - avg t e u ≤ e u - e v - κ * (e u - e v) := by
    have hi : (∫ y in (-π)..π, kernel t (v-y)*e y - kernel t (u-y)*e y) ≤
        ∫ y in (-π)..π, kernel t (v-y)*e u - kernel t (u-y)*e v - κ * (e u - e v) := by
      refine integral_mono_on hp ((((hc v).mul he).sub ((hc u).mul he)).intervalIntegrable _ _)
        (((((hc v).mul continuous_const).sub ((hc u).mul continuous_const)).sub continuous_const).intervalIntegrable _ _) ?_
      intro y hy
      linarith [mul_nonneg (sub_nonneg.mpr (hk (v-y))) (sub_nonneg.mpr (hmax hy)),
        mul_nonneg (sub_nonneg.mpr (hk (u-y))) (sub_nonneg.mpr (hmin hy))]
    erw [integral_sub (((hc v).mul he).intervalIntegrable _ _) (((hc u).mul he).intervalIntegrable _ _),
      integral_sub ((((hc v).mul continuous_const).sub ((hc u).mul continuous_const)).intervalIntegrable _ _)
        intervalIntegrable_const, integral_const, integral_sub (((hc v).mul continuous_const).intervalIntegrable _ _)
        (((hc u).mul continuous_const).intervalIntegrable _ _),integral_mul_const,integral_mul_const,
        kernel_mass ht ht',kernel_mass ht ht',smul_eq_mul] at hi
    rw [avg,avg,← mul_sub,inv_mul_le_iff₀ (by positivity)]
    linarith!
  have h3 : e u - e v ≤ (2*A)/κ := by
    rw [le_div_iff₀ hκ]
    linarith [(abs_le.mp (hb v hv)).1,(abs_le.mp (hb u hu)).2]
  rw [mul_div_assoc] at h3
  linarith [(show e v ≤ e a from hmin ha),(abs_le.mp (hb v hv)).1]

private lemma kernel_lower (ht : t ∈ Icc 0 T) (hT : T < 1) (x : ℝ) : (1-T^2)/4 ≤ kernel t x := by
  have h := ht.1
  have h' := ht.2
  have hp := kernel_den (show |t| < 1 by rw [abs_of_nonneg h];exact h'.trans_lt hT) x
  have h1 : 1-2*t*cos x+t^2 ≤ 4 := by nlinarith [neg_one_le_cos x]
  rw [kernel,le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1-T^2)/4 by nlinarith)]

/-- The grid equation and quadrature leave only the bounded contribution of the holes. -/
lemma Roots.approx (h : Roots N n r t δ (3*C) x)
    (hT : T < 1) (ht : t ∈ Icc 0 T) (hC : KernelBound T C) (a) (ha : a ∈ band) :
    |(↑(N-n:ℕ):ℝ) * avg (t^2) (slopeMap N x t) a - ∑ i, kernel (t^2) (a-x i)| ≤
    quadErr δ (3*C) C + 2*r*C := by
  obtain ⟨G,hG,hG'⟩ := h.circ.pre
  have hm : 0 < N-n := Nat.sub_pos_of_lt h.lt
  have hsq := le_sq_bound ht hT
  have hs := h.circ.quad (param_bound hT hsq hC ha) hm hG
  rw [deriv_countMap N x ht.1 (ht.2.trans_lt hT),h.split hG' (fun y => kernel (t^2) (a-y))] at hs
  have hb := h.toFit.holes_bound (f:=fun y => kernel (t^2) (a-y)) hG (C:=C) (fun y hy => by
    obtain ⟨u,v⟩ := ha;obtain ⟨t,w⟩ := hy
    exact hC.val _ hsq _ (abs_le.mpr (by constructor <;> linarith)))
  have hp := hC.pos
  have hle : quadErr δ (3*C) C / (↑(N-n:ℕ):ℝ) ≤ quadErr δ (3*C) C :=
    div_le_self (by have := h.circ.pos;unfold quadErr;positivity) (by exact_mod_cast hm)
  rw [abs_le,avg,← mul_assoc,← div_eq_mul_inv]
  constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

lemma slope_zero (h : Fit N n r) : slopeMap N x 0 = fun _ => 1 := by
  funext a
  have hp := h.mpos
  have he : (↑(N-n:ℕ):ℝ) = N - (n:ℝ) := Nat.cast_sub h.lt.le
  simp only [slopeMap,superpose,kernel]
  simp [← he,hp.ne']

/-- Bootstrap for the lower bound on the derivative of the counting function.
This bound is uniform on the entire continuation interval. -/
theorem bootstrap (r : ℕ) (hT : T < 1) (hC : KernelBound T C) :
    ∃ δ > (0:ℝ), δ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ {n : ℕ} {t : ℝ} {x : Fin n → ℝ},
      t ∈ Icc 0 T → Roots N n r t δ (3*C) x → ∀ a ∈ band, δ < slopeMap N x t a := by
  obtain ⟨δ,hδ,hδ',hρ⟩ := density_lower hT
  let A := quadErr δ (3*C) C + 2*r*C
  let κ := (1-T^2)/4
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((A/2+A/κ)/δ))] with N hN n t x ht h a ha
  rcases ht.1.eq_or_lt with rfl|hp
  · rwa [slope_zero h.toFit]
  have ht' := ht.2.trans_lt hT
  have hab : |t| < 1 := by rwa [abs_of_pos hp]
  have hk : 0 < κ := by unfold κ;nlinarith [ht.2]
  let m : ℝ := (N-n:ℕ)
  let D := slopeMap N x t
  let e y := m * D y - N*density t y
  have hc : Continuous D := by
    unfold D;rw [← deriv_countMap N x ht.1 ht']
    exact continuous_iff_continuousAt.mpr fun b => (analytic_countMap N x hab b).deriv.continuousAt
  have he : Continuous e := (continuous_const.mul hc).sub (continuous_const.mul (density_cont hp ht'))
  have hb (b) (hb : b ∈ band) : |e b + avg (t^2) e b| ≤ A := by
    have hv : Continuous (fun y => kernel (t^2) (b-y)) :=
      (kernel_cont (sq_param hab)).comp (show Continuous (fun y => b-y) by fun_prop)
    have ha' : avg (t^2) e b = m * avg (t^2) D b - N * avg (t^2) (density t) b := by
      simp only [e,avg,mul_sub,mul_left_comm (kernel _ _) m,mul_left_comm (kernel _ _) (N:ℝ)]
      rw [integral_sub,integral_const_mul,integral_const_mul]
      · ring
      · exact (continuous_const.mul (hv.mul hc)).intervalIntegrable _ _
      · exact (continuous_const.mul (hv.mul (density_cont hp ht'))).intervalIntegrable _ _
    rw [ha']
    have hs : m * D b = (N:ℝ) * kernel t b - ∑ i, kernel (t^2) (b-x i) :=
      mul_div_cancel₀ _ h.mpos.ne'
    have hh := h.approx hT ht hC b hb
    convert hh using 2
    unfold e
    rw [hs]
    change _ = m * avg (t^2) D b - _
    rw [← density_eq hp ht']
    ring
  have hv := avg_lower he (sq_nonneg t) (pow_lt_one₀ ht.1 ht' (by decide)) hk
    (kernel_lower (le_sq_bound ht hT) hT) hb a ha
  have hm : m ≤ (N:ℝ) := Nat.cast_le.mpr (Nat.sub_le ..)
  have hn : A/2+A/κ < (N:ℝ)*δ := (div_lt_iff₀ hδ).mp hN
  have hρ' := hρ t hp ht.2 a ha
  apply lt_of_mul_lt_mul_left _ h.mpos.le
  change m*δ < m * D a
  unfold e at hv
  linarith [mul_le_mul_of_nonneg_right hm hδ.le, mul_le_mul_of_nonneg_left hρ' h.N₀.le]
