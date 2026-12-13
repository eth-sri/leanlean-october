module

public import AnalyticESC.Dimension

@[expose] public section

/-!
# Gibbs estimates on cylinders

The bound on the finite dual projections is precisely a Lipschitz
bound on the logarithm of the derivative. Use it both for Bowen's
hypothesis and to evaluate any Gibbs cylinder at any tail point.
-/

noncomputable section
open Challenge Set Filter Topology MeasureTheory Real
namespace AnalyticESC

/-- A quantity between constant multiples of `p^n` has logarithmic
rate `log p`. Used for pressure, local mass, and length scales alike. -/
lemma growth {α : Type} {l : Filter α} {n : α → ℕ} (tn : Tendsto n l atTop)
    {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) {f : α → ℝ}
    (e : ∀ r, f r ∈ Icc (a * p ^ n r) (b * p ^ n r)) :
    (∀ r, 0 < f r) ∧ Tendsto (fun r => log (f r) / n r) l (𝓝 (log p)) := by
  have pos r := (mul_pos ha (pow_pos hp _)).trans_le (e r).1
  have lim k (hk : 0 < k) : Tendsto (fun r => log (k * p ^ n r) / n r) l (𝓝 (log p)) := by
    have u : Tendsto (fun r => log k / n r) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tn)
    rw [← zero_add (log p)]
    apply (u.add_const _).congr'
    filter_upwards [tn.eventually_ne_atTop 0] with r hr
    rw [log_mul hk.ne' (by positivity), log_pow, add_div, mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨pos,tendsto_of_tendsto_of_tendsto_of_le_of_le (lim _ ha) (lim _ hb) (fun r => ?_) (fun r => ?_)⟩
  all_goals have := pos r; obtain ⟨u,v⟩ := e r; gcongr

variable {N : ℕ}

def cut (n : ℕ) (x : Addr N) (k : Fin n) := x k

namespace IFS
variable (Φ : IFS N)

lemma distortion : ∃ C ≥ 0, ∀ v, ∀ x ∈ I, ∀ y ∈ I,
    |log ‖Φ.jac v x‖ - log ‖Φ.jac v y‖| ≤ C * |x-y| := by
  obtain ⟨C,hC,h,-⟩ := Φ.boundDH
  refine ⟨C,hC,fun v x hx y hy => ?_⟩
  rw [← Φ.realD_norm v hx, ← Φ.realD_norm v hy, log_abs, log_abs]
  have d x (hx : x ∈ I) :=
    (Φ.hol v _ (Φ.mem hx)).deriv.differentiableAt.hasDerivAt.real_of_complex.log
      (Φ.nzR v hx)
  refine (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hz => (d _ hz).hasDerivWithinAt) (fun z hz => ?_) hy hx
  apply le_trans _ (h v _ (Φ.mem hz))
  rw [D, norm_div, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Φ.realD_norm _ hz]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)

lemma gibbs_exists (hB : BowenGibbsStatement) (hN : 0 < N) {s} (hs : 0 ≤ s) :
    ∃ ν : Measure (Addr N), IsProbabilityMeasure ν ∧ IsGibbsMeasure (potential Φ.f s) ν := by
  obtain ⟨C,hC,d⟩ := Φ.distortion
  have hc := Φ.posC hN
  obtain ⟨a,ha⟩ := exists_gt (max (s*C/Φ.cmax) (s*(log Φ.cmax - log Φ.cmin)))
  obtain ⟨ha,h'⟩ := max_lt_iff.mp ha
  apply hB hN _ (lt_of_le_of_lt (by positivity) ha) hc Φ.cmax_lt_one
  rintro (_|k) x y h
  · have bd (w : Addr N) : potential Φ.f s w ∈ Icc (s * log Φ.cmin) (s * log Φ.cmax) := by
      obtain ⟨lo,hi⟩ := Φ.letter (w 0) (Φ.mem (Φ.proj (shift w 1)))
      have := Φ.cmin_pos
      have := this.trans_le lo
      constructor <;> unfold potential <;> gcongr
      · exact lo
      exact hi
    rw [pow_zero,mul_one,abs_le]
    have := bd x; have := bd y; grind
  · have eq := Φ.proj_lip (u := shift x 1) (v := shift y 1) (n := k)
      (congrArg List.ofFn (funext fun i => h _ (Nat.succ_lt_succ i.2)))
    rw [Real.dist_eq] at eq; unfold shift at eq
    rw [potential, potential, h 0 (Nat.succ_pos _), ← mul_sub, abs_mul, abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (d [y 0] _ (Φ.proj _) _ (Φ.proj _)) hs).trans ?_
    grw [eq]
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    gcongr ?_ * _; exact ((div_lt_iff₀ hc).mp ha).le

lemma birkhoff s x m :
    ∑ k ∈ Finset.range m, potential Φ.f s (shift x k) =
      s * log ‖Φ.jac (front x m) (Φ.natProj (shift x m))‖ := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    let y := shift x 1
    have z := Φ.proj (shift y m)
    have e : Φ.comp (front y m) (Φ.natProj (shift y m)) = (Φ.natProj y : ℂ) :=
      (Φ.real _ z).trans (congrArg Complex.ofReal (Φ.splitProj y m).symm)
    rw [Finset.sum_range_succ',add_comm m 1,front_add,add_comm 1 m]
    erw [ih y, Φ.deriv_append _ _ (Φ.mem z), e, norm_mul,
      log_mul (norm_ne_zero_iff.mpr (Φ.nz _ (Φ.mem (Φ.proj y))))
        (norm_ne_zero_iff.mpr (Φ.nz _ (Φ.mem z))), mul_add, add_comm]; rfl

/-- Uniform distortion estimates, also for unions and with arbitrary evaluation points. -/
def Cylinders (ν : Measure (Addr N)) (s P a b : ℝ) :=
  ∀ n (W : Finset (Block N n)) (d : Block N n → ℝ),
      (∀ v ∈ W, ∃ z : I, ‖Φ.jac (List.ofFn v) z‖ = d v) →
      exp (P*n) * ν.real (cut n ⁻¹' (W : Set _)) ∈ Icc (a * ∑ v ∈ W, d v ^ s) (b * ∑ v ∈ W, d v ^ s)

/-- At the zero of the pressure, the exponential normalization in the Gibbs
property disappears. Estimate arbitrary unions of cylinders, with the derivative
evaluated at a point of our choosing for each word. -/
lemma cylinders (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (hz : Tendsto (pressureRatio Φ.f s) atTop (𝓝 0)) {ν : Measure (Addr N)} [IsProbabilityMeasure ν]
    (hg : IsGibbsMeasure (potential Φ.f s) ν) :
    ∃ a > 0, ∃ b > 0, Φ.Cylinders ν s 0 a b := by
  obtain ⟨C,hC,h⟩ := Φ.distortion
  obtain ⟨c,hc,c',hc',P,g⟩ := hg
  let a := c * exp (-(s*C))
  let b := c' * exp (s*C)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have est : Φ.Cylinders ν s P a b := by
    intro n W d hd
    suffices raw : ∀ v ∈ W, exp (P*n) * ν.real (cut n ⁻¹' {v}) ∈ Icc (a * d v ^ s) (b * d v ^ s) by
      have hm : Measurable (cut (N := N) n) := Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
      rw [← sum_measureReal_preimage_singleton _ (fun v _ => hm (measurableSet_singleton v)), mem_Icc]
      simp only [Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun v hv => (raw v hv).1, Finset.sum_le_sum fun v hv => (raw v hv).2⟩
    intro v hv
    obtain ⟨z,e⟩ := hd v hv
    let x (i : ℕ) := if h : i < n then v ⟨i,h⟩ else ⟨0,hN⟩
    have ex : front x n = List.ofFn v := by simp [x]
    have ey : {y | ∀ i < n, y i = x i} = cut n ⁻¹' {v} := by
      ext; simp +contextual [cut,x,funext_iff,Fin.forall_iff]
    obtain ⟨l,r⟩ := g x n
    erw [Φ.birkhoff s x,ex,ey] at l r
    have hy := Φ.proj (shift x n)
    have bound := abs_le.mp ((h (List.ofFn v) z z.2 _ hy).trans (mul_le_of_le_one_right hC (diamI z.2 hy)))
    rw [← e,rpow_def_of_pos (norm_pos_iff.mpr (Φ.nz _ (Φ.mem z.2)))]
    constructor <;> [grw [← l]; grw [r]] <;>
      dsimp [a,b] <;> rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add] <;>
      gcongr _ * exp ?_ <;> nlinarith [bound.1,bound.2]
  have bounds n : pressureSum Φ.f s n ∈ Icc (b⁻¹ * exp P ^ n) (a⁻¹ * exp P ^ n) := by
    rw [← exp_nat_mul, mul_comm _ P, mem_Icc, inv_mul_le_iff₀ hb, le_inv_mul_iff₀ ha, and_comm]
    simpa [pressureSum,B,comp] using est n Finset.univ (fun v => Φ.B (List.ofFn v)) (fun _ _ => Φ.maxB _)
  have lim := (growth (tendsto_add_atTop_nat 1) (inv_pos.mpr hb) (inv_pos.mpr ha) (exp_pos P)
    (f := fun n => pressureSum Φ.f s (n+1)) fun n => bounds (n+1)).2
  rw [log_exp] at lim
  exact ⟨a,ha,b,hb,tendsto_nhds_unique lim hz ▸ est⟩

end IFS
end AnalyticESC
