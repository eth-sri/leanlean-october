module

public import AnalyticESC.Projection

@[expose] public section

/-!
# Analytic conjugacy to similarities

## Integrating a dual projection

We need no separate linearisation theorem. The Poincaré lemma on the convex tube gives
both primitives needed to construct the coordinate with logarithmic derivative `H`.
-/

noncomputable section
open Challenge Set Filter Topology
namespace AnalyticESC

/-- Only evaluated on the real axis (including the real images of `I`). -/
def logD (g : ℝ → ℝ) (z : ℂ) : ℂ := ↑(deriv (deriv g) z.re / deriv g z.re)

lemma constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (h : ∀ x ∈ I, HasDerivAt f 0 x) {x y} (hx : x ∈ I) (hy : y ∈ I) : f x = f y := by
  have b := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hz => (h _ hz).hasDerivWithinAt) (fun _ _ => norm_zero.le) hy hx
  simpa [sub_eq_zero] using b

namespace IFS
variable {N : ℕ} (Φ : IFS N)

lemma H_real w {x} (hx : x ∈ I) : Φ.H w x = ((Φ.H w x).re : ℂ) := by
  refine (isClosed_eq continuous_id (Complex.continuous_ofReal.comp Complex.continuous_re)).mem_of_tendsto
    (Φ.limD w (Φ.mem hx)) (Eventually.of_forall fun n => ?_)
  generalize (front w n).reverse = v
  have e := deriv_real hx (Φ.hol v _ (Φ.mem hx)).deriv fun _ => Φ.realD v
  rw [D, e, Φ.realD v hx, ← Complex.ofReal_div]; rfl

/-- A real analytic coordinate with the prescribed distortion. -/
lemma coordinate w : ∃ g, IsAnalyticCoord g ∧ (∀ x ∈ I, deriv g x ≠ 0) ∧
    EqI (logD g) (Φ.H w) := by
  have prim {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f Φ.tube) :
      ∃ g, AnalyticOnNhd ℂ g Φ.tube ∧ ∀ x ∈ I, HasDerivAt g (f x) (x : ℂ) := by
    obtain ⟨g,d⟩ := (convex_nbhd _).exists_forall_hasDerivWithinAt a.differentiableOn
    have h : DifferentiableOn ℂ g Φ.tube := fun _ hx => (d _ hx).differentiableWithinAt
    exact ⟨g,h.analyticOnNhd (isOpen_nbhd _), fun x hx =>
      (d _ (Φ.mem hx)).hasDerivAt ((isOpen_nbhd _).mem_nhds (Φ.mem hx))⟩
  obtain ⟨F,hF,dF⟩ := prim (Φ.series w).1
  let u z := Complex.exp (F z - F 0)
  obtain ⟨v,hv,dv⟩ := prim (f := u) fun z hz => ((hF z hz).sub analyticAt_const).cexp
  let g (x : ℝ) := (v x).re
  have hg : AnalyticOnNhd ℝ g I := fun x hx => analytic_re (hv _ (Φ.mem hx))
  have eq x (hx : x ∈ I) : Complex.ofReal (deriv g x) = u x ∧ 0 < deriv g x := by
    have t := constant (f := fun x : ℝ => F x - ((F x).re : ℂ)) (fun y hy =>
      ((dF y hy).comp_ofReal.sub (dF y hy).real_of_complex.ofReal_comp).congr_deriv
        (sub_eq_zero.mpr (Φ.H_real w hy))) hx unitInterval.zero_mem
    have d : deriv g x = (u x).re := (dv x hx).real_of_complex.deriv
    simp at t
    simp [d,u,sub_eq_sub_iff_sub_eq_sub.mp t,← Complex.ofReal_sub,← Complex.ofReal_exp, Real.exp_pos]
  refine ⟨g, ⟨hg, (strictMonoOn_of_deriv_pos (convex_Icc ..) hg.continuousOn
    fun x hx => (eq x (interior_subset hx)).2).injOn⟩, fun x hx => (eq x hx).2.ne', ?_⟩
  rintro ⟨x,hx⟩
  have dn := same hx (hg.deriv x hx).differentiableAt.hasDerivAt.ofReal_comp ((dF x hx).sub_const (F 0)).cexp.comp_ofReal
    fun y hy => (eq y hy).1
  rw [logD, Complex.ofReal_re,Complex.ofReal_div, dn, (eq x hx).1]
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

/-!
## Affine conjugacy via invariant logarithmic derivative

For a fixed coordinate `g`, differentiate the slope `(g ∘ F)' / g'`.
It is constant precisely when the distortion of `g` is fixed under
pullback by `F`. Both directions will use this same calculation.
-/

def Sim v (g : ℝ → ℝ) := ∃ a t : ℝ,
  a ≠ 0 ∧ |a| < 1 ∧ ∀ x ∈ I, g (Φ.R v x) = a * g x + t

variable {v : Word N} {g : ℝ → ℝ} (hv : 0 < v.length) (hg : IsAnalyticCoord g)
  (hn : ∀ x ∈ I, deriv g x ≠ 0)
include hg

lemma slope_eq {a t}
    (e : ∀ x ∈ I, g (Φ.R v x) = a * g x + t) x (hx : x ∈ I) :
    deriv g (Φ.R v x) * (Φ.jac v x).re = a * deriv g x :=
  same hx ((hg.1 _ (Φ.toI v hx)).differentiableAt.hasDerivAt.comp x (Φ.hasR v hx))
    (((hg.1 x hx).differentiableAt.hasDerivAt.const_mul a).add_const t) e

include hv hn in
lemma sim_iff : Φ.Sim v g ↔ ∀ ⦃x⦄, x ∈ I → Φ.T v (logD g) x = logD g x := by
  let k (x : ℝ) : ℂ := ↑(deriv g (Φ.R v x)) * Φ.jac v x / ↑(deriv g x)
  have nz := fun x hx => Complex.ofReal_ne_zero.mpr (hn x hx)
  have dk x (hx : x ∈ I) : HasDerivAt k (k x * (Φ.T v (logD g) x - logD g x)) x := by
    apply ((((hg.1.deriv _ (Φ.toI v hx)).differentiableAt.hasDerivAt.comp x
      (Φ.hasR v hx)).ofReal_comp.mul (Φ.hol v _ (Φ.mem hx)).deriv.differentiableAt.hasDerivAt.comp_ofReal).div
      (hg.1.deriv x hx).differentiableAt.hasDerivAt.ofReal_comp (nz x hx)).congr_deriv
    simp only [Pi.mul_apply,Function.comp_apply, Complex.ofReal_mul, ← Φ.realD v hx, k, T, D, logD,Complex.ofReal_re, Complex.ofReal_div, ← R.eq_def]
    field_simp [nz x hx,nz _ (Φ.toI v hx),Φ.nz v (Φ.mem hx)]
    ring
  have eq x (hx : x ∈ I) (a : ℝ) : k x = a ↔
      deriv g (Φ.R v x) * (Φ.jac v x).re = a * deriv g x := by
    unfold k; rw [div_eq_iff (nz x hx), Φ.realD v hx]
    norm_cast
  constructor
  · rintro ⟨a,t,ha,_,e⟩ x hx
    have l y (hy : y ∈ I) := (eq y hy a).mpr (Φ.slope_eq hg e y hy)
    have d := same hx (dk x hx) (hasDerivAt_const x (a : ℂ)) l
    simpa [l x hx,ha,sub_eq_zero] using d
  · intro inv
    obtain ⟨p,hp,fp⟩ := exists_mem_Icc_isFixedPt (Φ.analyticR v).continuousOn zero_le_one
      (Φ.toI v unitInterval.zero_mem).1 (Φ.toI v unitInterval.one_mem).2
    let a := (Φ.jac v p).re
    have e : k p = (a : ℂ) := (eq p hp a).mpr (by rw [fp.eq,mul_comm])
    refine ⟨a,g (Φ.R v 0) - a * g 0, ?_, ?_, ?_⟩
    · exact Φ.nzR v hp
    · rw [Φ.realD_norm v hp]
      exact (Φ.bounds _ (Φ.mem hp)).2.trans_lt (pow_lt_one₀ Φ.cmax_nonneg Φ.cmax_lt_one hv.ne')
    · have d (x) (hx : x ∈ I) : HasDerivAt (fun y => g (Φ.R v y) - a * g y) 0 x := by
        apply (((hg.1 _ (Φ.toI v hx)).differentiableAt.hasDerivAt.comp x (Φ.hasR v hx)).sub
          ((hg.1 x hx).differentiableAt.hasDerivAt.const_mul a)).congr_deriv
        exact sub_eq_zero.mpr ((eq x hx a).mp
          ((constant (f := k) (fun y hy => by simpa [inv hy] using dk y hy) hx hp).trans e))
      exact fun x hx => sub_eq_iff_eq_add'.mp (constant d hx unitInterval.zero_mem)

include hv in
/-- The finite set of critical points of the conjugacy is forward invariant.
An injective contraction must fix every point of a finite invariant set. -/
lemma critical_fixed (hs : Φ.Sim v g)
    {x} (hx : x ∈ I) (hz : deriv g x = 0) : Φ.R v x = x := by
  obtain ⟨a,t,ha,-,e⟩ := hs
  let S := {y | y ∈ I ∧ deriv g y = 0 ∧ Φ.R v y ≠ y}
  have fin : S.Finite := by
    rcases hg.1.deriv.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with zero|ne
    · exact (zero_ne_one (hg.2 unitInterval.zero_mem unitInterval.one_mem (constant (fun y hy =>
        (hg.1 y hy).differentiableAt.hasDerivAt.congr_deriv (zero hy)) unitInterval.zero_mem unitInterval.one_mem))).elim
    exact (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin ne).subset fun _ h => ⟨h.1,not_not.mpr h.2.1⟩
  by_contra hn
  obtain ⟨y,⟨hy,hd,ne⟩,hm⟩ := fin.exists_minimalFor (fun y => |Φ.R v y - y|) _ ⟨x,hx,hz,hn⟩
  have h := Φ.toI v hy
  have lt := Φ.contract hv h hy ne
  refine lt.not_ge (hm (j := Φ.R v y) ⟨h,?_,?_⟩ lt.le)
  · simpa [hd,Φ.nzR v hy] using Φ.slope_eq hg e y hy
  · intro b
    have q := e _ h
    rw [b] at q
    exact ne (hg.2 h hy (by grind))

/-!
## Uniqueness of the invariant distortion

The same contraction argument works for all addresses of the full shift
and for repetitions of a given block. In particular it also deals with the
case of a conjugate pair whose fixed points coincide.
-/

variable {m : ℕ}
include hn

lemma unique (hm : 0 < m) (W : Set (Addr N))
    (step : ∀ w ∈ W, Φ.Sim (front w m).reverse g ∧ shift w m ∈ W) :
    ∀ w ∈ W, EqI (logD g) (Φ.H w) := by
  have hc : ContinuousOn (fun x : ℝ => logD g x) I := Complex.continuous_ofReal.comp_continuousOn
    (hg.1.deriv.deriv.continuousOn.div hg.1.deriv.continuousOn hn)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B,-,-,hB⟩ := Φ.boundDH
  have b (k : ℕ) : ∀ w ∈ W, ∀ x ∈ I, ‖logD g x - Φ.H w x‖ ≤ (A+B) * Φ.cmax ^ k := by
    induction k with
    | zero =>
      intro w _ x hx
      rw [pow_zero, mul_one]; exact norm_sub_le_of_le (hA x hx) (hB w _ (Φ.mem hx))
    | succ k ih =>
      intro w hw x hx
      obtain ⟨s,t⟩ := step w hw
      have inv := (Φ.sim_iff (by simpa) hg hn).mp s
      rw [Φ.splitH w m (Φ.mem hx), ← inv hx, T, T, add_sub_add_left_eq_sub,
        ← sub_mul, Φ.real _ hx, pow_succ, ← mul_assoc]
      apply norm_mul_le_of_le (ih _ t _ (Φ.toI _ hx))
      exact (Φ.bounds _ (Φ.mem hx)).2.trans (pow_le_of_le_one Φ.cmax_nonneg Φ.cmax_lt_one.le (by simpa using hm.ne'))
  rintro w hw ⟨x,hx⟩
  simpa [sub_eq_zero] using ge_of_tendsto' (Φ.decay.const_mul (A+B)) fun k => b k w hw x hx

/-- The unique invariant field for a word is the projection of its periodic repetition
in reverse order. This also applies to the one-letter case. -/
lemma sim_cycle (w : Addr N) (hm : 0 < m) (p : shift w m = w) :
    Φ.Sim (front w m).reverse g ↔ EqI (logD g) (Φ.H w) := by
  constructor
  · exact fun s => Φ.unique hg hn hm {w} (by rintro _ rfl; exact ⟨s,p⟩) _ rfl
  intro e
  apply (Φ.sim_iff (by simpa) hg hn).mpr
  intro x hx
  have h := Φ.splitH w m (Φ.mem hx)
  rw [T, Φ.real _ hx, e ⟨_,Φ.toI _ hx⟩, e ⟨x,hx⟩]
  rw [T,Φ.real _ hx,p] at h
  exact h.symm

lemma sim_period (hm : 0 < m) (i : Block N m) :
    Φ.Sim (List.ofFn i) g ↔ EqI (logD g) (Φ.H (periodic hm (i ∘ Fin.rev))) := by
  have e : (front (periodic hm (i ∘ Fin.rev)) m).reverse = List.ofFn i := by
    refine List.ext_getElem (by simp) fun n h _ => ?_
    simp [periodic,Nat.mod_eq_of_lt (show m-1-n < m by omega)]
    congr 1; ext; simp [Fin.val_rev] at h ⊢; omega
  simpa only [e] using
    Φ.sim_cycle hg hn (periodic hm (i ∘ Fin.rev)) hm (by funext; simp [shift,periodic])

end IFS
end AnalyticESC
