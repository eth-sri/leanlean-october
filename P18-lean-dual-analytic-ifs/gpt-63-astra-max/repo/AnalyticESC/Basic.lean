module

public import AnalyticESC.Defs

@[expose] public section

/-! # Uniform estimates for finite words -/

noncomputable section
open Challenge Set Filter Topology Metric
namespace AnalyticESC

variable (δ : ℝ)

lemma thick : nbhd δ = thickening δ (Complex.ofReal '' I) := by
  ext; simp [nbhd, mem_thickening_iff, dist_eq_norm]

lemma isOpen_nbhd : IsOpen (nbhd δ) := by rw [thick]; exact isOpen_thickening

lemma convex_nbhd : Convex ℝ (nbhd δ) := by
  rw [thick]; exact ((convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap).thickening _

lemma compactI : IsCompact (Complex.ofReal '' I) :=
  isCompact_Icc.image Complex.continuous_ofReal

lemma compactB : IsCompact (closure (nbhd δ)) := by
  rw [thick]; exact compactI.isBounded.thickening.isCompact_closure

lemma doubleB (h : 0 < ε) : closure (nbhd ε) ⊆ nbhd (2 * ε) := by
  rw [thick, thick]
  exact (closure_thickening_subset_cthickening ε _).trans
    (cthickening_subset_thickening' (by positivity) (by linarith) _)

lemma ballB {ε x} (hx : x ∈ I) : ball (x : ℂ) ε ⊆ nbhd ε :=
  fun _ h => ⟨x, hx, mem_ball_iff_norm.mp h⟩

lemma memB {x ε} (h : 0 < ε) (hx : x ∈ I) : (x : ℂ) ∈ nbhd ε :=
  ballB hx (mem_ball_self h)

lemma analytic_re {g : ℂ → ℂ} {x : ℝ} (h : AnalyticAt ℂ g x) :
    AnalyticAt ℝ (fun t : ℝ => (g t).re) x :=
  (Complex.reCLM.analyticAt _).comp ((h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x))

lemma same {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {x a b} (hx : x ∈ I) (hf : HasDerivAt f a x) (hg : HasDerivAt g b x)
    (e : ∀ y ∈ I, f y = g y) : a = b :=
  (uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ hf.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr e (e x hx))

lemma deriv_real {g : ℂ → ℂ} {x} (hx : x ∈ I) (hg : AnalyticAt ℂ g x)
    (h : ∀ y ∈ I, g y = ((g y).re : ℂ)) : deriv g x = ((deriv g x).re : ℂ) := by
  have d := hg.differentiableAt.hasDerivAt
  exact same hx d.comp_ofReal d.real_of_complex.ofReal_comp h

lemma le_sup {α : Type} [TopologicalSpace α] [CompactSpace α] {f : α → ℝ}
    (h : Continuous f) (i : α) : f i ≤ ⨆ j, f j :=
  le_ciSup (isCompact_range h).bddAbove i

variable {N : ℕ} (w : Addr N)

lemma front_add m n : front w (m+n) = front w m ++ front (shift w m) n := by
  simp [shift, List.ofFn_add, add_comm]

lemma front_succ n : front w (n+1) = front w n ++ [w n] := by
  rw [front_add]; simp [shift]

namespace IFS

variable (Φ : IFS N) {z : ℂ} {x : ℝ}

lemma mem (hx : x ∈ I) : (x : ℂ) ∈ Φ.tube := memB Φ.ε_pos hx

lemma analyticF i (hz : z ∈ closure Φ.tube) : AnalyticAt ℂ (Φ.f i) z :=
  (Φ.inClass i).differentiableOn.analyticOnNhd (isOpen_nbhd _) z (doubleB Φ.ε_pos hz)

lemma cmax_nonneg : 0 ≤ Φ.cmax :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

private lemma compactNorm i :
    IsCompact (range fun z : closure Φ.tube => ‖deriv (Φ.f i) z‖) := by
  have := isCompact_iff_compactSpace.mp (compactB Φ.ε)
  exact isCompact_range (continuous_iff_continuousAt.mpr fun z =>
    ((Φ.analyticF i z.2).deriv.continuousAt.comp continuous_subtype_val.continuousAt).norm)

private lemma neB : Nonempty (closure Φ.tube) := ⟨⟨_, subset_closure (Φ.mem unitInterval.zero_mem)⟩⟩

lemma cmax_lt {c : ℝ} (hc : 0 < c)
    (h : ∀ i, ∀ z ∈ closure Φ.tube, ‖deriv (Φ.f i) z‖ < c) : Φ.cmax < c := by
  rcases isEmpty_or_nonempty (Fin N) with hN|hN
  · simpa [cmax, Challenge.cmax]
  have := Φ.neB
  refine Finite.ciSup_lt_iff.mpr fun i => ?_
  obtain ⟨z,hz⟩ := (Φ.compactNorm i).sSup_mem (range_nonempty _)
  exact hz.ge.trans_lt (h i _ z.2)

lemma cmax_lt_one : Φ.cmax < 1 := Φ.cmax_lt one_pos fun i => (Φ.inClass i).norm_deriv_lt_one

lemma decay : Tendsto (fun n : ℕ => Φ.cmax ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one

lemma cmin_pos : 0 < Φ.cmin := by
  have := Φ.neB
  refine Finite.lt_ciInf_iff.mpr ?_
  rintro (_|i)
  · exact one_pos
  obtain ⟨z,hz⟩ := (Φ.compactNorm i).sInf_mem (range_nonempty _)
  exact (norm_pos_iff.mpr ((Φ.inClass i).deriv_ne_zero _ z.2)).trans_le hz.le

lemma cmin_le_one : Φ.cmin ≤ 1 := Finite.ciInf_le_of_le none le_rfl

lemma letter i (hz : z ∈ Φ.tube) : ‖deriv (Φ.f i) z‖ ∈ Icc Φ.cmin Φ.cmax :=
  ⟨Finite.ciInf_le_of_le (some i) (ciInf_le (Φ.compactNorm i).bddBelow ⟨z,subset_closure hz⟩),
   Finite.le_ciSup_of_le i (le_ciSup (Φ.compactNorm i).bddAbove ⟨z,subset_closure hz⟩)⟩

lemma posC (hN : 0 < N) : 0 < Φ.cmax :=
  let h := Φ.letter ⟨0,hN⟩ (Φ.mem unitInterval.zero_mem)
  Φ.cmin_pos.trans_le (h.1.trans h.2)

@[simp] lemma comp_nil : Φ.comp [] = id := rfl
@[simp] lemma comp_cons i w : Φ.comp (i :: w) = Φ.f i ∘ Φ.comp w := rfl

lemma comp_append u v : Φ.comp (u ++ v) = Φ.comp u ∘ Φ.comp v := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [ih, Function.comp_assoc]

lemma maps w : MapsTo (Φ.comp w) Φ.tube Φ.tube := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i _ ih => exact fun _ h => (Φ.inClass i).mapsTo _ (subset_closure (ih h))

lemma hol w : AnalyticOnNhd ℂ (Φ.comp w) Φ.tube := by
  intro z hz
  induction w with
  | nil => exact analyticAt_id
  | cons i w ih => exact (Φ.analyticF i (subset_closure (Φ.maps w hz))).comp ih

lemma contI {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f Φ.tube) : Continuous fun x : I => f x :=
  a.continuousOn.comp_continuous (by fun_prop) fun x => Φ.mem x.2

lemma deriv_append u v (hz : z ∈ Φ.tube) :
    Φ.jac (u ++ v) z = Φ.jac u (Φ.comp v z) * Φ.jac v z := by
  rw [jac, comp_append]
  exact deriv_comp z (Φ.hol u _ (Φ.maps v hz)).differentiableAt (Φ.hol v _ hz).differentiableAt

variable (w : Word N) (hz : z ∈ Φ.tube) (hx : x ∈ I)

include hz in
lemma bounds : ‖Φ.jac w z‖ ∈ Icc (Φ.cmin ^ w.length) (Φ.cmax ^ w.length) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h := Φ.letter i (Φ.maps w hz)
    have := Φ.cmin_pos
    erw [Φ.deriv_append [i] w hz, norm_mul, List.length_cons, pow_succ', pow_succ']
    have := Φ.cmax_nonneg
    constructor <;> gcongr <;> simp_all

include hz in
lemma nz : Φ.jac w z ≠ 0 :=
  norm_pos_iff.mp ((pow_pos Φ.cmin_pos _).trans_le (Φ.bounds _ hz).1)

def R (x : ℝ) := (Φ.comp w x).re

/-- On real inputs in the tube, restriction commutes with composition. -/
lemma restrict v (hx : (x:ℂ) ∈ Φ.tube) :
    Φ.comp v x = ↑(realComp (fun i => Φ.R [i]) v x) := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [comp_cons, Function.comp_apply, ih]
    exact Complex.ext rfl ((Φ.inClass i).im_eq_zero _ (doubleB Φ.ε_pos (subset_closure (ih ▸ Φ.maps v hx))))

include hx in
lemma real : Φ.comp w x = (Φ.R w x : ℂ) := by
  rw [R, Φ.restrict w (Φ.mem hx),Complex.ofReal_re]

lemma toI : MapsTo (Φ.R w) I I := by
  intro x hx
  rw [R, Φ.restrict w (Φ.mem hx),Complex.ofReal_re]
  induction w with
  | nil => exact hx
  | cons i _ ih => exact (Φ.inClass i).re_mem_I _ ih

section
include hx

lemma realD : Φ.jac w x = ((Φ.jac w x).re : ℂ) :=
  deriv_real hx (Φ.hol w _ (Φ.mem hx)) fun _ => Φ.real w

lemma realD_norm : |(Φ.jac w x).re| = ‖Φ.jac w x‖ :=
  Complex.abs_re_eq_norm.mpr (congrArg Complex.im (Φ.realD w hx))

lemma nzR : (Φ.jac w x).re ≠ 0 :=
  Complex.ofReal_ne_zero.mp ((Φ.realD w hx) ▸ Φ.nz w (Φ.mem hx))

lemma hasR : HasDerivAt (Φ.R w) (Φ.jac w x).re x :=
  (Φ.hol w _ (Φ.mem hx)).differentiableAt.hasDerivAt.real_of_complex

end

lemma analyticR : AnalyticOnNhd ℝ (Φ.R w) I := fun _ h => analytic_re (Φ.hol w _ (Φ.mem h))

lemma R_append u v (hx : x ∈ I) : Φ.R (u ++ v) x = Φ.R u (Φ.R v x) := by
  rw [R, comp_append, Function.comp_apply, Φ.real v hx]; rfl

lemma lipC {y} (hx : z ∈ Φ.tube) (hy : y ∈ Φ.tube) :
    ‖Φ.comp w z - Φ.comp w y‖ ≤ Φ.cmax ^ w.length * ‖z-y‖ :=
  (convex_nbhd Φ.ε).norm_image_sub_le_of_norm_deriv_le (fun _ h => (Φ.hol w _ h).differentiableAt)
    (fun _ h => (Φ.bounds w h).2) hy hx

lemma lip {y} (hx : x ∈ I) (hy : y ∈ I) :
    |Φ.R w x - Φ.R w y| ≤ Φ.cmax ^ w.length * |x-y| := by
  simpa [R, ← Complex.ofReal_sub] using (Complex.abs_re_le_norm _).trans (Φ.lipC w (Φ.mem hx) (Φ.mem hy))

lemma contract {v : Word N} (hv : 0 < v.length) {y} (hx : x ∈ I) (hy : y ∈ I) (ne : x ≠ y) :
    |Φ.R v x - Φ.R v y| < |x-y| :=
  (Φ.lip v hx hy).trans_lt (mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr ne))
    (pow_lt_one₀ Φ.cmax_nonneg Φ.cmax_lt_one hv.ne'))

/-- The extra open condition needed for the dimension statement. -/
def Free := ¬ ∃ x : I, ∀ i, (Φ.f i x).re = x

end IFS

/-! ## Constructing IFSs using only derivative estimates on the real interval
-/

lemma buildIFS {U : Set ℂ} (ho : IsOpen U) (hu : ∀ x ∈ I, (x:ℂ) ∈ U)
    {f : Family N} (c : Scale)
    (hd : ∀ i, DifferentiableOn ℂ (f i) U) (him : ∀ i, ∀ x : ℝ, (x : ℂ) ∈ U → (f i x).im = 0)
    (hI : ∀ i, ∀ x ∈ I, (f i x).re ∈ I)
    (hb : ∀ i, ∀ x ∈ I, deriv (f i) x ≠ 0 ∧ ‖deriv (f i) x‖ < c.val) :
    ∃ ε > 0, (∀ i, InClass ε (f i)) ∧ cmax ε f < c.val := by
  let V i := U ∩ deriv (f i) ⁻¹' {z | z ≠ 0 ∧ ‖z‖ < c.val}
  have hv i : IsOpen (V i) := ((hd i).deriv ho).continuousOn.isOpen_inter_preimage ho
    (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const))
  obtain ⟨δ,hδ,h⟩ := compactI.exists_thickening_subset_open (isOpen_iInter_of_finite hv)
    (image_subset_iff.mpr fun x hx => mem_iInter.mpr fun i => ⟨hu x hx,hb i x hx⟩)
  let ε := δ/2
  have he := half_pos hδ
  have hV i : nbhd (2 * ε) ⊆ V i := by
    rw [thick, mul_div_cancel₀ _ two_ne_zero]; exact h.trans (iInter_subset _ _)
  have cl i := (doubleB he).trans (hV i)
  suffices ∀ i, InClass ε (f i) from
    ⟨_,he,this,IFS.cmax_lt ⟨f,ε,he,this⟩ c.2.1 fun i _ hz => (cl i hz).2.2⟩
  intro i
  refine ⟨(hd i).mono ((hV i).trans inter_subset_left), fun _ hx => him i _ (hV i hx).1, hI i, ?_,
    fun _ hz => (cl i hz).2.1, fun _ hz => (cl i hz).2.2.trans c.2.2⟩
  intro z hz
  have e := closure_thickening_subset_cthickening ε _ (show z ∈ closure _ from (thick ε) ▸ hz)
  rw [compactI.cthickening_eq_biUnion_closedBall he.le] at e
  obtain ⟨_,⟨x,hx,rfl⟩,h₁⟩ := mem_iUnion₂.mp e
  have hfx : f i x = ((f i x).re : ℂ) := Complex.ext rfl (him _ _ (hu _ hx))
  refine ⟨_,hI i x hx, ?_⟩
  rw [← hfx]
  have mv := (convex_nbhd ε).closure.norm_image_sub_le_of_norm_deriv_le
    (fun _ hy => (hd i).differentiableAt (ho.mem_nhds (cl i hy).1)) (fun _ hy => (cl i hy).2.2.le)
    (subset_closure (memB he hx)) hz
  have := c.2.1
  grw [mv,mem_closedBall_iff_norm.mp h₁]
  exact mul_lt_of_lt_one_left he c.2.2

end AnalyticESC
