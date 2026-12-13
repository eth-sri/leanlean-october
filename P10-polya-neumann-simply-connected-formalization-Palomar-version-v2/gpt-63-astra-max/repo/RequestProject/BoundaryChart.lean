module

public import RequestProject.ArcLength

/-! # Lipschitz boundary charts

Straightening a graph gives a homeomorphism. We use the fact that the projection
onto the last coordinate is open to pass to closures on either side of the graph.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

/-- A Lipschitz chart of `Ω` at `p`: after the rigid motion `w ↦ c (w - p)`, inside the box
`|x| < r`, `|y| < h`, the domain is the region above the graph of the `K`-Lipschitz function `f`
(with `f 0 = 0`, and the graph over `|x| < r` inside the box). -/
def IsChartAt (Ω : Set ℂ) (p c : ℂ) (r h : ℝ) (K : NNReal) (f : ℝ → ℝ) : Prop :=
  ‖c‖ = 1 ∧ 0 < r ∧ 0 < h ∧ LipschitzWith K f ∧ f 0 = 0 ∧ (∀ x : ℝ, |x| < r → |f x| < h) ∧
    ∀ w : ℂ, |(c * (w - p)).re| < r → |(c * (w - p)).im| < h →
      (w ∈ Ω ↔ f (c * (w - p)).re < (c * (w - p)).im)

lemma IsLipschitzDomain.exists_chart {Ω : Set ℂ} (hL : IsLipschitzDomain Ω) {p : ℂ}
    (hp : p ∈ frontier Ω) : ∃ (c : ℂ) (r h : ℝ) (K : NNReal) (f : ℝ → ℝ),
      IsChartAt Ω p c r h K f :=
  hL.2 p hp

/-- The graph point of a chart with abscissa `x`. -/
def chartPt (p c : ℂ) (f : ℝ → ℝ) (x : ℝ) : ℂ := p + conj c * ((x : ℂ) + (f x : ℂ) * Complex.I)

lemma mul_chartPt_sub {p c : ℂ} (hc : ‖c‖ = 1) (f : ℝ → ℝ) (x : ℝ) :
    c * (chartPt p c f x - p) = (x : ℂ) + (f x : ℂ) * Complex.I := by
  have : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  simp only [chartPt, add_sub_cancel_left, ← mul_assoc, this, one_mul]

lemma re_mul_chartPt_sub {p c : ℂ} (hc : ‖c‖ = 1) (f : ℝ → ℝ) (x : ℝ) :
    (c * (chartPt p c f x - p)).re = x := by
  rw [mul_chartPt_sub hc]; simp

lemma norm_mul_sub {c : ℂ} (hc : ‖c‖ = 1) (w p : ℂ) : ‖c * (w - p)‖ = ‖w - p‖ := by
  rw [norm_mul,hc,one_mul]

/-- The graph map of a chart is `(1 + K)`-Lipschitz. -/
lemma lipschitzWith_chartPt {p c : ℂ} (hc : ‖c‖ = 1) {K : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith (1 + K) (chartPt p c f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [chartPt,chartPt,dist_add_left]
  simp only [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_conj, hc, one_mul,
    add_sub_add_comm,← sub_mul,← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
  simpa [Real.dist_eq] using hf.dist_le_mul x y

/-- The open chart box. -/
def chartBox (p c : ℂ) (r h : ℝ) : Set ℂ :=
  {w | |(c * (w - p)).re| < r ∧ |(c * (w - p)).im| < h}

lemma isOpen_chartBox (p c : ℂ) (r h : ℝ) : IsOpen (chartBox p c r h) := by
  have hg : Continuous fun w : ℂ => c * (w - p) := by fun_prop
  exact (isOpen_lt (Complex.continuous_re.comp hg).abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.comp hg).abs continuous_const)

namespace IsChartAt
variable {Ω : Set ℂ} {p c w : ℂ} {r h : ℝ} {K : NNReal} {f : ℝ → ℝ}
    (H : IsChartAt Ω p c r h K f)

def flat : ℂ ≃ₜ ℝ × ℝ :=
  (((Homeomorph.subRight p).trans (Homeomorph.mulLeft₀ c
    (norm_pos_iff.mp (H.1.symm ▸ zero_lt_one)))).trans Complex.equivRealProdCLM.toHomeomorph).trans {
      toFun q := (q.1, q.2 - f q.1)
      invFun q := (q.1, q.2 + f q.1)
      left_inv := by intro; simp
      right_inv := by intro; simp
      continuous_toFun := by have := H.2.2.2.1.continuous; fun_prop
      continuous_invFun := by have := H.2.2.2.1.continuous; fun_prop }

include H

lemma inside (hw : w ∈ chartBox p c r h) : w ∈ Ω ↔ 0 < (H.flat w).2 :=
  (H.2.2.2.2.2.2 _ hw.1 hw.2).trans sub_pos.symm

omit H in
lemma close {S T : Set ℂ} (he : ∀ x ∈ chartBox p c r h, x ∈ S ↔ x ∈ T)
    (hw : w ∈ chartBox p c r h) : w ∈ closure S ↔ w ∈ closure T := by
  rw [mem_closure_iff_nhdsWithin_neBot,mem_closure_iff_nhdsWithin_neBot,
    nhdsWithin_eq_nhdsWithin hw (isOpen_chartBox _ _ _ _) (t := S) (u := T)]
  exact Set.ext fun x => and_congr_left (he x)

lemma closedSide (hw : w ∈ chartBox p c r h) : w ∈ closure Ω ↔ 0 ≤ (H.flat w).2 := by
  rw [close (T := (Prod.snd ∘ H.flat) ⁻¹' Ioi 0) (fun _ h => H.inside h) hw,
    ← (isOpenMap_snd.comp H.flat.isOpenMap).preimage_closure_eq_closure_preimage (by fun_prop),closure_Ioi]
  rfl

lemma outside (hw : w ∈ chartBox p c r h) : w ∈ (closure Ω)ᶜ ↔ (H.flat w).2 < 0 :=
  (not_congr (H.closedSide hw)).trans not_le

lemma graph (ho : IsOpen Ω) (hw : w ∈ chartBox p c r h) : w ∈ frontier Ω ↔
    (c * (w-p)).im = f (c * (w-p)).re := by
  rw [ho.frontier_eq,Set.mem_sdiff,H.closedSide hw,H.inside hw,not_lt,← le_antisymm_iff]
  exact ⟨fun h => sub_eq_zero.mp h.symm, fun h => (sub_eq_zero.mpr h).symm⟩

lemma center : p ∈ chartBox p c r h := by simp [chartBox,H.2.1,H.2.2.1]

end IsChartAt

lemma chartPt_mem_frontier {Ω : Set ℂ} (ho : IsOpen Ω) {p c : ℂ} {r h : ℝ} {K : NNReal}
    {f : ℝ → ℝ} (H : IsChartAt Ω p c r h K f) {x : ℝ} (hx : |x| < r) :
    chartPt p c f x ∈ frontier Ω := by
  have hm : chartPt p c f x ∈ chartBox p c r h := by
    unfold chartBox; rw [mem_ofPred,mul_chartPt_sub H.1]
    simpa using And.intro hx (H.2.2.2.2.2.1 x hx)
  rw [H.graph ho hm,mul_chartPt_sub H.1]; simp

/-- Boundary points in a chart box are graph points. -/
lemma eq_chartPt_of_frontier {Ω : Set ℂ} (hΩo : IsOpen Ω) {p c : ℂ} {r h : ℝ} {K : NNReal}
    {f : ℝ → ℝ} (hch : IsChartAt Ω p c r h K f) {w : ℂ} (hw : w ∈ frontier Ω)
    (hbox : w ∈ chartBox p c r h) : w = chartPt p c f (c * (w - p)).re := by
  have h := (hch.graph hΩo hbox).mp hw
  apply sub_left_injective (b := p)
  apply mul_left_cancel₀ (norm_pos_iff.mp (hch.1.symm ▸ zero_lt_one))
  rw [mul_chartPt_sub hch.1,← h,Complex.re_add_im]

/-- Two boundary points in a chart box with the same abscissa coincide. -/
lemma eq_of_frontier_of_re_eq {Ω : Set ℂ} (hΩo : IsOpen Ω) {p c : ℂ} {r h : ℝ} {K : NNReal}
    {f : ℝ → ℝ} (hch : IsChartAt Ω p c r h K f) {w w' : ℂ} (hw : w ∈ frontier Ω)
    (hw' : w' ∈ frontier Ω) (hbox : w ∈ chartBox p c r h) (hbox' : w' ∈ chartBox p c r h)
    (hre : (c * (w - p)).re = (c * (w' - p)).re) : w = w' := by
  rw [eq_chartPt_of_frontier hΩo hch hw hbox, eq_chartPt_of_frontier hΩo hch hw' hbox', hre]

/-- Along the boundary inside a chart box, distances are controlled by abscissae. -/
lemma norm_sub_le_of_frontier {Ω : Set ℂ} (hΩo : IsOpen Ω) {p c : ℂ} {r h : ℝ} {K : NNReal}
    {f : ℝ → ℝ} (hch : IsChartAt Ω p c r h K f) {w w' : ℂ} (hw : w ∈ frontier Ω)
    (hw' : w' ∈ frontier Ω) (hbox : w ∈ chartBox p c r h) (hbox' : w' ∈ chartBox p c r h) :
    ‖w - w'‖ ≤ (1 + K) * |(c * (w - p)).re - (c * (w' - p)).re| := by
  have h1 := (lipschitzWith_chartPt (p := p) hch.1 hch.2.2.2.1).dist_le_mul
    (c * (w - p)).re (c * (w' - p)).re
  rw [← eq_chartPt_of_frontier hΩo hch hw hbox, ← eq_chartPt_of_frontier hΩo hch hw' hbox',
    dist_eq_norm, Real.dist_eq] at h1
  simpa using h1

lemma frontier_isCompact {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) : IsCompact (frontier Ω) :=
  hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

end PolyaNeumann
end
