/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Complex.HorizontalStrip
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.DiscreteSubset
import DOZZ.ShiftEquations.Quotient.Walk
import DOZZ.Complex.Basic
import DOZZ.Brownian.Reflection.RtheorAnalytic

public section

open Filter Set Topology Metric

namespace DOZZ.Proofs

/-- **Whole-plane factorization.** Two total functions meromorphic on a strip that obey the same two
shift laws with incommensurable half-steps `b, b'` off a codiscrete subset of the plane are
proportional on the strip, off a codiscrete subset of the plane. -/
theorem exists_eventually_eq_const_mul_of_shifts {C D K₁ K₂ : ℂ → ℂ} {h b b' : ℝ}
    (hh : 0 < h) (hb : 0 < b) (hb' : 0 < b') (hirr : Irrational (b / b'))
    (hC : MeromorphicOn C (horizontalStrip h)) (hD : MeromorphicOn D (horizontalStrip h))
    (hD0 : ∀ᶠ z in codiscrete ℂ, D z ≠ 0)
    (hgood : ∀ᶠ z in codiscrete ℂ,
      (C (z + b) = K₁ z * C (z - b) ∧ D (z + b) = K₁ z * D (z - b) ∧ K₁ z ≠ 0) ∧
      (C (z + b') = K₂ z * C (z - b') ∧ D (z + b') = K₂ z * D (z - b') ∧ K₂ z ≠ 0)) :
    ∃ c : ℂ, ∀ᶠ z in codiscrete ℂ, z ∈ horizontalStrip h → C z = c * D z := by
  have hper : ∀ {K : ℂ → ℂ} {T : ℝ},
      (∀ᶠ z in codiscrete ℂ, C (z + T) = K z * C (z - T) ∧ D (z + T) = K z * D (z - T) ∧ K z ≠ 0) →
      ∀ᶠ w in codiscrete ℂ, C (w + ((2 * T : ℝ) : ℂ)) / D (w + ((2 * T : ℝ) : ℂ)) = C w / D w :=
    fun {K T} hlaw => by
      filter_upwards [eventually_codiscrete_comp_add hlaw (T : ℂ), hD0] with w ⟨h1, h2, hK⟩ _
      rw [show w + ((2 * T : ℝ) : ℂ) = w + T + T by push_cast; ring, h1, h2, add_sub_cancel_right, mul_div_mul_left _ _ hK]
  have hirr2 : Irrational ((2 * b) / (2 * b')) := by rwa [mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨c, hc, -⟩ := meromorphicOn_strip_constant_of_dense_periods h hh (fun z => C z / D z)
    (hC.div hD) (2 * b) (2 * b') (by positivity) (by positivity) (fun q => hirr2.ne_rat q)
    (fun z _ => eventually_nhdsNE_of_eventually_codiscrete (hper (hgood.mono fun _ h => h.1)) z)
    (fun z _ => eventually_nhdsNE_of_eventually_codiscrete (hper (hgood.mono fun _ h => h.2)) z)
  have hin : ∀ z ∈ horizontalStrip h, ∀ᶠ w in 𝓝[≠] z, C w = c * D w := fun z hz => by
    filter_upwards [hc z hz, eventually_nhdsNE_of_eventually_codiscrete hD0 z] with w hw hDw
    rw [← hw]; field_simp
  refine ⟨c, eventually_codiscrete_iff_forall_eventually_nhdsNE.2 fun w₀ => ?_⟩
  rcases lt_trichotomy |w₀.im| h with hw₀ | hw₀ | hw₀
  · filter_upwards [hin w₀ hw₀] with w hw _ using hw
  · refine nhdsWithin_le_nhds ?_
    set S : Set ℂ := {z | ¬ ((C (z + b) = K₁ z * C (z - b) ∧ D (z + b) = K₁ z * D (z - b) ∧ K₁ z ≠ 0) ∧
      (C (z + b') = K₂ z * C (z - b') ∧ D (z + b') = K₂ z * D (z - b') ∧ K₂ z ≠ 0))}
    have hS : IsClosed S ∧ IsDiscrete S := compl_mem_codiscrete_iff.1 (hgood.mono fun _ hz h => h hz)
    let L : ℝ := 3 * (b + b') + 1
    let R : ℝ := L + 2
    have hF : (S ∩ closedBall w₀ R).Finite :=
      ((isCompact_closedBall w₀ R).inter_left hS.1).finite (hS.2.mono inter_subset_left)
    let I : Set ℝ := (fun z : ℂ => z.im) '' (S ∩ closedBall w₀ R)
    have hI : ∀ᶠ y in 𝓝 w₀.im, y = w₀.im ∨ y ∉ I := by
      have hcl : IsClosed (I \ {w₀.im}) := ((hF.image _).sdiff).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds fun h => h.2 rfl] with y hy
      by_cases hyt : y = w₀.im
      · exact Or.inl hyt
      · exact Or.inr fun hm => hy ⟨hm, hyt⟩
    obtain ⟨ε, hε, hεI⟩ := Metric.eventually_nhds_iff.1 hI
    refine Metric.eventually_nhds_iff.2 ⟨min ε 1, lt_min hε one_pos, fun x hx hxS => by_contra fun hne => ?_⟩
    have hxim : |x.im - w₀.im| < min ε 1 := lt_of_le_of_lt (by simpa [Complex.dist_eq, ← Complex.sub_im] using Complex.abs_im_le_norm (x - w₀)) hx
    have hxre : |x.re - w₀.re| < min ε 1 := lt_of_le_of_lt (by simpa [Complex.dist_eq, ← Complex.sub_re] using Complex.abs_re_le_norm (x - w₀)) hx
    have hxS' : |x.im| < h := hxS
    have hy_not : x.im ∉ I := (hεI (show dist x.im w₀.im < ε by rw [Real.dist_eq]; exact hxim.trans_le (min_le_left _ _))).resolve_left
      fun he => by rw [he, hw₀] at hxS'; exact lt_irrefl _ hxS'
    have hline : ∀ m : ℂ, m.im = x.im → |m.re - x.re| ≤ L →
        (C (m + b) = K₁ m * C (m - b) ∧ D (m + b) = K₁ m * D (m - b) ∧ K₁ m ≠ 0) ∧
        (C (m + b') = K₂ m * C (m - b') ∧ D (m + b') = K₂ m * D (m - b') ∧ K₂ m ≠ 0) := fun m hmim hmre =>
      by_contra fun hm => hy_not ⟨m, ⟨hm, by
        rw [mem_closedBall, Complex.dist_eq]
        have h1 : |(m - w₀).re| ≤ L + 1 := by
          rw [Complex.sub_re, show m.re - w₀.re = (m.re - x.re) + (x.re - w₀.re) by ring]
          exact (abs_add_le _ _).trans (by linarith [hxre.le.trans (min_le_right ε 1)])
        have h2 : |(m - w₀).im| ≤ 1 := by rw [Complex.sub_im, hmim]; exact hxim.le.trans (min_le_right ε 1)
        calc ‖m - w₀‖ ≤ |(m - w₀).re| + |(m - w₀).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ R := (add_le_add h1 h2).trans_eq (by dsimp [R]; ring)⟩, hmim⟩
    let ℓ : Set ℂ := {z | z.im = x.im ∧ |z.re - x.re| ≤ 1}
    have hℓc : IsCompact ℓ := (isCompact_closedBall x 1).of_isClosed_subset
      ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le ((Complex.continuous_re.sub continuous_const).abs) continuous_const))
      fun z ⟨hzi, hzr⟩ => by
        rw [mem_closedBall, Complex.dist_eq]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by simp [hzi, hzr])
    have hEfin : {z | z ∈ ℓ ∧ C z - c * D z ≠ 0}.Finite := by_contra fun hinf => by
      obtain ⟨p, hpℓ, hp⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hℓc fun _ hz => hz.1
      have hpS : p ∈ horizontalStrip h := by change |p.im| < h; rw [hpℓ.1]; exact hxS
      obtain ⟨w, ⟨hwp, -, hw⟩, hw'⟩ := ((accPt_iff_frequently.1 hp).and_eventually (eventually_nhdsWithin_iff.1 (hin p hpS))).exists
      exact hw (sub_eq_zero.mpr (hw' hwp))
    refine infinite_closure_pair_pos_lt hirr2 (show (0 : ℝ) < min (min (2 * b) (2 * b')) 1 by positivity)
      ((hEfin.preimage (f := fun g : ℝ => x + (g : ℂ)) fun _ _ _ _ he => by simpa using he).subset fun g ⟨hgG, hg0, hgε⟩ => ?_)
    obtain ⟨l, hl, hlsum, hlb⟩ := exists_bounded_walk (by positivity) (by positivity) hgG hg0.ne'
      (by rw [abs_of_pos hg0]; exact hgε.trans_le (min_le_left _ _))
    have hwalk : ∀ k ≤ l.length, C (x + ((l.take k).sum : ℂ)) - c * D (x + ((l.take k).sum : ℂ)) ≠ 0 := fun k => by
      induction k with
      | zero => intro _; simpa using sub_ne_zero.mpr hne
      | succ k ih =>
        intro hk
        have hkl : k < l.length := hk
        have ih' := ih hkl.le
        set s := (l.take k).sum
        set u : ℂ := x + (s : ℂ)
        have hstep_pos : ∀ {β : ℝ} {K : ℂ → ℂ}, 0 < β → β ≤ max b b' →
            (∀ m : ℂ, m.im = x.im → |m.re - x.re| ≤ L → C (m + β) = K m * C (m - β) ∧ D (m + β) = K m * D (m - β) ∧ K m ≠ 0) →
            C (u + ((2 * β : ℝ) : ℂ)) - c * D (u + ((2 * β : ℝ) : ℂ)) ≠ 0 := fun {β K} hβ hβm hg => by
          have hm := hg (u + β) (by simp [u]) (by
            rw [show (u + (β : ℂ)).re - x.re = s + β by simp [u]; ring]
            exact (abs_add_le _ _).trans (by rw [abs_of_pos hβ]; linarith [hlb k hkl.le, max_le (show b ≤ b + b' by linarith) (show b' ≤ b + b' by linarith)]))
          rw [show ((2 * β : ℝ) : ℂ) = (β : ℂ) + β by push_cast; ring, ← add_assoc, hm.1, hm.2.1, add_sub_cancel_right]
          simpa [mul_sub, mul_left_comm] using mul_ne_zero hm.2.2 ih'
        have hstep_neg : ∀ {β : ℝ} {K : ℂ → ℂ}, 0 < β → β ≤ max b b' →
            (∀ m : ℂ, m.im = x.im → |m.re - x.re| ≤ L → C (m + β) = K m * C (m - β) ∧ D (m + β) = K m * D (m - β) ∧ K m ≠ 0) →
            C (u + ((-(2 * β) : ℝ) : ℂ)) - c * D (u + ((-(2 * β) : ℝ) : ℂ)) ≠ 0 := fun {β K} hβ hβm hg => by
          have hm := hg (u + ((-β : ℝ) : ℂ)) (by simp [u]) (by
            rw [show (u + ((-β : ℝ) : ℂ)).re - x.re = s + -β by simp [u]; ring]
            exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos hβ]; linarith [hlb k hkl.le, max_le (show b ≤ b + b' by linarith) (show b' ≤ b + b' by linarith)]))
          have he : C u - c * D u = K (u + ((-β : ℝ) : ℂ)) * (C (u + ((-(2 * β) : ℝ) : ℂ)) - c * D (u + ((-(2 * β) : ℝ) : ℂ))) := by
            have h1 := hm.1; have h2 := hm.2.1
            rw [show u + ((-β : ℝ) : ℂ) + (β : ℂ) = u by push_cast; ring] at h1 h2
            rw [h1, h2, show u + ((-β : ℝ) : ℂ) - (β : ℂ) = u + ((-(2 * β) : ℝ) : ℂ) by push_cast; ring]; ring
          intro hz; rw [hz, mul_zero] at he; exact ih' he
        rw [List.sum_take_succ l k hkl, Complex.ofReal_add, ← add_assoc]
        rcases hl _ (List.getElem_mem hkl) with he | he | he | he <;> rw [he]
        · exact hstep_pos hb (le_max_left _ _) fun m hi hr => (hline m hi hr).1
        · exact hstep_neg hb (le_max_left _ _) fun m hi hr => (hline m hi hr).1
        · exact hstep_pos hb' (le_max_right _ _) fun m hi hr => (hline m hi hr).2
        · exact hstep_neg hb' (le_max_right _ _) fun m hi hr => (hline m hi hr).2
    have hfin := hwalk l.length le_rfl
    rw [List.take_length, hlsum] at hfin
    exact ⟨⟨by simp, by simp only [Complex.add_re, Complex.ofReal_re, add_sub_cancel_left, abs_of_pos hg0]; exact (hgε.trans_le (min_le_right _ _)).le⟩, hfin⟩
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_im)).mem_nhds hw₀)] with w hw hwS
    exact absurd hwS (not_lt.mpr hw.le)

end DOZZ.Proofs

end
