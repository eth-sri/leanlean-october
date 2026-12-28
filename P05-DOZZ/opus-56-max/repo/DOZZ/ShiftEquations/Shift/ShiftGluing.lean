module

public import DOZZ.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Topology.MetricSpace.Thickening
public import DOZZ.Statements.FourPoint.GammaHalfMoment

@[expose] public noncomputable section

open Filter Topology Set

namespace DOZZ.Proofs.ShiftGluing

variable {p : ℂ → Prop} {a c d₁ b d₂ : ℝ} (hd₁ : a + c ≤ d₁) {h : ℝ} (hc : 0 < c) (hd : d₁ < d₂)
  (hd₂ : d₂ ≤ b) {t' : ℝ} {W : Set ℂ} {z : ℂ} {m : ℂ → ℂ} {t : ℝ} (hW : IsOpen W) {g : ℂ → ℂ}
  (hh : 0 < h) (hlen : c < b - a) {y : ℂ} (hg : DifferentiableOn ℂ g W)
  (hm : MeromorphicOn m Set.univ) (k : ℕ)

/-- Local meromorphic identity theorem: two functions meromorphic on a preconnected set which
agree frequently near one point of the set agree near every point of the set (punctured). -/
theorem meromorphicOn_eventuallyEq_of_frequently {f : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U) {x₀ : ℂ} (hx₀ : x₀ ∈ U) (hy : y ∈ U) (hfreq : ∃ᶠ z in 𝓝[≠] x₀, f z = g z) :
    f =ᶠ[𝓝[≠] y] g := by
  have hsub  := hf.sub hg
  have := meromorphicOrderAt_eq_top_iff.mp (hsub.meromorphicOrderAt_eq_top_of_isPreconnected hU hx₀ hy (meromorphicOrderAt_eq_top_iff.mpr (by
                                                                                              refine ((hsub x₀ hx₀).frequently_zero_iff_eventuallyEq_zero).mp ?_
                                                                                              exact hfreq.mono fun z hz => by simp [hz])))
  exact this.mono fun z => sub_eq_zero.mp

include hd₁ hc hd hd₂ hW hg hm in
/-- The shift relation, known on a real subinterval, propagates along preconnected subsets of
the common domain `W ∩ (· - c)⁻¹' W` that contain a real point of the interval `(a + c, b)`. -/
theorem shift_relation_eventually (hWab : ∀ x , a < x → x < b → (x : ℂ) ∈ W) (hrel : ∀ x , d₁ < x → x < d₂ → g (x - c) = m x * g x) {P : Set ℂ} (hP : IsPreconnected P) (hPO : P ⊆ W ∩ (fun z  => z - c) ⁻¹' W) {x₁ : ℝ} (hx₁a : a + c < x₁) (hx₁b : x₁ < b) (hx₁P : (x₁ : ℂ) ∈ P) :
    ∀ y ∈ P, (fun z  => g (z - c)) =ᶠ[𝓝[≠] y]  fun z  => m z * g z  := by
  have hgan  := hg.analyticOnNhd hW
  have hR : MeromorphicOn (fun z  => _ * g z) (W ∩ (fun z  => z - c) ⁻¹' W) :=
    fun z hz => (hm z (mem_univ z)).mul (hgan z hz.1).meromorphicAt
  have hP'O : P ∪ (fun t : ℝ => _) '' Ioo (a + c) b ⊆
      _ := union_subset hPO (by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨hWab t (by linarith) ht2, ?_⟩
      have hcast : ((t : ℂ) - (c : ℂ)) = ((t - c : ℝ) : ℂ) := by simp
      grind)
  obtain ⟨x₀, hx₀1, hx₀2⟩ : ∃ x₀ : ℝ, d₁ < x₀ ∧ x₀ < d₂ :=
    ⟨(d₁ + d₂) / 2, by linarith, by linarith⟩
  have htend : Tendsto (fun t : ℝ => _) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, g _ = m t * g t :=
    eventually_nhdsWithin_of_eventually_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds hx₀1 hx₀2) fun t ht => hrel t ht.1 ht.2)
  intro y hy
  exact meromorphicOn_eventuallyEq_of_frequently ((show MeromorphicOn _ _ by
      intro z hz
      exact ((hgan _ hz.2).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl).meromorphicAt).mono_set hP'O) (hR.mono_set hP'O) (hP.union _ hx₁P ⟨x₁, ⟨hx₁a, hx₁b⟩, rfl⟩ (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn))
    (Or.inr ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩) (Or.inl hy) (htend.frequently (p := fun z : ℂ => g _ = m z * g z) hev.frequently)

/-- The open rectangle `{z | a + t < re z < b + t, |im z| < h}`. -/
def shiftRect (a b h t : ℝ) : Set ℂ := {z : ℂ | a + t < z.re ∧ z.re < b + t ∧ |z.im| < h}

/-- A translated rectangle is convex, hence preconnected. -/
theorem convex_shiftRect : Convex ℝ (shiftRect a b h t) := by
  rw [show shiftRect a b h t =
      Complex.reCLM ⁻¹' Ioo (a + t) (b + t) ∩ Complex.imCLM ⁻¹' Ioo (-h) h by
      ext z
      simp [shiftRect, abs_lt, and_assoc]]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ h).linear_preimage Complex.imCLM.toLinearMap)

include hh in
/-- A real point lies in a translated rectangle iff it lies in the translated interval. -/
theorem ofReal_mem_shiftRect_iff {x : ℝ} :
    (x : ℂ) ∈ shiftRect a b h t ↔ a + t < x ∧ x < b + t := by
  simp [shiftRect, hh]

variable (hz : z ∈ shiftRect a b h t)

include hz

/-- Subtracting a real step moves a point of the rectangle to the translated rectangle. -/
theorem sub_mem_shiftRect (ht : t' = t - c) : z - c ∈ shiftRect a b h t' := by
  obtain ⟨h1, h2, h3⟩ := hz
  have e1 : (z - c).re = z.re - c := by simp
  have e2 : (z - c).im = z.im := by simp
  show a + t' < (z - c).re ∧ (z - c).re < b + t' ∧ |(z - c).im| < h
  grind

/-- Adding a real step moves a point of the rectangle to the translated rectangle. -/
theorem add_mem_shiftRect (ht : t' = t + c) : z + c ∈ shiftRect a b h t' := by
  obtain ⟨h1, h2, h3⟩ := hz
  have e1 : (z + c).re = z.re + c := by simp
  have e2 : (z + c).im = z.im := by simp
  show a + t' < (z + c).re ∧ (z + c).re < b + t' ∧ |(z + c).im| < h
  grind

omit hz

/-- Punctured germs are transported by the translation `w ↦ w - c`. -/
theorem eventually_comp_sub {c : ℂ} (h : ∀ᶠ w in 𝓝[≠] (z - c), p w) : ∀ᶠ w in 𝓝[≠] z, p (w - c) := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                                                                      ((continuous_sub_right c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
                                                                      (eventually_nhdsWithin_of_forall fun w hw => by grind)).eventually h

/-- Punctured germs are transported by the translation `w ↦ w + c`. -/
theorem eventually_comp_add {c : ℂ} (h : ∀ᶠ w in 𝓝[≠] (z + c), p w) : ∀ᶠ w in 𝓝[≠] z, p (w + c) := by
  have htend : Tendsto (fun w  => w + c) (𝓝[≠] z) (𝓝[≠] (z + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w hw => by grind)
  exact htend.eventually h

/-- Continuation of `g` by `k` steps to the right, using `g z = g (z - c) / m z`. -/
def shiftUp (c : ℝ) (m g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => g
  | k + 1 => fun z => shiftUp c m g k (z - c) / m z

/-- Continuation of `g` by `k` steps to the left, using `g z = m (z + c) * g (z + c)`. -/
def shiftDown (c : ℝ) (m g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => g
  | k + 1 => fun z => m (z + c) * shiftDown c m g k (z + c)

/-- The integer-indexed family of continuations: `n ≥ 0` steps right, `n < 0` steps left. -/
def shiftPiece (c : ℝ) (m g : ℂ → ℂ) : ℤ → ℂ → ℂ
  | Int.ofNat k => shiftUp c m g k
  | Int.negSucc k => shiftDown c m g (k + 1)

/-- Nonnegative indices select the right continuations. -/
theorem shiftPiece_natCast :
    shiftPiece c m g k = shiftUp c m g k := rfl

/-- Nonpositive indices select the left continuations. -/
theorem shiftPiece_neg_natCast :
    shiftPiece c m g (-k) = shiftDown c m g k := by
  cases k <;> rfl

include hm in
/-- The `k`-th left continuation is meromorphic on the rectangle translated by `-k * c`. -/
theorem meromorphicOn_shiftDown (hg : MeromorphicOn g (shiftRect a b h 0)) :
    MeromorphicOn (shiftDown c m g k) (shiftRect a b h (-(k * c))) := by
  induction k with
  | zero => simpa [shiftDown] using hg
  | succ k ih =>
    intro z hz
    exact (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (hm _ (mem_univ _))).mul (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (ih _ (add_mem_shiftRect hz (by grind))))

/-- Neighbouring right continuations agree on punctured neighbourhoods of the overlap. -/
theorem shiftUp_compat (hm0 : ∀ z, ∀ᶠ w in 𝓝[≠] z, m w ≠ 0) (hrel : ∀ y ∈ shiftRect a b h 0 ∩ shiftRect a b h c,
      ∀ᶠ w in 𝓝[≠] y, g (w - c) = m w * g w) :
    ∀ z ∈ shiftRect a b h (k * c), z ∈ shiftRect a b h ((k + 1) * c) →
      ∀ᶠ w in 𝓝[≠] z, shiftUp c m g (k + 1) w = shiftUp c m g k w := by
  induction k with
  | zero =>
    intro z hz₁ hz₂
    filter_upwards [hrel z ⟨by grind, by grind⟩, hm0 z] with w hw hmw
    show g _ / m w = g w
    grind
  | succ k ih =>
    intro z hz₁ hz₂
    filter_upwards [eventually_comp_sub (c := c) (ih _ (sub_mem_shiftRect hz₁ (by grind)) (sub_mem_shiftRect hz₂ (by grind)))] with w hw
    grind [shiftUp]

/-- Neighbouring left continuations agree on punctured neighbourhoods of the overlap. -/
theorem shiftDown_compat (hrel : ∀ y ∈ shiftRect a b h 0 ∩ shiftRect a b h c,
      ∀ᶠ w in 𝓝[≠] y, g (w - c) = m w * g w) :
    ∀ z ∈ shiftRect a b h (-((k + 1) * c)), z ∈ shiftRect a b h (-(k * c)) →
      ∀ᶠ w in 𝓝[≠] z, shiftDown c m g (k + 1) w = shiftDown c m g k w := by
  induction k with
  | zero =>
    intro z hz₁ hz₂
    filter_upwards [eventually_comp_add (c := c) (hrel _ ⟨add_mem_shiftRect hz₁ (by simp), add_mem_shiftRect hz₂ (by simp)⟩)] with w hw
    show m _ * g _ = g w
    simp_all
  | succ k ih =>
    intro z hz₁ hz₂
    filter_upwards [eventually_comp_add (c := c) (ih _ (add_mem_shiftRect hz₁ (by grind)) (add_mem_shiftRect hz₂ (by grind)))] with w hw
    grind [shiftDown]

include hc hlen

/-- The rectangles translated by the integer multiples of `c` cover the strip, because the base
interval is longer than `c`. -/
theorem iUnion_shiftRect_eq :
     ⋃ n : ℤ, shiftRect a b h (n * c)  = horizontalStrip h := by
  ext z
  simp
  constructor
  · rintro ⟨n, hn⟩
    exact hn.2.2
  · intro hz
    refine ⟨⌊(z.re - b) / c⌋ + 1, ?_⟩
    have h1 := Int.lt_floor_add_one ((z.re - b) / c)
    have h2 := Int.floor_le ((z.re - b) / c)
    rw [div_lt_iff₀ hc] at h1
    rw [le_div_iff₀ hc] at h2
    refine ⟨?_, ?_, hz⟩
    · grind
    grind

include hm hh in
/-- Gluing the pieces gives a meromorphic function on the strip which agrees with `g` near every
point of the base rectangle and satisfies the shift equation near every point of the strip. -/
theorem exists_meromorphicOn_strip_of_base_relation (hlen2 : b - a < 2 * c) (hm0 : ∀ z, ∀ᶠ w in 𝓝[≠] z, m w ≠ 0) (hg : MeromorphicOn g (shiftRect a b h 0)) (hrel : ∀ y ∈ shiftRect a b h 0 ∩ shiftRect a b h c,
      ∀ᶠ w in 𝓝[≠] y, g (w - c) = m w * g w) :
    ∃ F , MeromorphicOn F (horizontalStrip h) ∧
      (∀ z ∈ shiftRect a b h 0, F =ᶠ[𝓝[≠] z] g) ∧
      ∀ z ∈ horizontalStrip h, ∀ᶠ w in 𝓝[≠] z, F (w - c) = m w * F w := by
  obtain ⟨F, hF, hpiece, -⟩ := exists_meromorphicOn_strip_gluing (U := (fun n : ℤ => shiftRect a b h _)) h hh (fun n => ((isOpen_lt continuous_const Complex.continuous_re).inter
                                                       ((isOpen_lt Complex.continuous_re continuous_const).inter
                                                         (isOpen_lt Complex.continuous_im.abs continuous_const)))) (iUnion_shiftRect_eq hc hlen) _ (by
      intro n
      cases n with
      | ofNat k =>
        show MeromorphicOn (shiftUp c m g k) (shiftRect a b h (k * c))
        induction k with
        | zero => simpa [shiftUp] using hg
        | succ k ih =>
          intro z hz
          have hz' : z - c ∈ shiftRect a b h (k * c) :=
            sub_mem_shiftRect hz (by grind)
          have h1  :=
            meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.mpr (ih _ hz')
          exact h1.div (hm z (mem_univ z))
      | negSucc k =>
        have hk := meromorphicOn_shiftDown (c := c) hm (k + 1) hg
        rw [show  (Int.negSucc k)  * c = -((k + 1 : ℕ) * c) by rw [Int.cast_negSucc]; ring]
        assumption) fun i j z hi hj => (show ∀ᶠ w in 𝓝[≠] z, shiftPiece c m g i w = shiftPiece c m g j w by
      wlog hij : i ≤ j generalizing i j
      · grind
      have hj1 : j ≤ i + 1 := by
        by_contra hcon
        have h2 : (i : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
        obtain ⟨_, hi2, _⟩ := hi
        obtain ⟨hj1, _, _⟩ := hj
        nlinarith
      rcases (by omega : j = i ∨ j = i + 1) with rfl | rfl
      · simp
      · cases i with
        | ofNat k =>
          rw [show  (Int.ofNat k)  * c = k * c by simp] at hi
          rw [show  ((Int.ofNat k : ℤ) + 1 : ℤ)  * c = (k + 1) * c by simp] at hj
          exact (shiftUp_compat k hm0 hrel z hi hj).mono fun w hw => hw.symm
        | negSucc k =>
          rw [show  (Int.negSucc k : ℤ)  * c = -((k + 1) * c) by rw [Int.cast_negSucc]; grind] at hi
          rw [show  ((Int.negSucc k : ℤ) + 1 : ℤ)  * c = -(k * c) by simp] at hj
          rw [show  Int.negSucc k  + 1 = -k by omega, shiftPiece_neg_natCast]
          apply shiftDown_compat <;> assumption)
  refine ⟨F, hF, ?_, ?_⟩
  · intro z hz
    exact hpiece 0 z (by grind)
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp (by
        rw [iUnion_shiftRect_eq hc hlen]
        assumption)
    filter_upwards [(hpiece n z hn), eventually_comp_sub  (hpiece (n - 1) (z - c) (sub_mem_shiftRect hn (by grind))), hm0 z] with w h1w h3w hmw
    rw [h3w, h1w]
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        show shiftDown .. = m w * g w
        show m _ * g _ = m w * g w
        simp
      | succ k =>
        have e : (k + 1) - 1 = (k : ℤ) := by omega
        have : Int.ofNat _ - 1 = _ := e
        rw [this, shiftPiece_natCast]
        show shiftUp .. = m w * (shiftUp .. / m w)
        field_simp
    | negSucc k =>
      rw [show  Int.negSucc k  - 1 = -(k + 2 : ℕ) by omega, shiftPiece_neg_natCast]
      show m _ * shiftDown .. = m w * shiftDown ..
      simp

omit hc hlen

/-- A meromorphic function which agrees with `g` near every point of a real segment can be
modified on that segment (it differs from the original only on a discrete set) so that it
agrees with `g` exactly there. -/
theorem exists_override_on_segment {F : ℂ → ℂ} (hgc : ∀ x , a < x → x < b → ContinuousAt g x) (hF : MeromorphicOn F (horizontalStrip h)) (hFg : ∀ x , a < x → x < b → F =ᶠ[𝓝[≠] (x : ℂ)] g) :
    ∃ G , (∀ x , a < x → x < b → G x = g x) ∧
      ∀ z ∈ horizontalStrip h, G =ᶠ[𝓝[≠] z] F := by
  classical
  refine ⟨fun z => if z.im = 0 ∧ a < z.re ∧ z.re < b then g z else F z, ?_, ?_⟩
  · simp_all
  · intro z hz
    filter_upwards [(hF z hz).eventually_analyticAt] with w hw
    by_cases hcond : w.im = 0 ∧ a < w.re ∧ w.re < b
    · obtain ⟨him, hwa, hwb⟩ := hcond
      have hwe : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [him])
      have hFgw : F =ᶠ[𝓝[≠] w] g := by
        grind
      have hFw  := tendsto_nhds_unique ((hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hFgw) (by
          have := hgc w.re hwa hwb
          rw [hwe] at this
          exact this.tendsto.mono_left nhdsWithin_le_nhds)
      grind
    grind

include hd₁ hc hd hd₂ hW hg hm

/-- **Meromorphic continuation by a shift equation.** A function holomorphic on an open set `W`
containing a real interval `(a, b)` longer than the step `c`, satisfying the shift equation
`g (x - c) = m x * g x` on a real subinterval, extends to a meromorphic function on a horizontal
strip which agrees with `g` on `(a, b)` and satisfies the shift equation near every point. -/
theorem _root_.DOZZ.Proofs.exists_meromorphicOn_strip_of_shift (hab : c < b - a) (hWab : ∀ x , a < x → x < b → (x : ℂ) ∈ W) (hm0 : ∃ z₀ , AnalyticAt ℂ m z₀ ∧ m z₀ ≠ 0) (hrel : ∀ x , d₁ < x → x < d₂ → g (x - c) = m x * g x) :
    ∃ h , 0 < h ∧ ∃ G , MeromorphicOn G (horizontalStrip h) ∧
      (∀ x , a < x → x < b → G x = g x) ∧
      ∀ z ∈ horizontalStrip h, ∀ᶠ w in 𝓝[≠] z, G (w - c) = m w * G w := by
  obtain ⟨a', b', haa', hb'b, hlen, hlen2⟩ :=  show ∃ a' b' , a < a' ∧ b' < b ∧ c < b' - a' ∧ b' - a' < 2 * c by
      have hm0 : c < min _ (2 * c) := lt_min hab (by linarith)
      have hm1 : min _ (2 * c) ≤ b - a := min_le_left _ _
      have hm2 : min (b - a) _ ≤ 2 * c := min_le_right _ _
      obtain ⟨L, hL1, hL2⟩ : ∃ L , c < L ∧ L < min (b - a) (2 * c) :=
        ⟨(c + min (b - a) (2 * c)) / 2, by linarith, by linarith⟩
      refine ⟨a + (b - a - L) / 2, a + (b - a - L) / 2 + L, ?_, ?_, ?_, ?_⟩ <;> linarith 
  obtain ⟨h, hh, hrectW⟩ :=  show ∃ h , 0 < h ∧ shiftRect a' b' h 0 ⊆ W by
      have hK : IsCompact ((fun t : ℝ => (t : ℂ)) '' Icc a' b') :=
        isCompact_Icc.image Complex.continuous_ofReal
      have hKW : (fun t : ℝ => (t : ℂ)) '' Icc a' b' ⊆ W := by
        grind
      obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hW hKW
      refine ⟨δ, hδ, fun z hz => hthick ?_⟩
      obtain ⟨h1, h2, h3⟩ := hz
      rw [Metric.mem_thickening_iff]
      refine ⟨z.re, ⟨z.re, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      simp_all [Complex.dist_eq_re_im, Real.sqrt_sq_eq_abs]  
  have hgan : AnalyticOnNhd ℂ g W := hg.analyticOnNhd hW
  obtain ⟨F, hF, hFg0, hFrel⟩ := exists_meromorphicOn_strip_of_base_relation hc hh hlen hm hlen2 (by
      intro z
      obtain ⟨z₀, han, hne⟩ := hm0
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z (mem_univ z))).mp (hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z₀)
                                                                                         (mem_univ z) (by
                                                                                         rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z₀ (mem_univ z₀))]
                                                                                         exact eventually_nhdsWithin_of_eventually_nhds (han.continuousAt.eventually_ne hne)))) (hgan.meromorphicOn.mono_set hrectW) (shift_relation_eventually (x₁ := (a' + c + b') / 2) hd₁ hc hd hd₂ hW hg hm hWab hrel ((convex_shiftRect).inter  convex_shiftRect ).isPreconnected (fun z hz => ⟨hrectW hz.1, hrectW (sub_mem_shiftRect hz.2 (by ring))⟩) (by linarith) (by linarith) ⟨(ofReal_mem_shiftRect_iff hh).mpr ⟨by linarith, by linarith⟩,
                                                                                                                                                    (ofReal_mem_shiftRect_iff hh).mpr ⟨by linarith, by linarith⟩⟩)
  -- `F` agrees with `g` near every point of the real segment `(a, b)`
  obtain ⟨G, hGg, hGF⟩ := exists_override_on_segment
    (fun x hx1 hx2 => (hgan _ (hWab x hx1 hx2)).continuousAt) hF fun x hx1 hx2 => meromorphicOn_eventuallyEq_of_frequently (hF.mono_set (by
                                                                                simp_all [horizontalStrip]))
                                                                              (hgan.meromorphicOn.mono_set (by grind)) (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn) ⟨(a' + b') / 2, ⟨by linarith, by linarith⟩, rfl⟩ ⟨x, ⟨hx1, hx2⟩, rfl⟩
                                                                              (hFg0 _ ((ofReal_mem_shiftRect_iff hh).mpr ⟨by linarith, by linarith⟩)).frequently
  refine ⟨h, hh, G, ?_, hGg, ?_⟩
  · intro z hz
    exact (hF z hz).congr (hGF z hz).symm
  · intro z hz
    filter_upwards [hGF z hz, eventually_comp_sub (hGF _ (by
        have hz' : |z.im| < h := hz
        show |(z - c).im| < h
        simpa using hz')), hFrel z hz] with w h1 h2 h3
    grind

end DOZZ.Proofs.ShiftGluing
