/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Topology.MetricSpace.Thickening

/-! # Meromorphic continuation by a shift equation -/

@[expose] public section

open Filter Topology Set

namespace DOZZ.Proofs

namespace ShiftGluing

/-- Local meromorphic identity theorem: two functions meromorphic on a preconnected set which
agree frequently near one point of the set agree near every point of the set (punctured). -/
theorem meromorphicOn_eventuallyEq_of_frequently {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U)
    {x₀ y : ℂ} (hx₀ : x₀ ∈ U) (hy : y ∈ U) (hfreq : ∃ᶠ z in 𝓝[≠] x₀, f z = g z) :
    f =ᶠ[𝓝[≠] y] g := by
  have hsub := hf.sub hg
  have htop := hsub.meromorphicOrderAt_eq_top_of_isPreconnected hU hx₀ hy <|
    meromorphicOrderAt_eq_top_iff.2 <| ((hsub x₀ hx₀).frequently_zero_iff_eventuallyEq_zero).1 <|
      hfreq.mono fun _ hz => by simp [hz]
  exact (meromorphicOrderAt_eq_top_iff.1 htop).mono fun _ hz => sub_eq_zero.1 hz

/-- Punctured germs are transported by the translation `w ↦ w - c`. -/
theorem eventually_comp_sub {p : ℂ → Prop} {z : ℂ} (c : ℂ)
    (h : ∀ᶠ w in 𝓝[≠] (z - c), p w) : ∀ᶠ w in 𝓝[≠] z, p (w - c) :=
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_sub_right c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hw => by simpa using hw)).eventually h

/-- Punctured germs are transported by the translation `w ↦ w + c`. -/
theorem eventually_comp_add {p : ℂ → Prop} {z : ℂ} (c : ℂ)
    (h : ∀ᶠ w in 𝓝[≠] (z + c), p w) : ∀ᶠ w in 𝓝[≠] z, p (w + c) :=
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hw => by simpa using hw)).eventually h

private noncomputable def shiftUp (c : ℝ) (m g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => g
  | k + 1 => fun z => shiftUp c m g k (z - c) / m z

private noncomputable def shiftDown (c : ℝ) (m g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => g
  | k + 1 => fun z => m (z + c) * shiftDown c m g k (z + c)

private noncomputable def shiftPiece (c : ℝ) (m g : ℂ → ℂ) : ℤ → ℂ → ℂ
  | .ofNat k => shiftUp c m g k
  | .negSucc k => shiftDown c m g (k + 1)

end ShiftGluing

open ShiftGluing

/-- **Meromorphic continuation by a shift equation.** A function holomorphic on an open set `W`
containing a real interval `(a, b)` longer than the step `c`, satisfying the shift equation
`g (x - c) = m x * g x` on a real subinterval, extends to a meromorphic function on a horizontal
strip which agrees with `g` on `(a, b)` and satisfies the shift equation near every point. -/
theorem exists_meromorphicOn_strip_of_shift {c a b d₁ d₂ : ℝ} (hc : 0 < c) (hab : c < b - a)
    (hd₁ : a + c ≤ d₁) (hd : d₁ < d₂) (hd₂ : d₂ ≤ b)
    {W : Set ℂ} (hW : IsOpen W) (hWab : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∈ W)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g W)
    {m : ℂ → ℂ} (hm : MeromorphicOn m Set.univ) (hm0 : ∃ z₀ : ℂ, AnalyticAt ℂ m z₀ ∧ m z₀ ≠ 0)
    (hrel : ∀ x : ℝ, d₁ < x → x < d₂ → g ((x : ℂ) - c) = m x * g x) :
    ∃ h : ℝ, 0 < h ∧ ∃ G : ℂ → ℂ, MeromorphicOn G (horizontalStrip h) ∧
      (∀ x : ℝ, a < x → x < b → G x = g x) ∧
      ∀ z ∈ horizontalStrip h, ∀ᶠ w in 𝓝[≠] z, G (w - c) = m w * G w := by
  classical
  -- Choose a subinterval (a', b') ⊂ (a, b) with c < b' - a' < 2c and a rectangle inside W
  set L : ℝ := (c + min (b - a) (2 * c)) / 2
  have hLc : c < L := by dsimp [L]; have := lt_min hab (by linarith : c < 2 * c); linarith
  have hL1 : L < b - a := by dsimp [L]; have := min_le_left (b - a) (2 * c); have := lt_min hab (by linarith : c < 2 * c); linarith
  have hL2 : L < 2 * c := by dsimp [L]; have := min_le_right (b - a) (2 * c); have := lt_min hab (by linarith : c < 2 * c); linarith
  set a' : ℝ := a + (b - a - L) / 2
  set b' : ℝ := a' + L
  have haa' : a < a' := by dsimp [a']; linarith
  have hb'b : b' < b := by dsimp [a', b']; linarith
  obtain ⟨h, hh, hthick⟩ := (isCompact_Icc (a := a') (b := b') |>.image Complex.continuous_ofReal).exists_thickening_subset_open
    hW (by rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact hWab t (by linarith) (by linarith))
  let rect : ℝ → Set ℂ := fun t => {z : ℂ | a' + t < z.re ∧ z.re < b' + t ∧ |z.im| < h}
  have hrectOpen : ∀ t, IsOpen (rect t) := fun t =>
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hrectConv : ∀ t, Convex ℝ (rect t) := fun t => by
    rw [show rect t = Complex.reCLM ⁻¹' Ioo (a' + t) (b' + t) ∩ Complex.imCLM ⁻¹' Ioo (-h) h by
      ext z; simp [rect, abs_lt, and_assoc]]
    exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)
  have hrectSub : ∀ {t t' : ℝ} {z : ℂ}, z ∈ rect t → t' = t - c → z - (c : ℂ) ∈ rect t' :=
    fun ⟨h1, h2, h3⟩ ht => ⟨by simp; linarith, by simp; linarith, by simpa using h3⟩
  have hrectAdd : ∀ {t t' : ℝ} {z : ℂ}, z ∈ rect t → t' = t + c → z + (c : ℂ) ∈ rect t' :=
    fun ⟨h1, h2, h3⟩ ht => ⟨by simp; linarith, by simp; linarith, by simpa using h3⟩
  have hrectW : rect 0 ⊆ W := fun z ⟨h1, h2, h3⟩ => hthick <| Metric.mem_thickening_iff.2
    ⟨(z.re : ℂ), ⟨z.re, ⟨by linarith, by linarith⟩, rfl⟩, by
      rwa [Complex.dist_eq_re_im, Complex.ofReal_re, Complex.ofReal_im, sub_self, sub_zero,
        zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]⟩
  have hgan : AnalyticOnNhd ℂ g W := hg.analyticOnNhd hW
  have hm0' : ∀ z, ∀ᶠ w in 𝓝[≠] z, m w ≠ 0 := fun z => by
    obtain ⟨z₀, han, hne⟩ := hm0
    exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z (mem_univ z))).1 <|
      hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z₀) (mem_univ z) <|
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z₀ (mem_univ z₀))).2 <|
          eventually_nhdsWithin_of_eventually_nhds (han.continuousAt.eventually_ne hne)
  -- Propagate the shift relation to rect 0 ∩ rect c
  have hrelP : ∀ y ∈ rect 0 ∩ rect c, ∀ᶠ w in 𝓝[≠] y, g (w - c) = m w * g w := by
    let P := rect 0 ∩ rect c
    let O := W ∩ (fun z : ℂ => z - c) ⁻¹' W
    have hL : MeromorphicOn (fun z : ℂ => g (z - c)) O := fun z hz =>
      ((hgan (z - c) hz.2).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl).meromorphicAt
    have hR : MeromorphicOn (fun z : ℂ => m z * g z) O := fun z hz =>
      (hm z (mem_univ z)).mul (hgan z hz.1).meromorphicAt
    have hSO : (fun t : ℝ => (t : ℂ)) '' Ioo (a + c) b ⊆ O := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨hWab t (by linarith) ht2, ?_⟩
      show ((t : ℂ) - (c : ℂ)) ∈ W
      rw [show (t : ℂ) - (c : ℂ) = ((t - c : ℝ) : ℂ) by push_cast; ring]
      exact hWab _ (by linarith) (by linarith)
    have hPO : P ⊆ O := fun z hz => ⟨hrectW hz.1, hrectW (hrectSub hz.2 (by ring))⟩
    have hx₁P : (((a' + c + b') / 2 : ℝ) : ℂ) ∈ P :=
      ⟨⟨by simp; dsimp [b']; linarith, by simp; dsimp [b']; linarith, by simpa using hh⟩,
       ⟨by simp; dsimp [b']; linarith, by simp; dsimp [b']; linarith, by simpa using hh⟩⟩
    have hUpre : IsPreconnected (P ∪ (fun t : ℝ => (t : ℂ)) '' Ioo (a + c) b) :=
      ((hrectConv 0).inter (hrectConv c)).isPreconnected.union _ hx₁P
        ⟨(a' + c + b') / 2, ⟨by linarith, by linarith⟩, rfl⟩
        (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn)
    have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] ((d₁ + d₂) / 2)) (𝓝[≠] (((d₁ + d₂) / 2 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ ht h => ht (Complex.ofReal_injective h))
    have hfreq : ∃ᶠ z in 𝓝[≠] (((d₁ + d₂) / 2 : ℝ) : ℂ), g (z - c) = m z * g z :=
      htend.frequently (p := fun z : ℂ => g (z - c) = m z * g z)
        (eventually_nhdsWithin_of_eventually_nhds <|
          Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) fun t ht => hrel t ht.1 ht.2).frequently
    intro y hy
    exact meromorphicOn_eventuallyEq_of_frequently (hL.mono_set (union_subset hPO hSO))
      (hR.mono_set (union_subset hPO hSO)) hUpre
      (Or.inr ⟨(d₁ + d₂) / 2, ⟨by linarith, by linarith⟩, rfl⟩) (Or.inl hy) hfreq
  -- Verify meromorphy, compatibility, cover, and shift relation for shiftPiece
  have hg0 : MeromorphicOn g (rect 0) := hgan.meromorphicOn.mono_set hrectW
  have hmUp : ∀ k : ℕ, MeromorphicOn (shiftUp c m g k) (rect (k * c)) := fun k => by
    induction k with
    | zero => simpa [shiftUp] using hg0
    | succ k ih => intro z hz; exact (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.2
        (ih _ (hrectSub hz (by push_cast; ring)))).div (hm z (mem_univ z))
  have hmDn : ∀ k : ℕ, MeromorphicOn (shiftDown c m g k) (rect (-(k * c))) := fun k => by
    induction k with
    | zero => simpa [shiftDown] using hg0
    | succ k ih => intro z hz; exact (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2
        (hm (z + c) (mem_univ _))).mul (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2
        (ih _ (hrectAdd hz (by push_cast; ring))))
  have hmPiece : ∀ n : ℤ, MeromorphicOn (shiftPiece c m g n) (rect (n * c)) := fun n => by
    cases n with
    | ofNat k => simpa [shiftPiece] using hmUp k
    | negSucc k =>
      rw [show ((Int.negSucc k : ℤ) : ℝ) * c = -(((k + 1 : ℕ) : ℝ) * c) by rw [Int.cast_negSucc]; push_cast; ring]
      exact hmDn (k + 1)
  have hUpCompat : ∀ k : ℕ, ∀ z ∈ rect (k * c), z ∈ rect ((k + 1) * c) →
      ∀ᶠ w in 𝓝[≠] z, shiftUp c m g (k + 1) w = shiftUp c m g k w := fun k => by
    induction k with
    | zero =>
      intro z hz₁ hz₂
      filter_upwards [hrelP z ⟨by simpa using hz₁, by simpa using hz₂⟩, hm0' z] with w hw hmw
      show g (w - c) / m w = g w; rw [hw, mul_div_cancel_left₀ _ hmw]
    | succ k ih =>
      intro z hz₁ hz₂
      filter_upwards [eventually_comp_sub (p := fun w => shiftUp c m g (k + 1) w = shiftUp c m g k w) c
        (ih _ (hrectSub hz₁ (by push_cast; ring)) (hrectSub hz₂ (by push_cast; ring)))] with w hw
      show shiftUp c m g (k + 1) (w - c) / m w = shiftUp c m g k (w - c) / m w; rw [hw]
  have hDnCompat : ∀ k : ℕ, ∀ z ∈ rect (-((k + 1) * c)), z ∈ rect (-(k * c)) →
      ∀ᶠ w in 𝓝[≠] z, shiftDown c m g (k + 1) w = shiftDown c m g k w := fun k => by
    induction k with
    | zero =>
      intro z hz₁ hz₂
      filter_upwards [eventually_comp_add (p := fun w => g (w - c) = m w * g w) c
        (hrelP _ ⟨hrectAdd hz₁ (by push_cast; ring), hrectAdd hz₂ (by push_cast; ring)⟩)] with w hw
      show m (w + c) * g (w + c) = g w; rw [← hw, add_sub_cancel_right]
    | succ k ih =>
      intro z hz₁ hz₂
      filter_upwards [eventually_comp_add (p := fun w => shiftDown c m g (k + 1) w = shiftDown c m g k w) c
        (ih _ (hrectAdd hz₁ (by push_cast; ring)) (hrectAdd hz₂ (by push_cast; ring)))] with w hw
      show m (w + c) * shiftDown c m g (k + 1) (w + c) = m (w + c) * shiftDown c m g k (w + c); rw [hw]
  have hCompat : ∀ i j : ℤ, ∀ z ∈ rect (i * c), z ∈ rect (j * c) →
      ∀ᶠ w in 𝓝[≠] z, shiftPiece c m g i w = shiftPiece c m g j w := by
    intro i j z hi hj
    wlog hij : i ≤ j generalizing i j
    · exact (this j i hj hi (le_of_not_ge hij)).mono fun _ h => h.symm
    have hj1 : j ≤ i + 1 := by
      by_contra hcon
      have h2 : (i : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
      nlinarith [hi.2.1, hj.1, mul_nonneg (by linarith : (0 : ℝ) ≤ j - i - 2) hc.le, show b' - a' = L by dsimp [b']; ring]
    rcases (by omega : j = i ∨ j = i + 1) with rfl | rfl
    · exact Eventually.of_forall fun _ => rfl
    · cases i with
      | ofNat k =>
        exact (hUpCompat k z (by simpa using hi) (by simpa using hj)).mono fun _ h => h.symm
      | negSucc k =>
        have e : (Int.negSucc k : ℤ) + 1 = -(k : ℤ) := by omega
        rw [show ((Int.negSucc k : ℤ) : ℝ) * c = -((k + 1) * c) by rw [Int.cast_negSucc]; push_cast; ring] at hi
        rw [e, show ((-(k : ℤ) : ℤ) : ℝ) * c = -(k * c) by push_cast; ring] at hj
        rw [e, show shiftPiece c m g (-(k : ℤ)) = shiftDown c m g k by cases k <;> rfl]
        exact hDnCompat k z hi hj
  have hUnion : (⋃ n : ℤ, rect (n * c)) = horizontalStrip h := by
    ext z; simp only [mem_iUnion]
    refine ⟨fun ⟨_, hn⟩ => hn.2.2, fun hz => ⟨⌊(z.re - b') / c⌋ + 1, ?_, ?_, hz⟩⟩
    · have h1 := (div_lt_iff₀ hc).1 (Int.lt_floor_add_one ((z.re - b') / c))
      have h2 := (le_div_iff₀ hc).1 (Int.floor_le ((z.re - b') / c))
      push_cast; dsimp [b'] at *; nlinarith
    · have h1 := (div_lt_iff₀ hc).1 (Int.lt_floor_add_one ((z.re - b') / c))
      push_cast; nlinarith
  -- Glue pieces on the horizontal strip
  obtain ⟨F, hF, hpiece, -⟩ := exists_meromorphicOn_strip_gluing h hh
    (fun n : ℤ => rect (n * c)) (fun _ => hrectOpen _) hUnion (shiftPiece c m g) hmPiece hCompat
  have hFg0 : ∀ z ∈ rect 0, F =ᶠ[𝓝[≠] z] g := fun z hz => hpiece 0 z (by simpa using hz)
  have hFrel : ∀ z ∈ horizontalStrip h, ∀ᶠ w in 𝓝[≠] z, F (w - c) = m w * F w := fun z hz => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hUnion.symm ▸ hz)
    have hzc := hrectSub hn (t' := ((n - 1 : ℤ) : ℝ) * c) (by push_cast; ring)
    filter_upwards [hpiece n z hn, eventually_comp_sub c (hpiece (n - 1) (z - c) hzc), hm0' z] with w h1 h2 hmw
    rw [h2, h1]
    cases n with
    | ofNat k => cases k with
      | zero => show m (w - c + c) * g (w - c + c) = m w * g w; rw [sub_add_cancel]
      | succ k =>
        rw [show (Int.ofNat (k + 1) : ℤ) - 1 = (k : ℤ) by rw [Int.ofNat_eq_natCast]; omega]
        show shiftUp c m g k (w - c) = m w * (shiftUp c m g k (w - c) / m w)
        rw [mul_div_cancel₀ _ hmw]
    | negSucc k =>
      rw [show (Int.negSucc k : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by omega,
        show shiftPiece c m g (-((k + 2 : ℕ) : ℤ)) = shiftDown c m g (k + 2) from rfl]
      show m (w - c + c) * shiftDown c m g (k + 1) (w - c + c) = m w * shiftDown c m g (k + 1) w
      rw [sub_add_cancel]
  -- F agrees with g near every point of (a, b); override F on (a, b) to agree everywhere
  have hFseg : ∀ x : ℝ, a < x → x < b → F =ᶠ[𝓝[≠] (x : ℂ)] g := fun x hx1 hx2 =>
    meromorphicOn_eventuallyEq_of_frequently
      (hF.mono_set (by rintro _ ⟨t, _, rfl⟩; simpa [horizontalStrip] using hh))
      (hgan.meromorphicOn.mono_set (by rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩; exact hWab t h1 h2))
      (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn)
      ⟨(a' + b') / 2, ⟨by linarith, by linarith⟩, rfl⟩ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      (hFg0 _ ⟨by simp; dsimp [b']; linarith, by simp; dsimp [b']; linarith, by simpa using hh⟩).frequently
  let G : ℂ → ℂ := fun z => if z.im = 0 ∧ a < z.re ∧ z.re < b then g z else F z
  have hGF : ∀ z ∈ horizontalStrip h, G =ᶠ[𝓝[≠] z] F := fun z hz => by
    filter_upwards [(hF z hz).eventually_analyticAt] with w hw
    by_cases hc' : w.im = 0 ∧ a < w.re ∧ w.re < b
    · obtain ⟨him, hwa, hwb⟩ := hc'
      have hwe : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [him])
      have hFgw : F =ᶠ[𝓝[≠] w] g := hwe ▸ hFseg w.re hwa hwb
      have hFw : F w = g w := tendsto_nhds_unique
        ((hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hFgw)
        ((hwe ▸ (hgan _ (hWab w.re hwa hwb)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      show (if w.im = 0 ∧ a < w.re ∧ w.re < b then g w else F w) = F w
      rw [ite_eq_left ⟨him, hwa, hwb⟩, hFw]
    · show (if w.im = 0 ∧ a < w.re ∧ w.re < b then g w else F w) = F w
      rw [ite_eq_right hc']
  refine ⟨h, hh, G, fun z hz => (hF z hz).congr (hGF z hz).symm, fun x hx1 hx2 => by simp [G, hx1, hx2],
    fun z hz => ?_⟩
  have hzc : z - (c : ℂ) ∈ horizontalStrip h := by simpa [horizontalStrip] using hz
  filter_upwards [hGF z hz, eventually_comp_sub c (hGF (z - c) hzc), hFrel z hz] with w h1 h2 h3
  rw [h2, h1, h3]

end DOZZ.Proofs

end
