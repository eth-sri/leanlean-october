module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

noncomputable section

local notation "μ" => volume.restrict (Ici (0 : ℝ))

private lemma shift_ae (a) {p : ℝ → Prop} (hp : ∀ᵐ t ∂μ, p t) :
    ∀ᵐ t ∂μ, a ≤ t → p (t - a) := by
  have := ((measurePreserving_sub_right volume a).restrict_preimage
    measurableSet_Ici).quasiMeasurePreserving.ae hp
  rw [preimage_sub_const_Ici, zero_add, ae_restrict_iff' measurableSet_Ici] at this
  exact ae_restrict_of_ae this

section
variable {U : Type*}

private abbrev cat (τ : ℝ) (u v : ℝ → U) s := if s < τ then u s else v (s - τ)

variable [NormedAddCommGroup U]
local notation "L" => Lp U ∞ μ

private lemma mkL_norm {f : ℝ → U} {hf : MemLp f ∞ μ} {C} (hC : 0 ≤ C)
    (hb : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) : ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound hb)

private lemma ae_norm (u : L) : ∀ᵐ t ∂μ, ‖u t‖ ≤ ‖u‖ := by
  filter_upwards [enorm_ae_le_eLpNormEssSup u μ] with t ht
  simpa [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (ht.trans eLpNormEssSup_le_eLpNorm_top)

private lemma cat_bd (a) (u v : L) : ∀ᵐ t ∂μ, ‖cat a ⇑u ⇑v t‖ ≤ max ‖u‖ ‖v‖ := by
  filter_upwards [ae_norm u, shift_ae a (ae_norm v)] with t hu hv
  dsimp [cat]; split_ifs with ht
  · exact le_max_of_le_left hu
  · exact le_max_of_le_right (hv (not_lt.1 ht))

private abbrev catL (a) (u v : L) :=
  (memLp_top_of_bound (f := cat a ⇑u ⇑v)
    (StronglyMeasurable.ite measurableSet_Iio (Lp.stronglyMeasurable u)
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_id.sub_const a))).aestronglyMeasurable
    _ (cat_bd a u v)).toLp _

end

private lemma phillips (m : ℕ → Set ℕ → ℝ)
    (hadd : ∀ n {S T}, Disjoint S T → m n (S ∪ T) = m n S + m n T)
    (hbd : ∀ n, ∃ K, ∀ S, |m n S| ≤ K)
    (h0 : ∀ S, Tendsto (fun n => m n S) atTop (𝓝 0)) :
    Tendsto (fun n => m n {n}) atTop (𝓝 0) := by
  classical
  simp only [Metric.tendsto_atTop, Real.dist_0_eq_abs] at h0 ⊢
  intro ε hε; by_contra hnot; push Not at hnot
  let δ := ε / 4; have hδ : 0 < δ := by positivity
  let RSet := {S : Set ℕ // S.Infinite}
  have hstep : ∀ p : Set ℕ × RSet, ∃ n, ∃ T : RSet,
      n ∈ p.2.1 ∧ |m n p.1| < δ ∧ T.1 ⊆ p.2.1 \ Iic n ∧ ∀ B ⊆ T.1, |m n B| ≤ δ := fun ⟨F, S, hS⟩ => by
    obtain ⟨N, hN⟩ := h0 F δ hδ
    obtain ⟨n, hnS, hnN⟩ := hS.exists_notMem_finite (finite_lt_nat N)
    have ⟨T, hTS, hTinf, hTsm⟩ : ∃ T ⊆ S \ Iic n, T.Infinite ∧ ∀ B ⊆ T, |m n B| ≤ δ := by
      by_contra h; push Not at h
      have hbig : ∀ k : ℕ, ∀ R ⊆ S \ Iic n, R.Infinite →
          ∃ P N, P ⊆ R ∧ N ⊆ R ∧ k * δ ≤ m n P - m n N :=
        Nat.rec (fun _ _ _ => ⟨∅, ∅, by simp⟩)
          fun k ih R hRS hR => by
            let e := hR.natEmbedding
            let f r := range fun j => (e (2 * j + r)).1
            have hf r : f r ⊆ R := range_subset_iff.2 fun _ => (e _).2
            have hfi r : (f r).Infinite :=
              infinite_range_of_injective fun _ _ h => by have := e.injective (Subtype.ext h); omega
            obtain ⟨B, hB, hBδ⟩ := h (f 0) ((hf 0).trans hRS) (hfi 0)
            obtain ⟨P, N, hP, hN, hge⟩ := ih (f 1) ((hf 1).trans hRS) (hfi 1)
            have hdisj : Disjoint (f 1) (f 0) := disjoint_left.2 <| by
              rintro _ ⟨_, rfl⟩ ⟨_, hb⟩; have := e.injective (Subtype.ext hb); omega
            rcases le_total 0 (m n B) with h0 | h0
            · exact ⟨P ∪ B, N, by grind [hf 0, hf 1, hadd n (hdisj.mono hP hB)]⟩
            · exact ⟨P, N ∪ B, by grind [hf 0, hf 1, hadd n (hdisj.mono hN hB)]⟩
      obtain ⟨K, hK⟩ := hbd n; obtain ⟨k, hk⟩ := exists_nat_gt (2 * K / δ)
      obtain ⟨P, N, _, _, hge⟩ := hbig k _ Subset.rfl (hS.sdiff (finite_le_nat n))
      grind [abs_le, hK P, hK N, (div_lt_iff₀ hδ).1 hk]
    exact ⟨n, ⟨T, hTinf⟩, hnS, hN n (not_lt.1 hnN), hTS, hTsm⟩
  choose pick tail hpick hhead hsub hsmall using hstep
  let st : ℕ → Set ℕ × RSet :=
    Nat.rec (∅, ⟨{n | ε ≤ |m n {n}|}, infinite_of_forall_exists_gt fun N =>
      let ⟨n, hn, hbn⟩ := hnot (N + 1); ⟨n, hbn, hn⟩⟩)
      fun _ p => (insert (pick p) p.1, tail p)
  let n i := pick (st i); let F i := (st i).1; let R i := (st i).2.1
  have hnmem i : n i ∈ R i := hpick _
  have hnmono : StrictMono n :=
    strictMono_nat_of_lt_succ fun i => not_le.1 (hsub _ (hnmem (i + 1))).2
  have hRanti : Antitone R := antitone_nat_of_succ_le fun i m hm => (hsub _ hm).1
  have hFimg : ∀ i, F i = n '' Iio i := Nat.rec (by simp [F, st]) fun i ih => by
    change insert (n i) (F i) = _; rw [ih, ← image_insert_eq]; congr 1; ext k; grind
  obtain ⟨N, hN⟩ := h0 (range n) δ hδ
  let g := m (n N)
  have : g (range n) = g (F N) + g {n N} + g (n '' Ioi N) := by
    rw [hFimg, ← hadd _ (by simp [disjoint_left, hnmono.injective.eq_iff]; grind),
      ← hadd _ (by simp [disjoint_left, hnmono.injective.eq_iff]; grind)]
    congr 1; ext; simp; grind
  have := hN _ (hnmono.id_le N)
  have := hhead (st N)
  have := hsmall (st N) (n '' Ioi N) (image_subset_iff.2 fun j hj => hRanti hj (hnmem j))
  have : ε ≤ |g {n N}| := hRanti (Nat.zero_le N) (hnmem N)
  grind [abs_le, abs_lt, le_abs]

public section

namespace PalomarALCS

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
variable (T : ℝ → X →L[𝕜] X) (Φ : ℝ → Lp U ∞ μ →L[𝕜] X)
variable (hT_zero : T 0 = ContinuousLinearMap.id 𝕜 X)
variable (hT_semigroup : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → T (t + s) = (T t).comp (T s))
variable (hT_cont : ∀ x : X, Tendsto (fun t => T t x) (𝓝[≥] 0) (𝓝 x))
variable (hΦ_concat : ∀ τ t : ℝ, 0 ≤ τ → 0 ≤ t → ∀ u v w : Lp U ∞ μ,
  (⇑w =ᵐ[μ] fun s => if s < τ then u s else v (s - τ)) → Φ (τ + t) w = T t (Φ τ u) + Φ t v)

include hT_cont in
private lemma exists_bound_near_zero :
    ∃ τ > 0, ∃ M, ∀ t, 0 ≤ t → t ≤ τ → ‖T t‖ ≤ M := by
  by_contra h; push Not at h
  choose t ht0 htle htbig using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat n
  obtain ⟨C, hC⟩ := banach_steinhaus fun x =>
    let ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ <|
      (hT_cont x).comp <| tendsto_nhdsWithin_iff.2
        ⟨squeeze_zero ht0 htle tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ht0⟩).exists_norm_le
    ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  linarith [hC n, htbig n]

include hT_zero hT_semigroup hT_cont hΦ_concat

theorem zero_class : Tendsto (fun t => ‖Φ t‖) (𝓝[≥] 0) (𝓝 0) := by
  classical
  clear hT_semigroup
  let e (n : ℕ) : ℝ := 2⁻¹ ^ n
  have hmono {s t} (hs : 0 ≤ s) (hst : s ≤ t) : ‖Φ s‖ ≤ ‖Φ t‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => by
      have h := hΦ_concat (t - s) s (sub_nonneg.2 hst) hs 0 u (catL _ _ _) (MemLp.coeFn_toLp _)
      simp at h
      exact h ▸ (Φ t).le_opNorm_of_le ((mkL_norm (by positivity) (cat_bd _ _ u)).trans (by simp))
  have hstep n h : ∃ r > 0, 0 < h → ∃ u,
      ‖u‖ ≤ 1 ∧ ‖Φ h‖ - e n ≤ ‖Φ h u‖ ∧ r ≤ h ∧ ‖T r (Φ h u) - Φ h u‖ ≤ e n := by
    by_cases hh : 0 < h
    · have he : 0 < e n := pow_pos (by norm_num) n
      obtain ⟨u, hu, hnu⟩ := (Φ h).exists_lt_apply_of_lt_opNorm (sub_lt_self _ he)
      obtain ⟨δ, (hδ : 0 < δ), hc⟩ :=
        mem_nhdsGE_iff_exists_Ico_subset.1 ((hT_cont (Φ h u)).eventually (Metric.closedBall_mem_nhds _ he))
      let r := min h (δ / 2); have hr : 0 < r := by dsimp [r]; positivity
      exact ⟨r, hr, fun _ => ⟨u, hu.le, hnu.le, min_le_left _ _,
        by simpa [dist_eq_norm] using hc ⟨hr.le, (min_le_right _ _).trans_lt (by linarith)⟩⟩⟩
    · exact ⟨1, one_pos, False.elim ∘ hh⟩
  choose r_ hrp_ hP using hstep
  let h : ℕ → ℝ := Nat.rec 1 fun n x => r_ n x / 2
  have hh : ∀ n, 0 < h n := Nat.rec one_pos fun n _ => half_pos (hrp_ n (h n))
  choose u hu hnear hrle hclose using fun n => hP n (h n) (hh n)
  let r n := r_ n (h n); let x n := Φ (h n) (u n)
  have hh_succ n : h (n + 1) = r n / 2 := rfl
  have h_anti : Antitone h := antitone_nat_of_succ_le fun n => by grind
  have herr : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h_tendsto : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (hh n).le)
      (Nat.rec (by norm_num [h, e]) fun n ih => by grind [pow_succ]) herr
  let st n := 2 - r n - h n
  let win n := Ico (st n) (st n + h n)
  let blk n := (win n).indicator fun t => u n (t - st n)
  have hfin_le n : st n + h n ≤ st (n + 1) := by dsimp [st]; linarith [hrle (n + 1), hh_succ n]
  have hst_mono : Monotone st := monotone_nat_of_le_succ fun n => by grind
  have hwin_uniq {i j t} (hi : t ∈ win i) (hj : t ∈ win j) : i = j := by
    by_contra h; rcases lt_or_gt_of_ne h with h | h <;> have := hst_mono h <;> grind
  let master t := ∑' n, blk n t
  have hmaster_on {n t} (ht : t ∈ win n) : master t = blk n t :=
    tsum_eq_single n fun j hj => indicator_of_notMem (fun htj => hj (hwin_uniq htj ht)) _
  have hmaster_meas : StronglyMeasurable master :=
    stronglyMeasurable_of_tendsto atTop
      (fun N => Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ =>
        ((Lp.stronglyMeasurable (u n)).comp_measurable (measurable_id.sub_const _)).indicator measurableSet_Ico)
      (tendsto_pi_nhds.2 fun t => (summable_of_hasFiniteSupport <| Set.Subsingleton.finite fun i hi j hj =>
        hwin_uniq (mem_of_indicator_ne_zero hi) (mem_of_indicator_ne_zero hj)).hasSum.tendsto_sum_nat)
  have hmaster_bd : ∀ᵐ t ∂μ, ‖master t‖ ≤ 1 := by
    filter_upwards [ae_all_iff.2 fun n => shift_ae (st n) (ae_norm (u n))] with t ht
    rcases em (∃ n, t ∈ win n) with ⟨n, hn⟩ | hnt
    · simp [hmaster_on hn, blk, hn, (ht n hn.1).trans (hu n)]
    · simp [master, blk, not_exists.1 hnt]
  let raw (S : Set ℕ) := (⋃ n ∈ S, win n).indicator master
  have hraw_bd S : ∀ᵐ t ∂μ, ‖raw S t‖ ≤ 1 :=
    hmaster_bd.mono fun t ht => (norm_indicator_le_norm_self master t).trans ht
  have mp S : MemLp (raw S) ∞ μ := memLp_top_of_bound
    (hmaster_meas.indicator (MeasurableSet.biUnion (to_countable S) fun _ _ => measurableSet_Ico)).aestronglyMeasurable
    1 (hraw_bd S)
  let pack S := (mp S).toLp (raw S)
  let B n := T (h n) - ContinuousLinearMap.id 𝕜 X
  let A n := B n ∘L Φ 2
  have hPhil : Tendsto (fun n => ‖A n (pack {n})‖) atTop (𝓝 0) := by
    choose φ hφn hφe using fun n => exists_dual_vector'' 𝕜 (A n (pack {n}))
    have hre n z : |RCLike.re (φ n z)| ≤ ‖z‖ :=
      (RCLike.abs_re_le_norm _).trans (one_mul ‖z‖ ▸ (φ n).le_of_opNorm_le (hφn n) z)
    simpa [hφe] using phillips (fun n S => RCLike.re (φ n (A n (pack S))))
      (fun n S T hST => by
        rw [show pack (S ∪ T) = pack S + pack T by
          rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (.of_eq <| by
            simp only [raw, biUnion_union]
            exact indicator_union_of_disjoint (by
              simp only [disjoint_left, mem_iUnion]
              rintro _ ⟨i, hi, hti⟩ ⟨j, hj, htj⟩
              exact hST.ne_of_mem hi hj (hwin_uniq hti htj)) master),
          map_add, map_add, map_add])
      (fun n => ⟨‖A n‖, fun S => (hre n _).trans <| (A n).unit_le_opNorm _ (mkL_norm zero_le_one (hraw_bd S))⟩)
      (fun S => let y := Φ 2 (pack S); squeeze_zero_norm (fun n => by simpa [A] using hre n (B n y))
        (by simpa [B] using (((hT_cont y).comp
          (tendsto_nhdsWithin_iff.2 ⟨h_tendsto, .of_forall fun n => (hh n).le⟩)).sub_const y).norm))
  obtain ⟨τ, hτ, M, hTM⟩ := exists_bound_near_zero T hT_cont
  have hmoves : Tendsto (fun n => B n (x n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hPhil.add (herr.const_mul (M + 1)))
    filter_upwards [h_tendsto.eventually (Iic_mem_nhds hτ)] with n hn
    let p := pack {n}; let c := catL (st n) 0 (u n)
    have hΦpack : Φ 2 p = T (r n) (x n) := by
      have hst0 : 0 ≤ st n := by
        dsimp [st]; linarith [hrle n, show h n ≤ 1 from h_anti (Nat.zero_le n)]
      rw [show 2 = (st n + h n) + r n by dsimp [st]; ring,
        hΦ_concat (st n + h n) (r n) (by grind) (hrp_ n (h n)).le c 0 p (by
          filter_upwards [(mp {n}).coeFn_toLp, (MemLp.coeFn_toLp _ : ⇑c =ᵐ[μ] _),
            Lp.coeFn_zero U ∞ μ, shift_ae (st n + h n) (Lp.coeFn_zero U ∞ μ)] with t ht1 ht2 h0 h0s
          rw [ht1, ht2]; by_cases ht : t ∈ win n <;> simp [raw, ht, cat]
          · simp [hmaster_on ht, blk, ht, not_lt.2 ht.1, ht.2]
          · split_ifs <;> simp_all [win, not_lt]),
        hΦ_concat (st n) (h n) hst0 (hh n).le 0 (u n) c (MemLp.coeFn_toLp _)]
      simp [x]
    refine le_trans (by simpa [A, ← map_sub] using norm_sub_le (A n p) (B n (Φ 2 p - x n))) <|
      add_le_add le_rfl <| (B n).le_of_opNorm_le_of_le
        ((norm_sub_le _ _).trans (add_le_add (hTM _ (hh n).le hn) ContinuousLinearMap.norm_id_le))
        (hΦpack ▸ hclose n)
  let κ n := ‖Φ (h n)‖; let ℓ := ⨅ n, κ n
  have hκ_lim : Tendsto κ atTop (𝓝 ℓ) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => hmono (hh (n + 1)).le (h_anti (Nat.le_succ n)))
      ⟨0, forall_mem_range.2 fun _ => norm_nonneg _⟩
  have : 2 * ℓ ≤ ℓ := by
    simpa using le_of_tendsto_of_tendsto
      (((hκ_lim.sub herr).const_mul 2).comp (tendsto_add_atTop_nat 1))
      (hκ_lim.add (hmoves.norm.comp (tendsto_add_atTop_nat 1))) (.of_forall fun n => by
        let m := n + 1; let w := catL (h m) (u m) (u m)
        have : 2 * ‖x m‖ ≤ ‖Φ (2 * h m) w‖ + ‖B m (x m)‖ := by
          simpa [two_mul, hΦ_concat (h m) (h m) (hh m).le (hh m).le (u m) (u m) w (MemLp.coeFn_toLp _),
            x, B, ← two_smul 𝕜, norm_smul] using norm_sub_le (Φ (2 * h m) w) (B m (x m))
        have := ((Φ (2 * h m)).unit_le_opNorm w ((mkL_norm (by positivity) (cat_bd _ _ _)).trans (by simp [hu m]))).trans
          (hmono (t := h n) (by grind) (by grind))
        dsimp; linarith [hnear m])
  rw [show ℓ = 0 from le_antisymm (by linarith) (le_ciInf fun _ => norm_nonneg _)] at hκ_lim
  refine Metric.tendsto_nhds.2 fun ε hε =>
    let ⟨N, hN⟩ := (hκ_lim.eventually (gt_mem_nhds hε)).exists
    mem_nhdsGE_iff_exists_Ico_subset.2 ⟨h N, hh N, fun t ht => by
      simpa using (hmono ht.1 ht.2.le).trans_lt hN⟩

theorem continuousOn_Phi (u : Lp U ∞ μ) : ContinuousOn (fun t => Φ t u) (Ici 0) := by
  have hzu : Tendsto (fun r => ‖Φ r‖ * ‖u‖) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (zero_class T Φ hT_zero hT_semigroup hT_cont hΦ_concat).mul_const ‖u‖
  obtain ⟨τ, hτ, M, hTM⟩ := exists_bound_near_zero T hT_cont
  intro t₀ ht₀
  rcases ht₀.eq_or_lt with rfl | hpos
  · rw [ContinuousWithinAt, show Φ 0 u = 0 by
      simpa [hT_zero] using hΦ_concat 0 0 le_rfl le_rfl u u u (.of_forall fun _ => by simp)]
    exact squeeze_zero_norm (fun t => (Φ t).le_opNorm u) hzu
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨η, (hη : 0 < η), hsm⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      (hzu.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))
    let δ := min t₀ (min (η / 3) τ)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδη : δ ≤ η / 3 := by simp [δ, min_le_iff]
    let a := t₀ - δ; have ha : 0 ≤ a := sub_nonneg.2 (min_le_left _ _)
    have hu₁ : ∀ᵐ s ∂μ, ‖u (s + a)‖ ≤ ‖u‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ici, shift_ae (-a) (ae_norm u)] with s hs h
      simpa [sub_neg_eq_add] using h (by linarith [hs.out])
    let u₁ := (memLp_top_of_bound ((Lp.stronglyMeasurable u).comp_measurable
      (measurable_id.add_const a)).aestronglyMeasurable _ hu₁).toLp _
    let y := Φ a u
    have hcomp r (hr : 0 ≤ r) : Φ (a + r) u = T r y + Φ r u₁ :=
      hΦ_concat a r ha hr u u₁ u <| by
        filter_upwards [shift_ae a (show ⇑u₁ =ᵐ[μ] _ from MemLp.coeFn_toLp _)] with s hs
        split_ifs with h
        · rfl
        · simpa using (hs (not_lt.1 h)).symm
    obtain ⟨δ', hδ', hTc⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 <|
      (((hT_cont y).sub_const y).norm.const_mul M).eventually (gt_mem_nhds (show _ < ε / 2 by simp; positivity))
    refine ⟨min δ δ', lt_min hδ hδ', fun t _ hd => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, t = a + r := ⟨t - a, by ring⟩
    rw [Real.dist_eq, show a + r - t₀ = r - δ by dsimp [a]; ring, lt_min_iff, abs_lt] at hd
    have hr : 0 ≤ r := by linarith [hd.1.1]
    have : ‖T r y - T δ y‖ < ε / 2 := by
      have hm := le_min hr hδ.le
      rw [show ‖T r y - T δ y‖ = ‖T (min r δ + |r - δ|) y - T (min r δ) y‖ by
          rcases le_total r δ with h | h <;>
            simp [abs_of_nonneg, abs_of_nonpos, h, sub_nonneg, norm_sub_rev],
        hT_semigroup _ _ hm (abs_nonneg _), ContinuousLinearMap.comp_apply, ← map_sub]
      exact ((T _).le_of_opNorm_le (hTM _ hm (by simp [δ, min_le_iff])) _).trans_lt
        (hTc ⟨abs_nonneg _, hd.2⟩)
    have hΦb {s} (hs : s ∈ Ico 0 η) : ‖Φ s u₁‖ < ε / 4 :=
      ((Φ s).le_opNorm_of_le (mkL_norm (norm_nonneg u) hu₁)).trans_lt (hsm hs)
    rw [dist_eq_norm, hcomp r hr, ← sub_add_cancel t₀ δ, hcomp δ hδ.le, add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt <| (add_le_add le_rfl (norm_sub_le _ _)).trans_lt <| by
      linarith [hΦb ⟨hr, by linarith [hd.1.2]⟩, hΦb ⟨hδ.le, by linarith⟩]

end PalomarALCS
