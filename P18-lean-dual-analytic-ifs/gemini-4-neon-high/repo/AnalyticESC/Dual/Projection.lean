module

public import AnalyticESC.Basic

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology

namespace Word

variable {N : ℕ}

theorem length_take (w : Word N) (n : ℕ) : ((w.take n).length : ℕ∞) = min (n : ℕ∞) w.length := by
  cases w with | fin w => simpa [take, length, List.length_take] using Nat.mono_cast.map_min | inf w => simp [take, length]

theorem isSome_get?_iff (w : Word N) (n : ℕ) : (w.get? n).isSome ↔ (n : ℕ∞) < w.length := by
  cases w with | fin w => simp [get?, length, Option.isSome_iff_ne_none] | inf w => simp [get?, length]

theorem length_take_of_get?_eq_some {w : Word N} {n : ℕ} {i : Fin N} (h : w.get? n = some i) :
    (w.take n).length = n := by
  have h1 := length_take w n
  rw [min_eq_left ((isSome_get?_iff w n).1 (by simp [h])).le] at h1; exact_mod_cast h1

private theorem getElem?_take_word (w : Word N) (n k : ℕ) :
    (w.take n)[k]? = if k < n then w.get? k else none := by
  cases w with
  | fin w => simp [take, get?, List.getElem?_take]
  | inf w => simp only [take, List.getElem?_ofFn, get?]; split_ifs <;> rfl

private theorem ext_get? {v w : Word N} (h : ∀ n, v.get? n = w.get? n) : v = w := by
  cases v with
  | fin v => cases w with | fin w => exact congrArg fin (List.ext_getElem? h) | inf w => simpa [get?] using h v.length
  | inf v => cases w with | fin w => simpa [get?] using h w.length | inf w => exact congrArg inf (funext fun n => Option.some_injective _ (h n))

private theorem get?_prepend (a : List (Fin N)) (w : Word N) (n : ℕ) :
    (w.prepend a).get? n = if n < a.length then a[n]? else w.get? (n - a.length) := by
  cases w with | fin w => simp [prepend, get?, List.getElem?_append] | inf w => simp only [prepend, get?]; split_ifs with hn <;> simp [hn]

theorem length_prepend (a : List (Fin N)) (w : Word N) : (w.prepend a).length = a.length + w.length := by
  cases w <;> simp [prepend, length]

theorem get?_prepend_add (a : List (Fin N)) (w : Word N) (n : ℕ) :
    (w.prepend a).get? (a.length + n) = w.get? n := by simp [get?_prepend]

theorem le_commonPrefixLength_iff {i j : Word N} {n : ℕ} :
    (n : ℕ∞) ≤ i.commonPrefixLength j ↔ ∀ k < n, (i.get? k).isSome ∧ i.get? k = j.get? k :=
  ⟨fun h => by_contra fun hn => by
    simp only [not_forall] at hn; obtain ⟨k, hk, hk'⟩ := hn
    have hle : i.commonPrefixLength j ≤ k := iSup₂_le fun m hm => by_contra fun hmk => hk' (hm k (by exact_mod_cast not_le.1 hmk))
    have := h.trans hle; norm_cast at this; omega,
   fun h => le_iSup₂ (f := fun (n : ℕ) (_ : ∀ k < n, (i.get? k).isSome ∧ i.get? k = j.get? k) => (n : ℕ∞)) n h⟩

theorem commonPrefixLength_lt_top {i j : Word N} (h : i ≠ j) : i.commonPrefixLength j < ⊤ :=
  lt_top_iff_ne_top.2 fun htop => h (ext_get? fun k =>
    (le_commonPrefixLength_iff.1 (htop ▸ le_top : ((k + 1 : ℕ) : ℕ∞) ≤ i.commonPrefixLength j) k (Nat.lt_succ_self k)).2)

theorem exists_eq_prepend {i j : Word N} {n : ℕ} (h : (n : ℕ∞) ≤ i.commonPrefixLength j) :
    ∃ (a : List (Fin N)) (i' j' : Word N), a.length = n ∧ i = i'.prepend a ∧ j = j'.prepend a := by
  have hP := le_commonPrefixLength_iff.1 h
  have eq_prep : ∀ {w : Word N}, (∀ k < n, (w.get? k).isSome) → ∃ w' : Word N, w = w'.prepend (w.take n) ∧ (w.take n).length = n := fun {w} hw => by
    have hle : (n : ℕ∞) ≤ w.length := match n with
      | 0 => by simp
      | m + 1 => by exact_mod_cast Order.add_one_le_of_lt ((isSome_get?_iff w m).1 (hw m (Nat.lt_succ_self m)))
    have hlen : (w.take n).length = n := by have := length_take w n; rw [min_eq_left hle] at this; exact_mod_cast this
    let w' : Word N := match w with | fin v => fin (v.drop n) | inf v => inf fun k => v (n + k)
    have hw' : ∀ k, w'.get? k = w.get? (n + k) := fun k => by cases w with | fin v => simp [w', get?, List.getElem?_drop] | inf v => rfl
    exact ⟨w', ext_get? fun k => by rw [get?_prepend, hlen, getElem?_take_word, hw']; split_ifs with hk; rfl; congr 1; omega, hlen⟩
  obtain ⟨i', hi', hilen⟩ := eq_prep fun k hk => (hP k hk).1
  obtain ⟨j', hj', -⟩ := eq_prep fun k hk => (hP k hk).2 ▸ (hP k hk).1
  have htake : i.take n = j.take n := List.ext_getElem? fun k => by
    rw [getElem?_take_word, getElem?_take_word]; split_ifs with hk; exact (hP k hk).2; rfl
  exact ⟨i.take n, i', j', hilen, hi', htake ▸ hj'⟩

end Word

namespace IFS

variable {N : ℕ} {ε : ℝ} (Φ : IFS N ε)

theorem dualTerm_of_get?_eq_none {w : Word N} {n : ℕ} (h : w.get? n = none) (z : ℂ) :
    Φ.dualTerm w n z = 0 := by simp [dualTerm, h]

theorem dualTerm_of_get?_eq_some {w : Word N} {n : ℕ} {i : Fin N} (h : w.get? n = some i) (z : ℂ) :
    Φ.dualTerm w n z = Φ.nonlin i (Φ.comp (w.take n).reverse z) * deriv (Φ.comp (w.take n).reverse) z := by
  simp [dualTerm, h]

private theorem exists_dualTerm_bound : ∃ C, 0 ≤ C ∧ ∀ (w : Word N) (n : ℕ), ∀ z ∈ closure (nbhd ε),
    ‖Φ.dualTerm w n z‖ ≤ C * Φ.cmax ^ n := by
  obtain ⟨C, hC0, hC⟩ := Φ.exists_nonlin_bound
  refine ⟨C, hC0, fun w n z hz => ?_⟩
  cases h : w.get? n with
  | none => rw [Φ.dualTerm_of_get?_eq_none h, norm_zero]; exact mul_nonneg hC0 (pow_nonneg Φ.cmax_nonneg n)
  | some i =>
    rw [Φ.dualTerm_of_get?_eq_some h, norm_mul]
    have h2 := Φ.norm_deriv_comp_le (w.take n).reverse hz; rw [List.length_reverse, Word.length_take_of_get?_eq_some h] at h2
    exact mul_le_mul (hC i _ (Φ.mapsTo_comp_closure (w.take n).reverse hz)) h2 (norm_nonneg _) hC0

theorem summable_dualTerm (w : Word N) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    Summable fun n => Φ.dualTerm w n z := by
  obtain ⟨C, -, hC⟩ := Φ.exists_dualTerm_bound
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one).mul_left C) fun n => hC w n z hz

theorem dualProj_fin_eq_sum (a : List (Fin N)) (z : ℂ) :
    Φ.dualProj (.fin a) z = ∑ n ∈ Finset.range a.length, Φ.dualTerm (.fin a) n z :=
  tsum_eq_sum fun n hn => Φ.dualTerm_of_get?_eq_none (by simp [Word.get?, Finset.mem_range.not.1 hn]) z

theorem dualProj_singleton (i : Fin N) (z : ℂ) : Φ.dualProj (.fin [i]) z = Φ.nonlin i z := by
  rw [dualProj_fin_eq_sum]; simp [dualTerm, Word.get?, Word.take]

theorem differentiableOn_dualProj (w : Word N) : DifferentiableOn ℂ (Φ.dualProj w) (nbhd ε) := by
  obtain ⟨C, -, hC⟩ := Φ.exists_dualTerm_bound
  refine Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one).mul_left C) (fun n => ?_) (isOpen_nbhd ε)
    fun n z hz => hC w n z (subset_closure hz)
  cases h : w.get? n with
  | none => rw [show Φ.dualTerm w n = fun _ => 0 from funext (Φ.dualTerm_of_get?_eq_none h)]; exact differentiableOn_const 0
  | some i =>
    rw [show Φ.dualTerm w n = fun z => Φ.nonlin i (Φ.comp (w.take n).reverse z) * deriv (Φ.comp (w.take n).reverse) z from
      funext (Φ.dualTerm_of_get?_eq_some h)]
    obtain ⟨U, -, hU, -, hnl⟩ := Φ.exists_differentiableOn_nonlin i
    exact (hnl.comp (Φ.differentiableOn_comp _) fun _ hz => hU (subset_closure (Φ.mapsTo_comp _ hz))).mul
      ((Φ.differentiableOn_comp _).deriv (isOpen_nbhd ε))

theorem im_dualProj_ofReal (w : Word N) {t : ℝ} (ht : (t : ℂ) ∈ nbhd ε) :
    (Φ.dualProj w t).im = 0 := by
  rw [dualProj, Complex.im_tsum (Φ.summable_dualTerm w (subset_closure ht))]
  have h0 : ∀ n, (Φ.dualTerm w n t).im = 0 := fun n => by
    cases h : w.get? n with
    | none => simp [Φ.dualTerm_of_get?_eq_none h]
    | some i =>
      rw [Φ.dualTerm_of_get?_eq_some h]
      have h1 : Φ.comp (w.take n).reverse t = ((Φ.comp (w.take n).reverse t).re : ℂ) := Complex.ext rfl (by simp [Φ.im_comp_ofReal _ ht])
      have h3 := Φ.im_nonlin_ofReal i (h1 ▸ Φ.mapsTo_comp _ ht); rw [← h1] at h3
      simp [Complex.mul_im, h3, Φ.im_deriv_comp_ofReal _ ht]
  simp [h0]

theorem dualProj_prepend (a : List (Fin N)) (w : Word N) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    Φ.dualProj (w.prepend a) z =
      Φ.dualProj (.fin a) z + deriv (Φ.comp a.reverse) z * Φ.dualProj w (Φ.comp a.reverse z) := by
  rw [dualProj_fin_eq_sum]; unfold dualProj
  rw [← (Φ.summable_dualTerm (w.prepend a) hz).sum_add_tsum_nat_add a.length, ← tsum_mul_left]
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    have hg : (w.prepend a).get? n = (Word.fin a).get? n := by rw [Word.get?_prepend]; simp [Word.get?, hn']
    have ht : (w.prepend a).take n = a.take n :=
      List.ext_getElem? fun k => by rw [Word.getElem?_take_word, Word.get?_prepend, List.getElem?_take]; split_ifs <;> first | rfl | omega
    cases h : (Word.fin a).get? n with
    | none => rw [Φ.dualTerm_of_get?_eq_none (hg.trans h), Φ.dualTerm_of_get?_eq_none h]
    | some i => rw [Φ.dualTerm_of_get?_eq_some (hg.trans h), Φ.dualTerm_of_get?_eq_some h, ht]; rfl
  · refine tsum_congr fun m => ?_
    have hg : (w.prepend a).get? (m + a.length) = w.get? m := by rw [add_comm]; exact Word.get?_prepend_add a w m
    have ht : (w.prepend a).take (m + a.length) = a ++ w.take m :=
      List.ext_getElem? fun k => by rw [Word.getElem?_take_word, Word.get?_prepend, List.getElem?_append, Word.getElem?_take_word]; split_ifs <;> first | rfl | omega
    cases h : w.get? m with
    | none => rw [Φ.dualTerm_of_get?_eq_none (hg.trans h), Φ.dualTerm_of_get?_eq_none h, mul_zero]
    | some i =>
      rw [Φ.dualTerm_of_get?_eq_some (hg.trans h), Φ.dualTerm_of_get?_eq_some h, ht,
        List.reverse_append, Φ.deriv_comp_append _ _ hz, Φ.comp_append, Function.comp_apply]; ring

theorem dualProj_fin_reverse (v : List (Fin N)) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    Φ.dualProj (.fin v.reverse) z = deriv (deriv (Φ.comp v)) z / deriv (Φ.comp v) z := by
  induction v with
  | nil => simp [dualProj, dualTerm, Word.get?, deriv_id']
  | cons i v ih =>
    have hd2 : deriv (deriv (Φ.comp (i :: v))) z =
        deriv (deriv (Φ.f i)) (Φ.comp v z) * deriv (Φ.comp v) z ^ 2 + deriv (Φ.f i) (Φ.comp v z) * deriv (deriv (Φ.comp v)) z := by
      obtain ⟨U, hUo, hU, hd⟩ := Φ.exists_differentiableOn_comp v
      have hfi := Φ.differentiableOn_f i; have ho2 := isOpen_nbhd (2 * ε)
      have hW := hd.continuousOn.isOpen_inter_preimage hUo ho2
      have hzW : z ∈ U ∩ Φ.comp v ⁻¹' nbhd (2 * ε) := ⟨hU hz, Φ.closure_nbhd_subset_two (Φ.mapsTo_comp_closure v hz)⟩
      have heq : deriv (Φ.comp (i :: v)) =ᶠ[𝓝 z] fun u => deriv (Φ.f i) (Φ.comp v u) * deriv (Φ.comp v) u :=
        Eventually.mono (hW.mem_nhds hzW) fun u hu => by
          rw [Φ.comp_cons]; exact deriv_comp u (hfi.differentiableAt (ho2.mem_nhds hu.2)) (hd.differentiableAt (hUo.mem_nhds hu.1))
      rw [heq.deriv_eq]
      exact ((((hfi.deriv ho2).differentiableAt (ho2.mem_nhds hzW.2)).hasDerivAt.comp z
        (hd.differentiableAt (hUo.mem_nhds hzW.1)).hasDerivAt).mul
        ((hd.deriv hUo).differentiableAt (hUo.mem_nhds hzW.1)).hasDerivAt).deriv.trans (by rw [Function.comp_apply]; ring)
    have hfin : (Word.fin [i]).prepend v.reverse = Word.fin (i :: v).reverse := by rw [List.reverse_cons]; rfl
    rw [← hfin, Φ.dualProj_prepend _ _ hz, ih, List.reverse_reverse, dualProj_singleton, hd2, Φ.deriv_comp_cons i v hz, nonlin]
    have h1 := (Φ.inClass i).deriv_ne_zero _ (Φ.mapsTo_comp_closure v hz)
    have h2 := Φ.deriv_comp_ne_zero v hz
    field_simp; ring

theorem exists_dualProj_bounds :
    ∃ M, 0 ≤ M ∧ (∀ w : Word N, ∀ z ∈ closure (nbhd ε), ‖Φ.dualProj w z‖ ≤ M) ∧
      ∀ (i j : Word N) (m : ℕ), (m : ℕ∞) ≤ i.commonPrefixLength j →
        ∀ z ∈ closure (nbhd ε), ‖Φ.dualProj i z - Φ.dualProj j z‖ ≤ 2 * M * Φ.cmax ^ m := by
  obtain ⟨C, hC0, hC⟩ := Φ.exists_dualTerm_bound
  set M := C * (1 - Φ.cmax)⁻¹
  have hM : ∀ w : Word N, ∀ z ∈ closure (nbhd ε), ‖Φ.dualProj w z‖ ≤ M := fun w z hz =>
    tsum_of_norm_bounded ((hasSum_geometric_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one).mul_left C) fun n => hC w n z hz
  refine ⟨M, mul_nonneg hC0 (inv_nonneg.2 (sub_nonneg.2 Φ.cmax_lt_one.le)), hM, fun i j m hm z hz => ?_⟩
  obtain ⟨a, i', j', ha, rfl, rfl⟩ := Word.exists_eq_prepend hm
  rw [Φ.dualProj_prepend a i' hz, Φ.dualProj_prepend a j' hz, add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
  have hz' := Φ.mapsTo_comp_closure a.reverse hz
  have h1 := Φ.norm_deriv_comp_le a.reverse hz; rw [List.length_reverse, ha] at h1
  have h2 : ‖Φ.dualProj i' (Φ.comp a.reverse z) - Φ.dualProj j' (Φ.comp a.reverse z)‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hM i' _ hz', hM j' _ hz'])
  exact (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg Φ.cmax_nonneg _)).trans_eq (by ring)

end IFS

end AnalyticESC
