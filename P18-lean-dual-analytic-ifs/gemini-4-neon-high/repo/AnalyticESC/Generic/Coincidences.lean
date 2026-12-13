module

public import AnalyticESC.Basic

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology

namespace IFS

variable {N : ℕ} {ε : ℝ}

private noncomputable def slope (N : ℕ) : ℝ := 1 / (2 * (N + 2))
private noncomputable def offset (i : Fin N) : ℝ := (2 * ((i : ℕ) : ℝ) + 2) * slope N
private theorem slope_pos : 0 < slope N := by unfold slope; positivity
private theorem slope_lt_one : slope N < 1 := by
  unfold slope; rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
private theorem offset_pos (i : Fin N) : 0 < offset i := mul_pos (by positivity) slope_pos
private theorem offset_add_slope_lt_one (i : Fin N) : offset i + slope N < 1 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hs : 2 * ((N : ℝ) + 2) * slope N = 1 := by unfold slope; field_simp
  unfold offset; nlinarith [slope_pos (N := N)]

private noncomputable def homotopy (Φ : IFS N ε) (t : ℂ) (i : Fin N) (z : ℂ) : ℂ :=
  (1 - t) * Φ.f i z + t * (slope N * z + offset i)

private noncomputable def compT (Φ : IFS N ε) (t : ℂ) (w : List (Fin N)) : ℂ → ℂ :=
  w.foldr (fun i g => homotopy Φ t i ∘ g) id

private theorem re_homotopy_mem (Φ : IFS N ε) {t : ℝ} (ht : t ∈ I) (i : Fin N) {x : ℝ} (hx : x ∈ I) :
    (homotopy Φ t i x).re ∈ I ∧ (0 < t → (homotopy Φ t i x).re ∈ Ioo 0 1) := by
  simp only [homotopy, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero, Complex.add_im]
  have hf := (Φ.inClass i).re_mem_I x hx
  have := offset_pos i; have := offset_add_slope_lt_one i
  have := mul_nonneg (slope_pos (N := N)).le hx.1; have := mul_le_of_le_one_right (slope_pos (N := N)).le hx.2
  have h1 := mul_nonneg (sub_nonneg.2 ht.2) hf.1; have h2 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hf.2)
  exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩, fun ht0 => ⟨by nlinarith, by nlinarith⟩⟩

private theorem exists_compT_ofReal (Φ : IFS N ε) {t : ℝ} (ht : t ∈ I) (w : List (Fin N)) {x : ℝ} (hx : x ∈ I) :
    ∃ y ∈ I, compT Φ t w x = y := by
  induction w with
  | nil => exact ⟨x, hx, rfl⟩
  | cons i w ih =>
    obtain ⟨y, hy, hyx⟩ := ih
    refine ⟨(homotopy Φ t i y).re, (re_homotopy_mem Φ ht i hy).1, ?_⟩
    show homotopy Φ t i (compT Φ t w x) = _
    rw [hyx]; exact Complex.ext rfl (by simp [homotopy, Complex.mul_im, Φ.im_f_ofReal i (Φ.nbhd_subset_two (Φ.mem hy))])

private theorem deriv_homotopy (Φ : IFS N ε) (t : ℂ) (i : Fin N) {z : ℂ} (hz : z ∈ nbhd (2 * ε)) :
    HasDerivAt (homotopy Φ t i) ((1 - t) * deriv (Φ.f i) z + t * slope N) z :=
  (((Φ.differentiableOn_f i).differentiableAt ((isOpen_nbhd _).mem_nhds hz)).hasDerivAt.const_mul (1 - t) |>.add
    ((((hasDerivAt_id z).const_mul (slope N : ℂ)).add_const (offset i : ℂ)).const_mul t)).congr_deriv (by simp)

theorem exists_noCoincidence_near (Φ : IFS N ε) {r : ℝ} (hr : 0 < r) :
    ∃ Ψ : IFS N ε, d2 Φ Ψ < r ∧ (∀ i, ∀ x ∈ I, (Ψ.f i x).re ∈ Ioo 0 1) ∧ Ψ.NoCoincidence := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨Φ, by simpa [Challenge.d2] using hr, fun i => i.elim0, fun u v huv =>
      absurd (by cases u with | nil => (cases v with | nil => rfl | cons i _ => exact i.elim0) | cons i _ => exact i.elim0) huv⟩
  set c := Φ.cmin; have hc : 0 < c := Φ.cmin_pos hN
  have hO := isOpen_nbhd (2 * ε)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  choose C hC using fun i => isCompact_image_I.exists_bound_of_continuousOn
    ((((Φ.differentiableOn_f i).deriv hO).deriv hO).continuousOn.mono fun _ ⟨x, hx, hx'⟩ => hx' ▸ Φ.nbhd_subset_two (Φ.mem hx))
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max C
  set K := C j₀
  have hK : 0 ≤ K := (norm_nonneg _).trans (hC j₀ 0 (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
  have hK' : ∀ i, ∀ x ∈ I, ‖deriv (deriv (Φ.f i)) x‖ ≤ K := fun i x hx => (hC i x (mem_image_of_mem _ hx)).trans (hj₀ i)
  have h1ne : ∀ u v : List (Fin N), u ≠ v → ∃ x ∈ I, compT Φ 1 u x ≠ compT Φ 1 v x := fun u v huv => by
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have hmem : ∀ i w {x : ℝ}, x ∈ I → (compT Φ 1 (i :: w) x).re ∈ Icc (offset i) (offset i + slope N) := fun i w {x} hx => by
      obtain ⟨y, hy, hyx⟩ := exists_compT_ofReal Φ (t := 1) ⟨zero_le_one, le_rfl⟩ w hx
      rw [Complex.ofReal_one] at hyx
      show (homotopy Φ 1 i (compT Φ 1 w x)).re ∈ _
      rw [hyx, show homotopy Φ 1 i y = ((slope N * y + offset i : ℝ) : ℂ) by simp [homotopy], Complex.ofReal_re]
      exact ⟨by linarith [mul_nonneg (slope_pos (N := N)).le hy.1], by linarith [mul_le_of_le_one_right (slope_pos (N := N)).le hy.2]⟩
    induction u generalizing v with
    | nil => cases v with | nil => exact absurd rfl huv | cons j v => exact ⟨0, h0, fun h => ((offset_pos j).trans_le (hmem j v h0).1).ne' (by rw [← h]; simp [compT])⟩
    | cons i u ih => cases v with
      | nil => exact ⟨0, h0, fun h => ((offset_pos i).trans_le (hmem i u h0).1).ne' (by rw [h]; simp [compT])⟩
      | cons j v =>
        by_cases hij : i = j
        · subst hij; obtain ⟨x, hx, hne⟩ := ih v fun h => huv (h ▸ rfl)
          refine ⟨x, hx, fun h => hne ?_⟩
          change homotopy Φ 1 i (compT Φ 1 u x) = homotopy Φ 1 i (compT Φ 1 v x) at h
          simp only [homotopy, sub_self, zero_mul, zero_add, one_mul] at h
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 slope_pos.ne') (add_right_cancel h)
        · refine ⟨0, h0, fun h => ?_⟩
          have hi := hmem i u h0; have hj := hmem j v h0; rw [h] at hi
          have hlt' : ∀ {a b : Fin N}, a < b → offset a + slope N < offset b := fun {a b} hab => by
            have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast (hab : (a : ℕ) + 1 ≤ b)
            unfold offset; nlinarith [slope_pos (N := N)]
          rcases lt_or_gt_of_ne hij with hlt | hlt <;> linarith [hlt' hlt, hi.1, hi.2, hj.1, hj.2]
  have hdiff : ∀ (w : List (Fin N)) {x : ℝ}, x ∈ I → ∃ O : Set ℂ, IsOpen O ∧ ((↑) : ℝ → ℂ) '' I ⊆ O ∧ DifferentiableOn ℂ (fun t => compT Φ t w x) O :=
    fun w {x} hx => by
      induction w with
      | nil => exact ⟨univ, isOpen_univ, subset_univ _, differentiableOn_const _⟩
      | cons i w ih =>
        obtain ⟨O, hO, hIO, hd⟩ := ih
        refine ⟨O ∩ (fun t => compT Φ t w x) ⁻¹' nbhd (2 * ε), hd.continuousOn.isOpen_inter_preimage hO (isOpen_nbhd _), ?_, ?_⟩
        · rintro _ ⟨s, hs, rfl⟩; obtain ⟨y, hy, hyx⟩ := exists_compT_ofReal Φ hs w hx
          exact ⟨hIO (mem_image_of_mem _ hs), by show compT Φ s w x ∈ nbhd (2 * ε); rw [hyx]; exact Φ.nbhd_subset_two (Φ.mem hy)⟩
        · have hg := hd.mono (inter_subset_left (t := (fun t => compT Φ t w x) ⁻¹' nbhd (2 * ε)))
          have hf : DifferentiableOn ℂ (fun t => Φ.f i (compT Φ t w x)) _ := (Φ.differentiableOn_f i).comp hg fun _ ht => ht.2
          show DifferentiableOn ℂ (fun t => (1 - t) * Φ.f i (compT Φ t w x) + t * (slope N * compT Φ t w x + offset i)) _; fun_prop
  set B : Set ℝ := ⋃ (u : List (Fin N)) (v : List (Fin N)) (_ : u ≠ v), {t | t ∈ I ∧ ∀ x ∈ I, compT Φ t u x = compT Φ t v x}
  have hB : B.Countable := countable_iUnion fun u => countable_iUnion fun v => countable_iUnion fun huv => Finite.countable <| by
    obtain ⟨x, hx, hne⟩ := h1ne u v huv
    obtain ⟨Ou, hOu, hIu, hdu⟩ := hdiff u hx; obtain ⟨Ov, hOv, hIv, hdv⟩ := hdiff v hx
    obtain ⟨ρ, hρ, hsub⟩ := isCompact_image_I.exists_thickening_subset_open (hOu.inter hOv) (subset_inter hIu hIv)
    have hsub' : nbhd ρ ⊆ Ou ∩ Ov := by rw [nbhd_eq_thickening]; exact hsub
    exact (finite_zeros hρ ((hdu.mono (hsub'.trans inter_subset_left)).sub (hdv.mono (hsub'.trans inter_subset_right)))
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [sub_eq_zero] using hne⟩).subset fun t ht => ⟨ht.1, sub_eq_zero.2 (ht.2 x hx)⟩
  obtain ⟨t, htB, ht⟩ := (hB.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (lt_min (by positivity : 0 < c / (c + 1)) (by positivity : 0 < r / (4 + K))))
  have ht0 := ht.1
  have ht1 : t * (c + 1) < c := (lt_div_iff₀ (by positivity)).1 (ht.2.trans_le (min_le_left _ _))
  have ht2 : t * (4 + K) < r := (lt_div_iff₀ (by positivity)).1 (ht.2.trans_le (min_le_right _ _))
  have ht_lt : t < 1 := by nlinarith [ht0]
  have ha := slope_pos (N := N); have ha1 := slope_lt_one (N := N)
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hin : ∀ i, InClass ε (homotopy Φ t i) := fun i => by
    have hder : ∀ z ∈ closure (nbhd ε), deriv (homotopy Φ t i) z = ((1 - t : ℝ) : ℂ) * deriv (Φ.f i) z + ((t * slope N : ℝ) : ℂ) := fun z hz => by
      rw [(deriv_homotopy Φ t i (Φ.closure_nbhd_subset_two hz)).deriv]; push_cast; ring
    have hn1 : ∀ z, ‖((1 - t : ℝ) : ℂ) * deriv (Φ.f i) z‖ = (1 - t) * ‖deriv (Φ.f i) z‖ := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hn2 : ‖((t * slope N : ℝ) : ℂ)‖ = t * slope N := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine InClass.of_deriv Φ.ε_pos (fun _ hz => (deriv_homotopy Φ t i hz).differentiableAt.differentiableWithinAt)
      (fun _ hx => by simp [homotopy, Complex.mul_im, Φ.im_f_ofReal i hx])
      (fun _ hx => (re_homotopy_mem Φ ⟨ht0.le, ht_lt.le⟩ i hx).1)
      (fun z hz h0 => by
        rw [hder z hz, add_eq_zero_iff_eq_neg] at h0
        have := congrArg norm h0; rw [norm_neg, hn1, hn2] at this
        nlinarith [mul_le_mul_of_nonneg_left (Φ.cmin_le_norm_deriv i hz) (by linarith : (0 : ℝ) ≤ 1 - t), mul_lt_mul_of_pos_left ha1 ht0])
      (fun z hz => by
        rw [hder z hz]
        exact (norm_add_le _ _).trans_lt (by rw [hn1, hn2]; nlinarith [mul_lt_mul_of_pos_left ((Φ.inClass i).norm_deriv_lt_one z hz) (by linarith : (0 : ℝ) < 1 - t), mul_lt_mul_of_pos_left ha1 ht0]))
  have hd2 : ∀ i, d2Map (Φ.f i) (homotopy Φ t i) ≤ t * (4 + K) := fun i => by
    have hmem : ∀ x : I, ((x : ℝ) : ℂ) ∈ nbhd (2 * ε) := fun x => Φ.nbhd_subset_two (Φ.mem x.2)
    have e0 : ∀ x : I, ‖Φ.f i ((x : ℝ) : ℂ) - homotopy Φ t i ((x : ℝ) : ℂ)‖ ≤ t * 2 := fun x => by
      have hf : ‖Φ.f i ((x : ℝ) : ℂ)‖ ≤ 1 := by
        have hre := (Φ.inClass i).re_mem_I x x.2
        rw [show Φ.f i ((x : ℝ) : ℂ) = ((Φ.f i x).re : ℂ) from Φ.comp_ofReal [i] x.2, Complex.norm_real, Real.norm_of_nonneg hre.1]; exact hre.2
      have hh : ‖(slope N : ℂ) * x + offset i‖ ≤ 1 := by
        rw [show (slope N : ℂ) * x + offset i = ((slope N * x + offset i : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [offset_pos i, mul_nonneg ha.le x.2.1])]
        linarith [offset_add_slope_lt_one i, mul_le_of_le_one_right ha.le x.2.2]
      rw [show Φ.f i ((x : ℝ) : ℂ) - homotopy Φ t i ((x : ℝ) : ℂ) = t * (Φ.f i ((x : ℝ) : ℂ) - (slope N * x + offset i)) by unfold homotopy; ring, norm_mul, hnt]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) ht0.le
    have e1 : ∀ x : I, ‖deriv (Φ.f i) ((x : ℝ) : ℂ) - deriv (homotopy Φ t i) ((x : ℝ) : ℂ)‖ ≤ t * 2 := fun x => by
      have h1 := (Φ.inClass i).norm_deriv_lt_one _ (Φ.cl x.2)
      have h2 : ‖(slope N : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]; exact ha1.le
      rw [show deriv (Φ.f i) ((x : ℝ) : ℂ) - deriv (homotopy Φ t i) ((x : ℝ) : ℂ) = t * (deriv (Φ.f i) ((x : ℝ) : ℂ) - slope N) by
        rw [(deriv_homotopy Φ t i (hmem x)).deriv]; ring, norm_mul, hnt]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) ht0.le
    have e2 : ∀ x : I, ‖deriv (deriv (Φ.f i)) ((x : ℝ) : ℂ) - deriv (deriv (homotopy Φ t i)) ((x : ℝ) : ℂ)‖ ≤ t * K := fun x => by
      have heq : deriv (homotopy Φ t i) =ᶠ[𝓝 ((x : ℝ) : ℂ)] fun z => (1 - t) * deriv (Φ.f i) z + t * slope N :=
        Eventually.mono (hO.mem_nhds (hmem x)) fun _ hz => (deriv_homotopy Φ t i hz).deriv
      rw [heq.deriv_eq, deriv_add_const, deriv_const_mul _ (((Φ.differentiableOn_f i).deriv hO).differentiableAt (hO.mem_nhds (hmem x))),
        show deriv (deriv (Φ.f i)) ((x : ℝ) : ℂ) - (1 - t) * deriv (deriv (Φ.f i)) ((x : ℝ) : ℂ) = t * deriv (deriv (Φ.f i)) ((x : ℝ) : ℂ) by ring,
        norm_mul, hnt]
      exact mul_le_mul_of_nonneg_left (hK' i x x.2) ht0.le
    unfold d2Map; linarith [Real.iSup_le e0 (by positivity), Real.iSup_le e1 (by positivity), Real.iSup_le e2 (by positivity)]
  exact ⟨⟨homotopy Φ t, Φ.ε_pos, hin⟩, (Real.iSup_le hd2 (by positivity)).trans_lt ht2,
    fun i x hx => (re_homotopy_mem Φ ⟨ht0.le, ht_lt.le⟩ i hx).2 ht0,
    fun u v huv => by_contra fun h => htB (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨huv, ⟨ht0.le, ht_lt.le⟩, fun x hx => by_contra fun hne => h ⟨x, hx, hne⟩⟩⟩⟩)⟩

end IFS

end AnalyticESC
