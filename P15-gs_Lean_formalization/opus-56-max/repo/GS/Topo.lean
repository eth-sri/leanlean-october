import Mathlib
import GS.Core
open Set Metric MeasureTheory Polynomial Filter Topology Matrix Complex
namespace GS
noncomputable section

abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem det_interp {n : ℕ} (s : Finset ℝ) (hc : n < s.card) (D : Eu n →L[ℝ] Eu n) (t : ℝ) : 
    (1 + t • D).det = ∑ i ∈ s, (1 + i • D).det * eval t (Lagrange.basis s id i) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨p, g, h⟩ : ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, (1 + t • D).det = eval t p := by
    refine ⟨_, (natDegree_det_X_add_C_le (LinearMap.toMatrix b b D) 1).trans_eq (Fintype.card_fin n), fun t => ?_⟩
    rw [← coe_evalRingHom, RingHom.map_det, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, add_comm, apply_ite, eq_comm, mul_comm t]
  have := congrArg (eval t) (Lagrange.eq_interpolate (v := id) (injOn_id (s : Set ℝ)) (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (g.trans_lt hc))))
  simpa [Lagrange.interpolate_apply, eval_finsetSum, h]

theorem no_retraction {n : ℕ} {r : Eu n → Eu n} (hr : ContDiff ℝ 1 r) (h1 : ∀ x, ‖r x‖ = 1)
    (h2 : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  let O := ball (0 : Eu n) 1
  let A := fun (t : ℝ) x => 1 + t • (fderiv ℝ r x - 1)
  have hA : Continuous fun p : ℝ × Eu n => (A p.1 p.2).det := by
    have := hr.continuous_fderiv one_ne_zero
    exact ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have cB := isCompact_closedBall (0 : Eu n) 1
  obtain ⟨K, hK⟩ := (hr.sub contDiff_id).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 1) cB
  have p : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ closedBall (0 : Eu n) 1, 0 < (A t x).det :=
    cB.eventually_forall_of_forall_eventually fun y _ => (isOpen_lt continuous_const hA).eventually_mem (by simp [A, ContinuousLinearMap.det])
  have key : ∀ᶠ t in 𝓝[>] (0:ℝ), ∫ x in O, (A t x).det = ∫ x in O, 1 := by
    filter_upwards [nhdsWithin_le_nhds p, self_mem_nhdsWithin, nhdsWithin_le_nhds <| (continuous_mul_const (K : ℝ)).continuousAt.eventually_lt_const (by simp : 0 * (K : ℝ) < 1), nhdsWithin_le_nhds <| gt_mem_nhds one_pos] with t ha h0 hk ht
    let f x := x + t • (r x - x)
    have hf x : HasStrictFDerivAt f (A t x) x := (hasStrictFDerivAt_id x).add (((hr.contDiffAt.hasStrictFDerivAt one_ne_zero).sub (hasStrictFDerivAt_id x)).const_smul t)
    have inj : InjOn f O := by
      intro x hx y hy h
      have := hK.dist_le_mul x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
      have h : x - y = -t • ((r x - x) - (r y - y)) := by
        simp only [f] at h
        rw [← sub_eq_zero] at h ⊢
        rw [← h]
        module
      have h := congr(‖$h‖)
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (le_of_lt h0), ← dist_eq_norm, ← dist_eq_norm] at h
      refine dist_le_zero.1 ?_
      simp only [id] at this
      nlinarith [dist_nonneg (x := x) (y := y), mul_le_mul_of_nonneg_left this h0.le]
    have mp : MapsTo f O O := by
        intro x hx
        have := norm_add_le ((1 - t) • x) (t • r x)
        simp only [mem_ball_zero_iff, norm_smul, O, h1, Real.norm_of_nonneg (le_of_lt h0), Real.norm_of_nonneg (sub_pos.2 ht).le, f] at *
        rw [show x + t • (r x - x) = (1 - t) • x + t • r x by module]
        nlinarith
    have im : f '' O = O := by
      refine mp.image_subset.antisymm ((convex_ball (0 : Eu n) 1).isPreconnected.subset_of_closure_inter_subset ?_ ⟨f 0, mp (mem_ball_self one_pos), mem_image_of_mem f (mem_ball_self one_pos)⟩ ?_)
      · refine isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [← (hf x).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.equivOfDetNeZero _ (ha x (ball_subset_closedBall hx)).ne').surjective)]
        exact Filter.image_mem_map (isOpen_ball.mem_nhds hx)
      · rintro y ⟨hy, hy'⟩
        obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) (cB.image (continuous_iff_continuousAt.2 fun x => (hf x).continuousAt)).isClosed hy
        refine ⟨x, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx) fun h => ?_), rfl⟩
        simp [f, h2 x h, h] at hy'
    have := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt) inj (fun _ => (1:ℝ))
    rw [im] at this
    rw [this]
    exact setIntegral_congr_fun measurableSet_ball fun x hx => by simp [abs_of_pos (ha x (ball_subset_closedBall hx))]
  obtain ⟨δ, h0, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 key
  obtain ⟨s, hs, hc⟩ := (Ioo_infinite (mem_Ioi.1 h0)).exists_subset_card_eq (n + 1)
  have z x : (A 1 x).det = 0 := by
    by_contra h
    have a := (hr.differentiable one_ne_zero x).hasFDerivAt.norm_sq.unique (by simpa [h1] using hasFDerivAt_const (1:ℝ) x)
    obtain ⟨v, hv⟩ := (LinearMap.equivOfDetNeZero _ h).surjective (r x)
    have := congr($a v)
    simp [show fderiv ℝ r x v = r x by simpa [A] using hv, h1] at this
  have hc : n < s.card := by omega
  have := calc (0:ℝ) = ∫ x in O, (A 1 x).det := by simp only [z, integral_zero]
    _ = ∑ i ∈ s, (∫ x in O, (A i x).det) * eval 1 (Lagrange.basis s id i) := by
      simp_rw [A, det_interp s hc _ 1]
      rw [integral_finsetSum]
      · simp [integral_mul_const]
      · intro i _
        exact ((hA.comp (.prodMk_right i)).mul continuous_const).continuousOn.integrableOn_of_subset_isCompact cB measurableSet_ball ball_subset_closedBall measure_ball_lt_top.ne
    _ = volume.real O := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hδ (hs hi)], ← Finset.mul_sum, ← eval_finsetSum, Lagrange.sum_basis (injOn_id _) (Finset.card_pos.1 (by omega))]
      simp
  exact (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne).ne this

theorem brouwer {n : ℕ} {F : Eu n → Eu n} (hF : ContinuousOn F (closedBall 0 1)) (h : ∀ x ∈ closedBall 0 1, F x ≠ 0) (h' : ∀ x, ‖x‖ = 1 → ‖F x‖ • x + F x ≠ 0) : False := by
  let m (x : Eu n) := max 1 ‖x‖
  let μ x := min 1 (m x - 1)
  let H x := (1 - μ x) • F ((m x)⁻¹ • x) + μ x • x
  have m0 x : 0 < m x := by positivity
  have mc : Continuous m := by fun_prop
  have μc : Continuous μ := by fun_prop
  have hH : Continuous H := by
    refine ((continuous_const.sub μc).smul (hF.comp_continuous ((mc.inv₀ fun x => (m0 x).ne').smul continuous_id) fun x => ?_)).add (μc.smul continuous_id)
    rw [mem_closedBall_zero_iff]
    change ‖(m x)⁻¹ • x‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (m0 x).le, inv_mul_le_one₀ (m0 x)]
    exact le_max_right ..
  have h0 x : H x ≠ 0 := by
    rcases le_total ‖x‖ 1 with hx | hx
    · simpa [H, μ, m, hx] using h x (by simpa)
    · intro e
      have hx0 : 0 < ‖x‖ := by positivity
      have a := min_le_left 1 (‖x‖ - 1)
      have b := le_min zero_le_one (sub_nonneg.2 hx)
      have e : (1 - μ x) • F (‖x‖⁻¹ • x) = -(μ x • x) := by simpa [H, m, hx] using eq_neg_of_add_eq_zero_left e
      simp only [μ, m, max_eq_right hx] at e
      have e' := congr(‖$e‖)
      rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 a), Real.norm_of_nonneg b] at e'
      refine h' (‖x‖⁻¹ • x) (by simp [norm_smul, hx0.ne']) ((smul_eq_zero_iff_right (r := 1 - min 1 (‖x‖ - 1)) fun h => ?_).1 ?_)
      · rw [h] at e'
        have : min 1 (‖x‖ - 1) = 1 := by linarith
        exact hx0.ne (by simpa [this] using e')
      · rw [smul_add, e, smul_smul, e', smul_smul, mul_inv_cancel_right₀ hx0.ne', add_neg_cancel]
  have hs {x : Eu n} (hx : 2 < ‖x‖) : H x = x := by
    have : μ x = 1 := min_eq_left (by linarith [le_max_right 1 ‖x‖])
    simp [H, this]
  obtain ⟨G, hG, hd, he, -⟩ := hH.exists_contDiff_approx_and_eqOn 1 hH.norm (by simpa using h0) (S := {x | 3 ≤ ‖x‖}) (U := {x | 2 < ‖x‖}) (isClosed_le continuous_const continuous_norm) ((isOpen_lt continuous_const continuous_norm).mem_nhdsSet.2 fun x hx => by simp at *; linarith) (contDiffOn_id.congr fun x hx => hs hx)
  have g0 x : G x ≠ 0 := fun h => by simpa [h] using hd x
  refine no_retraction (r := fun x => ‖G ((3:ℝ) • x)‖⁻¹ • G ((3:ℝ) • x)) ?_ (fun x => norm_smul_inv_norm (𝕜 := ℝ) (g0 _)) fun x hx => ?_
  · have : ContDiff ℝ 1 fun x => G ((3:ℝ) • x) := hG.comp (contDiff_const_smul _)
    exact ((this.norm ℝ fun x => g0 _).inv fun x => norm_ne_zero_iff.2 (g0 _)).smul this
  · have : ‖(3:ℝ) • x‖ = 3 := by simp [norm_smul, hx]
    simp [he this.ge, hs (x := (3:ℝ) • x) (by linarith), norm_smul, hx]

theorem retract_pair {Y : Type*} [TopologicalSpace Y] {n d : ℕ} (p : OpenPartialHomeomorph Y (Eu d)) {y : Y} (hy : y ∈ p.source)
    {s : Eu n → Y} {ρ : Y → Eu n} (hs : Continuous s) (hρ : Continuous ρ) (s0 : s 0 = y)
    (h1 : ∀ᶠ x in 𝓝 y, ρ x = 0 → x = y) (h2 : ∀ᶠ v in 𝓝 0, v ≠ 0 → ‖ρ (s v)‖ • v + ‖v‖ • ρ (s v) ≠ 0) : 𝓝 y ≤ map s (𝓝 0) := by
  intro N hN
  let G w := w ∈ p.target ∧ (ρ (p.symm w) = 0 → p.symm w = y)
  have g : ∀ᶠ w in 𝓝 (p y), ∀ᶠ u in 𝓝 w, G u := ((p.open_target.eventually_mem (p.map_source hy)).and ((p.tendsto_symm hy).eventually h1)).eventually_nhds
  have hs0 : Tendsto s (𝓝 0) (𝓝 y) := s0 ▸ hs.continuousAt
  obtain ⟨ε, ε0, hε⟩ := nhds_basis_closedBall.eventually_iff.1 (h2.and ((hs0.eventually (p.open_source.eventually_mem hy)).and ((((p.continuousAt hy).tendsto.comp hs0).eventually g).and hN)))
  have T v (hv : v ∈ closedBall 0 ε) : ContinuousAt (fun q : Eu d × Eu n => p (s q.2) + q.1) (0, v) :=
    (ContinuousAt.comp (f := fun q : Eu d × Eu n => s q.2) (p.continuousAt (hε hv).2.1) (hs.comp continuous_snd).continuousAt).add continuousAt_fst
  have t1 : ∀ᶠ a in 𝓝 0, ∀ v ∈ closedBall 0 ε, G (p (s v) + a) :=
    (isCompact_closedBall 0 ε).eventually_forall_of_forall_eventually fun v hv => (T v hv).eventually (p := G) (show ∀ᶠ _ in 𝓝 (_ + 0), _ by rw [add_zero]; exact (hε hv).2.2.1)
  have t2 : ∀ᶠ a in 𝓝 0, ∀ v ∈ sphere 0 ε, ‖ρ (p.symm (p (s v) + a))‖ • v + ‖v‖ • ρ (p.symm (p (s v) + a)) ≠ 0 := 
    (isCompact_sphere 0 ε).eventually_forall_of_forall_eventually fun v hv => by
      have hv' := sphere_subset_closedBall hv
      have := hρ.continuousAt.comp (f := fun q : Eu d × Eu n => p.symm (p (s q.2) + q.1)) (((p.continuousAt_symm (by simpa using p.map_source (hε hv').2.1)).comp (T v hv')))
      refine ((this.norm.smul continuousAt_snd).add (continuousAt_snd.norm.smul this)).eventually_ne ?_
      simpa [p.left_inv (hε hv').2.1] using ((hε hv').1 (ne_of_mem_sphere hv ε0.ne'))
  have t : Tendsto (fun x => p y - p x) (𝓝 y) (𝓝 0) := by simpa using (tendsto_const_nhds (x := p y)).sub (p.continuousAt hy)
  filter_upwards [p.open_source.eventually_mem hy, t.eventually t1, t.eventually t2] with x hx h1 h2
  by_contra hN
  have m {v : Eu n} (hv : v ∈ closedBall 0 1) : ε • v ∈ closedBall 0 ε := by simp_all [norm_smul, abs_of_pos ε0]
  refine brouwer (F := fun v => ρ (p.symm (p (s (ε • v)) + (p y - p x)))) (fun v hv => ?_) (fun v hv h => hN ?_) fun v hv h => h2 (ε • v) (by simp [norm_smul, hv, abs_of_pos ε0]) ?_
  · refine ContinuousAt.continuousWithinAt (hρ.continuousAt.comp ((p.continuousAt_symm (h1 _ (m hv)).1).comp (f := fun v => p (s (ε • v)) + (p y - p x)) ((ContinuousAt.comp (f := fun v => s (ε • v)) (p.continuousAt (hε (m hv)).2.1) (hs.comp (continuous_const_smul ε)).continuousAt).add continuousAt_const)))
  · have a := (h1 _ (m hv)).2 h
    have := p.right_inv (h1 _ (m hv)).1
    rw [a, eq_comm, add_sub_left_comm, add_eq_left, sub_eq_zero] at this
    exact p.injOn (hε (m hv)).2.1 hx this ▸ (hε (m hv)).2.2.2
  · rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ε0.le, smul_comm, ← smul_add, h, smul_zero]

theorem singular {A V : Type*} [TopologicalSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set A} {x : A}
    {s : V → A} {ρ : A → V} (hs : Continuous s) (hρ : Continuous ρ) (hS : ∀ v, s v ∈ S) (s0 : s 0 = x)
    (h1 : ∀ᶠ y in 𝓝[S] x, ρ y = 0 → y = x) (h2 : ∀ᶠ v in 𝓝 0, ∀ c ≥ (0:ℝ), ρ (s v) + c • v = 0 → v = 0)
    (h : EuclideanAtSubset S x) : 𝓝[S] x ≤ map s (𝓝 0) := by
  obtain ⟨hx, U, hU, hxU, d, V', hV, ⟨h⟩⟩ := h
  have : Nonempty ↥(S ∩ U) := ⟨⟨x, hx, hxU⟩⟩
  have i1 : IsOpenEmbedding (inclusion inter_subset_left : ↥(S ∩ U) → S) := .inclusion _ (by simpa using hU.preimage continuous_subtype_val)
  let p := (i1.toOpenPartialHomeomorph _).symm.trans ((hV.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding).toOpenPartialHomeomorph _)
  let L := toEuclidean (E := V)
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map] at *
  have t : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
  have := retract_pair p (y := ⟨x, hx⟩) (by simp [p, hx, hxU]) (s := fun v => ⟨s (L.symm v), hS _⟩) (ρ := fun y => L (ρ y)) (by fun_prop) (by fun_prop) (by simp [s0]) (h1.mono fun y hy h => Subtype.ext (hy (by simpa using h)))
    ((t.eventually h2).mono fun v hv h0 h => h0 <| by
      have := hv (‖L (ρ (s (L.symm v)))‖ / ‖v‖) (by positivity) (L.injective ?_)
      · simpa using this
      · have := congr(‖v‖⁻¹ • $h)
        simpa [smul_smul, norm_ne_zero_iff.2 h0, div_eq_inv_mul, add_comm] using this)
  exact fun N hN => this (t hN)

theorem rank_fac {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] {A : Matrix m n ℝ} (h : A.rank ≤ Fintype.card κ) :
    ∃ (U : Matrix m κ ℝ) (V : Matrix κ n ℝ), A = U * V := by
  classical
  let W := Submodule.span ℝ (range A.col)
  let b := Module.finBasis ℝ W
  obtain ⟨e⟩ : Nonempty (Fin (Module.finrank ℝ W) ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa [W, ← A.rank_eq_finrank_span_cols])
  have (j : n) : ∃ c, W.subtype (b.equivFun.symm (LinearMap.funLeft ℝ ℝ e c)) = A.col j := by
    obtain ⟨c, hc⟩ := LinearMap.funLeft_surjective_of_injective ℝ ℝ e e.injective (b.equivFun ⟨_, Submodule.subset_span ⟨j, rfl⟩⟩)
    exact ⟨c, by simp [hc]⟩
  choose c hc using this
  exact ⟨(W.subtype ∘ₗ b.equivFun.symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ e).toMatrix', (of c)ᵀ, by
    ext i j
    have := congr($(LinearMap.toMatrix'_mulVec (W.subtype ∘ₗ b.equivFun.symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ e) (c j)) i)
    exact (this.trans congr($(hc j) i)).symm⟩

/-- section of `w ↦ ∑ w_j²` with values in the complex multiples of real vectors -/
noncomputable def sec (ν : ℂ) : Fin 2 → ℂ := ![‖ν‖ + ν, I * (‖ν‖ - ν)]

end
end GS
