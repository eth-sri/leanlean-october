module

public import RequestProject.CutPhase

/-!
# Diagonal sums along the transport path

For a fixed unitary `A`, integrate the diagonal entries of `A* U'`.
The derivative is itself an integral of conjugates of a rank-two
operator. Parseval computes the boundary trace and Bessel bounds all
partial sums, so dominated convergence applies to both integrals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped Real ComplexConjugate InnerProductSpace Interval
namespace PolyaNeumann
local notation "L" => (2 * π)
local notation "Op" => (Ell2 →L[ℂ] Ell2)

variable {ι : Type} {X Y A : Op} {γ : ℝ → ℂ} {K : NNReal}

private def Tr (f : ι → ℂ) (z : ℂ) (B : ℝ) :=
  HasSum f z ∧ ∀ s : Finset ι, ‖∑ i ∈ s, f i‖ ≤ B

private lemma Tr.norm {f : ι → ℂ} {z B} (h : Tr f z B) : ‖z‖ ≤ B :=
  le_of_tendsto h.1.norm (Eventually.of_forall h.2)

private lemma Tr.scale {f : ι → ℂ} {z B C} (h : Tr f z B) 
    {w : ℂ} (hw : ‖w‖ ≤ C) : Tr (fun i => w * f i) (w * z) (C*B) := by
  refine ⟨h.1.mul_left _,fun s => ?_⟩
  rw [← Finset.mul_sum,norm_mul]
  exact mul_le_mul hw (h.2 _) (norm_nonneg _) ((norm_nonneg _).trans hw)

private lemma tr_integral [Countable ι] {a b B : ℝ} {f : ι → ℝ → ℂ} {g : ℝ → ℂ}
    (hi : ∀ i, IntervalIntegrable (f i) volume a b)
    (h : ∀ x ∈ Ι a b, Tr (fun i => f i x) (g x) B) :
    Tr (fun i => ∫ x in a..b, f i x) (∫ x in a..b, g x) (B * |b-a|) := by
  have hs (s : Finset ι) : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
    by simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s (fun i _ => hi i)
  have he (s : Finset ι) := intervalIntegral.integral_finsetSum (s := s) (fun i _ => hi i)
  constructor
  · have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter (Finset ι))) (f := g) (μ := volume) (a := a) (b := b)
      (fun _ => B) (Eventually.of_forall fun s => (intervalIntegrable_iff.mp (hs s)).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun x hx => (h x hx).2 s)
      intervalIntegrable_const (Eventually.of_forall fun x hx => (h x hx).1)
    simp_rw [he] at ht
    exact ht
  intro s
  rw [← he]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => (h x hx).2 s)

private lemma norm_vec (h : X ∈ unitary Op) (n) : ‖star X (basisVec n)‖ = 1 := by
  refine (Unitary.norm_map ⟨_,Unitary.star_mem h⟩ _).trans ?_
  rw [basisVec,lp.norm_single (by norm_num)]; simp

private def trD (X Y : Op) : ℂ :=
  2 * ⟪star Y (basisVec 0),star X (basisVec 0)⟫_ℂ - ⟪star Y (basisVec 1),star X (basisVec 1)⟫_ℂ

private lemma tr_self (h : X ∈ unitary Op) : trD X X = 1 := by
  norm_num [trD,inner_self_eq_norm_sq_to_K,norm_vec h]

private lemma tr_diag (b : HilbertBasis ι ℂ Ell2) (hX : X ∈ unitary Op) (hY : Y ∈ unitary Op) :
    Tr (fun i => ⟪X (b i),diagN (Y (b i))⟫_ℂ) (trD X Y) 3 := by
  let f n i := ⟪star Y (basisVec n),b i⟫_ℂ * ⟪b i,star X (basisVec n)⟫_ℂ
  have e i : ⟪X (b i),diagN (Y (b i))⟫_ℂ = 2 * f 0 i - f 1 i := by
    simp only [f,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right,diagN,ContinuousLinearMap.sub_apply,smul_apply,
      ContinuousLinearMap.comp_apply,innerSL_apply_apply,ContinuousLinearMap.toSpanSingleton_apply,
      inner_sub_right,inner_smul_right,basisVec]
  simp_rw [e]
  refine ⟨((b.hasSum_inner_mul_inner _ _).mul_left _).sub (b.hasSum_inner_mul_inner _ _), ?_⟩
  intro s
  have hb n : ‖∑ i ∈ s, f n i‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    have h (Z) (hz : Z ∈ unitary Op) : ∑ i ∈ s, ‖⟪b i,star Z (basisVec n)⟫_ℂ‖^2 ≤ 1 := by
      simpa [norm_vec hz] using b.orthonormal.sum_inner_products_le (s := s) (star Z (basisVec n))
    have ht := add_le_add (h X hX) (h Y hY)
    rw [← Finset.sum_add_distrib] at ht
    refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 2)
    rw [Finset.mul_sum]
    refine le_trans ?_ (ht.trans (by norm_num))
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul,norm_inner_symm]
    nlinarith [sq_nonneg (‖⟪b i,star X (basisVec n)⟫_ℂ‖ - ‖⟪b i,star Y (basisVec n)⟫_ℂ‖)]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]; linarith [hb 0,hb 1]

variable [Countable ι]

private lemma tr_map {a b C : ℝ} (P : ι → Op →L[ℂ] ℂ) {f : ℝ → Op} {g : ℝ → ℂ}
    (hi : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ Ι a b, Tr (fun i => P i (f t)) (g t) C) :
    Tr (fun i => P i (∫ t in a..b, f t)) (∫ t in a..b, g t) (C * |b-a|) := by
  have hP i : IntervalIntegrable (fun t => P i (f t)) volume a b :=
    intervalIntegrable_iff.mpr ((P i).integrable_comp (intervalIntegrable_iff.mp hi))
  simpa only [fun i => (P i).intervalIntegral_comp_comm hi] using tr_integral hP h

/-- At the instant when `A = U`, the trace derivative sees only the
signed area. We work with the same `A` and basis for the entire path. -/
theorem trace_path (hK : LipschitzWith K γ) (hclosed : γ L = γ 0) (hA : A ∈ unitary Op)
    (b : HilbertBasis ι ℂ Ell2) : ∃ F : ℝ → ℂ,
      (∀ E ≥ 0, HasSum (fun i => ⟪A (b i), (monodromyAt γ E - 1) (b i)⟫_ℂ) (F E)) ∧
      ∀ E, A = monodromyAt γ E → HasDerivAt F
        (Complex.I / 4 * ↑(∫ θ in (0:ℝ)..L, areaDensity γ θ)) E := by
  choose W hW using fun E => transport_exists_of_lipschitz γ hK E
  let U := monodromyAt γ
  let X E t := W E t * A
  let Y E t := W E t * U E
  let g E t := weight γ t * trD (X E t) (Y E t)
  let C := ‖Complex.I / 4‖ * (K*L*K) * 3
  let P i (V : Op) := (innerSL ℂ (A (b i))).comp (ContinuousLinearMap.apply ℂ Ell2 (V (b i)))
  have hw E t (ht : t ∈ Icc 0 L) := transport_mem_unitary (hW E) ht
  have htr E t (ht : t ∈ Icc 0 L) :
      Tr (fun i => P i (U E) (curvature γ (W E) t)) (g E t) C := by
    have ht' := hw E t ht
    convert (tr_diag b (mul_mem ht' hA) (mul_mem ht' (monodromyAt_mem_unitary hK E))).scale
      (w := weight γ t) (weight_bound hK ht) using 1
    funext i
    simp only [P,X,Y,U,curvature,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      innerSL_apply_apply,smul_apply,inner_smul_right,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  let G E := ∫ t in (0:ℝ)..L, g E t
  have hc : Continuous G := by
    refine integral_cont (f := g) ?_ (fun E t ht => (htr E t ht).norm) ?_
    · intro E
      refine (weight_int hK).mul_continuousOn ?_
      rw [uIcc_of_le Real.two_pi_pos.le]
      have := (hW E).lip.cont
      unfold trD X Y; fun_prop
    · intro t ht
      have hw' : Continuous (fun x => W x t) := continuous_iff_continuousAt.mpr fun x =>
        tendsto_transport_energy hK hW x ht
      have hu : Continuous U := continuous_monodromyAt hK
      unfold g trD X Y; fun_prop
  refine ⟨fun e => ∫ t in (0:ℝ)..e, G t,fun e he => ?_,fun E he => ?_⟩
  · rw [monodromy_integral hK hclosed hW he]
    exact (tr_map (fun i => P i 1) (g := G)
      ((continuous_velocity hK hW).intervalIntegrable 0 e) (fun y _ =>
        tr_map (fun i => P i (U y)) (g := g y) (int_curvature hK (hW y))
          (fun t ht => htr y t (period_sub ht)))).1
  convert (hc.integral_hasStrictDerivAt 0 E).hasDerivAt using 1
  unfold G; rw [← intervalIntegral.integral_ofReal,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le Real.two_pi_pos.le] at ht
  unfold g X Y
  rw [he,tr_self (mul_mem (hw E t ht) (monodromyAt_mem_unitary hK E)),mul_one]
  rfl

end PolyaNeumann
