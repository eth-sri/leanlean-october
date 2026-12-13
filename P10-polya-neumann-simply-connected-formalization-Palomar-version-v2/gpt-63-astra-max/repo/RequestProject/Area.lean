module

public import RequestProject.Unitarity

/-! # Energy derivative of the monodromy

In `variation` one may take the limit in the integral by dominated convergence.
An integration by parts at *equal* energies then expresses this integral in terms of the
commutator of `B` on position and velocity. Only this commutator contributes, since the
curve closes up. The derivative is thus a continuous superposition of rank-two operators.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real Interval
local notation "L" => (2 * π)
local notation "J" => Icc (0:ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)

lemma period_sub : Ι (0:ℝ) L ⊆ J := by
  rw [uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Icc_self

lemma integral_cont {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → ℝ → A} (hi : ∀ e, IntervalIntegrable (f e) volume 0 L)
    {C : ℝ} (hb : ∀ e, ∀ t ∈ J, ‖f e t‖ ≤ C) (hc : ∀ t ∈ J, Continuous fun e => f e t) :
    Continuous (fun e => ∫ t in (0:ℝ)..L, f e t) := by
  exact continuous_iff_continuousAt.mpr fun e =>
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := f) (fun _ => C)
      (Eventually.of_forall fun y => (intervalIntegrable_iff.mp (hi y)).aestronglyMeasurable)
      (Eventually.of_forall fun y => Eventually.of_forall fun t ht => hb y t (period_sub ht))
      intervalIntegrable_const (Eventually.of_forall fun t ht => (hc t (period_sub ht)).tendsto e)

def areaDensity (γ : ℝ → ℂ) (t : ℝ) : ℝ := (conj (γ t - γ 0) * deriv γ t).im

def weight (γ : ℝ → ℂ) (t : ℝ) := Complex.I / 4 * areaDensity γ t

def curvature (γ : ℝ → ℂ) (W : ℝ → Op) (t : ℝ) := weight γ t • (star (W t) * diagN * W t)

variable {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W V : ℝ → Op}

lemma weight_bound (hK : LipschitzWith K γ) {t} (ht : t ∈ J) :
    ‖weight γ t‖ ≤ ‖Complex.I / 4‖ * (K * L * K) := by
  rw [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) (norm_nonneg _)
  rw [norm_mul,Complex.norm_conj,← dist_eq_norm]
  exact mul_le_mul ((hK.dist_le_mul _ _).trans (by simp [abs_of_nonneg ht.1]; gcongr; exact ht.2))
    (norm_deriv_le_of_lipschitz hK) (norm_nonneg _) (by positivity)

lemma weight_int (hK : LipschitzWith K γ) : IntervalIntegrable (weight γ) volume 0 L := by
  have hm : AEStronglyMeasurable (weight γ) volume := by
    unfold weight areaDensity
    exact (show Measurable fun t => Complex.I / 4 *
      ((conj (γ t - γ 0) * deriv γ t).im : ℂ) by have := hK.continuous.measurable; fun_prop).aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := ‖Complex.I / 4‖ * (K * L * K))) hm.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht using weight_bound hK (period_sub ht)

lemma int_curvature (hK : LipschitzWith K γ) (hW : IsTransport γ E W) :
    IntervalIntegrable (curvature γ W) volume 0 L :=
  (weight_int hK).smul_continuousOn (by
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact (hW.lip.cont.star.mul continuousOn_const).mul hW.lip.cont)

private def mix (γ : ℝ → ℂ) (V W : ℝ → Op) (t : ℝ) := star (V t) * B (deriv γ t) * W t

private lemma int_mix (hK : LipschitzWith K γ) (hv : Lip V) (hw : Lip W) :
    IntervalIntegrable (mix γ V W) volume 0 L := by
  have hi := intervalIntegrable_of_bounded
    (B.continuous.comp_aestronglyMeasurable (measurable_deriv γ).aestronglyMeasurable)
    (fun t => B.le_opNorm_of_le (norm_deriv_le_of_lipschitz hK (x₀ := t))) 0 L
  exact (hi.continuousOn_mul (g := fun s => star (V s)) (by rw [uIcc_of_le Real.two_pi_pos.le]; exact hv.cont.star)).mul_continuousOn
    (by rw [uIcc_of_le Real.two_pi_pos.le]; exact hw.cont : ContinuousOn W (uIcc 0 L))

private lemma comm (a b : ℂ) : B b * B a - B a * B b =
    (2 * (Complex.I / 4 * ((conj b * a).im : ℂ))) • diagN := by
  rw [Complex.im_eq_sub_conj,← shift_commutator]
  simp only [B,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,
    map_mul,Complex.conj_conj,add_mul,mul_add,smul_add,smul_sub,smul_mul_assoc,mul_smul_comm,smul_smul]
  match_scalars <;> field_simp <;> ring_nf <;> simp [Complex.I_sq]

private lemma integral_mix (hK : LipschitzWith K γ) (hclosed : γ L = γ 0) (hW : IsTransport γ E W) :
    (∫ t in (0:ℝ)..L, mix γ W W t) = -(2 * √E) • ∫ t in (0:ℝ)..L, curvature γ W t := by
  let G t := B (γ t - γ 0)
  have hg : Lip G := ⟨_, (B.lipschitzWith.comp (hK.sub (LipschitzWith.const (γ 0)))).lipschitzOnWith⟩
  have h : ∀ᵐ t, t ∈ J → HasDerivAt (fun s => star (W s) * G s * W s)
      (mix γ W W t + (2 * √E) • curvature γ W t) t := by
    filter_upwards [hK.ae_differentiableAt, hW.ae] with t ht hd h
    have hG : HasDerivAt G (B (deriv γ t)) t :=
      B.hasFDerivAt.comp_hasDerivAt t (ht.hasDerivAt.sub_const _)
    convert! (((hd h).star.mul hG).mul (hd h)) using 1
    have hcomm : G t * B (deriv γ t) - B (deriv γ t) * G t = (2 * weight γ t) • diagN := comm _ _
    have hc : (2 * √E) • curvature γ W t =
        √E • (star (W t) * (G t * B (deriv γ t) - B (deriv γ t) * G t) * W t) := by
      rw [hcomm,curvature,mul_smul_comm,smul_mul_assoc]
      simp only [real_smul_eq_coe_smul_clm,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_smul]; ring_nf
    rw [hc,star_mul,transportCoeff_star]
    simp only [mix,Pi.mul_apply,transportCoeff,add_mul,mul_sub,sub_mul,smul_sub,mul_neg,neg_mul,
      smul_mul_assoc,mul_smul_comm,mul_assoc]
    abel
  have hd := ((hW.lip.star.mul hg).mul hW.lip).ftc_ae h start_mem stop_mem
  rw [intervalIntegral.integral_add (int_mix hK hW.lip hW.lip) (g := fun t => (2 * √E) • curvature γ W t)
      ((int_curvature hK hW).smul (2 * √E)),
    intervalIntegral.integral_smul] at hd
  simp only [G,hclosed,sub_self,map_zero,mul_zero,zero_mul] at hd
  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hd



variable {Ws : ℝ → ℝ → Op}

lemma continuous_curvature (hK : LipschitzWith K γ) (hw : ∀ E, IsTransport γ E (Ws E)) :
    Continuous (fun e => ∫ t in (0:ℝ)..L, curvature γ (Ws e) t) := by
  refine integral_cont (fun e => int_curvature hK (hw e))
    (C := ‖Complex.I / 4‖ * (K * L * K) * ‖diagN‖) ?_ ?_
  · intro e t ht
    have hu := transport_mem_unitary (hw e) ht
    rw [curvature,norm_smul,CStarRing.norm_mul_coe_unitary _ (⟨_,hu⟩ : unitary Op),
      CStarRing.norm_coe_unitary_mul (⟨_,Unitary.star_mem hu⟩ : unitary Op)]
    exact mul_le_mul_of_nonneg_right (weight_bound hK ht) (norm_nonneg _)
  · intro t ht
    have h : Continuous (fun e => Ws e t) := continuous_iff_continuousAt.mpr fun e =>
      tendsto_transport_energy hK hw e ht
    unfold curvature; fun_prop

/-- Lemma 4.7: differentiating `U = W(L)*` in operator norm. -/
theorem hasDerivAt_monodromy_energy (hK : LipschitzWith K γ) (hclosed : γ L = γ 0)
    (hw : ∀ E, IsTransport γ E (Ws E)) (hE : 0 < E) :
    HasDerivAt (fun e => monodromy (Ws e))
      ((∫ t in (0:ℝ)..L, curvature γ (Ws E) t) * monodromy (Ws E)) E := by
  let I e := ∫ t in (0:ℝ)..L, mix γ (Ws e) (Ws E) t
  have hi : Continuous I := integral_cont (f := fun e => mix γ (Ws e) (Ws E))
    (fun e => int_mix hK (hw e).lip (hw E).lip) (fun e _ ht => sandwich_norm hK (hw E) (hw e) ht)
    (fun _ ht => ((continuous_iff_continuousAt.mpr (fun e => tendsto_transport_energy hK hw e ht)
      ).star.mul continuous_const).mul continuous_const)
  have hs := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sqrt hE.ne')
  have hh := hs.neg.smul ((hi.continuousAt.tendsto (x := E)).mul_const (monodromy (Ws E))
    |>.mono_left nhdsWithin_le_nhds)
  have he : I E = -(2 * √E) • ∫ t in (0:ℝ)..L, curvature γ (Ws E) t :=
    integral_mix hK hclosed (hw E)
  rw [he,smul_mul_assoc,smul_smul,neg_mul_neg,one_div,inv_mul_cancel₀ (by positivity),one_smul] at hh
  rw [hasDerivAt_iff_tendsto_slope]
  refine hh.congr fun e => ?_
  have hm : (√E - √e) • I e = monodromy (Ws e) * Ws E L - 1 :=
    (variation (hw E) (hw e) stop_mem).symm
  rw [slope_def_module,slope_def_module,smul_eq_mul,← mul_neg,neg_sub,← smul_smul,
    ← smul_mul_assoc,hm,sub_mul,mul_assoc,show Ws E L * monodromy (Ws E) = 1 from
      (transport_mem_unitary (hw E) stop_mem).2,mul_one,one_mul]

end PolyaNeumann
