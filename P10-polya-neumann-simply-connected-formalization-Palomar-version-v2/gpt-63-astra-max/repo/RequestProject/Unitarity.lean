module

public import RequestProject.Transport

/-! # Variation, conservation and uniqueness of the transport

At equal energies the mixed product is constant. This gives isometries; the complementary
projection, continuous in norm and initially zero, must vanish identically.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open Set Filter MeasureTheory
open scoped Real Topology
local notation "L" => (2 * π)
local notation "J" => Icc (0:ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)

variable {γ : ℝ → ℂ} {K : NNReal} {E e t : ℝ} {W V : ℝ → Op}

lemma variation (hW : IsTransport γ E W) (hV : IsTransport γ e V) (ht : t ∈ J) :
    star (V t) * W t - 1 = (√E - √e) • ∫ s in (0:ℝ)..t, star (V s) * B (deriv γ s) * W s := by
  rw [← intervalIntegral.integral_smul]
  suffices h : ∀ᵐ s, s ∈ J → HasDerivAt (fun s => star (V s) * W s)
      ((√E - √e) • (star (V s) * B (deriv γ s) * W s)) s by
    rw [(hV.lip.star.mul hW.lip).ftc_ae h start_mem ht,hW.zero,hV.zero,star_one,one_mul]
  filter_upwards [hV.ae,hW.ae] with s hv hw hs
  convert! (hv hs).star.mul (hw hs) using 1
  rw [star_mul,transportCoeff_star]
  simp only [transportCoeff, sub_smul,smul_mul_assoc,mul_smul_comm,mul_neg,neg_mul,mul_assoc]
  abel

lemma conserved (hW : IsTransport γ E W) (hV : IsTransport γ E V) (ht : t ∈ J) :
    star (V t) * W t = 1 := sub_eq_zero.mp (by rw [variation hW hV ht,sub_self,zero_smul])

lemma transport_mem_unitary (hW : IsTransport γ E W) (ht : t ∈ J) : W t ∈ unitary Op := by
  refine Unitary.mem_iff.mpr ⟨conserved hW hW ht,?_⟩
  let p s := ‖1 - W s * star (W s)‖
  have hp s (hs : s ∈ J) : p s ≤ p s * p s := by
    have hi : IsIdempotentElem (W s * star (W s)) := by
      rw [IsIdempotentElem,mul_assoc,← mul_assoc (star _),conserved hW hW hs,one_mul]
    exact (congrArg norm hi.one_sub.eq.symm).trans_le (norm_mul_le _ _)
  by_contra h
  have hpos : 0 < p t := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hc : ContinuousOn p J := (continuousOn_const.sub (hW.lip.mul hW.lip.star).cont).norm
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
    (show 1/2 ∈ Icc (p 0) (p t) from ⟨by simp [p,hW.zero],by nlinarith [hp t ht]⟩)
  nlinarith [hp x (Icc_subset_Icc_right ht.2 hx)]

lemma delta_transport (hW : IsTransport γ E W) (hV : IsTransport γ e V) (ht : t ∈ J) :
    W t - V t = (√E - √e) • (V t * ∫ s in (0:ℝ)..t, star (V s) * B (deriv γ s) * W s) := by
  rw [← mul_smul_comm,← variation hW hV ht,mul_sub,← mul_assoc,
    (transport_mem_unitary hV ht).2,one_mul,mul_one]

lemma sandwich_norm (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (hV : IsTransport γ e V)
    (ht : t ∈ J) : ‖star (V t) * B (deriv γ t) * W t‖ ≤ ‖B‖ * K := by
  rw [CStarRing.norm_mul_coe_unitary _ (⟨_,transport_mem_unitary hW ht⟩ : unitary Op),
    CStarRing.norm_coe_unitary_mul (⟨_,Unitary.star_mem (transport_mem_unitary hV ht)⟩ : unitary Op)]
  exact B.le_opNorm_of_le (norm_deriv_le_of_lipschitz hK)

lemma tendsto_transport_energy (hK : LipschitzWith K γ) {Ws : ℝ → ℝ → Op}
    (hWs : ∀ E, IsTransport γ E (Ws E)) (E : ℝ) (ht : t ∈ J) :
    Tendsto (fun e => Ws e t) (𝓝 E) (𝓝 (Ws E t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun e => ‖√e - √E‖ * (‖B‖ * K * |t - 0|))
  · intro e
    rw [delta_transport (hWs e) (hWs E) ht,norm_smul,
      CStarRing.norm_coe_unitary_mul (⟨_,transport_mem_unitary (hWs E) ht⟩ : unitary Op)]
    gcongr
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => sandwich_norm hK
      (hWs e) (hWs E) (uIcc_subset_Icc start_mem ht (uIoc_subset_uIcc hs))
  · simpa using ((Real.continuous_sqrt.tendsto E).sub_const (√E)).norm.mul_const (‖B‖ * K * |t-0|)

end PolyaNeumann
