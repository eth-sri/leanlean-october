module

public import OAI.NumberTheory.DirichletL.Reflection.KernelBaseline

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss

open scoped Classical

noncomputable section

abbrev RawTailIndex := ℕ×NonzeroDualIdeal×NonzeroDualIdeal

section
variable (q : ℝ) (x : RawTailIndex)

def rawTailWeight  :=
  (q^6)⁻¹ ^x.1*((Ideal.absNorm x.2.1.val:ℝ)^2)⁻¹*((Ideal.absNorm x.2.2.val:ℝ)^6)⁻¹

lemma rawTailWeight_nonneg : 0≤rawTailWeight q x := by
  unfold rawTailWeight
  positivity

end

theorem raw_kernel_tail (a b q) (ha : 0<a) (hq : 1<q) (A : ℕ) :
    ∃ (S : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧
    ∀ (V : SchwartzMap ℝ ℂ), Function.support V ⊆Set.Icc a b →
    ∀ (scale ρ B T : ℝ), 0<scale → 0<ρ → 0≤B → 0<T →
    ∀ (β : ℕ→Ideal Eis→Ideal Eis→ℂ),
      (∀ m, ∀ I J : NonzeroDualIdeal, ‖β m I.val J.val‖≤B) →
    ∀ cut : RawTailIndex→Prop,
      (∀ x, cut x → T≤scale*(ρ*q^x.1)^3* Ideal.absNorm x.2.1.val * Ideal.absNorm x.2.2.val ^3) →
    Summable (fun x => ‖if cut x then rawDualKernelTerm V scale ρ q β x else 0‖) ∧
      ‖∑' x, if cut x then rawDualKernelTerm V scale ρ q β x else 0‖≤
        C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V*B*T^(-(A:ℝ))*(scale^2*ρ^6)⁻¹ := by
  obtain ⟨S,C,hC,hkernel⟩ := CubicReflectionKernel.paperKernel_euler_source_power_decay a b ha (A+2) 0
  let D : ℝ := ∑' x,rawTailWeight q x +1
  have hsum := show Summable (rawTailWeight q) by
      have hh := (summable_geometric_of_lt_one (by positivity) ((inv_lt_one₀ (by positivity)).mpr (show 1<q^6 from one_lt_pow₀ hq (by norm_num)))).mul_of_nonneg ((nonzeroDualIdeal_inv_pow_summable 2 (by norm_num)).mul_of_nonneg (nonzeroDualIdeal_inv_pow_summable 6 (by norm_num)) (fun I => by positivity) (fun J => by positivity))
        (fun m => by positivity) (fun IJ => by positivity)
      exact hh.congr (fun x => by simp only [rawTailWeight]; ring)
  have hD : 0<D := by
    have h : 0≤∑' x,rawTailWeight q x := tsum_nonneg (rawTailWeight_nonneg q)
    positivity
  refine ⟨S,C*D,mul_pos hC hD,?_⟩
  intro V hV scale ρ B T hs hρ hB hT β hβ cut hcut
  let M : ℝ := C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V*B*T^(-(A:ℝ))*(scale^2*ρ^6)⁻¹
  have hM : 0≤M := by positivity
  have hmajor : ∀ x : RawTailIndex,
      ‖if cut x then rawDualKernelTerm V scale ρ q β x else 0‖≤M*rawTailWeight q x := by
    intro x
    by_cases hx : cut x
    · rw [ite_eq_left hx,rawDualKernelTerm,norm_mul]
      let arg := scale*(ρ*q^x.1)^3* Ideal.absNorm x.2.1.val * Ideal.absNorm x.2.2.val ^3
      have hk := (hkernel V hV arg (lt_of_lt_of_le hT (hcut x hx))).2
      simp only [LocalLogFourier.eulerDeriv,iteratedDeriv_zero,Real.exp_zero,mul_one] at hk
      apply (mul_le_mul (hβ x.1 x.2.1 x.2.2) (hk.trans (mul_le_mul_of_nonneg_left (show arg^(-((A+2:ℕ):ℝ))≤T^(-(A:ℝ))*(arg^2)⁻¹ by
          have hTx := (hcut x hx)
          have hx : 0<arg := lt_of_lt_of_le hT hTx
          rw [show -((A+2:ℕ):ℝ)=-A+ -2 by push_cast; ring,Real.rpow_add hx, show arg^(-2:ℝ)=(arg^2)⁻¹ by simp]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hT hTx (neg_nonpos.mpr (Nat.cast_nonneg A))) (by positivity)) (by positivity))) (norm_nonneg _) hB).trans_eq
      rw [rawDualKernel_inverse_square]
      unfold rawTailWeight
      ring
    · rw [ite_eq_right hx,norm_zero]
      exact mul_nonneg hM (rawTailWeight_nonneg q x)
  have hn := (hsum.mul_left M).of_nonneg_of_le (fun x => norm_nonneg _) hmajor
  refine ⟨hn,?_⟩
  calc
    _ ≤ _ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' x, M*rawTailWeight q x := hn.tsum_le_tsum hmajor (hsum.mul_left M)
    _ = M* ∑' x,rawTailWeight q x := tsum_mul_left
    _ ≤ M*D := mul_le_mul_of_nonneg_left (by linarith) hM
    _ = _ := by ring
