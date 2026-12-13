module

public import OAI.NumberTheory.DirichletL.Moments.FirstPoisson
public import OAI.NumberTheory.DirichletL.Moments.Extraction

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentActive
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge CanonicalRowCompletion
open CenteredMomentCanonical

def netExponent (c d : ℕ) : ℕ := (c + 5 * d) % 6

theorem local_pair_reduction (P : EisIdeal) [P.IsMaximal]
    (hg : goodLambda ∉ P) (hchar : ringChar (Eis ⧸ P) ≠ 2)
    (c d : ℕ) (x : Eis ⧸ P) :
    (actualSextic P hg ^ c) x * star ((actualSextic P hg ^ d) x) =
      (actualSextic P hg ^ netExponent c d) x := by
  have h6 : actualSextic P hg ^ 6 = 1 := by
    rw [← actualSextic_order_six P hg hchar]
    exact pow_orderOf_eq_one _
  have h5 : actualSextic P hg ^ 5 = (actualSextic P hg)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [← pow_succ] using h6
  rw [MulChar.star_apply', ← MulChar.mul_apply]
  congr 1
  unfold netExponent
  rw [← actualSextic_order_six P hg hchar, pow_mod_orderOf,
    pow_add, pow_mul, h5, inv_pow]

section
variable {ι : Type*} (B : Finset ι) (c d : ι → ℕ)

def activeSupport : Finset ι :=
  B.filter fun i => netExponent (c i) (d i) ≠ 0

def principalSupport : Finset ι :=
  B.filter fun i => netExponent (c i) (d i) = 0

theorem netExponent_ne_zero
    (i : activeSupport B c d) : netExponent (c i.val) (d i.val) ≠ 0 :=
  Finset.mem_filter.mp i.property |>.2

end

theorem netExponent_lt_six (c d : ℕ) : netExponent c d < 6 := Nat.mod_lt _ <| by decide

theorem principal_product_eq_mask {ι : Type*}
    (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal] (B : Finset ι) (z : Eis) :
    (∏ i ∈ B, (1 : MulChar (Eis ⧸ P i) ℂ) (Ideal.Quotient.mk (P i) z)) =
      rowCoprimeMask P B z := by
  by_cases h : ∃ i ∈ B, z ∈ P i
  · rw [rowCoprimeMask, ite_eq_left h]
    obtain ⟨i, hi, hz⟩ := h
    apply Finset.prod_eq_zero hi
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, MulChar.map_zero]
  · rw [rowCoprimeMask, ite_eq_right h]
    apply Finset.prod_eq_one
    intro i hi
    apply MulChar.one_apply
    let := Ideal.Quotient.field <| P i
    apply isUnit_iff_ne_zero.mpr
    exact fun hz => h ⟨i, hi, Ideal.Quotient.eq_zero_iff_mem.mp hz⟩

variable {ι : Type*}

variable (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal] (hg : ∀ i, goodLambda ∉ P i)
  (hchar : ∀ i, ringChar (Eis ⧸ P i) ≠ 2) (hinj : Function.Injective P) (B : Finset ι)
  (c d : ι → ℕ)

include hchar in
theorem common_ideal_pair_active
    (hc : ∀ i ∈ B, c i ≠ 0) (hd : ∀ i ∈ B, d i ≠ 0) (z : Eis) :
    idealRowHom z (∏ i ∈ B, P i ^ c i) *
      star (idealRowHom z <| ∏ i ∈ B, P i ^ d i) =
      rowCoprimeMask P (principalSupport B c d) z *
        finiteSexticRow (fun i : activeSupport B c d => P i.val)
          (fun i => hg i.val) (fun i => netExponent (c i.val) <| d i.val) z := by
  let f := fun i => (actualSextic (P i) (hg i) ^ netExponent (c i) (d i))
    <| Ideal.Quotient.mk (P i) z
  have hlocal : idealRowHom z (∏ i ∈ B, P i ^ c i) *
      star (idealRowHom z <| ∏ i ∈ B, P i ^ d i) = ∏ i ∈ B, f i := by
    simp only [map_prod, map_pow, star_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [idealRowHom_prime z (P i) <| hg i,
      ← MulChar.pow_apply' _ <| hc i hi, ← MulChar.pow_apply' _ <| hd i hi]
    exact local_pair_reduction (P i) (hg i) (hchar i) (c i) (d i) _
  have hzero : (∏ i ∈ B.filter fun i => netExponent (c i) (d i) = 0, f i) =
      rowCoprimeMask P (principalSupport B c d) z := by
    rw [← principal_product_eq_mask]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [f, Finset.mem_filter.mp hi |>.2, pow_zero]
  rw [hlocal, ← Finset.prod_filter_mul_prod_filter_not B
    (fun i => netExponent (c i) (d i) = 0) f, hzero]
  congr 1
  exact Finset.prod_coe_sort (s := activeSupport B c d) (f := f) |>.symm

include hinj in
theorem activePrimes_pairwise_coprime :
    Pairwise <| Function.onFun IsCoprime fun i : activeSupport B c d => P i.val := by
  intro i j hij
  apply Ideal.isCoprime_of_isMaximal
  exact fun he => hij <| Subtype.ext <| hinj he

end OAI.SevenEighths.CenteredMomentActive

namespace OAI.SevenEighths.CenteredMomentPrimitive
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ConcreteTraceCRT
open CenteredMomentCorrelation CenteredMomentCommonSupport

section
variable {ι : Type*} [Fintype ι] (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal]
  (hcop : Pairwise <| Function.onFun IsCoprime P) (hg : ∀ i, goodLambda ∉ P i) (j : ι → ℕ)

def primitiveCharacter :
    MulChar (Residue <| finitePrimeModulus P) ℂ :=
  crtCharacter (Ideal.quotEquivOfEq (span_finitePrimeModulus P) |>.trans
    <| IdealGaussCRT.quotientProdEquivPi P hcop) fun i => actualSextic (P i) (hg i) ^ j i

theorem primitiveCharacter_apply (x : Residue <| finitePrimeModulus P) :
    primitiveCharacter P hcop hg j x =
      principalSexticRow P hcop hg j (finitePrimeModulus P) (span_finitePrimeModulus P) x := rfl

@[simp] theorem primitiveCharacter_mk (x : Eis) :
    primitiveCharacter P hcop hg j (Ideal.Quotient.mk _ x) =
      finiteSexticRow P hg j x := rfl

end

lemma sqrt_absNorm (r : Eis) :
    Real.sqrt 𝒩 ⟮r⟯ = ‖eisEmbedding r‖ := by
  rw [← eisEmbedding_norm_sq_eq_absNorm_span, Real.sqrt_sq <| norm_nonneg _]

end OAI.SevenEighths.CenteredMomentPrimitive

namespace OAI.SevenEighths.CenteredMomentSmooth
open scoped Classical SchwartzMap
open MeasureTheory FourierBridge EisensteinSchwartzPoisson

def rootWindow (V : ℝ → ℂ) (u : ℝ) : ℂ := V u / (Real.sqrt <| Real.exp u : ℂ)

def wholeKernel (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (R ρ x u v : ℝ) : ℂ :=
  V 0 ρ * V 1 x * rootWindow (V 2) u * rootWindow (V 3) v *
    paperRadialFourier W (R * Real.exp (ρ + x - u - v))

def rowPhase (V : Fin 4 → ℝ → ℂ) (ρ x t : ℝ) : ℂ :=
  V 0 ρ * logPhase t ρ * (V 1 x * logPhase t x)

def columnPhase (V : ℝ → ℂ) (u t : ℝ) : ℂ :=
  rootWindow V u * logPhase t (-u)

def separatedKernel (V : Fin 4 → ℝ → ℂ) (ρ x u v t : ℝ) : ℂ :=
  rowPhase V ρ x t * columnPhase (V 2) u t * columnPhase (V 3) v t

theorem whole_kernel_separation (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b : 𝒮ℂ,
      (∀ ρ x u v : ℝ, wholeKernel W V R ρ x u v =
        ∫ t : ℝ, separatedKernel V ρ x u v t * b t) ∧
      Integrable (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) ∧
      (1 + R) ^ A * (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) ≤ C ∧
      (∀ t : ℝ, (1 + R) ^ A * (1 + ‖t‖) ^ J * ‖b t‖ ≤ C) := by
  let U := ![V 0, V 1, rootWindow (V 2), rootWindow (V 3)]
  let a : Fin 4 → ℝ := ![1, 1, -1, -1]
  obtain ⟨C, hC, hs⟩ := paperRadialFourier_log_separation_envelope W U a M hM (by
    intro i y hy
    fin_cases i
    · exact hV 0 y hy
    · exact hV 1 y hy
    · apply hV 2 y
      intro hz
      exact hy <| by simp [U, rootWindow, hz]
    · apply hV 3 y
      intro hz
      exact hy <| by simp [U, rootWindow, hz]) A J
  refine ⟨C, hC, ?_⟩
  intro R hR
  obtain ⟨b, hb, hi, hm, hp⟩ := hs R hR
  refine ⟨b, ?_, hi, hm, hp⟩
  intro ρ x u v
  simpa [U, a, wholeKernel, separatedKernel, rowPhase, columnPhase,
    Fin.prod_univ_succ, Fin.sum_univ_succ, sub_eq_add_neg, mul_assoc, add_assoc] using (hb ![ρ, x, u, v])

lemma separated_integrable (b : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (ρ x u v : ℝ) (c : ℂ) :
    Integrable fun t : ℝ => c * separatedKernel V ρ x u v t * b t := by
  let K := ‖c‖ * ‖V 0 ρ‖ * ‖V 1 x‖ * ‖rootWindow (V 2) u‖ * ‖rootWindow (V 3) v‖
  apply b.integrable.norm.const_mul K |>.mono'
  · have hρ := logPhase_continuous_left ρ
    have hx := logPhase_continuous_left x
    have hu := logPhase_continuous_left <| -u
    have hv := logPhase_continuous_left <| -v
    exact (by unfold separatedKernel rowPhase columnPhase; fun_prop : Continuous (fun t =>
      c * separatedKernel V ρ x u v t * b t)).aestronglyMeasurable
  · filter_upwards [] with t
    simp only [separatedKernel, rowPhase, columnPhase, norm_mul, logPhase_norm, mul_one]
    linarith

theorem finite_pair_separation {α β : Type*}
    (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ) (R : ℝ) (b : 𝒮ℂ)
    (hsep : ∀ ρ x u v : ℝ, wholeKernel W V R ρ x u v =
      ∫ t : ℝ, separatedKernel V ρ x u v t * b t)
    (S : Finset α) (T : Finset β) (c : α → ℂ) (d : β → ℂ)
    (u : α → ℝ) (v : β → ℝ) (ρ x : ℝ) :
    (∑ i ∈ S, ∑ j ∈ T, c i * star (d j) * wholeKernel W V R ρ x (u i) (v j)) =
      ∫ t : ℝ, rowPhase V ρ x t *
        (∑ i ∈ S, c i * columnPhase (V 2) (u i) t) *
        (∑ j ∈ T, star (d j) * columnPhase (V 3) (v j) t) * b t := by
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, ∫ t : ℝ,
        c i * star (d j) * separatedKernel V ρ x (u i) (v j) t * b t := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsep, ← integral_const_mul]
      congr 1
      funext t
      ring
    _ = ∫ t : ℝ, ∑ i ∈ S, ∑ j ∈ T,
        c i * star (d j) * separatedKernel V ρ x (u i) (v j) t * b t := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum T
        fun j _ => separated_integrable b V ρ x (u i) (v j) <| c i * star (d j)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum _ fun j _ =>
        separated_integrable b V ρ x (u i) (v j) <| c i * star (d j)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [Finset.sum_mul, Finset.mul_sum, separatedKernel]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem whole_product_pair_separation (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b : 𝒮ℂ,
      (∀ {α β : Type*} (S : Finset α) (T : Finset β) (c : α → ℂ) (d : β → ℂ)
        (u : α → ℝ) (v : β → ℝ) (ρ x : ℝ),
        (∑ i ∈ S, ∑ j ∈ T, c i * star (d j) * wholeKernel W V R ρ x (u i) (v j)) =
          ∫ t : ℝ, rowPhase V ρ x t *
            (∑ i ∈ S, c i * columnPhase (V 2) (u i) t) *
            (∑ j ∈ T, star (d j) * columnPhase (V 3) (v j) t) * b t) ∧
      Integrable (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) ∧
      (1 + R) ^ A * (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) ≤ C ∧
      (∀ t : ℝ, (1 + R) ^ A * (1 + ‖t‖) ^ J * ‖b t‖ ≤ C) := by
  obtain ⟨C, hC, hs⟩ := whole_kernel_separation W V M hM hV A J
  refine ⟨C, hC, ?_⟩
  intro R hR
  obtain ⟨b, hb, hi, hm, hp⟩ := hs R hR
  exact ⟨b, finite_pair_separation W V R b hb,
    hi, hm, hp⟩

theorem logPhase_norm_ratio (q X θ : ℝ) (hq : 0 < q) (hX : 0 < X) :
    logPhase θ (-Real.log (q / X)) =
      logPhase θ (Real.log X) * (q : ℂ) ^ (Complex.I * (-(2 * Real.pi * θ))) := by
  rw [show -Real.log (q / X) = Real.log X + -Real.log q by
    rw [Real.log_div hq.ne' hX.ne']
    ring, logPhase_add]
  congr 1
  have hθ : (-(2 * Real.pi * θ)) / (2 * Real.pi) = -θ := by
    have hp := Real.pi_ne_zero
    field_simp
  have hn := CenteredMomentLattice.logPhase_eq_normPower (-(2 * Real.pi * θ)) q hq
  rw [hθ] at hn
  push_cast at hn
  rw [← hn]
  unfold logPhase
  congr 1
  push_cast
  ring

end OAI.SevenEighths.CenteredMomentSmooth
