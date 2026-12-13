module

public import OAI.NumberTheory.DirichletL.Descent.SecondPass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open SevenEighths.InverseSecondFibers IdealMobiusDivisorSum

section
variable (K : ℕ) (γ : OuterTriple)

def tripleDivisorWeight : ℝ :=
  (idealDivisors γ.q0 |>.card : ℝ)^(5+2*K) *
    (idealDivisors γ.quotient |>.card : ℝ)^(2*K) *
    (idealDivisors γ.residual |>.card : ℝ)^(2*K)

lemma tripleDivisorWeight_nonneg :
    0 ≤ tripleDivisorWeight K γ := by unfold tripleDivisorWeight; positivity

end

theorem ideal_divisor_power_small (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : EisIdeal, I ≠ 0 →
      (idealDivisors I |>.card : ℝ)^j ≤ C*𝒩 I^ε := by
  obtain ⟨C,hC,hb⟩ := IdealDivisorBound.ideal_divisor_small_power (ε/(j+1)) <| div_pos hε <| by positivity
  refine ⟨C^(j+1), by positivity, ?_⟩
  intro I hI
  calc
    _ ≤ (idealDivisors I |>.card : ℝ)^(j+1) := pow_le_pow_right₀ (by
      exact_mod_cast InverseInitialFibers.divisor_card_pos I hI) <| by omega
    _ ≤ C^(j+1)*𝒩 I^ε :=
      le_of_le_of_eq (pow_le_pow_left₀ (by positivity) (hb I hI) _) <| by
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul <| by positivity]
      congr 1
      push_cast
      field_simp

theorem tripleDivisorWeight_small (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : OuterTriple,
      γ.q0 ≠ 0 → γ.quotient ≠ 0 → γ.residual ≠ 0 →
      tripleDivisorWeight K γ ≤
        C*(𝒩 γ.q0*Ideal.absNorm γ.quotient*Ideal.absNorm γ.residual)^ε := by
  obtain ⟨Cq,hCq,hq⟩ := ideal_divisor_power_small (5+2*K) ε hε
  obtain ⟨Ct,hCt,ht⟩ := ideal_divisor_power_small (2*K) ε hε
  refine ⟨Cq*Ct*Ct, by positivity, ?_⟩
  intro γ hq0 ht0 hr0
  unfold tripleDivisorWeight
  calc
    _ ≤ Cq*𝒩 γ.q0^ε *
        (Ct*𝒩 γ.quotient^ε) *
        (Ct*𝒩 γ.residual^ε) := by
      gcongr
      · exact hq γ.q0 hq0
      · exact ht γ.quotient ht0
      · exact ht γ.residual hr0
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 𝒩 γ.q0*Ideal.absNorm γ.quotient)
        <| by positivity, Real.mul_rpow (by positivity) <| by positivity]
      ring

theorem outerTriple_card (Γ : Finset OuterTriple) (B T R : ℝ)
    (hB : 1 ≤ B) (hT : 1 ≤ T) (hR : 1 ≤ R)
    (hzero : ∀ γ ∈ Γ, γ.q0 ≠ 0 ∧ γ.quotient ≠ 0 ∧ γ.residual ≠ 0)
    (hnorm : ∀ γ ∈ Γ, 𝒩 γ.q0 ≤ B ∧
      𝒩 γ.quotient ≤ T ∧ 𝒩 γ.residual ≤ R) :
    (Γ.card : ℝ) ≤ 128^3*B*T*R := by
  let f : OuterTriple → EisIdeal × EisIdeal × EisIdeal := fun γ => (γ.q0,γ.quotient,γ.residual)
  have hf : Function.Injective f := fun γ δ h => OuterTriple.ext (congrArg Prod.fst h)
      (congrArg (·.2.1) h) (congrArg (·.2.2) h)
  simpa only [Finset.card_image_of_injective _ hf] using (DescentFiberCost.fixed_triple_count (Γ.image f) B T R hB hT hR
    (fun x hx => by obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hx; exact hzero γ hγ)
    fun x hx => by obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hx; exact hnorm γ hγ)

theorem triple_normalized_mass (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Finset OuterTriple) (B T R : ℝ),
      1 ≤ B → 1 ≤ T → 1 ≤ R →
      (∀ γ ∈ Γ, γ.q0 ≠ 0 ∧ γ.quotient ≠ 0 ∧ γ.residual ≠ 0) →
      (∀ γ ∈ Γ, 𝒩 γ.q0 ≤ B ∧
        𝒩 γ.quotient ≤ T ∧ 𝒩 γ.residual ≤ R) →
      (B*T*R)⁻¹ * (∑ γ ∈ Γ, tripleDivisorWeight K γ) ≤ C*(B*T*R)^ε := by
  obtain ⟨C,hC,hb⟩ := tripleDivisorWeight_small K ε hε
  refine ⟨128^3*C, by positivity, ?_⟩
  intro Γ B T R hB hT hR hz hn
  have hpos : 0 < B*T*R := by positivity
  have hw : ∀ γ ∈ Γ, tripleDivisorWeight K γ ≤ C*(B*T*R)^ε := by
    intro γ hγ
    obtain ⟨hq,ht,hr⟩ := hz γ hγ
    apply hb γ hq ht hr |>.trans
    gcongr
    · exact hn γ hγ |>.1
    · exact hn γ hγ |>.2.1
    · exact hn γ hγ |>.2.2
  apply mul_le_mul_of_nonneg_left (by
    calc
      _ ≤ ∑ _γ ∈ Γ, C*(B*T*R)^ε := Finset.sum_le_sum hw
      _ = (Γ.card : ℝ)*(C*(B*T*R)^ε) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (outerTriple_card Γ B T R hB hT hR hz hn) <| by positivity) (inv_nonneg.mpr hpos.le) |>.trans_eq
  field_simp

open CompletedGauss

section
variable (K : ℕ) (labels : EisIdeals) (rows : Finset Eis) (F : SecondChild → ℂ)
  (γ : OuterTriple)

def secondLabelEnergy : ℝ :=
  ∑ f ∈ labels, (idealDivisors f |>.card : ℝ)^(9+4*K) *
    ∑ k ∈ rows, ‖F (γ,f,k)‖^2

lemma secondLabelEnergy_nonneg : 0 ≤ secondLabelEnergy K labels rows F γ := by
  unfold secondLabelEnergy; positivity

end

def secondCanonicalPolynomial {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
    (hcop : CoprimeSpans p)
    (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
    (pool : Finset ι) (Ψ : OuterTriple → Eis →* ℂ) (puncture : OuterTriple → Eis)
    (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ)
    (W : OuterTriple → ℝ → ℂ) (X : ℝ) (c : SecondChild) : ℂ :=
  finiteCanonicalMarkedRow p hp hcop hg pool (Ψ c.1) (puncture c.1)
    (primaryGenerator c.2.1) c.2.2 slots lists a (W c.1) X

end OAI.SevenEighths.InverseMoment
