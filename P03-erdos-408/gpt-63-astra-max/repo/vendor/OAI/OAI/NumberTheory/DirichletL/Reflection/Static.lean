module

public import OAI.NumberTheory.DirichletL.Descent.MarkedPhase

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open LocalReflectionBrackets

lemma scalar_inverse_pair (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : c*a*b=d) : a⁻¹*b⁻¹ = d⁻¹*c := by
  field_simp
  linear_combination -h

variable {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (σ ε : Fˣ)

theorem marked_local_phase (B z : F)
    (he : B*z*(σ : F)*(ε : F) = -1) :
    ((χ⁻¹)^2) σ * phase χ ψ 0 ε =
      (-tau χ ψ 2)*(χ <| -1)⁻¹^2*χ B^2*χ z^2 := by
  have hh := congrArg χ he
  simp only [map_mul] at hh
  have hi := scalar_inverse_pair (χ σ) (χ ε) (χ B*χ z) (χ <| -1) (MulChar.apply_ne_zero_iff.mpr σ.isUnit) (MulChar.apply_ne_zero_iff.mpr ε.isUnit) (MulChar.apply_ne_zero_iff.mpr isUnit_neg_one) hh
  simp only [phase, show (0 : ℕ) ≠ 4 by decide, ↓reduceIte,
    MulChar.pow_apply_coe, MulChar.inv_apply_eq_inv']
  grind

theorem residual_local_phase (A B z : F)
    (hsigma : (σ : F) = A*z) (he : B*z*(σ : F)*(ε : F) = -1) :
    ((χ⁻¹)^2) σ * phase χ ψ 1 ε =
      tau χ (ψ.mulShift <| -1) 1*tau χ ψ 3*
        (χ <| -1)⁻¹^3*χ A*χ B^3*χ z^4 := by
  have hh := congrArg χ he
  simp only [map_mul] at hh
  have hi := scalar_inverse_pair (χ σ) (χ ε) (χ B*χ z) (χ <| -1) (MulChar.apply_ne_zero_iff.mpr σ.isUnit) (MulChar.apply_ne_zero_iff.mpr ε.isUnit) (MulChar.apply_ne_zero_iff.mpr isUnit_neg_one) hh
  have hsig : χ (σ : F) = χ A*χ z := by rw [hsigma,map_mul]
  simp only [phase, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 0 by decide,
    ↓reduceIte, show (1 : ℕ)+2 = 3 by decide,
    MulChar.pow_apply_coe, MulChar.inv_apply_eq_inv']
  grind

end

section
open scoped Classical
open CubicEisenstein CompletedGauss LocalReflectionBrackets FiniteGaussPhase

noncomputable local instance phaseField (P : EisIdeal) [P.IsMaximal] : Field <| Eis ⧸ P := Ideal.Quotient.field P
noncomputable local instance phaseFinite (P : EisIdeal) [P.IsMaximal] : Fintype <| Eis ⧸ P := Fintype.ofFinite _

def markedPrimeScalar (p c0 : Eis) [hP : ⟮p⟯.IsMaximal]
    (hp : p ≠ 0) (hg : λ₀ ∉ ⟮p⟯) : ℂ :=
  let χ := actualSextic ⟮p⟯ hg
  (-tau χ (quotientTrace p hp) 2)*(χ <| -1)⁻¹^2*
    (χ <| Ideal.Quotient.mk _ <| ramifiedTraceLambda^3*c0)^2

def residualPrimeScalar (p c0 : Eis) [hP : ⟮p⟯.IsMaximal]
    (hp : p ≠ 0) (hg : λ₀ ∉ ⟮p⟯) : ℂ :=
  let χ := actualSextic ⟮p⟯ hg
  (tau χ ((quotientTrace p hp).mulShift <| -1) 1*tau χ (quotientTrace p hp) 3)*
    (χ <| -1)⁻¹^3*(χ <| Ideal.Quotient.mk _ <| ramifiedTraceLambda^2*c0)*
      (χ <| Ideal.Quotient.mk _ <| ramifiedTraceLambda^3*c0)^3

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a0 c0 : Eis} {mode : Bool}

variable [MaximalSpans p] (D : ControlledStratumArithmetic p N a0 c0 mode)
  (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (i : ι)

theorem controlled_marked_phase :
    (((actualSextic ⟮p i⟯ <| hg i)⁻¹)^2) (D.sigma i)*
      phase (actualSextic ⟮p i⟯ <| hg i) (quotientTrace (p i) <| hp i) 0 (D.epsilon i) =
        markedPrimeScalar (p i) c0 (hp i) (hg i)*
          ∏ k ∈ Finset.univ.erase i, MixedCrossSeparation.crossSymbol p hg i k ^ 2 := by
  have he : Ideal.Quotient.mk ⟮p i⟯ (ramifiedTraceLambda^3*c0)*
      Ideal.Quotient.mk _ (cofactor p i)*(D.sigma i : Eis ⧸ ⟮p i⟯)*
      (D.epsilon i : Eis ⧸ ⟮p i⟯) = -1 := by
    simpa only [map_mul] using D.epsilon_value i
  rw [marked_local_phase _ _ _ _ _ _ he]
  simp only [markedPrimeScalar, cofactor, map_prod, Finset.prod_pow,
    MixedCrossSeparation.crossSymbol]

theorem controlled_residual_phase :
    (((actualSextic ⟮p i⟯ <| hg i)⁻¹)^2) (D.sigma i)*
      phase (actualSextic ⟮p i⟯ <| hg i) (quotientTrace (p i) <| hp i) 1 (D.epsilon i) =
        residualPrimeScalar (p i) c0 (hp i) (hg i)*
          ∏ k ∈ Finset.univ.erase i, MixedCrossSeparation.crossSymbol p hg i k ^ 4 := by
  have hs : (D.sigma i : Eis ⧸ ⟮p i⟯) =
      Ideal.Quotient.mk _ (ramifiedTraceLambda^2*c0)*Ideal.Quotient.mk _ (cofactor p i) := by
    simpa only [map_mul] using D.sigma_value i
  have he : Ideal.Quotient.mk ⟮p i⟯ (ramifiedTraceLambda^3*c0)*
      Ideal.Quotient.mk _ (cofactor p i)*(D.sigma i : Eis ⧸ ⟮p i⟯)*
      (D.epsilon i : Eis ⧸ ⟮p i⟯) = -1 := by
    simpa only [map_mul] using D.epsilon_value i
  rw [residual_local_phase _ _ _ _ _ _ _ hs he]
  simp only [residualPrimeScalar, cofactor, map_prod, Finset.prod_pow,
    MixedCrossSeparation.crossSymbol]

end

section
open scoped Classical
open CubicEisenstein

theorem separate_product_congruence {A : Type*} [CommRing A]
    (M f r r₀ P P₀ : A) (hr : M^2 ∣ r-r₀) (hP : M^2 ∣ P-P₀) :
    M^2 ∣ f*r*P-f*r₀*P₀ := by
  convert dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hr P) <| dvd_mul_of_dvd_right hP r₀) f using 1 ; ring

def separateSector (M r P : Eis) :
    (Eis ⧸ ⟮M^2⟯) × (Eis ⧸ ⟮M^2⟯) :=
  (Ideal.Quotient.mk _ r, Ideal.Quotient.mk _ P)

theorem separateSector_product (M f r r₀ P P₀ : Eis)
    (h : separateSector M r P = separateSector M r₀ P₀) :
    M^2 ∣ f*r*P-f*r₀*P₀ := by
  apply separate_product_congruence
  · exact Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq.mp <| congrArg Prod.fst h
  · exact Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq.mp <| congrArg Prod.snd h

theorem controlled_bad_phase_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → Eis} {p₀ : κ → Eis} {N a c : Eis} {mode : Bool}
    (D : ControlledStratumArithmetic p N a c mode)
    (D₀ : ControlledStratumArithmetic p₀ N a c mode) (hc : c ≠ 0)
    (hbad : ramifiedTraceLambda^3*c ∣ N)
    (hr : N ∣ (∏ i, p i)-(∏ i, p₀ i))
    (hd : N ∣ D.matrix (fun _ => 1) 1 1 - D₀.matrix (fun _ => 1) 1 1) :
    ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U =
      ShortDraftCusp.A4BadPhase c hc (D₀.matrix (fun _ => 1) 1 1) D₀.U := by
  have hu : ramifiedTraceLambda^3*c ∣ D.U*(∏ i, p i)-1 := by
    refine ⟨-D.w, ?_⟩
    linear_combination D.bezout
  have hu₀ : ramifiedTraceLambda^3*c ∣ D₀.U*(∏ i, p₀ i)-1 := by
    refine ⟨-D₀.w, ?_⟩
    linear_combination D₀.bezout
  have he := ShortDraftCRT.inverse_weight_residue_congr
    (ramifiedTraceLambda^3*c) (∏ i, p i) (∏ i, p₀ i) D.U D₀.U
    (D.matrix (fun _ => 1) 1 1) (D₀.matrix (fun _ => 1) 1 1)
    (by
      refine ⟨D.w,D.U,?_⟩
      linear_combination D.bezout) (hbad.trans hr) hu hu₀ <| hbad.trans hd
  rw [ShortDraftCusp.A4BadPhase_as_fixed_residue, ShortDraftCusp.A4BadPhase_as_fixed_residue]
  congr 1
  exact Ideal.Quotient.eq.mpr <| Ideal.mem_span_singleton.mpr he

end
open scoped Classical
open CubicEisenstein ConcreteTraceCRT CompletedGauss ShortDraftCusp
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p : ι → Eis} {p₀ : κ → Eis} {N a c : Eis} {mode : Bool}

variable (D : ControlledStratumArithmetic p N a c mode)
  (D₀ : ControlledStratumArithmetic p₀ N a c mode)

theorem controlled_fixedFactor_eq (hN : (9:Eis)*c ∣ N)
    (hr : λ₀^2 ∣ (∏ i, p i)-1) (hr₀ : λ₀^2 ∣ (∏ i, p₀ i)-1)
    (hbase : if mode then λ₀^2 ∣ a-1 else λ₀^2 ∣ c-1)
    (ha : N ∣ D.matrix (fun _ => 1) 0 0 - D₀.matrix (fun _ => 1) 0 0)
    (hb : N ∣ D.matrix (fun _ => 1) 0 1 - D₀.matrix (fun _ => 1) 0 1) :
    D.fixedFactor = D₀.fixedFactor := by
  have h9N := dvd_mul_right 9 c |>.trans hN
  have hcN := dvd_mul_left c 9 |>.trans hN
  have h3N := (show (3:Eis) ∣ 9 from ⟨3,by norm_num⟩).trans h9N
  cases mode
  · exact congrArg eisEmbedding <| A3_unramified_fixed_factor_congr N c _ _ hcN ha
  · apply congrArg eisEmbedding
    exact A3_ramified_fixed_factor_congr N 1 c _ _ _ _ h9N (one_dvd _) hcN
      (D.numerator_primary h3N hr hbase _) (D₀.numerator_primary h3N hr₀ hbase _)
      (A3_ramified_relative_primary _ c <| D.ramified_relative h3N hr hbase c (by simp) _)
      (A3_ramified_relative_primary _ c <| D₀.ramified_relative h3N hr₀ hbase c (by simp) _) ha hb

theorem controlled_static_array_eq (hc : c ≠ 0)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (hbad : ramifiedTraceLambda^3*c ∣ N)
    (hr : N ∣ (∏ i, p i)-(∏ i, p₀ i))
    (hd : N ∣ D.matrix (fun _ => 1) 1 1 - D₀.matrix (fun _ => 1) 1 1)
    (u : Eisˣ) (m : ℕ) (I J : EisIdeal) :
    fixedCuspArrayWithPhase s.index u
      (s.reflectionStaticPhase c hc (Ideal.Quotient.mk _ <| -(D.matrix (fun _ => 1) 1 1)*D.U)
        (s.modelDualNumerator u) u) m I J =
    fixedCuspArrayWithPhase s.index u
      (s.reflectionStaticPhase c hc (Ideal.Quotient.mk _ <| -(D₀.matrix (fun _ => 1) 1 1)*D₀.U)
        (s.modelDualNumerator u) u) m I J := by
  rw [s.fixedCuspArrayWithPhase_reflectionStaticPhase, s.fixedCuspArrayWithPhase_reflectionStaticPhase]
  have he := congrFun (controlled_bad_phase_eq D D₀ hc hbad hr hd) <| s.modelDualNumerator u m I J
  rw [A4BadPhase_as_fixed_residue,A4BadPhase_as_fixed_residue] at he
  rw [he]

end OAI.SevenEighths.InverseReflectedPhase
