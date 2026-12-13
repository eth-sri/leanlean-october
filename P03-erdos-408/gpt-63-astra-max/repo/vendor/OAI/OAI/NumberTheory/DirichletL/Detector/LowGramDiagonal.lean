module

public import OAI.NumberTheory.DirichletL.Detector.LowGramFixedCoefficient
public import OAI.NumberTheory.DirichletL.Moments.SecondDiagonal

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve RayFourExpansion CenteredMomentGaussEnergy
open CenteredMomentSupportedCorrelation EisensteinSchwartzPoisson ConcreteTraceCRT

section
variable (C : CalibrationData) (W1 : ℝ→ℂ) (hW1 : HasCompactSupport W1) (Y : ℝ) (hY : 0<Y)
  (σ : RayRing)
include hY

lemma lowGram_pair_prefactor (v Q : ℝ) (s t : {I : EisIdeal // Supported I}) :
    lowGaussColumn C W1 Y σ v s*star (lowGaussColumn C W1 Y σ v t)*
      ((Q:ℂ)/((Real.sqrt 𝒩 s.val:ℂ)*(Real.sqrt 𝒩 t.val:ℂ)))=
      ((Q/Y^3:ℝ):ℂ)*
        (lowGramCoefficient C σ s*lowGramProfile W1 v (𝒩 s.val/Y)*
          star (lowGramCoefficient C σ t*lowGramProfile W1 v (𝒩 t.val/Y))) := by
  calc
    _ = (Q:ℂ)*(lowGaussColumn C W1 Y σ v s/(Real.sqrt 𝒩 s.val:ℂ))*
        star (lowGaussColumn C W1 Y σ v t/(Real.sqrt 𝒩 t.val:ℂ)) := by
      simp <;> ring
    _ = (Q:ℂ)*(lowGramScale Y*star (lowGramScale Y))*
        (lowGramCoefficient C σ s*lowGramProfile W1 v (𝒩 s.val/Y)*
          star (lowGramCoefficient C σ t*lowGramProfile W1 v (𝒩 t.val/Y))) := by
      rw [lowGaussColumn_unnormalized C W1 Y hY σ v s,lowGaussColumn_unnormalized C W1 Y hY σ v t]
      simp only [star_mul]
      ring
  rw [lowGramScale_mul_star Y hY];simp only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]

theorem lowGram_source_poisson (v : ℝ)
    (U : 𝒮ℂ) (Q : ℝ) (hQ : 0<Q) :
    gaussEnergy (lowGaussColumns W1 hW1 Y hY) (fun s=>primaryGenerator s.val)
      (fun s=>(supported_span_primaryGenerator_iff s.val).mpr s.property)
      (lowGaussColumn C W1 Y σ v) U Q=
      ((Q/Y^3:ℝ):ℂ)*
        ∑s∈lowGaussColumns W1 hW1 Y hY,∑t∈lowGaussColumns W1 hW1 Y hY,
          ((lowGramCoefficient C σ s*lowGramProfile W1 v (𝒩 s.val/Y))*
            star (lowGramCoefficient C σ t*lowGramProfile W1 v (𝒩 t.val/Y)))*
          ∑'h : Eis,actualCorrelation (primaryGenerator s.val) (primaryGenerator t.val)
            ((supported_span_primaryGenerator_iff s.val).mpr s.property)
            ((supported_span_primaryGenerator_iff t.val).mpr t.property) (-h)*
            paperRadialFourier U (Q*‖eisEmbedding h‖^2/‖eisEmbedding <| primaryGenerator s.val*primaryGenerator t.val‖^2) := by
  rw [gaussEnergy_poisson _ _ _ _ U Q hQ]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  have hes := congrArg Ideal.absNorm ((primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property)).1)
  rw [hes,congrArg Ideal.absNorm ((primaryGenerator_spec t.val (supported_primaryGenerator_ne_zero t.val t.property)).1),←mul_assoc,lowGram_pair_prefactor C W1 Y hY σ v Q s t,mul_assoc]

end

theorem lowGram_kernel_scale (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q)
    (s t : {I : EisIdeal // Supported I}) (h : Eis) :
    Q*‖eisEmbedding h‖^2/‖eisEmbedding <| primaryGenerator s.val*primaryGenerator t.val‖^2=
      ‖eisEmbedding h‖^2/(Y^2/Q*(𝒩 s.val/Y)*(𝒩 t.val/Y)) := by
  simp_rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
  rw [←Ideal.span_singleton_mul_span_singleton,
    primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property) |>.1,
    primaryGenerator_spec t.val (supported_primaryGenerator_ne_zero t.val t.property) |>.1,map_mul,Nat.cast_mul]
  field_simp

open CenteredMomentSecondDiagonal

section
variable (C : CalibrationData) (W1 : ℝ→ℂ) (hW1 : HasCompactSupport W1) (Y : ℝ) (hY : 0<Y)
  (σ : RayRing) (v : ℝ) (U : 𝒮ℂ) (Q : ℝ)

def lowGramZeroMode : ℂ :=
  (Q:ℂ)*paperRadialFourier U 0*
    secondZeroEnergy (lowGaussColumns W1 hW1 Y hY) (fun s=>primaryGenerator s.val)
      (fun s=>supported_span_primaryGenerator_iff s.val |>.mpr s.property) (lowGaussColumn C W1 Y σ v)

lemma lowGramZeroMode_eq_source :
    lowGramZeroMode C W1 hW1 Y hY σ v U Q=
      ((Q/Y^3:ℝ):ℂ)*
        ∑s∈lowGaussColumns W1 hW1 Y hY,∑t∈lowGaussColumns W1 hW1 Y hY,
          ((lowGramCoefficient C σ s*lowGramProfile W1 v (𝒩 s.val/Y))*
            star (lowGramCoefficient C σ t*lowGramProfile W1 v (𝒩 t.val/Y)))*
          actualCorrelation (primaryGenerator s.val) (primaryGenerator t.val)
            ((supported_span_primaryGenerator_iff s.val).mpr s.property)
            ((supported_span_primaryGenerator_iff t.val).mpr t.property) 0*paperRadialFourier U 0 := by
  unfold lowGramZeroMode secondZeroEnergy
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  have hes := congrArg Ideal.absNorm ((primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property)).1)
  rw [hes,congrArg Ideal.absNorm ((primaryGenerator_spec t.val (supported_primaryGenerator_ne_zero t.val t.property)).1)]
  calc
    _ = ((lowGaussColumn C W1 Y σ v s*star (lowGaussColumn C W1 Y σ v t))*
        ((Q:ℂ)/((Real.sqrt 𝒩 s.val:ℂ)*(Real.sqrt 𝒩 t.val:ℂ))))*
        actualCorrelation (primaryGenerator s.val) (primaryGenerator t.val) _ _ 0*paperRadialFourier U 0 := by ring
    _ = _ := by rw [lowGram_pair_prefactor C W1 Y hY σ v Q s t];ring

lemma lowGramZeroMode_bound (hQ : 0≤Q) :
    ‖lowGramZeroMode C W1 hW1 Y hY σ v U Q‖≤
      Q*‖paperRadialFourier U 0‖*∑s∈lowGaussColumns W1 hW1 Y hY,‖lowGaussColumn C W1 Y σ v s‖^2 := by
  rw [lowGramZeroMode,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hQ]
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  apply secondZeroEnergy_bound
  · intro s
    exact primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property) |>.2
  · intro s hs t ht h
    apply Subtype.ext
    have hes := primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property) |>.1
    have het := primaryGenerator_spec t.val (supported_primaryGenerator_ne_zero t.val t.property) |>.1
    grind

end

theorem lowGramZeroMode_source_bound (a b B : ℝ) (ha : 0<a) (hB : 0≤B) :
    ∃C : ℝ,0<C ∧ ∀S : EisIdeals,∀hS : ∀P∈S,P.IsMaximal,
      ∀W1 : ℝ→ℂ,∀hW1 : HasCompactSupport W1,
      Function.support W1⊆Set.Icc a b→(∀x,‖W1 x‖≤B)→
      ∀Y : ℝ,∀hY : 1≤Y,∀σ : RayRing,∀v : ℝ,∀U : 𝒮ℂ,∀Q : ℝ,0≤Q→
      ‖lowGramZeroMode (calibrationForSet S hS) W1 hW1 Y (lt_of_lt_of_le zero_lt_one hY) σ v U Q‖≤
        C*‖paperRadialFourier U 0‖*Q/Y := by
  obtain ⟨C,hC,hb⟩ := lowGaussColumn_l2_bound a b B ha hB
  refine ⟨C,hC,?_⟩
  intro S hS W1 hW1 hWS hWB Y hY σ v U Q hQ
  apply lowGramZeroMode_bound (calibrationForSet S hS) W1 hW1 Y (lt_of_lt_of_le zero_lt_one hY) σ v U Q hQ |>.trans
  calc
    _ ≤ Q*‖paperRadialFourier U 0‖*(C/Y) := by
      bound
    _ = _ := by ring

end OAI.SevenEighths.ProbePhysical
