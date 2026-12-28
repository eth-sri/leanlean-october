module

public import OAI.NumberTheory.DirichletL.Detector.LowGramProfile

public section

namespace OAI

open CompletedGauss

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve RayFourExpansion ConcreteTraceCRT

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma lowGram_pair_prefactor (C) (W1)
    (Y) (hY : 0<Y) (σ) (v Q : ℝ) (s t) :
    lowGaussColumn C W1 Y σ v s*star (lowGaussColumn C W1 Y σ v t) *
      (Q /(Real.sqrt (Ideal.absNorm s.val) * Real.sqrt (Ideal.absNorm t.val)))=
      (Q/Y^3:ℝ) *
        (lowGramCoefficient C σ s*lowGramProfile W1 v (Ideal.absNorm s.val /Y) *
          star (lowGramCoefficient C σ t*lowGramProfile W1 v (Ideal.absNorm t.val /Y))) := by
  calc
    _ = Q*(lowGaussColumn C W1 Y σ v s/ Real.sqrt (Ideal.absNorm s.val))*
        star (lowGaussColumn C W1 Y σ v t/ Real.sqrt (Ideal.absNorm t.val)) := by
      simp only [Complex.star_def,map_mul,map_inv₀,Complex.conj_ofReal,div_eq_mul_inv,mul_inv_rev]
      ring
    _ = Q*(lowGramScale Y*star (lowGramScale Y))*
        (lowGramCoefficient C σ s*lowGramProfile W1 v (Ideal.absNorm s.val /Y) *
          star (lowGramCoefficient C σ t*lowGramProfile W1 v (Ideal.absNorm t.val /Y))) := by
      rw [lowGaussColumn_unnormalized C W1 Y hY σ v s,lowGaussColumn_unnormalized C W1 Y hY σ v t]
      simp only [star_mul]
      ring
    _ = _ := by rw [(show lowGramScale Y*star (lowGramScale Y)=((Y^3:ℝ):ℂ)⁻¹ by
        have hy : (Y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hY.ne'
        have hs : (Real.sqrt Y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hY).ne'
        have hsquare : Real.sqrt Y ^2=(Y:ℂ) := by exact_mod_cast Real.sq_sqrt hY.le
        simp only [lowGramScale,map_mul,map_inv₀,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
        grind)];simp only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]

theorem lowGram_kernel_scale (Y Q) (hY : 0<Y) (hQ : 0<Q)
    (s t : {I : Id // Supported I}) (h : O) :
    Q*‖eisEmbedding h‖^2/‖eisEmbedding (primaryGenerator s.val*primaryGenerator t.val)‖^2=
      ‖eisEmbedding h‖^2/(Y^2/Q *((Ideal.absNorm s.val:ℝ)/Y)*((Ideal.absNorm t.val:ℝ)/Y)) := by
  simp_rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
  rw [←Ideal.span_singleton_mul_span_singleton, (primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property)).1,
    (primaryGenerator_spec t.val (supported_primaryGenerator_ne_zero t.val t.property)).1,map_mul,Nat.cast_mul]
  field_simp
