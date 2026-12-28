module

public import OAI.NumberTheory.DirichletL.Eisenstein.ConstantDirichletSeries

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Topology SchwartzMap Classical

namespace CanonicalQuadraticSieve

section
variable (N : ℝ)

def columnDyadicLength  := ⌈Real.log N / Real.log 2⌉₊

theorem columnDyadicLength_cover : N ≤ 2 ^ columnDyadicLength N := by
  apply Real.pow_le_of_le_log (by norm_num)
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil (Real.log N / Real.log 2))

end

theorem columnDyadicLength_small_power (ε) (hε : 0 < ε) (N) (hN : 1 ≤ N) :
    columnDyadicLength N + 1 ≤ (2 + 1 / (ε * Real.log 2)) * N ^ ε := by
  have hlog : 0 < Real.log 2 := by positivity
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hN) hlog.le)
  have hr : 1 ≤ N ^ ε := Real.one_le_rpow hN hε.le
  calc
    _ ≤ _ := show columnDyadicLength N + 1 ≤ 2 + Real.log N / Real.log 2 by
        dsimp only [columnDyadicLength]
        linarith
    _ ≤ 2 * N ^ ε + N ^ ε / ε / Real.log 2 := add_le_add (by linarith) (show Real.log N / Real.log 2 ≤ N ^ ε / ε / Real.log 2 from div_le_div_of_nonneg_right (Real.log_le_rpow_div (by linarith) hε) hlog.le)
    _ = _ := by field_simp

open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson UnrestrictedIdealReindex QuadraticSquarefreeKernel

theorem squarefreePart_norm_le (lengthScale : Ideal O) (hL : lengthScale ≠ 0) :
    Ideal.absNorm (squarefreePart lengthScale) ≤ Ideal.absNorm lengthScale := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr (fun h => hL (Ideal.absNorm_eq_zero_iff.mp h)))
    (map_dvd Ideal.absNorm (⟨squarePart lengthScale ^ 2, (squarePart_sq_mul_squarefreePart lengthScale).symm.trans (mul_comm _ _)⟩))

def dualSquarefreeTail (I J) (W) (t K)  :=
  ∑' lengthScale : {lengthScale : Ideal O // lengthScale ≠ 0 ∧ K < (Ideal.absNorm (squarefreePart lengthScale) : ℝ)},
    unrestrictedPairCharacter I J lengthScale.val * paperRadialFourier W (t * Ideal.absNorm lengthScale.val)

theorem dualSquarefreeTail_bound (A) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (I J : Ideal O) (W : 𝓢(ℝ, ℂ)) (t K : ℝ), 0 < t → 0 ≤ K →
        ‖dualSquarefreeTail I J W t K‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /
            (min 1 t ^ 2 * (1 + t * K) ^ A) := by
  obtain ⟨s, C, hC, hb⟩ := paperRadialFourier_lattice_tail A
  refine ⟨s, C, hC, ?_⟩
  intro I J W t K ht hK
  let Q := {lengthScale : Ideal O // lengthScale ≠ 0 ∧ K < (Ideal.absNorm (squarefreePart lengthScale) : ℝ)}
  have hgen : Function.Injective (fun lengthScale : Q => idealGenerator lengthScale.val) := by
    intro lengthScale R h
    apply Subtype.ext
    simpa only [span_idealGenerator] using congrArg (fun z : O => Ideal.span {z}) h
  have hlat := paperRadialFourier_lattice_summable_norm W t ht
  have hQ : Summable (fun lengthScale : Q => ‖paperRadialFourier W (t * (Ideal.absNorm lengthScale.val : ℝ))‖) := by
    have hs := hlat.comp_injective hgen
    simpa only [Function.comp_def, idealGenerator_norm_sq] using hs
  have hp (lengthScale : Q) :
      ‖unrestrictedPairCharacter I J lengthScale.val * paperRadialFourier W (t * (Ideal.absNorm lengthScale.val : ℝ))‖ ≤
        ‖paperRadialFourier W (t * Ideal.absNorm lengthScale.val)‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold unrestrictedPairCharacter
    rw [norm_mul]
    calc
      _ ≤ _ := mul_le_mul (quadraticRow_norm_le_one I _) (quadraticRow_norm_le_one J _)
        (norm_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hQ
  let f : Q → {z : O // t * K ≤ t * ‖eisEmbedding z‖ ^ 2} := fun lengthScale =>
    ⟨idealGenerator lengthScale.val, by
      rw [idealGenerator_norm_sq]
      apply mul_le_mul_of_nonneg_left _ ht.le
      exact lengthScale.property.2.le.trans (Nat.cast_le.mpr (squarefreePart_norm_le lengthScale.val lengthScale.property.1))⟩
  exact (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum hp hQ).trans ((show ∑' lengthScale : Q, ‖paperRadialFourier W (t * (Ideal.absNorm lengthScale.val : ℝ))‖ ≤ ∑' z : {z : O // t * K ≤ t * ‖eisEmbedding z‖ ^ 2}, ‖paperRadialFourier W (t * ‖eisEmbedding z.val‖ ^ 2)‖ by
        apply hQ.tsum_le_tsum_of_inj f (by
            intro lengthScale R h
            apply hgen
            grind) (fun _ _ => norm_nonneg _) _ (hlat.subtype _)
        intro lengthScale
        simp only [f, idealGenerator_norm_sq]
        rfl).trans (hb W t _ ht (mul_nonneg ht.le hK))))

end CanonicalQuadraticSieve

namespace CubicEisenstein

section

open CubicJacobiGlobal CompletedGauss

open PrimaryIdealUnitReindex (GoodIdeal)

variable (s : ℂ)

def fullIdealWeight (I : Ideal O)  :=
  if I=0 then 0 else (Ideal.absNorm I:ℂ)^(-s)

lemma norm_fullIdealWeight (I : NonzeroIdeal) :
    ‖fullIdealWeight s I.1‖=‖eisEmbedding (ConcretePrimeRowBridge.idealGenerator I.1)‖^(-2*s.re) := by
  rw [fullIdealWeight,ite_eq_right I.2]
  have hn := norm_pos_iff.mpr (eisEmbedding_ne_zero (ConcretePrimeRowBridge.idealGenerator_ne_zero _ I.2))
  have hnorm : ‖eisEmbedding (ConcretePrimeRowBridge.idealGenerator I.1)‖^2= Ideal.absNorm I.1 := by
    rw [eisEmbedding_norm_sq_eq_absNorm_span,ConcretePrimeRowBridge.span_idealGenerator]
  rw [show (Ideal.absNorm I.1:ℂ)=(‖eisEmbedding (ConcretePrimeRowBridge.idealGenerator I.1)‖^2:ℝ) by exact_mod_cast hnorm.symm,Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hn),← Real.rpow_natCast_mul hn.le 2]
  simp

theorem fullIdealWeight_summable_norm (hs : 1<s.re) :
    Summable (fun I => ‖fullIdealWeight s I‖) := by
  have hind := (summable_subtype_iff_indicator (s := {I : Ideal O | I ≠ 0})
    (f := fun I => ‖fullIdealWeight s I‖)).mp (show Summable (fun I : NonzeroIdeal => ‖fullIdealWeight s I.1‖) by simpa only [Function.comp_def,norm_fullIdealWeight] using (summable_embedding_rpow (-2*s.re) (by linarith)).comp_injective (show Function.Injective (fun I : NonzeroIdeal => ConcretePrimeRowBridge.idealGenerator I.1) from ConcretePrimeRowBridge.idealGenerator_injective.comp Subtype.val_injective))
  apply hind.congr
  intro I
  by_cases hI : I=0
  · subst I
    simp [Set.indicator,fullIdealWeight]
  · simp [Set.indicator,show I ≠ ⊥ from hI,fullIdealWeight]

def fullIdealZeta  := ∑' I : Ideal O,fullIdealWeight s I

lemma fullIdealWeight_norm_fiber (n) :
    ∑' I : {I : Ideal O // Ideal.absNorm I=n},fullIdealWeight s I.1 =
      LSeries.term (fun n => (Nat.card {I : Ideal O // Ideal.absNorm I=n})) s n := by
  by_cases hn : n=0
  · subst n
    have hzero (I : {I : Ideal O // Ideal.absNorm I=0}) : fullIdealWeight s I.1=0 := by
      rw [fullIdealWeight,ite_eq_left (show I.1=0 from Ideal.absNorm_eq_zero_iff.mp I.2)]
    simp only [hzero,tsum_zero,LSeries.term_zero]
  · let : Fintype {I : Ideal O // Ideal.absNorm I=n} :=
      (Ideal.finite_setOfPred_absNorm_eq (S := O) n).fintype
    have hterm (I : {I : Ideal O // Ideal.absNorm I=n}) : fullIdealWeight s I.1=n^(-s) := by
      rw [fullIdealWeight,ite_eq_right (by grind),I.2]
    simp only [hterm,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      LSeries.term_of_ne_zero hn,Nat.card_eq_fintype_card,Complex.cpow_neg,div_eq_mul_inv]

theorem fullIdealZeta_eq_dedekindZeta (hs : 1<s.re) :
    fullIdealZeta s=NumberField.dedekindZeta ActualEisensteinCubic.K s := by
  have h := (fullIdealWeight_summable_norm s hs).of_norm.hasSum.tsum_fiberwise Ideal.absNorm
  change HasSum (fun n =>
    ∑' I : {I : Ideal O // Ideal.absNorm I=n},fullIdealWeight s I.1) (fullIdealZeta s) at h
  simp_rw [fullIdealWeight_norm_fiber] at h
  exact h.tsum_eq.symm

lemma fullIdealWeight_lambdaFactor (n) (I) :
    fullIdealWeight s (lambdaFactorMap (n,I)).1=(3 ^(-s))^n*unramifiedNormWeight s I.1 := by
  rw [fullIdealWeight,ite_eq_right (lambdaFactorMap (n,I)).2]
  change (Ideal.absNorm (ramifiedIdeal^n*I.1):ℂ)^(-s)=_
  rw [map_mul,map_pow,ramifiedIdeal_absNorm,Nat.cast_mul,
    unramifiedNormWeight_of_good _ _ I.2, Complex.natCast_mul_natCast_cpow]
  congr 1
  have h := (Complex.natCast_cpow_natCast_mul 3 n (-s)).symm.trans (Complex.cpow_nat_mul 3 n (-s))
  grind

theorem unramifiedIdealZeta_eq_dedekindZeta (hs : 1<s.re) :
    unramifiedIdealZeta s=(1- 3 ^(-s))*NumberField.dedekindZeta ActualEisensteinCubic.K s := by
  have hnorm : ‖(3:ℂ)^(-s)‖<1 := by
    change ‖((3:ℝ):ℂ)^(-s)‖<1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<3)]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    simp only [Complex.neg_re]
    linarith
  have hne : 1-(3:ℂ)^(-s) ≠ 0 := by
    intro h
    rw [show (3:ℂ)^(-s)=1 by grind,norm_one] at hnorm
    grind
  have hp := lambdaFactorEquiv.summable_iff.mpr ((fullIdealWeight_summable_norm s hs).of_norm.subtype _)
  change Summable (fun p => fullIdealWeight s (lambdaFactorMap p).1) at hp
  have hfull : fullIdealZeta s=(1-(3:ℂ)^(-s))⁻¹*unramifiedIdealZeta s := by
    calc
      _ = ∑' I : NonzeroIdeal,fullIdealWeight s I.1 := by
        symm
        apply tsum_subtype_eq_of_support_subset
        intro I hI
        change I ≠ 0
        intro hz
        exact hI (by simp [fullIdealWeight,hz])
      _ = ∑' p : ℕ × GoodIdeal,fullIdealWeight s (lambdaFactorMap p).1 :=
        (lambdaFactorEquiv.tsum_eq _).symm
      _ = ∑' n : ℕ,∑' I : GoodIdeal,((3:ℂ)^(-s))^n*unramifiedNormWeight s I.1 := by
        rw [hp.tsum_prod]
        grind [fullIdealWeight_lambdaFactor]
      _ = ∑' n : ℕ,((3:ℂ)^(-s))^n*unramifiedIdealZeta s := by
        apply tsum_congr; intro n
        rw [tsum_mul_left]
        apply congrArg (fun z => (3^(-s))^n*z)
        apply tsum_subtype_eq_of_support_subset (f := unramifiedNormWeight s)
          (s := {I : Ideal O | primaryGenerator I ≠ 0})
        intro I hI
        intro hz
        exact hI (unramifiedNormWeight_of_bad s I hz)
      _ = _ := by rw [tsum_mul_right,tsum_geometric_of_norm_lt_one hnorm]
  grind [fullIdealZeta_eq_dedekindZeta]

end

section

open CompletedGauss

lemma constantDirichletTerm_norm_mono (a : ℝ) (s) (ha : a ≤ s.re) (c) :
    ‖arithmeticDirichletTerm s 0 c‖ ≤ ‖arithmeticDirichletTerm a 0 c‖ := by
  by_cases hc : c.1=0
  · simp only [arithmeticDirichletTerm,ite_eq_left hc,norm_zero,le_refl]
  · have hq : 1≤‖eisEmbedding c.1‖^2 := by
      rw [eisEmbedding_norm_sq_eq_absNorm_span]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hc))
    simp only [arithmeticDirichletTerm,ite_eq_right hc,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos
              (norm_pos_iff.mpr (eisEmbedding_ne_zero hc))),Complex.neg_re,Complex.ofReal_re]
    gcongr

theorem unramifiedIdealZeta_differentiableAt (s) (hs : 1<s.re) :
    DifferentiableAt ℂ unramifiedIdealZeta s := by
  let a : ℝ := (1+s.re)/2
  have has : a<s.re := by grind
  have hopen : IsOpen {z : ℂ | a<z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((show DifferentiableOn ℂ unramifiedIdealZeta {z : ℂ | a<z.re} by
      apply Complex.differentiableOn_tsum_of_summable_norm (unramifiedNormWeight_summable_norm a (by simpa using by grind))
        (fun I => (show Differentiable ℂ (fun s : ℂ => unramifiedNormWeight s I) by
            by_cases hI : primaryGenerator I=0
            · simp only [unramifiedNormWeight_of_bad _ I hI]
              exact differentiable_const _
            · simp only [unramifiedNormWeight_of_good _ I hI]
              exact differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr
                      (Ideal.absNorm_eq_zero_iff.not.mpr (primaryGenerator_ne_zero_ideal I hI))))).differentiableOn) hopen
      intro I z hz
      by_cases hI : primaryGenerator I=0
      · simp only [unramifiedNormWeight_of_bad _ I hI,norm_zero,le_refl]
      · have hn : Ideal.absNorm I ≠ 0 :=
          Ideal.absNorm_eq_zero_iff.not.mpr (primaryGenerator_ne_zero_ideal I hI)
        have hpos : (0:ℝ)<Ideal.absNorm I := by positivity
        have hq : (1:ℝ)≤Ideal.absNorm I := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        simp only [unramifiedNormWeight_of_good _ I hI]
        change ‖((Ideal.absNorm I:ℝ):ℂ)^(-z)‖≤‖((Ideal.absNorm I:ℝ):ℂ)^(-(a:ℂ))‖
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos,Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        exact Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hz.le)) s has).differentiableAt (hopen.mem_nhds has)

end

def unramifiedZetaResidue  :=
  2/3 *(NumberField.dedekindZeta_residue ActualEisensteinCubic.K:ℂ)

theorem unramifiedIdealZeta_oneSidedResidue :
    Tendsto (fun x : ℝ => (x -1)*unramifiedIdealZeta x)
      (𝓝[>] 1) (𝓝 unramifiedZetaResidue) := by
  have h := (show Tendsto (fun x : ℝ => 1-(3:ℂ)^(-(x:ℂ))) (𝓝[>] 1) (𝓝 (2/3:ℂ)) by
      apply ((show Continuous (fun x : ℝ => 1-(3:ℂ)^(-(x:ℂ))) by fun_prop).tendsto' 1 (2/3:ℂ) ?_).mono_left nhdsWithin_le_nhds
      norm_num [Complex.cpow_neg]).mul (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT ActualEisensteinCubic.K)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [unramifiedIdealZeta_eq_dedekindZeta x (by simpa  using hx)]
  ring

lemma cusp_volume_ne_zero : ((9*Real.sqrt 3/2:ℝ):ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  positivity

def constantArithmeticResidue  := unramifiedZetaResidue /
  (3* (9*Real.sqrt 3/2:ℝ) *unramifiedIdealZeta 2)

lemma constantArithmeticResidue_ne_zero : constantArithmeticResidue ≠ 0 := by
  apply div_ne_zero (by
      apply mul_ne_zero (by norm_num)
      exact Complex.ofReal_ne_zero.mpr
        (NumberField.dedekindZeta_residue_pos ActualEisensteinCubic.K).ne')
  exact mul_ne_zero (mul_ne_zero (by norm_num) cusp_volume_ne_zero)
    (unramifiedIdealZeta_ne_zero 2 (by norm_num))

lemma tendsto_three_mul_sub_three_four_thirds :
    Tendsto (fun x : ℝ => 3*x-3) (𝓝[>] (4 /3)) (𝓝[>] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply ((continuous_const.mul continuous_id).sub continuous_const).tendsto' _ _ (by norm_num)
      |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    grind

theorem scatteringCoefficient_zero_oneSidedResidue :
    Tendsto (fun x : ℝ => (x - 4/3)*scatteringCoefficient x 0)
      (𝓝[>] (4 /3)) (𝓝 constantArithmeticResidue) := by
  have hdncont : Continuous (fun x : ℝ => (3:ℂ)^(3*(x:ℂ)-3)-1) :=
    by fun_prop
  have hdn : Tendsto (fun x : ℝ => (3:ℂ)^(3*(x:ℂ)-3)-1)
      (𝓝[>] ((4:ℝ)/3)) (𝓝 (2:ℂ)) := by
    apply (hdncont.tendsto' _ _ ?_).mono_left nhdsWithin_le_nhds
    norm_num
  have hp := ((hdn.inv₀ (by norm_num)).const_mul
    (2/((9*Real.sqrt 3/2:ℝ):ℂ))).mul
      ((show Tendsto (fun x : ℝ => ((x:ℂ)- 4/3)*unramifiedIdealZeta (3*(x:ℂ)-3)) (𝓝[>] ((4:ℝ)/3)) (𝓝 (unramifiedZetaResidue/3)) by
          convert (unramifiedIdealZeta_oneSidedResidue.comp tendsto_three_mul_sub_three_four_thirds).div_const (3:ℂ) using 1
          ext x
          dsimp only [Function.comp_def]
          push_cast
          ring).div ((unramifiedIdealZeta_differentiableAt 2 (by norm_num)).continuousAt.tendsto.comp (show Tendsto (fun x : ℝ => 3*(x:ℂ)-2) (𝓝[>] ((4:ℝ)/3)) (𝓝 (2:ℂ)) by
              apply (((Complex.continuous_ofReal.const_mul 3).sub continuous_const).tendsto' _ _ ?_).mono_left
                nhdsWithin_le_nhds
              norm_num)) (unramifiedIdealZeta_ne_zero 2 (by norm_num)))
  rw [show 2/((9*Real.sqrt 3/2:ℝ):ℂ) *2⁻¹* (unramifiedZetaResidue/3 /unramifiedIdealZeta 2)=constantArithmeticResidue by
      unfold constantArithmeticResidue
      ring] at hp
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [scatteringCoefficient_zero_zeta x (by simpa  using hx)]
  dsimp only [Pi.div_apply,Function.comp_def]
  ring

end CubicEisenstein

namespace CanonicalQuadraticSieve

open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson UnrestrictedIdealReindex QuadraticSquarefreeKernel

variable (I J : Ideal O)

def dualSquarefreeLow (W) (t K)  :=
  ∑' lengthScale : NonzeroIdeal, if (Ideal.absNorm (squarefreePart lengthScale.val) : ℝ) ≤ K then
    unrestrictedPairCharacter I J lengthScale.val * paperRadialFourier W (t * Ideal.absNorm lengthScale.val) else 0

theorem dual_ideal_low_add_tail (W : 𝓢(ℝ, ℂ)) (t K) (ht : 0 < t) :
    ∑' lengthScale : NonzeroIdeal, unrestrictedPairCharacter I J lengthScale.val *
      paperRadialFourier W (t * (Ideal.absNorm lengthScale.val : ℝ)) =
      dualSquarefreeLow I J W t K + dualSquarefreeTail I J W t K := by
  let F : Ideal O → ℂ := fun lengthScale => unrestrictedPairCharacter I J lengthScale *
    paperRadialFourier W (t * Ideal.absNorm lengthScale)
  have hs := canonical_pair_ideal_fourier_summable I J W t ht
  have hl : Summable (fun lengthScale : NonzeroIdeal => if (Ideal.absNorm (squarefreePart lengthScale.val) : ℝ) ≤ K then F lengthScale.val else 0) :=
    hs.indicator _
  have hh : Summable (fun lengthScale : NonzeroIdeal => if K < (Ideal.absNorm (squarefreePart lengthScale.val) : ℝ) then F lengthScale.val else 0) :=
    hs.indicator _
  rw [← show (∑' lengthScale : NonzeroIdeal, if K < (Ideal.absNorm (squarefreePart lengthScale.val) : ℝ) then F lengthScale.val else 0) = dualSquarefreeTail I J W t K by
      change _ = ∑' lengthScale : {lengthScale : Ideal O // lengthScale ≠ 0 ∧ K < (Ideal.absNorm (squarefreePart lengthScale) : ℝ)}, F lengthScale.val
      rw [show (∑' lengthScale : NonzeroIdeal, if K < (Ideal.absNorm (squarefreePart lengthScale.val) : ℝ) then F lengthScale.val else 0) = ∑' lengthScale : Ideal O, ({lengthScale : Ideal O | lengthScale ≠ 0}).indicator (fun lengthScale => if K < (Ideal.absNorm (squarefreePart lengthScale) : ℝ) then F lengthScale else 0) lengthScale by
          exact tsum_subtype {lengthScale : Ideal O | lengthScale ≠ 0}
            (fun lengthScale => if K < (Ideal.absNorm (squarefreePart lengthScale) : ℝ) then F lengthScale else 0), show ∑' lengthScale : {lengthScale : Ideal O // lengthScale ≠ 0 ∧ K < (Ideal.absNorm (squarefreePart lengthScale) : ℝ)}, F lengthScale.val = ∑' lengthScale : Ideal O, ({lengthScale : Ideal O | lengthScale ≠ 0 ∧ K < (Ideal.absNorm (squarefreePart lengthScale) : ℝ)}).indicator F lengthScale from tsum_subtype _ _]
      apply tsum_congr
      intro lengthScale
      by_cases h0 : lengthScale = 0 <;> by_cases hK : K < (Ideal.absNorm (squarefreePart lengthScale) : ℝ) <;>
        simp [Set.indicator, h0, hK, F], dualSquarefreeLow, ← hl.tsum_add hh]
  apply tsum_congr
  grind
