module

public import OAI.NumberTheory.DirichletL.Eisenstein.ConstantDirichletSeries

@[expose] public noncomputable section

namespace OAI
open Filter
open scoped Topology FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff
open Set

namespace CanonicalQuadraticSieve

def columnDyadicLength (N : ℝ) : ℕ := ⌈Real.log N / Real.log 2⌉₊

theorem columnDyadicLength_cover (N : ℝ) : N ≤ (2 : ℝ) ^ columnDyadicLength N := by
  apply Real.pow_le_of_le_log (by norm_num : (0 : ℝ) < 2)
  exact div_le_iff₀ (Real.log_pos <| by norm_num) |>.mp <| Nat.le_ceil <| Real.log N / Real.log 2

theorem columnDyadicLength_small_power (ε : ℝ) (hε : 0 < ε) (N : ℝ) (hN : 1 ≤ N) :
    (columnDyadicLength N + 1 : ℝ) ≤ (2 + 1 / (ε * Real.log 2)) * N ^ ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos <| by norm_num
  have hceil := Nat.ceil_lt_add_one <| div_nonneg (Real.log_nonneg hN) hlog.le
  have hL : (columnDyadicLength N + 1 : ℝ) ≤ 2 + Real.log N / Real.log 2 := by
    dsimp only [columnDyadicLength]
    linarith
  have hr := Real.one_le_rpow hN hε.le
  have hb : Real.log N / Real.log 2 ≤ N ^ ε / ε / Real.log 2 :=
    div_le_div_of_nonneg_right (Real.log_le_rpow_div (by linarith) hε) hlog.le
  calc
    _ ≤ 2 * N ^ ε + N ^ ε / ε / Real.log 2 :=
      le_trans hL <| add_le_add (by linarith) hb
    _ = _ := by field_simp

open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson UnrestrictedIdealReindex
open QuadraticSquarefreeKernel

theorem squarefreePart_norm_le (lengthScale : Ideal O) (hL : lengthScale ≠ 0) :
    Ideal.absNorm (squarefreePart lengthScale) ≤ Ideal.absNorm lengthScale := by
  exact Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr fun h => hL <| Ideal.absNorm_eq_zero_iff.mp h)
    <| map_dvd Ideal.absNorm ⟨squarePart lengthScale ^ 2, squarePart_sq_mul_squarefreePart lengthScale |>.symm.trans <| mul_comm _ _⟩

def dualSquarefreeTail (I J : Ideal O) (W : ℝ → ℂ) (t K : ℝ) : ℂ :=
  ∑' lengthScale : {lengthScale : Ideal O // lengthScale ≠ 0 ∧ K < 𝒩 (squarefreePart lengthScale)},
    unrestrictedPairCharacter I J lengthScale.val * paperRadialFourier W (t * 𝒩 lengthScale.val)

theorem dualSquarefreeTail_bound (A : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (I J : Ideal O) (W : 𝒮ℂ) (t K : ℝ), 0 < t → 0 ≤ K →
        ‖dualSquarefreeTail I J W t K‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /
            (min 1 t ^ 2 * (1 + t * K) ^ A) := by
  obtain ⟨s, C, hC, hb⟩ := paperRadialFourier_lattice_tail A
  refine ⟨s, C, hC, ?_⟩
  intro I J W t K ht hK
  let Q := {lengthScale : Ideal O // lengthScale ≠ 0 ∧ K < 𝒩 (squarefreePart lengthScale)}
  have hgen : Function.Injective fun lengthScale : Q => idealGenerator lengthScale.val := by
    intro lengthScale R h
    apply Subtype.ext
    simpa only [span_idealGenerator] using congrArg (⟮·⟯) h
  have hlat := paperRadialFourier_lattice_summable_norm W t ht
  have hQ : Summable fun lengthScale : Q => ‖paperRadialFourier W <| t * 𝒩 lengthScale.val‖ := by
    simpa only [Function.comp_def, idealGenerator_norm_sq] using (hlat.comp_injective hgen)
  have hp (lengthScale : Q) :
      ‖unrestrictedPairCharacter I J lengthScale.val * paperRadialFourier W (t * 𝒩 lengthScale.val)‖ ≤
        ‖paperRadialFourier W <| t * 𝒩 lengthScale.val‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_left <| norm_nonneg _
    unfold unrestrictedPairCharacter
    rw [norm_mul]
    exact le_of_le_of_eq (mul_le_mul (quadraticRow_norm_le_one I _) (quadraticRow_norm_le_one J _)
        (norm_nonneg _) <| by norm_num) <| by ring
  have hnorm :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hQ
  let f : Q → {z : O // t * K ≤ t * ‖eisEmbedding z‖ ^ 2} := fun lengthScale =>
    ⟨idealGenerator lengthScale.val, by
      rw [idealGenerator_norm_sq]
      apply mul_le_mul_of_nonneg_left _ ht.le
      exact lengthScale.property.2.le.trans <| Nat.cast_le.mpr <| squarefreePart_norm_le lengthScale.val lengthScale.property.1⟩
  have hf : Function.Injective f := by
    intro lengthScale R h
    apply hgen
    exact congrArg (fun z : {z : O // t * K ≤ t * ‖eisEmbedding z‖ ^ 2} => z.val) h
  have hi : (∑' lengthScale : Q, ‖paperRadialFourier W <| t * 𝒩 lengthScale.val‖) ≤
      ∑' z : {z : O // t * K ≤ t * ‖eisEmbedding z‖ ^ 2},
        ‖paperRadialFourier W <| t * ‖eisEmbedding z.val‖ ^ 2‖ := by
    apply hQ.tsum_le_tsum_of_inj f hf (fun _ _ => norm_nonneg _) _ <| hlat.subtype _
    intro lengthScale
    simp only [f, idealGenerator_norm_sq]
    rfl
  exact norm_tsum_le_tsum_norm hnorm |>.trans
    <| hnorm.tsum_le_tsum hp hQ |>.trans <| hi.trans <| hb W t (t * K) ht <| mul_nonneg ht.le hK

end CanonicalQuadraticSieve

namespace CubicEisenstein

section
open CompletedGauss
open PrimaryIdealUnitReindex (GoodIdeal)

variable (s : ℂ)

def fullIdealWeight (I : Ideal O) : ℂ :=
  if I=0 then 0 else (Ideal.absNorm I:ℂ)^(-s)

lemma norm_fullIdealWeight (I : NonzeroIdeal) :
    ‖fullIdealWeight s I.1‖=‖eisEmbedding <| ConcretePrimeRowBridge.idealGenerator I.1‖^(-2*s.re) := by
  rw [fullIdealWeight,ite_eq_right I.2]
  have hn :=
    norm_pos_iff.mpr <| eisEmbedding_ne_zero <| ConcretePrimeRowBridge.idealGenerator_ne_zero _ I.2
  have hnorm : ‖eisEmbedding <| ConcretePrimeRowBridge.idealGenerator I.1‖^2=𝒩 I.1 := by
    rw [eisEmbedding_norm_sq_eq_absNorm_span,ConcretePrimeRowBridge.span_idealGenerator]
  rw [show (Ideal.absNorm I.1:ℂ)=((‖eisEmbedding <| ConcretePrimeRowBridge.idealGenerator I.1‖^2:ℝ):ℂ) by
    exact_mod_cast hnorm.symm,Complex.norm_cpow_eq_rpow_re_of_pos <| sq_pos_of_pos hn,← Real.rpow_natCast_mul hn.le 2]
  congr 1
  simp

theorem fullIdealWeight_summable_norm (hs : 1<s.re) :
    Summable fun I : Ideal O => ‖fullIdealWeight s I‖ := by
  have hinj : Function.Injective fun I : NonzeroIdeal => ConcretePrimeRowBridge.idealGenerator I.1 :=
    ConcretePrimeRowBridge.idealGenerator_injective.comp Subtype.val_injective
  have hlat := summable_embedding_rpow (-2*s.re) (by linarith) |>.comp_injective hinj
  have hsub : Summable fun I : NonzeroIdeal => ‖fullIdealWeight s I.1‖ := by
    simpa only [Function.comp_def,norm_fullIdealWeight] using hlat
  have hind := summable_subtype_iff_indicator (s := {I : Ideal O | I ≠ 0})
    (f := fun I => ‖fullIdealWeight s I‖) |>.mp hsub
  apply hind.congr
  intro I
  by_cases hI : I=0
  · subst I
    simp [Set.indicator,fullIdealWeight]
  · have hIbot : I ≠ ⊥ := hI
    simp [Set.indicator,hIbot,fullIdealWeight]

def fullIdealZeta : ℂ := ∑' I : Ideal O,fullIdealWeight s I

lemma fullIdealWeight_norm_fiber (n : ℕ) :
    (∑' I : {I : Ideal O // Ideal.absNorm I=n},fullIdealWeight s I.1)=
      LSeries.term (fun n => (Nat.card {I : Ideal O // Ideal.absNorm I=n}:ℂ)) s n := by
  by_cases hn : n=0
  · subst n
    have hzero (I : {I : Ideal O // Ideal.absNorm I=0}) : fullIdealWeight s I.1=0 := by
      have hz : I.1=(0:Ideal O) := Ideal.absNorm_eq_zero_iff.mp I.2
      rw [fullIdealWeight,ite_eq_left hz]
    simp only [hzero,tsum_zero,LSeries.term_zero]
  · let : Fintype {I : Ideal O // Ideal.absNorm I=n} :=
      Ideal.finite_setOfPred_absNorm_eq (S := O) n |>.fintype
    have hterm (I : {I : Ideal O // Ideal.absNorm I=n}) : fullIdealWeight s I.1=(n:ℂ)^(-s) := by
      rw [fullIdealWeight,ite_eq_right fun h => hn <| by rw [← I.2,h,map_zero],I.2]
    simp only [hterm,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      LSeries.term_of_ne_zero hn,Nat.card_eq_fintype_card,Complex.cpow_neg,div_eq_mul_inv]

theorem fullIdealZeta_eq_dedekindZeta (hs : 1<s.re) :
    fullIdealZeta s=NumberField.dedekindZeta ActualEisensteinCubic.K s := by
  have h := fullIdealWeight_summable_norm s hs |>.of_norm.hasSum.tsum_fiberwise Ideal.absNorm
  change HasSum (∑' I : {I : Ideal O // Ideal.absNorm I=·},fullIdealWeight s I.1) <| fullIdealZeta s at h
  simp_rw [fullIdealWeight_norm_fiber] at h
  exact h.tsum_eq.symm

lemma fullIdealWeight_lambdaFactor (n : ℕ) (I : GoodIdeal) :
    fullIdealWeight s (lambdaFactorMap (n,I)).1=((3:ℂ)^(-s))^n*unramifiedNormWeight s I.1 := by
  rw [fullIdealWeight,ite_eq_right (lambdaFactorMap (n,I)).2]
  change (Ideal.absNorm <| ramifiedIdeal^n*I.1:ℂ)^(-s)=_
  rw [map_mul,map_pow,ramifiedIdeal_absNorm,Nat.cast_mul,
    unramifiedNormWeight_of_good _ _ I.2, Complex.natCast_mul_natCast_cpow]
  congr 1
  have h := Complex.natCast_cpow_natCast_mul 3 n (-s) |>.symm.trans <| Complex.cpow_nat_mul 3 n <| -s
  simpa using h

theorem unramifiedIdealZeta_eq_dedekindZeta (hs : 1<s.re) :
    unramifiedIdealZeta s=(1-(3:ℂ)^(-s))*NumberField.dedekindZeta ActualEisensteinCubic.K s := by
  have hnorm : ‖(3:ℂ)^(-s)‖<1 := by
    change ‖((3:ℝ):ℂ)^(-s)‖<1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<3)]
    apply Real.rpow_lt_one_of_one_lt_of_neg <| by norm_num
    simp only [Complex.neg_re]
    linarith
  have hne : 1-(3:ℂ)^(-s) ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h |>.symm,norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hp := lambdaFactorEquiv.summable_iff.mpr <| fullIdealWeight_summable_norm s hs |>.of_norm.subtype _
  change Summable fun p => fullIdealWeight s (lambdaFactorMap p).1 at hp
  have hfull : fullIdealZeta s=(1-(3:ℂ)^(-s))⁻¹*unramifiedIdealZeta s := by
    calc
      _ = ∑' p : ℕ × GoodIdeal,fullIdealWeight s (lambdaFactorMap p).1 :=
        Eq.trans (by
        symm
        apply tsum_subtype_eq_of_support_subset
        intro I hI
        change I ≠ 0
        intro hz
        exact hI <| by simp [fullIdealWeight,hz]) (lambdaFactorEquiv.tsum_eq _).symm
      _ = ∑' n : ℕ,∑' I : GoodIdeal,((3:ℂ)^(-s))^n*unramifiedNormWeight s I.1 := by
        rw [hp.tsum_prod]
        apply tsum_congr; intro n
        exact tsum_congr <| fullIdealWeight_lambdaFactor s n
      _ = ∑' n : ℕ,((3:ℂ)^(-s))^n*unramifiedIdealZeta s := by
        apply tsum_congr; intro n
        rw [tsum_mul_left]
        apply congrArg (((3:ℂ)^(-s))^n*·)
        apply tsum_subtype_eq_of_support_subset (f := unramifiedNormWeight s)
          (s := {I : Ideal O | primaryGenerator I ≠ 0})
        intro I hI
        intro hz
        exact hI <| unramifiedNormWeight_of_bad s I hz
    rw [tsum_mul_right,tsum_geometric_of_norm_lt_one hnorm]
  rw [← fullIdealZeta_eq_dedekindZeta s hs,hfull,← mul_assoc,mul_inv_cancel₀ hne,one_mul]

end

section
open CompletedGauss

lemma constantDirichletTerm_differentiable (c : LevelLower) :
    Differentiable ℂ (arithmeticDirichletTerm · 0 c) := by
  by_cases hc : c.1=0
  · simp only [arithmeticDirichletTerm,ite_eq_left hc]
    exact differentiable_const _
  · have hq :=
      Complex.ofReal_ne_zero.mpr <| pow_ne_zero 2 <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hc
    simp only [arithmeticDirichletTerm,ite_eq_right hc]
    exact differentiable_id.neg.const_cpow (Or.inl hq) |>.mul_const _

lemma constantDirichletTerm_norm_mono (a : ℝ) (s : ℂ) (ha : a ≤ s.re) (c : LevelLower) :
    ‖arithmeticDirichletTerm s 0 c‖ ≤ ‖arithmeticDirichletTerm (a:ℂ) 0 c‖ := by
  by_cases hc : c.1=0
  · simp only [arithmeticDirichletTerm,ite_eq_left hc,norm_zero,le_refl]
  · have hpos := sq_pos_of_pos
      <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hc
    have hq : 1≤‖eisEmbedding c.1‖^2 := by
      rw [eisEmbedding_norm_sq_eq_absNorm_span]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hc
    simp only [arithmeticDirichletTerm,ite_eq_right hc,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos,Complex.neg_re,Complex.ofReal_re]
    gcongr

theorem arithmeticDirichletSeries_zero_differentiableAt (s : ℂ) (hs : (4:ℝ)/3<s.re) :
    DifferentiableAt ℂ (arithmeticDirichletSeries · 0) s := by
  let a := ((4:ℝ)/3+s.re)/2
  have ha : (4:ℝ)/3<a := by dsimp [a]; linarith
  have has : a<s.re := by dsimp [a]; linarith
  have hsum := constantDirichlet_summable_norm (a:ℂ) <| by simpa using ha
  have hopen : IsOpen {z : ℂ | a<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (arithmeticDirichletSeries · 0) {z : ℂ | a<z.re} := by
    apply Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun c => constantDirichletTerm_differentiable c |>.differentiableOn) hopen
    intro c z hz
    exact constantDirichletTerm_norm_mono a z hz.le c
  exact hd s has |>.differentiableAt <| hopen.mem_nhds has

lemma unramifiedNormWeight_differentiable (I : Ideal O) :
    Differentiable ℂ (unramifiedNormWeight · I) := by
  by_cases hI : primaryGenerator I=0
  · simp only [unramifiedNormWeight_of_bad _ I hI]
    exact differentiable_const _
  · have hn : (Ideal.absNorm I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| primaryGenerator_ne_zero_ideal I hI
    simp only [unramifiedNormWeight_of_good _ I hI]
    exact differentiable_id.neg.const_cpow <| Or.inl hn

lemma unramifiedNormWeight_norm_mono (a : ℝ) (s : ℂ) (ha : a ≤ s.re) (I : Ideal O) :
    ‖unramifiedNormWeight s I‖≤‖unramifiedNormWeight (a:ℂ) I‖ := by
  by_cases hI : primaryGenerator I=0
  · simp only [unramifiedNormWeight_of_bad _ I hI,norm_zero,le_refl]
  · have hn :=
      Ideal.absNorm_eq_zero_iff.not.mpr <| primaryGenerator_ne_zero_ideal I hI
    have hpos : (0:ℝ)<Ideal.absNorm I := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero hn
    simp only [unramifiedNormWeight_of_good _ I hI]
    change ‖(𝒩 I:ℂ)^(-s)‖≤‖(𝒩 I:ℂ)^(-(a:ℂ))‖
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos,Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)) <| neg_le_neg ha

theorem unramifiedIdealZeta_differentiableAt (s : ℂ) (hs : 1<s.re) :
    DifferentiableAt ℂ unramifiedIdealZeta s := by
  let a := (1+s.re)/2
  have ha : 1<a := by dsimp [a]; linarith
  have has : a<s.re := by dsimp [a]; linarith
  have hsum := unramifiedNormWeight_summable_norm (a:ℂ) <| by simpa using ha
  have hopen : IsOpen {z : ℂ | a<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ unramifiedIdealZeta {z : ℂ | a<z.re} := by
    apply Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun I => unramifiedNormWeight_differentiable I |>.differentiableOn) hopen
    intro I z hz
    exact unramifiedNormWeight_norm_mono a z hz.le I
  exact hd s has |>.differentiableAt <| hopen.mem_nhds has

end
open CompletedGauss

def unramifiedZetaResidue : ℂ :=
  (2/3:ℂ)*(NumberField.dedekindZeta_residue ActualEisensteinCubic.K:ℂ)

lemma unramifiedZetaResidue_ne_zero : unramifiedZetaResidue ≠ 0 := by
  apply mul_ne_zero <| by norm_num
  exact Complex.ofReal_ne_zero.mpr
    (NumberField.dedekindZeta_residue_pos ActualEisensteinCubic.K).ne'

theorem unramifiedIdealZeta_oneSidedResidue :
    Tendsto (fun x : ℝ => ((x:ℂ)-1)*unramifiedIdealZeta (x:ℂ))
      (𝓝[>] (1:ℝ)) <| 𝓝 unramifiedZetaResidue := by
  have heuler : Tendsto (fun x : ℝ => 1-(3:ℂ)^(-(x:ℂ))) (𝓝[>] (1:ℝ)) <| 𝓝 (2/3:ℂ) := by
    apply continuous_const.sub (Complex.continuous_ofReal.neg.const_cpow <| Or.inl <| by norm_num) |>.tendsto' 1 (2/3:ℂ) ?_ |>.mono_left nhdsWithin_le_nhds
    norm_num [Complex.cpow_neg]
  have h := heuler.mul <| NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT ActualEisensteinCubic.K
  change Tendsto (fun x : ℝ => (1-(3:ℂ)^(-(x:ℂ)))*
    (((x:ℂ)-1)*NumberField.dedekindZeta ActualEisensteinCubic.K (x:ℂ)))
      (𝓝[>] (1:ℝ)) <| 𝓝 unramifiedZetaResidue at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [unramifiedIdealZeta_eq_dedekindZeta (x:ℂ) <| by simpa only [Set.mem_Ioi,Complex.ofReal_re] using hx]
  ring

lemma cusp_volume_ne_zero : ((9*Real.sqrt 3/2:ℝ):ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  positivity

def constantArithmeticResidue : ℂ := unramifiedZetaResidue /
  (3*((9*Real.sqrt 3/2:ℝ):ℂ)*unramifiedIdealZeta 2)

lemma constantArithmeticResidue_ne_zero : constantArithmeticResidue ≠ 0 := by
  apply div_ne_zero unramifiedZetaResidue_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) cusp_volume_ne_zero)
    <| unramifiedIdealZeta_ne_zero 2 <| by norm_num

lemma tendsto_three_mul_sub_three_four_thirds :
    Tendsto (3*·-3) (𝓝[>] ((4:ℝ)/3)) (𝓝[>] (1:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply (continuous_const.mul continuous_id |>.sub continuous_const).tendsto' _ _ (by norm_num)
      |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Set.mem_Ioi] at hx ⊢
    linarith

theorem scatteringCoefficient_zero_oneSidedResidue :
    Tendsto (fun x : ℝ => ((x:ℂ)-(4/3:ℂ))*scatteringCoefficient (x:ℂ) 0)
      (𝓝[>] ((4:ℝ)/3)) <| 𝓝 constantArithmeticResidue := by
  have hn : Tendsto (fun x : ℝ => ((x:ℂ)-(4/3:ℂ))*unramifiedIdealZeta (3*(x:ℂ)-3))
      (𝓝[>] ((4:ℝ)/3)) <| 𝓝 <| unramifiedZetaResidue/3 := by
    convert unramifiedIdealZeta_oneSidedResidue.comp tendsto_three_mul_sub_three_four_thirds |>.div_const (3:ℂ) using 1
    ext x
    dsimp only [Function.comp_def]
    push_cast
    ring
  have harg : Tendsto (fun x : ℝ => 3*(x:ℂ)-2) (𝓝[>] ((4:ℝ)/3)) <| 𝓝 (2:ℂ) := by
    apply Complex.continuous_ofReal.const_mul 3 |>.sub continuous_const |>.tendsto' _ _ ?_ |>.mono_left
      nhdsWithin_le_nhds
    norm_num
  have hz := unramifiedIdealZeta_differentiableAt 2 (by norm_num) |>.continuousAt.tendsto.comp harg
  have hdn : Tendsto (fun x : ℝ => (3:ℂ)^(3*(x:ℂ)-3)-1)
      (𝓝[>] ((4:ℝ)/3)) <| 𝓝 (2:ℂ) := by
    apply Complex.continuous_ofReal.const_mul 3 |>.sub continuous_const |>.const_cpow
        (Or.inl <| by norm_num) |>.sub continuous_const |>.tendsto' _ _ ?_ |>.mono_left nhdsWithin_le_nhds
    norm_num
  have hp := hdn.inv₀ (by norm_num) |>.const_mul
    (2/((9*Real.sqrt 3/2:ℝ):ℂ)) |>.mul
      <| hn.div hz <| unramifiedIdealZeta_ne_zero 2 <| by norm_num
  rw [show 2/((9*Real.sqrt 3/2:ℝ):ℂ)*(2:ℂ)⁻¹*
      (unramifiedZetaResidue/3/unramifiedIdealZeta 2)=constantArithmeticResidue by
    unfold constantArithmeticResidue
    ring] at hp
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [scatteringCoefficient_zero_zeta (x:ℂ) <| by simpa only [Set.mem_Ioi,Complex.ofReal_re] using hx]
  dsimp only [Pi.div_apply,Function.comp_def]
  ring

end CubicEisenstein

namespace CanonicalQuadraticSieve
open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson UnrestrictedIdealReindex
open QuadraticSquarefreeKernel

variable (I J : Ideal O)

def dualSquarefreeLow (W : ℝ → ℂ) (t K : ℝ) : ℂ :=
  ∑' lengthScale : NonzeroIdeal, if 𝒩 (squarefreePart lengthScale.val) ≤ K then
    unrestrictedPairCharacter I J lengthScale.val * paperRadialFourier W (t * 𝒩 lengthScale.val) else 0

variable (hI : Admissible I) (hJ : Admissible J) (hray : columnRay I = columnRay J) (W : 𝒮ℂ)
  (t K : ℝ) (ht : 0 < t)
include ht

theorem dual_ideal_low_add_tail :
    (∑' lengthScale : NonzeroIdeal, unrestrictedPairCharacter I J lengthScale.val *
      paperRadialFourier W (t * 𝒩 lengthScale.val)) =
      dualSquarefreeLow I J W t K + dualSquarefreeTail I J W t K := by
  let F := fun lengthScale => unrestrictedPairCharacter I J lengthScale *
    paperRadialFourier W (t * 𝒩 lengthScale)
  have hs := canonical_pair_ideal_fourier_summable I J W t ht
  have hl : Summable fun lengthScale : NonzeroIdeal => if 𝒩 (squarefreePart lengthScale.val) ≤ K then F lengthScale.val else 0 :=
    hs.indicator _
  have hh : Summable fun lengthScale : NonzeroIdeal => if K < 𝒩 (squarefreePart lengthScale.val) then F lengthScale.val else 0 :=
    hs.indicator _
  have htail : (∑' lengthScale : NonzeroIdeal, if K < 𝒩 (squarefreePart lengthScale.val) then F lengthScale.val else 0) =
      dualSquarefreeTail I J W t K := by
    have hleft : (∑' lengthScale : NonzeroIdeal, if K < 𝒩 (squarefreePart lengthScale.val) then F lengthScale.val else 0) =
        ∑' lengthScale : Ideal O, ({lengthScale : Ideal O | lengthScale ≠ 0} : Set (Ideal O)).indicator
          (fun lengthScale => if K < 𝒩 (squarefreePart lengthScale) then F lengthScale else 0) lengthScale := tsum_subtype {lengthScale : Ideal O | lengthScale ≠ 0}
        fun lengthScale => if K < 𝒩 (squarefreePart lengthScale) then F lengthScale else 0
    have hright : (∑' lengthScale : {lengthScale : Ideal O // lengthScale ≠ 0 ∧ K < 𝒩 (squarefreePart lengthScale)}, F lengthScale.val) =
        ∑' lengthScale : Ideal O, ({lengthScale : Ideal O | lengthScale ≠ 0 ∧ K < 𝒩 (squarefreePart lengthScale)} : Set (Ideal O)).indicator F lengthScale :=
      tsum_subtype _ _
    change _ = ∑' lengthScale : {lengthScale : Ideal O // lengthScale ≠ 0 ∧ K < 𝒩 (squarefreePart lengthScale)}, F lengthScale.val
    rw [hleft, hright]
    apply tsum_congr
    intro lengthScale
    by_cases h0 : lengthScale = 0 <;> by_cases hK : K < 𝒩 (squarefreePart lengthScale) <;>
      simp [Set.indicator, h0, hK, F]
  rw [← htail, dualSquarefreeLow, ← hl.tsum_add hh]
  apply tsum_congr
  intro lengthScale
  by_cases hK : 𝒩 (squarefreePart lengthScale.val) ≤ K
  · simp only [hK, not_lt_of_ge hK, ite_true, ite_false, add_zero, F]
  · simp only [hK, lt_of_not_ge hK, ite_true, ite_false, zero_add, F]

include hI hJ hray in
theorem dualSquarefreeLow_principal :
    dualSquarefreeLow I J W t K =
      ∑' B : {B : Ideal O // Squarefree B}, if 𝒩 B.val ≤ K then
        unrestrictedPairCharacter I J B.val *
          dualPrincipalIdeal I J (quadraticTransformedSquareProfile W)
            (Real.sqrt <| 1 / (t * 𝒩 B.val)) else 0 := by
  let G : NonzeroIdeal → ℂ := fun lengthScale => if 𝒩 (squarefreePart lengthScale.val) ≤ K then
    unrestrictedPairCharacter I J lengthScale.val * paperRadialFourier W (t * 𝒩 lengthScale.val) else 0
  let F : NonzeroIdeal × {B : Ideal O // Squarefree B} → ℂ := fun p =>
    if 𝒩 p.2.val ≤ K then
      idealZeroMask I (idealGenerator p.1.val) * idealZeroMask J (idealGenerator p.1.val) *
      unrestrictedPairCharacter I J p.2.val * paperRadialFourier W
        (t * (𝒩 p.1.val ^ 2 * 𝒩 p.2.val)) else 0
  have hg : Summable G := canonical_pair_ideal_fourier_summable I J W t ht |>.indicator _
  have hterm (p : NonzeroIdeal × {B : Ideal O // Squarefree B}) : G (decompositionEquiv.symm p) = F p := by
    change (if 𝒩 (squarefreePart <| p.1.val ^ 2 * p.2.val) ≤ K then
      unrestrictedPairCharacter I J (p.1.val ^ 2 * p.2.val) *
        paperRadialFourier W (t * 𝒩 (p.1.val ^ 2 * p.2.val)) else 0) = F p
    rw [squarePart_mul_squarefree p.1.property p.2.property |>.2]
    by_cases hK : 𝒩 p.2.val ≤ K
    · simp only [hK, ite_true, F, unrestrictedPairCharacter_mul I J hI hJ hray,
        unrestrictedPairCharacter_square I J hI hJ hray, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
    · simp only [hK, ite_false, F]
  calc
    _ = ∑' p, F p := Eq.trans (decompositionEquiv.symm.tsum_eq G).symm <| tsum_congr hterm
    _ = ∑' B : {B : Ideal O // Squarefree B}, ∑' A : NonzeroIdeal, F (A, B) :=
      Eq.trans (Equiv.prodComm _ _ |>.tsum_eq fun p => F (p.2, p.1)) (decompositionEquiv.symm.summable_iff.mpr hg |>.congr hterm).prod_symm.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro B
      by_cases hK : 𝒩 B.val ≤ K
      · rw [ite_eq_left hK, dualPrincipalIdeal, ← tsum_mul_left]
        apply tsum_congr
        intro A
        have hB : 0 < 𝒩 B.val := by
          exact_mod_cast Nat.pos_iff_ne_zero.mpr fun h => B.property.ne_zero <| Ideal.absNorm_eq_zero_iff.mp h
        have harg : (𝒩 A.val / Real.sqrt (1 / (t * 𝒩 B.val))) ^ 2 =
            t * (𝒩 A.val ^ 2 * 𝒩 B.val) := by
          rw [div_pow, Real.sq_sqrt (one_div_pos.mpr <| mul_pos ht hB).le]
          field_simp
        simp only [F, ite_eq_left hK, quadraticTransformedSquareProfile_apply, harg]
        ring
      · simp only [F, ite_eq_right hK, tsum_zero]

end CanonicalQuadraticSieve
open Ideal

namespace CanonicalQuadraticSieve
open ConcretePrimeRowBridge EisensteinSchwartzPoisson

def squarefreeIdealRange (K : ℝ) : Finset <| Ideal O := idealsUpTo ⌊K⌋₊ |>.filter Squarefree

theorem mem_squarefreeIdealRange {K : ℝ} {I : Ideal O} :
    I ∈ squarefreeIdealRange K ↔ Squarefree I ∧ 𝒩 I ≤ K := by
  rw [squarefreeIdealRange, Finset.mem_filter, mem_idealsUpTo]
  constructor
  · rintro ⟨⟨hp, hN⟩, hs⟩
    refine ⟨hs, ?_⟩
    exact Nat.cast_le.mpr hN |>.trans <| Nat.floor_le <| by
      by_contra hn
      have hz : ⌊K⌋₊ = 0 := Nat.floor_eq_zero.mpr <| by linarith
      omega
  · rintro ⟨hs, hN⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr fun h => hs.ne_zero <| Ideal.absNorm_eq_zero_iff.mp h,
      Nat.le_floor hN⟩, hs⟩

theorem tsum_squarefree_norm_cutoff (K : ℝ) (f : Ideal O → ℂ) :
    (∑' B : {B : Ideal O // Squarefree B}, if 𝒩 B.val ≤ K then f B.val else 0) =
      ∑ B : squarefreeIdealRange K, f B.val := by
  let e : squarefreeIdealRange K → {B : Ideal O // Squarefree B} :=
    fun B => ⟨B.val, mem_squarefreeIdealRange.mp B.property |>.1⟩
  have he : Function.Injective e := by
    intro B C h
    apply Subtype.ext
    exact congrArg (fun D : {B : Ideal O // Squarefree B} => D.val) h
  let F : {B : Ideal O // Squarefree B} → ℂ := fun B =>
    if 𝒩 B.val ≤ K then f B.val else 0
  have hs : Function.support F ⊆ Set.range e := by
    intro B hB
    exact ⟨⟨B.val, mem_squarefreeIdealRange.mpr ⟨B.property, by
      by_contra hn
      exact hB <| ite_eq_right hn⟩⟩, Subtype.ext rfl⟩
  have ht := he.tsum_eq hs
  change (∑' B, F B) = _
  rw [← ht, tsum_fintype]
  apply Finset.sum_congr rfl
  intro B _
  exact ite_eq_left (mem_squarefreeIdealRange.mp B.property).2

theorem dualSquarefreeLow_principal_finite
    (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) (W : 𝒮ℂ) (t K : ℝ) (ht : 0 < t) :
    dualSquarefreeLow I J W t K =
      ∑ B : squarefreeIdealRange K, unrestrictedPairCharacter I J B.val *
        dualPrincipalIdeal I J (quadraticTransformedSquareProfile W)
          (Real.sqrt <| 1 / (t * 𝒩 B.val)) := by
  rw [dualSquarefreeLow_principal I J hI hJ hray W t K ht]
  exact tsum_squarefree_norm_cutoff K fun B => unrestrictedPairCharacter I J B *
    dualPrincipalIdeal I J (quadraticTransformedSquareProfile W)
      (Real.sqrt <| 1 / (t * 𝒩 B))

end CanonicalQuadraticSieve

namespace SecondPassArithmetic

section
open EisensteinSchwartzPoisson (paperRadialFourier)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) [MaximalSpans p]
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)

variable (F : Finset ι) (Ψ : O →* ℂ) (m c d : O) (H : Finset ι → ℂ)

def secondDiagonalMass : ℝ :=
  ∑ G ∈ F.powerset, ‖secondInputCoefficient p hg Ψ m c d H G‖ ^ 2 *
    ∏ i ∈ G, (1 - (1 : ℝ) / Ideal.absNorm ⟮p i⟯)

include hinj in

theorem truncatedSecondZero_eq_density
    (W : 𝒮ℂ) (Y : ℝ) (K : Finset ι → Finset ι → Finset O)
    (hzero : ∀ G ∈ F.powerset, ∀ E ∈ G.powerset, (0 : O) ∈ K G E) :
    truncatedSecondZero p hg F Ψ m c d H W Y K =
      (Y : ℂ) * paperRadialFourier W 0 * (secondDiagonalMass p hg F Ψ m c d H : ℂ) := by
  have hprime (i : ι) :=
    Ideal.prime_of_isPrime (NeZero.ne ⟮p i⟯) inferInstance
  unfold truncatedSecondZero secondDiagonalMass
  congr 1
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
  apply Finset.sum_congr rfl
  intro G hG
  have hd : (∑ E : G.powerset, if (0 : O) ∈ K G E.val then
      (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E.val, ⟮p i⟯ : ℂ) /
        (‖eisEmbedding <| primeSubsetGenerator (spans p) E.val‖ ^ 2 : ℝ)
      else 0) = ∏ i ∈ G, (1 - (1 : ℂ) / Ideal.absNorm ⟮p i⟯) := by
    have hi (E : G.powerset) := hzero G hG E.val E.property
    simp only [hi, ite_true, primeSubsetGenerator_norm_sq, Complex.ofReal_natCast]
    rw [Finset.sum_coe_sort (s := G.powerset) (f := fun E : Finset ι =>
      (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, ⟮p i⟯ : ℂ) /
        (Ideal.absNorm <| ∏ i ∈ E, ⟮p i⟯ : ℂ))]
    exact primeSubset_moebius_norm_sum _ hprime hinj G
  rw [hd]
  have hi : secondInputCoefficient p hg Ψ m c d H G =
      secondInputCoefficient p hg Ψ m c d (fun _ => 1) G * H G := by
    simp only [secondInputCoefficient, mul_one]
  have hh : star (H G) * H G = (‖H G‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hi, norm_mul, mul_pow, Complex.ofReal_mul]
  grind

omit [DecidableEq ι] in
theorem secondDiagonalMass_nonneg_le :
    0 ≤ secondDiagonalMass p hg F Ψ m c d H ∧
      secondDiagonalMass p hg F Ψ m c d H ≤
        ∑ G ∈ F.powerset, ‖secondInputCoefficient p hg Ψ m c d H G‖ ^ 2 := by
  constructor
  · exact Finset.sum_nonneg fun G hG => mul_nonneg (sq_nonneg _)
      (primeDensity_nonneg_le_one (spans p) G).1
  · apply Finset.sum_le_sum
    intro G hG
    exact mul_le_of_le_one_right (sq_nonneg _)
      (primeDensity_nonneg_le_one (spans p) G).2

include hinj in

theorem truncatedSecondZero_norm_le
    (W : 𝒮ℂ) (Y : ℝ) (K : Finset ι → Finset ι → Finset O)
    (hzero : ∀ G ∈ F.powerset, ∀ E ∈ G.powerset, (0 : O) ∈ K G E) :
    ‖truncatedSecondZero p hg F Ψ m c d H W Y K‖ ≤
      |Y| * ‖paperRadialFourier W 0‖ *
        ∑ G ∈ F.powerset, ‖secondInputCoefficient p hg Ψ m c d H G‖ ^ 2 := by
  rw [truncatedSecondZero_eq_density p hg hinj F Ψ m c d H W Y K hzero,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_of_nonneg (secondDiagonalMass_nonneg_le p hg F Ψ m c d H).1]
  exact mul_le_mul_of_nonneg_left (secondDiagonalMass_nonneg_le p hg F Ψ m c d H).2
    <| mul_nonneg (abs_nonneg _) <| norm_nonneg _

end

section

section
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

def secondDyadicSector
    (F : Finset ι) (K : Finset ι → Finset ι → Finset O) (R : Finset ι)
    (label : Finset ι → SecondExpansionData ι → κ) (j : κ) : Finset <| SecondExpansionData ι :=
  secondExpansionSector F (fun G E => K G E |>.erase 0) R |>.filter fun x => label R x = j

theorem sum_secondDyadicSector [Fintype κ]
    (F : Finset ι) (K : Finset ι → Finset ι → Finset O) (R : Finset ι)
    (label : Finset ι → SecondExpansionData ι → κ) (H : SecondExpansionData ι → ℂ) :
    (∑ j : κ, ∑ x ∈ secondDyadicSector F K R label j, H x) =
      ∑ x ∈ secondExpansionSector F (fun G E => K G E |>.erase 0) R, H x := by
  simp only [secondDyadicSector, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp

end
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)

theorem truncatedSecondSource_eq_zero_add_dyadic
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (F : Finset ι) (Ψ : O →* ℂ) (m c d : O) (H : Finset ι → ℂ)
    (W : 𝒮ℂ) (Y : ℝ) (K : Finset ι → Finset ι → Finset O)
    (label : Finset ι → SecondExpansionData ι → κ) :
    truncatedSecondSource p hp hg hinj F Ψ m c d H W Y K =
      truncatedSecondZero p hg F Ψ m c d H W Y K +
      ∑ z : SecondRayIndex, ∑ R ∈ F.powerset, ∑ j : κ,
        secondExpansionSource p hp hcop hg F Ψ m c d z
          (secondDyadicSector F K R label j) H H W Y := by
  rw [truncatedSecondSource_eq_nonzero_add_zero, add_comm,
    truncatedSecondSource_eq_fixed_sectors p hp hcop hg hinj hc hpr]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro R hR
  simp only [secondExpansionSource, sum_secondDyadicSector]

end

end SecondPassArithmetic

end OAI
