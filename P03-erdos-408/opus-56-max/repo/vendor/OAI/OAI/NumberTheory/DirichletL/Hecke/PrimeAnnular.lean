module

public import OAI.NumberTheory.DirichletL.Hecke.PrimePowers
public import OAI.NumberTheory.DirichletL.PrimeLogProfile

@[expose] public noncomputable section

namespace OAI

open Set

open scoped Classical

namespace SevenEighths.HeckePrimeAnnular

open HeckeFamily HeckeDyadic ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

def annulusSet (b D : ℝ) : Finset (Ideal O) := idealsUpTo ⌊max 1 b*D⌋₊

def annularWeight (W : ℝ→ℂ) (D σ freq : ℝ) (I : Ideal O)  :=
  W (I.absNorm /D)* (I.absNorm /D : ℝ) ^(-shift σ freq)

def primePolynomial (χ) (W) (b D σ freq)  :=
  D ^(-(1/2 : ℂ))*∑ I∈(annulusSet b D).filter Prime,
    idealCoeff χ I*annularWeight W D σ freq I

section
variable (W : ℝ→ℂ)

theorem annular_support (a b D) (ha : 0<a) (hD : 0<D)
    (hWs : Function.support W⊆Icc a b) (I)
    (hw : W (I.absNorm /D)≠0) : I∈annulusSet b D := by
  have hs := hWs hw
  apply mem_idealsUpTo.mpr
  constructor
  · have hnorm : 0<(I.absNorm : ℝ) := by
      grind
    exact_mod_cast hnorm
  · exact Nat.le_floor (((div_le_iff₀ hD).mp hs.2).trans (mul_le_mul_of_nonneg_right (le_max_right 1 b) hD.le))

theorem fixed_profile_norm_bound (hW : Continuous W)
    (a b lo hi : ℝ) (ha : 0<a) :
    ∃ B : ℝ, 0<B ∧ ∀ σ∈Icc lo hi, ∀ y∈Icc a b, ‖W y‖*y^(-σ)≤B := by
  let K : Set (ℝ×ℝ) := Icc lo hi ×ˢ Icc a b
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image (show ContinuousOn (fun p => ‖W p.2‖*p.2^(-p.1)) K by
      apply (hW.comp continuous_snd).norm.continuousOn.mul
      exact continuous_snd.continuousOn.rpow continuous_fst.neg.continuousOn
        (fun p hp => Or.inl (ne_of_gt (ha.trans_le hp.2.1))))
  refine ⟨|M|+1,by positivity,?_⟩
  intro σ hσ y hy
  exact (hM (Set.mem_image_of_mem _ (show (σ,y)∈K from ⟨hσ,hy⟩))).trans
    (by grind)

end

theorem extraction_bound (ε : ℝ) (hε : 0<ε) :
    ∃ C, 0<C ∧ ∀ χ W a b D σ freq B,
      0<a → 1≤D → Function.support W⊆Icc a b →
      2*(|Real.log a|+|Real.log b|)+1≤Real.log D → 0≤B →
      (∀ y∈Icc a b, ‖W y‖*y^(-σ)≤B) →
      ‖HeckePrimeDyadic.polynomial χ (PrimeLogProfile.profile W (1/Real.log D)) D σ freq -
        primePolynomial χ W b D σ freq‖≤
        C* max 1 b ^((1/2 : ℝ)+ε)*D^ε*B := by
  obtain ⟨C,hC,herr⟩ := show ∃ C : ℝ, 0<C ∧ ∀ (χ : Character) (S : Finset (Ideal OAI.SevenEighths.HeckeFamily.O)) (f : Ideal OAI.SevenEighths.HeckeFamily.O→ℂ) (X B : ℝ), 1≤X → 0≤B → (∀ I∈S, (I.absNorm : ℝ)≤X) → (∀ I∈S, ‖f I‖≤B) → ‖ ∑ I∈S, (OAI.SevenEighths.HeckePrimePowers.logWeight I : ℂ)*idealCoeff χ I*f I - (∑ I∈S.filter Prime, idealCoeff χ I*f I)‖ ≤ C*X^(1/2+ε)*B by
      obtain ⟨C,hC,hcount⟩ := CompletedGauss.powerful_ideal_count ε hε
      refine ⟨C,hC,?_⟩
      intro χ S f X B hX hB hnorm hf
      rw [OAI.SevenEighths.HeckePrimePowers.sum_prime_extraction]
      let A := S.filter (fun I => IsPrimePow I ∧ ¬Prime I)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _I∈A, B := by
          apply Finset.sum_le_sum
          intro I hI
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (OAI.SevenEighths.HeckePrimePowers.logWeight_nonneg _)]
          have hcoeff : OAI.SevenEighths.HeckePrimePowers.logWeight I*‖idealCoeff χ I‖≤1 :=
            (mul_le_of_le_one_right (OAI.SevenEighths.HeckePrimePowers.logWeight_nonneg I) (idealCoeff_norm_le_one χ I)).trans
              (by
                  by_cases hlog : Real.log (Ideal.absNorm I)=0
                  · simp [OAI.SevenEighths.HeckePrimePowers.logWeight,hlog]
                  · apply (div_le_one (lt_of_le_of_ne (Real.log_natCast_nonneg _) (Ne.symm hlog))).mpr
                    exact IdealLogDerivative.value_le_log_norm I)
          exact (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans
            (by grind)
        _ = _ := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (show A.card≤C*X^(1/2+ε) by grind [OAI.SevenEighths.HeckePrimePowers.nonprime_primePow_powerful]) hB
  refine ⟨C,hC,?_⟩
  intro χ W a b D σ freq B ha hD hWs hlarge hB hWbound
  have hDp := lt_of_lt_of_le zero_lt_one hD
  have hnorm (I : Ideal O) (hI : I∈annulusSet b D) : I.absNorm≤max 1 b*D := by
    exact (Nat.cast_le.mpr (mem_idealsUpTo.mp hI).2).trans
      (Nat.floor_le (by positivity))
  have hw (I : Ideal O) (_hI : I∈annulusSet b D) : ‖annularWeight W D σ freq I‖≤B := by
    by_cases hz : W ((I.absNorm : ℝ)/D)=0
    · simpa [annularWeight,hz] using hB
    · have hs := hWs hz
      rw [annularWeight,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hs.1)]
      simpa  using hWbound _ hs
  have hb := herr χ _ _ _ B
    (hD.trans (le_mul_of_one_le_left hDp.le (le_max_left _ _))) hB hnorm hw
  rw [show HeckePrimeDyadic.polynomial χ (PrimeLogProfile.profile W (1/Real.log D)) D σ freq = (D : ℂ)^(-(1/2 : ℂ))*∑ I∈annulusSet b D, (HeckePrimePowers.logWeight I : ℂ)*idealCoeff χ I*annularWeight W D σ freq I by
      rw [show OAI.SevenEighths.PrimeLogProfile.profile W (1/Real.log D) = fun y => W y / (Real.log (D*y) : ℂ) by
          funext y
          by_cases hy : W y=0
          · simp [OAI.SevenEighths.PrimeLogProfile.profile,hy]
          have hs := hWs hy
          have hyp := ha.trans_le hs.1
          have hlogs : |Real.log y|≤|Real.log a|+|Real.log b| := by
            apply abs_le.mpr
            constructor
            · have h := Real.log_le_log ha hs.1
              grind
            · have h := Real.log_le_log hyp hs.2
              grind
          have hp : 0<Real.log D := by grind
          rw [OAI.SevenEighths.PrimeLogProfile.profile,OAI.SevenEighths.PrimeLogProfile.safeInverse_eq (1+ 1/Real.log D *Real.log y)
                ((show 1/2≤1+ 1/Real.log D *Real.log y by
                    rw [show 1+ 1/Real.log D *Real.log y = (Real.log D+Real.log y)/Real.log D by field_simp]
                    apply (le_div_iff₀ hp).mpr
                    grind).trans (le_abs_self _)),Real.log_mul (ne_of_gt hDp) (ne_of_gt hyp)]
          push_cast
          have hn : (Real.log D : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hp.ne'
          grind]
      unfold HeckePrimeDyadic.polynomial
      congr 1
      rw [show HeckePrimeDyadic.summand χ (fun y => W y/ Real.log (D*y)) D σ freq = fun I => HeckePrimePowers.logWeight I.val * idealCoeff χ I.val*annularWeight W D σ freq I.val by
          funext I
          unfold HeckePrimeDyadic.summand HeckePrimeDyadic.coefficient annularWeight
          dsimp only [HeckePrimePowers.logWeight, HeckeDyadic.norm]
          rw [mul_div_cancel₀ _ hDp.ne']
          simp only [Complex.ofReal_div]
          ring]
      calc
        _ = ∑' I : Ideal O, HeckePrimePowers.logWeight I *idealCoeff χ I*annularWeight W D σ freq I := by
          apply tsum_subtype_eq_of_support_subset (s := {I : Ideal O | I≠0})
            (f := fun I => HeckePrimePowers.logWeight I *idealCoeff χ I*annularWeight W D σ freq I)
          intro I hI hzero
          subst I
          exact hI (by grind)
        _ = _ := by
          apply tsum_eq_sum
          intro I hI
          simp [annularWeight,show W (I.absNorm/D)=0 by grind [annular_support]],
    primePolynomial,←mul_sub,norm_mul,show ‖(D : ℂ)^(-(1/2 : ℂ))‖=D^(-(1/2 : ℝ)) by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hDp]
        norm_num]
  calc
    _ ≤ D^(-(1/2 : ℝ))*(C*(max 1 b*D)^(1/2+ε)*B) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0≤max 1 b) hDp.le]
      have he : D^(-(1/2 : ℝ))*D^(1/2+ε)=D^ε := by
        rw [←Real.rpow_add hDp]
        congr 1
        ring
      grind
