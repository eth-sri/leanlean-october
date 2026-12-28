module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawInitialGates
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.DetectorDictionaryInverseRawInitialEnergy

open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseInitialConjugateEnergy InverseInitialRawDictionary InverseInitialExcludedEnergy DetectorDictionaryInverseRawInitialGates CanonicalQuadraticSieve ActualEisensteinCubic IdealMobiusDivisorSum CanonicalRowCompletion

local notation "O"=>HeckeFamily.O

def initialFunction (data:RowData)(W:ℝ→ℂ)(H b Btree cap D sigma freq:ℝ)(j:Ideal O):O→ℂ:=
  originalTotalPolynomial
    (InitialMeanSquare.outsideSquarefreeIdeals (excluded data) (completeCutoff H b Btree cap))
    1 (idealCoeff (deletedBase data)).toMonoidHom (fun _=>1)
    (twistedProfile W sigma freq) H (Real.logb H (D/ j.absNorm)) 0

theorem raw_rows_le_initial
    (Φ)(hΦ:∀x,0≤(Φ x).re)(hone:∀x∈Set.Icc 0 1,Φ x=1)
    (data)(W)(H D c b Btree cap sigma freq:ℝ)
    (hH:1<H)(hD:1≤D)(hc:0<c)(hcapacity:D^(1+c)≤H)(hb:0≤b)
    (hW:∀x,W x≠0→x≤b)
    (rows)(hrows:∀u∈rows, (Ideal.span {u.val}).absNorm ≤H):
    ∑u∈rows,‖polynomial (data.character u) true W D sigma freq‖^2 ≤
      (idealDivisors (∏P∈excluded data,P)).card *
        ∑j∈idealDivisors (∏P∈excluded data,P),
          smoothedEnergy Φ H (initialFunction data W H b Btree cap D sigma freq j) := by
  have hd:=marked_family rows data.character (excluded data)
    (reflectionExcludedPrimes_prime (basePeriod data)) W D sigma freq b
    (zero_lt_one.trans_le hD) hW (fun _=>1) (fun _=>1) (by intros;norm_num)
  simp only [mul_one,one_mul] at hd
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro j hj
  let F:=InitialMeanSquare.outsideSquarefreeIdeals (excluded data) (completeCutoff H b Btree cap)
  let f:=initialFunction data W H b Btree cap D sigma freq j
  have he (u:NonzeroElement)(hu:u∈rows):
      ‖polynomial ((data.character u).excludePrimes (excluded data)
        (reflectionExcludedPrimes_prime (basePeriod data))) true W (D/j.absNorm) sigma freq‖^2=
        radialWeight Φ H u.val*‖f u.val‖^2:=by
    rw [(show Btree*H^(cap+1)≤(completeCutoff H b Btree cap:ℝ) ∧ ∀j∈idealDivisors (∏P∈excluded data,P),∀u:NonzeroElement,∀sigma freq:ℝ, polynomial ((data.character u).excludePrimes (excluded data) (reflectionExcludedPrimes_prime (basePeriod data))) true W (D/(j.absNorm:ℝ)) sigma freq= InverseInitialConjugateEnergy.originalTotalPolynomial (InitialMeanSquare.outsideSquarefreeIdeals (excluded data) (completeCutoff H b Btree cap)) 1 (idealCoeff (deletedBase data)).toMonoidHom (fun _=>1) (twistedProfile W sigma freq) H (Real.logb H (D/(j.absNorm:ℝ))) 0 u.val by
        refine ⟨completeCutoff_tree _ _ _ _,?_⟩
        intro j hj u sigma freq
        have hn:= (excluded_divisor_norm data j hj).1
        have hH0:0<H:=zero_lt_one.trans hH
        have hD0:0<D:=zero_lt_one.trans_le hD
        have hn0:0<(j.absNorm:ℝ):=zero_lt_one.trans_le hn
        have hex:=Real.rpow_logb hH0 hH.ne' (div_pos hD0 hn0)
        obtain ⟨_,hr,_,heD⟩:=OAI.SevenEighths.DetectorDictionaryInverseRawGeometry.raw_log_capacity H D c hH hD hc hcapacity
        have hDH:D≤H:=by
          calc
            D=H^ Real.logb H D :=heD.symm
            _≤H^1:=Real.rpow_le_rpow_of_exponent_le hH.le
              (by linarith [(OAI.SevenEighths.DetectorDictionaryInverseRawGeometry.capacityGap_pos c hc).le])
            _=H:=Real.rpow_one _
        simpa only [hex] using deleted_row_complete_polynomial data u W H
          _ sigma freq b hH0 hW _ (show b*H^ Real.logb H (D/j.absNorm) ≤ (completeCutoff H b Btree cap:ℝ) by grind [completeCutoff_columns])).2 j hj u sigma freq]
    change ‖f u.val‖^2=(Φ _).re*‖f u.val‖^2
    rw [hone _ (by
        refine ⟨div_nonneg (sq_nonneg _) (zero_lt_one.trans hH).le,?_⟩
        apply (div_le_one (zero_lt_one.trans hH)).mpr
        rw [eisEmbedding_norm_sq_eq_absNorm_span]
        grind),Complex.one_re,one_mul]
  calc
    _=_:=Finset.sum_congr rfl he
    _=∑u∈rows.image Subtype.val,radialWeight Φ H u*‖f u‖^2:=by
      simp
    _≤_:=((original_smoothed_overlap_triangle F (by
        refine ⟨one_ne_zero,squarefree_one,?_⟩
        simp only [UniqueFactorizationMonoid.normalizedFactors_one,Multiset.notMem_zero,false_implies,forall_const])
          (fun I hI _=>admissible_supported ((InitialMeanSquare.outsideSquarefree_admissible _ _
                (reflectionExcludedPrimes_bad (basePeriod data))) I hI))
          (idealCoeff (deletedBase data)).toMonoidHom (fun _=>1) (twistedProfile W sigma freq)
          (zero_lt_one.trans hH) (Real.logb H (D/j.absNorm)) 0 (fun _=>0)
          Φ (fun x _=>hΦ x) (zero_lt_one.trans hH)).1).sum_le_tsum _
      (fun u _=>mul_nonneg (hΦ _) (sq_nonneg _))
    _=_:=rfl
