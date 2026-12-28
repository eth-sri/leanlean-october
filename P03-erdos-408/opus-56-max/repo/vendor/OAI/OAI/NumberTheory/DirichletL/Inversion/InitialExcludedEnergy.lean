module

public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedPolynomial

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialExcludedEnergy

open HeckeFamily HeckeDyadic InverseInitialExcludedPolynomial IdealMobiusDivisorSum UniqueFactorizationMonoid

local notation "O"=>HeckeFamily.O

section
variable (χ : Character)

def deletionWeight(j) :=
  moebius j *idealCoeff χ j* j.absNorm ^(-(1/2:ℂ))

theorem deletionWeight_norm_le_one{j }(hj:j≠0):
    ‖deletionWeight χ j‖≤1 := by
  have hn:1≤(j.absNorm:ℝ):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj)
  have hp:0<(j.absNorm:ℝ):=lt_of_lt_of_le zero_lt_one hn
  have hw:‖(j.absNorm:ℂ)^(-(1/2:ℂ))‖≤1:=by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp]
    apply Real.rpow_le_one_of_one_le_of_nonpos hn
    norm_num
  dsimp [deletionWeight]
  rw [norm_mul,norm_mul]
  calc
    _≤_:=mul_le_mul
      (by simpa  using (mul_le_mul (CubicEisenstein.norm_ideal_moebius_le_one j)
        (idealCoeff_norm_le_one χ j) (norm_nonneg _) zero_le_one)) hw
      (norm_nonneg _) (by positivity)
    _=1:=one_mul _

theorem marked_pointwise(S:Finset (Ideal O))(hS:∀P∈S,Prime P)
    (W)(X σ t b)(hX:0<X)(hW:∀x,W x≠0→x≤b)(mark):
    ‖polynomial χ true W X σ t*mark‖^2≤
    (idealDivisors (∏P∈S,P)).card *
      ∑j∈idealDivisors (∏P∈S,P),
        ‖polynomial (χ.excludePrimes S hS) true W (X/ j.absNorm) σ t*mark‖^2 := by
  rw [show polynomial χ true W X σ t= ∑j∈idealDivisors (∏P∈S,P), (moebius j:ℂ)*idealCoeff χ j*(j.absNorm:ℂ)^(-(1/2:ℂ)) * polynomial (χ.excludePrimes S hS) true W (X/(j.absNorm:ℝ)) σ t by
      let A:=ConcretePrimeRowBridge.idealsUpTo ⌈X*b⌉₊
      let V:ℝ→ℂ:=fun x=>W x*x^(-shift σ t)
      have hc:∀I:Ideal O,I≠0→W (I.absNorm/X)≠0→I∈A:=
        InverseInitialRawDictionary.finite_source_cover W X b hX hW
      have hcv:∀I:Ideal O,I≠0→V (I.absNorm/X)≠0→I∈A:=by
        grind
      rw [OAI.SevenEighths.HeckeDetectorDyadicBridge.polynomial_eq_finite χ true W X σ t A hc, show ∑I∈A,coefficient χ true I*W _* (I.absNorm/X:ℝ)^(-shift σ t) = ∑I∈A, moebius I *idealCoeff χ I*V _ by
          apply Finset.sum_congr rfl
          intro I hi
          simp only [coefficient,ite_true,V]
          ring, show ∑I∈A,(moebius I:ℂ)*idealCoeff χ I*V ((I.absNorm:ℝ)/X) = ∑j∈idealDivisors (∏P∈S,P), (moebius j:ℂ)*idealCoeff χ j * ∑'c:Ideal O,(moebius c:ℂ)*idealCoeff (χ.excludePrimes S hS) c* V ((c.absNorm:ℝ)/(X/(j.absNorm:ℝ))) by
              have he:=OAI.SevenEighths.InverseInitialExcludedSource.polynomial_decomposition A (prime_product_squarefree S hS)
                (idealCoeff χ).toMonoidHom (fun _=>1) V X
              simp only [mul_one] at he
              trans ∑j∈idealDivisors (∏P∈S,P), (moebius j:ℂ)*idealCoeff χ j *
                ∑c∈OAI.SevenEighths.InverseInitialExcludedSource.columns A (∏P∈S,P) j,(moebius c:ℂ)*idealCoeff χ c*
                  V (c.absNorm/(X/j.absNorm))
              · exact he
              apply Finset.sum_congr rfl
              intro j hj
              rw [show ∑c∈OAI.SevenEighths.InverseInitialExcludedSource.columns A (∏P∈S,P) j,(moebius c:ℂ)*idealCoeff χ c* V ((c.absNorm:ℝ)/(X/(j.absNorm:ℝ))) = ∑'c:Ideal O,(moebius c:ℂ)*idealCoeff (χ.excludePrimes S hS) c* V ((c.absNorm:ℝ)/(X/(j.absNorm:ℝ))) by
                  have hj := ((mem_idealDivisors (prime_product_squarefree S hS).ne_zero).mp hj)
                  have hP:=prime_product_squarefree S hS
                  symm
                  calc
                    _ = _ := by
                      apply tsum_eq_sum
                      intro c hc
                      by_cases hcs:Squarefree c
                      · by_cases hcp:IsCoprime c (∏P∈S,P)
                        · have hw:V (c.absNorm/(X/j.absNorm))=0:=by
                            by_contra hw
                            apply hc
                            apply (OAI.SevenEighths.InverseInitialExcludedSource.mem_columns hP hj).mpr
                            refine ⟨hcs,hcp,hcv _ (mul_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hj) hcs.ne_zero) ?_⟩
                            rwa [OAI.SevenEighths.InverseInitialExcludedSource.cutoff_argument]
                          grind
                        · rw [deleted_coefficient_product,ite_eq_right hcp,mul_zero,zero_mul]
                      · rw [moebius_of_not_squarefree hcs,Int.cast_zero,zero_mul,zero_mul]
                    _ = _ := by
                      apply Finset.sum_congr rfl
                      intro c hc
                      rw [deleted_coefficient_product,ite_eq_left ((OAI.SevenEighths.InverseInitialExcludedSource.mem_columns hP hj).mp hc).2.1]],Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [polynomial_all_ideals]
      have hn:=scale_normalization X j.absNorm hX (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (ne_zero_of_dvd_ne_zero (prime_product_squarefree S hS).ne_zero ((mem_idealDivisors (prime_product_squarefree S hS).ne_zero).mp hj))))
      simp only [Complex.ofReal_natCast] at hn
      grind,Finset.sum_mul]
  have hh:=Finset.sum_mul_sq_le_sq_mul_sq (idealDivisors (∏P∈S,P))
    (fun _=>1) (fun j=>‖polynomial (χ.excludePrimes S hS) true W (X/j.absNorm) σ t*mark‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))).mpr (by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j hj
      change ‖deletionWeight χ j*polynomial _ _ _ _ _ _*mark‖≤_
      rw [mul_assoc,norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      apply deletionWeight_norm_le_one χ
      exact ne_zero_of_dvd_ne_zero (prime_product_squarefree S hS).ne_zero
        ((mem_idealDivisors (prime_product_squarefree S hS).ne_zero).mp hj)) |>.trans
    hh

end

theorem marked_family {ι }(rows)(χ:ι→Character)
    (S:Finset (Ideal O))(hS:∀P∈S,Prime P)(W)(X σ t b)
    (hX:0<X)(hW:∀x,W x≠0→x≤b)(mark:ι→ℂ)(weight:ι→ℝ)
    (hw:∀u∈rows,0≤weight u):
    ∑u∈rows,weight u*‖polynomial (χ u) true W X σ t*mark u‖^2 ≤
      ((idealDivisors (∏P∈S,P)).card:ℝ)*
      ∑j∈idealDivisors (∏P∈S,P),∑u∈rows,weight u*
        ‖polynomial ((χ u).excludePrimes S hS) true W (X/(j.absNorm:ℝ)) σ t*mark u‖^2 := by
  calc
    _≤_:=by
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_left (marked_pointwise _ S hS W X σ t b hX hW _) (hw u hu)
    _=_:=by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      grind
