module

public import OAI.NumberTheory.DirichletL.Descent.FirstFamilySource
public import OAI.NumberTheory.DirichletL.Descent.FirstUnequalEnergy

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels JointLogSeparation MeasureTheory

open scoped SchwartzMap

noncomputable section

variable {ι κ : Type*} [DecidableEq ι]
  (p : ι → Eis) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

theorem actual_first_family_two_energies (hp : ∀ i,p i ≠ 0)
    (source : Finset κ) (F) (selector C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
    (W₁ W₂ ω₁ ω₂) (Φ) (V)
    (A₁ A₂ C R : κ → ℝ) (K L) (d h : κ → Eis) (s)
    (hpos : ∀ x∈source,0 < A₁ x ∧ 0 < A₂ x ∧ 0 < C x ∧ 0 < R x ∧ d x ≠ 0 ∧ h x ≠ 0)
    (hs : ∀ i,0 < s i) (density) (hDensity : Integrable density)
    (hsep : ∀ y,
      Real.exp (-(9/2)*L) *firstPoissonProfile W₁ W₂ Φ V
        (K*s 6/(s 3*s 4* s 5 ^2*s 7*s 8)) y =
      ∫ z : Frequency × (Fin 9 → ℝ),density z*
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope y z.1 z.2)
    (hω₁ : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      W₁ (A₁ x*C x*primeProductNorm p j.2.1*primeProductNorm p j.2.2.1/(s 0*s 2*s 5*s 7)) ≠ 0 →
      ω₁ (primeProductNorm p j.2.2.1/s 7) = 1)
    (hω₂ : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      W₂ (A₂ x*C x*primeProductNorm p j.2.1*primeProductNorm p j.2.2.2/(s 1*s 2*s 5*s 8)) ≠ 0 →
      ω₂ (primeProductNorm p j.2.2.2/s 8) = 1)
    (hcut : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      ω₁ (primeProductNorm p j.2.2.1/s 7) ≠ 0 → ω₂ (primeProductNorm p j.2.2.2/s 8) ≠ 0 →
      ∀ i,V i (firstRelativeLog (firstCommonNorms p (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) j) s i) = 1)
    (J) (B₁ B₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hWeighted : Integrable (fun z =>
      tripleHeight J z.1*coordinateHeight J z.2*‖density z‖))
    (hleft : ∀ z : Frequency × (Fin 9 → ℝ),
      firstFamilyEnergy p hg source F selector C₁ w true ω₁ (s 7)
        (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7) h ≤
        B₁*(tripleHeight J z.1*coordinateHeight J z.2))
    (hright : ∀ z : Frequency × (Fin 9 → ℝ),
      firstFamilyEnergy p hg source F selector C₂ w false ω₂ (s 8)
        (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8) h ≤
        B₂*(tripleHeight J z.1*coordinateHeight J z.2)) :
    ‖firstFamilyPhysicalRows p hg source F selector C₁ C₂ w W₁ W₂ Φ A₁ A₂ C R K d h s‖ ≤
      Real.exp ((9/2:ℝ)*L)/firstRootScale s *
        (Real.sqrt B₁*Real.sqrt B₂ *∫ z : Frequency × (Fin 9 → ℝ),tripleHeight J z.1*coordinateHeight J z.2*‖density z‖) := by
  have hn := congrArg norm (show (Real.exp (-(9/2:ℝ)*L):ℂ)*firstFamilyPhysicalRows p hg source F selector C₁ C₂ w W₁ W₂ Φ A₁ A₂ C R K d h s = (firstRootScale s:ℂ)⁻¹*∫ z : Frequency × (Fin 9 → ℝ),density z* firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z by
      have hb (x : κ) (hx : x∈source) := by
          apply first_block_normalized_density p hg F (selector x) (C₁ x) (C₂ x) _ _ ω₁ ω₂ Φ (A₁ x) (A₂ x) (C x) (R x) K (d x) (h x) s density hDensity
          intro j hj hn
          exact first_fresh_physical_profile W₁ W₂ ω₁ ω₂ Φ V s
            _ hs
            (by
                intro i
                fin_cases i <;> simp only [firstCommonNorms]
                · exact (hpos x hx).1
                · exact (hpos x hx).2.1
                · exact (hpos x hx).2.2.1
                · exact sq_pos_of_pos (norm_pos_iff.mpr (ConcreteTraceCRT.eisEmbedding_ne_zero ((hpos x hx).2.2.2.2.1)))
                · exact (hpos x hx).2.2.2.1
                · exact primeProductNorm_pos p hp _
                · exact sq_pos_of_pos (norm_pos_iff.mpr (ConcreteTraceCRT.eisEmbedding_ne_zero ((hpos x hx).2.2.2.2.2)))
                · exact primeProductNorm_pos p hp _
                · exact primeProductNorm_pos p hp _) K density
            _ hsep
            (by simpa [firstCommonNorms] using (hω₁ x hx) j hj hn)
            (by simpa [firstCommonNorms] using (hω₂ x hx) j hj hn)
            (by simpa [firstCommonNorms] using (hcut x hx) j hj hn)
      rw [← show ∑ x∈source,w x*∫ z : Frequency × (Fin 9 → ℝ),density z* firstBlockedSeparatedRow p hg F (selector x) (C₁ x) (C₂ x) ω₁ ω₂ (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) s z = ∫ z : Frequency × (Fin 9 → ℝ),density z* firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z by
          simp only [←integral_const_mul]
          rw [←integral_finsetSum source (fun x hx =>
            (integrable_first_block_density p hg F _ _ _ ω₁ ω₂
              _ _ _ _ _ _ s density hDensity).const_mul (w x))]
          apply integral_congr_ae
          filter_upwards with z
          simp only [firstFamilySeparatedRow,Finset.mul_sum]
          grind]
      simp only [firstFamilyPhysicalRows,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      calc
        _ = w x*(Real.exp (-(9/2)*L) *firstBlockedPhysicalRows p hg F (selector x) (C₁ x) (C₂ x)
          (fun y => W₁ _) (fun y => W₂ _)
          Φ (A₁ x) (A₂ x) (C x) (R x) K (d x) (h x)) := by ring
        _ = _ := by rw [hb x hx]; ring)
  conv_lhs at hn => rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  conv_rhs at hn => rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (firstRootScale_pos s hs)]
  have hn' := congrArg (fun a => Real.exp (9/2 *L)*a) hn
  rw [←mul_assoc,show Real.exp (9/2 *L)*Real.exp (-(9/2)*L) = 1 by
      rw [←Real.exp_add]
      ring_nf
      exact Real.exp_zero,one_mul, ←mul_assoc,←div_eq_mul_inv] at hn'
  rw [hn']
  exact mul_le_mul_of_nonneg_left (by
      have hb (z : Frequency × (Fin 9 → ℝ)) :
          ‖firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z‖ ≤
          Real.sqrt B₁*Real.sqrt B₂ *(tripleHeight J z.1*coordinateHeight J z.2) := by
        apply (first_family_cauchy p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z).trans
        apply (mul_le_mul (Real.sqrt_le_sqrt (hleft z)) (Real.sqrt_le_sqrt (hright z))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        rw [Real.sqrt_mul hB₁,Real.sqrt_mul hB₂]
        calc
          _= Real.sqrt B₁*Real.sqrt B₂ * Real.sqrt (tripleHeight J z.1*coordinateHeight J z.2) ^2:=by ring
          _= _:=by rw [Real.sq_sqrt];unfold tripleHeight coordinateHeight;positivity
      calc
        _ ≤ _ := by
          apply norm_integral_le_of_norm_le (hWeighted.const_mul _)
          filter_upwards with z
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)).trans_eq (by ring)
        _ = _ := integral_const_mul _ _) (by have := firstRootScale_pos s hs; positivity)
