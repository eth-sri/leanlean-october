module

public import OAI.NumberTheory.DirichletL.CubicSieve.NormalizedMass

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField RingOfIntegers Set

open scoped Topology SchwartzMap Classical ContDiff

namespace CompletedGauss

section

open LocalReflectionBrackets

section
variable (P : Ideal O) [P.IsMaximal]

def reflectedLocalPiece (hg : lambda∉P)
    (j) (e) (n b)  :=
  if j=4 then exceptionalPiece P e n b
  else if e=0 then bracket (actualSextic P hg) j (Ideal.Quotient.mk P (n*b^3)) else 0

def reflectedLocalSize (j) (e : Fin 3)  :=
  if j=4 then if e=0 then (rootCard (O ⧸ P))⁻¹ else rootCard (O ⧸ P)
  else if j=0 then (rootCard (O ⧸ P))⁻¹ else 1

end

def reflectedBranch {ι } [Fintype ι] (P : ι→Ideal O) [∀i,(P i).IsMaximal]
    (hg : ∀i,lambda∉P i) (j : ι→ℕ) (e : ι→Fin 3) (n b)  :=
  ∏i,reflectedLocalPiece (P i) (hg i) (j i) (e i) n b

theorem bracket_eq_sum_reflectedLocalPiece (P : Ideal O) [P.IsMaximal]
    (hg : lambda∉P) (j) (n b) :
    bracket (actualSextic P hg) j (Ideal.Quotient.mk P (n*b^3))=
      ∑e : Fin 3, reflectedLocalPiece P hg j e n b := by
  by_cases hj : j=4
  · subst j
    simpa only [reflectedLocalPiece,ite_true] using by
        rw [canonical_bracket_four_cube_split]
        simp [Fin.sum_univ_succ,exceptionalPiece]
        ring
  · simp [reflectedLocalPiece,hj]

theorem prod_bracket_eq_full_branches {ι } [Fintype ι]
    (P : ι→Ideal O) [∀i,(P i).IsMaximal] (hg : ∀i,lambda∉P i)
    (j) (n b) :
    ∏i,bracket (actualSextic (P i) (hg i)) (j i) (Ideal.Quotient.mk (P i) (n*b^3)) =
      ∑e : ι→Fin 3,reflectedBranch P hg j e n b := by
  simp_rw [bracket_eq_sum_reflectedLocalPiece]
  simpa only [Fintype.piFinset_univ,reflectedBranch] using
    Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun i e => reflectedLocalPiece (P i) (hg i) (j i) e n b)

theorem reflectedLocalPiece_norm_le (P : Ideal O) [P.IsMaximal] (hg : lambda∉P)
    (j) (e) (n b) :
    ‖reflectedLocalPiece P hg j e n b‖≤reflectedLocalSize P j e := by
  have hr : 0<rootCard (O ⧸ P) := rootCard_pos
  by_cases hj4 : j=4
  · subst j
    simpa only [reflectedLocalPiece,reflectedLocalSize,ite_true] using by
        have hr : 0≤rootCard (O ⧸ P) := rootCard_pos.le
        fin_cases e <;> simp only [exceptionalPiece,Fin.isValue,Fin.zero_eta,↓reduceIte]
        · simp [abs_of_nonneg hr]
        · by_cases hn : n∈P <;> simp [hn,abs_of_nonneg hr,hr]
        · by_cases hn : n∉P ∧ b∈P <;> simp [hn,abs_of_nonneg hr,hr]
  · by_cases he : e=0
    · rw [reflectedLocalPiece,ite_eq_right hj4,ite_eq_left he,reflectedLocalSize,ite_eq_right hj4]
      by_cases hj0 : j=0
      · subst j
        simpa only [ite_true] using norm_bracket_zero_le (actualSextic P hg) (Ideal.Quotient.mk P (n*b^3))
      · rw [ite_eq_right hj0]
        exact norm_bracket_nonexceptional_le_one _ j hj4 hj0 _
    · simp only [reflectedLocalPiece,ite_eq_right hj4,ite_eq_right he,norm_zero,reflectedLocalSize]
      positivity

variable {ι : Type*} [Fintype ι] (P : ι→Ideal O)

section
variable [∀i,(P i).IsMaximal]

theorem sqrt_norm_reflectionExtractedDivisor (j) (e) (v) :
    Real.sqrt (Ideal.absNorm (reflectionExtractedDivisor P j e v))=
      ∏i,if j i=4 ∧ e i=v ∨ j i=0 ∧ v=0 then rootCard (O ⧸ P i) else 1 := by
  rw [reflectionExtractedDivisor,map_prod,Nat.cast_prod,Real.sqrt_prod]
  · apply Finset.prod_congr rfl
    intro i _
    unfold reflectionExtractedPrime
    split_ifs
    · rw [rootCard_eq_sqrt_absNorm]
    · simp
  simp

theorem reflectedBranch_norm_bound (hg : ∀i,lambda∉P i)
    (j) (e) (n b) :
    ‖reflectedBranch P hg j e n b‖≤
      Real.sqrt (Ideal.absNorm (reflectionExtractedDivisor P j e 1))*
      Real.sqrt (Ideal.absNorm (reflectionExtractedDivisor P j e 2))/
      Real.sqrt (Ideal.absNorm (reflectionExtractedDivisor P j e 0)) := by
  apply (show ‖reflectedBranch P hg j e n b‖≤∏i,reflectedLocalSize (P i) (j i) (e i) by
      rw [reflectedBranch,norm_prod]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        (fun i _ => reflectedLocalPiece_norm_le (P i) (hg i) (j i) (e i) n b)).trans_eq
  rw [sqrt_norm_reflectionExtractedDivisor,sqrt_norm_reflectionExtractedDivisor,
    sqrt_norm_reflectionExtractedDivisor,←Finset.prod_mul_distrib,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hj4 : j i=4
  · rw [hj4]
    generalize e i=x
    fin_cases x <;> simp [reflectedLocalSize]
  · by_cases hj0 : j i=0
    · simp [reflectedLocalSize,hj0]
    · simp [reflectedLocalSize,hj4,hj0]

end

theorem reflectionExtractedDivisor_ne_zero (hP : ∀i,P i≠0) (j) (e) (v) :
    reflectionExtractedDivisor P j e v≠0 := by
  unfold reflectionExtractedDivisor
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold reflectionExtractedPrime
  split_ifs
  · exact hP i
  · exact one_ne_zero

theorem reflectedBranch_divisibility [∀i,(P i).IsMaximal] (hg : ∀i,lambda∉P i)
    (hcop : Pairwise (fun i k => IsCoprime (P i) (P k)))
    (j) (e) (n b) (hne : reflectedBranch P hg j e n b≠0) :
    reflectionExtractedDivisor P j e 1∣Ideal.span {n} ∧
    reflectionExtractedDivisor P j e 2∣Ideal.span {b} ∧
    ∀i,j i=4 → e i=2 → n∉P i := by
  have hn i : reflectedLocalPiece (P i) (hg i) (j i) (e i) n b≠0 :=
    (Finset.prod_ne_zero_iff.mp hne) i (Finset.mem_univ i)
  have hmemn i (hj : j i=4) (he : e i=1) : n∈P i := by
    by_contra hz
    exact hn i (by simp [reflectedLocalPiece,exceptionalPiece,hj,he,hz])
  have hmemb i (hj : j i=4) (he : e i=2) : n∉P i ∧ b∈P i := by
    by_contra hz
    exact hn i (by simp [reflectedLocalPiece,exceptionalPiece,hj,he,hz])
  have hprod (v : Fin 3) (z : O)
      (hz : ∀i, j i=4 ∧ e i=v ∨ j i=0 ∧ v=0 → z∈P i) :
      reflectionExtractedDivisor P j e v∣Ideal.span {z} := by
    unfold reflectionExtractedDivisor reflectionExtractedPrime
    apply Fintype.prod_dvd_of_coprime
    · intro i k hik
      change IsCoprime (if j i=4 ∧ e i=v ∨ j i=0 ∧ v=0 then P i else 1)
        (if j k=4 ∧ e k=v ∨ j k=0 ∧ v=0 then P k else 1)
      by_cases hi : j i=4 ∧ e i=v ∨ j i=0 ∧ v=0
      · rw [ite_eq_left hi]
        by_cases hk : j k=4 ∧ e k=v ∨ j k=0 ∧ v=0
        · rw [ite_eq_left hk]
          exact hcop hik
        · rw [ite_eq_right hk]
          exact isCoprime_one_right
      · rw [ite_eq_right hi]
        exact isCoprime_one_left
    · intro i
      split_ifs with hi
      · rw [Ideal.dvd_iff_le,Ideal.span_le,Set.singleton_subset_iff,SetLike.mem_coe]
        grind
      simp
  grind

end

variable (W : ℝ→ℂ) (a b : ℝ)

theorem Vstar_contDiff (ha : 0<a)
    (hsupp : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (Vstar W) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (show Vstar W =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℂ) by
        filter_upwards [isOpen_Iio.mem_nhds ha] with y hy
        change y<a at hy
        have hw : W y=0 := by
          by_contra hn
          have hh := (hsupp hn).1
          linarith
        simp only [Vstar,hw,mul_zero])
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_sqrt hx)).mul hW.contDiffAt

theorem Vstar_support
    (hsupp : Function.support W⊆Set.Icc a b) : Function.support (Vstar W)⊆Set.Icc a b := by
  intro x hx
  apply hsupp
  intro hz
  exact hx (by simp [Vstar,hz])

def vstarSchwartz (ha : 0<a)
    (hsupp : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W)  :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (Vstar_support W a b hsupp)).toSchwartzMap
    (Vstar_contDiff W a b ha hsupp hW)

end CompletedGauss

namespace CubicEisenstein

open scoped MatrixGroups

def hyperbolicEuclideanCoordinates (w : HyperbolicSpace) : EuclideanSpatial :=
  WithLp.toLp 2 (hyperbolicSpatialCoordinates w)

lemma hyperbolicEuclideanCoordinates_upperPoint (z) (v) (hv : 0<v) :
    hyperbolicEuclideanCoordinates (upperPoint z v hv)=WithLp.toLp 2 ![z.re,z.im,v] := by
  simp only [hyperbolicEuclideanCoordinates,hyperbolicSpatialCoordinates,
    hyperbolicHorizontal_upperPoint,hyperbolicHeight_upperPoint]

lemma euclideanToHyperbolic_coordinates (w) :
    euclideanToHyperbolic (hyperbolicEuclideanCoordinates w)=w := by
  have hp : 0<hyperbolicEuclideanCoordinates w 2 := hyperbolicHeight_pos w
  rw [euclideanToHyperbolic_positive _ hp]
  change upperPoint ((hyperbolicSpatialCoordinates w 0:ℂ)+Complex.I*(hyperbolicSpatialCoordinates w 1:ℂ))
    (hyperbolicSpatialCoordinates w 2) hp=w
  simpa only [mul_comm] using hyperbolicSpatialCoordinates_reconstruct w

lemma hyperbolicEuclideanCoordinates_toHyperbolic (p) (hp : 0<p 2) :
    hyperbolicEuclideanCoordinates (euclideanToHyperbolic p)=p := by
  rw [euclideanToHyperbolic_positive _ hp,hyperbolicEuclideanCoordinates_upperPoint]
  apply (WithLp.equiv 2 (Fin 3→ℝ)).injective
  funext j
  fin_cases j <;> simp

section
variable (g : SL(2,ℂ)) (p : EuclideanSpatial)

def euclideanAction  :=
  hyperbolicEuclideanCoordinates (g•euclideanToHyperbolic p)

lemma euclideanAction_positive :
    0<euclideanAction g p 2 := by
  change 0<hyperbolicHeight (g•euclideanToHyperbolic p)
  exact hyperbolicHeight_pos _

end

lemma euclideanAction_mul (g h) :
    euclideanAction (g*h)=euclideanAction g ∘ euclideanAction h := by
  funext p
  simp only [euclideanAction,Function.comp_apply,euclideanToHyperbolic_coordinates,mul_smul]

section
variable (b : ℂ)

lemma euclideanAction_translation (p) (hp : 0<p 2) :
    euclideanAction (complexTranslation b) p=p+euclideanHorizontalTranslation b := by
  rw [euclideanAction,euclideanToHyperbolic_positive _ hp,complexTranslation_action,
    hyperbolicEuclideanCoordinates_upperPoint]
  apply (WithLp.equiv 2 (Fin 3→ℝ)).injective
  funext j
  fin_cases j <;> simp [euclideanHorizontalTranslation]

lemma euclideanAction_diagonal (hb : b≠0) (p) (hp : 0<p 2) :
    euclideanAction (complexDiagonal b hb) p=euclideanComplexDilation b p := by
  rw [euclideanAction,euclideanToHyperbolic_positive _ hp,complexDiagonal_action,
    hyperbolicEuclideanCoordinates_upperPoint]
  obtain ⟨h0,h1,h2⟩ := euclideanComplexDilation_apply b p
  apply (WithLp.equiv 2 (Fin 3→ℝ)).injective
  funext j
  fin_cases j
  · simpa [Complex.mul_re] using h0.symm
  · simpa [Complex.mul_im,add_comm] using h1.symm
  · exact h2.symm

end

lemma euclideanAction_weyl (p) (hp : 0<p 2) :
    euclideanAction complexWeyl p=euclideanWeylAction p := by
  have hn : ‖p‖≠0 := norm_ne_zero_iff.mpr (euclideanUpperHalf_ne_zero p hp)
  have hnc : (‖p‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hn
  have hq : 0<euclideanWeylAction p 2 := by
    rw [(euclideanWeylAction_apply p).2.2]
    positivity
  simpa only [hyperbolicEuclideanCoordinates_toHyperbolic _ hq,euclideanAction] using (congrArg hyperbolicEuclideanCoordinates
        (show euclideanToHyperbolic (euclideanWeylAction p)=
          complexWeyl•euclideanToHyperbolic p from by
          rw [euclideanToHyperbolic_positive _ hq,euclideanToHyperbolic_positive _ hp,complexWeyl_action]
          obtain ⟨h0,h1,h2⟩ := euclideanWeylAction_apply p
          apply upperPoint_congr
          · rw [h0,h1,euclidean_complex_norm_sq]
            simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
              Complex.ofReal_one,Complex.star_def,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
            field_simp
            ; ring
          · rw [h2,euclidean_complex_norm_sq]
            field_simp)).symm

lemma euclideanWeylReflection_norm (u) : ‖euclideanWeylReflection u‖=‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  obtain ⟨h0,h1,h2⟩ := euclideanWeylReflection_apply u
  simp only [Fin.sum_univ_three,h0,h1,h2,neg_sq]

lemma euclideanComplexDilation_norm (b) (u) :
    ‖euclideanComplexDilation b u‖=Complex.normSq b*‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Complex.normSq_nonneg _) (norm_nonneg _))).mp
  have h : (b^2).re^2+(b^2).im^2= Complex.normSq b ^2 := by
    simpa [Complex.normSq_apply,sq] using map_pow Complex.normSq b 2
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  obtain ⟨h0,h1,h2⟩ := euclideanComplexDilation_apply b u
  simp only [Fin.sum_univ_three,h0,h1,h2]
  grind

lemma euclideanInversionDeriv_norm (p u) :
    ‖euclideanInversionDeriv p u‖=(1/‖p‖)^2*‖u‖ := by
  unfold euclideanInversionDeriv
  rw [_root_.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  simp

def HyperbolicDifferentialIsometry (g)  :=
  ∀p : EuclideanSpatial,0<p 2 → ∃A : EuclideanSpatial→L[ℝ]EuclideanSpatial,
    HasFDerivAt (euclideanAction g) A p ∧
    ∀u,‖A u‖*p 2=‖u‖*euclideanAction g p 2

lemma hyperbolicDifferentialIsometry_mul (g h)
    (hg : HyperbolicDifferentialIsometry g) (hh : HyperbolicDifferentialIsometry h) :
    HyperbolicDifferentialIsometry (g*h) := by
  intro p hp
  obtain ⟨B,hB,hBn⟩ := hh p hp
  obtain ⟨A,hA,hAn⟩ := hg _ (euclideanAction_positive h p)
  refine ⟨A.comp B,?_,?_⟩
  · rw [euclideanAction_mul]
    fun_prop
  · intro u
    rw [euclideanAction_mul]
    grind [euclideanAction_positive]

section
variable (b : ℂ)

lemma hyperbolicDifferentialIsometry_translation :
    HyperbolicDifferentialIsometry (complexTranslation b) := by
  intro p hp
  refine ⟨ContinuousLinearMap.id ℝ _,?_,?_⟩
  · apply ((hasFDerivAt_id p).add_const (euclideanHorizontalTranslation b)).congr_of_eventuallyEq
    filter_upwards [(by fun_prop : Continuous (fun p : EuclideanSpatial => p 2)).continuousAt.eventually_const_lt hp]
      with q hq
    exact euclideanAction_translation b q hq
  · intro u
    rw [euclideanAction_translation b p hp]
    simp [euclideanHorizontalTranslation]

lemma hyperbolicDifferentialIsometry_diagonal (hb : b≠0) :
    HyperbolicDifferentialIsometry (complexDiagonal b hb) := by
  intro p hp
  refine ⟨euclideanComplexDilation b,?_,?_⟩
  · apply (euclideanComplexDilation b).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [(by fun_prop : Continuous (fun p : EuclideanSpatial => p 2)).continuousAt.eventually_const_lt hp]
      with q hq
    exact euclideanAction_diagonal b hb q hq
  · intro u
    rw [euclideanComplexDilation_norm,euclideanAction_diagonal b hb p hp,
      (euclideanComplexDilation_apply b p).2.2]
    ring

end

lemma hyperbolicDifferentialIsometry_weyl : HyperbolicDifferentialIsometry complexWeyl := by
  intro p hp
  refine ⟨euclideanWeylReflection.comp (euclideanInversionDeriv p),?_,?_⟩
  · apply (euclideanWeylReflection.hasFDerivAt.comp p
            (euclideanInversion_hasFDerivAt p (euclideanUpperHalf_ne_zero p hp))).congr_of_eventuallyEq
    filter_upwards [(by fun_prop : Continuous (fun p : EuclideanSpatial => p 2)).continuousAt.eventually_const_lt hp]
      with q hq
    exact euclideanAction_weyl q hq
  · intro u
    change ‖euclideanWeylReflection (euclideanInversionDeriv p u)‖*p 2=_
    rw [euclideanWeylReflection_norm,euclideanInversionDeriv_norm,euclideanAction_weyl p hp,
      (euclideanWeylAction_apply p).2.2]
    ring

theorem hyperbolicDifferentialIsometry (g) : HyperbolicDifferentialIsometry g := by
  by_cases hc : g 1 0=0
  · obtain ⟨ha,hg⟩ := complex_bruhat_zero g hc
    grind [hyperbolicDifferentialIsometry_mul, hyperbolicDifferentialIsometry_diagonal, hyperbolicDifferentialIsometry_translation]
  · rw [complex_bruhat_nonzero g hc]
    grind [hyperbolicDifferentialIsometry_mul, hyperbolicDifferentialIsometry_translation, hyperbolicDifferentialIsometry_diagonal, hyperbolicDifferentialIsometry_weyl]

end CubicEisenstein

open scoped Manifold ENNReal MatrixGroups

namespace CubicEisenstein

lemma norm_comp_scaled_isometry (A : EuclideanSpatial→L[ℝ]EuclideanSpatial) (r)
    (hr : 0<r) (hA : ∀u,‖A u‖=r*‖u‖) (φ : EuclideanSpatial→L[ℝ]ℝ) :
    ‖φ.comp A‖=r*‖φ‖ := by
  let iso : EuclideanSpatial→ₗᵢ[ℝ]EuclideanSpatial :=
    { toLinearMap := (r⁻¹ • A).toLinearMap
      norm_map' := fun u => by
        change ‖r⁻¹ • A u‖=‖u‖
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),hA]
        field_simp }
  let equiv : EuclideanSpatial≃ₗᵢ[ℝ]EuclideanSpatial :=
    LinearIsometryEquiv.ofSurjective iso ((LinearMap.injective_iff_surjective).mp iso.injective)
  rw [show A=r • equiv by
      apply ContinuousLinearMap.ext
      intro u
      change A u=r • r⁻¹ • A u
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul],ContinuousLinearMap.comp_smul,norm_smul,Real.norm_of_nonneg hr.le,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

lemma hyperbolic_cotangent_energy_comp (g) (F : EuclideanSpatial→ℝ)
    (p) (hp : 0<p 2) (hF : DifferentiableAt ℝ F (euclideanAction g p)) :
    p 2 ^2*‖fderiv ℝ (F ∘ euclideanAction g) p‖^2=
      euclideanAction g p 2 ^2*‖fderiv ℝ F (euclideanAction g p)‖^2 := by
  obtain ⟨A,hA,hAn⟩ := hyperbolicDifferentialIsometry g p hp
  rw [(hF.hasFDerivAt.comp p hA).fderiv]
  have hn : ∀u,‖A u‖= euclideanAction g p 2/p 2 *‖u‖ := by
    grind
  rw [norm_comp_scaled_isometry A _ (div_pos (euclideanAction_positive g p) hp) hn]
  field_simp

def euclideanScalarDirichletDensity (F : EuclideanSpatial→ℝ) (p : EuclideanSpatial) : ℝ :=
  p 2 ^2*‖fderiv ℝ F p‖^2

lemma euclideanScalarDirichletDensity_invariant (g) (F)
    (p) (hp : 0<p 2) (hF : DifferentiableAt ℝ F (euclideanAction g p))
    (hinv : F ∘ euclideanAction g=F) :
    euclideanScalarDirichletDensity F (euclideanAction g p)=euclideanScalarDirichletDensity F p := by
  have h := hyperbolic_cotangent_energy_comp g F p hp hF
  rw [hinv] at h
  exact h.symm

lemma hyperbolicEuclideanCoordinates_continuous : Continuous hyperbolicEuclideanCoordinates :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).symm.continuous.comp
    hyperbolicSpatialCoordinates_continuous

section
variable (p : EuclideanSpatial) (hp : 0<p 2)
include hp

lemma hyperbolicSpatialChart_toHyperbolic :
    hyperbolicSpatialChart (euclideanToHyperbolic p)=p.ofLp :=
  congrArg WithLp.ofLp (hyperbolicEuclideanCoordinates_toHyperbolic p hp)

lemma euclideanToHyperbolic_contMDiffAt :
    ContMDiffAt 𝓘(ℝ,EuclideanSpatial) 𝓘(ℝ,SpatialCoordinates) ∞ euclideanToHyperbolic p := by
  have hd := ((show ContMDiffOn 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,SpatialCoordinates) ∞ hyperbolicSpatialChart.symm hyperbolicSpatialChart.target by
      simpa  using
        contMDiffOn_chart_symm (I := 𝓘(ℝ,SpatialCoordinates)) (n := ∞) (x := euclideanToHyperbolic p)).contMDiffAt (hyperbolicSpatialChart.open_target.mem_nhds (show p.ofLp∈hyperbolicSpatialChart.target by
            rw [←hyperbolicSpatialChart_toHyperbolic p hp]
            exact hyperbolicSpatialChart.map_source (Set.mem_univ _)))).comp p
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff.contDiffAt.contMDiffAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [(by fun_prop : Continuous (fun p : EuclideanSpatial => p 2)).continuousAt.eventually_const_lt hp]
    with q hq
  change euclideanToHyperbolic q=hyperbolicSpatialChart.symm q.ofLp
  rw [←hyperbolicSpatialChart_toHyperbolic q hq,hyperbolicSpatialChart.left_inv (Set.mem_univ _)]

end

variable (f : kernelSmoothTests)

section
variable (p : EuclideanSpatial)

def kernelTestField  :=
  f.1 (integralOrbitProjection globalKubotaKernel (euclideanToHyperbolic p))

section
variable (hp : 0<p 2)
include hp

lemma kernelTestField_contDiffAt :
    ContDiffAt ℝ ∞ (kernelTestField f) p :=
  (((f.2.1.comp kernelProjection_contMDiff) (euclideanToHyperbolic p)).comp p
    (euclideanToHyperbolic_contMDiffAt p hp)).contDiffAt

lemma kernelTestField_re_contDiffAt :
    ContDiffAt ℝ ∞ (fun p => (kernelTestField f p).re) p :=
  Complex.reCLM.contDiff.contDiffAt.comp p (kernelTestField_contDiffAt f p hp)

lemma kernelTestField_im_contDiffAt :
    ContDiffAt ℝ ∞ (fun p => (kernelTestField f p).im) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (kernelTestField_contDiffAt f p hp)

end

end

lemma kernelTestField_invariant (M : globalKubotaKernel) (p) :
    kernelTestField f (euclideanAction (integralComplexMatrix M) p)=kernelTestField f p := by
  simp only [kernelTestField,euclideanAction,euclideanToHyperbolic_coordinates,integralOrbitProjection_eq]

section
variable (w : HyperbolicSpace)

def kernelTestEnergyDensity  :=
  euclideanScalarDirichletDensity (fun p => (kernelTestField f p).re) (hyperbolicEuclideanCoordinates w)+
  euclideanScalarDirichletDensity (fun p => (kernelTestField f p).im) (hyperbolicEuclideanCoordinates w)

lemma kernelTestEnergyDensity_nonneg :
    0≤kernelTestEnergyDensity f w := by
  unfold kernelTestEnergyDensity euclideanScalarDirichletDensity
  positivity

end

def kernelQuotientEnergyDensity : KernelQuotient→ℝ :=
  Quotient.lift (kernelTestEnergyDensity f) (by
    intro u v huv
    obtain ⟨M,hM⟩ := huv
    rw [←hM]
    exact (show kernelTestEnergyDensity f (integralComplexMatrix M•u)=kernelTestEnergyDensity f u by
        have hp := hyperbolicHeight_pos u
        unfold kernelTestEnergyDensity
        rw [show hyperbolicEuclideanCoordinates (integralComplexMatrix M•u)= euclideanAction (integralComplexMatrix M) (hyperbolicEuclideanCoordinates u) by simp only [euclideanAction,euclideanToHyperbolic_coordinates]]
        congr 1
        · apply euclideanScalarDirichletDensity_invariant _ _ _ hp
          · exact (kernelTestField_re_contDiffAt f _ (euclideanAction_positive _ _)).differentiableAt (by simp)
          · funext p
            exact congrArg Complex.re (kernelTestField_invariant f M p)
        · apply euclideanScalarDirichletDensity_invariant _ _ _ hp
          · exact (kernelTestField_im_contDiffAt f _ (euclideanAction_positive _ _)).differentiableAt (by simp)
          · funext p
            exact congrArg Complex.im (kernelTestField_invariant f M p)).symm)

lemma kernelTestEnergyDensity_continuous : Continuous (kernelTestEnergyDensity f) := by
  rw [continuous_iff_continuousAt]
  intro w
  have hp := hyperbolicHeight_pos w
  have ht : ContinuousAt (fun p => p 2) (hyperbolicEuclideanCoordinates w) := by fun_prop
  exact (((ht.pow 2).mul (((kernelTestField_re_contDiffAt f _ hp).continuousAt_fderiv (by simp)).norm.pow 2)).add ((ht.pow 2).mul (((kernelTestField_im_contDiffAt f _ hp).continuousAt_fderiv (by simp)).norm.pow 2))).comp
    hyperbolicEuclideanCoordinates_continuous.continuousAt

lemma kernelQuotientEnergyDensity_continuous : Continuous (kernelQuotientEnergyDensity f) :=
  (kernelTestEnergyDensity_continuous f).quotient_lift _

lemma kernelQuotientEnergyDensity_nonneg (q) :
    0≤kernelQuotientEnergyDensity f q := by
  induction q using Quotient.inductionOn with
  | _ w => exact kernelTestEnergyDensity_nonneg f w

lemma kernelQuotientEnergyDensity_support :
    Function.support (kernelQuotientEnergyDensity f)⊆tsupport f.1 := by
  intro q hq
  by_contra hn
  have hz : f.1=ᶠ[𝓝 q]0 := notMem_tsupport_iff_eventuallyEq.mp hn
  induction q using Quotient.inductionOn with
  | _ w =>
    have hp : 0<hyperbolicEuclideanCoordinates w 2 := hyperbolicHeight_pos w
    have hc := (continuous_integralOrbitProjection globalKubotaKernel).continuousAt.comp
      (euclideanToHyperbolic_contMDiffAt _ hp).continuousAt
    change Tendsto (integralOrbitProjection globalKubotaKernel ∘ euclideanToHyperbolic)
      (𝓝 (hyperbolicEuclideanCoordinates w))
      (𝓝 (integralOrbitProjection globalKubotaKernel (euclideanToHyperbolic (hyperbolicEuclideanCoordinates w)))) at hc
    rw [euclideanToHyperbolic_coordinates] at hc
    have hzF : kernelTestField f=ᶠ[𝓝 (hyperbolicEuclideanCoordinates w)]0 := hz.comp_tendsto hc
    have hzr : (fun p => (kernelTestField f p).re)=ᶠ[𝓝 (hyperbolicEuclideanCoordinates w)]0 := by
      filter_upwards [hzF] with p hp
      simp [hp]
    have hzi : (fun p => (kernelTestField f p).im)=ᶠ[𝓝 (hyperbolicEuclideanCoordinates w)]0 := by
      filter_upwards [hzF] with p hp
      simp [hp]
    apply hq
    change kernelTestEnergyDensity f w=0
    simp only [kernelTestEnergyDensity,euclideanScalarDirichletDensity,hzr.fderiv_eq,hzi.fderiv_eq,
      fderiv_zero,Pi.zero_apply,norm_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero]

lemma kernelQuotientEnergyDensity_integrable :
    Integrable (kernelQuotientEnergyDensity f) (integralQuotientVolume globalKubotaKernel) :=
  (kernelQuotientEnergyDensity_continuous f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact f.2.2 (kernelQuotientEnergyDensity_support f))

def kernelDirichletEnergy  :=
  ∫q,kernelQuotientEnergyDensity f q ∂integralQuotientVolume globalKubotaKernel
