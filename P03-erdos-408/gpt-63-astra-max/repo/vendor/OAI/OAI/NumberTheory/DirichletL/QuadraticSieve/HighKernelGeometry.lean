module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.RetainedDualBounds

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Finset Complex
open scoped Classical
open ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff
open Set

namespace CanonicalQuadraticSieve

theorem finite_inverse_norm_square_sum (S : Finset <| Ideal O) (H : ℝ)
    (hS : ∀ I ∈ S, I ≠ 0)
    (hH : ∀ I ∈ S, 𝒩 I ≤ H) :
    (∑ I ∈ S, 1/𝒩 I^2) ≤ 1024 := by
  have hpos (I : Ideal O) (hI : I ∈ S) : 1 ≤ 𝒩 I := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      fun hz => hS I hI <| Ideal.absNorm_eq_zero_iff.mp hz
  have hbin (j : Fin <| columnDyadicLength H+1) :
      (∑ I ∈ divisorDyadicBin S H j, 1/𝒩 I^2) ≤
        512 * (1/(2:ℝ))^j.val := by
    have hp : 0 < (2:ℝ)^j.val := by positivity
    have hcount : (divisorDyadicBin S H j |>.card : ℝ) ≤ 128 * (2:ℝ)^j.val := by
      apply DescentFiberCost.finite_ideal_count_real _ _ <| one_le_pow₀ <| by norm_num
      · intro I hI
        exact hS I (Finset.mem_filter.mp hI).1
      · intro I hI
        obtain ⟨hIS,hj⟩ := Finset.mem_filter.mp hI
        simpa only [hj] using divisorDyadicLabel_bounds H I (hpos I hIS) (hH I hIS) |>.2
    have hterm (I : Ideal O) (hI : I ∈ divisorDyadicBin S H j) :
        1/𝒩 I^2 ≤ 4/((2:ℝ)^j.val)^2 := by
      obtain ⟨hIS,hj⟩ := Finset.mem_filter.mp hI
      have hb := divisorDyadicLabel_bounds H I (hpos I hIS) (hH I hIS) |>.1
      rw [hj] at hb
      apply div_le_div_iff₀ (sq_pos_of_pos <| lt_of_lt_of_le (by norm_num) <| hpos I hIS) (sq_pos_of_pos hp) |>.mpr
      nlinarith
    calc
      _ ≤ (divisorDyadicBin S H j |>.card : ℝ) * (4/((2:ℝ)^j.val)^2) :=
        le_of_le_of_eq (Finset.sum_le_sum hterm) <| by simp
      _ ≤ 128 * (2:ℝ)^j.val * (4/((2:ℝ)^j.val)^2) := by gcongr
      _ = _ := by
        rw [div_pow,one_pow]
        field_simp
        ; ring
  rw [sum_divisorDyadicBins S H]
  exact le_trans
    (le_of_le_of_eq (Finset.sum_le_sum fun j _ => hbin j) <| by
      rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range])
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) <| by norm_num) <| by norm_num

theorem highSquareParts_card_le (M K : ℝ) (_hM : 0 ≤ M) (hK : 0 < K) :
    (highSquareParts M K |>.card : ℝ) ≤ 128 * Real.sqrt (M/K) := by
  by_cases hempty : highSquareParts M K = ∅
  · simp only [hempty,Finset.card_empty,Nat.cast_zero]
    positivity
  · obtain ⟨A,hA⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hb := highSquareParts_bounds M K hK A hA
    apply DescentFiberCost.finite_ideal_count_real _ _ <| hb.2.1.trans hb.2.2.1
    · intro I hI
      exact highSquareParts_bounds M K hK I hI |>.1.1
    · intro I hI
      exact highSquareParts_bounds M K hK I hI |>.2.2.1

theorem HasSieveExponent.high_kernel {α : ℝ} (h : HasSieveExponent α) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℝ,
      1 ≤ M → 1 ≤ N → 1 ≤ K →
      highKernelNorm M N K ≤ C * (M*N)^ε * (M + Real.sqrt (M/K)*N^α) := by
  intro ε hε
  obtain ⟨C,hC,hbound⟩ := h ε hε
  refine ⟨1024*C,by positivity,?_⟩
  intro M N K hM hN hK
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hK0 : 0 < K := by linarith
  let S := highSquareParts M K
  have hrow (A : Ideal O) (hA : A ∈ S) :
      sieveNorm (M/𝒩 A^2) N ≤
        C*(M*N)^ε*(M/𝒩 A^2 + N^α) := by
    have hb := highSquareParts_bounds M K hK0 A hA
    have hquot : M/𝒩 A^2 ≤ M :=
      div_le_self hM0 <| by nlinarith [sq_nonneg (𝒩 A-1)]
    apply hbound _ N hb.2.2.2 hN |>.trans
    gcongr
  have hsum : (∑ A ∈ S, 1/𝒩 A^2) ≤ 1024 := by
    apply finite_inverse_norm_square_sum S <| Real.sqrt <| M/K
    · intro A hA
      exact highSquareParts_bounds M K hK0 A hA |>.1.1
    · intro A hA
      exact highSquareParts_bounds M K hK0 A hA |>.2.2.1
  have hcard := highSquareParts_card_le M K hM0 hK0
  have hcoeff : 0 ≤ C*(M*N)^ε := by positivity
  calc
    _ ≤ _ :=
      highKernelNorm_le_squarePart_sum M N K
    _ ≤ C*(M*N)^ε*(M*(∑ A ∈ S, 1/𝒩 A^2)+(S.card:ℝ)*N^α) :=
      le_of_le_of_eq (Finset.sum_le_sum hrow) <| by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      congr 1
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro A hA
      ring
    _ ≤ C*(M*N)^ε*(M*1024+128*Real.sqrt (M/K)*N^α) := by gcongr
    _ ≤ _ := by
      have hroot : 0 ≤ Real.sqrt (M/K)*N^α := mul_nonneg (Real.sqrt_nonneg _) <| Real.rpow_nonneg hN0 _
      nlinarith [mul_nonneg hcoeff hroot]

end CanonicalQuadraticSieve

namespace CubicEisenstein
open scoped MatrixGroups Matrix

section
variable (c d : ℂ) (r : ℝ)

def bottomRowUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star d/(r:ℂ),-star c/(r:ℂ);c/(r:ℂ),d/(r:ℂ)]

lemma bottomRowUnitary_mem (hr : r≠0)
    (hrow : ‖c‖^2+‖d‖^2=r^2) : bottomRowUnitary c d r∈Matrix.unitaryGroup (Fin 2) ℂ := by
  have hC : c*star c+d*star d=(r:ℂ)^2 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,← Complex.mul_conj',Complex.star_def] using
      congrArg (fun x : ℝ => (x:ℂ)) hrow
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr
  simp only [Complex.star_def] at hC
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bottomRowUnitary,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,
      Complex.conj_ofReal] <;>
    field_simp [hrC] <;> first | exact hC | (simpa only [mul_comm,add_comm] using hC) | ring

end

lemma iwasawa_z_row_identities (a b c d : ℂ) (q : ℝ)
    (hq : q≠0) (hrow : (q:ℂ)=c*star c+d*star d) (hdet : a*d-b*c=1) :
    star d/(q:ℂ)+(a*star c+b*star d)/(q:ℂ)*c=a ∧
    -star c/(q:ℂ)+(a*star c+b*star d)/(q:ℂ)*d=b := by
  have hqC := Complex.ofReal_ne_zero.mpr hq
  constructor
  · grind
  grind

section
variable (g : SL(2,ℂ))

def matrixHorizontal : ℂ :=
  (g 0 0*star (g 1 0)+g 0 1*star (g 1 1))/(rowEnergy <| complexBottomRow g:ℂ)

lemma matrix_iwasawa_factor :
    ∃k : SL(2,ℂ), k∈compactSubgroup ∧
      g=upperSection (matrixHorizontal g) (liftedHeight g) (liftedHeight_pos g)*k := by
  let q : ℝ := rowEnergy <| complexBottomRow g
  let r : ℝ := Real.sqrt q
  have hq : 0<q := rowEnergy_pos _ <| complexBottomRow_ne_zero g
  have hr : 0<r := Real.sqrt_pos.mpr hq
  have hr2 : r^2=q := Real.sq_sqrt hq.le
  have hrow : ‖g 1 0‖^2+‖g 1 1‖^2=r^2 := by
    rw [hr2]
    rfl
  have hqC : (q:ℂ)=g 1 0*star (g 1 0)+g 1 1*star (g 1 1) := by
    simp only [q,rowEnergy,complexBottomRow,Complex.ofReal_add,Complex.ofReal_pow,
      ← Complex.mul_conj',Complex.star_def]
  have hdet : g 0 0*g 1 1-g 0 1*g 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  have hz := iwasawa_z_row_identities (g 0 0) (g 0 1) (g 1 0) (g 1 1) q hq.ne' hqC hdet
  let B := upperSection (matrixHorizontal g) (liftedHeight g) <| liftedHeight_pos g
  let U := bottomRowUnitary (g 1 0) (g 1 1) r
  have hroot : Real.sqrt (liftedHeight g)=r⁻¹ := by
    exact Real.sqrt_inv q
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hqrC : (r:ℂ)^2=(q:ℂ) := by exact_mod_cast hr2
  have hB : (B:Matrix (Fin 2) (Fin 2) ℂ)=
      !![(r:ℂ)⁻¹,matrixHorizontal g*(r:ℂ);0,(r:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,upperSection,hroot,Complex.ofReal_inv,div_eq_mul_inv]
  have hfactor : (B:Matrix (Fin 2) (Fin 2) ℂ)*U=(g:Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp only [Matrix.mul_apply,Fin.sum_univ_two]
    · change (r:ℂ)⁻¹*(star (g 1 1)/(r:ℂ))+matrixHorizontal g*(r:ℂ)*(g 1 0/(r:ℂ))=g 0 0
      calc
        _ = star (g 1 1)/(q:ℂ)+matrixHorizontal g*g 1 0 := by
          rw [← hqrC]
          field_simp [hrC]
        _ = _ := hz.1
    · change (r:ℂ)⁻¹*(-star (g 1 0)/(r:ℂ))+matrixHorizontal g*(r:ℂ)*(g 1 1/(r:ℂ))=g 0 1
      calc
        _ = -star (g 1 0)/(q:ℂ)+matrixHorizontal g*g 1 1 := by
          rw [← hqrC]
          field_simp [hrC]
        _ = _ := hz.2
    · change 0*(star (g 1 1)/(r:ℂ))+(r:ℂ)*(g 1 0/(r:ℂ))=g 1 0
      field_simp [hrC] ; ring
    · change 0*(-star (g 1 0)/(r:ℂ))+(r:ℂ)*(g 1 1/(r:ℂ))=g 1 1
      field_simp [hrC] ; ring
  let k : SL(2,ℂ) := B⁻¹*g
  have hk : (k:Matrix (Fin 2) (Fin 2) ℂ)=U := by
    change ((B⁻¹:SL(2,ℂ)):Matrix (Fin 2) (Fin 2) ℂ) * (g:Matrix (Fin 2) (Fin 2) ℂ)=U
    rw [← hfactor,← Matrix.mul_assoc]
    have hi : ((B⁻¹:SL(2,ℂ)):Matrix (Fin 2) (Fin 2) ℂ)*(B:Matrix (Fin 2) (Fin 2) ℂ)=1 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_one] using
        congrArg (fun M : SL(2,ℂ) => (M:Matrix (Fin 2) (Fin 2) ℂ)) <| inv_mul_cancel B
    rw [hi,Matrix.one_mul]
  refine ⟨k,?_,?_⟩
  · change (k:Matrix (Fin 2) (Fin 2) ℂ)∈Matrix.unitaryGroup (Fin 2) ℂ
    rw [hk]
    exact bottomRowUnitary_mem _ _ r hr.ne' hrow
  · dsimp [k,B]
    group

end

theorem upperPoint_surjective (w : HyperbolicSpace) :
    ∃z : ℂ, ∃v : ℝ, ∃hv : 0<v, upperPoint z v hv=w := by
  induction w using Quotient.inductionOn with
  | _ g =>
    obtain ⟨k,hk,hg⟩ := matrix_iwasawa_factor g
    refine ⟨matrixHorizontal g,liftedHeight g,liftedHeight_pos g,?_⟩
    apply Quotient.sound
    apply QuotientGroup.leftRel_apply.mpr
    have hcancel : (upperSection (matrixHorizontal g) (liftedHeight g) <| liftedHeight_pos g)⁻¹*g=k := Eq.trans (congrArg ((upperSection (matrixHorizontal g) (liftedHeight g) <| liftedHeight_pos g)⁻¹*·) hg)
        <| inv_mul_cancel_left _ _
    rw [hcancel]
    exact hk

end CubicEisenstein

namespace CubicEisenstein

lemma eisEmbedding_range_closed : IsClosed <| Set.range eisEmbedding := by
  let : DiscreteTopology periodLattice := by unfold periodLattice; infer_instance
  have heq : Set.range eisEmbedding=(3*·) ⁻¹' (periodLattice : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨n,rfl⟩
      exact three_embedding_mem n
    · intro hz
      obtain ⟨n,hn⟩ := periodPoint_bijective.2 ⟨3*z,hz⟩
      refine ⟨n,?_⟩
      exact mul_left_cancel₀ (by norm_num : (3:ℂ)≠0) <| congrArg Subtype.val hn
  rw [heq]
  exact periodLattice.toAddSubgroup.isClosed_of_discreteTopology.preimage <| by fun_prop

lemma exists_nearest_eisenstein (z : ℂ) :
    ∃n : Eis, ∀m : Eis, ‖z-eisEmbedding n‖≤‖z-eisEmbedding m‖ := by
  obtain ⟨y,hy,heq⟩ := eisEmbedding_range_closed.exists_infDist_eq_dist
    (Set.range_nonempty eisEmbedding) z
  obtain ⟨n,rfl⟩ := hy
  refine ⟨n,fun m => ?_⟩
  rw [← dist_eq_norm,← dist_eq_norm,← heq]
  exact Metric.infDist_le_dist_of_mem ⟨m,rfl⟩

lemma hexagon_norm_sq_bound (x y : ℝ)
    (hx : |x|≤1/2)
    (h₁ : x+Real.sqrt 3*y≤1) (h₂ : x-Real.sqrt 3*y≤1)
    (h₃ : -x+Real.sqrt 3*y≤1) (h₄ : -x-Real.sqrt 3*y≤1) :
    x^2+y^2≤1/3 := by
  have ha : |x|+Real.sqrt 3*|y|≤1 := by
    rcases le_total 0 x with hxx | hxx <;> rcases le_total 0 y with hyy | hyy
    · simpa only [abs_of_nonneg hxx,abs_of_nonneg hyy] using h₁
    · simpa only [abs_of_nonneg hxx,abs_of_nonpos hyy,mul_neg,← sub_eq_add_neg] using h₂
    · simpa only [abs_of_nonpos hxx,abs_of_nonneg hyy] using h₃
    · simpa only [abs_of_nonpos hxx,abs_of_nonpos hyy,mul_neg,← sub_eq_add_neg] using h₄
  have hyprod : 0≤(1-|x|-Real.sqrt 3*|y|)*(1-|x|+Real.sqrt 3*|y|) := by
    apply mul_nonneg
    · linarith
    · have := mul_nonneg (Real.sqrt_nonneg 3) <| abs_nonneg y
      linarith
  have hxprod : |x| * (2*|x|-1)≤0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg x) <| by linarith
  have hxy : (Real.sqrt 3*|y|)^2=3*y^2 := by rw [mul_pow,Real.sq_sqrt <| by norm_num,sq_abs]
  nlinarith [sq_abs x,sq_abs y]

theorem exists_eisenstein_distance_sq_le_third (z : ℂ) :
    ∃n : Eis, Complex.normSq (z-eisEmbedding n)≤1/3 := by
  obtain ⟨n,hn⟩ := exists_nearest_eisenstein z
  let w := z-eisEmbedding n
  have hmin (u : Eis) : Complex.normSq w≤Complex.normSq (w-eisEmbedding u) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    apply pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa only [map_add,sub_add_eq_sub_sub] using (hn <| n+u)
  have hre : omega3.re= -(1/2:ℝ) := by norm_num [omega3]
  have h1 := hmin 1
  have hn1 := hmin <| -1
  have hω := hmin <| ActualEisensteinCoordinates.eval 0 1
  have hnω := hmin <| -(ActualEisensteinCoordinates.eval 0 1)
  have hη := hmin <| ActualEisensteinCoordinates.eval 1 1
  have hnη := hmin <| -(ActualEisensteinCoordinates.eval 1 1)
  have hs : Real.sqrt 3^2=3 := Real.sq_sqrt <| by norm_num
  simp only [map_one,map_neg,eisEmbedding_eval,Int.cast_zero,Int.cast_one,zero_add,one_mul,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,hre,omega3_im] at h1 hn1 hω hnω hη hnη
  refine ⟨n,?_⟩
  change Complex.normSq w≤1/3
  rw [Complex.normSq_apply,← sq,← sq]
  apply hexagon_norm_sq_bound
  · apply abs_le.mpr
    constructor <;> nlinarith
  · nlinarith [hη]
  · nlinarith [hnω]
  · nlinarith [hω]
  · nlinarith [hnη]

end CubicEisenstein
open scoped MatrixGroups

namespace CubicEisenstein

section

def integralBottomRow (M : SL(2,Eis)) : Fin 2 → Eis := fun j => M 1 j

section
variable (g : SL(2,ℂ))

def integralRowEnergy (v : Fin 2 → Eis) : ℝ :=
  rowEnergy <| rowOperator g fun j => eisEmbedding <| v j

lemma integralRowEnergy_sublevel_finite (C : ℝ) :
    Set.Finite {v : Fin 2 → Eis | integralRowEnergy g v≤C} := by
  apply Set.Finite.preimage rowCoordinates_injective.injOn (isCompact_closedBall _ _).finite_of_discrete |>.subset
  intro v hv
  change rowCoordinates v∈Metric.closedBall 0 (rowBound g*Real.sqrt C)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact coordinates_le_transformed_energy g v |>.trans
    <| mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (rowBound_pos g).le

end

lemma integral_height_action_matrix (M : SL(2,Eis)) (g : SL(2,ℂ)) :
    hyperbolicHeight (integralComplexMatrix M • (QuotientGroup.mk g : HyperbolicSpace))=
      (integralRowEnergy g <| integralBottomRow M)⁻¹ := by
  rfl

lemma integralRowEnergy_bottom_pos (g : SL(2,ℂ)) (M : SL(2,Eis)) :
    0 < integralRowEnergy g (integralBottomRow M) := by
  have h := hyperbolicHeight_pos <| integralComplexMatrix M • (QuotientGroup.mk g : HyperbolicSpace)
  rw [integral_height_action_matrix,inv_pos] at h
  exact h

theorem exists_maximal_integral_height (w : HyperbolicSpace) :
    ∃N : SL(2,Eis), ∀M : SL(2,Eis),
      hyperbolicHeight (integralComplexMatrix M • w)≤hyperbolicHeight (integralComplexMatrix N • w) := by
  induction w using Quotient.inductionOn with
  | _ g =>
    let P := Set.range integralBottomRow
    let C := integralRowEnergy g <| integralBottomRow 1
    let S := {v | integralRowEnergy g v≤C} ∩ P
    have hS := integralRowEnergy_sublevel_finite g C |>.inter_of_left P
    have hSne : S.Nonempty := by
      refine ⟨integralBottomRow 1,?_⟩
      change C≤C ∧ integralBottomRow 1∈Set.range integralBottomRow
      exact ⟨le_rfl,1,rfl⟩
    obtain ⟨v,hv,hmin⟩ := Set.exists_min_image S (integralRowEnergy g) hS hSne
    obtain ⟨N,hN⟩ := hv.2
    refine ⟨N,fun M => ?_⟩
    have hNM : integralRowEnergy g (integralBottomRow N)≤ integralRowEnergy g (integralBottomRow M) := by
      rw [hN]
      by_cases hM : integralRowEnergy g (integralBottomRow M)≤C
      · exact hmin _ ⟨hM,⟨M,rfl⟩⟩
      · exact hv.1.trans <| le_of_not_ge hM
    rw [integral_height_action_matrix,integral_height_action_matrix]
    exact inv_anti₀ (integralRowEnergy_bottom_pos g N) hNM

end
open scoped Matrix

def integralTranslation (n : Eis) : SL(2,Eis) :=
  ⟨!![1,n;0,1],by simp [Matrix.det_fin_two]⟩

def integralInversion : SL(2,Eis) :=
  ⟨!![0,-1;1,0],by simp [Matrix.det_fin_two]⟩

section
variable (n : Eis) (z : ℂ) (v : ℝ) (hv : 0<v)

lemma integralTranslation_action :
    integralComplexMatrix (integralTranslation n) • upperPoint z v hv=
      upperPoint (z+eisEmbedding n) v hv := by
  change (QuotientGroup.mk <| integralComplexMatrix (integralTranslation n)*upperSection z v hv : HyperbolicSpace)=
    QuotientGroup.mk (upperSection (z+eisEmbedding n) v hv)
  apply congrArg fun g : SL(2,ℂ) => (QuotientGroup.mk g : HyperbolicSpace)
  apply Subtype.ext
  change (integralComplexMatrix <| integralTranslation n : Matrix (Fin 2) (Fin 2) ℂ) *
    (upperSection z v hv : Matrix (Fin 2) (Fin 2) ℂ) =
    (upperSection (z + eisEmbedding n) v hv : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [integralComplexMatrix, Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integralTranslation,RingHom.mapMatrix_apply,Matrix.map_apply,upperSection,Matrix.mul_apply,
      Fin.sum_univ_two,div_eq_mul_inv] ; ring

lemma integralInversion_height :
    hyperbolicHeight (integralComplexMatrix integralInversion • upperPoint z v hv)=
      v/(‖z‖^2+v^2) := by
  have h10 : integralComplexMatrix integralInversion 1 0 = 1 := by
    change eisEmbedding 1 = 1
    exact map_one eisEmbedding
  rw [hyperbolicHeight_action_upperPoint, h10, show integralComplexMatrix integralInversion 1 1 = 0 by
    change eisEmbedding 0 = 0
    exact map_zero eisEmbedding]
  simp

end

theorem bianchi_ford_cover (w : HyperbolicSpace) :
    ∃M : SL(2,Eis), ∃z : ℂ, ∃v : ℝ, ∃hv : 0<v,
      integralComplexMatrix M • w=upperPoint z v hv ∧
      Complex.normSq z≤1/3 ∧ 1≤Complex.normSq z+v^2 ∧
      ∀R : SL(2,Eis),hyperbolicHeight (integralComplexMatrix R • upperPoint z v hv)≤v := by
  obtain ⟨N,hN⟩ := exists_maximal_integral_height w
  obtain ⟨z,v,hv,hpoint⟩ := upperPoint_surjective <| integralComplexMatrix N • w
  obtain ⟨n,hn⟩ := exists_eisenstein_distance_sq_le_third z
  let M := integralTranslation (-n)*N
  let z' := z-eisEmbedding n
  have hMw : integralComplexMatrix M • w=upperPoint z' v hv := by
    dsimp [M]
    rw [map_mul,mul_smul,← hpoint,integralTranslation_action,map_neg]
    rfl
  have hmax (R : SL(2,Eis)) :
      hyperbolicHeight (integralComplexMatrix R • upperPoint z' v hv)≤v := by
    have h := hN <| R*M
    rwa [map_mul,mul_smul,hMw,show hyperbolicHeight (integralComplexMatrix N • w)=v by
      rw [← hpoint,hyperbolicHeight_upperPoint]] at h
  have hinv := hmax integralInversion
  rw [integralInversion_height] at hinv
  have hunit : 1≤‖z'‖^2+v^2 := by
    have hm := div_le_iff₀ (by positivity) |>.mp hinv
    by_contra hh
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hh) hv
    linarith
  refine ⟨M,z',v,hv,hMw,hn,?_,hmax⟩
  simpa only [Complex.normSq_eq_norm_sq] using hunit

theorem bianchi_reduction_height_floor (w : HyperbolicSpace) :
    ∃M : SL(2,Eis), ∃z : ℂ, ∃v : ℝ, ∃hv : 0<v,
      integralComplexMatrix M • w=upperPoint z v hv ∧
      Complex.normSq z≤1/3 ∧ Real.sqrt (2/3)≤v := by
  obtain ⟨M,z,v,hv,hMw,hz,hunit,hmax⟩ := bianchi_ford_cover w
  refine ⟨M,z,v,hv,hMw,hz,?_⟩
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hv.le,by linarith⟩

def truncatedFordBox (T : ℝ) : Set (ℂ×ℝ) :=
  Metric.closedBall 0 1 ×ˢ Set.Icc (Real.sqrt <| 2/3) T

lemma truncatedFordBox_isCompact (T : ℝ) : IsCompact <| truncatedFordBox T :=
  isCompact_closedBall _ _ |>.prod isCompact_Icc

lemma mem_truncatedFordBox (z : ℂ) (v T : ℝ)
    (hz : Complex.normSq z≤1/3) (hv : Real.sqrt (2/3)≤v) (hT : v≤T) :
    (z,v)∈truncatedFordBox T := by
  refine ⟨?_,hv,hT⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  rw [Complex.normSq_eq_norm_sq] at hz
  nlinarith [norm_nonneg z]

end CubicEisenstein

namespace CubicEisenstein
open CubicKubota

lemma levelThree_finiteIndex : levelThree.FiniteIndex := by
  let : Finite <| Eis ⧸ ⟮(3:Eis)⟯ := finite_quotient_span <| by norm_num
  unfold levelThree
  infer_instance

def finiteCubicMultiplier : levelThree →* rootsOfUnity 3 ℂ where
  toFun M := rootsOfUnity.mkOfPowEq (complexCharacter M) <| complexCharacter_cube M
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    simp only [rootsOfUnity.coe_mkOfPowEq,map_one,OneMemClass.coe_one,Units.val_one]
  map_mul' M N := by
    apply Subtype.ext
    apply Units.ext
    simp only [rootsOfUnity.coe_mkOfPowEq,map_mul,Subgroup.coe_mul,Units.val_mul]

def globalKubotaKernel : Subgroup (SL(2,Eis)) := finiteCubicMultiplier.ker.map levelThree.subtype

lemma globalKubotaKernel_finiteIndex : globalKubotaKernel.FiniteIndex := by
  let := levelThree_finiteIndex
  let : finiteCubicMultiplier.ker.FiniteIndex := inferInstance
  constructor
  rw [globalKubotaKernel,Subgroup.index_map_subtype]
  exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := finiteCubicMultiplier.ker))
    <| Subgroup.FiniteIndex.index_ne_zero (H := levelThree)

@[simp] lemma finiteCubicMultiplier_coe (M : levelThree) :
    ((finiteCubicMultiplier M : ℂˣ) : ℂ)=complexCharacter M := rfl

lemma finiteCubicMultiplier_eq_one (M : levelThree) :
    finiteCubicMultiplier M=1 ↔ complexCharacter M=1 := by
  constructor
  · intro h
    have hc := congrArg (fun x : rootsOfUnity 3 ℂ => ((x:ℂˣ):ℂ)) h
    exact hc
  · intro h
    apply Subtype.ext
    apply Units.ext
    exact h

lemma globalKubotaKernel_mem (M : SL(2,Eis)) :
    M∈globalKubotaKernel ↔ ∃hM : M∈levelThree,complexCharacter ⟨M,hM⟩=1 := by
  constructor
  · rintro ⟨N,hN,hNM⟩
    subst M
    exact ⟨N.property,finiteCubicMultiplier_eq_one N |>.mp hN⟩
  · rintro ⟨hM,hc⟩
    exact ⟨⟨M,hM⟩,finiteCubicMultiplier_eq_one ⟨M,hM⟩ |>.mpr hc,rfl⟩

lemma finite_right_representatives {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃S : Finset G, ∀g : G,∃r∈S,r⁻¹*g∈H := by
  let : Fintype <| G ⧸ H := Fintype.ofFinite _
  let S := Finset.univ.image fun q : G ⧸ H => Quotient.out q
  refine ⟨S,fun g => ?_⟩
  let q : G ⧸ H := QuotientGroup.mk g
  refine ⟨Quotient.out q,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
  · exact QuotientGroup.leftRel_apply.mp <| Quotient.exact' <| Quotient.out_eq' q

theorem finiteIndex_ford_cover (H : Subgroup (SL(2,Eis))) [H.FiniteIndex] :
    ∃S : Finset (SL(2,Eis)), ∀w : HyperbolicSpace,
      ∃h : H, ∃r∈S, ∃z : ℂ, ∃v : ℝ, ∃hv : 0<v,
        integralComplexMatrix (h:SL(2,Eis)) • w=
          integralComplexMatrix r⁻¹ • upperPoint z v hv ∧
        Complex.normSq z≤1/3 ∧ Real.sqrt (2/3)≤v := by
  obtain ⟨S,hS⟩ := finite_right_representatives H
  refine ⟨S,fun w => ?_⟩
  obtain ⟨M,z,v,hv,hMw,hz,hfloor⟩ := bianchi_reduction_height_floor w
  obtain ⟨r,hr,hh⟩ := hS M
  refine ⟨⟨r⁻¹*M,hh⟩,r,hr,z,v,hv,?_,hz,hfloor⟩
  rw [map_mul,mul_smul,hMw]

end CubicEisenstein

end OAI
