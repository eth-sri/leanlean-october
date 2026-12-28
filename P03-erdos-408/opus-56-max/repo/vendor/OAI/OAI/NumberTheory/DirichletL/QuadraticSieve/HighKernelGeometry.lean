module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.RetainedDualBounds

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

namespace CanonicalQuadraticSieve

theorem finite_inverse_norm_square_sum (S : Finset (Ideal O)) (H)
    (hS : ∀ I ∈ S, I ≠ 0)
    (hH : ∀ I ∈ S, (Ideal.absNorm I : ℝ) ≤ H) :
    ∑ I ∈ S, 1/(Ideal.absNorm I : ℝ)^2 ≤ 1024 := by
  have hpos (I : Ideal O) (hI : I ∈ S) : 1 ≤ (Ideal.absNorm I : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun hz => hS I hI (Ideal.absNorm_eq_zero_iff.mp hz))
  have hbin (j : Fin (columnDyadicLength H+1)) :
      ∑ I ∈ divisorDyadicBin S H j, 1/(Ideal.absNorm I : ℝ)^2 ≤
        512 * (1/(2:ℝ))^j.val := by
    have hcount : (divisorDyadicBin S H j).card ≤ 128 * (2:ℝ)^j.val := by
      apply DescentFiberCost.finite_ideal_count_real _ _ (one_le_pow₀ (by norm_num))
      · intro I hI
        exact hS I (Finset.mem_filter.mp hI).1
      · intro I hI
        obtain ⟨hIS,hj⟩ := Finset.mem_filter.mp hI
        have hb := (divisorDyadicLabel_bounds H I (hpos I hIS) (hH I hIS)).2
        grind
    have hterm (I : Ideal O) (hI : I ∈ divisorDyadicBin S H j) :
        1/(Ideal.absNorm I : ℝ)^2 ≤ 4/((2:ℝ)^j.val)^2 := by
      obtain ⟨hIS,hj⟩ := Finset.mem_filter.mp hI
      have hb := (divisorDyadicLabel_bounds H I (hpos I hIS) (hH I hIS)).1
      rw [hj] at hb
      apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by positivity))).mpr
      nlinarith
    calc
      _ ≤ _ :=
        Finset.sum_le_sum hterm
      _ = (divisorDyadicBin S H j).card * (4/((2:ℝ)^j.val)^2) := by simp
      _ ≤ 128 * (2:ℝ)^j.val * (4/((2:ℝ)^j.val)^2) := by gcongr
      _ = 512 * (1/(2:ℝ))^j.val := by
        rw [div_pow,one_pow]
        field_simp
        ; ring
  rw [sum_divisorDyadicBins S H]
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun j _ => hbin j)
    _ = _ := by
      rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by norm_num)
    _ = 1024 := by norm_num

theorem HasSieveExponent.high_kernel {α } (h : HasSieveExponent α) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℝ,
      1 ≤ M → 1 ≤ N → 1 ≤ K →
      highKernelNorm M N K ≤ C * (M*N)^ε * (M + Real.sqrt (M/K)*N^α) := by
  intro ε hε
  obtain ⟨C,hC,hbound⟩ := h ε hε
  refine ⟨1024*C,by positivity,?_⟩
  intro M N K hM hN hK
  have hM0 : 0 ≤ M := by linarith
  have hK0 : 0 < K := by linarith
  let S := highSquareParts M K
  have hrow (A : Ideal O) (hA : A ∈ S) :
      sieveNorm (M/ Ideal.absNorm A ^2) N ≤
        C*(M*N)^ε*(M/ Ideal.absNorm A ^2 + N^α) := by
    have hb := highSquareParts_bounds M K hK0 A hA
    have hquot : M/(Ideal.absNorm A : ℝ)^2 ≤ M :=
      div_le_self hM0 (by nlinarith)
    apply (hbound _ N hb.2.2.2 hN).trans
    gcongr
  have hsum : ∑ A ∈ S, 1/(Ideal.absNorm A : ℝ)^2 ≤ 1024 := by
    apply finite_inverse_norm_square_sum S _
    · intro A hA
      exact (highSquareParts_bounds M K hK0 A hA).1.1
    · intro A hA
      exact (highSquareParts_bounds M K hK0 A hA).2.2.1
  have hcard : S.card ≤ 128*Real.sqrt (M/K) := show ((highSquareParts M K).card : ℝ) ≤ 128 * Real.sqrt (M/K) by
      by_cases hempty : highSquareParts M K = ∅
      · simp only [hempty,Finset.card_empty,Nat.cast_zero]
        positivity
      · obtain ⟨A,hA⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hb := highSquareParts_bounds M K hK0 A hA
        apply DescentFiberCost.finite_ideal_count_real _ _ (hb.2.1.trans hb.2.2.1)
        · intro I hI
          exact (highSquareParts_bounds M K hK0 I hI).1.1
        · intro I hI
          exact (highSquareParts_bounds M K hK0 I hI).2.2.1
  have hcoeff : 0 ≤ C*(M*N)^ε := by positivity
  calc
    _ ≤ _ :=
      by
          apply FiniteSieveOperator.squared_norm_le_of_energy _ _
            (Finset.sum_nonneg fun A _ => sieveNorm_nonneg _ _)
          intro a
          simp only [highKernelMatrix]
          rw [Finset.sum_coe_sort (highKernelRange M K)
            (fun I => ‖∑ J : idealRange N, quadraticRow J.val (OAI.CompletedGauss.primaryGenerator I) * a J‖^2), ← Finset.sum_fiberwise_of_maps_to (fun I hI => Finset.mem_image_of_mem OAI.QuadraticSquarefreeKernel.squarePart hI)]
          calc
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro A hA
              exact show ∑ I ∈ highSquarePartFiber M K A, ‖∑ J : idealRange N, quadraticRow J.val (OAI.CompletedGauss.primaryGenerator I) * a J‖^2 ≤ sieveNorm (M/(Ideal.absNorm A : ℝ)^2) N * ∑ J, ‖a J‖^2 by
                  let S := highSquarePartFiber M K A
                  let b : idealRange N → ℂ := fun J => idealZeroMask J.val (OAI.CompletedGauss.primaryGenerator A) * a J
                  let B : Matrix S (idealRange N) ℂ := fun I J =>
                    quadraticRow J.val (OAI.CompletedGauss.primaryGenerator (OAI.QuadraticSquarefreeKernel.squarefreePart I.val))
                  have hinj : Function.Injective (fun I : S => OAI.QuadraticSquarefreeKernel.squarefreePart I.val) := by
                    intro I I' heq
                    apply Subtype.ext
                    calc
                      I.val = _ := by
                        simpa only [(Finset.mem_filter.mp I.property).2] using (OAI.QuadraticSquarefreeKernel.squarePart_sq_mul_squarefreePart I.val).symm
                      _ = A^2 * OAI.QuadraticSquarefreeKernel.squarefreePart I'.val := by grind
                      _ = I'.val := by simpa only [(Finset.mem_filter.mp I'.property).2] using OAI.QuadraticSquarefreeKernel.squarePart_sq_mul_squarefreePart I'.val
                  have hrow (I : S) :
                      ∑ J : idealRange N, quadraticRow J.val (OAI.CompletedGauss.primaryGenerator I.val) * a J =
                      ∑ J : idealRange N, B I J * b J := by
                    apply Finset.sum_congr rfl
                    intro J _
                    have hI := (Finset.mem_filter.mp I.property).2
                    rw [show I.val = A^2 * OAI.QuadraticSquarefreeKernel.squarefreePart I.val by simpa only [hI] using (OAI.QuadraticSquarefreeKernel.squarePart_sq_mul_squarefreePart I.val).symm, canonical_quadraticRow_primary_squarefree J.val
                      (mem_idealRange.mp J.property).1]
                    ring
                  have hb (J : idealRange N) : ‖b J‖^2 ≤ ‖a J‖^2 := by
                    dsimp only [b]
                    unfold idealZeroMask
                    split_ifs <;> simp
                  rw [← Finset.sum_coe_sort S]
                  simp_rw [hrow]
                  exact (FiniteSieveOperator.energy_bound B b).trans
                    ((mul_le_mul_of_nonneg_right (by
                        apply family_squared_norm_le (fun I : S => OAI.QuadraticSquarefreeKernel.squarefreePart I.val)
                          (fun J : idealRange N => J.val) hinj Subtype.val_injective
                        · intro I
                          have hI := (Finset.mem_filter.mp I.property).1
                          have hA := (Finset.mem_filter.mp I.property).2
                          have hparts := (supported_square_parts I.val).mp ((mem_highKernelRange.mp hI).1)
                          refine ⟨hparts.2,(le_div_iff₀ (sq_pos_of_pos (by
                              rw [←hA]
                              exact_mod_cast Nat.pos_of_ne_zero (fun h => hparts.1.1 (Ideal.absNorm_eq_zero_iff.mp h))))).mpr ?_⟩
                          simpa only [mul_comm,show (Ideal.absNorm A : ℝ)^2* Ideal.absNorm (OAI.QuadraticSquarefreeKernel.squarefreePart I.val) = Ideal.absNorm I.val by
                              rw [←hA]
                              exact_mod_cast OAI.QuadraticSquarefreeKernel.norm_decomposition I.val] using (mem_highKernelRange.mp hI).2.1
                        · intro J
                          exact mem_idealRange.mp J.property) (by positivity)).trans
                      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ => hb J)
                        (sieveNorm_nonneg _ _)))
            _ = _ := (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ A ∈ S, C*(M*N)^ε*(M/(Ideal.absNorm A : ℝ)^2+N^α) :=
      Finset.sum_le_sum hrow
    _ = C*(M*N)^ε*(M* ∑ A ∈ S, 1/(Ideal.absNorm A : ℝ)^2 +S.card*N^α) := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      congr 1
      rw [Finset.mul_sum]
      ring
    _ ≤ C*(M*N)^ε*(M*1024+ 128*Real.sqrt (M/K) *N^α) := by gcongr
    _ ≤ 1024*C *(M*N)^ε*(M+Real.sqrt (M/K)*N^α) := by
      have hroot : 0 ≤ Real.sqrt (M/K)*N^α := by positivity
      nlinarith

end CanonicalQuadraticSieve

namespace CubicEisenstein

open scoped MatrixGroups

def bottomRowUnitary (c d) (r : ℝ)  :=
  !![star d/(r:ℂ),-star c/ r ;c/ r,d/ r]

lemma bottomRowUnitary_mem (c d) (r) (hr : r≠0)
    (hrow : ‖c‖^2+‖d‖^2=r^2) : bottomRowUnitary c d r∈Matrix.unitaryGroup (Fin 2) ℂ := by
  have hC : c*star c+d*star d=(r:ℂ)^2 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,← Complex.mul_conj',Complex.star_def] using
      congrArg (fun x : ℝ => (x:ℂ)) hrow
  simp only [Complex.star_def] at hC
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bottomRowUnitary,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,
      Complex.conj_ofReal] <;>
    field_simp [Complex.ofReal_ne_zero.mpr hr] <;> first | exact hC | grind | ring

lemma iwasawa_z_row_identities (a b c d : ℂ) (q : ℝ)
    (hq : q≠0) (hrow : (q:ℂ)=c*star c+d*star d) (hdet : a*d-b*c=1) :
    star d/ q +(a*star c+b*star d)/ q *c=a ∧
    -star c/ q +(a*star c+b*star d)/ q *d=b := by
  have hqC : (q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hq
  grind

def matrixHorizontal (g)  :=
  (g 0 0*star (g 1 0)+g 0 1*star (g 1 1))/ rowEnergy (complexBottomRow g)

lemma matrix_iwasawa_factor (g) :
    ∃k, k∈compactSubgroup ∧
      g=upperSection (matrixHorizontal g) (liftedHeight g) (liftedHeight_pos g)*k := by
  let q : ℝ := rowEnergy (complexBottomRow g)
  let r : ℝ := Real.sqrt q
  have hq := rowEnergy_pos _ (complexBottomRow_ne_zero g)
  have hr := Real.sqrt_pos.mpr hq
  have hr2 := Real.sq_sqrt hq.le
  have hz := iwasawa_z_row_identities _ _ _ _ q hq.ne' (show (q:ℂ)=g 1 0*star (g 1 0)+g 1 1*star (g 1 1) by
      simp only [q,rowEnergy,complexBottomRow,Complex.ofReal_add,Complex.ofReal_pow,
        ← Complex.mul_conj',Complex.star_def]) (by simpa only [Matrix.det_fin_two] using g.det_coe)
  let B := upperSection (matrixHorizontal g) (liftedHeight g) (liftedHeight_pos g)
  let U := bottomRowUnitary (g 1 0) (g 1 1) r
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hqrC : (r:ℂ)^2=q := by exact_mod_cast hr2
  let k : SL(2,ℂ) := B⁻¹*g
  refine ⟨k,?_,?_⟩
  · change (k:Matrix (Fin 2) (Fin 2) ℂ)∈Matrix.unitaryGroup (Fin 2) ℂ
    rw [show (k:Matrix (Fin 2) (Fin 2) ℂ)=U by
        change (B⁻¹:SL(2,ℂ)) * g=U
        rw [← show B*U=g by
            rw [show B= !![(r:ℂ)⁻¹,matrixHorizontal g*(r:ℂ);0,(r:ℂ)] by
                ext i j
                fin_cases i <;> fin_cases j <;>
                  simp [B,upperSection,show Real.sqrt (liftedHeight g)=r⁻¹ from Real.sqrt_inv q,Complex.ofReal_inv,div_eq_mul_inv]]
            ext i j
            fin_cases i <;> fin_cases j
            all_goals simp only [Matrix.mul_apply,Fin.sum_univ_two]
            · change (r:ℂ)⁻¹*(star (g 1 1)/(r:ℂ))+ matrixHorizontal g*(r:ℂ) *(g 1 0/(r:ℂ))=g 0 0
              calc
                _ = star (g 1 1)/q+matrixHorizontal g*g 1 0 := by
                  grind
                _ = _ := hz.1
            · change (r:ℂ)⁻¹*(-star (g 1 0)/(r:ℂ))+ matrixHorizontal g*(r:ℂ) *(g 1 1/(r:ℂ))=g 0 1
              calc
                _ = -star (g 1 0)/(q:ℂ)+matrixHorizontal g*g 1 1 := by
                  grind
                _ = _ := hz.2
            · change 0*(star (g 1 1)/(r:ℂ))+(r:ℂ)*(g 1 0/(r:ℂ))=g 1 0
              grind
            · change 0*(-star (g 1 0)/(r:ℂ))+(r:ℂ)*(g 1 1/(r:ℂ))=g 1 1
              grind,← Matrix.mul_assoc]
        have hi : (B⁻¹:SL(2,ℂ))*(B:Matrix (Fin 2) (Fin 2) ℂ)=1 := by
          simpa only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_one] using
            congrArg (fun M : SL(2,ℂ) => (M:Matrix (Fin 2) (Fin 2) ℂ)) (inv_mul_cancel B)
        grind]
    exact bottomRowUnitary_mem _ _ r hr.ne' (by
        rw [hr2]
        rfl)
  · dsimp [k,B]
    group

theorem upperPoint_surjective (w) :
    ∃z, ∃v, ∃hv, upperPoint z v hv=w := by
  induction w using Quotient.inductionOn with
  | _ g =>
    obtain ⟨k,hk,hg⟩ := matrix_iwasawa_factor g
    refine ⟨matrixHorizontal g,liftedHeight g,liftedHeight_pos g,?_⟩
    apply Quotient.sound
    apply QuotientGroup.leftRel_apply.mpr
    have hcancel : (upperSection (matrixHorizontal g) (liftedHeight g) (liftedHeight_pos g))⁻¹*g=k := by
      calc
        _ = _ :=
          congrArg (fun M => (upperSection (matrixHorizontal g) (liftedHeight g) (liftedHeight_pos g))⁻¹*M) hg
        _ = k := inv_mul_cancel_left _ _
    grind

end CubicEisenstein

namespace CubicEisenstein

lemma eisEmbedding_range_closed : IsClosed (Set.range eisEmbedding) := by
  let : DiscreteTopology periodLattice := by unfold periodLattice; infer_instance
  rw [show Set.range eisEmbedding=(fun z => 3*z) ⁻¹' periodLattice by
      ext z
      constructor
      · rintro ⟨n,rfl⟩
        exact three_embedding_mem n
      · intro hz
        obtain ⟨n,hn⟩ := periodPoint_bijective.2 ⟨3*z,hz⟩
        refine ⟨n,?_⟩
        exact mul_left_cancel₀ (by norm_num) (congrArg Subtype.val hn)]
  exact periodLattice.toAddSubgroup.isClosed_of_discreteTopology.preimage (by fun_prop)

lemma hexagon_norm_sq_bound (x y)
    (hx : |x|≤1/2)
    (h₁ : x+Real.sqrt 3*y≤1) (h₂ : x-Real.sqrt 3*y≤1)
    (h₃ : -x+Real.sqrt 3*y≤1) (h₄ : -x-Real.sqrt 3*y≤1) :
    x^2+y^2≤1/3 := by
  have hs : Real.sqrt 3 ^2=3 := by simp
  have ha : |x|+Real.sqrt 3*|y|≤1 := by
    rcases le_total 0 x with hxx | hxx <;> rcases le_total 0 y with hyy | hyy
    · grind
    · simpa only [abs_of_nonneg hxx,abs_of_nonpos hyy,mul_neg,← sub_eq_add_neg] using h₂
    · grind
    · simpa only [abs_of_nonpos hxx,abs_of_nonpos hyy,mul_neg,← sub_eq_add_neg] using h₄
  have hyprod : 0≤(1-|x|-Real.sqrt 3*|y|)*(1-|x|+Real.sqrt 3*|y|) := by
    apply mul_nonneg
    · linarith
    · have : 0≤Real.sqrt 3*|y| := by positivity
      linarith
  have hxprod : |x| * (2*|x|-1)≤0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg x) (by linarith)
  have hxy : (Real.sqrt 3*|y|)^2=3*y^2 := by grind
  nlinarith [sq_abs x]

end CubicEisenstein

open scoped MatrixGroups

namespace CubicEisenstein

section

local notation "O" => ActualEisensteinCubic.O

def integralBottomRow (M : SL(2,O))  := fun j => M 1 j

def integralRowEnergy (g) (v : Fin 2 → O)  :=
  rowEnergy (rowOperator g (fun j => eisEmbedding (v j)))

lemma integralRowEnergy_sublevel_finite (g) (C) :
    Set.Finite {v : Fin 2 → O | integralRowEnergy g v≤C} := by
  apply (Set.Finite.preimage rowCoordinates_injective.injOn ((isCompact_closedBall _ _).finite_of_discrete)).subset
  intro v hv
  change rowCoordinates v∈Metric.closedBall 0 (rowBound g*Real.sqrt C)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (coordinates_le_transformed_energy g v).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (rowBound_pos g).le)

lemma integral_height_action_matrix (M : SL(2,O)) (g) :
    hyperbolicHeight (integralComplexMatrix M • (QuotientGroup.mk g : HyperbolicSpace))=
      (integralRowEnergy g (integralBottomRow M))⁻¹ := by
  change (rowEnergy (complexBottomRow (integralComplexMatrix M*g)))⁻¹=_
  rw [complexBottomRow_mul]
  rfl

end

local notation "O" => ActualEisensteinCubic.O

def integralTranslation (n : O) : SL(2,O) :=
  ⟨!![1,n;0,1],by simp⟩

def integralInversion : SL(2,O) :=
  ⟨!![0,-1;1,0],by simp⟩

lemma integralTranslation_action (n) (z) (v) (hv : 0<v) :
    integralComplexMatrix (integralTranslation n) • upperPoint z v hv=
      upperPoint (z+eisEmbedding n) v hv := by
  change (QuotientGroup.mk (integralComplexMatrix (integralTranslation n)*upperSection z v hv) : HyperbolicSpace)=
    QuotientGroup.mk (upperSection (z+eisEmbedding n) v hv)
  apply congrArg (fun g : SL(2,ℂ) => (QuotientGroup.mk g : HyperbolicSpace))
  apply Subtype.ext
  change (integralComplexMatrix (integralTranslation n) : Matrix (Fin 2) (Fin 2) ℂ) *
    upperSection z v hv =
    upperSection (z + eisEmbedding n) v hv
  simp only [integralComplexMatrix, Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integralTranslation,RingHom.mapMatrix_apply,Matrix.map_apply,upperSection,Matrix.mul_apply,
      Fin.sum_univ_two,div_eq_mul_inv] ; ring

lemma integralInversion_height (z) (v) (hv : 0<v) :
    hyperbolicHeight (integralComplexMatrix integralInversion • upperPoint z v hv)=
      v/(‖z‖^2+v^2) := by
  rw [hyperbolicHeight_action_upperPoint, show integralComplexMatrix integralInversion 1 0 = 1 by
      exact map_one eisEmbedding, show integralComplexMatrix integralInversion 1 1 = 0 by
      exact map_zero eisEmbedding]
  simp

theorem bianchi_reduction_height_floor (w) :
    ∃M : SL(2,O), ∃z : ℂ, ∃v : ℝ, ∃hv : 0<v,
      integralComplexMatrix M • w=upperPoint z v hv ∧
      Complex.normSq z≤1/3 ∧ Real.sqrt (2/3)≤v := by
  obtain ⟨M,z,v,hv,hMw,hz,hunit,hmax⟩ := show ∃M : SL(2,O), ∃z : ℂ, ∃v : ℝ, ∃hv : 0<v, integralComplexMatrix M • w=upperPoint z v hv ∧ Complex.normSq z≤1/3 ∧ 1≤Complex.normSq z+v^2 ∧ ∀R : SL(2,O),hyperbolicHeight (integralComplexMatrix R • upperPoint z v hv)≤v by
      obtain ⟨N,hN⟩ := show ∃N : SL(2,O), ∀M : SL(2,O), hyperbolicHeight (integralComplexMatrix M • w)≤hyperbolicHeight (integralComplexMatrix N • w) by
          induction w using Quotient.inductionOn with
          | _ g =>
            let P : Set (Fin 2 → O) := Set.range integralBottomRow
            let C := integralRowEnergy g (integralBottomRow 1)
            let S : Set (Fin 2 → O) := {v | integralRowEnergy g v≤C} ∩ P
            obtain ⟨v,hv,hmin⟩ := Set.exists_min_image S (integralRowEnergy g) ((integralRowEnergy_sublevel_finite g C).inter_of_left P) (by
                refine ⟨integralBottomRow 1,?_⟩
                grind)
            obtain ⟨N,hN⟩ := hv.2
            refine ⟨N,fun M => ?_⟩
            rw [integral_height_action_matrix,integral_height_action_matrix]
            exact inv_anti₀ (by
                have h := hyperbolicHeight_pos (integralComplexMatrix N • QuotientGroup.mk g)
                rwa [integral_height_action_matrix,inv_pos] at h) (by grind)
      obtain ⟨z,v,hv,hpoint⟩ := upperPoint_surjective (integralComplexMatrix N • w)
      obtain ⟨n,hn⟩ := show ∃n : O, Complex.normSq (z-eisEmbedding n)≤1/3 by
          obtain ⟨n,hn⟩ := show ∃n : O, ∀m : O, ‖z-eisEmbedding n‖≤‖z-eisEmbedding m‖ by
              obtain ⟨y,hy,heq⟩ := eisEmbedding_range_closed.exists_infDist_eq_dist
                (Set.range_nonempty eisEmbedding) z
              obtain ⟨n,rfl⟩ := hy
              refine ⟨n,fun m => ?_⟩
              rw [← dist_eq_norm,← dist_eq_norm,← heq]
              exact Metric.infDist_le_dist_of_mem ⟨m,rfl⟩
          let w := z-eisEmbedding n
          have hmin (u : O) : Complex.normSq w≤Complex.normSq (w-eisEmbedding u) := by
            rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
            apply pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            simpa only [map_add,sub_add_eq_sub_sub] using hn (n+u)
          have h1 := hmin 1
          have hn1 := hmin (-1)
          have hω := hmin (ActualEisensteinCoordinates.eval 0 1)
          have hnω := hmin (- ActualEisensteinCoordinates.eval 0 1)
          have hη := hmin (ActualEisensteinCoordinates.eval 1 1)
          have hnη := hmin (- ActualEisensteinCoordinates.eval 1 1)
          have hs : Real.sqrt 3 ^2=3 := by simp
          simp only [map_one,map_neg,eisEmbedding_eval,Int.cast_zero,Int.cast_one,zero_add,one_mul,
            Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
            Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,show omega3.re= -(1/2) by norm_num [omega3],omega3_im] at h1 hn1 hω hnω hη hnη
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
      let M : SL(2,O) := integralTranslation (-n)*N
      let z' := z-eisEmbedding n
      have hMw : integralComplexMatrix M • w=upperPoint z' v hv := by
        dsimp [M]
        rw [map_mul,mul_smul,← hpoint,integralTranslation_action,map_neg]
        rfl
      have hNv : hyperbolicHeight (integralComplexMatrix N • w)=v := by
        rw [← hpoint,hyperbolicHeight_upperPoint]
      have hmax (R : SL(2,O)) :
          hyperbolicHeight (integralComplexMatrix R • upperPoint z' v hv)≤v := by
        have h := hN (R*M)
        rwa [map_mul,mul_smul,hMw,hNv] at h
      have hinv := hmax integralInversion
      rw [integralInversion_height] at hinv
      have hden : 0<‖z'‖^2+v^2 := by positivity
      refine ⟨M,z',v,hv,hMw,hn,?_,hmax⟩
      simpa only [Complex.normSq_eq_norm_sq] using by
          nlinarith [(div_le_iff₀ hden).mp hinv]
  refine ⟨M,z,v,hv,hMw,hz,?_⟩
  apply (Real.sqrt_le_iff).mpr
  grind

def truncatedFordBox (T : ℝ) : Set (ℂ×ℝ) :=
  Metric.closedBall 0 1 ×ˢ Set.Icc (Real.sqrt (2/3)) T

lemma truncatedFordBox_isCompact (T) : IsCompact (truncatedFordBox T) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

end CubicEisenstein

namespace CubicEisenstein

open CubicKubota

local notation "O" => ActualEisensteinCubic.O

lemma levelThree_finiteIndex : levelThree.FiniteIndex := by
  let : Finite (O ⧸ Ideal.span {(3:O)}) := finite_quotient_span (by norm_num)
  unfold levelThree
  infer_instance

def finiteCubicMultiplier : levelThree →* rootsOfUnity 3 ℂ where
  toFun M := rootsOfUnity.mkOfPowEq (complexCharacter M) (complexCharacter_cube M)
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    simp
  map_mul' M N := by
    apply Subtype.ext
    apply Units.ext
    simp

def globalKubotaKernel : Subgroup (SL(2,O)) := finiteCubicMultiplier.ker.map levelThree.subtype

lemma globalKubotaKernel_finiteIndex : globalKubotaKernel.FiniteIndex := by
  let : levelThree.FiniteIndex := levelThree_finiteIndex
  let : finiteCubicMultiplier.ker.FiniteIndex := inferInstance
  constructor
  rw [globalKubotaKernel,Subgroup.index_map_subtype]
  exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := finiteCubicMultiplier.ker))
    (Subgroup.FiniteIndex.index_ne_zero (H := levelThree))

@[simp] lemma finiteCubicMultiplier_coe (M : levelThree) :
    ((finiteCubicMultiplier M : ℂˣ) : ℂ)=complexCharacter M := rfl

lemma finiteCubicMultiplier_eq_one (M) :
    finiteCubicMultiplier M=1 ↔ complexCharacter M=1 := by
  constructor
  · intro h
    simpa  using congrArg (fun x : rootsOfUnity 3 ℂ => ((x:ℂˣ):ℂ)) h
  · intro h
    apply Subtype.ext
    apply Units.ext
    simpa  using h

lemma globalKubotaKernel_mem (M) :
    M∈globalKubotaKernel ↔ ∃hM : M∈levelThree,complexCharacter ⟨M,hM⟩=1 := by
  constructor
  · rintro ⟨N,hN,hNM⟩
    subst M
    exact ⟨N.property,(finiteCubicMultiplier_eq_one N).mp hN⟩
  · rintro ⟨hM,hc⟩
    exact ⟨⟨M,hM⟩,(finiteCubicMultiplier_eq_one _).mpr hc,rfl⟩

lemma finite_right_representatives {G } [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃S : Finset G, ∀g : G,∃r∈S,r⁻¹*g∈H := by
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let S : Finset G := Finset.univ.image (fun q : G ⧸ H => Quotient.out q)
  refine ⟨S,fun g => ?_⟩
  let q : G ⧸ H := QuotientGroup.mk g
  refine ⟨Quotient.out q,?_, QuotientGroup.leftRel_apply.mp (Quotient.exact' (Quotient.out_eq' q))⟩
  · grind

theorem finiteIndex_ford_cover (H : Subgroup (SL(2,O))) [H.FiniteIndex] :
    ∃S : Finset (SL(2,O)), ∀w : HyperbolicSpace,
      ∃h : H, ∃r∈S, ∃z : ℂ, ∃v : ℝ, ∃hv : 0<v,
        integralComplexMatrix h • w=
          integralComplexMatrix r⁻¹ • upperPoint z v hv ∧
        Complex.normSq z≤1/3 ∧ Real.sqrt (2/3)≤v := by
  obtain ⟨S,hS⟩ := finite_right_representatives H
  refine ⟨S,fun w => ?_⟩
  obtain ⟨M,z,v,hv,hMw,hz,hfloor⟩ := bianchi_reduction_height_floor w
  obtain ⟨r,hr,hh⟩ := hS M
  refine ⟨⟨r⁻¹*M,hh⟩,r,hr,z,v,hv,?_,hz,hfloor⟩
  rw [map_mul,mul_smul,hMw]
