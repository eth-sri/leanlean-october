module

public import OAI.NumberTheory.DirichletL.Eisenstein.CubeResidueStrata

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

namespace CubicKubota

open CubicEisenstein

open scoped MatrixGroups

variable (A : levelTwo) (p : Eis) (hp : Prime p) (hprimary : lambda^2∣p-1)

def actualCubeCuspPhaseSum
    (w:Fin 4→ℂ)  :=
  ∑' r:Eis⧸Ideal.span {p^3},
    let d:=actualCubeCuspData A p (GaussianShiftedPartition.representative (p^3) r) hp hprimary
    w d.exponent * complexCharacter ⟨d.matrix*(A:SL(2,Eis))⁻¹,d.congruent⟩

variable (hA : lambda^2∣((A:SL(2,Eis)) 0 0)-1)
include hA

theorem actualCubeCuspPhaseSum_coprime
    (hC:IsCoprime ((A:SL(2,Eis)) 1 0) p) (w) :
    actualCubeCuspPhaseSum A p hp hprimary w =
      w 0* Ideal.absNorm (Ideal.span {p}) ^2*(Ideal.absNorm (Ideal.span {p}) -1)+w 3 := by
  let e:=cubeResidueStrataEquiv p hp hprimary
  let a:=cubeCuspAffineEquiv p ((A:SL(2,Eis)) 0 0) ((A:SL(2,Eis)) 1 0) hprimary hC
  let d (r:Eis⧸Ideal.span {p^3}):=actualCubeCuspData (A:SL(2,Eis)) p
    (GaussianShiftedPartition.representative (p^3) r) hp hprimary
  let phi (s:CubeResidueStrata p):=w s.1*cubeStratumSymbol p ((A:SL(2,Eis)) 1 0) s.1 s.2
  have hpoint (r:Eis⧸Ideal.span {p^3}):
      w (d r).exponent*complexCharacter ⟨(d r).matrix*(A:SL(2,Eis))⁻¹,(d r).congruent⟩=
        phi (e.symm (a r)) := by
    rw [(d r).comparison_phase A hp hprimary hA hC]
    change phi ((d r).stratum hp.ne_zero)=phi _
    apply congrArg phi
    apply e.injective
    rw [e.apply_symm_apply]
    change cubeResidueStratumMap p ((d r).stratum hp.ne_zero)=a r
    rw [(d r).stratum_map hp.ne_zero, ←cubeCuspAffineEquiv_mk p ((A:SL(2,Eis)) 0 0) ((A:SL(2,Eis)) 1 0)
      (GaussianShiftedPartition.representative (p^3) r) hprimary hC,
      GaussianShiftedPartition.representative_spec]
  let (j:Fin 4):Finite (Eis⧸Ideal.span {p^(3-j.val)}) :=
    finite_quotient_span (pow_ne_zero _ hp.ne_zero)
  let (j:Fin 4):Finite (CubicUnitResidue (p^(3-j.val))) := inferInstance
  calc
    _ = _ := by
      unfold actualCubeCuspPhaseSum
      exact tsum_congr hpoint
    _ = _ := a.tsum_eq (fun r => phi _)
    _ = _ := e.symm.tsum_eq phi
    _ = _ := by
      rw [Summable.of_finite.tsum_sigma,tsum_fintype]
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_mul_left (f := cubeStratumSymbol p ((A:SL(2,Eis)) 1 0) j) (a := w j)
    _ = _ := show ∑ j:Fin 4, w j * ∑' b:CubicUnitResidue (p^(3-j.val)), cubeStratumSymbol p ((A:SL(2,Eis)) 1 0) j b = w 0*(Ideal.absNorm (Ideal.span {p}):ℂ)^2*((Ideal.absNorm (Ideal.span {p}):ℂ)-1)+w 3 by
        simp_rw [cubeStratumSymbol_sum p ((A:SL(2,Eis)) 1 0) hp hprimary hC]
        simp [Fin.sum_univ_succ]
        ring

theorem actualCubeCuspPhaseSum_dvd
    (hC:p∣ (A:SL(2,Eis)) 1 0) (w) :
    actualCubeCuspPhaseSum A p hp hprimary w =
      w 0* Ideal.absNorm (Ideal.span {p}) ^3 := by
  let d (r:Eis⧸Ideal.span {p^3}):=actualCubeCuspData (A:SL(2,Eis)) p
    (GaussianShiftedPartition.representative (p^3) r) hp hprimary
  have hpoint (r:Eis⧸Ideal.span {p^3}):
      w (d r).exponent*complexCharacter ⟨(d r).matrix*(A:SL(2,Eis))⁻¹,(d r).congruent⟩=w 0 := by
    have hj:((d r).exponent:ℕ)=0:=cube_exponent_zero_of_lower_divisible
      (A:SL(2,Eis)) (d r).matrix p _ _ hp hC (d r).first
    have hj':(d r).exponent=0:=Fin.ext hj
    let N:levelTwo:=⟨(d r).matrix,comparison_levelTwo A (d r).matrix (d r).congruent⟩
    have hphase:=levelTwo_cube_zero_phase A N p
      (GaussianShiftedPartition.representative (p^3) r) hprimary hA
      (comparison_primary _ _ (d r).congruent hA)
      (by simpa only [hj,pow_zero,one_mul] using (d r).first)
      (by simpa only [hj,Nat.sub_zero] using (d r).lower_eq hp.ne_zero)
      (d r).congruent
    grind
  calc
    _ = _ := by
      unfold actualCubeCuspPhaseSum
      exact tsum_congr hpoint
    _ = Nat.card (Eis⧸Ideal.span {p^3}) *w 0 := by
      simp
    _ = _ := by
      change Ideal.absNorm (Ideal.span {p^3}) *w 0 = _
      rw [←Ideal.span_singleton_pow,map_pow,Nat.cast_pow]
      ring

end CubicKubota

namespace CubicEisenstein

section

open scoped MatrixGroups

section

open CubicJacobiGlobal

local notation "ramLambda" => (omega-1:Eis)

lemma onceCusp_trace_lambda : ramifiedTraceLambda*ramLambda=3*omega^2 := by
  unfold ramifiedTraceLambda
  linear_combination -ramified_omega_relation

lemma onceCusp_lambda_dvd_trace : ramLambda∣ramifiedTraceLambda := by
  refine ⟨-omega,?_⟩
  unfold ramifiedTraceLambda
  linear_combination ramified_omega_relation

section
variable (u : Eisˣ)

def onceCuspScale  := u *ramifiedTraceLambda

def onceCuspComplement  := - ↑u⁻¹ *ramifiedTraceLambda

lemma onceCusp_scale_complement : onceCuspScale u*onceCuspComplement u=3 := by
  calc
    _ = -(u* ↑u⁻¹)*ramifiedTraceLambda^2 := by
      unfold onceCuspScale onceCuspComplement; ring
    _ = 3 := by simp [ramifiedTraceLambda_square]

lemma onceCusp_scale_ne_zero : onceCuspScale u≠0 := by
  grind [onceCusp_scale_complement]

lemma onceCusp_scale_lambda : 3 ∣onceCuspScale u*ramLambda := by
  refine ⟨u*omega^2,?_⟩
  simp only [onceCuspScale,mul_assoc,onceCusp_trace_lambda]
  ring

lemma onceCusp_complement_lambda : ramLambda∣onceCuspComplement u :=
  onceCusp_lambda_dvd_trace.mul_left _

end

abbrev OnceRamifiedData := Fin 3×UnitLowerData

variable (u : Eisˣ)

def onceRamifiedToPrimitive (p:OnceRamifiedData) : PrimitiveRow := by
  let b:=omega^p.1.val*p.2.1.val
  let d:=p.2.2.val.val
  refine ⟨![onceCuspScale u*(b-d),d],?_,?_,p.2.2.val.2⟩
  · change IsCoprime (onceCuspScale u*(b-d)) d
    apply (show IsCoprime (onceCuspScale u) p.2.2.val.val by
        apply (isCoprime_mul_unit_left_left u.isUnit _ _).mpr
        exact (primary_coprime_three p.2.2.val.val (primaryLower_primary p.2.2.val)).symm.of_isCoprime_of_dvd_left ⟨-ramifiedTraceLambda,by linear_combination ramifiedTraceLambda_square⟩).mul_left
    apply IsCoprime.symm
    apply (isCoprime_right_congr_of_dvd d (b-d) b ⟨-1,by ring⟩).mpr
    exact ((isCoprime_mul_unit_left_left ((omega_primitive.isUnit (by decide)).pow _) _ _).mpr
      p.2.2.2).symm
  · change (3:Eis)∣onceCuspScale u*(b-d)
    have hb:ramLambda∣b-1:=(halfPrimaryFromAssociate (p.1,p.2.1)).2
    have hd:ramLambda∣d-1:=halfPrimary_lambda_dvd_three.trans p.2.2.val.2
    have hbd:ramLambda∣b-d:=by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub hb hd
    obtain ⟨k,hk⟩:=hbd
    rw [hk,←mul_assoc]
    exact (onceCusp_scale_lambda u).mul_right k

lemma onceRamifiedToPrimitive_bijective :
    Function.Bijective (onceRamifiedToPrimitive u) := by
  constructor
  · rintro ⟨j,a,d,had⟩ ⟨k,b,e,hbe⟩ h
    have hrow:=congrArg Subtype.val h
    have hde:d=e:=Subtype.ext (congrFun hrow 1)
    subst e
    have he:=congrFun hrow 0
    have hp:=halfPrimaryFromAssociate_injective (show halfPrimaryFromAssociate (j,a)=halfPrimaryFromAssociate (k,b) by
        apply Subtype.ext
        change omega^j.val*a.val=omega^k.val*b.val
        linear_combination mul_left_cancel₀ (onceCusp_scale_ne_zero u) he)
    grind
  · intro r
    obtain ⟨k,hk⟩:=r.2.2.1
    let d:PrimaryLower:=⟨r.val 1,r.2.2.2⟩
    let b:HalfPrimary:=⟨onceCuspComplement u*k+d.val,by
      have hh:=dvd_add ((onceCusp_complement_lambda u).mul_right k)
        (halfPrimary_lambda_dvd_three.trans d.2)
      grind⟩
    let p:=halfPrimaryAssociateEquiv.symm b
    have hp:omega^p.1.val*p.2.val=b.val:=
      congrArg Subtype.val (halfPrimaryAssociateEquiv.apply_symm_apply b)
    have hr:onceCuspScale u*(b.val-d.val)=r.val 0:=by
      grind [onceCusp_scale_complement]
    refine ⟨(p.1,⟨p.2,d,by
        have hb:IsCoprime b.val d.val:=by
          apply IsCoprime.symm
          exact (isCoprime_right_congr_of_dvd d.val (b.val-d.val) b.val ⟨-1,by ring⟩).mp ((hr ▸ r.2.1).of_isCoprime_of_dvd_left (dvd_mul_left _ _)).symm
        rw [←hp] at hb
        exact hb.of_isCoprime_of_dvd_left (dvd_mul_left _ _)⟩),Subtype.ext ?_⟩
    funext i
    fin_cases i
    · change onceCuspScale u*(omega^p.1.val*p.2.val-d.val)=r.val 0
      grind
    · rfl

def onceRamifiedEquiv  :=
  Equiv.ofBijective _ (onceRamifiedToPrimitive_bijective u)

lemma onceRamified_row_phase (p) :
    (cosetCharacter (primitiveRowEquiv.symm (onceRamifiedEquiv u p)))⁻¹=
      eisEmbedding (symbol (onceCuspScale u*omega^p.1.val) p.2.2.val.val)*
        eisEmbedding (symbol p.2.2.val.val p.2.1.val) := by
  rw [inverse_cosetCharacter_eq_row_symbol,primitiveRowEquiv_symm_row]
  change eisEmbedding (symbol (onceCuspScale u*(omega^p.1.val*p.2.1.val-p.2.2.val.val))
    p.2.2.val.val)=_
  rw [show symbol (onceCuspScale u*(omega^p.1.val*p.2.1.val-p.2.2.val.val)) p.2.2.val.val= symbol (onceCuspScale u*omega^p.1.val *p.2.1.val) p.2.2.val.val from symbol_congr ⟨-onceCuspScale u,by ring⟩,symbol_mul_numerator _ _ _ (primaryLower_primary p.2.2.val),
    symbol_reciprocity p.2.1.val p.2.2.val.val (primaryLower_ne_zero p.2.1)
      (primaryLower_ne_zero p.2.2.val) (primaryLower_primary p.2.1)
        (primaryLower_primary p.2.2.val),map_mul]

end

open CubicJacobiGlobal

variable (u : Eisˣ)

def diagonalPrimitiveMap (v:PrimitiveRow) : PrimitiveRow :=
  ⟨![(u:Eis)^2*v.val 0,v.val 1],by
    refine ⟨?_,?_,v.2.2.2⟩
    · exact (isCoprime_mul_unit_left_left (u.isUnit.pow 2) _ _).mpr v.2.1
    · exact v.2.2.1.mul_left _⟩

def diagonalPrimitiveEquiv : PrimitiveRow≃PrimitiveRow where
  toFun:=diagonalPrimitiveMap u
  invFun:=diagonalPrimitiveMap u⁻¹
  left_inv v:=by
    apply Subtype.ext
    funext i
    fin_cases i
    · change (↑u⁻¹:Eis)^2*((u:Eis)^2*v.val 0)=v.val 0
      rw [←mul_assoc,←mul_pow]
      simp
    · rfl
  right_inv v:=by
    apply Subtype.ext
    funext i
    fin_cases i
    · change (u:Eis)^2*((↑u⁻¹:Eis)^2*v.val 0)=v.val 0
      rw [←mul_assoc,←mul_pow]
      simp
    · rfl

lemma rowOperator_unitCuspDiagonal (v) :
    rowOperator (integralComplexMatrix (unitCuspDiagonal u))
      (embeddedRow (primitiveRowEquiv.symm v))=
      eisEmbedding (↑u⁻¹) •
        embeddedRow (primitiveRowEquiv.symm (diagonalPrimitiveEquiv u v)) := by
  simp only [embeddedRow, Function.comp_def, primitiveRowEquiv_symm_row]
  rw [rowOperator_apply]
  funext i
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    integralComplexMatrix_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change eisEmbedding (v.val 0) * eisEmbedding u +
      eisEmbedding (v.val 1) * eisEmbedding 0 =
      eisEmbedding (↑u⁻¹) * eisEmbedding (u ^ 2 * v.val 0)
    simp only [map_zero, mul_zero, add_zero, map_mul, pow_two]
    have hu : eisEmbedding (↑u⁻¹) * eisEmbedding u = 1 := by
      rw [← map_mul]
      simp
    grind
  · change eisEmbedding (v.val 0) * eisEmbedding 0 +
      eisEmbedding (v.val 1) * eisEmbedding (↑u⁻¹) =
      eisEmbedding (↑u⁻¹) * eisEmbedding (v.val 1)
    grind

lemma rowEnergy_unit_smul (v) :
    rowEnergy (eisEmbedding u • v)=rowEnergy v := by
  simp only [rowEnergy,Pi.smul_apply,smul_eq_mul,norm_mul,
    GaussGeneratorTransport.norm_eisEmbedding_unit,one_mul]

lemma diagonal_ray_summand (g) (s) (v) :
    summand (integralComplexMatrix (unitCuspDiagonal u)*g) s (primitiveRowEquiv.symm v)=
      eisEmbedding (symbol ((↑u⁻¹:Eis)^2) (v.val 1))*
        summand g s (primitiveRowEquiv.symm (diagonalPrimitiveEquiv u v)) := by
  rw [summand,←rowOperator_mul,rowOperator_unitCuspDiagonal,map_smul,rowEnergy_unit_smul,show (cosetCharacter (primitiveRowEquiv.symm v))⁻¹= eisEmbedding (symbol (↑u⁻¹ ^2) (v.val 1))* (cosetCharacter (primitiveRowEquiv.symm (diagonalPrimitiveEquiv u v)))⁻¹ by
      simp only [inverse_cosetCharacter_eq_row_symbol,primitiveRowEquiv_symm_row]
      change eisEmbedding (symbol (v.val 0) (v.val 1))=
        eisEmbedding (symbol (↑u⁻¹ ^2) (v.val 1))*
          eisEmbedding (symbol (u^2*v.val 0) (v.val 1))
      rw [←map_mul,←symbol_mul_numerator _ _ _ (lambda_sq_dvd_three.trans v.2.2.2)]
      congr 2
      rw [←mul_assoc,←mul_pow]
      simp,
    summand]
  ring

end

section

open CubicJacobiGlobal

def affineLowerTerm (q r:Eis) (z) (v) (s:ℂ) (a d:Eis)  :=
  eisEmbedding (symbol r d)*eisEmbedding (symbol d a) *
    (v/(‖eisEmbedding (q*a)*z+eisEmbedding d‖^2+
      ‖eisEmbedding (q*a)‖^2*v^2):ℝ) ^s

lemma affineLowerTerm_mul_ray (q r t:Eis) (z) (v) (s) (a d:PrimaryLower) :
    eisEmbedding (symbol t d.val)*affineLowerTerm q r z v s a.val d.val=
      affineLowerTerm q (t*r) z v s a.val d.val := by
  rw [affineLowerTerm,affineLowerTerm,symbol_mul_numerator _ _ _ (primaryLower_primary d),
    map_mul eisEmbedding (symbol t d.val) (symbol r d.val)]
  ring

variable (u : Eisˣ)

lemma onceRamified_summand (z) (v) (hv:0<v) (s) (p) :
    summand (integralComplexMatrix (lowerCuspMatrix (onceCuspScale u))*upperSection z v hv) s
      (primitiveRowEquiv.symm (onceRamifiedEquiv u p))=
      affineLowerTerm (onceCuspScale u*omega^p.1.val) (onceCuspScale u*omega^p.1.val)
        z v s p.2.1.val p.2.2.val.val := by
  let r:Fin 2→ℂ:=![eisEmbedding (onceCuspScale u*omega^p.1.val *p.2.1.val),
    eisEmbedding p.2.2.val.val]
  rw [summand,←rowOperator_mul,show rowOperator (integralComplexMatrix (lowerCuspMatrix (onceCuspScale u))) (embeddedRow (primitiveRowEquiv.symm (onceRamifiedEquiv u p)))=r by
      rw [embeddedRow, primitiveRowEquiv_symm_row, rowOperator_lowerCusp]
      funext i
      fin_cases i <;>
        simp [onceRamifiedEquiv, Equiv.ofBijective_apply, onceRamifiedToPrimitive,
          r, map_mul, map_sub, mul_sub, mul_assoc],rowEnergy_upperSection,onceRamified_row_phase]
  change _= eisEmbedding (symbol (onceCuspScale u*omega^p.1.val) p.2.2.val.val)*
    eisEmbedding (symbol p.2.2.val.val p.2.1.val) *(v/heightDenominator z v r:ℝ)^s
  rw [show (v/heightDenominator z v r:ℝ)= ((heightDenominator z v r/v:ℝ):ℂ) ⁻¹ by simp,Complex.inv_cpow_ofReal_nonneg (div_nonneg (heightDenominator_pos z v hv r (by
          intro hh
          exact eisEmbedding_ne_zero (primaryLower_ne_zero p.2.2.val) (congrFun hh 1))).le hv.le),Complex.cpow_neg]

variable (t : Eisˣ)

def diagonalOnceCuspIndex  :=
  (onceRamifiedEquiv t).trans ((diagonalPrimitiveEquiv u).symm.trans primitiveRowEquiv.symm)

def diagonalUnitCuspIndex  :=
  (unitLowerEquiv t).trans ((diagonalPrimitiveEquiv u).symm.trans primitiveRowEquiv.symm)

variable (z : ℂ) (v : ℝ) (hv : 0<v) (s : ℂ)

lemma diagonal_once_summand (p) :
    summand (integralComplexMatrix (unitCuspDiagonal u)*
      (integralComplexMatrix (lowerCuspMatrix (onceCuspScale t))*upperSection z v hv)) s
      (diagonalOnceCuspIndex u t p)=
      affineLowerTerm (onceCuspScale t*omega^p.1.val)
        (↑u⁻¹ ^2*(onceCuspScale t*omega^p.1.val)) z v s p.2.1.val p.2.2.val.val := by
  change summand _ _ (primitiveRowEquiv.symm
    ((diagonalPrimitiveEquiv u).symm (onceRamifiedEquiv t p)))=_
  rw [diagonal_ray_summand,Equiv.apply_symm_apply,onceRamified_summand]
  exact affineLowerTerm_mul_ray _ _ _ _ _ _ p.2.1 p.2.2.val

lemma diagonal_unit_summand (p) :
    summand (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix t) *upperSection z v hv) s
      (diagonalUnitCuspIndex u t p)=
      affineLowerTerm t (↑u⁻¹ ^2* t) z v s p.1.val p.2.val.val := by
  rw [mul_assoc]
  change summand _ _ (primitiveRowEquiv.symm
    ((diagonalPrimitiveEquiv u).symm (unitLowerEquiv t p)))=_
  rw [diagonal_ray_summand,Equiv.apply_symm_apply,unitLower_summand]
  exact affineLowerTerm_mul_ray _ _ _ _ _ _ p.1 p.2.val

theorem diagonal_once_eisenstein_rows :
    eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      (integralComplexMatrix (lowerCuspMatrix (onceCuspScale t))*upperSection z v hv)) s=
      ∑'p:OnceRamifiedData,affineLowerTerm (onceCuspScale t*omega^p.1.val)
        (↑u⁻¹ ^2*(onceCuspScale t*omega^p.1.val)) z v s p.2.1.val p.2.2.val.val := by
  rw [eisenstein,←(diagonalOnceCuspIndex u t).tsum_eq]
  exact tsum_congr (diagonal_once_summand u t z v hv s)

theorem diagonal_unit_eisenstein_rows :
    eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix t) *upperSection z v hv) s=
      ∑'p:UnitLowerData,affineLowerTerm t (↑u⁻¹ ^2* t)
        z v s p.1.val p.2.val.val := by
  rw [eisenstein,←(diagonalUnitCuspIndex u t).tsum_eq]
  exact tsum_congr (diagonal_unit_summand u t z v hv s)

end

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

section
variable (b : ActualEisensteinCubic.O)

def eisensteinCoordinateMul (x : Fin 2→ℝ) : Fin 2→ℝ :=
  ![(ActualEisensteinCoordinates.coords b).1 • x 0-(ActualEisensteinCoordinates.coords b).2 • x 1,
    (ActualEisensteinCoordinates.coords b).2 • x 0+
      ((ActualEisensteinCoordinates.coords b).1-(ActualEisensteinCoordinates.coords b).2) • x 1]

def eisensteinTorusMul : UnitAddTorus (Fin 2)→+UnitAddTorus (Fin 2) where
  toFun t :=
    ![(ActualEisensteinCoordinates.coords b).1 • t 0-(ActualEisensteinCoordinates.coords b).2 • t 1,
      (ActualEisensteinCoordinates.coords b).2 • t 0+
        ((ActualEisensteinCoordinates.coords b).1-(ActualEisensteinCoordinates.coords b).2) • t 1]
  map_zero' := by simp
  map_add' t s := by ext i;fin_cases i <;> simp [smul_add] <;> abel

lemma periodVector_coordinateMul (x) :
    periodVector (eisensteinCoordinateMul b x)=eisEmbedding b*periodVector x := by
  rw [periodVector_apply,periodVector_apply,show eisEmbedding b=((ActualEisensteinCoordinates.coords b).1:ℂ)+ ((ActualEisensteinCoordinates.coords b).2:ℂ)*omega3 by simpa only [ActualEisensteinCubic.eisEmbedding_eval] using (congrArg eisEmbedding (ActualEisensteinCoordinates.eval_coords b)).symm]
  simp only [eisensteinCoordinateMul,Matrix.cons_val_zero,Matrix.cons_val_one,
    zsmul_eq_mul]
  push_cast
  linear_combination -(3* (ActualEisensteinCoordinates.coords b).2 * x 1)*EisensteinEmbedding.omega3_sq

lemma eisensteinTorusMul_periodTorus (z) :
    eisensteinTorusMul b (periodTorus z)=periodTorus (eisEmbedding b*z) := by
  obtain ⟨x,rfl⟩ := periodVector.surjective z
  rw [←periodVector_coordinateMul,periodTorus_periodVector,periodTorus_periodVector]
  ext i
  fin_cases i <;> rfl

end

lemma periodTorus_eq_implies_lattice_difference (z w) (h : periodTorus z=periodTorus w) :
    ∃n : ActualEisensteinCubic.O,z=w+3*eisEmbedding n := by
  obtain ⟨x,rfl⟩ := periodVector.surjective z
  obtain ⟨y,rfl⟩ := periodVector.surjective w
  rw [periodTorus_periodVector,periodTorus_periodVector] at h
  have hz (i : Fin 2) : ((x i-y i:ℝ):UnitAddCircle)=0 := by
    rw [AddCircle.coe_sub,congrFun h i,sub_self]
  obtain ⟨n0,hn0⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (hz 0)
  obtain ⟨n1,hn1⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (hz 1)
  simp only [zsmul_eq_mul,mul_one] at hn0 hn1
  refine ⟨ActualEisensteinCoordinates.eval n0 n1,?_⟩
  rw [periodVector_apply,periodVector_apply,ActualEisensteinCubic.eisEmbedding_eval,show x 0=y 0+n0 by linarith,show x 1=y 1+n1 by linarith]
  push_cast
  ring

variable (f : ℂ→ℂ)

lemma periodic_function_periodSection
    (hp : ∀n : ActualEisensteinCubic.O,∀z : ℂ,f (z+3*eisEmbedding n)=f z) (z) :
    f (periodSection (periodTorus z))=f z := by
  obtain ⟨n,hn⟩ := periodTorus_eq_implies_lattice_difference _ z
    (periodTorus_section (periodTorus z))
  grind

theorem period_integral_eisenstein_mul (hf : Measurable f)
    (hp : ∀n : ActualEisensteinCubic.O,∀z : ℂ,f (z+3*eisEmbedding n)=f z) (b : ActualEisensteinCubic.O) (hb : b≠0) :
    ∫z in periodDomain,f (eisEmbedding b*z) =∫z in periodDomain,f z := by
  let F : UnitAddTorus (Fin 2)→ℂ := fun t=>f (periodSection t)
  have hF : Measurable F := hf.comp periodSection_measurableEmbedding.measurable
  have hm := show MeasurePreserving (eisensteinTorusMul b) volume volume from AddMonoidHom.measurePreserving (by
        apply continuous_pi
        intro i
        fin_cases i
        · change Continuous (fun t : UnitAddTorus (Fin 2) => (ActualEisensteinCoordinates.coords b).1 • t 0-(ActualEisensteinCoordinates.coords b).2 • t 1)
          fun_prop
        · change Continuous (fun t : UnitAddTorus (Fin 2) => (ActualEisensteinCoordinates.coords b).2 • t 0+((ActualEisensteinCoordinates.coords b).1-(ActualEisensteinCoordinates.coords b).2) • t 1)
          fun_prop) (by
        intro t
        refine ⟨periodTorus ((eisEmbedding b)⁻¹*periodSection t),?_⟩
        rw [eisensteinTorusMul_periodTorus,←mul_assoc,mul_inv_cancel₀ (eisEmbedding_ne_zero hb),one_mul,
          periodTorus_section]) rfl
  have hi : ∫t,F (eisensteinTorusMul b t) =∫t,F t := by
    have hh := integral_map («μ» := volume) hm.measurable.aemeasurable hF.stronglyMeasurable.aestronglyMeasurable
    rw [hm.map_eq] at hh
    exact hh.symm
  rw [periodTorus_integral,periodTorus_integral] at hi
  simp only [eisensteinTorusMul_periodTorus,F,periodic_function_periodSection f hp] at hi
  simp only [Complex.real_smul] at hi
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)) hi

end CubicEisenstein

open scoped ENNReal

namespace CubicEisenstein

variable (q : Eis) (hq : q≠0)
include hq

lemma finite_index_period_lintegral (f:ℂ→ℝ≥0∞) :
    ∑'n:Eis,∫⁻z in periodDomain,f (z+3*eisEmbedding n/eisEmbedding q) =
      Ideal.absNorm (Ideal.span {q}) * ∫⁻z:ℂ,f z := by
  let : Finite (Eis⧸Ideal.span {q}):=finite_quotient_span hq
  let : Fintype (Eis⧸Ideal.span {q}):=Fintype.ofFinite _
  let I:Eis→ℝ≥0∞:=fun n=>∫⁻z in periodDomain,f (z+3*eisEmbedding n/eisEmbedding q)
  have hinner (r:Eis⧸Ideal.span {q}) :
      ∑'n: Ideal.Quotient.mk (Ideal.span {q}) ⁻¹' {r},I n.val =∫⁻z:ℂ,f z := by
    rw [←(GaussianFiberEquiv.fiberEquiv q hq r (GaussianShiftedPartition.representative q r)
      (GaussianShiftedPartition.representative_spec q r)).tsum_eq]
    change ∑'n:Eis,∫⁻z in periodDomain,f (z+3*eisEmbedding
      (GaussianShiftedPartition.representative q r+q*n)/eisEmbedding q) =_
    let b:=3*eisEmbedding (GaussianShiftedPartition.representative q r)/eisEmbedding q
    have he (n:Eis) (z:ℂ) :
        z+3*eisEmbedding (GaussianShiftedPartition.representative q r+q*n)/eisEmbedding q=
          z+3*eisEmbedding n +b := by
      dsimp [b]
      simp only [map_add,map_mul]
      field_simp [eisEmbedding_ne_zero hq]
      ;ring
    simp_rw [he]
    rw [←lintegral_eq_period_lintegrals (fun z=>f (z+b))]
    exact lintegral_add_right_eq_self f b
  change ∑'n:Eis,I n =_
  rw [←ENNReal.tsum_fiberwise I (Ideal.Quotient.mk (Ideal.span {q}))]
  simp only [hinner,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  change (Fintype.card (Eis⧸Ideal.span {q}):ℝ≥0∞)= Nat.card (Eis⧸Ideal.span {q})
  simp

variable (f : ℂ→ℂ) (hf : Integrable f)
include hf

lemma finite_index_period_integrals_summable :
    Summable (fun n:Eis=>∫z in periodDomain,f (z+3*eisEmbedding n/eisEmbedding q)) := by
  apply Summable.of_enorm
  apply ne_of_lt
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n=>enorm_integral_le_lintegral_enorm _))
  rw [finite_index_period_lintegral q hq (fun z=>‖f z‖ₑ)]
  exact ENNReal.mul_lt_top (by simp) hf.hasFiniteIntegral

theorem finite_index_period_unfold :
    ∑'n:Eis,∫z in periodDomain,f (z+3*eisEmbedding n/eisEmbedding q) =
      Ideal.absNorm (Ideal.span {q}) * ∫z:ℂ,f z :=
  by
      let : Finite (Eis⧸Ideal.span {q}):=finite_quotient_span hq
      let : Fintype (Eis⧸Ideal.span {q}):=Fintype.ofFinite _
      let I:Eis→ℂ:=fun n=>∫z in periodDomain,f (z+3*eisEmbedding n/eisEmbedding q)
      have hinner (r:Eis⧸Ideal.span {q}) :
          ∑'n: Ideal.Quotient.mk (Ideal.span {q}) ⁻¹' {r},I n.val =∫z:ℂ,f z := by
        rw [GaussianFiberEquiv.fiber_tsum q hq r (GaussianShiftedPartition.representative q r)
          (GaussianShiftedPartition.representative_spec q r)]
        let b:=3*eisEmbedding (GaussianShiftedPartition.representative q r)/eisEmbedding q
        have he (n:Eis) (z:ℂ) :
            z+3*eisEmbedding (GaussianShiftedPartition.representative q r+q*n)/eisEmbedding q=
              z+3*eisEmbedding n +b := by
          dsimp [b]
          simp only [map_add,map_mul]
          field_simp [eisEmbedding_ne_zero hq]
          ;ring
        change ∑'n:Eis,∫z in periodDomain,f (z+3*eisEmbedding
          (GaussianShiftedPartition.representative q r+q*n)/eisEmbedding q) =_
        simp_rw [he]
        rw [←integral_eq_period_integrals (fun z=>f (z+b)) (hf.comp_add_right b)]
        exact integral_add_right_eq_self f b
      have hsplit:=((finite_index_period_integrals_summable q hq f hf).hasSum.tsum_fiberwise (Ideal.Quotient.mk (Ideal.span {q}))).tsum_eq.symm
      change ∑'n:Eis,I n =_ at hsplit ⊢
      rw [hsplit]
      change ∑'r:Eis⧸Ideal.span {q},∑'n: Ideal.Quotient.mk (Ideal.span {q}) ⁻¹' {r},I n.val =_
      simp only [hinner,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      congr 1
      change (Fintype.card (Eis⧸Ideal.span {q}):ℂ)= Nat.card (Eis⧸Ideal.span {q})
      simp
