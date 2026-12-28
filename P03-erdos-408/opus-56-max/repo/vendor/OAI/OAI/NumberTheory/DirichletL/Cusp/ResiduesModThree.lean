module

public import OAI.NumberTheory.DirichletL.Eisenstein.ConjugateCuspProfiles
public import OAI.NumberTheory.DirichletL.Eisenstein.CuspDilation

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset ActualEisensteinCubic ConcreteTraceCRT Ideal NumberField Set

open scoped MatrixGroups

namespace EisensteinCuspModThree

section

open ActualEisensteinCoordinates (eval coords eval_coords unique_coordinates eval_mul)

abbrev Pair := ZMod 3 × ZMod 3

def add (x y : Pair) : Pair := (x.1+y.1,x.2+y.2)

def neg (x : Pair) : Pair := (-x.1,-x.2)

section
variable (x y : Pair)

def sub  := add x (neg y)

def mul : Pair := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)

end

def scalar (a : ZMod 3) (x : Pair) : Pair := (a*x.1,a*x.2)

def residue (x : ActualEisensteinCubic.O) : Pair := ((coords x).1,(coords x).2)

lemma residue_eval (a b) : residue (eval a b)=((a:ZMod 3),(b:ZMod 3)) := by
  have h := unique_coordinates (eval_coords (eval a b))
  exact Prod.ext (congrArg (fun n : ℤ => (n:ZMod 3)) h.1)
    (congrArg (fun n : ℤ => (n:ZMod 3)) h.2)

lemma residue_intCast (a : ℤ) : residue (a:ActualEisensteinCubic.O)=((a:ZMod 3),0) := by
  simpa [eval] using residue_eval a 0

lemma residue_one : residue 1 =(1,0) := by simpa using residue_intCast 1

lemma residue_add (x y) : residue (x+y)=add (residue x) (residue y) := by
  rw [show x+y=eval ((coords x).1+(coords y).1) ((coords x).2+(coords y).2) by
      nth_rw 1 [←eval_coords x,←eval_coords y]
      simp only [eval,Int.cast_add]
      ring,residue_eval]
  simp [residue,add]

lemma residue_neg (x) : residue (-x)=neg (residue x) := by
  rw [show -x=eval (-(coords x).1) (-(coords x).2) by
      nth_rw 1 [←eval_coords x]
      simp only [eval,Int.cast_neg]
      ring,residue_eval]
  simp [residue,neg]

section
variable (x y : ActualEisensteinCubic.O)

lemma residue_sub : residue (x-y)=sub (residue x) (residue y) := by
  rw [sub_eq_add_neg,residue_add,residue_neg]
  rfl

lemma residue_mul : residue (x*y)=mul (residue x) (residue y) := by
  calc
    residue (x*y)=residue (eval (coords x).1 (coords x).2*eval (coords y).1 (coords y).2) := by
      rw [eval_coords,eval_coords]
    _ = _ := by rw [eval_mul,residue_eval]; simp [residue,mul]

end

lemma residue_eq_implies_three_dvd {x y } (h : residue x=residue y) : 3 ∣x-y := by
  obtain ⟨a,ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (coords y).1 (coords x).1 3).mp
        (congrArg Prod.fst h).symm
  obtain ⟨b,hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (coords y).2 (coords x).2 3).mp
        (congrArg Prod.snd h).symm
  refine ⟨eval a b,?_⟩
  nth_rw 1 [←eval_coords x,←eval_coords y]
  simp only [eval,show (coords x).1=(coords y).1+3*a by omega,show (coords x).2=(coords y).2+3*b by omega]
  push_cast
  ring

lemma residue_mul_intCast (a : ℤ) (x) : residue ((a:ActualEisensteinCubic.O)*x)=scalar (a:ZMod 3) (residue x) := by
  rw [residue_mul,residue_intCast]
  simp [mul,scalar]

def primitive (a c : Pair)  := ¬(a.1+a.2=0 ∧ c.1+c.2=0)

instance primitive_decidable (a c : Pair) : Decidable (primitive a c) := inferInstanceAs
  (Decidable (¬(a.1+a.2=0 ∧ c.1+c.2=0)))

lemma primitive_of_determinant : ∀a b c d,sub (mul a d) (mul b c)=(1,0) → primitive a c := by
  decide +kernel

def omegaPower (k : Fin 3) : Pair := if k=0 then (1,0) else if k=1 then (0,1) else (-1,-1)

def unitPair (u : Fin 2 × Fin 3)  := scalar ((-1)^u.1.val) (omegaPower u.2)

def cuspPair (j : Fin 3) : Pair := if j=0 then (0,0) else if j=1 then (0,1) else (-1,-1)

section
variable (g : SL(2,ZMod 3)) (j : Fin 3) (u : Fin 2 × Fin 3)

def columnTop  :=
  mul (add (g 0 0,0) (scalar (g 0 1) (cuspPair j))) (unitPair u)

def columnBottom  :=
  mul (add (g 1 0,0) (scalar (g 1 1) (cuspPair j))) (unitPair u)

end

theorem primitive_column_three_cusps : ∀a c, primitive a c →
    ∃g, ∃j, ∃u,
      columnTop g j u=a ∧ columnBottom g j u=c := by
  decide +kernel

end

local notation "O" => ActualEisensteinCubic.O

local notation "ζ" => ActualEisensteinCubic.omega

open CubicKubota CubicEisenstein

section
variable (u : Fin 2 × Fin 3)

def unitRepresentative  :=
  (-1)^u.1.val*CubicRamified.omega_isUnit.unit^u.2.val

lemma unitRepresentative_value :
    unitRepresentative u =(-1)^u.1.val*ζ^u.2.val := by
  simp [unitRepresentative]

end

lemma residue_omega : residue ζ=(0,1) := by
  rw [←show ActualEisensteinCoordinates.eval 0 1=ζ by
      simp only [ActualEisensteinCoordinates.eval,Int.cast_zero,Int.cast_one,zero_add,one_mul]
      rfl]
  exact residue_eval 0 1

lemma residue_omega_sq : residue (ζ^2)=(-1,-1) := by
  rw [pow_two,residue_mul,residue_omega]
  norm_num [mul]

lemma unitRepresentative_residue (u) :
    residue (unitRepresentative u)=unitPair u := by
  rw [unitRepresentative_value]
  rcases u with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [unitPair,omegaPower,scalar,residue_one,residue_neg,residue_omega,residue_omega_sq,neg]

section
variable (j : Fin 3)

def cuspParameter  := if j=0 then 0 else if j=1 then ζ else ζ^2

def cuspRepresentative  := lowerCuspMatrix (cuspParameter j)

lemma cuspParameter_residue : residue (cuspParameter j)=cuspPair j := by
  fin_cases j <;> simp [cuspParameter,cuspPair, by simpa using residue_intCast 0,residue_omega,residue_omega_sq]

end

def unitDiagonal (u : ActualEisensteinCubic.Oˣ) : SL(2,ActualEisensteinCubic.O) :=
  ⟨!![(u:ActualEisensteinCubic.O),0;0,(↑u⁻¹:ActualEisensteinCubic.O)],by simp⟩

section
variable (r : SL(2,ℤ)) (j : Fin 3) (u : Fin 2 × Fin 3)

def columnRepresentative  :=
  rationalEmbedding r*cuspRepresentative j*unitDiagonal (unitRepresentative u)

lemma columnRepresentative_entry (i) :
    columnRepresentative r j u i 0=
      (r i 0 + r i 1 *cuspParameter j)* unitRepresentative u := by
  change ((r : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom O) *
    !![1, 0; cuspParameter j, 1] *
    !![(unitRepresentative u : O), 0; 0, ↑(unitRepresentative u)⁻¹]) i 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma columnRepresentative_top_residue :
    residue (columnRepresentative r j u 0 0)=columnTop (rationalReductionThree r) j u := by
  rw [columnRepresentative_entry,residue_mul,residue_add,residue_intCast,
    residue_mul_intCast,cuspParameter_residue,unitRepresentative_residue]
  rfl

lemma columnRepresentative_bottom_residue :
    residue (columnRepresentative r j u 1 0)=columnBottom (rationalReductionThree r) j u := by
  rw [columnRepresentative_entry,residue_mul,residue_add,residue_intCast,
    residue_mul_intCast,cuspParameter_residue,unitRepresentative_residue]
  rfl

end

theorem three_cusp_decomposition (M) :
    ∃G : levelTwo, ∃j : Fin 3, ∃T : SL(2,ActualEisensteinCubic.O),
      T 1 0=0 ∧ IsUnit (T 0 0) ∧ IsUnit (T 1 1) ∧
        M= G *cuspRepresentative j*T := by
  obtain ⟨g,j,u,ht,hb⟩ := primitive_column_three_cusps _ _ (by
      have hh := congrArg residue (by simpa only [Matrix.det_fin_two] using M.property)
      rw [residue_sub,residue_mul,residue_mul,residue_one] at hh
      exact primitive_of_determinant _ _ _ _ hh)
  obtain ⟨r,hr⟩ := rationalReductionThree_surjective g
  let B := columnRepresentative r j u
  obtain ⟨N,hN0,hN1,hNB⟩ := exists_congruent_cusp_completion B (M 0 0) (M 1 0) (by
      refine ⟨M 1 1,-M 0 1,?_⟩
      have hd := M.property
      rw [Matrix.det_fin_two] at hd
      linear_combination hd)
    (residue_eq_implies_three_dvd (show residue (B 0 0)=residue (M 0 0) by
        rwa [columnRepresentative_top_residue,hr]).symm) (residue_eq_implies_three_dvd (show residue (B 1 0)=residue (M 1 0) by
        rwa [columnRepresentative_bottom_residue,hr]).symm)
  let G : levelTwo := ⟨N*B⁻¹ *rationalEmbedding r,⟨⟨N*B⁻¹,hNB⟩,r,rfl⟩⟩
  let T : SL(2,ActualEisensteinCubic.O) := unitDiagonal (unitRepresentative u)*(N⁻¹*M)
  have hT : T 1 0=0 := by
    have hz := show (N⁻¹*M) 1 0=0 by
        simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
          Matrix.cons_val_zero,Matrix.cons_val_one,]
        grind
    change ∑k : Fin 2,(unitDiagonal (unitRepresentative u)) 1 k*(N⁻¹*M) k 0 =0
    rw [Fin.sum_univ_two]
    change 0*(N⁻¹*M) 0 0+ ↑(unitRepresentative u)⁻¹ *(N⁻¹*M) 1 0=0
    grind
  have hdet : T 0 0*T 1 1=1 := by
    have hd := T.property
    simpa only [Matrix.det_fin_two,hT,mul_zero,sub_zero] using hd
  refine ⟨G,j,T,hT, IsUnit.of_mul_eq_one _ hdet,?_,?_⟩
  · exact IsUnit.of_mul_eq_one _ (show T 1 1*T 0 0=1 by grind)
  · dsimp [G,T,B,columnRepresentative]
    group

end EisensteinCuspModThree

namespace CubicEisenstein

abbrev PrimaryCoprimeDenominator (a : PrimaryLower) := {d:PrimaryLower//IsCoprime a.val d.val}

variable (a : PrimaryLower)

def primaryDenominatorFromCoprime (x : CoprimeElement a.val) :
    PrimaryCoprimeDenominator a := by
  refine ⟨⟨a.val+3*x.val,?_⟩,?_⟩
  · convert dvd_add a.2 (dvd_mul_right (3:Eis) x.val) using 1 ;ring
  · apply (isCoprime_right_congr_of_dvd a.val (a.val+3*x.val) (3*x.val) ⟨1,by ring⟩).mpr
    exact (primary_coprime_three a.val (primaryLower_primary a)).mul_right x.2

def primaryDenominatorEquiv : CoprimeElement a.val≃PrimaryCoprimeDenominator a :=
  Equiv.ofBijective _ (show Function.Bijective (primaryDenominatorFromCoprime a) by
      constructor
      · intro x y h
        apply Subtype.ext
        have he := congrArg (fun d => d.val.val) h
        change a.val+3*x.val=a.val+3*y.val at he
        grind
      · intro d
        obtain ⟨x,hx⟩ := by simpa  using dvd_sub d.val.2 a.2
        refine ⟨⟨x,by exact ((isCoprime_right_congr_of_dvd a.val d.val.val (3*x) ⟨1,by grind⟩).mp d.2).of_isCoprime_of_dvd_right (dvd_mul_left x 3)⟩,Subtype.ext (Subtype.ext ?_)⟩
        exact (show d.val.val=a.val+3*x by linear_combination hx).symm)

end CubicEisenstein

namespace CubicKubota

open CubicJacobiGlobal

lemma levelTwo_entry_integer (g : levelTwo) (i j) :
    (3:Eis)∣ (g:SL(2,Eis)) i j-((levelTwoRight g) i j:ℤ) := Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (congrArg (fun A=>A i j) (show Matrix.SpecialLinearGroup.map (n:=Fin 2) (Ideal.Quotient.mk (Ideal.span {3})) g = Matrix.SpecialLinearGroup.map (n:=Fin 2) (Ideal.Quotient.mk (Ideal.span {(3:Eis)})) (rationalEmbedding (levelTwoRight g)) by
          rw [←levelTwo_product g,map_mul]
          have hn : Matrix.SpecialLinearGroup.map (n:=Fin 2)
              (Ideal.Quotient.mk (Ideal.span {3})) (levelTwoLeft g:SL(2,Eis))=1 := (levelTwoLeft g).property
          grind)))

def integerUpper (b : ℤ) : SL(2,ℤ) := ⟨!![1,b;0,1],by simp⟩

def integerLower (c : ℤ) : SL(2,ℤ) := ⟨!![1,0;c,1],by simp⟩

lemma levelTwoComplexCharacter_primary (g : levelTwo)
    (ha : lambda^2∣ (g:SL(2,Eis)) 0 0 -1) :
    levelTwoComplexCharacter g =
      eisEmbedding (symbol ((g:SL(2,Eis)) 1 0) ((g:SL(2,Eis)) 0 0)) := by
  let A : SL(2,Eis) := g
  let b : ℤ := levelTwoRight g 0 1
  let c : ℤ := levelTwoRight g 1 0
  have hA := three_dvd_primary_sub_one _ ha
  have hB := levelTwo_entry_integer g 0 1
  have hC := levelTwo_entry_integer g 1 0
  have hdet : A 0 0*A 1 1-A 0 1*A 1 0=1 := by
    simpa only [Matrix.det_fin_two] using A.property
  let N : SL(2,Eis) := ⟨!![A 0 0,A 0 1-b*A 0 0;
    A 1 0-c*A 0 0,A 1 1-c*A 0 1-b*(A 1 0-(c:Eis)*A 0 0)],by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet⟩
  have hN : N∈levelThree := by
    apply (mem_levelThree_iff_entries N).mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact hA
    · convert dvd_sub hB (dvd_mul_of_dvd_right hA b) using 1 ; dsimp [N] ; ring
    · convert dvd_sub hC (dvd_mul_of_dvd_right hA (c:Eis)) using 1 ; dsimp [N] ; ring
    · convert dvd_add (dvd_sub (dvd_sub (show 3∣A 1 1-(1+b*(c:Eis)) by
        have hh := dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left hA (A 1 1)))
          (dvd_mul_of_dvd_left hB (A 1 0))) (dvd_mul_of_dvd_right hC b)
        grind) (dvd_mul_of_dvd_right hB c))
              (dvd_mul_of_dvd_right hC b)) (dvd_mul_of_dvd_right hA (b*c)) using 1 ; dsimp [N] ; ring
  let lengthScale : levelTwo := ⟨rationalEmbedding (integerLower c),rational_mem_levelTwo _⟩
  let U : levelTwo := ⟨rationalEmbedding (integerUpper b),rational_mem_levelTwo _⟩
  let n : levelThree := ⟨N,hN⟩
  let n2 : levelTwo := ⟨N,levelThree_le_levelTwo hN⟩
  conv_lhs => rw [show g=lengthScale*n2*U by
      apply Subtype.ext
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change A i j = ((!![1, 0; c, 1]).map (Int.castRingHom Eis) *
        N *
        (!![1, b; 0, 1]).map (Int.castRingHom Eis)) i j
      fin_cases i <;> fin_cases j <;>
        norm_num [N, Matrix.mul_apply, Fin.sum_univ_two] <;> ring,map_mul,map_mul]
  rw [levelTwoComplexCharacter_rational _,levelTwoComplexCharacter_rational _,one_mul,mul_one]
  change levelTwoComplexCharacter ⟨n,levelThree_le_levelTwo n.property⟩=_
  rw [levelTwoComplexCharacter_restrict]
  change eisEmbedding (symbol (A 1 0-c*A 0 0) (A 0 0))=_
  congr 1
  exact symbol_congr (x:=A 1 0-c*A 0 0) (y:=A 1 0) (d:=A 0 0) ⟨-c,by ring⟩
