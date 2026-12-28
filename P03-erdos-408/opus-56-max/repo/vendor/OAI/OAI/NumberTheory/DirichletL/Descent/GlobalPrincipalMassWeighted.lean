module

public import OAI.NumberTheory.DirichletL.Descent.GlobalPrincipalMassCount

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentGlobalPrincipalMass

open InverseMoment InverseFirstPriorityParents InverseInitialArithmetic FirstPassCubeLabels SecondPassArithmetic

open ConcreteTraceCRT (eisEmbedding)

local notation "O" => ActualEisensteinCubic.O

def principalSupport {ι } [DecidableEq ι] {Jo }
    (extra : CubeCoordinates ι→Finset ι) (negative : Bool) (x : Source ι Jo)  :=
  extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon) ∪x.quotientSupport

theorem original_weighted_mass (Jmax) (eps) (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀{ι : Type*}[DecidableEq ι](p : ι→O)(_hp : ∀i,p i≠0)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (_hinj : Function.Injective (fun i=>Ideal.span {p i}))
    (Jo : ℕ),Jo≤Jmax → ∀(S : Finset (Source ι Jo))(B H V T a : ℝ),
    1≤B → 0≤H → 0<V → 0<T → 0≤a → (∀x∈S,SourceValid p x) →
    (∀x∈S,‖eisEmbedding (primeProduct p x.cube.support x.cube.leftExponent)‖^2≤B) →
    (∀x∈S,‖eisEmbedding (primeProduct p x.cube.support x.cube.rightExponent)‖^2≤B) →
    (∀x∈S,‖eisEmbedding (∏i∈cubeActiveSupport x.cube.support
      (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit,p i)‖≤H) →
    (∀x∈S,primeProductNorm p x.firstCommon≤V) →
    (∀x∈S,primeProductNorm p x.quotientSupport≤T) →
    ∀(extra : CubeCoordinates ι→Finset ι)(negative : Bool),
    (∀x∈S,extra x.cube⊆x.cube.support) →
    ∑x∈S, primeProductNorm p (principalSupport extra negative x) ^a ≤
      C*B^(1+eps)*H*V*T*(B^2*V*T)^(eps+a) := by
  obtain ⟨C,hC,hcount⟩ := original_source_card Jmax eps heps
  refine ⟨C,hC,?_⟩
  intro ι _ p hp _ hinj Jo hJo S B H V T a hB hH hV hT ha hS hb₁ hb₂ hactive hcommon hquot extra negative hextra
  have hcard := hcount p hp hinj Jo hJo S B H V T hB hH hV hT hS hb₁ hb₂ hactive hcommon hquot
  calc
    _ ≤ _ := Finset.sum_le_sum (fun x hx=>
      Real.rpow_le_rpow (primeProductNorm_pos p hp _).le
        (by
            unfold principalSupport
            apply (primeProductNorm_union_le_mul p hp _ _).trans
            exact mul_le_mul ((show primeProductNorm p (extra x.cube ∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon))≤ B^2*primeProductNorm p x.firstCommon by
                have hb := (hS x hx).admissible
                have hbits:(if negative then x.cube.rightDivisor else x.cube.leftDivisor)⊆x.cube.support:=by
                  cases negative
                  · exact hb.1
                  · exact hb.2
                apply (primeProductNorm_mono p hp (show extra x.cube ∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon)⊆x.cube.support∪x.firstCommon by grind)).trans
                apply (primeProductNorm_union_le_mul p hp x.cube.support x.firstCommon).trans
                exact mul_le_mul_of_nonneg_right (cubeCoordinates_radical_bound p hp x.cube B ((zero_lt_one.trans_le hB).le) (hb₁ x hx) (hb₂ x hx))
                  (primeProductNorm_pos p hp x.firstCommon).le).trans (mul_le_mul_of_nonneg_left (hcommon x hx) (sq_nonneg _))) (hquot x hx)
              (primeProductNorm_pos p hp _).le (mul_nonneg (sq_nonneg _) hV.le)) ha)
    _ = S.card*(B^2*V*T)^a := by simp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add (by positivity)]
