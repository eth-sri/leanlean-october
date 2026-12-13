module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import GS.Orbit
public import GS.Blocks

@[expose] public section

/-! # Shared factors as unitary elements of a real star algebra -/
noncomputable section
open Matrix RCLike
namespace GS
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [RCLike K] {n b : ℕ} {τ : ℕ → ℕ}

abbrev Tied (b : ℕ) (τ : ℕ → ℕ) (A : M K n) :=
  ∀ i j i' j' : Fin n,
    i.val / b = j.val / b → i'.val / b = j'.val / b →
    τ (i.val / b) = τ (i'.val / b) →
    i.val % b = i'.val % b → j.val % b = j'.val % b → A i j = A i' j'

lemma tied_mul (d : b ∣ n) {X Y : M K n} (hX : BD b X) (hY : BD b Y)
    (hx : Tied b τ X) (hy : Tied b τ Y) : Tied b τ (X*Y) := by
  obtain ⟨k,e⟩ := d
  rw [Nat.mul_comm] at e
  subst n
  have t (Z : M K (k*b)) : Tied b τ Z ↔ ∀ i j, τ i.val = τ j.val →
      blocks Z i i = blocks Z j j := by
    have hm (i : Fin k) (r : Fin b) : (finProdFinEquiv (i,r)).val % b = r.val := by
      simp [finProdFinEquiv, Nat.mod_eq_of_lt r.isLt]
    simp only [Tied, (finProdFinEquiv (m := k) (n := b)).surjective.forall,
      Prod.forall,flat_label,hm,Fin.val_inj]
    simp only [← Matrix.ext_iff,blocks,view_apply]
    grind
  apply (t _).mpr
  intro i j e
  rw [map_mul, ((view_diag _ flat_label _).mp hX).diagonal_diag.symm,
    ((view_diag _ flat_label _).mp hY).diagonal_diag.symm, diagonal_mul_diagonal]
  simp [(t _).mp hx i j e,(t _).mp hy i j e]

local grind_pattern Nat.mod_add_div => m % k

def layer (K : Type) [RCLike K] (τ : ℕ → ℕ) (d : b ∣ n) : StarSubalgebra ℝ (M K n) where
  carrier := {A | BD b A ∧ Tied b τ A}
  add_mem' := by
    simp only [Set.mem_ofPred_eq,BD,Supp,Tied,Matrix.add_apply]; grind
  mul_mem' := by rintro X Y ⟨a,x⟩ ⟨b,y⟩; exact ⟨a.mul b,tied_mul d a b x y⟩
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq,BD,Supp,Tied,Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.one_apply]
    grind [Fin.ext_iff,smul_zero]
  star_mem' := by
    simp only [Set.mem_ofPred_eq,BD,Supp,Tied,star_eq_conjTranspose,conjTranspose_apply]
    grind [star_zero]

variable (S : StarSubalgebra ℝ (M K n))
open scoped Matrix.Norms.L2Operator in
local instance : NormedRing S := inferInstance
open scoped Matrix.Norms.L2Operator in
local instance : CStarRing S := inferInstance
open scoped Matrix.Norms.L2Operator in
local instance : NormedAlgebra ℝ S := by letI := matrixAlgebra (K := K) (q := n); infer_instance
local instance : FiniteDimensional ℝ S := FiniteDimensional.of_injective S.subtype.toLinearMap Subtype.val_injective
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def frob : Form (M K n) := LinearMap.mk₂ ℝ (fun X Y => re (Xᴴ * Y).trace)
  (by intros; simp [add_mul]) (by intros; simp [real_smul_eq_coe_mul])
  (by intros; simp [mul_add]) (by intros; simp [real_smul_eq_coe_mul])

lemma frob_eq (X Y : M K n) : frob X Y = ∑ i, ∑ j, re (star (X i j) * Y i j) := by
  change re (Xᴴ * Y).trace = _
  rw [Finset.sum_comm]
  simp [trace, Matrix.mul_apply]

open scoped ComplexOrder in
lemma frob_pos (X : M K n) : 0 ≤ frob X X ∧ (frob X X = 0 → X = 0) := by
  obtain ⟨h,e⟩ := RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg
  refine ⟨h,fun k => trace_conjTranspose_mul_self_eq_zero_iff.mp (RCLike.ext ?_ ?_)⟩
  · rw [map_zero]; exact k
  · rwa [map_zero]

lemma frob_mul {L R : M K n} (l : IsU L) (r : IsU R) (X Y : M K n) :
    frob (L * X * R) (L * Y * R) = frob X Y := by
  change re _ = re _
  congr 1
  rw [conjTranspose_mul,conjTranspose_mul,trace_mul_cycle']
  simp only [Matrix.mul_assoc, r.cancel', l.cancel]

def mm : M K n →L[ℝ] M K n →L[ℝ] M K n :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (M K n))).toContinuousLinearMap

section
variable {G : Type} [NormedRing G] [NormedAlgebra ℝ G] [FiniteDimensional ℝ G]
  [StarRing G] [CStarRing G] [StarModule ℝ G]
  (L R : G →⋆ₐ[ℝ] M K n)

lemma cay_fix (X : M K n) {u : G} (hu : u ∈ skewAdjoint G)
    (h : L u * X + X * (R u)ᴴ = 0) : L (cay u) * X * (R (cay u))ᴴ = X := by
  rw [← star_eq_conjTranspose,← map_star,skewAdjoint.mem_iff.mp hu,map_neg,
    Matrix.mul_neg,← sub_eq_add_neg,sub_eq_zero] at h
  let b := (denom ((Sk G).smul_mem (2:ℝ)⁻¹ hu)).unit
  let m (F : G →⋆ₐ[ℝ] M K n) := Units.map F.toAlgHom.toMonoidHom b
  have v : SemiconjBy X (m R).val (m L).val := by simp [SemiconjBy,m,b,mul_sub,sub_mul,h]
  have w : X * R (cay u) = L (cay u) * X := by
    change SemiconjBy X (R (_ * Ring.inverse (b:G))) (L (_ * Ring.inverse (b:G)))
    rw [Ring.inverse_unit,map_mul,map_mul]
    exact SemiconjBy.mul_right (by simp [SemiconjBy,mul_add,add_mul,h]) v.units_inv_right
  erw [← w,mul_assoc,(_root_.Unitary.map_mem R (cay_unit hu)).2,mul_one]

set_option maxHeartbeats 600000 in
def matrixAction (inj : ∀ g, L g = 0 → R g = 0 → g = 0) : Action G (M K n) :=
  let l := L.toLinearMap.toContinuousLinearMap
  let r := (starL' ℝ).toContinuousLinearMap.comp R.toLinearMap.toContinuousLinearMap
  { a g := (mm.flip (r g)).comp (mm (l g))
    one X := by simp [l,r,mm]
    mul g h X := by simp [l,r,mm,Matrix.mul_assoc]
    sm := by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]; fun_prop
    d X := (mm.flip X).comp l + (mm X).comp r
    der X := by
      refine ((mm.comp ((mm.flip X).comp l)).hasFDerivAt.clm_apply r.hasFDerivAt).congr_fderiv ?_
      ext1; simp [l,r,mm,add_comm]
    fix X _ h := cay_fix L R X h
    ad g hg X u := by
      have lx : IsU (L g) := _root_.Unitary.map_mem L hg
      have rx : IsU (R g) := _root_.Unitary.map_mem R hg
      simp [l,r,mm,map_star,star_eq_conjTranspose,Matrix.mul_assoc,lx.cancel,rx.cancel,mul_add]
    B := frob
    pos x := (frob_pos x).2
    T := frob.compl₁₂ L.toLinearMap L.toLinearMap + frob.compl₁₂ R.toLinearMap R.toLinearMap
    defn g h := by
      have l := frob_pos (L g)
      have r := frob_pos (R g)
      have e := (add_eq_zero_iff_of_nonneg l.1 r.1).mp h
      exact inj g (l.2 e.1) (r.2 e.2)
    inv g hg := frob_mul (_root_.Unitary.map_mem L hg) (_root_.Unitary.star_mem (_root_.Unitary.map_mem R hg))
    conj g hg u v := by
      have h (f : G →⋆ₐ[ℝ] M K n) : frob (f (g*u*star g)) (f (g*v*star g)) = frob (f u) (f v) := by
        have l : IsU (f g) := _root_.Unitary.map_mem f hg
        simpa only [map_mul,map_star,star_eq_conjTranspose] using frob_mul l l.adj (f u) (f v)
      exact congrArg₂ (·+·) (h L) (h R) }
end

abbrev Factor (b : ℕ) (τ : ℕ → ℕ) (X : M K n) := BD b X ∧ IsU X ∧ Tied b τ X
abbrev Gen (b : ℕ) (τ : ℕ → ℕ) (X : M K n) := BD b X ∧ Xᴴ = -X ∧ Tied b τ X
abbrev directions (b a : ℕ) (τ σ : ℕ → ℕ) (X Z : M K n) :=
  ∃ C U, Gen a σ C ∧ Gen b τ U ∧ Z = C * X + X * U

set_option maxHeartbeats 1000000 in
lemma shared {a : ℕ} (d : b ∣ n) (e : a ∣ n) (τ σ : ℕ → ℕ) (P : M K n) :
    GSPalomar.EmbeddedGeometry (fun x y => frob x y)
      {X | ∃ L R, Factor a σ L ∧ Factor b τ R ∧ X = L * P * R}
      (directions b a τ σ) := by
  let A := layer K σ e
  let B := layer K τ d
  let L : A × B →⋆ₐ[ℝ] M K n := A.subtype.comp (.fst ..)
  let R : A × B →⋆ₐ[ℝ] M K n := B.subtype.comp (.snd ..)
  let r := matrixAction L R fun _ h k => Prod.ext (Subtype.ext h) (Subtype.ext k)
  have shift {p : A × B → Prop} : (∃ g, p g) ↔ ∃ l : A, ∃ u : B, p (l,star u) :=
    Prod.exists.trans (exists_congr fun _ => star_involutive.surjective.exists)
  have mem {b : ℕ} {t} {d : b ∣ n} {x : M K n} : x ∈ layer K t d ↔ BD b x ∧ Tied b t x := Iff.rfl
  have act (g : A × B) X : r.a g X = g.1.val * X * g.2.valᴴ := rfl
  have der (g : A × B) X : r.d X g = g.1.val * X + X * g.2.valᴴ := rfl
  convert! r.geometry P using 1
  on_goal 2 =>
    funext X Z; apply propext; rw [Action.tan,shift]
  ext X
  simp only [Action.orbit,Set.mem_ofPred_eq,Subtype.exists,exists_prop]; rw [shift]
  all_goals
    simp [act,der,Unitary.mem_iff,skewAdjoint.mem_iff,Prod.ext_iff,Subtype.ext_iff,Subtype.exists,
      A,B,mem,Factor,IsU,directions,Gen,star_eq_conjTranspose,← exists_and_left,eq_neg_iff_add_eq_zero,add_comm]
    exact exists_congr fun _ => exists_congr fun _ => by tauto
end GS
