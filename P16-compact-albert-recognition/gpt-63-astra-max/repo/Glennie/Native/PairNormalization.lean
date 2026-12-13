/- The stabilizer of the 01 unit acts by the same orthogonal transformation
on 02 and 12. Pure axes give left multiplication, hence two such moves
can straighten the second slot without any root extraction in the octonions. -/
module
public import Glennie.Diagonalization

@[expose] public section
noncomputable section
namespace Glennie
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false
local infixl:70 " ⋆ " => octMul
local notation "S" => octScalar

structure Spin where
  g : CompactAutomorphism
  F : Octonion →ₗ[ℝ] Octonion
  act : ∀ d e f r x y, g.equiv ⟨d,e,f,S r,x,y⟩ = ⟨d,e,f,S r,F x,F y⟩

namespace Spin

def comp (s t : Spin) : Spin where
  g := s.g.comp t.g
  F := s.F.comp t.F
  act := by intros; rw [CompactAutomorphism.comp_apply,t.act,s.act]; rfl

theorem fix (s : Spin) (x) (h : IsDiagonal x) : s.g.equiv x = x := by
  have e : x = ⟨x.d0,x.d1,x.d2,S 0,0,0⟩ := by
    apply Albert.ext <;> simp [h.1,h.2.1,h.2.2,octScalar]; rfl
  conv_lhs => rw [e,s.act,map_zero]
  exact e.symm

def roll (a : Octonion) (h : octNormSq a = 1) : Spin where
  g := let k := (mid a h).comp realSwap01Automorphism; k.comp k
  F := { toFun x := a ⋆ x ⋆ (a ⋆ a)
         map_add' := by intros; rw [octMul_add_right,octMul_add_left]
         map_smul' := by intros; rw [octMul_smul_right,octMul_smul_left]; rfl }
  act d e f r x y := by
    have flex (v) : a ⋆ (v ⋆ a) = a ⋆ v ⋆ a := by oct_ring
    change middle a (swap01 (middle a (swap01 _))) = _
    simp [middle,swap01,octMul_smul_right,octMul_self_conj,
      octScalar_smul,h,flex,octMul_right_alternative]

macro "oct_grind" : tactic => `(tactic| (
  try ext
  all_goals simp +zetaDelta [oct_coord,octRe,octScalar,smul_eq_mul] at * <;> grind))

theorem scale (x : Octonion) : ∃ a : Octonion, ∃ r : ℝ, octNormSq a = 1 ∧ 0 ≤ r ∧
    x = r • a ∧ (octRe x = 0 → octRe a = 0) := by
  by_cases h : x = 0
  · exact ⟨(0,1),0,by simp [octNormSq],le_rfl,by simp [h],fun _ => rfl⟩
  obtain ⟨a,r,p,n,rfl⟩ := octUnit_decomposition x h
  exact ⟨a,r,n,p.le,rfl,by simp [octRe,p.ne']⟩

theorem perp (x : Octonion) : ∃ y, octRe y = 0 ∧ octNormSq y = 1 ∧
    octDot x y = 0 ∧ octDot y octI = 0 := by
  obtain ⟨w,hw,i,j,k⟩ : ∃ w, w ≠ 0 ∧ octRe w = 0 ∧ octDot x w = 0 ∧ octDot w octI = 0 := by
    by_cases e : x.1.imJ = 0
    case pos => exact ⟨(quatJ,0),by simp [octRe,oct_coord,Prod.ext_iff,Quaternion.ext_iff,octI,quatI,quatJ,e]⟩
    refine ⟨(⟨0,0,-x.1.imK,x.1.imJ⟩,0),?_⟩
    simp [octRe,oct_coord,Prod.ext_iff,Quaternion.ext_iff,octI,quatI]; grind
  obtain ⟨y,r,hr,hy,rfl⟩ := octUnit_decomposition w hw
  refine ⟨y,?_,hy,?_⟩ <;> oct_grind

theorem real (x : Octonion) : ∃ (s : Spin) (r : ℝ), 0 ≤ r ∧ s.F x = S r := by
  obtain ⟨a,r,n,p,rfl,_⟩ := scale x
  obtain ⟨u,i,m,e,_⟩ := perp a
  let v := octConj (u ⋆ a)
  have j : octRe v = 0 := by oct_grind
  have k : octNormSq (u ⋆ a) = 1 := by rw [octNormSq_mul,m,n,mul_one]
  have f (x : Octonion) (h : octNormSq x = 1) (i : octRe x = 0) (y) :
      (roll x h).F y = -(x ⋆ y) := by
    have sq : x ⋆ x = S (-1) := by oct_grind
    change x ⋆ y ⋆ (x ⋆ x) = _
    simp [sq]
  refine ⟨(roll v (by simpa [v] using k)).comp (roll u m),r,p,?_⟩
  rw [map_smul]; simp only [comp,LinearMap.comp_apply]; rw [f _ m i,map_neg,f _ _ j,neg_neg]
  unfold v; rw [octMul_conj_self,k,octScalar_smul,mul_one]

/-- The order-three roll about x+y-xy fixes 1 and carries the imaginary unit x
 to an orthogonal imaginary unit y. -/
private theorem turn (x y : Octonion) (hx : octRe x = 0) (hy : octRe y = 0)
    (hn : octNormSq x = 1) (hm : octNormSq y = 1) (hd : octDot x y = 0) :
    ∃ s : Spin, s.F (S 1) = S 1 ∧ s.F x = y := by
  let q := (1/2 : ℝ) • (x + y - x ⋆ y - S 1)
  have n : octNormSq q = 1 := by oct_grind
  have r : q.1.re = -1/2 := by oct_grind
  have e : q ⋆ x = y ⋆ q := by oct_grind
  have sq (a : Octonion) (n : octNormSq a = 1) (r : a.1.re = -1/2) : a ⋆ a = octConj a := by
    simp [oct_coord,r] at n; ext <;> simp [oct_coord,r] <;> grind
  refine ⟨roll q n,?_,?_⟩
  · change q ⋆ S 1 ⋆ (q ⋆ q) = _
    simp [sq q n r,octMul_self_conj,n]
  · change q ⋆ x ⋆ (q ⋆ q) = _
    rw [sq q n r,e,cancelR,n,one_smul]

theorem complex (x : Octonion) : ∃ (s : Spin) (u v : ℝ), 0 ≤ v ∧ (∀ b, s.F (S b) = S b) ∧ s.F x = (⟨u,v,0,0⟩,0) := by
  obtain ⟨a,r,n,p,h,i⟩ := scale (x - S (octRe x))
  have ha := i (by simp [octRe,octScalar])
  obtain ⟨b,j,m,d,k⟩ := perp a
  obtain ⟨s,hs,e⟩ := turn _ _ ha j n m d
  obtain ⟨t,ht,f⟩ := turn _ _ j rfl m (by norm_num [octI,quatI,octNormSq,Quaternion.normSq_def']) k
  refine ⟨t.comp s,octRe x,r,p,?_,?_⟩
  · intro b
    change t.F (s.F (S b)) = _
    rw [← mul_one b,← octScalar_smul,map_smul,hs,map_smul,ht]
  have u : x = r • a + octRe x • S 1 := by rw [octScalar_smul,mul_one,← h,sub_add_cancel]
  change t.F (s.F x) = _
  conv_lhs => rw [u,map_add,map_smul,map_smul,e,hs,map_add,map_smul,map_smul,f,ht]
  ext <;> simp [octI,quatI,octScalar]
end Spin
end Glennie
