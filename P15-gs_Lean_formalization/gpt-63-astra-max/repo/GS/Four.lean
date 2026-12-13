module
public import GS.Blocks
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Four layers

Only four block minors are needed. For unitary layers their moduli satisfy
`d₀₀ d₂₂ = d₁₁ z²`, `z + d₀₂ ≤ 1` for the product `z` of two off-diagonal
moduli. We use a witness in a single quadratic extension of ℚ. -/
noncomputable section
open Matrix
namespace GS.M4
set_option maxHeartbeats 4000000
/-- The fixed perfect-shuffle permutation matrix, with column convention P e_j = e_(sigma j). -/
def P : Mat 6 := !![1, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 1, 0;
  0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1]

variable {K : Type} [RCLike K]

abbrev G (K) := Grid K 3 2
abbrev B (K) := Fin 3 → M K 2

def S : G K :=
  !![!![1,0;0,0], !![0,0;1,0], 0;
     !![0,0;0,1], 0, !![1,0;0,0];
     0, !![0,1;0,0], !![0,0;0,1]]

def net (L W Y R : B K) :=
  diagonal L * S * diagonal W * S * diagonal Y * S * diagonal R

def wire (x : K) : M K 2 := !![1,1;1,x]

def witness (x : K) : G K := net
  ![!![3*x,4*x/3;0,x], !![7/3,-28/15;0,7/5], !![7/9,0;14*x/3,3*x]]
  ![wire (2/7), wire (-2/7), wire (-7/2)]
  ![wire (-7/2), wire (-2/7), wire (2/7)]
  ![!![1,0;-14/9,5*x/6], !![5*x/7,0;4*x/7,3*x/7], !![1/3,-4/9;0,1]]

def d (A : G K) (i j : Fin 3) := ‖(A i j).det‖

theorem certificate (x : K) (h : x^2 = 14/45) (s : starRingEnd K x = x) :
    IsU (witness x) ∧ d (witness x) 0 0 * d (witness x) 2 2 = 14/45 * (7/9)^2 ∧
    d (witness x) 1 1 = 14/45 ∧ d (witness x) 0 2 = 14/45 := by
  simp [witness, net, S, wire, diagonal_fin_three]
  ring_nf
  norm_num [h]
  have hn : ‖x‖^2 = 14/45 := by rw [← norm_pow, h]; norm_num
  refine ⟨IsU.of ?_,?_⟩
  ·
    simp [← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_succ,
      star_eq_conjTranspose, RCLike.star_def, map_ofNat, s, Matrix.one_apply]
    ring_nf
    norm_num [h]
  · norm_num [d, det_fin_two, ← sq, h, norm_mul]
    ring_nf
    norm_num [hn]
theorem metrics {W : M K 2} (h : IsU W) :
    ‖W 0 0‖^2 + ‖W 0 1‖^2 = 1 ∧ ‖W 1 0‖ = ‖W 0 1‖ := by
  have e := congr($(h.1) 0 0)
  have f := congr($(h.2) 0 0)
  simp [mul_apply, Fin.sum_univ_two, RCLike.star_def, RCLike.conj_mul,RCLike.mul_conj,
    -map_pow,-map_add,← RCLike.ofReal_pow,← RCLike.ofReal_add] at e f
  exact ⟨f,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (add_left_cancel (e.trans f.symm))⟩

theorem n_det {W : M K 2} (h : IsU W) : ‖W.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary h)

lemma bound (L W Y R : B K) (l : ∀ i, IsU (L i)) (w : ∀ i, IsU (W i))
    (y : ∀ i, IsU (Y i)) (r : ∀ i, IsU (R i)) :
    let D := d (net L W Y R)
    ∃ z : ℝ, 0 ≤ z ∧ z + D 0 2 ≤ 1 ∧ D 0 0 * D 2 2 = D 1 1 * z^2 := by
  let A := S * diagonal W * S * diagonal Y * S
  have e : d (net L W Y R) = d A := by
    have f : net L W Y R = diagonal L * A * diagonal R := by simp [net, A, Matrix.mul_assoc]
    ext i j
    rw [f]
    simp [d, det_mul, norm_mul, n_det (l i), n_det (r j)]
  dsimp only
  rw [e]
  refine ⟨‖W 1 0 1‖ * ‖Y 1 0 1‖, by positivity, ?_, ?_⟩
  all_goals simp [A, S, d, det_fin_two, diagonal_fin_three, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.vecMul, dotProduct, norm_mul, fun i => (metrics (w i)).2, fun i => (metrics (y i)).2]
  · calc
      _ ≤ _ + 1 * ‖Y 1 0 0‖ * (‖W 1 0 0‖ * 1) := by
        gcongr <;> apply entry_norm_bound_of_unitary <;> first | apply w | apply y
      _ ≤ 1 := by
        nlinarith [(metrics (w 1)).1, (metrics (y 1)).1,
          sq_nonneg (‖W 1 0 0‖ - ‖Y 1 0 0‖), sq_nonneg (‖W 1 0 1‖ - ‖Y 1 0 1‖)]
  · ring

theorem counterexample (K : Type) [RCLike K] :
    let p : M K 6 := fun i j => ↑(P i j)
    ∃ A, (∃ X Y Z U, BD 2 X ∧ BD 2 Y ∧ BD 2 Z ∧ BD 2 U ∧ A = U*p*Z*p*Y*p*X) ∧
      IsU A ∧ ¬ ∃ X Y Z U, BD 2 X ∧ BD 2 Y ∧ BD 2 Z ∧ BD 2 U ∧
        IsU X ∧ IsU Y ∧ IsU Z ∧ IsU U ∧ A = U*p*Z*p*Y*p*X := by
  intro p
  let e := blocks (K := K) (k := 3) (b := 2)
  have hp : p = e.symm S := by
    apply e.injective
    rw [e.apply_symm_apply]
    simp [← Matrix.ext_iff, Fin.forall_fin_succ]
    repeat' first | exact RCLike.ofReal_zero | exact RCLike.ofReal_one | constructor
  let x := (↑(Real.sqrt (14/45)) : K)
  obtain ⟨t,a,b,c⟩ := certificate x
    (by rw [← RCLike.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp [map_ofNat]) (by simp [x])
  refine ⟨e.symm (witness x), ?_, by rw [← view_u (k:=3) (b:=2) finProdFinEquiv,e.apply_symm_apply]; exact t, ?_⟩
  all_goals
    simp only [exists_and_left,bd_exists (k:=3) (b:=2) _ flat_label, view_ud, hp, e, blocks, ← map_mul]
  · unfold witness net; exact ⟨_,_,_,_,rfl⟩
  · rintro ⟨R,r,Y,y,W,w,L,l,f⟩
    obtain ⟨z,hz,hz1,hz2⟩ := bound L W Y R l w y r
    rw [show witness x = net L W Y R from e.symm.injective f] at a b c
    nlinarith
end GS.M4
