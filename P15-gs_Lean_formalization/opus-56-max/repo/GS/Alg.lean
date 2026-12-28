import GS.Orb
open Matrix Polynomial
open scoped ComplexOrder
namespace GS
noncomputable section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) 𝕜

instance : FiniteDimensional ℝ (M × M) := Module.Finite.prod

/-- real Frobenius form -/
def frob : LinearMap.BilinForm ℝ M := LinearMap.mk₂ ℝ (fun A B => RCLike.re (Aᴴ * B).trace) (by simp [add_mul]) (by simp [RCLike.smul_re]) (by simp [mul_add]) (by simp [RCLike.smul_re])

theorem frob_symm (A B : M) : frob A B = frob B A := by
  change RCLike.re (Aᴴ * B).trace = RCLike.re (Bᴴ * A).trace
  rw [← conjTranspose_conjTranspose (Bᴴ * A), trace_conjTranspose]; simp

theorem frob_pos {A : M} (h : frob A A = 0) : A = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.1 (RCLike.ext_iff.2 ⟨h.trans (map_zero _).symm, (RCLike.conj_eq_iff_im.1 (by rw [starRingEnd_apply, ← trace_conjTranspose]; simp)).trans (map_zero _).symm⟩)

theorem frob_left (A B C : M) : frob (A * B) C = frob A (C * Bᴴ) ∧ frob (B * A) C = frob A (Bᴴ * C) := by
  constructor
  · change RCLike.re _ = RCLike.re _
    rw [conjTranspose_mul, mul_assoc, trace_mul_comm, mul_assoc]
  · change RCLike.re _ = RCLike.re _
    rw [conjTranspose_mul, mul_assoc]

/-- infinitesimal two-sided action and its adjoint -/
def Tl (X : M) : M × M →ₗ[ℝ] M := (LinearMap.mulRight ℝ X).coprod (-LinearMap.mulLeft ℝ X)
def Tr (X : M) : M →ₗ[ℝ] M × M := (LinearMap.mulRight ℝ Xᴴ).prod (-LinearMap.mulLeft ℝ Xᴴ)

def Q : LinearMap.BilinForm ℝ (M × M) := frob.compl₁₂ (.fst ..) (.fst ..) + frob.compl₁₂ (.snd ..) (.snd ..)

theorem adj (X Z : M) (ξ : M × M) : frob (Tl X ξ) Z = Q ξ (Tr X Z) := by
  change frob (ξ.1 * X + -(X * ξ.2)) Z = frob ξ.1 (Z * Xᴴ) + frob ξ.2 (-(Xᴴ * Z))
  rw [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, (frob_left ..).1, (frob_left ξ.2 X Z).2, map_neg]

theorem Q_symm (x y : M × M) : Q x y = Q y x := congrArg₂ (· + ·) (frob_symm ..) (frob_symm ..)
theorem Q_pos {x : M × M} (h : Q x x = 0) : x = 0 := by
  have nn (A : M) : 0 ≤ frob A A := (RCLike.nonneg_iff.1 (posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  have h := (add_eq_zero_iff_of_nonneg (nn _) (nn _)).1 h
  exact Prod.ext (frob_pos h.1) (frob_pos h.2)

def NN (p : M × M →ₗ[ℝ] M × M) (X : M) : Module.End ℝ M := Tl X ∘ₗ p ∘ₗ Tr X

theorem alg (𝒜 : StarSubalgebra ℝ (M × M)) (P : M) : ∃ (p : M × M →ₗ[ℝ] M × M) (f : ℝ[X]), (∀ x, p x = x ↔ x ∈ 𝒜 ∧ star x = -x) ∧ (∀ x, p (p x) = p x) ∧
    ∀ u ∈ 𝒜, u ∈ unitary (M × M) → let X := u.1 * P * star u.2
      (∀ Z, NN p X (aeval (NN p X) f Z) = u.1 * NN p P (aeval (NN p P) f (star u.1 * Z * u.2)) * star u.2) ∧
      (∀ Z x, frob (Z - NN p X (aeval (NN p X) f Z)) (Tl X (p x)) = 0) ∧ ∀ x, NN p X (aeval (NN p X) f (Tl X (p x))) = Tl X (p x) := by
  obtain ⟨p, hp⟩ := exists_proj Q_symm (fun _ => Q_pos) (Subalgebra.toSubmodule 𝒜.toSubalgebra ⊓ skewAdjoint.submodule ℝ (M × M))
  have hW x := (hp x _).1 rfl
  have hQ x y : Q (p x) (p y) = Q (p x) y := by
    have := (hW y).2 (p x) (hW x).1
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have sym X Z Y : frob (NN p X Z) Y = frob Z (NN p X Y) := by
    rw [frob_symm Z]
    exact (adj ..).trans (((hQ _ _).symm.trans (Q_symm ..)).trans ((hQ _ _).trans (adj ..).symm))
  obtain ⟨f, hf⟩ := exists_pinv (fun _ => frob_pos) (sym P)
  refine ⟨p, f, fun x => (hp x x).trans ⟨And.left, fun h => ⟨h, by simp⟩⟩, fun x => (hp _ _).2 ⟨(hW x).1, by simp⟩, fun u hu hu' => ?_⟩
  intro X
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hu'
  have k1 (y : M) : star u.1 * (u.1 * y) = y := by rw [← mul_assoc, show star u.1 * u.1 = 1 from congrArg Prod.fst h1, one_mul]
  have k2 (y : M) : star u.2 * (u.2 * y) = y := by rw [← mul_assoc, show star u.2 * u.2 = 1 from congrArg Prod.snd h1, one_mul]
  have cj {v y : M × M} (hv : v ∈ 𝒜) (h : y ∈ Subalgebra.toSubmodule 𝒜.toSubalgebra ⊓ skewAdjoint.submodule ℝ (M × M)) :
      v * y * star v ∈ Subalgebra.toSubmodule 𝒜.toSubalgebra ⊓ skewAdjoint.submodule ℝ (M × M) :=
    ⟨𝒜.mul_mem (𝒜.mul_mem hv h.1) (star_mem hv : star v ∈ 𝒜), by
      change star _ = -_
      rw [star_mul, star_mul, star_star, show star y = -y from h.2, neg_mul, mul_neg, mul_assoc]⟩
  have e1 y : p (u * y * star u) = u * p y * star u := (hp _ _).2 ⟨cj hu (hW y).1, fun z hz => by
    have := (hW y).2 _ (cj (star_mem hu) hz)
    rw [star_star] at this
    rw [← sub_mul, ← mul_sub]
    generalize y - p y = w at this ⊢
    refine .trans ?_ this
    have t (a b c : M) : frob a (b * c * star b) = frob (star b * a * b) c := by
      rw [(frob_left (star b * a) b c).1, (frob_left a (star b) _).2]
      simp [star_eq_conjTranspose, mul_assoc]
    exact congrArg₂ (· + ·) (t ..) (t ..)⟩
  have e2 Z : NN p X (u.1 * Z * star u.2) = u.1 * NN p P Z * star u.2 := by
    have : Tr X (u.1 * Z * star u.2) = u * Tr P Z * star u := by
      refine Prod.ext (?_ : u.1 * Z * star u.2 * star X = u.1 * (Z * star P) * star u.1) (?_ : -(star X * (u.1 * Z * star u.2)) = u.2 * -(star P * Z) * star u.2) <;>
        simp only [X, star_mul, star_star, mul_assoc, k1, k2, mul_neg, neg_mul]
    change Tl X (p (Tr X _)) = u.1 * Tl P (p (Tr P Z)) * star u.2
    rw [this, e1]
    generalize p (Tr P Z) = y
    change u.1 * y.1 * star u.1 * X + -(X * (u.2 * y.2 * star u.2)) = u.1 * (y.1 * P + -(P * y.2)) * star u.2
    simp only [X, mul_assoc, k1, k2, mul_add, add_mul, mul_neg, neg_mul]
  have e3 (g : ℝ[X]) : ∀ Z, aeval (NN p X) g (u.1 * Z * star u.2) = u.1 * aeval (NN p P) g Z * star u.2 := by
    refine g.induction_on (fun a Z => ?_) (fun g h hg hh Z => ?_) fun k a h Z => ?_
    · simp
    · simp [hg, hh, mul_add, add_mul]
    · have s (N : Module.End ℝ M) Y : aeval N (C a * .X ^ (k + 1)) Y = aeval N (C a * .X ^ k) (N Y) := by rw [pow_succ, ← mul_assoc, aeval_mul, aeval_X]; rfl
      rw [s, s, e2, h]
  have e3 (g : ℝ[X]) Z : aeval (NN p X) g Z = u.1 * aeval (NN p P) g (star u.1 * Z * u.2) * star u.2 := by
    rw [← e3, ← mul_assoc, ← mul_assoc, show u.1 * star u.1 = 1 from congrArg Prod.fst h2, one_mul, mul_assoc, show u.2 * star u.2 = 1 from congrArg Prod.snd h2, mul_one]
  have e4 Z : NN p X (Z - NN p X (aeval (NN p X) f Z)) = 0 := by
    have := e3 (.X * .X * f - .X) Z
    simp only [aeval_sub, aeval_mul, aeval_X, hf, sub_self, LinearMap.zero_apply, mul_zero, zero_mul, LinearMap.sub_apply, sub_eq_zero] at this
    rw [map_sub, ← this]
    exact sub_self _
  have h1 Z x : frob (Z - NN p X (aeval (NN p X) f Z)) (Tl X (p x)) = 0 := by
    have h := e4 Z
    generalize Z - _ = Y at h ⊢
    have h3 : p (Tr X Y) = 0 := Q_pos ((hQ _ _).trans ((adj ..).symm.trans (by
      change frob (NN p X Y) Y = 0
      rw [h]; simp)))
    rw [frob_symm, adj, ← hQ, h3, map_zero]
  refine ⟨fun Z => by simpa using e3 (.X * f) Z, h1, fun x => (sub_eq_zero.1 (frob_pos ?_)).symm⟩
  refine .trans (congrArg _ ?_) (h1 (Tl X (p x)) (x - Tr X (aeval (NN p X) f (Tl X (p x)))))
  rw [map_sub, map_sub]
  rfl
end
end GS
