module
public import Solution.Errors
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.GRewrite

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03
open Compact.Affine20 Compact.NativeNormKernel
set_option maxHeartbeats 800000

local notation "Bilin(" V ")" => V →ₗ[ℝ] V →ₗ[ℝ] V

/-- Bounds on the product defect and its noisy lower estimate are used
with two different target algebras. Keep the quantifiers identical. -/
local macro "DefectLE(" f:term "," j:term "," m:term ")" : term =>
  `(∀ a b : Albert, ‖$f (jordan a b) - $j ($f a) ($f b)‖ ≤ $m * nA a * nA b)
local macro "NoisyLower(" f:term "," j:term ")" : term =>
  `(∀ T : Triple, (∀ a : Fin 3, Frame (T a)) → ∀ (noisy : Readouts) (ε μ : ℝ), 0 ≤ μ →
      ErrorsAtMost noisy (exactReadouts T) ε → DefectLE($f,$j,μ) →
      (|weightedScore noisy| - 12 * ε) / (1216 * Real.sqrt 2) ≤ μ)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def Q (j : Bilin(E)) (a : E) : E →ₗ[ℝ] E :=
  (2 : ℝ) • (j a).comp (j a) - j (j a a)

structure Target (j : Bilin(E)) : Prop where
  comm : ∀ a b, j a b = j b a
  mul : ∀ a b, ‖j a b‖ ≤ ‖a‖ * ‖b‖
  quad : ∀ a b, ‖Q j a b‖ ≤ ‖a‖^2 * ‖b‖
  cancel : ∀ x y z, Inner.inner ℝ (Q j x (Q j y z)) (Q j z (j x y)) =
    Inner.inner ℝ (Q j y (Q j x z)) (Q j z (j x y))

/- Propagate the defect through each of the two ordered histories separately. -/
variable {j : Bilin(E)} (t : Target j) (f : Albert →ₗ[ℝ] E) (hf : ∀ x, ‖f x‖ = nA x)
include t hf

private theorem defect (μ R : ℝ) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (hdef : DefectLE(f,j,μ))
    (x y z) (hx : nA x ≤ R) (hy : nA y ≤ R) (hz : nA z ≤ R) :
    |phi x y z| ≤ 38 * μ * R^9 := by
  simp only [nA_eq] at *
  have nest (a b c) : ‖f (jordan a (jordan b c)) - j (f a) (j (f b) (f c))‖ ≤
      2 * μ * ‖a‖ * ‖b‖ * ‖c‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (j (f a) (f (jordan b c))) _).trans ?_
    rw [← map_sub]
    grw [hdef, t.mul, hf, hdef, jordan_norm]
    ring_nf; rfl
  have quad (a b) : ‖f (U a b) - Q j (f a) (f b)‖ ≤ 6 * μ * ‖a‖^2 * ‖b‖ := by
    simp only [U, Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sub,
      map_smul, jordan_comm (jordan a a), t.comm (j (f a) (f a))]
    rw [sub_sub_sub_comm, ← smul_sub]
    grw [norm_sub_le,norm_smul,Real.norm_two,nest,nest]
    ring_nf; rfl
  have step (a b c) : ‖f (U a b) - Q j (f a) c‖ ≤
      6 * μ * ‖a‖^2 * ‖b‖ + ‖a‖^2 * ‖f b - c‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Q j (f a) (f b)) _).trans (add_le_add (quad a b) ?_)
    rw [← map_sub]
    grw [t.quad, hf]
  let H := U z (jordan x y)
  let H' := Q j (f z) (j (f x) (f y))
  have order (a b) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
      |inner (U a (U b z)) H - Inner.inner ℝ (Q j (f a) (Q j (f b) (f z))) H'| ≤
        19 * μ * R^9 := by
    have ip := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (f := f)).mp hf
    rw [← hilbert_inner_eq_native, ← ip]
    unfold H H'
    grw [pairing,step a,quad,step z,hdef,t.quad,t.quad]
    simp only [hf]
    grw [U_norm,U_norm,jordan_norm,ha,hb,hx,hy,hz,hz]; ring_nf; rfl
  have p := abs_le.mp (order x y hx hy)
  have q := abs_le.mp (order y x hy hx)
  have h := t.cancel (f x) (f y) (f z)
  unfold H' at p q
  change |inner (U x (U y z) - U y (U x z)) H| ≤ _
  rw [inner_sub_left, abs_le]
  constructor <;> linarith

private theorem noisy_bound : NoisyLower(f,j) := by
  intro T hT noisy ε μ hμ hreadout hdef
  have hb (a) : nA (encoder (T a)) ≤ Real.sqrt 2 := by rw [nA, (hT a).encoder_norm]
  have hp : |phiOf T| ≤ 38 * μ * Real.sqrt 2 ^ 9 :=
    defect t f hf μ _ hμ (by positivity) hdef _ _ _ (hb f0) (hb f1) (hb f2)
  rw [show 9 = 2 * 4 + 1 from rfl,pow_succ,pow_mul,Real.sq_sqrt (by norm_num),abs_le] at hp
  have he := abs_le.mp (reading_error hreadout)
  rw [div_le_iff₀ (by positivity), sub_le_iff_le_add, abs_le]
  constructor <;> linarith

end

/-- The coordinatewise special Jordan product in arbitrary Euclidean dimension. -/
private abbrev D (n : ℕ) := EuclideanSpace ℝ (Fin n)
private def diag (n) : Bilin(D n) := by
  refine LinearMap.mk₂ ℝ diagonalNProduct ?_ ?_ ?_ ?_
  all_goals intros; ext; simp [diagonalNProduct]; ring

private theorem diag_target (n) : Target (diag n) := by
  have mul (a b : D n) : ‖diag n a b‖ ≤ ‖a‖ * ‖b‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (a i * b i)^2 ≤ _
    rw [mul_pow, ← sq_abs (a i)]
    gcongr
    exact PiLp.norm_apply_le a i
  have sand (a b : D n) : Q (diag n) a b = diag n a (diag n a b) := by
    ext; simp [Q,diag,diagonalNProduct]; ring
  refine ⟨?_,mul,?_,?_⟩
  · intro a b; ext i; exact mul_comm (a i) (b i)
  · intro a b
    grw [sand, mul, mul]; ring_nf; rfl
  · intro x y z
    congr 1
    simp only [sand]; ext; simp [diag,diagonalNProduct]; ring

section
variable {n : ℕ} (f : Albert →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hf : ∀ x, ‖f x‖ = nA x)
include hf

theorem diagonalN_defect_response_radius (μ R : ℝ) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (hdef : DefectLE(f,diagonalNProduct,μ)) :
    ∀ x y z : Albert, nA x ≤ R → nA y ≤ R → nA z ≤ R → |phi x y z| ≤ 38 * μ * R^9 :=
  defect (diag_target n) f hf μ R hμ hR hdef

theorem frame_noisy_diagonalN_defect_lower : NoisyLower(f,diagonalNProduct) :=
  noisy_bound (diag_target n) f hf
end

theorem frame_noisy_represented_defect_lower
    {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedRing N] [NormedAlgebra ℝ N]
    (jE : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (f : Albert →ₗ[ℝ] E) (hf : ∀ x : Albert, ‖f x‖ = nA x)
    (ρ : E →ₗᵢ[ℝ] N) (τ : N →ₗ[ℝ] ℝ)
    (hj : ∀ a b : E, ρ (jE a b) =
      (1 / 2 : ℝ) • (ρ a * ρ b + ρ b * ρ a))
    (hB : ∀ a b : E, Inner.inner ℝ a b = τ (ρ a * ρ b))
    (hcyclic : ∀ a b : N, τ (a * b) = τ (b * a)) : NoisyLower(f,jE) := by
  refine noisy_bound (j := jE) ?_ f hf
  have sand (a b) : ρ (Q jE a b) = ρ a * ρ b * ρ a := by
    simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      map_smul, map_sub, hj, smul_mul_assoc, mul_smul_comm, mul_add, add_mul,
      smul_add, smul_smul, mul_assoc]
    module
  constructor
  · intro a b; apply ρ.injective; rw [hj,hj,add_comm]
  · intro a b
    rw [← ρ.norm_map (jE a b), hj, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    grw [norm_add_le,norm_mul_le,norm_mul_le,ρ.norm_map,ρ.norm_map]; ring_nf; rfl
  · intro a b
    rw [← ρ.norm_map (Q jE a b), sand]
    grw [norm_mul_le,norm_mul_le,ρ.norm_map,ρ.norm_map]; ring_nf; rfl
  · intro x y z
    let p := ρ x * ρ y * ρ z
    let q := ρ y * ρ x * ρ z
    have u := hcyclic p (q * p)
    have v := hcyclic (p * q) q
    simp only [p,q,hB,sand,hj,smul_mul_assoc,mul_smul_comm,mul_add,add_mul,
      map_smul,map_add,mul_assoc] at u v ⊢
    rw [u,v]

end Glennie.SubmissionR03
