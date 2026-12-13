module

public import OAI.NumberTheory.DirichletL.Descent.IdealMasks

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open CompletedGauss

section
variable (Ψ : Eis →* ℂ) (W : ℝ → ℂ)

def markedCompletedT (X : ℝ)
    (d : EisIdeal → ℂ) : ℂ :=
  ∑' I : EisIdeal, ∑' J : EisIdeal, summand Ψ W X I J * d (I * J ^ 3)

section
variable (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X) (d : EisIdeal → ℂ)
include hW hX

theorem markedCompletedT_summable :
    Summable fun p : EisIdeal × EisIdeal =>
      summand Ψ W X p.1 p.2 * d (p.1 * p.2 ^ 3) := by
  apply summable_of_hasFiniteSupport
  apply completedT_finite_support Ψ W hW X hX |>.subset
  simp

theorem markedCompletedT_eq_tsum :
    markedCompletedT Ψ W X d = ∑' p : EisIdeal × EisIdeal,
      summand Ψ W X p.1 p.2 * d (p.1 * p.2 ^ 3) :=
  markedCompletedT_summable Ψ W hW X hX d |>.tsum_prod.symm

end

theorem markedCompletedT_const_mul (X : ℝ)
    (c : ℂ) (d : EisIdeal → ℂ) :
    markedCompletedT Ψ W X (c * d ·) = c * markedCompletedT Ψ W X d := by
  simp only [markedCompletedT, mul_left_comm _ c, tsum_mul_left]

end

theorem markedCompletedT_finset_sum {ι : Type*} (s : Finset ι)
    (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (hW : HasCompactSupport W)
    (X : ℝ) (hX : 0 < X) (d : ι → EisIdeal → ℂ) :
    markedCompletedT Ψ W X (∑ i ∈ s, d i ·) =
      ∑ i ∈ s, markedCompletedT Ψ W X (d i) := by
  simp only [markedCompletedT_eq_tsum Ψ W hW X hX, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i _ => markedCompletedT_summable Ψ W hW X hX <| d i

variable (Ψ : Eis →* ℂ) (W : ℝ → ℂ)

def markedExpandedTerm (X : ℝ)
    (d : EisIdeal → ℂ) (I H J : EisIdeal) : ℂ :=
  expandedTerm Ψ W X I H J * d (I * (H * J) ^ 3)

theorem markedExpandedTerm_finite_support
    (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X) (d : EisIdeal → ℂ) :
    Function.support (fun p : EisIdeal × EisIdeal × EisIdeal =>
      markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2) |>.Finite := by
  apply finite_support_expandedTerm Ψ W hW X hX |>.subset
  intro p hp hz
  apply hp
  simp only [markedExpandedTerm, hz, zero_mul]

section
variable (X : ℝ) (d : EisIdeal → ℂ)

theorem markedExpandedTerm_scale (I H J : EisIdeal) :
    (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ H *
      (summand Ψ W (X / 𝒩 H ^ 3) I J * d (H ^ 3 * (I * J ^ 3))) =
      markedExpandedTerm Ψ W X d I H J := by
  rw [← mul_assoc, expandedTerm_scale]
  unfold markedExpandedTerm
  congr 2
  ring

theorem weighted_markedCompletedT_reopen (H : EisIdeal) :
    (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ H *
      markedCompletedT Ψ W (X / 𝒩 H ^ 3) (fun A => d <| H ^ 3 * A) =
      ∑' I : EisIdeal, ∑' J : EisIdeal, markedExpandedTerm Ψ W X d I H J := by
  simp only [markedCompletedT, ← tsum_mul_left, markedExpandedTerm_scale]

end

variable (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X) (d : EisIdeal → ℂ)
include hW hX

theorem marked_cube_inner_inverse (I : EisIdeal) :
    (∑' H : EisIdeal, ∑' J : EisIdeal, markedExpandedTerm Ψ W X d I H J) =
      columnWeight Ψ I / (Real.sqrt 𝒩 I : ℂ) *
        Vstar W (𝒩 I / X) * d I := by
  let f := fun B =>
    columnWeight Ψ I / (Real.sqrt 𝒩 I : ℂ) *
      Vstar W (𝒩 I * 𝒩 B ^ 3 / X) * d (I * B ^ 3)
  have heq (H J : EisIdeal) :
      (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ (H * J) * f (H * J) =
        markedExpandedTerm Ψ W X d I H J := by
    simp only [f, markedExpandedTerm, expandedTerm, map_mul, Nat.cast_mul, mul_pow,
      mul_assoc]
  have hp : Function.support (fun p : EisIdeal × EisIdeal =>
      markedExpandedTerm Ψ W X d I p.1 p.2) |>.Finite := by
    change ((fun p : EisIdeal × EisIdeal => (I, p)) ⁻¹'
      Function.support (fun p : EisIdeal × EisIdeal × EisIdeal =>
        markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2)).Finite
    exact Set.Finite.preimage (fun a _ b _ hab => Prod.mk.inj hab |>.2) <| markedExpandedTerm_finite_support Ψ W hW X hX d
  simpa only [heq, f, map_one, Nat.cast_one, one_pow, mul_one] using (ideal_cube_convolution (cubeWeight Ψ) (cubeWeight_zero Ψ) f
    <| by simpa only [heq] using hp)

theorem marked_cube_inverse_vstar :
    (∑' H : EisIdeal, (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ H *
      markedCompletedT Ψ W (X / 𝒩 H ^ 3) (fun A => d <| H ^ 3 * A)) =
    ∑' I : EisIdeal, columnWeight Ψ I / (Real.sqrt 𝒩 I : ℂ) *
      Vstar W (𝒩 I / X) * d I := by
  let F : EisIdeal × EisIdeal × EisIdeal → ℂ :=
    fun p => markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2
  have hF : Summable F :=
    summable_of_hasFiniteSupport <| markedExpandedTerm_finite_support Ψ W hW X hX d
  let e : (EisIdeal × EisIdeal × EisIdeal) ≃ (EisIdeal × EisIdeal × EisIdeal) := {
    toFun := fun p => (p.2.1, p.1, p.2.2)
    invFun := fun p => (p.2.1, p.1, p.2.2)
    left_inv := by rintro ⟨I, H, J⟩; rfl
    right_inv := by rintro ⟨I, H, J⟩; rfl }
  have hswap : Summable fun p => F <| e p := e.summable_iff.mpr hF
  calc
    _ = ∑' H : EisIdeal, ∑' I : EisIdeal, ∑' J : EisIdeal,
        markedExpandedTerm Ψ W X d I H J := by
      simp only [weighted_markedCompletedT_reopen]
    _ = ∑' p : EisIdeal × EisIdeal × EisIdeal, F (e p) := by
      rw [hswap.tsum_prod]
      apply tsum_congr
      intro H
      exact hswap.prod_factor H |>.tsum_prod.symm
    _ = ∑' p : EisIdeal × EisIdeal × EisIdeal, F p := e.tsum_eq F
    _ = ∑' I : EisIdeal, ∑' H : EisIdeal, ∑' J : EisIdeal,
        markedExpandedTerm Ψ W X d I H J := by
      rw [hF.tsum_prod]
      apply tsum_congr
      intro I
      exact hF.prod_factor I |>.tsum_prod
    _ = _ := tsum_congr <| marked_cube_inner_inverse Ψ W hW X hX d

theorem marked_cube_inverse :
    (Real.sqrt X : ℂ)⁻¹ *
      (∑' I : EisIdeal, columnWeight Ψ I * d I * W (𝒩 I / X)) =
    ∑' H : EisIdeal, (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ H *
      markedCompletedT Ψ W (X / 𝒩 H ^ 3) (fun A => d <| H ^ 3 * A) := by
  rw [marked_cube_inverse_vstar Ψ W hW X hX d, ← tsum_mul_left]
  apply tsum_congr
  intro I
  rw [vstar_source_normalization Ψ W X hX I]
  ring

end OAI.SevenEighths.InverseMoment
