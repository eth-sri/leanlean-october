module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Descent.IdealMasks

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open CompletedGauss

section
variable (Ψ : Eis →* ℂ) (W : ℝ → ℂ)

def markedCompletedT (X)
    (d : Ideal Eis → ℂ)  :=
  ∑' I : Ideal Eis, ∑' J : Ideal Eis, summand Ψ W X I J * d (I * J ^ 3)

section
variable (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X) (d : Ideal Eis → ℂ)
include hW hX

theorem markedCompletedT_summable :
    Summable (fun p : Ideal Eis × Ideal Eis =>
      summand Ψ W X p.1 p.2 * d (p.1 * p.2 ^ 3)) := by
  apply summable_of_hasFiniteSupport
  apply (completedT_finite_support Ψ W hW X hX).subset
  simp

theorem markedCompletedT_eq_tsum :
    markedCompletedT Ψ W X d = ∑' p : Ideal Eis × Ideal Eis,
      summand Ψ W X p.1 p.2 * d (p.1 * p.2 ^ 3) :=
  (markedCompletedT_summable Ψ W hW X hX d).tsum_prod.symm

end

theorem markedCompletedT_const_mul (X)
    (c) (d) :
    markedCompletedT Ψ W X (fun A => c * d A) = c * markedCompletedT Ψ W X d := by
  simp only [markedCompletedT, mul_left_comm _ c, tsum_mul_left]

end

theorem markedCompletedT_finset_sum {ι } (s)
    (Ψ) (W) (hW : HasCompactSupport W)
    (X) (hX : 0 < X) (d : ι → Ideal Eis → ℂ) :
    markedCompletedT Ψ W X (fun A => ∑ i ∈ s, d i A) =
      ∑ i ∈ s, markedCompletedT Ψ W X (d i) := by
  simp only [markedCompletedT_eq_tsum Ψ W hW X hX, Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => markedCompletedT_summable Ψ W hW X hX _)

variable (Ψ : Eis →* ℂ) (W : ℝ → ℂ)

def markedExpandedTerm (X)
    (d : Ideal Eis → ℂ) (I H J : Ideal Eis)  :=
  expandedTerm Ψ W X I H J * d (I * (H * J) ^ 3)

theorem markedExpandedTerm_finite_support
    (hW : HasCompactSupport W) (X) (hX : 0 < X) (d) :
    (Function.support (fun p : Ideal Eis × Ideal Eis × Ideal Eis =>
      markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2)).Finite := by
  apply (finite_support_expandedTerm Ψ W hW X hX).subset
  intro p hp hz
  apply hp
  simp only [markedExpandedTerm, hz, zero_mul]

section
variable (X : ℝ) (d : Ideal Eis → ℂ)

theorem markedExpandedTerm_scale (I H J : Ideal Eis) :
    UniqueFactorizationMonoid.moebius H * cubeWeight Ψ H *
      (summand Ψ W (X / Ideal.absNorm H ^ 3) I J * d (H ^ 3 * (I * J ^ 3))) =
      markedExpandedTerm Ψ W X d I H J := by
  rw [← mul_assoc, expandedTerm_scale]
  unfold markedExpandedTerm
  congr 2
  ring

theorem weighted_markedCompletedT_reopen (H : Ideal Eis) :
    UniqueFactorizationMonoid.moebius H * cubeWeight Ψ H *
      markedCompletedT Ψ W (X / Ideal.absNorm H ^ 3) (fun A => d (H ^ 3 * A)) =
      ∑' I : Ideal Eis, ∑' J : Ideal Eis, markedExpandedTerm Ψ W X d I H J := by
  simp only [markedCompletedT, ← tsum_mul_left, markedExpandedTerm_scale]

end

variable (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X) (d : Ideal Eis → ℂ)
include hW hX

theorem marked_cube_inner_inverse (I) :
    ∑' H : Ideal Eis, ∑' J : Ideal Eis, markedExpandedTerm Ψ W X d I H J =
      columnWeight Ψ I / Real.sqrt (Ideal.absNorm I) *
        Vstar W (Ideal.absNorm I / X) * d I := by
  let f : Ideal Eis → ℂ := fun B =>
    columnWeight Ψ I / (Real.sqrt (Ideal.absNorm I : ℝ) : ℂ) *
      Vstar W ((Ideal.absNorm I : ℝ) * (Ideal.absNorm B : ℝ) ^ 3 / X) * d (I * B ^ 3)
  have heq (H J : Ideal Eis) :
      (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ (H * J) * f (H * J) =
        markedExpandedTerm Ψ W X d I H J := by
    simp only [f, markedExpandedTerm, expandedTerm, map_mul, Nat.cast_mul, mul_pow,
      mul_assoc]
  have hf := markedExpandedTerm_finite_support Ψ W hW X hX d
  have hp : (Function.support (fun p : Ideal Eis × Ideal Eis =>
      markedExpandedTerm Ψ W X d I p.1 p.2)).Finite := by
    change ((fun p : Ideal Eis × Ideal Eis => (I, p)) ⁻¹'
      Function.support (fun p : Ideal Eis × Ideal Eis × Ideal Eis =>
        markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2)).Finite
    exact Set.Finite.preimage (fun a _ b _ hab => (Prod.mk.inj hab).2) hf
  have hgeneric := show ∑' H : Ideal O, ∑' J : Ideal O, (UniqueFactorizationMonoid.moebius H : ℂ) * (cubeWeight Ψ) (H * J) * f (H * J) = f 1 by
      have hc0 := (cubeWeight_zero Ψ)
      have hfinite : (Function.support (fun p : Ideal O × Ideal O => (UniqueFactorizationMonoid.moebius p.1 : ℂ) * (cubeWeight Ψ) (p.1 * p.2) * f (p.1 * p.2))).Finite := (by grind)
      let F : Ideal O × Ideal O → ℂ := fun p =>
        UniqueFactorizationMonoid.moebius p.1 * (cubeWeight Ψ) (p.1 * p.2) * f (p.1 * p.2)
      have hF : Summable F := summable_of_hasFiniteSupport hfinite
      have hfiber (B : Ideal O) : ∑' p : MulFiber B, F p.val =
          if B = 1 then f 1 else 0 := by
        by_cases hB : B = 0
        · subst B
          simp only [show ∀ p : MulFiber 0, F p.val = 0 by grind, tsum_zero, zero_ne_one, ite_false]
        · calc
            _ = ∑' p : MulFiber B, UniqueFactorizationMonoid.moebius p.val.1 * ((cubeWeight Ψ) B * f B) := by
              grind
            _ = _ := by
              rw [tsum_mul_right]
            _ = if B = 1 then f 1 else 0 := by
              rw [mulFiber_moebius_sum B hB]
              grind
      have hs := hF.hasSum.tsum_fiberwise (fun p => p.1 * p.2)
      change HasSum (fun B => ∑' p : MulFiber B, F p.val) (∑' p, F p) at hs
      simp_rw [hfiber] at hs
      rw [← hF.tsum_prod]
      simpa  using hs.tsum_eq.symm
  simpa only [heq, f, map_one, Nat.cast_one, one_pow, mul_one] using hgeneric

theorem marked_cube_inverse :
    (Real.sqrt X : ℂ)⁻¹ *
      ∑' I : Ideal Eis, columnWeight Ψ I * d I * W (Ideal.absNorm I / X) =
    ∑' H : Ideal Eis, UniqueFactorizationMonoid.moebius H * cubeWeight Ψ H *
      markedCompletedT Ψ W (X / Ideal.absNorm H ^ 3) (fun A => d (H ^ 3 * A)) := by
  rw [show ∑' H : Ideal Eis, (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ H * markedCompletedT Ψ W (X / (Ideal.absNorm H : ℝ) ^ 3) (fun A => d (H ^ 3 * A)) = ∑' I : Ideal Eis, columnWeight Ψ I / (Real.sqrt (Ideal.absNorm I : ℝ) : ℂ) * Vstar W ((Ideal.absNorm I : ℝ) / X) * d I by
      let F : Ideal Eis × Ideal Eis × Ideal Eis → ℂ :=
        fun p => markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2
      have hF : Summable F :=
        summable_of_hasFiniteSupport (markedExpandedTerm_finite_support Ψ W hW X hX d)
      let e : Ideal Eis × Ideal Eis × Ideal Eis ≃ Ideal Eis × Ideal Eis × Ideal Eis := {
        toFun := fun p => (p.2.1, p.1, p.2.2)
        invFun := fun p => (p.2.1, p.1, p.2.2)
        left_inv := by grind
        right_inv := by grind }
      have hswap : Summable (fun p => F _) := e.summable_iff.mpr hF
      calc
        _ = ∑' H : Ideal Eis, ∑' I : Ideal Eis, ∑' J : Ideal Eis,
            markedExpandedTerm Ψ W X d I H J := by
          simp only [weighted_markedCompletedT_reopen]
        _ = ∑' p : Ideal Eis × Ideal Eis × Ideal Eis, F _ := by
          rw [hswap.tsum_prod]
          apply tsum_congr
          intro H
          exact (hswap.prod_factor H).tsum_prod.symm
        _ = _ := e.tsum_eq F
        _ = _ := by
          rw [hF.tsum_prod]
          apply tsum_congr
          intro I
          exact (hF.prod_factor I).tsum_prod
        _ = _ := tsum_congr (marked_cube_inner_inverse Ψ W hW X hX d), ← tsum_mul_left]
  apply tsum_congr
  intro I
  rw [vstar_source_normalization Ψ W X hX I]
  ring
