module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalPairBound

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondDivisorSupport

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondSectorColumns CenteredMomentSecondScaled CenteredMomentChildAssembly CenteredMomentRowNorm CenteredMomentHeckeColumnWindow CenteredMomentCommonRadialData CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentSecondExceptionalPairBound RayFourExpansion

local notation "O"=>HeckeFamily.O

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

theorem live_right_divisor_norm (D I L:Ideal O)(hD:D≠0)(hI:I≠0)
    (β:Ideal O→ℂ)(H:ℝ)(hβ:∀J,β J≠0→(J.absNorm:ℝ)≤H)
    (hne:β (D*I)≠0)(hLI:L∣I):
    L.absNorm ≤H/ D.absNorm :=by
  have hb:=hβ _ hne
  rw [map_mul,Nat.cast_mul] at hb
  apply (show (L.absNorm:ℝ)≤I.absNorm by
      exact_mod_cast Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)) (map_dvd Ideal.absNorm hLI)).trans
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD))).mpr
  linarith

theorem right_divisor_row_zero
    (D:Ideal O)(hD:Supported D)(S:Finset (Ideal O))(β:Ideal O→ℂ)(H:ℝ)
    (hβ:∀J,β J≠0→(J.absNorm:ℝ)≤H)(L:Ideal O)(hL:H/(D.absNorm:ℝ)<L.absNorm)
    (η)(t)(A:O)(ξ)(v:sectorPool D hD.1 S→ℂ)(z:O):
    rowPolynomial Finset.univ (sectorElement D hD.1 S)
      (fun I=>divisorCoefficient L (sectorElement D hD.1 S)
        (movingCoefficient A (sectorElement D hD.1 S)
          (fun I:sectorPool D hD.1 S=>β (D*I)*heightCoeff η t I)) ξ I*v I) z=0 :=by
  unfold rowPolynomial
  apply Finset.sum_eq_zero
  intro I hI
  exact mul_eq_zero_of_left
    (mul_eq_zero_of_left (by
        unfold divisorCoefficient
        rw [sectorElement_span]
        split_ifs with hd
        · simp only [movingCoefficient,show β _=0 by
              by_contra hn
              exact (not_le_of_gt hL) (live_right_divisor_norm D I L hD.1
                (sectorPool_supported D hD.1 S I).1 β H hβ hn hd),zero_mul]
        · rfl) _) _

theorem originalPair_filter_right {ι }[Fintype ι][DecidableEq ι]
    (s:Input ι)(η)(χ ξ)(A)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(R seed:Ideal O)
    (t w X Y H)(Ds)(rows)
    (hβ:∀I:Ideal O,finiteColumnCoefficient (Fintype.piFinset s.pools)
      (profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed) I≠0→
      (I.absNorm:ℝ)≤H):
    originalPair s η χ ξ A C D hC hD R seed t w X Y Ds rows=
      originalPair s η χ ξ A C D hC hD R seed t w X Y
        (Ds.filter (fun L=> L.absNorm ≤H/ D.absNorm)) rows :=by
  unfold originalPair
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro L hLD
  by_cases hL:L.absNorm≤H/D.absNorm
  · grind
  · rw [ite_eq_right hL]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro z hzr
    apply mul_eq_zero_of_right
    exact norm_eq_zero.mpr ((right_divisor_row_zero D hD (finiteColumns (Fintype.piFinset s.pools))
          _
          H hβ L (lt_of_not_ge hL) η t A ξ) _ _)
