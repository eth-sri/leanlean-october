module

public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedPhysical

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstRetainedBlock

open ActualEisensteinCubic ConcretePrimeRowBridge HeckeFamily CenteredMomentFirstCommonFourierTransport CenteredMomentFirstReduced CenteredMomentCommonSupport CenteredMomentSectorLocalization

local notation "O"=>ActualEisensteinCubic.O

lemma retained_tsum (R)(f:O→ℂ):
    ∑'h:O,(retainedWeight R (normValue h):ℂ)*f h =
      ∑h∈CenteredMomentSecondRetainedRows.retainedRows R 1,
        (retainedWeight R (normValue h):ℂ)*f h :=by
  apply tsum_eq_sum
  intro h hh
  simp only [show retainedWeight R (normValue h)=0 by
      by_contra hn
      apply hh
      apply CenteredMomentSecondRetainedRows.retained_mem_rows R 1 h one_ne_zero
      grind,Complex.ofReal_zero,zero_mul]

lemma retainedFourierTerm_finite (a b r)(ha:a≠0)(hb:b≠0)(hr:r≠0)
    (χa)(χb)(G)
    (e)(E)(W)(K R):
    retainedFourierTerm a b r ha hb hr χa χb G e E W K R=
      UniqueFactorizationMonoid.moebius E *
      ∑h∈CenteredMomentSecondRetainedRows.retainedRows R 1,
        tripleRow a b r χa χb G e *
          (K/normValue e /normValue (a*(b*r)):ℝ) *
          tripleFourier a b r ha hb hr χa χb G h *
        retainedWeight R (normValue h) *
        EisensteinSchwartzPoisson.paperRadialFourier W
          (K/normValue e *normValue h/normValue (a*(b*r))) :=by
  unfold retainedFourierTerm
  dsimp only
  simp_rw [mul_assoc (retainedWeight R (normValue _):ℂ)]
  rw [retained_tsum]
  simp_rw [Finset.mul_sum]
  grind

lemma finite_pair_row_sum {α β }[Fintype α][Fintype β]
    (rows)(p)[DecidableRel p]
    (c:α→β→ℂ)(μ)(f:α→β→O→ℂ):
    (∑a:α,∑b:β,if p a b then c a b*(μ*∑h∈rows,f a b h) else 0)=
      μ*∑h∈rows,∑a:α,∑b:β,if p a b then c a b*f a b h else 0 :=by
  have hp (a:α)(b:β):
      (if p a b then c a b*(μ*∑h∈rows,f a b h) else 0)=
        ∑h∈rows,μ* if p a b then c a b*f a b h else 0 :=by
    by_cases hab:p a b
    · simp only [hab,ite_true,Finset.mul_sum]
      ring
    · simp [hab]
  simp_rw [hp,Finset.mul_sum]
  calc
    _=_:=by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _=_:=Finset.sum_comm
