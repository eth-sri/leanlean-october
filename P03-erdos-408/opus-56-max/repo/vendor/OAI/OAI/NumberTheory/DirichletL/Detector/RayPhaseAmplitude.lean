module

public import OAI.NumberTheory.DirichletL.Detector.RaySlots
public import OAI.NumberTheory.DirichletL.Hecke.PrimeRow

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeRaySlots

open PNT.AnnularPrimeMass

local notation "Id" => Ideal HeckeFamily.O

theorem weighted_pool_eq_annular (C) (S)
    (W) (a b D) (ha : 0<a) (_hab : a≤b) (hD : 0<D)
    (hW : Function.support W⊆Set.Ioo a b)
    (hS : ∀P∈S,(P.absNorm:ℝ)≤a*D) (g : Id→ℂ) :
    ∑P∈pool C S a b D,W ((P.val.absNorm:ℝ)/D)*g P.val =
      ∑P∈(HeckePrimeAnnular.annulusSet b D).filter (fun P=>Prime P ∧ P∈C),
        W ((P.absNorm:ℝ)/D)*g P := by
  rw [show ∑P∈pool C S a b D,(fun P=>W (P.absNorm/D)*g P) P.val =∑P∈annularPrimeIdeals C a b D\S,(fun P=>W (P.absNorm/D)*g P) P by
      apply Finset.sum_bij (fun P _=>P.val)
      · intro P hP;exact Finset.mem_subtype.mp hP
      · grind
      · intro P hP
        exact ⟨⟨P,((mem_annularPrimeIdeals C a b D P).mp (Finset.mem_sdiff.mp hP).1).2.1⟩,Finset.mem_subtype.mpr hP,rfl⟩
      simp]
  apply Finset.sum_subset (by
      intro P hP
      have hp := (mem_annularPrimeIdeals C a b D P).mp (Finset.mem_sdiff.mp hP).1
      apply Finset.mem_filter.mpr
      refine ⟨?_,hp.2.1,hp.1⟩
      apply ConcretePrimeRowBridge.mem_idealsUpTo.mpr
      refine ⟨Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hp.2.1.ne_zero),?_⟩
      apply hp.2.2.2.trans
      apply Nat.floor_mono
      nlinarith [le_max_right 1 b])
  intro P hP hnot
  have hw : W (P.absNorm/D)=0 := by
    by_contra hn
    have hy := hW hn
    have hp := (Finset.mem_filter.mp hP).2
    apply hnot
    apply Finset.mem_sdiff.mpr
    constructor
    · apply (mem_annularPrimeIdeals C a b D P).mpr
      refine ⟨hp.2,hp.1,?_,?_⟩
      · apply (Nat.floor_lt (mul_nonneg hD.le ha.le)).mpr
        have := (lt_div_iff₀ hD).mp hy.1
        nlinarith
      · apply Nat.le_floor
        have := (div_lt_iff₀ hD).mp hy.2
        nlinarith
    · intro hs
      have := hS P hs
      have := (lt_div_iff₀ hD).mp hy.1
      linarith
  grind

theorem central_phase_norm (M) [NeZero M]
    [Finite (HeckeFamily.O ⧸ M)] (H)
    (S) (u : HeckeFamily.O) (W) (a b D)
    (ha : 0<a) (hab : a≤b) (hD : 0<D) (hW : Function.support W⊆Set.Ioo a b)
    (hS : ∀P∈S,(P.absNorm:ℝ)≤a*D) (z) :
    ‖∑P∈pool (RayQuotient.identityClass M H) S a b D,
      W (P.val.absNorm /D)* P.val.absNorm ^(z-1)*
        (-star (CanonicalRowCompletion.idealRowHom u P.val))‖=
      D^(z.re-1/2)*‖HeckePrimeRow.canonicalPrimeAmplitude M H u W b D z‖ := by
  rw [show ∑P∈pool (RayQuotient.identityClass M H) S a b D, W ((P.val.absNorm:ℝ)/D)*(P.val.absNorm:ℂ)^(z-1)* -star (CanonicalRowCompletion.idealRowHom u P.val) = -(D:ℂ)^(z-1/2)*HeckePrimeRow.canonicalPrimeAmplitude M H u W b D z by
      simp_rw [mul_assoc] at ⊢
      rw [weighted_pool_eq_annular (RayQuotient.identityClass M H) S W a b D ha hab hD hW hS
            (fun P=>(P.absNorm:ℂ)^(z-1)* -star (CanonicalRowCompletion.idealRowHom u P))]
      unfold HeckePrimeRow.canonicalPrimeAmplitude
      rw [←mul_assoc,neg_mul,←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hD.ne'), show z-(1/2:ℂ) + -(1/2:ℂ)=z-1 by ring,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P hP
      have hprime := (Finset.mem_filter.mp hP).2.1
      rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (show (0:ℝ)<P.absNorm by exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hprime.ne_zero)).le hD.le]
      have hd : (D:ℂ)^(z-1)≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hD.ne'))
      field_simp
      simp only [starRingEnd_apply,Complex.ofReal_natCast]
      ring,
    norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hD]
  norm_num
