module

public import QPBT.LowDegree.Recovery

/-! # Simultaneous low-degree soundness via one higher-dimensional test -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace MIPStarRE.QPBT.Palomar

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries
open DistanceCalculus
noncomputable section

open Reduction

/-- Quantum soundness of the simultaneous low-degree test. -/
theorem exists_ld_soundness :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧
      ∀ (P : LowDegreeParams) (ε : ℝ), 0 < ε →
        ∀ S : LowDegreeStrategy P (fixedFieldModel P.q
            P.is_admissible_size).K,
          S.IsProjective →
          1 - ε ≤ S.value (lowDegreeGame P
            (binaryRepresentation
              (fixedFieldModel P.q
                P.is_admissible_size))) →
          ∃ GA : LowDegreePolynomialPOVM P
              (fixedFieldModel P.q
                P.is_admissible_size).K S.ιA,
            ∃ GB : LowDegreePolynomialPOVM P
                (fixedFieldModel P.q
                  P.is_admissible_size).K S.ιB,
              ldPointPolynomialDefect P S GB ≤
                  deltaLd a b ε P.q P.m P.d P.k ∧
                ldPolynomialPointDefect P S GA ≤
                  deltaLd a b ε P.q P.m P.d P.k ∧
                ldPolynomialPolynomialDefect P S GA GB ≤
                  deltaLd a b ε P.q P.m P.d P.k := by
  classical
  refine ⟨10^25,1/40000,by norm_num,by norm_num,by norm_num,?_⟩
  intro P ε he S hS hw
  obtain ⟨σ,hs,hc⟩ := seeds S hw
  obtain ⟨L,R,l,r,c⟩ := Test.mainFormal P.ldt _ _ ((pass S hS σ hs).trans hc)
    _ (enough P) (by have := P.hm; have := P.hd; unfold rounds; positivity)
  have h0 : 0 ≤ price P := by unfold price; positivity
  have hl := l.offDiagonalBound
  have hr := r.offDiagonalBound
  have hb := c.offDiagonalBound
  simp only [bipartiteConsError, uniform] at hl hr hb
  rw [← Fintype.expect_equiv (decode P).symm _ _ (fun _ => rfl), expect_pair] at hl hr
  simp only [play, point, IdxProjMeas.toIdxSubMeas, Equiv.apply_symm_apply] at hl hr
  refine ⟨out (L.postprocess recover),out (R.postprocess recover),?_,?_,?_⟩ <;>
    apply le_trans _ (absorb P he)
  · refine (compared S (fun u => left S hS (P.Q u)) (fun _ => R.postprocess recover)
      (fun _ => P.values) evalLowDegreePolynomialTuple).le.trans ?_
    simp only [bad, ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp]
    apply le_trans _ (add_le_add hl le_rfl)
    rw [← Fintype.expect_const (ι := P.V) (price P), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun u _ => random _ _ R (normalized S) P.values (decoded u)
      (fun a => pt (u,a)) (readout u) h0 (fun a p h => by
        simpa only [pt, eq_comm] using! collision p u (P.values a) h.symm)
  · refine (compared S (fun _ => L.postprocess recover) (fun u => right S hS (P.Q u))
      evalLowDegreePolynomialTuple (fun _ => P.values)).le.trans ?_
    simp only [bad, ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp]
    apply le_trans _ (add_le_add hr le_rfl)
    rw [← Fintype.expect_const (ι := P.V) (price P), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun u _ => random _ L _ (normalized S) (decoded u) P.values
      (readout u) (fun a => pt (u,a)) h0 (fun p a => collision p u (P.values a))
  · refine (consistency S (fun _ : Unit => L.postprocess recover) (fun _ => R.postprocess recover)).le.trans ?_
    exact (Finset.expect_le_expect fun _ _ => process _ L R recover).trans
      (hb.trans (le_add_of_nonneg_right h0))

end

end MIPStarRE.QPBT.Palomar
