module

public import OAI.NumberTheory.DirichletL.PrimeRows.SmallPartition

public section

namespace OAI

open Set

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeInverseAmplification

theorem nonprincipal_rows_partition (L U) (hL : 1≤L) (hLU : L≤U)
    (f : FreeRow→ℂ) (hf : Summable f) :
    (∑'u : FreeRow,if u.val=1 then 0 else f u)=
      ∑n∈smallDyadicIndices L,∑u∈smallDyadicRows L n,f u +
        ∑u∈rowBand L U,f u + ∑'n : ℕ,∑u∈dyadicRows U n,f u := by
  let g1 := (↑(rowBand 1 L):Set FreeRow).indicator f
  let g2 := (↑(rowBand L U):Set FreeRow).indicator f
  let g3 := {u : FreeRow | u.val≠1 ∧ U≤rowNorm u}.indicator f
  have hg1 : Summable g1 := hf.indicator _
  have hg2 : Summable g2 := hf.indicator _
  have hpoint (u : FreeRow) : (if u.val=1 then 0 else f u)=g1 u+g2 u+g3 u := by
    have hnorm := rowNorm_ge_one u
    by_cases hu : u.val=1
    · simp [g1,g2,g3,mem_rowBand,hu]
    · by_cases hsmall : rowNorm u<L
      · simp [g1,g2,g3,mem_rowBand,hu,hnorm,hsmall,not_le.mpr hsmall,show ¬U≤rowNorm u by linarith]
      · have hL' := le_of_not_gt hsmall
        by_cases hlarge : U≤rowNorm u
        · simp [g1,g2,g3,mem_rowBand,hu,hnorm,hsmall,hL',hlarge,not_lt.mpr hlarge]
        · simp [g1,g2,g3,mem_rowBand,hu,hnorm,hsmall,hL',hlarge,lt_of_not_ge hlarge]
  simp_rw [hpoint]
  rw [(hg1.add hg2).tsum_add (hf.indicator _),hg1.tsum_add hg2,show ∑'u,g1 u =∑u∈rowBand 1 L,f u by
      rw [tsum_eq_sum (s:=rowBand 1 L) (fun u hu=>Set.indicator_of_notMem hu f)]
      apply Finset.sum_congr rfl
      intro u hu
      exact Set.indicator_of_mem hu f,show ∑'u,g2 u =∑u∈rowBand L U,f u by
      rw [tsum_eq_sum (s:=rowBand L U) (fun u hu=>Set.indicator_of_notMem hu f)]
      apply Finset.sum_congr rfl
      intro u hu
      exact Set.indicator_of_mem hu f,show ∑'u,g3 u =∑'n : ℕ,∑u∈dyadicRows U n,f u by
      convert (show Summable (fun n=>∑u∈dyadicRows U n,f u) ∧ (∑'u : FreeRow,if u.val≠1 ∧ U≤rowNorm u then f u else 0)= ∑'n : ℕ,∑u∈dyadicRows U n,f u by
          let e := dyadicRowEquiv U (by linarith)
          have hs : Summable (fun p : Σn : ℕ,dyadicRows U n=>f p.2.val) :=
            e.summable_iff.mpr (hf.subtype (fun u=>u.val≠1 ∧ U≤rowNorm u))
          have heq : (fun n : ℕ=>∑'u : dyadicRows U n,f u.val)= fun n=>∑u∈dyadicRows U n,f u := by
            funext n
            exact Finset.tsum_subtype _ _
          refine ⟨by simpa only [heq] using hs.sigma,?_⟩
          calc
            _ = _ := by
              convert (tsum_subtype {u : FreeRow | u.val≠1 ∧ U≤rowNorm u} f).symm using 1
              · apply tsum_congr
                intro u
                by_cases h : u.val≠1 ∧ U≤rowNorm u
                · simp [h]
                · simp [h]
              · rfl
            _ = ∑'p : Σn : ℕ,dyadicRows U n,f p.2.val := (e.tsum_eq (fun u=>f u.val)).symm
            _ = _ := by rw [hs.tsum_sigma];grind).2 using 1
      apply tsum_congr
      intro u
      by_cases h : u.val≠1 ∧ U≤rowNorm u <;> simp [g3,h],sum_small_dyadicRows]
