module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCommonCutoff

public section

namespace OAI

open MeasureTheory FourierBridge ConcretePrimeRowBridge

open scoped Classical ContDiff

namespace SevenEighths.InverseInitialCommonTransform

open InverseMoment InverseInitialCommonLists InverseInitialCommonProfile InverseInitialCommonCutoff InverseInitialOverlapFourier

variable {σ:Type*} [DecidableEq σ]

theorem original_profile_point
    (W wFresh)(a₀ b₀)(ha₀:0<a₀)
    (hs:Function.support W⊆Set.Icc a₀ b₀)(hW:ContDiff ℝ ∞ W)
    (F)(I:Finset σ)(L)
    (hL:∀i∈I,∀P∈L i,Prime P)(a)
    (hcop:∀q∈I.pi L,Pairwise (Function.onFun IsCoprime (fun i:I=>q i.val i.property)))
    (Z)(hZ:0<Z)(ell lo hi:σ→ℝ)(jlo jhi)
    (ha:∀i∈I,∀q∈L i,a i q≠0→slotRatio Z ell i q∈Set.Icc (lo i) (hi i))
    (hFresh:∀(v:σ→ℝ)(yj yc:ℝ),(∀i∈I,v i∈Set.Icc (lo i) (hi i))→
      yj∈Set.Icc jlo jhi→0<yc→W (yj*yc/ ∏i∈I,v i)≠0→wFresh yc=1)
    (A)(yj yc)(hj:yj∈Set.Icc jlo jhi)(hjpos:0<yj)(hc:0<yc) :
    tupleProfile I L a Z ell W yj yc (∏i∈A,i.val)=
      ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W a₀ b₀ ha₀ hs hW) (Real.log yj) t*
        (primeMark I (fun i=>poolList F (L i))
          (fun i q=>a i q.val*logPhase (-t) (Real.log (slotRatio Z ell i q.val))) A*
          childLogTest wFresh t yc) := by
  rw [← show wFresh yc*tupleProfile I L a Z ell W yj yc (∏i∈A,i.val)=tupleProfile I L a Z ell W yj yc (∏i∈A,i.val) by
      rw [tupleProfile_gates I L a hcop]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hz : (∏i∈I.attach,if q i.val i.property∈ OAI.SevenEighths.InverseInitialOverlapIdealFourier.activeIndices id I L (∏i∈A,i.val) then a i.val (q i.val i.property) else 0)=0
      · grind
      by_cases hw : W (yj*yc/ ∏i∈I.attach,(slotRatio Z ell) i.val (q i.val i.property))=0
      · grind
      have hf := hFresh _ yj yc (show ∀i∈I,OAI.SevenEighths.InverseInitialOverlapSource.tupleCoordinate I (slotRatio Z ell) q i∈Set.Icc (lo i) (hi i) by
          intro i hi
          have hn := Finset.prod_ne_zero_iff.mp hz ⟨i,hi⟩ (Finset.mem_attach _ _)
          have hcoeff : a i (q i hi)≠0 := by
            grind
          simpa only [OAI.SevenEighths.InverseInitialOverlapSource.tupleCoordinate,dite_eq_left hi] using
            ha i hi (q i hi) ((Finset.mem_pi.mp hq) i hi) hcoeff) hj hc
        (by rwa [OAI.SevenEighths.InverseInitialOverlapSource.tupleCoordinate_product])
      grind]
  unfold tupleProfile
  rw [show ∑q∈I.pi L,(∏i∈I.attach,a i.val (q i.val i.property))* (if OAI.SevenEighths.InverseInitialCommonRatios.survivingProduct I q∣ ∏i∈A,i.val then W (yj*yc/ ∏i∈I.attach,slotRatio Z ell i.val (q i.val i.property)) else 0) = ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W a₀ b₀ ha₀ hs hW) (Real.log yj) t*logPhase t (Real.log yc)* primeMark I (fun i=>poolList F (L i)) (fun i q=>a i q.val*logPhase (-t) (Real.log (slotRatio Z ell i q.val))) A by
      have hm (t:ℝ) : primeMark I (fun i=>poolList F (L i))
          (fun i q=>a i q.val*logPhase (-t) (Real.log (slotRatio Z ell i q.val))) A =
          primeMark I L (fun i P=>a i P*logPhase (-t) (Real.log (slotRatio Z ell i P)))
            (OAI.SevenEighths.InverseInitialOverlapIdealFourier.activeIndices id I L (∏i∈A,i.val)) :=
        (show indexedIdealMark id I L (fun i P=>a i P*logPhase (-t) (Real.log (slotRatio Z ell i P))) (∏i∈A,i.val)= primeMark I (fun i=>poolList F (L i)) (fun i q=>(fun i P=>a i P*logPhase (-t) (Real.log (slotRatio Z ell i P))) i q.val) A by
            unfold indexedIdealMark primeMark
            apply Finset.prod_congr rfl
            intro i hi
            exact original_ideal_slot F _ (hL i hi) _ A).symm.trans
          (by
              apply Finset.prod_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              grind [OAI.SevenEighths.InverseInitialOverlapIdealFourier.activeIndices_mem])
      simp_rw [hm]
      rw [← show ∑p∈I.pi L,(∏i∈I.attach,if p i.val i.property∈ OAI.SevenEighths.InverseInitialOverlapIdealFourier.activeIndices id I L (∏i∈A,i.val) then a i.val (p i.val i.property) else 0)* W (yj*yc/ ∏i∈I.attach,(slotRatio Z ell) i.val (p i.val i.property)) = ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W a₀ b₀ ha₀ hs hW) (Real.log yj) t* logPhase t (Real.log yc)* primeMark I L (fun i p=>a i p*logPhase (-t) (Real.log ((slotRatio Z ell) i p))) (OAI.SevenEighths.InverseInitialOverlapIdealFourier.activeIndices id I L (∏i∈A,i.val)) by
          rw [←overlap_tuple_separation]
          apply Finset.sum_congr rfl
          intro p hp
          congr 1
          simp only [CubicReflectionKernel.logSchwartz_apply,Real.exp_sub,Real.exp_add,
            Real.exp_log hjpos,Real.exp_log hc,Real.exp_sum]
          congr 2
          apply Finset.prod_congr rfl
          intro i hi
          exact (Real.exp_log ((fun i hi P hP=>slotRatio_pos Z hZ ell i (hL i hi P hP)) i.val i.property _
            ((Finset.mem_pi.mp hp) i.val i.property))).symm]
      apply Finset.sum_congr rfl
      intro q hq
      have hprod : (∏i∈I.attach,if q i.val i.property∈OAI.SevenEighths.InverseInitialOverlapIdealFourier.activeIndices id I L (∏i∈A,i.val)
          then a i.val (q i.val i.property) else 0)=
          if OAI.SevenEighths.InverseInitialCommonRatios.survivingProduct I q∣ ∏i∈A,i.val then
            ∏i∈I.attach,a i.val (q i.val i.property) else 0 := by
        calc
          _ = ∏i∈I.attach,if q i.val i.property∣ ∏i∈A,i.val then a i.val (q i.val i.property) else 0 := by
            apply Finset.prod_congr rfl
            intro i hi
            simp only [OAI.SevenEighths.InverseInitialOverlapIdealFourier.activeIndices_mem id I L _ i.property ((Finset.mem_pi.mp hq) i.val i.property),id_eq]
          _ = _ := by
            convert! OAI.SevenEighths.InverseInitialOverlapIdealFourier.tuple_gate_product id I a q (∏i∈A,i.val) (hcop q hq) using 1
      grind,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold childLogTest
  ring
