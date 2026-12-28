module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryProfiles
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicProfiles

public section

namespace OAI

open Set

open scoped SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentDetectorDictionary

open HeckeDetectorDyadicProfiles

theorem compact_family_frequencyTwist
    (F) (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (L) (hL : 0≤L) (hs : ∀p,Function.support (F p)⊆Icc (-L) L)
    (J) (hJ : IsCompact J)
    (G : ℝ×ℝ →𝓢(ℝ,ℂ)) (hG : ∀p x,G p x=F p x) (S : Finset (ℕ×ℕ)) :
    ∃n : ℕ,∃C : ℝ,0<C ∧ ∀p∈J,∀t : ℝ,
      S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (JointLogSeparation.frequencyTwist (G p) t)≤C*(1+‖t‖)^n := by
  let S' := S.biUnion (fun z=> (Finset.range (z.2+1)).image (fun i=>(z.1,i)))
  obtain ⟨B,hB,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀p∈J,S'.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G p)≤C by
      choose C hC hb using fun z : ℕ×ℕ=>show ∃C : ℝ,0<C ∧ ∀p∈J,SchwartzMap.seminorm ℝ z.1 z.2 (G p)≤C by
          obtain ⟨M,hM⟩ := (hJ.prod isCompact_Icc).bddAbove_image ((section_iteratedDeriv_smooth F hF z.2).continuous.norm).continuousOn
          refine ⟨1+L^z.1*(|M|+1),by positivity,?_⟩
          intro p hp
          apply SchwartzMap.seminorm_le_bound' ℝ z.1 z.2 _ (by positivity)
          intro x
          rw [show (G p : ℝ→ℂ)=F p by grind]
          by_cases hx : x∈Icc (-L) L
          · have hnorm : ‖iteratedDeriv z.2 (F p) x‖≤|M|+1 := by
              have hb := hM (Set.mem_image_of_mem _ (show (p,x)∈J×ˢIcc (-L) L from ⟨hp,hx⟩))
              grind
            exact (mul_le_mul (show ‖x‖^z.1≤L^z.1 by
                apply pow_le_pow_left₀ (norm_nonneg _)
                simpa only [Real.norm_eq_abs,abs_le,Set.mem_Icc] using hx) hnorm (norm_nonneg _) (pow_nonneg hL z.1)).trans (by linarith)
          · rw [show iteratedDeriv z.2 (F p) x=0 by
                by_contra hn
                exact hx ((closure_minimal (hs p) isClosed_Icc) ((CubicReflectionKernel.tsupport_iteratedDeriv_subset (F p) z.2) ((subset_tsupport (iteratedDeriv z.2 (F p))) hn))),norm_zero,mul_zero]
            positivity
      have hsum : 0≤∑z∈S',C z := Finset.sum_nonneg (fun z _=>(hC z).le)
      refine ⟨1+∑z∈S',C z,by linarith,?_⟩
      intro p hp
      apply Seminorm.finset_sup_apply_le (by linarith)
      intro z hz
      apply (hb z p hp).trans
      have hh := Finset.single_le_sum (fun z _=>(hC z).le) hz
      linarith
  let c : ℕ×ℕ→ℝ := fun z=>2^z.2*(1+2*Real.pi)^z.2*((z.2+1)*B)
  have hc (z : ℕ×ℕ) : 0≤c z := by positivity
  have hsum : 0≤∑z∈S,c z := by positivity
  refine ⟨S.sup Prod.snd,1+∑z∈S,c z,by linarith,?_⟩
  intro p hp t
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro z hz
  have hd : JointLogSeparation.derivativeSeminormSum (G p) z.1 z.2≤(z.2+1)*B := by
    unfold JointLogSeparation.derivativeSeminormSum
    calc
      _≤_ := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Seminorm.le_finset_sup_apply (show (z.1,i)∈S' by grind)).trans (hbound p hp)
      _=_ := by simp
  exact (show SchwartzMap.seminorm ℝ z.1 z.2 (JointLogSeparation.frequencyTwist (G p) t)≤c z*(1+‖t‖)^z.2 by
      apply (JointLogSeparation.frequencyTwist_seminorm_polynomial (G p) t z.1 z.2).trans
      dsimp only [c]
      gcongr).trans (mul_le_mul (by
      linarith [Finset.single_le_sum (fun z _=>hc z) hz])
    (pow_le_pow_right₀ (by simp) (Finset.le_sup hz)) (by positivity) (by linarith))
