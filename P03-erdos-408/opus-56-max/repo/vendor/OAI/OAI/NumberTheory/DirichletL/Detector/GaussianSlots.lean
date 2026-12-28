module

public import OAI.NumberTheory.DirichletL.Detector.GaussianCoupled

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge CompletedGauss

namespace SevenEighths.ProbePhysical

section
variable {ι : Type*}

def gaussianSlotWindow (W : ι→ℝ→ℂ) : Option ι→ℝ→ℂ
  | none => fun y=>gaussianAnnulus (Real.exp y)
  | some i => fun y=>W i (Real.exp y)

def gaussianSlotSlope : Option ι→ℝ
  | none => 1
  | some _ => -1

def gaussianSlotPoint (x : ℝ) (q : ι→ℝ) : Option ι→ℝ
  | none => Real.log x
  | some i => Real.log (q i)

end

lemma logPhase_neg_argument (t y) : logPhase t (-y)=logPhase (-t) y := by
  unfold logPhase
  simp

lemma gaussianFixedWindow_Vstar_twist (t x) (hx : 0<x) :
    Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x=
      gaussianAnnulus x*logPhase t (Real.log x) := by
  have hs : (Real.sqrt x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  unfold Vstar CompletedHeight.normTwistedSource gaussianFixedWindow
  field_simp

theorem gaussian_selected_slot_family {ι } [Fintype ι]
    (W : ι→ℝ→ℂ) (M : ι→ℝ) (hM : ∀i,0≤M i)
    (hwindow : ∀i y,W i (Real.exp y)≠0→|y|≤M i) :
    ∃V : SchwartzMap ℝ ℂ,∃hV : HasCompactSupport (V:ℝ→ℂ),
      (∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : ι→ℝ,(∀i,0<q i)→
        gaussianAnnulus x*(∏i,W i (q i))*gaussianMellinProfile (R*x/ ∏i,q i)=
          ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
            (∏i,W i (q i)*logPhase (-t) (Real.log (q i)))*gaussianJointDensity V hV R t) ∧
      ∀A : ℝ,∀J : ℕ,∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→
        Integrable (fun t : ℝ=>(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖) ∧
        ∫t : ℝ,(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖ ≤C*R^(-A) := by
  let M' : Option ι→ℝ := fun o=>match o with
    | none => |Real.log (1/2)|+|Real.log 2|+1
    | some i => M i
  obtain ⟨V,hV,hsep,hbound⟩ := show ∃V : SchwartzMap ℝ ℂ,∃hV : HasCompactSupport (V:ℝ→ℂ), (∀R : ℝ,0<R→∀y : Option ι →ℝ, (∏i,(gaussianSlotWindow W) i (y i))*gaussianMellinProfile (R*Real.exp (∑i,gaussianSlotSlope i*y i))= ∫t : ℝ,(∏i,(gaussianSlotWindow W) i (y i)*logPhase t (gaussianSlotSlope i*y i))*gaussianJointDensity V hV R t) ∧ ∀A : ℝ,∀J : ℕ,∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→ Integrable (fun t : ℝ=>(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖) ∧ ∫t : ℝ,(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖ ≤C*R^(-A) by
      have hM : ∀i,0≤M' i := (by grind)
      have hwindow : ∀i y,(gaussianSlotWindow W) i y≠0→|y|≤M' i := (by
            intro o y
            cases o with
            | none => intro hy
                      have hl : Real.log (1/2)≤y := by simpa using Real.log_le_log (by norm_num : (0:ℝ)<1/2) (show 1/2 <Real.exp y by
                          by_contra h
                          exact hy (gaussianAnnulus_small _ (le_of_not_gt h))).le
                      have hh : y≤Real.log 2 := by simpa using Real.log_le_log (Real.exp_pos y) (show Real.exp y<2 by
                          by_contra h
                          exact hy (gaussianAnnulus_large _ (le_of_not_gt h))).le
                      grind
            | some i => exact hwindow i y)
      let T := ∑i,|gaussianSlotSlope i| *M' i
      have hT : 0≤T := Finset.sum_nonneg (fun i _=>mul_nonneg (abs_nonneg _) (hM i))
      obtain ⟨φ,hφc,hφs,hφone,hφsupp,_⟩ := FourierBridge.exists_complex_smooth_cutoff T hT
      let V : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφs
      have hV := hφc
      refine ⟨V,hV,?_,?_⟩
      · intro R hR y
        apply gaussian_coupled_separation (gaussianSlotWindow W) gaussianSlotSlope y V hV R hR
        exact FourierBridge.coupled_cutoff_active (gaussianSlotWindow W) φ gaussianSlotSlope y M' hwindow (by grind)
      · intro A J
        obtain ⟨C,hC,hbound⟩ := gaussianLogWindow_fourier_moment V hV (T+1) (by linarith) (by
            intro s hs
            exact abs_le.mpr (hφsupp (subset_tsupport φ hs))) A J
        refine ⟨C,hC,?_⟩
        intro R hR
        exact ⟨JointLogSeparation.weighted_schwartz_integrable (gaussianJointDensity V hV R) J,hbound R hR⟩
  refine ⟨V,hV,?_,hbound⟩
  intro R hR x hx q hq
  have hh := hsep R hR (gaussianSlotPoint x q)
  rw [show Real.exp (∑i : Option ι,gaussianSlotSlope i*gaussianSlotPoint x q i)=x/ ∏i,q i by
      simp only [Fintype.sum_option,gaussianSlotSlope,gaussianSlotPoint,one_mul,neg_one_mul]
      rw [Real.exp_add,Real.exp_sum,Real.exp_log hx]
      simp_rw [Real.exp_neg,Real.exp_log (hq _)]
      rw [Finset.prod_inv_distrib]
      rfl] at hh
  simp only [Fintype.prod_option,gaussianSlotWindow,gaussianSlotPoint,Real.exp_log hx] at hh
  simp_rw [Real.exp_log (hq _)] at hh
  rw [show R*(x/∏i,q i)=R*x/ ∏i,q i by ring] at hh
  rw [hh]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [gaussianFixedWindow_Vstar_twist t x hx]
  simp only [gaussianSlotSlope,one_mul,neg_one_mul,logPhase_neg_argument]
