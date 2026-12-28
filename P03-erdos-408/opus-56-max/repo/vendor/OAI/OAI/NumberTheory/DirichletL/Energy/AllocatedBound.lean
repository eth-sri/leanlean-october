module

public import OAI.NumberTheory.DirichletL.Energy.AllocatedChildren

public section

namespace OAI.SevenEighths.CenteredMomentEnergyAllocatedChildren

open HeckeFamily CenteredMomentAllocatedNaturalSource CenteredMomentAllocatedNaturalRadial CenteredMomentCommonRadialData CenteredMomentCommonHeightEnvelope CenteredMomentCommonAllocationSum CenteredMomentDivisorAllocation CenteredMomentDivisorRaw CenteredMomentNaturalRowSource CenteredMomentRadialEligibleEnergy

variable {α:Type*}[Fintype α][DecidableEq α]

theorem actual_common_from_energy (b M:α→ℝ)(hM:∀i,0≤M i)(ε:ℝ)(hε:0<ε):
    ∃C₀:ℝ,0<C₀ ∧ ∀s:Input α,(∀i,s.hi i≤b i)→(∀i,s.M i≤M i)→
    ∀(τ:Character)(v:ℝ)(C R:Ideal O),R≠0→∀B:actualAllocations s.pools C,
    ∀(L:Ideal O)(a:Allocation L (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2))),
    ∀V₁ V₂:Plain,V₁.W=s.W₁→V₂.W=s.W₂→∀r:Radial,(∀z,r.keep z→z≠0)→
    ∀E₁ E₂:ℝ,0≤E₁→0≤E₂→
    (∀left:Bool,∀D₁∈(CompletedGauss.primeSupport (R*C)).powerset,
      ∀D₂∈(CompletedGauss.primeSupport (R*C)).powerset,∀J∈(liveIndices L a).powerset,
      commonAllocatedEnergy s τ v C R B L a V₁ V₂ r left D₁ D₂ J≤ if left then E₁ else E₂)→
    childEnergy (commonData (withHeight s τ v) C R B) r L a≤
      C₀* Ideal.absNorm (R*C).radical ^ε*(E₁+E₂) :=by
  obtain ⟨C₀,hC₀,hbound⟩:=show ∃C₀ : ℝ,0<C₀ ∧ CommonBound b M C₀ ε by
      obtain ⟨C₀,hC₀,hbound⟩:=show ∃C : ℝ,0<C ∧ ∀T : Finset α,∀F : Finset T, Shared F (fun i=>b i) (fun i=>M i) C ε by
          have he (T : Finset α) (F : Finset T) : ∃C : ℝ,0<C ∧ Shared F (fun i=>b i) (fun i=>M i) C ε :=
            OAI.SevenEighths.CenteredMomentCommonMaskRadialEnergy.actual_radial_shared_energy F (fun i=>b i) (fun i=>M i) (fun i _=>hM i) ε hε
          choose C hC hb using he
          let B : ℝ:=1+∑T : Finset α,∑F : Finset T,C T F
          have hp (T : Finset α) : 0≤∑F : Finset T,C T F:=Finset.sum_nonneg (fun F _=>(hC T F).le)
          refine ⟨B,by have hh : 0≤∑T : Finset α,∑F : Finset T,C T F:=Finset.sum_nonneg (fun T _=>hp T);positivity,?_⟩
          intro T F R hR χ W₁ W₂ X₁ X₂ a₁ b₁ a₂ b₂ pool β P keep Φ K E
            hX₁ hX₂ hb₁ hb₂ hs₁ hs₂ hprime hP hβ hs hK hΦ hE hchild
          exact (hb T F R hR χ W₁ W₂ X₁ X₂ a₁ b₁ a₂ b₂ pool β P keep Φ K E
            hX₁ hX₂ hb₁ hb₂ hs₁ hs₂ hprime hP hβ hs hK hΦ hE hchild).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
                linarith [Finset.single_le_sum (fun G _=>(hC T G).le) (Finset.mem_univ F), Finset.single_le_sum (fun T _=>hp T) (Finset.mem_univ T)])
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hE)
      refine ⟨C₀,hC₀,?_⟩
      intro s hhi hMs τ v C R hR B L a V₁ V₂ hV₁ hV₂ r hkeep E₁ E₂ hE₁ hE₂ hleft hright
      let d:=commonData (withHeight s τ v) C R B
      have hRC : R*C≠0:=mul_ne_zero hR (by
          rw [←(Finset.mem_filter.mp B.property).2]
          exact Finset.prod_ne_zero_iff.mpr (fun i _=>alloc_ne s C B i))
      have hb:=hbound (CenteredMomentCommonProfile.liveIndices B.val) (liveIndices L a)
      have hc:= (commonSlots s C B).controls
      have hβ : ∀i,∀I∈d.slots i,‖d.coefficient i I‖≤M i := by
        intro i I _
        exact (hc.1 i I).trans (hMs i)
      have hs : ∀i,∀I∈d.slots i,d.coefficient i I≠0 → (I.absNorm:ℝ)≤b i*d.P i := by
        intro i I _ hn
        exact (hc.2 i I hn).trans (mul_le_mul_of_nonneg_right (hhi i) (s.P_pos i).le)
      rw [child_energy_eq_radial]
      have hh:=add_le_add (allocated_radial_bound (fun i : CenteredMomentCommonProfile.liveIndices B.val=>b i)
            (fun i=>M i) C₀ ε L a hb τ (R*C) hRC V₁ V₂ d.slots d.coefficient d.P
            d.prime d.P_pos hβ hs v d.X₁ d.X₂ d.X₁_pos d.X₂_pos r hkeep E₁ hE₁ hleft) (allocated_radial_bound (fun i : CenteredMomentCommonProfile.liveIndices B.val=>b i)
            (fun i=>M i) C₀ ε L a hb τ (R*C) hRC V₁ V₂ d.slots d.coefficient d.P
            d.prime d.P_pos hβ hs v d.Y₁ d.Y₂ d.Y₁_pos d.Y₂_pos r hkeep E₂ hE₂ hright)
      rw [←mul_add] at hh
      simpa only [d,commonData,withHeight,hV₁,hV₂] using hh
  refine ⟨C₀,hC₀,?_⟩
  intro s hhi hMs τ v C R hR B L a V₁ V₂ hV₁ hV₂ r hz E₁ E₂ hE₁ hE₂ he
  apply hbound s hhi hMs τ v C R hR B L a V₁ V₂ hV₁ hV₂ r hz E₁ E₂ hE₁ hE₂
  · intro D₁ hD₁ D₂ hD₂ J hJ
    rw [commonChild_energy s τ v C R B L a V₁ V₂ r hz true D₁ D₂ J
      (fun I hi=>(support_prime (R*C) I ((Finset.mem_powerset.mp hD₁) hi)).ne_zero)
      (fun I hi=>(support_prime (R*C) I ((Finset.mem_powerset.mp hD₂) hi)).ne_zero)]
    grind
  · intro D₁ hD₁ D₂ hD₂ J hJ
    rw [commonChild_energy s τ v C R B L a V₁ V₂ r hz false D₁ D₂ J
      (fun I hi=>(support_prime (R*C) I ((Finset.mem_powerset.mp hD₁) hi)).ne_zero)
      (fun I hi=>(support_prime (R*C) I ((Finset.mem_powerset.mp hD₂) hi)).ne_zero)]
    grind
