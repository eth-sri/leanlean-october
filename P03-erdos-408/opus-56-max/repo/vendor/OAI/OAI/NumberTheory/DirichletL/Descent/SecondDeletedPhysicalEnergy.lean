module

public import OAI.NumberTheory.DirichletL.Descent.SecondDeletedAllIntegral
public import OAI.NumberTheory.DirichletL.Descent.SecondVaryingPhysical
public import OAI.NumberTheory.DirichletL.Descent.SecondBalancedSource

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic JointLogSeparation MeasureTheory SchwartzMap

open scoped Classical

noncomputable section

local instance inverseSecondDeletedPhysicalEnergyUnits : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

theorem actual_second_deleted_physical_energy
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (hc : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
    {Jo } (source)
    (hs : ActualSecondSourceConditions p source) :
    ∀ (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex)
        (slots₁ slots₂ : Finset σ) (lists₁ lists₂ : σ → Finset ι) (a₁ a₂ : σ → ι → ℂ)
        (deleted₁ deleted₂ : MarkedSecondSource ι Jo 0→Finset ι)
        (W₁ W₂ ω₁ ω₂ : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (G E V B X Y R L : ℝ)
        (U : Fin 6 → ℝ → ℂ) (density : Frequency × (Fin 6 → ℝ) → ℂ)
        (w : MarkedSecondSource ι Jo 0 → ℂ)
        (labels : Finset (Ideal Eis)) (K J : ℕ) (A : ℝ),
      (∀ x∈source,∀ i∈deleted₁ x,i∈x.cube.support∪x.firstCommon ∨ Ideal.span {p i} ∣x.quotient) →
      (∀ x∈source,∀ i∈deleted₂ x,i∈x.cube.support∪x.firstCommon ∨ Ideal.span {p i} ∣x.quotient) →
      0 < G → 0 < E → 0 < V → 0 < B → 0 < X → Integrable density →
      (∀ y : Fin 6 → ℝ, Real.exp (-6*L) *secondPoissonProfile (fun x => star (W₁ x)) W₂ Φ U
        (Y*B/(E*V^2*X^2)) y = ∫ t : Frequency × (Fin 6 → ℝ),density t*
          pureProfileMode secondLeftSlope secondRightSlope secondKernelSlope y t.1 t.2) →
      (∀ x ∈ source,x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) R) →
      (∀ x ∈ source,∀ N ∈ (pool\x.second.overlap).powerset,
        W₁ (primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap*
          primeProductNorm p N/(G*V*X)) ≠ 0 → ω₁ (primeProductNorm p N/X) = 1) →
      (∀ x ∈ source,∀ N ∈ (pool\x.second.overlap).powerset,
        W₂ (primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap*
          primeProductNorm p N/(G*V*X)) ≠ 0 → ω₂ (primeProductNorm p N/X) = 1) →
      (∀ j ∈ secondProfileIndices source pool (fun x => secondInheritedProfile p x Ψ m z),
        ω₁ (primeProductNorm p j.2.1/X) ≠ 0 → ω₂ (primeProductNorm p j.2.2/X) ≠ 0 → ∀ i,
        U i (secondRelativeLog (secondActualNorms p (secondInheritedProfile p j.1 Ψ m z) j.2.1 j.2.2)
          G E V B X i) = 1) →
      (∀ a,‖Ψ a‖ ≤ 1) → (∀ x∈source,‖w x‖ ≤ 1) →
      (∀ i∈slots₁,∀ q∈lists₁ i,‖a₁ i q‖ ≤ 1) →
      (∀ i∈slots₂,∀ q∈lists₂ i,‖a₂ i q‖ ≤ 1) →
      (∀ x∈source,(actualSecondChild p 1 1 x).2.1 ∈ labels) →
      Jo ≤ 2*K → slots₁.card ≤ K → slots₂.card ≤ K → 0 ≤ A →
      Integrable (fun t : Frequency × (Fin 6 → ℝ) =>
        tripleHeight J t.1*coordinateHeight J t.2*‖density t‖) →
      (∀ t : Frequency × (Fin 6 → ℝ),∀ J₁∈slots₁.powerset,∀ γ∈actualSecondTriples p 1 1 source,
        secondLabelEnergy K (labels.filter Squarefree) (nonzeroChildFrequencyBall 1 R)
          (secondModeLeft p hp hcop hg pool Ψ m z (slots₁\J₁) lists₁ a₁ ω₁ X t) γ ≤
          A*(tripleHeight J t.1*coordinateHeight J t.2)) →
      (∀ t : Frequency × (Fin 6 → ℝ),∀ J₂∈slots₂.powerset,∀ γ∈actualSecondTriples p 1 1 source,
        secondLabelEnergy K (labels.filter Squarefree) (nonzeroChildFrequencyBall 1 R)
          (secondModeRight p hp hcop hg pool Ψ m z (slots₂\J₂) lists₂ a₂ ω₂ X t) γ ≤
          A*(tripleHeight J t.1*coordinateHeight J t.2)) →
      ‖ Y *secondRayCoefficient z *
        (∑ x ∈ source, w x*actualSecondSignedWeight p hp hcop hg Ψ
            (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x *
          actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m z)
            slots₁ slots₂ (fun i=>lists₁ i\deleted₁ x) (fun i=>lists₂ i\deleted₂ x) a₁ a₂ W₁ W₂ Φ Y (G*V*X))‖ ≤
      Real.exp (6*L)*‖ Y *secondRayCoefficient z*((E*V*X : ℝ):ℂ)⁻¹‖ *
        ((36* 2 ^slots₁.card* 2 ^slots₂.card*A*
          ∑ γ∈actualSecondTriples p 1 1 source,tripleDivisorWeight K γ)*
          ∫ t : Frequency × (Fin 6 → ℝ),tripleHeight J t.1*coordinateHeight J t.2*‖density t‖) := by
  obtain ⟨sector,hsector⟩ := show ∃ sector : MarkedSecondSource ι Jo 0 → Eisˣ × Eisˣ, ∀ (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex) (slots₁ slots₂ : Finset σ) (lists₁ lists₂ : MarkedSecondSource ι Jo 0 → σ → Finset ι) (a₁ a₂ : σ → ι → ℂ) (W₁ W₂ ω₁ ω₂ : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (G E V B X Y R L : ℝ) (U : Fin 6 → ℝ → ℂ) (density : Frequency × (Fin 6 → ℝ) → ℂ) (w : MarkedSecondSource ι Jo 0 → ℂ), 0 < G → 0 < E → 0 < V → 0 < B → 0 < X → Integrable density → (∀ y : Fin 6 → ℝ,(Real.exp (-6*L):ℂ)*secondPoissonProfile (fun x => star (W₁ x)) W₂ Φ U (Y*B/(E*V^2*X^2)) y = ∫ t : Frequency × (Fin 6 → ℝ),density t* pureProfileMode secondLeftSlope secondRightSlope secondKernelSlope y t.1 t.2) → (∀ x ∈ source,x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) R) → (∀ x ∈ source,∀ N ∈ (pool\x.second.overlap).powerset, W₁ (primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap* primeProductNorm p N/(G*V*X)) ≠ 0 → ω₁ (primeProductNorm p N/X) = 1) → (∀ x ∈ source,∀ N ∈ (pool\x.second.overlap).powerset, W₂ (primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap* primeProductNorm p N/(G*V*X)) ≠ 0 → ω₂ (primeProductNorm p N/X) = 1) → (∀ j ∈ secondProfileIndices source pool (fun x => secondInheritedProfile p x Ψ m z), ω₁ (primeProductNorm p j.2.1/X) ≠ 0 → ω₂ (primeProductNorm p j.2.2/X) ≠ 0 → ∀ i, U i (secondRelativeLog (secondActualNorms p (secondInheritedProfile p j.1 Ψ m z) j.2.1 j.2.2) G E V B X i) = 1) → (Real.exp (-6*L):ℂ) * ((Y : ℂ)*secondRayCoefficient z * ∑ x ∈ source, w x*actualSecondSignedWeight p hp hcop hg Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x * actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m z) slots₁ slots₂ (lists₁ x) (lists₂ x) a₁ a₂ W₁ W₂ Φ Y (G*V*X)) = (Y : ℂ)*secondRayCoefficient z*((E*V*X : ℝ):ℂ)⁻¹ * ∫ t : Frequency × (Fin 6 → ℝ),density t * ∑ uv : Eisˣ × Eisˣ,∑ x ∈ secondSourceSector source sector uv, w x*actualSecondSignedWeight p hp hcop hg Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x * ∑ J₁ ∈ slots₁.powerset,∑ J₂ ∈ slots₂.powerset, secondModeBranch p hp hcop hg x uv.1 uv.2 pool Ψ m z slots₁ slots₂ J₁ J₂ (lists₁ x) (lists₂ x) a₁ a₂ ω₁ ω₂ G E V B X t by
      obtain ⟨sector,hsector⟩ := show ∃ sector : MarkedSecondSource ι Jo 0 → Eisˣ × Eisˣ, ∀ (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex) (slots₁ slots₂ : Finset σ) (lists₁ lists₂ : MarkedSecondSource ι Jo 0 → σ → Finset ι) (a₁ a₂ : σ → ι → ℂ) (ω₁ ω₂ : ℝ → ℂ) (G E V B X : ℝ) (t : Frequency × (Fin 6 → ℝ)) (w : MarkedSecondSource ι Jo 0 → ℂ), ∑ x ∈ source,w x * secondSeparatedPair p hp hcop hg pool (secondInheritedProfile p x Ψ m z) slots₁ slots₂ (lists₁ x) (lists₂ x) a₁ a₂ ω₁ ω₂ G E V B X t = ∑ uv : Eisˣ × Eisˣ, ∑ x ∈ secondSourceSector source sector uv, w x * ∑ J₁ ∈ slots₁.powerset,∑ J₂ ∈ slots₂.powerset, secondModeBranch p hp hcop hg x uv.1 uv.2 pool Ψ m z slots₁ slots₂ J₁ J₂ (lists₁ x) (lists₂ x) a₁ a₂ ω₁ ω₂ G E V B X t by
          obtain ⟨sector,hsector⟩ := show ∃ sector : MarkedSecondSource ι Jo 0 → Eisˣ × Eisˣ, ∀ x ∈ source, SecondPairCanonicalAt (σ:=σ) p hp hcop hg x (sector x).1 (sector x).2 by
              have he (x : {x // x ∈ source}) :=
                actual_second_separated_pair_canonical p hp hcop hg hpr (σ:=σ) x.val
                  (hs.common_disjoint x.val x.property) (hs.first_divisor x.val x.property)
                  (hs.second_divisor x.val x.property)
              choose u v hu using he
              let sector := fun x => if hx : x ∈ source then (u ⟨x,hx⟩,v ⟨x,hx⟩) else (1,1)
              refine ⟨sector,?_⟩
              intro x hx
              simpa only [sector,dite_eq_left hx,SecondPairCanonicalAt] using hu ⟨x,hx⟩
          refine ⟨sector,?_⟩
          intro pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂ ω₁ ω₂ G E V B X t w
          rw [fun H => (Finset.sum_fiberwise source sector H).symm]
          apply Finset.sum_congr rfl
          intro uv huv
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨hx,hxs⟩ := Finset.mem_filter.mp hx
          congr 1
          have hh := hsector x hx
          rw [hxs] at hh
          have he := hh pool Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z ∅ ∅
            (Finset.empty_subset _) (Finset.empty_subset _) slots₁ slots₂ (lists₁ x) (lists₂ x) a₁ a₂ ω₁ ω₂ G E V B X t
          simpa only [secondInheritedProfile,secondModeBranch,secondModeOuter,secondModeLeft,secondModeRight,
            secondCanonicalPolynomial,actualSecondInheritedPuncture,actualSecondChild_neg_frequency,
            Finset.empty_union,Finset.mul_sum,mul_assoc,show (actualSecondChild p uv.1 uv.2 x).1.quotient = x.quotient from rfl] using he
      refine ⟨sector,?_⟩
      intro pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂ W₁ W₂ ω₁ ω₂ Φ G E V B X Y R L
        U density w hG hE hV hB hX hDensity hsep hrows hω₁ hω₂ hcut
      have hn : ∀ x ∈ source,(secondInheritedProfile p x Ψ m z).divisor ≠ 0 ∧
          (secondInheritedProfile p x Ψ m z).frequency ≠ 0 := by
        intro x hx
        refine ⟨primeSubsetGenerator_ne_zero _ _,?_⟩
        have hh := (mem_nonzeroChildFrequencyBall _ (actualSecondMultiplier_ne_zero p x) R _).mp (hrows x hx)
        intro he
        change x.second.frequency = 0 at he
        simp only [he,mul_zero,map_zero,norm_zero,zero_pow (by omega : 2 ≠ 0),lt_self_iff_false] at hh
        exact hh.1
      have he := actual_second_varying_balanced_source p hp hcop hg source pool
        (fun x : MarkedSecondSource ι Jo 0 => secondInheritedProfile p x Ψ m z)
        (fun x : MarkedSecondSource ι Jo 0 => w x*actualSecondSignedWeight p hp hcop hg Ψ
          (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x)
        slots₁ slots₂ lists₁ lists₂ a₁ a₂ W₁ W₂ ω₁ ω₂ Φ U G E V B X Y L
        hG hE hV hB hX density hDensity hsep hn hω₁ hω₂ hcut
      calc
        _ = (Y:ℂ)*secondRayCoefficient z * ((Real.exp (-6*L):ℂ)*
            ∑ x ∈ source, w x*actualSecondSignedWeight p hp hcop hg Ψ
                (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x *
              actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m z)
                slots₁ slots₂ (lists₁ x) (lists₂ x) a₁ a₂ W₁ W₂ Φ Y (G*V*X)) := by ring
        _ = _ := by
          rw [he]
          rw [←mul_assoc]
          apply congrArg (fun a : ℂ => (Y:ℂ)*secondRayCoefficient z*((E*V*X:ℝ):ℂ)⁻¹ *a)
          apply integral_congr_ae
          filter_upwards with t
          apply congrArg (fun a => density t*a)
          exact hsector pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂ ω₁ ω₂ G E V B X t _
  intro pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂ deleted₁ deleted₂ W₁ W₂ ω₁ ω₂ Φ G E V B X Y R L
    U density w labels K J A hd₁ hd₂ hG hE hV hB hX hDensity hsep hrows hω₁ hω₂ hcut
    hΨ hw ha₁ ha₂ hlabels ho hslots₁ hslots₂ hA hWeighted hleft hright
  have he := hsector pool Ψ m z slots₁ slots₂ (fun x i=>lists₁ i\deleted₁ x) (fun x i=>lists₂ i\deleted₂ x) a₁ a₂ W₁ W₂ ω₁ ω₂ Φ G E V B X Y R L
    U density w hG hE hV hB hX hDensity hsep hrows hω₁ hω₂ hcut
  have hb := show ‖∫ t : Frequency × (Fin 6 → ℝ),density t*secondDeletedFullModeSum p hp hcop hg source sector pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂ deleted₁ deleted₂ ω₁ ω₂ G E V B X w t‖ ≤ (36*(2:ℝ)^slots₁.card*(2:ℝ)^slots₂.card*A* ∑ γ∈actualSecondTriples p 1 1 source,tripleDivisorWeight K γ)* ∫ t : Frequency × (Fin 6 → ℝ),tripleHeight J t.1*coordinateHeight J t.2*‖density t‖ by
      let C := 36*2^slots₁.card*2^slots₂.card*A*
        ∑ γ∈actualSecondTriples p 1 1 source,tripleDivisorWeight K γ
      have hb (t : Frequency × (Fin 6 → ℝ)) :
          ‖secondDeletedFullModeSum p hp hcop hg source sector pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂ deleted₁ deleted₂
            ω₁ ω₂ G E V B X w t‖ ≤ C*(tripleHeight J t.1*coordinateHeight J t.2) := by
        linarith [actual_second_deleted_all_modes_bound p hp hcop hg hpr hinj hc source hs sector pool Ψ hΨ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂ deleted₁ deleted₂ hd₁ hd₂ ha₁ ha₂ ω₁ ω₂ G E V B X R t labels hlabels hrows K ho hslots₁ hslots₂ w hw (A*(tripleHeight J t.1*coordinateHeight J t.2)) (by unfold tripleHeight coordinateHeight; positivity) (hleft t) (hright t)]
      calc
        _ ≤ _ := by
          apply norm_integral_le_of_norm_le (hWeighted.const_mul C)
          filter_upwards with t
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)).trans_eq (by ring)
        _ = _ := integral_const_mul _ _
  rw [show ∫ t : Frequency × (Fin 6 → ℝ),density t * ∑ uv : Eisˣ × Eisˣ,∑ x∈secondSourceSector source sector uv, w x*actualSecondSignedWeight p hp hcop hg Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x * ∑ J₁∈slots₁.powerset,∑ J₂∈slots₂.powerset, secondModeBranch p hp hcop hg x uv.1 uv.2 pool Ψ m z slots₁ slots₂ J₁ J₂ (fun i=>lists₁ i\deleted₁ x) (fun i=>lists₂ i\deleted₂ x) a₁ a₂ ω₁ ω₂ G E V B X t = ∫ t : Frequency × (Fin 6 → ℝ),density t*secondDeletedFullModeSum p hp hcop hg source sector pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂ deleted₁ deleted₂ ω₁ ω₂ G E V B X w t by
      apply integral_congr_ae
      filter_upwards with t
      rw [secondDeletedFullModeSum_physical]] at he
  have hn := congrArg norm he
  conv_lhs at hn => rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  conv_rhs at hn => rw [norm_mul]
  have hn' := congrArg (fun a => Real.exp (6*L)*a) hn
  rw [←mul_assoc,show Real.exp (6*L)*Real.exp (-6*L) = 1 by
      rw [←Real.exp_add]
      ring_nf
      exact Real.exp_zero,one_mul, ←mul_assoc] at hn'
  rw [hn']
  gcongr
