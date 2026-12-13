module

public import OAI.NumberTheory.DirichletL.Moments.FirstReferenceEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstAnnularAdmission
open scoped Classical
open Filter ActualEisensteinCubic ConcretePrimeRowBridge CenteredMomentCommonRadialData
open CenteredMomentOriginalCommonHarmonic CenteredMomentFirstReferenceSource
open CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentFirstNonexceptionalWeightSum
open CenteredMomentFirstNonexceptionalLocalWeightSum CenteredMomentFirstPhysicalDyadicCount
open CenteredMomentFirstScale CenteredMomentCanonicalFirst CenteredMomentSectorLocalization
open CenteredMomentExceptionalAmplitudePair
universe u
variable {ι:Type*}[Fintype ι][DecidableEq ι]

section
variable (s:Input ι) (R seed:EisIdeal)

section
variable (K Z ξ:ℝ) (p:Labels s R seed) (E:Finset <| CommonIndex p.val.1 p.val.2)
  (n:SourceBlocks s R seed K Z ξ p E)

omit [DecidableEq ι] in
lemma source_dyad_retained :
    Retained (localRadius s R seed K Z ξ p E) <| n 1:=by
  exact mem_retainedIndices _ _ |>.mp (n 1).property |>.1

omit [DecidableEq ι] in
lemma source_dyad_gt_one :1<dyadicScale (n 1):=by
  obtain ⟨q,hq,hweight⟩:=((mem_retainedIndices _ _).mp (n 1).property).2
  exact hq.trans_lt ((dyadicWeight_support <| n 1) hweight).2

end

variable (K:ℝ) (hK:0<K) (p:Labels s R seed) (E:Finset <| CommonIndex p.val.1 p.val.2)

include hK in
omit [DecidableEq ι] in
lemma source_nominal_positive :
    0<firstNominalScale p.val.1 p.val.2 (∏P∈E,P.val) K (volume s.toData):=by
  have he:=Ideal.span_singleton_eq_bot.not.mpr
    <| primeSubsetGenerator_ne_zero (fun P:CommonIndex p.val.1 p.val.2=>P.val) E
  exact firstNominalScale_pos _ _ _ (by
    simpa only [primeSubsetGenerator,span_idealGenerator,Ideal.zero_eq_bot] using he) K _ hK <| volume_pos s.toData

omit [DecidableEq ι] in
lemma source_nominal_span :
    firstNominalScale p.val.1 p.val.2 (∏P∈E,P.val) K (volume s.toData)=
      firstNominalScale p.val.1 p.val.2
        ⟮primeSubsetGenerator (fun P:CommonIndex p.val.1 p.val.2=>P.val) E⟯
        K (volume s.toData):=by rw [primeSubsetGenerator,span_idealGenerator]

end

def amplifierCap (A D ξcap:ℝ):ℝ:=3*max A D+ξcap/2+1

omit [DecidableEq ι] in
theorem source_amplifier_packet (A D ξcap Z:ℝ)(hZ:32≤Z)
    (s:Input ι)(R seed:EisIdeal)(K ξ:ℝ)(hK:0<K)(hξ:ξ≤ξcap)
    (hV:volume s.toData≤Z^A)(hKi:K⁻¹≤Z^D)
    (p:Labels s R seed)(E:Finset <| CommonIndex p.val.1 p.val.2)
    (n:SourceBlocks s R seed K Z ξ p E):
    let Tsec:=firstNominalScale p.val.1 p.val.2 (∏P∈E,P.val) K <| volume s.toData;
    0<Tsec ∧ 0<dyadicScale (n 1) ∧
      dyadicScale (n 1)≤4*frequencyRadius Tsec Z ξ ∧
      8*dyadicScale (n 1)≤Z^amplifierCap A D ξcap ∧
      Tsec≤1*firstNominalScale p.val.1 p.val.2
        ⟮primeSubsetGenerator (fun P:CommonIndex p.val.1 p.val.2=>P.val) E⟯
        K (volume s.toData):=by
  have hz:1≤Z:=by linarith
  have hzpos:0<Z:=by linarith
  have hfreq:=retained_scale_le _ (n 1) <| source_dyad_retained s R seed K Z ξ p E n
  have hV':volume s.toData≤Z^max A D:=hV.trans
    <| Real.rpow_le_rpow_of_exponent_le hz <| le_max_left _ _
  have hrad:=local_frequency_radius_cap p.val.1 p.val.2 E K (volume s.toData) Z
    (max A D) ξ hK (volume_pos s.toData).le hz hV' <| hKi.trans
      <| Real.rpow_le_rpow_of_exponent_le hz <| le_max_right _ _
  have hrad':localRadius s R seed K Z ξ p E≤Z^(3*max A D+ξcap/2):=by
    apply hrad.trans
    exact Real.rpow_le_rpow_of_exponent_le hz <| by linarith
  refine ⟨source_nominal_positive s R seed K hK p E,dyadicScale_pos _,hfreq,?_,?_⟩
  · exact le_trans (by linarith) <| le_of_le_of_eq (mul_le_mul_of_nonneg_right hZ <| Real.rpow_nonneg hzpos.le _) <| by
        unfold amplifierCap
        rw [Real.rpow_add_one hzpos.ne']
        ring
  · rw [one_mul]
    exact source_nominal_span s R seed K p E |>.le

theorem fixed_endpoint_radius (N:ℕ)(upper b₁ b₂ A Z:ℝ)
    (hu:1≤upper)(hb₁:0≤b₁)(hb₂:0≤b₂)(hZ:32≤Z)
    (hfixed:upper^N*b₁*b₂≤Z)
    (s:Input ι)(hN:Fintype.card ι≤N)
    (hhi:∀i,|s.hi i|≤upper)(hs₁:|s.b₁|≤b₁)(hs₂:|s.b₂|≤b₂)
    (hV:volume s.toData≤Z^A):sourceRadius s≤Z^(A+1):=by
  apply input_radius_cap (fun _:ι=>upper) b₁ b₂ A Z s hhi hs₁ hs₂ (by linarith) _ hV
  have hpow :=pow_le_pow_right₀ hu hN
  simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hb₁) hb₂ |>.trans hfixed

theorem eventually_source_admission (N:ℕ)(upper b₁ b₂ A D ξcap:ℝ)
    (hu:1≤upper)(hb₁:0≤b₁)(hb₂:0≤b₂):
    ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(α:Type u)[Fintype α][DecidableEq α],∀s:Input α,Fintype.card α≤N →
      (∀i,|s.hi i|≤upper) → |s.b₁|≤b₁ → |s.b₂|≤b₂ →
      ∀(R seed:EisIdeal)(K ξ:ℝ),0<K → ξ≤ξcap →
      volume s.toData≤Z^A → K⁻¹≤Z^D →
      sourceRadius s≤Z^(A+1) ∧
      ∀(p:Labels s R seed)(E:Finset <| CommonIndex p.val.1 p.val.2)
        (n:SourceBlocks s R seed K Z ξ p E),
      let Tsec:=firstNominalScale p.val.1 p.val.2 (∏P∈E,P.val) K <| volume s.toData;
      0<Tsec ∧ 1<dyadicScale (n 1) ∧
        dyadicScale (n 1)≤4*frequencyRadius Tsec Z ξ ∧
        8*dyadicScale (n 1)≤Z^amplifierCap A D ξcap ∧
        Tsec≤1*firstNominalScale p.val.1 p.val.2
          ⟮primeSubsetGenerator (fun P:CommonIndex p.val.1 p.val.2=>P.val) E⟯
          K (volume s.toData):=by
  filter_upwards [eventually_ge_atTop (32:ℝ),eventually_ge_atTop (upper^N*b₁*b₂)] with Z hZ hf
  refine ⟨by linarith,?_⟩
  intro α _ _ s hN hhi hs₁ hs₂ R seed K ξ hK hξ hV hKi
  refine ⟨fixed_endpoint_radius N upper b₁ b₂ A Z hu hb₁ hb₂ hZ hf s hN hhi hs₁ hs₂ hV,?_⟩
  intro p E n
  have hh:=source_amplifier_packet A D ξcap Z hZ s R seed K ξ hK hξ hV hKi p E n
  exact ⟨hh.1,source_dyad_gt_one s R seed K Z ξ p E n,hh.2.2⟩

end OAI.SevenEighths.CenteredMomentEnergyFirstAnnularAdmission
