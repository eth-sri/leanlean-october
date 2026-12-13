module

public import OAI.NumberTheory.DirichletL.Moments.SourceInputTailUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceInputFirstTailUniform
open scoped Classical ContDiff
open CenteredMomentSectorLocalization CenteredMomentNaturalRadialCutoff
open CenteredMomentSourceInputTailUniform
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma choose_first_tail_order (B ξ saving:ℝ)(hB:0≤B)(hξ:0<ξ):
    ∃Adec:ℕ,∀(HN Z V Tsec:ℝ),1≤Z→0<V→V≤Z^B→0<Tsec→Tsec≤Z^B→
      V^2*((min 1 <| kernelReference Tsec HN)^2)⁻¹*((1+Z^(ξ/4))^Adec)⁻¹≤
        (1+Real.exp (2*HN))^2*Z^(-saving):=by
  obtain ⟨Adec,hAdec⟩:=exists_nat_ge <| (4*B+saving)/(ξ/4)
  have horder:4*B-(ξ/4)*(Adec:ℝ)≤-saving:=by
    have hh:4*B+saving≤(Adec:ℝ)*(ξ/4):=(div_le_iff₀ (by linarith:0<ξ/4)).mp hAdec
    linarith
  refine ⟨Adec,?_⟩
  intro HN Z V Tsec hZ hV hVcap hT hTcap
  have hz :=zero_lt_one.trans_le hZ
  have hk:=kernel_inverse_cap HN Z B Tsec hZ hB hT hTcap
  have hd:=reciprocal_cutoff_bound Z (ξ/4) Adec hz
  calc
    _≤(Z^B)^2*((1+Real.exp (2*HN))^2*(Z^B)^2)*Z^(-(ξ/4)*(Adec:ℝ)):=by
      gcongr
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [←Real.rpow_mul_natCast hz.le]
      norm_num only [Nat.cast_ofNat]
      rw [show Z^(B*(2:ℝ))*((1+Real.exp (2*HN))^2*Z^(B*(2:ℝ)))*Z^(-(ξ/4)*(Adec:ℝ))=
        (1+Real.exp (2*HN))^2*(Z^(B*2)*Z^(B*2)*Z^(-(ξ/4)*(Adec:ℝ))) by ring,
        ←Real.rpow_add hz,←Real.rpow_add hz]
      congr 2
      ring) <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ horder) <| sq_nonneg _

end OAI.SevenEighths.CenteredMomentSourceInputFirstTailUniform

namespace OAI.SevenEighths.CenteredMomentSourceInputFirstSectorTail
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic
open CenteredMomentSourceMass CenteredMomentSectorLocalization
open CenteredMomentExceptionalAmplitudePair CenteredMomentSourceInputTailUniform
open CenteredMomentSourceInputFirstTailUniform
variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

omit [DecidableEq ι] in
theorem local_input_tail_arbitrary_saving (hi:ι→ℝ)(wlo whi B ξ saving:ℝ)
    (hhi:∀i,0≤hi i)(hwlo:0<wlo)(hwhi:0≤whi)(hB:0≤B)(hξ:0<ξ):
    ∃SΦ:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(W₁ W₂:𝒮ℂ),s.W₁=W₁→s.W₂=W₂→
      Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→
      Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→
      (∀i,s.hi i≤hi i)→∀(m A:HeckeO)(R seed:HeckeIdeal)(Φ:𝒮ℂ)(K Tsec:ℝ),
      0<K→volume s.toData≤Z^B→Tsec≤Z^B→(volume s.toData)^2/K≤Tsec→
      ‖CenteredMomentFirstSectorLocalization.discardedEnergy s.η m A s.t (finiteColumns <| Fintype.piFinset s.pools)
        (coefficient s R seed) Φ K (volume s.toData) Z ξ‖/volume s.toData≤
      C*(plainControl s W₁ W₂)^2*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving):=by
  obtain ⟨Adec,hdecay⟩:=choose_first_tail_order B ξ saving hB hξ
  obtain ⟨SΦ,Ctail,hCtail,htail⟩:=local_discarded_energy_bound Adec 1 zero_lt_one
  let Cmass:=1+2*128^(Fintype.card ι+2)*(∏i,hi i)*whi^2
  have hprodhi:0≤∏i,hi i:=Finset.prod_nonneg fun i _=>hhi i
  have hCmass:0<Cmass:=by dsimp [Cmass];positivity
  let HN:=Real.log <| max 1 <| (∏i,hi i)*whi^2
  have hexp:(∏i,hi i)*whi^2≤Real.exp HN:=by
    dsimp [HN]
    rw [Real.exp_log <| zero_lt_one.trans_le <| le_max_left _ _]
    exact le_max_right _ _
  let C:=Cmass^2*Ctail*(Real.exp HN)*(1+Real.exp (2*HN))^2
  refine ⟨SΦ,C,by positivity,?_⟩
  filter_upwards [eventually_tail_threshold HN ξ hξ] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K Tsec hK hVcap hTcap hnom
  let V:=volume s.toData
  have hV :=volume_pos s
  have hT :=(div_pos (sq_pos_of_pos hV) hK).trans_le hnom
  have hmass:=input_mass hi whi hhi hwhi s W₁ W₂ wlo hwlo he₁ he₂ hs₁ hs₂ hshi R seed
  have hm:(∑I∈finiteColumns <| Fintype.piFinset s.pools,‖coefficient s R seed I‖)≤
      Cmass*plainControl s W₁ W₂*V:=by
    apply hmass.trans
    apply mul_le_mul_of_nonneg_right _ hV.le
    apply mul_le_mul_of_nonneg_right _ <| plainControl_nonneg s W₁ W₂
    dsimp [Cmass]
    linarith
  have hn (I:HeckeIdeal)(_hI:I∈finiteColumns (Fintype.piFinset s.pools))
      (hI:coefficient s R seed I≠0):𝒩 I≤Real.exp HN*V:=
    (input_column_bound hi whi s W₁ W₂ wlo hwlo he₁ he₂ hs₁ hs₂ hshi R seed I hI).trans
      <| mul_le_mul_of_nonneg_right hexp hV.le
  have ht:=htail s.η m A s.t (finiteColumns <| Fintype.piFinset s.pools) (coefficient s R seed)
    Φ K V HN Tsec Z 1 ξ hK hV hZ.1 le_rfl hn
    hnom <| by simpa using hZ.2
  simp only [Real.rpow_one] at ht
  have hsquare:=pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>norm_nonneg _) hm 2
  have hp:0<min 1 (kernelReference Tsec HN):=lt_min zero_lt_one <| kernelReference_pos _ _ hT
  have hzpower:0<Z^(ξ/4):=Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _
  have hden:0<(min 1 <| kernelReference Tsec HN)^2*(1+Z^(ξ/4))^Adec:=by positivity
  calc
    _≤((Cmass*plainControl s W₁ W₂*V)^2*K*(Real.exp HN*V)*
        (Ctail*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
        ((min 1 <| kernelReference Tsec HN)^2*(1+Z^(ξ/4))^Adec))/V:=by
      apply div_le_div_of_nonneg_right _ hV.le
      apply ht.trans
      apply div_le_div_of_nonneg_right _ hden.le
      apply mul_le_mul_of_nonneg_right _ <| by positivity
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsquare <| mul_nonneg (Real.exp_pos HN).le hV.le) hK.le).trans_eq
        <| by ring
    _ ≤ (Cmass^2*Ctail*(Real.exp HN)*(plainControl s W₁ W₂)^2*
        SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K)*
        ((1+Real.exp (2*HN))^2*Z^(-saving)) :=
      le_of_eq_of_le (by
      field_simp [ne_of_gt hV,ne_of_gt hp]) <| mul_le_mul_of_nonneg_left (hdecay HN Z V Tsec hZ.1.le hV hVcap hT hTcap) <| by positivity
    _=_:=by ring

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

omit [DecidableEq ι] in
theorem local_input_tail (hi:ι→ℝ)(wlo whi B ξ saving:ℝ)
    (hhi:∀i,0≤hi i)(hwlo:0<wlo)(hwhi:0≤whi)(hB:0≤B)(hξ:0<ξ):
    ∃SΦ:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(W₁ W₂:𝒮ℂ),s.W₁=W₁→s.W₂=W₂→
      Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→
      Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→
      (∀i,s.hi i≤hi i)→∀(m A:HeckeO)(R seed:HeckeIdeal)(Φ:𝒮ℂ)(K:ℝ),
      0<K→volume s.toData≤Z^B→K⁻¹≤Z^B→
      ‖CenteredMomentFirstSectorLocalization.discardedEnergy s.η m A s.t (finiteColumns <| Fintype.piFinset s.pools)
        (coefficient s R seed) Φ K (volume s.toData) Z ξ‖/volume s.toData≤
      C*plainControl s W₁ W₂^2*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving) := by
  obtain ⟨S,C,hC,htail⟩ := local_input_tail_arbitrary_saving hi wlo whi (3*B) ξ saving
    hhi hwlo hwhi (by positivity) hξ
  refine ⟨S,C,hC,?_⟩
  filter_upwards [htail] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K hK hV hKi
  have hz := zero_lt_one.trans hZ.1
  have hVcap : volume s.toData≤Z^(3*B) := hV.trans
    <| Real.rpow_le_rpow_of_exponent_le hZ.1.le <| by linarith
  have hTcap : volume s.toData^2/K≤Z^(3*B) := by
    rw [div_eq_mul_inv]
    apply mul_le_mul (pow_le_pow_left₀ (volume_pos s).le hV 2) hKi (inv_nonneg.mpr hK.le) (by positivity) |>.trans_eq
    rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_add hz]
    congr 1
    norm_num
    ring
  grind

end OAI.SevenEighths.CenteredMomentSourceInputFirstSectorTail
