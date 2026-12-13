module

public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedNorm
public import OAI.NumberTheory.DirichletL.Moments.FirstNonexceptionalPrefactor
public import OAI.NumberTheory.DirichletL.Moments.FirstSourceConductorCaps

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicCount

section
open scoped Classical
open CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentDyadicCount

lemma indices_mono_upper (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hbc : b≤c) :
    indices a b ⊆ indices a c := by
  intro n hn
  rw [mem_indices_iff_scale a c ha <| hb.trans_le hbc]
  have h := mem_indices_iff_scale a b ha hb n |>.mp hn
  grind

lemma blocks_card_le (K R H nC nD : ℝ) (hH : 0<H)
    (hC : 1≤nC) (hD : 1≤nD) :
    Fintype.card (Blocks K R (H/nC) <| H/nD) ≤
      Fintype.card (∀i:Fin 4,↥(indices (![K,1,1,1] i)
        <| ![K,max 1 R,max 1 H,max 1 H] i)) := by
  have hcol (n : ℝ) (hn : 1≤n) : indices 1 (H/n) ⊆ indices 1 (max 1 H) := by
    apply indices_mono_upper _ _ _ (by norm_num) <| div_pos hH <| zero_lt_one.trans_le hn
    exact div_le_self hH.le hn |>.trans <| le_max_right _ _
  have hs (i : Fin 4) : bands K R (H/nC) (H/nD) i ⊆
      indices (![K,1,1,1] i) (![K,max 1 R,max 1 H,max 1 H] i) := by
    fin_cases i
    · exact Finset.Subset.refl _
    · intro n hn
      obtain ⟨hr,q,hq,hne⟩ := mem_retainedIndices R n |>.mp hn
      apply retained_integral_mem <;> assumption
    · exact hcol nC hC
    · exact hcol nD hD
  let f : Blocks K R (H/nC) (H/nD) →
      (∀i:Fin 4,↥(indices (![K,1,1,1] i) <| ![K,max 1 R,max 1 H,max 1 H] i)) :=
    fun x i => ⟨x i,hs i (x i).property⟩
  apply Fintype.card_le_of_injective f
  intro x y hxy
  funext i
  apply Subtype.ext
  exact congrArg (fun z => z i |>.val) hxy

variable (B L Cr ε : ℝ) (hB : 0≤B) (hL : 0≤L)
include hB hL

theorem blocks_subpower (_hCr : 0<Cr) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀ᶠZ:ℝ in Filter.atTop,
      ∀K R H nC nD : ℝ,0<K → 0<H → 1≤nC → 1≤nD →
      R≤Cr*Z^L → H≤Z^B →
      (Fintype.card <| Blocks K R (H/nC) <| H/nD:ℝ)≤C*Z^ε := by
  obtain ⟨C,hC,hcount⟩ := four_indices_subpower (max 1 Cr) (B+L) ε
    (le_max_left _ _) (add_nonneg hB hL) hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hcount,Filter.eventually_ge_atTop (1:ℝ)] with Z hcount hZ
  intro K R H nC nD hK hH hnC hnD hR hHcap
  have hz := zero_lt_one.trans_le hZ
  have hp := Real.one_le_rpow hZ <| add_nonneg hB hL
  have hbound : 1≤max 1 Cr*Z^(B+L) :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) hp
  have hR' : max 1 R≤max 1 Cr*Z^(B+L) := by
    apply max_le hbound
    exact hR.trans <| mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hZ <| by linarith)
      (Real.rpow_nonneg hz.le _) <| by positivity
  have hH' : max 1 H≤max 1 Cr*Z^(B+L) := by
    apply max_le hbound
    exact hHcap.trans <| Real.rpow_le_rpow_of_exponent_le hZ (by linarith : B≤B+L) |>.trans
      <| le_mul_of_one_le_left (zero_le_one.trans hp) <| le_max_left _ _
  have hfour := hcount ![K,1,1,1] ![K,max 1 R,max 1 H,max 1 H]
    (by intro i;fin_cases i <;> simp_all)
    (by intro i;fin_cases i <;> simp)
    (by intro i;fin_cases i
        · simpa [div_self hK.ne'] using hbound
        · simpa using hR'
        · simpa using hH'
        · simpa using hH')
  exact (show (Fintype.card <| Blocks K R (H/nC) <| H/nD:ℝ)≤
    Fintype.card (∀i:Fin 4,↥(indices (![K,1,1,1] i)
      <| ![K,max 1 R,max 1 H,max 1 H] i)) by
      exact_mod_cast blocks_card_le K R H nC nD hH hnC hnD).trans hfour

theorem original_blocks_subpower (hCr : 0<Cr) (hε : 0<ε) :
    ∃C₀ : ℝ,0<C₀ ∧ ∀ᶠZ:ℝ in Filter.atTop,
      ∀(C D : EisIdeal), C≠0 → D≠0 →
      ∀(E : Finset <| CenteredMomentCanonicalFirst.CommonIndex C D)
        (K R H : ℝ),0<K → 0<H → R≤Cr*Z^L → H≤Z^B →
      (Fintype.card <| Blocks (effectiveScale C D E K) R
        (H/Ideal.absNorm C) <| H/Ideal.absNorm D:ℝ)≤C₀*Z^ε := by
  obtain ⟨C₀,hC₀,hcount⟩ := blocks_subpower B L Cr ε hB hL hCr hε
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hcount] with Z hcount
  intro C D hC hD E K R H hK hH hR hHcap
  have norm_one (I : EisIdeal) (hI : I≠0) :
      (1:ℝ)≤Ideal.absNorm I := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  exact hcount _ _ _ _ _ (effectiveScale_pos C D E K hK) hH
    (norm_one C hC) (norm_one D hD) hR hHcap

end
open scoped Classical
open CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentFirstScale
open CenteredMomentCanonicalFirst CenteredMomentSectorLocalization
open CenteredMomentSourceInputFirstTailUniform

lemma local_frequency_radius_cap (I J:EisIdeal)(E:Finset <| CommonIndex I J)
    (K V Z B ξ:ℝ)(hK:0<K)(hV:0≤V)(hZ:1≤Z)
    (hVcap:V≤Z^B)(hKcap:K⁻¹≤Z^B):
    frequencyRadius (firstNominalScale I J (∏P∈E,P.val) K V) Z ξ≤Z^(3*B+ξ/2) := by
  have hz :=zero_lt_one.trans_le hZ
  have hT:V^2/K≤Z^(3*B):=by
    rw [div_eq_mul_inv]
    apply mul_le_mul (pow_le_pow_left₀ hV hVcap 2) hKcap
      (inv_nonneg.mpr hK.le) (by positivity) |>.trans_eq
    rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_add hz]
    congr 1
    norm_num
    ring
  unfold frequencyRadius
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (first_nominal_scale_le I J E K V hK |>.trans hT) <| Real.rpow_nonneg hz.le _) <| by rw [←Real.rpow_add hz]

theorem original_local_blocks_subpower (B Hcap ξ ε:ℝ)
    (hB:0≤B)(hHcap:0≤Hcap)(hξ:0≤ξ)(hε:0<ε):
    ∃C₀:ℝ,0<C₀ ∧ ∀ᶠZ:ℝ in Filter.atTop,
      ∀(C D:EisIdeal),C≠0→D≠0→∀(E:Finset <| CommonIndex C D)(K V H:ℝ),
      0<K→0≤V→0<H→V≤Z^B→K⁻¹≤Z^B→H≤Z^Hcap→
      (Fintype.card <| Blocks (effectiveScale C D E K)
        (frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K V) Z ξ)
        (H/Ideal.absNorm C) <| H/Ideal.absNorm D:ℝ)≤C₀*Z^ε := by
  obtain ⟨C₀,hC₀,hcount⟩:=original_blocks_subpower Hcap (3*B+ξ/2) 1 ε
    hHcap (by positivity) (by norm_num) hε
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hcount,Filter.eventually_ge_atTop (1:ℝ)] with Z hcount hZ
  intro C D hC hD E K V H hK hV hH hVcap hKcap hHbound
  exact hcount C D hC hD E K _ H hK hH
    (by simpa using (local_frequency_radius_cap C D E K V Z B ξ
      hK hV hZ hVcap hKcap)) hHbound

open CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic
open CenteredMomentExceptionalAmplitudePair

variable {ι:Type*} [Fintype ι] [DecidableEq ι] (hi:ι→ℝ)

lemma input_radius_cap (b₁ b₂ B Z:ℝ)(s:Input ι)
    (hhi:∀i,|s.hi i|≤hi i)(hb₁:|s.b₁|≤b₁)(hb₂:|s.b₂|≤b₂)
    (hZ:1≤Z)(hfixed:(∏i,hi i)*b₁*b₂≤Z)
    (hV:volume s.toData≤Z^B):sourceRadius s≤Z^(B+1) := by
  rw [show sourceRadius s=(∏i,s.hi i)*s.b₁*s.b₂*volume s.toData by
    unfold sourceRadius volume;ring]
  have hprod:|∏i,s.hi i|≤∏i,hi i:=by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _=>abs_nonneg _) fun i _=>hhi i
  have hb₁0 :=abs_nonneg _ |>.trans hb₁
  have hp0:0≤∏i,hi i:=Finset.prod_nonneg fun i _=>abs_nonneg _ |>.trans <| hhi i
  have hbound:|(∏i,s.hi i)*s.b₁*s.b₂|≤(∏i,hi i)*b₁*b₂:=by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul hprod hb₁ (abs_nonneg _) hp0) hb₂
      (abs_nonneg _) <| mul_nonneg hp0 hb₁0
  exact le_of_le_of_eq (mul_le_mul (le_abs_self _ |>.trans <| hbound.trans hfixed) hV (volume_pos s.toData).le <| zero_le_one.trans hZ) <| by rw [Real.rpow_add_one <| ne_of_gt <| zero_lt_one.trans_le hZ];ring

theorem original_input_local_blocks_subpower (b₁ b₂ B ξ ε:ℝ)(hB:0≤B)(hξ:0≤ξ)(hε:0<ε):
    ∃C₀:ℝ,0<C₀ ∧ ∀ᶠZ:ℝ in Filter.atTop,
      ∀s:Input ι,(∀i,|s.hi i|≤hi i)→|s.b₁|≤b₁→|s.b₂|≤b₂→0<sourceRadius s→
      ∀(C D:EisIdeal),C≠0→D≠0→∀(E:Finset <| CommonIndex C D)(K:ℝ),
      0<K→volume s.toData≤Z^B→K⁻¹≤Z^B→
      (Fintype.card <| Blocks (effectiveScale C D E K)
        (frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K <| volume s.toData) Z ξ)
        (sourceRadius s/Ideal.absNorm C) <| sourceRadius s/Ideal.absNorm D:ℝ)≤C₀*Z^ε := by
  obtain ⟨C₀,hC₀,hcount⟩:=original_local_blocks_subpower B (B+1) ξ ε
    hB (by positivity) hξ hε
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hcount,Filter.eventually_ge_atTop (1:ℝ),
    Filter.eventually_ge_atTop ((∏i,hi i)*b₁*b₂)] with Z hcount hZ hfixed
  intro s hhi hb₁ hb₂ hH C D hC hD E K hK hV hKi
  exact hcount C D hC hD E K _ _ hK (volume_pos s.toData).le hH hV hKi
    <| input_radius_cap hi b₁ b₂ B Z s hhi hb₁ hb₂ hZ hfixed hV

end OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicCount

namespace OAI.SevenEighths.CenteredMomentFirstNonexceptionalWeightSum
open scoped Classical
open ActualEisensteinCubic CenteredMomentCommonRadialData CenteredMomentSecondBlockAggregate
open CenteredMomentSourceMass
variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

abbrev Labels (s:Input ι)(R seed:EisIdeal):=
  ActiveLabel (finiteColumns <| Fintype.piFinset s.pools)
    <| CenteredMomentOriginalCommonHarmonic.coefficient s R seed

end OAI.SevenEighths.CenteredMomentFirstNonexceptionalWeightSum

namespace OAI.SevenEighths.CenteredMomentFirstNonexceptionalLocalWeightSum
open scoped Classical
open ActualEisensteinCubic CenteredMomentFirstNonexceptionalWeightSum
open CenteredMomentCommonRadialData CenteredMomentCanonicalFirst CenteredMomentSectorLocalization
open CenteredMomentFirstScale CenteredMomentExceptionalAmplitudePair
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def localRadius (s:Input ι)(R seed:EisIdeal)(K Z ξ:ℝ)
    (p:Labels s R seed)(E:Finset <| CommonIndex p.val.1 p.val.2):ℝ:=
  frequencyRadius (firstNominalScale p.val.1 p.val.2 (∏P∈E,P.val) K <| volume s.toData) Z ξ

end OAI.SevenEighths.CenteredMomentFirstNonexceptionalLocalWeightSum
