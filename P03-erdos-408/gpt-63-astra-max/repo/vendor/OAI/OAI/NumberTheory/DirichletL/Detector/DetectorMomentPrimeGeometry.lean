module

public import OAI.NumberTheory.DirichletL.Detector.DetectorMomentData
public import OAI.NumberTheory.DirichletL.Inversion.InitialPhysicalSlots
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical Topology
open Filter HeckeFamily InverseInitialDetectorSource
variable (M:HeckeIdeal)[NeZero M]

local instance:Finite <| HeckeO⧸M:=Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

local instance:Fintype <| Sum Bool <| RayQuotient.Characters M H:=Fintype.ofFinite _

variable (S:HeckeIdeals) (hS:∀P∈S,Prime P) (η:Character)

def sourceMomentConductorBound :ℝ:=
  1+∑j:Sum Bool (RayQuotient.Characters M H),
    (baseCharacter (sourceMomentData M H hH S hS η j) |>.modulus.absNorm:ℝ)

theorem sourceMomentConductor_le (j:Sum Bool <| RayQuotient.Characters M H):
    (baseCharacter (sourceMomentData M H hH S hS η j) |>.modulus.absNorm:ℝ)<
      sourceMomentConductorBound M H hH S hS η:=by
  have hh:=Finset.single_le_sum (fun k (_:k∈(Finset.univ:Finset (Sum Bool <| RayQuotient.Characters M H)))=>
    (Nat.cast_nonneg (α:=ℝ) (baseCharacter <| sourceMomentData M H hH S hS η k).modulus.absNorm))
      <| Finset.mem_univ j
  unfold sourceMomentConductorBound
  linarith

theorem sourceMoment_large_eventually
    {Slot:Type*}[Fintype Slot](ell:Slot→ℝ)(hell:∀s,0<ell s):
    ∀ᶠZ:ℝ in atTop,1≤Z ∧ ∀d:ℝ,0<d→
      ∀j:Sum Bool <| RayQuotient.Characters M H,∀s:Slot,
        (baseCharacter (sourceMomentData M H hH S hS η j) |>.modulus.absNorm:ℝ)<
          (Z^d)^(ell s/d):=by
  have ht:∀ᶠZ:ℝ in atTop,∀s:Slot,sourceMomentConductorBound M H hH S hS η<Z^ell s:=by
    apply Filter.eventually_all.mpr
    intro s
    exact tendsto_rpow_atTop (hell s) |>.eventually <| eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop (1:ℝ),ht] with Z hZ ht
  refine ⟨hZ,?_⟩
  intro d hd j s
  rw [←Real.rpow_mul (by linarith:0≤Z),mul_div_cancel₀ _ hd.ne']
  exact sourceMomentConductor_le M H hH S hS η j |>.trans <| ht s

end

section
open scoped Classical Topology
open Filter HeckeFamily InverseInitialDetectorSource HeckeDetectorBatch
variable (M:HeckeIdeal)[NeZero M]

local instance:Finite <| HeckeO⧸M:=Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem sourceMoment_fiber_large_eventually
    (S:HeckeIdeals)(hS:∀P∈S,Prime P)(η:Character)
    {Slot:Type*}[Fintype Slot](ell:Slot→ℝ)(hell:∀s,0<ell s):
    ∀ᶠZ:ℝ in atTop,1≤Z ∧ ∀d:ℝ,0<d→
      ∀(a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch M H (Sum Bool <| RayQuotient.Characters M H) Slot (Z^d) a ε tstar T allowance i),
      B.data=sourceMomentData M H hH S hS η→B.widths=(ell ·/d)→
      ∀bin j J K,∀hne:(B.fiberRows bin j J K).Nonempty,∀s:Slot,
        ((baseCharacter (B.fiber bin j J K hne).rowData).modulus.absNorm:ℝ)<
          1*(Z^d)^((B.fiber bin j J K hne).widths s):=by
  filter_upwards [sourceMoment_large_eventually M H hH S hS η ell hell] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro d hd a ε tstar T allowance i B hdata hw bin j J K hne s
  change ((baseCharacter (B.data j)).modulus.absNorm:ℝ)<1*(Z^d)^(B.widths s)
  simp [*]

end
open scoped Classical Topology
open Filter HeckeFamily HeckeInverseAmplification InverseInitialDetectorSource
open InverseInitialRawDictionary InverseInitialPhysicalSlots HeckeDetectorBatch

theorem sourceMoment_physical_scale (Z d ell : ℝ) (hZ : 0≤Z) (hd : d≠0) :
    (Z^d)^(ell/d)=Z^ell := by
  rw [←Real.rpow_mul hZ,mul_div_cancel₀ _ hd]

theorem sourceMoment_separation_eventually {Slot : Type*} [Fintype Slot]
    (ell : Slot→ℝ) (hinj : Function.Injective ell) :
    ∀ᶠ Z : ℝ in atTop, 1≤Z ∧ ∀d : ℝ,0<d→∀s t : Slot,s≠t→
      2*(Z^d)^(ell s/d)<1*(Z^d)^(ell t/d) ∨
      2*(Z^d)^(ell t/d)<1*(Z^d)^(ell s/d) := by
  have hs : ∀ᶠ Z : ℝ in atTop,∀s t : Slot,s≠t→
      2*Z^ell s<1*Z^ell t ∨ 2*Z^ell t<1*Z^ell s := by
    apply Filter.eventually_all.mpr
    intro s
    apply Filter.eventually_all.mpr
    intro t
    by_cases he : s=t
    · exact Filter.Eventually.of_forall fun _ h=>False.elim <| h he
    rcases lt_or_gt_of_ne fun h=>he <| hinj h with hlt|hlt
    · filter_upwards [ProbeRaySlots.annular_power_separation 1 2 (ell s) (ell t)
        (by norm_num) hlt] with Z hZ _
      exact Or.inl hZ
    · filter_upwards [ProbeRaySlots.annular_power_separation 1 2 (ell t) (ell s)
        (by norm_num) hlt] with Z hZ _
      exact Or.inr hZ
  filter_upwards [hs,eventually_ge_atTop (1:ℝ)] with Z hs hZ
  refine ⟨hZ,?_⟩
  intro d hd s t hst
  simp only [sourceMoment_physical_scale Z d _ (by linarith) hd.ne']
  exact hs s t hst

theorem sourceMoment_fixedBase_norm_one (data : RowData) (P : HeckeIdeal) (hP : Prime P)
    (hlarge : (baseCharacter data |>.modulus.absNorm:ℝ)<𝒩 P) :
    ‖fixedBase data.η data.m data.f P‖=1 := by
  rw [←baseCharacter_coeff]
  exact PrincipalSignalComparison.idealCoeff_norm_one_of_coprime
    (baseCharacter data) P hP.ne_zero
    <| ProbeRaySlots.prime_coprime_of_norm_gt (baseCharacter data) ⟨P,hP⟩ hlarge

theorem sourceMoment_primeProfile_norm {Δ : ℝ} {D : Parameters.HighData Δ}
    (F : ProbeFinalAssembly.SourceData D) (X : ℝ) (ζ : ℂ) (hz : ζ.re≤1)
    (P : HeckeIdeal) : ‖primeProfile F.W X ζ P‖≤1 := by
  by_cases hw : F.W (𝒩 P/X)=0
  · simp [primeProfile,hw]
  have hx := F.complex_support hw
  have hp : 0<𝒩 P/X := lt_of_lt_of_le (by norm_num) hx.1
  have hnorm : ‖F.W <| 𝒩 P/X‖≤1 := by
    rw [F.complex_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (F.bounded _).1]
    exact F.bounded _ |>.2
  rw [primeProfile,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp]
  have hr :=
    Real.rpow_le_rpow_of_exponent_le hx.1
      (show (ζ-1).re≤0 by simp only [Complex.sub_re,Complex.one_re];linarith) |>.trans_eq
        <| Real.rpow_zero _
  simpa using mul_le_mul hnorm hr (Real.rpow_nonneg hp.le _) (by norm_num : (0:ℝ)≤1)

section Live
variable (M : HeckeIdeal) (H : Subgroup (HeckeO ⧸ M)ˣ)

variable {Δ : ℝ} {D : Parameters.HighData Δ} (F : ProbeFinalAssembly.SourceData D) {ι : Type*}

theorem sourceMoment_live_disjoint (ell : ι→ℝ)
    (U : ℝ) (hU : 0<U) (s t : ι)
    (hsep : 2*U^ell s<1*U^ell t ∨ 2*U^ell t<1*U^ell s) :
    Disjoint (livePrimes M H F.W 2 <| U^ell s) <| livePrimes M H F.W 2 <| U^ell t := by
  apply Finset.disjoint_left.mpr
  intro P hs ht
  have hs' := livePrime_data M H F.W 1 2 (U^ell s)
    (Real.rpow_pos_of_pos hU _) F.complex_support P hs
  have ht' := livePrime_data M H F.W 1 2 (U^ell t)
    (Real.rpow_pos_of_pos hU _) F.complex_support P ht
  grind

variable [Fintype ι] (data : RowData) (U : ℝ) (ell : ι→ℝ) (ζ : ι→ℂ) (hU : 0<U)
  (hz : ∀s,(ζ s).re=17/50) (hlarge : ∀s,(baseCharacter data |>.modulus.absNorm:ℝ)<1*U^ell s)
  (p : ι→HeckeIdeal) (hp : p∈Fintype.piFinset (fun s=>livePrimes M H F.W 2 <| U^ell s))
include hU hlarge hp

theorem sourceMoment_live_denominator :
    ‖fixedBase data.η data.m data.f <| ∏s,p s‖=1 := by
  rw [map_prod,norm_prod]
  apply Finset.prod_eq_one
  intro s _
  have hs := livePrime_data M H F.W 1 2 (U^ell s)
    (Real.rpow_pos_of_pos hU _) F.complex_support (p s) <| Fintype.mem_piFinset.mp hp s
  exact sourceMoment_fixedBase_norm_one data (p s) hs.1 <| hlarge s |>.trans_le hs.2.2.1

include hz in
theorem sourceMoment_live_quotient_norm :
    ‖star (∏s,primeProfile F.W (U^ell s) (ζ s) (p s))/
      fixedBase data.η data.m data.f (∏s,p s)‖≤1 := by
  rw [norm_div,norm_star,sourceMoment_live_denominator M H F data U ell hU hlarge p hp,
    div_one,norm_prod]
  exact Finset.prod_le_one₀ (fun s _=>norm_nonneg _)
    fun s _=>sourceMoment_primeProfile_norm F _ _ (by rw [hz s];norm_num) _

end Live

theorem sourceMoment_capacity_eventually {Slot : Type*} [Fintype Slot]
    (ell : Slot→ℝ) (hell : ∀s,0≤ell s) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Z : ℝ in atTop,1≤Z ∧ ∀d : ℝ,1/200≤d→
      (∀s,1≤2*(Z^d)^(ell s/d)) ∧ ∀selected : Finset Slot,
      (∏s:selected,2*(Z^d)^(ell s/d))≤
        (Z^d)^((∑s:selected,ell s/d)+ε) := by
  have ht := tendsto_rpow_atTop (show 0<ε/200 by positivity) |>.eventually
    <| eventually_ge_atTop <| (2:ℝ)^Fintype.card Slot
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with Z ht hZ
  refine ⟨hZ,?_⟩
  intro d hd
  have hd0 : 0<d := by linarith
  have hz0 := zero_lt_one.trans_le hZ
  have hu0 : 0<Z^d := Real.rpow_pos_of_pos hz0 _
  refine ⟨?_,?_⟩
  · intro s
    have hh := Real.one_le_rpow (Real.one_le_rpow hZ hd0.le) <| div_nonneg (hell s) hd0.le
    linarith
  · intro selected
    have hp : (2:ℝ)^selected.card≤(Z^d)^ε := by
      rw [←Real.rpow_mul hz0.le]
      exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ selected) |>.trans ht |>.trans <| Real.rpow_le_rpow_of_exponent_le hZ <| by nlinarith
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
      ←Real.rpow_sum_of_pos hu0,Real.rpow_add hu0]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hp <| Real.rpow_nonneg hu0.le _)
      <| mul_comm _ _

section Source
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem sourceMoment_fiber_prime_geometry_eventually
    {Δ : ℝ} {D : Parameters.HighData Δ} (F : ProbeFinalAssembly.SourceData D)
    (η : Character) (εg : ℝ) (hεg : 0<εg) :
    ∀ᶠ Z : ℝ in atTop,1≤Z ∧ ∀d : ℝ,1/200≤d→
      ∀(a ε tstar T allowance : ℝ)(i : ℕ)
      (B : Batch M H (Sum Bool <| RayQuotient.Characters M H) (Fin D.N)
        (Z^d) a ε tstar T allowance i),
      B.data=sourceMomentData M H hH F.S F.exclusions.prime η→
      B.profile=(fun _ x=>(F.w x:ℂ))→B.upper=(fun _=>2)→
      B.widths=(fun s=>D.ell s/d)→(∀s,(B.external s).re=17/50)→
      ∀bin j J K,∀hne : B.fiberRows bin j J K |>.Nonempty,
      let f:=B.fiber bin j J K hne
      (∀s t,s≠t→Disjoint
        (livePrimes M H (f.profile s) (f.upper s) <| (Z^d)^f.widths s)
        (livePrimes M H (f.profile t) (f.upper t) <| (Z^d)^f.widths t)) ∧
      ∀selected : Finset <| Fin D.N,
        (∀s:selected,1≤2*(Z^d)^f.widths s) ∧
        (∏s:selected,2*(Z^d)^f.widths s)≤
          (Z^d)^((∑s:selected,f.widths s)+εg) ∧
        ∀p : selected→HeckeIdeal,
        p∈Fintype.piFinset (fun s:selected=>
          livePrimes M H (f.profile s) (f.upper s) <| (Z^d)^f.widths s)→
        Function.Injective p ∧ CanonicalQuadraticSieve.Admissible (∏s:selected,p s) ∧
        (∀s:selected,𝒩 (p s)≤2*(Z^d)^f.widths s) ∧
        ‖fixedBase f.rowData.η f.rowData.m f.rowData.f <| ∏s:selected,p s‖=1 ∧
        ‖star (∏s:selected,primeProfile (f.profile s) ((Z^d)^f.widths s) (f.external s) (p s))/
          fixedBase f.rowData.η f.rowData.m f.rowData.f (∏s:selected,p s)‖≤1 := by
  filter_upwards [sourceMoment_separation_eventually D.ell D.slots_injective,
    sourceMoment_capacity_eventually D.ell (fun s=>D.slots_bounds s |>.1.le) εg hεg,
    sourceMoment_fiber_large_eventually M H hH F.S F.exclusions.prime η
      D.ell (fun s=>D.slots_bounds s |>.1)] with Z hsep hcap hlarge
  refine ⟨hsep.1,?_⟩
  intro d hd a ε tstar T allowance i B hdata hprofile0 hupper hwidths hz bin j J K hne
  have hprofile : B.profile=(fun _=>(F.W:ℝ→ℂ)) := by
    rw [hprofile0]
    funext s x
    exact F.complex_eq x |>.symm
  have hd0 : 0<d := by linarith
  have hu : 0<Z^d := Real.rpow_pos_of_pos (zero_lt_one.trans_le hsep.1) _
  have hs := hsep.2 d hd0
  have hc := hcap.2 d hd
  have hl := hlarge.2 d hd0 a ε tstar T allowance i B hdata hwidths bin j J K hne
  dsimp only
  change (∀s t,s≠t→Disjoint
      (livePrimes M H (B.profile s) (B.upper s) <| (Z^d)^B.widths s)
      (livePrimes M H (B.profile t) (B.upper t) <| (Z^d)^B.widths t)) ∧ _
  refine ⟨?_,?_⟩
  · intro s t hst
    rw [hprofile,hupper,hwidths]
    exact sourceMoment_live_disjoint M H F (fun s=>D.ell s/d) (Z^d) hu s t <| hs s t hst
  · intro selected
    change (∀s:selected,1≤2*(Z^d)^B.widths s) ∧
      (∏s:selected,2*(Z^d)^B.widths s)≤(Z^d)^((∑s:selected,B.widths s)+εg) ∧ _
    refine ⟨?_,?_,?_⟩
    · rw [hwidths]
      exact fun s=>hc.1 s
    · rw [hwidths]
      exact hc.2 selected
    · intro p hp
      have hp' : p∈Fintype.piFinset (fun s:selected=>livePrimes M H F.W 2 <| (Z^d)^(D.ell s/d)) := by
        change p∈Fintype.piFinset (fun s:selected=>livePrimes M H (B.profile s) (B.upper s) <| (Z^d)^B.widths s) at hp
        simpa only [hprofile,hupper,hwidths] using hp
      have hl' : ∀s:selected,(baseCharacter (B.data j) |>.modulus.absNorm:ℝ)<1*(Z^d)^(D.ell s/d) := by
        intro s
        have hh:=hl s
        change (baseCharacter (B.data j) |>.modulus.absNorm:ℝ)<1*(Z^d)^B.widths s at hh
        simpa only [hwidths] using hh
      have hs' : ∀s t:selected,s≠t→2*(Z^d)^(D.ell s/d)<1*(Z^d)^(D.ell t/d) ∨
          2*(Z^d)^(D.ell t/d)<1*(Z^d)^(D.ell s/d) := by
        intro s t hst
        exact hs s t fun he=>hst <| Subtype.ext he
      refine ⟨?_,?_,?_,?_,?_⟩
      · exact live_tuple_injective M H (fun _=>F.W) (fun _=>1) (fun _=>2)
          (fun s:selected=>D.ell s/d) (Z^d) hu (fun _=>F.complex_support) hs' p <| by simpa only [Fintype.mem_piFinset] using hp'
      · exact live_tuple_admissible M H (B.data j) (fun _=>F.W) (fun _=>1) (fun _=>2)
          (fun s:selected=>D.ell s/d) (Z^d) hu (fun _=>F.complex_support) hl' hs' p <| by simpa only [Fintype.mem_piFinset] using hp'
      · intro s
        change 𝒩 (p s)≤2*(Z^d)^B.widths s
        rw [hwidths]
        exact livePrime_data M H F.W 1 2 ((Z^d)^(D.ell s/d))
          (Real.rpow_pos_of_pos hu _) F.complex_support (p s) (Fintype.mem_piFinset.mp (by simpa only [Fintype.mem_piFinset] using hp') s) |>.2.2.2
      · exact sourceMoment_live_denominator M H F (B.data j) (Z^d)
          (fun s:selected=>D.ell s/d) hu hl' p <| by simpa only [Fintype.mem_piFinset] using hp'
      · change ‖star (∏s:selected,primeProfile (B.profile s) ((Z^d)^B.widths s) (B.external s) (p s))/
          fixedBase (B.data j).η (B.data j).m (B.data j).f (∏s:selected,p s)‖≤1
        rw [hprofile,hwidths]
        exact sourceMoment_live_quotient_norm M H F (B.data j) (Z^d)
          (fun s:selected=>D.ell s/d) (fun s:selected=>B.external s) hu (fun s=>hz s) hl' p <| by simpa only [Fintype.mem_piFinset] using hp'

end Source

end OAI.SevenEighths.ProbeHighRowFamily
