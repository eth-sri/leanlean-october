module

public import OAI.NumberTheory.DirichletL.Hecke.PrincipalResidue
public import OAI.NumberTheory.DirichletL.PrincipalSignalComparison
public import OAI.NumberTheory.DirichletL.Detector.FiniteProductX
public import OAI.NumberTheory.DirichletL.RayPrimeNormalizer
public import OAI.NumberTheory.DirichletL.Hecke.PrimeScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrincipalNormalizer
open scoped Classical
open HeckeFamily PrincipalMellinResidues PrincipalSignalComparison

section
variable (M : HeckeIdeal) [NeZero M] (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0)
  (ha1 : 0<a1) (hW0 : Function.support W0⊆Set.Icc a0 b0)
  (hW1 : Function.support W1⊆Set.Icc a1 b1) (hreal0 : ∀y,(W0 y).im=0) (hreal1 : ∀y,(W1 y).im=0)
  (hpos0 : ∀y,0≤(W0 y).re) (hpos1 : ∀y,0≤(W1 y).re) (hne0 : W0≠0) (hne1 : W1≠0)
include ha0 ha1 hW0 hW1 hreal0 hreal1 hpos0 hpos1 hne0 hne1

theorem sourceResidueConstant_positive :
    ∃c : ℝ,0<c ∧ sourceResidueConstant W0 W1 M=(c:ℂ) := by
  obtain ⟨hp0,hi0⟩ := ProbeRadialMellin.radial_mellin_one_sixth_pos W0 a0 b0 ha0 hW0 hreal0 hpos0 hne0
  obtain ⟨hp1,hi1⟩ := ProbeRadialMellin.positive_source_mellin W1 a1 b1 ha1 hW1 hreal1 hpos1 hne1 1
  obtain ⟨R,hR,hres⟩ := HeckePrincipalResidue.fixed_principal_residue_positive M
  have hr : fixedPrincipalResidue M=(R:ℂ) := by
    rw [fixedPrincipalResidue,←HeckeOrigin.poleRemoved_one]
    exact hres
  have he0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) (1/6)=
      (mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) (1/6) |>.re:ℂ) :=
    Complex.ext (by simp) <| by simpa using hi0
  have he1 : mellin W1 1=(mellin W1 1 |>.re:ℂ) :=
    Complex.ext (by simp) <| by simpa using hi1
  refine ⟨(mellin W1 1).re*(mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) <| 1/6).re*R^2/6,?_,?_⟩
  · positivity
  · unfold sourceResidueConstant
    rw [he0,he1,hr]
    push_cast
    rfl

theorem sourceResidueConstant_ne_zero :
    sourceResidueConstant W0 W1 M≠0 := by
  obtain ⟨c,hc,he⟩ := sourceResidueConstant_positive M W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    hreal0 hreal1 hpos0 hpos1 hne0 hne1
  rw [he]
  exact Complex.ofReal_ne_zero.mpr hc.ne'

end

theorem signed_source_normalizer_ne_zero {κ ι : Type*} [DecidableEq κ]
    (M : HeckeIdeal) [NeZero M] (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hreal0 : ∀y,(W0 y).im=0) (hreal1 : ∀y,(W1 y).im=0)
    (hpos0 : ∀y,0≤(W0 y).re) (hpos1 : ∀y,0≤(W1 y).re) (hne0 : W0≠0) (hne1 : W1≠0)
    (S : Finset κ) (T : κ→Finset ι) (w : κ→ι→ℝ) (Z ℓ : ℝ) (hZ : 0<Z)
    (hm : ∀j∈S,0<slotMass T w j) :
    sourceResidueConstant W0 W1 M*(Probe.principalScalar S Z ℓ <| slotMass T w:ℂ)≠0 :=
  mul_ne_zero (sourceResidueConstant_ne_zero M W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    hreal0 hreal1 hpos0 hpos1 hne0 hne1) <| source_normalizer_ne_zero S T w hZ hm

end OAI.SevenEighths.ProbePrincipalNormalizer

namespace OAI.SevenEighths.ProbePrincipalResidueActual
open scoped Classical
open Complex MeasureTheory HeckeFamily PrincipalMellinResidues PrincipalSignalComparison
open ProbeFiniteProductBounds ProbeEuler HeckeSignal ProbePhysical CompletedGauss

variable {κ : Type*}

section
variable (η : Character) (S : Finset κ) (T : κ → Finset PrimeIdeal) (W : κ → ℝ → ℝ)
  (scale : κ → ℝ)

def residueWeights (j : κ) (p : PrimeIdeal) : ℝ :=
  W j (𝒩 p.val/scale j) * 𝒩 p.val^(-(5/6 : ℝ))

theorem actual_window_residue (s : ℂ) :
    windowMultiplier η S T (fun j t => (W j t : ℂ)) scale s 1 (1/6) =
      slotProduct S T (residueWeights W scale) (fun _ p => Ideal.absNorm p.val)
        (fun _ p => actualAPhase η <| primaryGenerator p.val)
        (fun _ p => idealCoeff η p.val) s := by
  apply window_at_residue

end

theorem normalized_actual_window_residue
    (E : HeckeIdeals) (hE : SourceExclusions E) (η : Character)
    {a : ℝ} (ha : 7/8<a) (ha2 : a≤2) (hβ : HeckeZeroSupremum.beta<a) (S : Finset κ) :
    letI : NeZero <| ∏p∈E,p := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
    ∃D : ℝ, 0≤D ∧ ∀ (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ),
      0<a0 → 0<a1 → Function.support W0⊆Set.Icc a0 b0 →
      Function.support W1⊆Set.Icc a1 b1 →
      (∀y,(W0 y).im=0) → (∀y,(W1 y).im=0) →
      (∀y,0≤(W0 y).re) → (∀y,0≤(W1 y).re) → W0≠0 → W1≠0 →
      ∀ (T : κ → Finset PrimeIdeal) (W : κ → ℝ → ℝ) (scale : κ → ℝ) (P Y Z : ℝ),
      480≤P → 1440*P^(-(7/8 : ℝ))≤1 →
      (∀j∈S,∀p∈T j,0≤W j (𝒩 p.val/scale j)) →
      (∀j∈S,∀p∈T j,P≤𝒩 p.val) →
      (∀j∈S,∀p∈T j,IsCoprime p.val η.modulus) →
      (∀j∈S,0<slotMass T (residueWeights W scale) j) → 1≤Z →
      let B := windowMultiplier η S T (fun j t => (W j t : ℂ)) scale
      let normer := sourceResidueConstant W0 W1 (∏p∈E,p) *
        (Probe.principalScalar S Z (1/6) <| slotMass T <| residueWeights W scale : ℂ)
      normer≠0 ∧
      Integrable (fun t : ℝ => fixedPrincipalResidue (∏p∈E,p)^2/6 *
        sourceMultiplier W0 W1 (Z ^ᵣ (17/48)) Y Z (η.excludePrimes E hE.prime)
          ((a : ℂ)+t*I) (globalClosedCorrection η E <| (a : ℂ)+t*I)
          (B <| (a : ℂ)+t*I) 1 (1/6)) ∧
      ‖sourceResidueIntegral W0 W1 (∏p∈E,p) (η.excludePrimes E hE.prime)
          a (Z ^ᵣ (17/48)) Y Z (globalClosedCorrection η E) B / normer -
          signal (η.excludePrimes E hE.prime) (sourceCorrection η E) (-11/16) Z‖ ≤
        D*Z^(a-11/16)*P^(-(7/8 : ℝ)) := by
  dsimp only
  let : NeZero <| ∏p∈E,p := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
  obtain ⟨D,hD,hbound⟩ := exists_normalized_actual_source_bound E hE η ha ha2 hβ S
  refine ⟨D,hD,?_⟩
  intro W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
    T W scale P Y Z hP hsmall hW hnorm hcop hmass hZ
  refine hbound W0 W1 T (residueWeights W scale) P Y Z
    (windowMultiplier η S T (fun j t => (W j t : ℂ)) scale)
    hP hsmall ?_ hnorm hcop hmass hZ ?_ ?_
  · intro j hj p hp
    exact mul_nonneg (hW j hj p hp) <| Real.rpow_nonneg (by positivity) _
  · exact ProbePrincipalNormalizer.sourceResidueConstant_ne_zero (∏p∈E,p)
      W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
  · intro t
    apply actual_window_residue

end OAI.SevenEighths.ProbePrincipalResidueActual

namespace OAI.SevenEighths.ProbeRaySlots
open scoped Classical Topology ContDiff
open Filter ProbePhysical PNT.AnnularPrimeMass

section
variable (C : Set HeckeIdeal) (S : HeckeIdeals)

section
variable (a b x : ℝ)

def pool : Finset PrimeIdeal :=
  (annularPrimeIdeals C a b x \ S).subtype fun P=>Prime P

@[simp] theorem mem_pool (P : PrimeIdeal) :
    P∈pool C S a b x ↔ P.val∈C ∧ ⌊x*a⌋₊<Ideal.absNorm P.val ∧
      Ideal.absNorm P.val≤⌊x*b⌋₊ ∧ P.val∉S := by
  simp only [pool,Finset.mem_subtype,Finset.mem_sdiff,mem_annularPrimeIdeals,P.property]
  tauto

end

theorem pool_norm_bounds {a b x : ℝ}
    (ha : 0≤a) (hab : a≤b) (hx : 0<x) (P : PrimeIdeal) (hP : P∈pool C S a b x) :
    x*a<𝒩 P.val ∧ 𝒩 P.val≤x*b :=
  norm_bounds_of_mem_annularPrimeIdeals ha hab hx
    (Finset.mem_sdiff.mp <| Finset.mem_subtype.mp hP).1

lemma pool_sum (a b x : ℝ) (f : HeckeIdeal→ℝ) :
    (∑P∈pool C S a b x,f P.val)=∑P∈annularPrimeIdeals C a b x\S,f P := by
  apply Finset.sum_bij fun P _=>P.val
  · intro P hP
    exact Finset.mem_subtype.mp hP
  · grind
  · intro P hP
    exact ⟨⟨P,mem_annularPrimeIdeals C a b x P |>.mp (Finset.mem_sdiff.mp hP).1 |>.2.1⟩,Finset.mem_subtype.mpr hP,rfl⟩
  simp

theorem pool_mass_eq_deleted (W : ℝ→ℝ)
    {a b x : ℝ} (ha : 0<a) (hab : a≤b)
    (hsupp : Function.support W⊆Set.Ioo a b) (hx : 0<x) :
    (∑P∈pool C S a b x,W (𝒩 P.val/x)*𝒩 P.val^(-(5/6:ℝ)))=
      weightedPrimeSumDeleted C S W x := by
  rw [pool_sum C S a b x fun P=>W (𝒩 P/x)*𝒩 P^(-(5/6:ℝ)),
    weightedPrimeSumDeleted_eq_annular C S W ha hab hsupp hx]
  norm_num

end
variable (M : HeckeIdeal) [NeZero M]
variable (H : Subgroup (HeckeFamily.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
include hH

variable (S : HeckeIdeals) (W : ℝ→ℝ) (a b : ℝ) (ha : 0<a) (hab : a≤b)
  (hsupp : Function.support W⊆Set.Ioo a b) (hW : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
  (hp : tsupport W⊆Set.Ioi 0) (hW0 : ∀y,0≤W y) (hWne : W≠0)
include ha hab hsupp hW hc hp hW0 hWne

theorem ray_pool_mass_eventually_positive :
    ∀ᶠx : ℝ in atTop,0<∑P∈pool (RayQuotient.identityClass M H) S a b x,
      W (𝒩 P.val/x)*𝒩 P.val^(-(5/6:ℝ)) := by
  filter_upwards [RayPrimeNormalizer.eventually_pos M H hH S W hW hc hp hW0 hWne,
    eventually_gt_atTop (0:ℝ)] with x hx hx0
  rw [pool_mass_eq_deleted _ _ _ ha hab hsupp hx0]
  exact hx

theorem ray_pool_mass_eventually_lower_bound :
    ∃c : ℝ,0<c ∧ ∀ᶠx : ℝ in atTop,c*x ^ᵣ (1/6)/Real.log x≤
      ∑P∈pool (RayQuotient.identityClass M H) S a b x,
        W (𝒩 P.val/x)*𝒩 P.val^(-(5/6:ℝ)) := by
  obtain ⟨c,hc0,hbound⟩ := RayPrimeNormalizer.eventually_lower_bound M H hH S W hW hc hp hW0 hWne
  refine ⟨c,hc0,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with x hx hx0
  rw [pool_mass_eq_deleted _ _ _ ha hab hsupp hx0]
  exact hx

end OAI.SevenEighths.ProbeRaySlots

namespace OAI.SevenEighths.ProbeRayNormalization
open scoped Classical Topology ContDiff
open Filter ProbeRaySlots

theorem log_power_absorption (c ell d : ℝ) (hc : 0<c) (hell : 0<ell) (hd : 0<d) :
    ∀ᶠZ : ℝ in atTop,Z^(ell/6-d)≤c*(Z^ell) ^ᵣ (1/6)/Real.log (Z^ell) := by
  filter_upwards [(isLittleO_log_rpow_atTop hd |>.bound <| div_pos hc hell),eventually_gt_atTop (1:ℝ)] with Z hZ hZ1
  have hZ0 : 0<Z := by linarith
  have hlog := Real.log_pos hZ1
  have hzd : 0<Z^d := Real.rpow_pos_of_pos hZ0 _
  have hb : ell*Real.log Z≤c*Z^d := by
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hzd] using hZ) hell.le) <| by field_simp
  rw [Real.log_rpow hZ0,←Real.rpow_mul hZ0.le]
  apply le_div_iff₀ (mul_pos hell hlog) |>.mpr
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hb <| Real.rpow_nonneg hZ0.le _) <| by
      rw [mul_left_comm,←Real.rpow_add hZ0]
      congr 1
      ring_nf

theorem principalScalar_inverse_of_slot_bounds {ι : Type*} (J : Finset ι)
    (ell mass : ι→ℝ) (Z d eps : ℝ) (hZ : 1≤Z) (_hd : 0≤d)
    (hbudget : d*J.card≤eps) (hm : ∀i∈J,Z^(ell i/6-d)≤mass i) :
    |(Probe.principalScalar J Z (∑i∈J,ell i) mass)⁻¹|≤Z^eps := by
  have hZ0 : 0<Z := by linarith
  have hm0 := fun i hi=>Real.rpow_nonneg hZ0.le _ |>.trans <| hm i hi
  have hprod : Z^(∑i∈J,(ell i/6-d))≤∏i∈J,mass i := by
    rw [Real.rpow_sum_of_pos hZ0]
    exact Finset.prod_le_prod₀ (fun i _=>Real.rpow_nonneg hZ0.le _) hm
  have hn : |Probe.principalScalar J Z (∑i∈J,ell i) mass|=
      Z^(-(∑i∈J,ell i)/6)*(∏i∈J,mass i) := by
    unfold Probe.principalScalar
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_pos <| Real.rpow_pos_of_pos hZ0 _,abs_of_nonneg <| Finset.prod_nonneg hm0]
  have hpow : Z^(-(∑i∈J,ell i)/6)*Z^(∑i∈J,(ell i/6-d))=Z^(-d*J.card) := by
    rw [←Real.rpow_add hZ0]
    congr 1
    rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul]
    ring
  have hl : Z^(-eps)≤|Probe.principalScalar J Z (∑i∈J,ell i) mass| := le_trans
      (Real.rpow_le_rpow_of_exponent_le hZ <| by linarith)
      <| le_of_eq_of_le hpow.symm <| by rw [hn];gcongr
  rw [abs_inv]
  simpa only [Real.rpow_neg hZ0.le,inv_inv] using (inv_le_inv₀ (Real.rpow_pos_of_pos hZ0 (-eps) |>.trans_le hl)
    (Real.rpow_pos_of_pos hZ0 <| -eps) |>.mpr hl)

variable (M : HeckeIdeal) [NeZero M]
variable (H : Subgroup (HeckeFamily.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
include hH

theorem ray_slot_subpower_lower (S : HeckeIdeals) (W : ℝ→ℝ)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (hsupp : Function.support W⊆Set.Ioo a b)
    (hW : ContDiff ℝ ∞ W) (hc : HasCompactSupport W) (hp : tsupport W⊆Set.Ioi 0)
    (hW0 : ∀y,0≤W y) (hWne : W≠0) (ell d : ℝ) (hell : 0<ell) (hd : 0<d) :
    ∀ᶠZ : ℝ in atTop,Z^(ell/6-d)≤
      ∑P∈pool (RayQuotient.identityClass M H) S a b <| Z^ell,
        W (𝒩 P.val/Z^ell)*𝒩 P.val^(-(5/6:ℝ)) := by
  obtain ⟨c,hc0,hbound⟩ := ray_pool_mass_eventually_lower_bound M H hH S W a b ha hab hsupp hW hc hp hW0 hWne
  filter_upwards [(tendsto_rpow_atTop hell).eventually hbound,log_power_absorption c ell d hc0 hell hd]
    with Z hZ hlog
  exact hlog.trans hZ

theorem ray_principalScalar_inverse_subpower {ι : Type*} (J : Finset ι)
    (S : HeckeIdeals) (W : ι→ℝ→ℝ) (a b ell : ι→ℝ)
    (ha : ∀i∈J,0<a i) (hab : ∀i∈J,a i≤b i)
    (hsupp : ∀i∈J,Function.support (W i)⊆Set.Ioo (a i) (b i))
    (hW : ∀i∈J,ContDiff ℝ ∞ (W i)) (hc : ∀i∈J,HasCompactSupport (W i))
    (hp : ∀i∈J,tsupport (W i)⊆Set.Ioi 0)
    (hW0 : ∀i∈J,∀y,0≤W i y) (hWne : ∀i∈J,W i≠0) (hell : ∀i∈J,0<ell i)
    (eps : ℝ) (heps : 0<eps) :
    ∀ᶠZ : ℝ in atTop,
      |(Probe.principalScalar J Z (∑i∈J,ell i) fun i=>
        ∑P∈pool (RayQuotient.identityClass M H) S (a i) (b i) <| Z^ell i,
          W i (𝒩 P.val/Z^ell i)*𝒩 P.val^(-(5/6:ℝ)))⁻¹|≤Z^eps := by
  let d := eps/(J.card+1)
  have hd : 0<d := div_pos heps <| by positivity
  have hb : d*J.card≤eps := by
    dsimp [d]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<J.card+1)]
    nlinarith
  have hm : ∀ᶠZ : ℝ in atTop,∀i∈J,Z^(ell i/6-d)≤
      ∑P∈pool (RayQuotient.identityClass M H) S (a i) (b i) <| Z^ell i,
        W i (𝒩 P.val/Z^ell i)*𝒩 P.val^(-(5/6:ℝ)) := by
    apply Filter.eventually_all_finset J |>.mpr
    intro i hi
    exact ray_slot_subpower_lower M H hH S (W i) (a i) (b i) (ha i hi) (hab i hi)
      (hsupp i hi) (hW i hi) (hc i hi) (hp i hi) (hW0 i hi) (hWne i hi) (ell i) d (hell i hi) hd
  filter_upwards [hm,eventually_ge_atTop (1:ℝ)] with Z hmass hZ
  exact principalScalar_inverse_of_slot_bounds J ell _ Z d eps hZ hd.le hb hmass

end OAI.SevenEighths.ProbeRayNormalization

namespace OAI.SevenEighths.ProbeRaySlots
open scoped Classical
open PNT.AnnularPrimeMass

section
variable (C : Set HeckeIdeal) (S : HeckeIdeals)

lemma pool_sum_complex (a b x : ℝ) (f : HeckeIdeal→ℂ) :
    (∑P∈pool C S a b x,f P.val)=∑P∈annularPrimeIdeals C a b x\S,f P := by
  apply Finset.sum_bij fun P _=>P.val
  · intro P hP;exact Finset.mem_subtype.mp hP
  · grind
  · intro P hP
    exact ⟨⟨P,mem_annularPrimeIdeals C a b x P |>.mp (Finset.mem_sdiff.mp hP).1 |>.2.1⟩,Finset.mem_subtype.mpr hP,rfl⟩
  simp

theorem weighted_pool_eq_annular
    (W : ℝ→ℂ) (a b D : ℝ) (ha : 0<a) (_hab : a≤b) (hD : 0<D)
    (hW : Function.support W⊆Set.Ioo a b)
    (hS : ∀P∈S,𝒩 P≤a*D) (g : HeckeIdeal→ℂ) :
    (∑P∈pool C S a b D,W ((P.val.absNorm:ℝ)/D)*g P.val)=
      ∑P∈HeckePrimeAnnular.annulusSet b D |>.filter fun P=>Prime P ∧ P∈C,
        W (𝒩 P/D)*g P := by
  rw [pool_sum_complex C S a b D fun P=>W (𝒩 P/D)*g P]
  apply Finset.sum_subset <| by
    intro P hP
    have hp := mem_annularPrimeIdeals C a b D P |>.mp (Finset.mem_sdiff.mp hP).1
    apply Finset.mem_filter.mpr
    refine ⟨?_,hp.2.1,hp.1⟩
    apply ConcretePrimeRowBridge.mem_idealsUpTo.mpr
    refine ⟨Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hp.2.1.ne_zero,?_⟩
    apply hp.2.2.2.trans
    apply Nat.floor_mono
    nlinarith [le_max_right (1:ℝ) b]
  intro P hP hnot
  have hw : W (𝒩 P/D)=0 := by
    by_contra hn
    have hy := hW hn
    have hp := Finset.mem_filter.mp hP |>.2
    apply hnot
    apply Finset.mem_sdiff.mpr
    constructor
    · apply mem_annularPrimeIdeals C a b D P |>.mpr
      refine ⟨hp.2,hp.1,?_,?_⟩
      · apply Nat.floor_lt (mul_nonneg hD.le ha.le) |>.mpr
        have := lt_div_iff₀ hD |>.mp hy.1
        nlinarith
      · apply Nat.le_floor
        have := div_lt_iff₀ hD |>.mp hy.2
        nlinarith
    · intro hs
      have := hS P hs
      have := lt_div_iff₀ hD |>.mp hy.1
      linarith
  simp only [hw,zero_mul]

end

section
variable (M : HeckeIdeal) [NeZero M] [Finite <| HeckeFamily.O ⧸ M] (H : Subgroup (HeckeFamily.O ⧸ M)ˣ)
  (S : HeckeIdeals) (u : HeckeFamily.O) (W : ℝ→ℂ) (a b D : ℝ) (ha : 0<a) (hab : a≤b) (hD : 0<D)
  (hW : Function.support W⊆Set.Ioo a b) (hS : ∀P∈S,𝒩 P≤a*D) (z : ℂ)
include ha hab hD hW hS

theorem central_phase_eq_amplitude :
    (∑P∈pool (RayQuotient.identityClass M H) S a b D,
      W ((P.val.absNorm:ℝ)/D)*(P.val.absNorm:ℂ)^(z-1)*
        (-star (CanonicalRowCompletion.idealRowHom u P.val)))=
      -(D:ℂ)^(z-1/2)*HeckePrimeRow.canonicalPrimeAmplitude M H u W b D z := by
  have he := weighted_pool_eq_annular (RayQuotient.identityClass M H) S W a b D ha hab hD hW hS
    fun P=>(P.absNorm:ℂ)^(z-1)*(-star (CanonicalRowCompletion.idealRowHom u P))
  simp_rw [mul_assoc] at ⊢
  rw [he]
  unfold HeckePrimeRow.canonicalPrimeAmplitude
  rw [←mul_assoc,neg_mul,←Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr hD.ne']
  rw [show z-(1/2:ℂ) + -(1/2:ℂ)=z-1 by ring,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P hP
  have hn : (0:ℝ)<P.absNorm := by exact_mod_cast Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr (Finset.mem_filter.mp hP).2.1.ne_zero
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hn.le hD.le]
  have hd : (D:ℂ)^(z-1)≠0 := Complex.cpow_ne_zero_iff.mpr <| Or.inl <| Complex.ofReal_ne_zero.mpr hD.ne'
  field_simp
  simp only [starRingEnd_apply,Complex.ofReal_natCast]
  ring

theorem central_phase_norm :
    ‖∑P∈pool (RayQuotient.identityClass M H) S a b D,
      W ((P.val.absNorm:ℝ)/D)*(P.val.absNorm:ℂ)^(z-1)*
        (-star (CanonicalRowCompletion.idealRowHom u P.val))‖=
      D^(z.re-1/2)*‖HeckePrimeRow.canonicalPrimeAmplitude M H u W b D z‖ := by
  rw [central_phase_eq_amplitude M H S u W a b D ha hab hD hW hS z,
    norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hD]
  norm_num

end

theorem power_fixed_exclusions (S : HeckeIdeals) (a ellMin : ℝ) (ha : 0<a) (hmin : 0<ellMin)
    {ι : Type*} (ell : ι→ℝ) (hell : ∀j,ellMin≤ell j) :
    ∀ᶠZ : ℝ in Filter.atTop,∀j,∀P∈S,𝒩 P≤a*Z^ell j := by
  filter_upwards [(tendsto_rpow_atTop hmin |>.const_mul_atTop ha).eventually (Filter.eventually_ge_atTop <| ∑P∈S,𝒩 P),
    Filter.eventually_ge_atTop (1:ℝ)] with Z hnorm hZ j P hP
  exact le_trans
    (Finset.single_le_sum (fun Q _=>Nat.cast_nonneg _) hP)
    <| le_trans hnorm <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ <| hell j) ha.le

open scoped Topology
open HeckeFamily ProbePhysical CanonicalQuadraticSieve

theorem prime_coprime_of_norm_gt (η : Character) (P : PrimeIdeal)
    (hN : (η.modulus.absNorm:ℝ)<(P.val.absNorm:ℝ)) : IsCoprime P.val η.modulus := by
  apply Ideal.coprime_of_no_prime_ge
  intro J hPJ hηJ hJ
  have hmax := Ideal.isPrime_of_prime P.property |>.isMaximal P.property.ne_zero
  rw [←hmax.eq_of_le hJ.ne_top hPJ] at hηJ
  have hn := Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot)
    <| map_dvd Ideal.absNorm <| Ideal.dvd_iff_le.mpr hηJ
  exact not_le_of_gt hN <| by exact_mod_cast hn

theorem pool_supported (C : Set HeckeIdeal) (S : HeckeIdeals) (hS : SourceExclusions S)
    (a b x : ℝ) (P : PrimeIdeal) (hP : P∈pool C S a b x) : Supported P.val :=
  outside_prime_supported S hS.bad P (mem_pool C S a b x P |>.mp hP).2.2.2

open Filter

lemma annular_power_separation (a b r s : ℝ) (ha : 0<a) (hrs : r<s) :
    ∀ᶠZ : ℝ in atTop,b*Z^r<a*Z^s := by
  filter_upwards [(tendsto_rpow_atTop (show 0<s-r by linarith) |>.eventually <| eventually_gt_atTop <| b/a),eventually_gt_atTop (0:ℝ)] with Z hZ hZ0
  have ht : b<a*Z^(s-r) := by
    have h := div_lt_iff₀ ha |>.mp hZ
    nlinarith
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right ht <| Real.rpow_pos_of_pos hZ0 _) <| by rw [mul_assoc,←Real.rpow_add hZ0];congr 1;simp

section
variable {ι : Type*} [Fintype ι] (C : Set HeckeIdeal) (S : HeckeIdeals) (a b ell : ι→ℝ) (ha : ∀i,0<a i)
  (hab : ∀i,a i≤b i) (hell : Function.Injective ell)
include ha hab hell

theorem power_pools_eventually_disjoint :
    ∀ᶠZ : ℝ in atTop,∀i j, i≠j→Disjoint (pool C S (a i) (b i) <| Z^ell i)
      (pool C S (a j) (b j) <| Z^ell j) := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hij : i=j
  · exact Filter.Eventually.of_forall fun Z hn=>hn hij |>.elim
  rcases lt_or_gt_of_ne fun h=>hij <| hell h with hlt|hgt
  · filter_upwards [annular_power_separation (a j) (b i) (ell i) (ell j) (ha j) hlt,
      eventually_gt_atTop (0:ℝ)] with Z hsep hZ _
    apply Finset.disjoint_left.mpr
    intro P hPi hPj
    have hi := pool_norm_bounds C S (ha i).le (hab i) (Real.rpow_pos_of_pos hZ _) P hPi
    have hj := pool_norm_bounds C S (ha j).le (hab j) (Real.rpow_pos_of_pos hZ _) P hPj
    nlinarith
  · filter_upwards [annular_power_separation (a i) (b j) (ell j) (ell i) (ha i) hgt,
      eventually_gt_atTop (0:ℝ)] with Z hsep hZ _
    apply Finset.disjoint_left.mpr
    intro P hPi hPj
    have hi := pool_norm_bounds C S (ha i).le (hab i) (Real.rpow_pos_of_pos hZ _) P hPi
    have hj := pool_norm_bounds C S (ha j).le (hab j) (Real.rpow_pos_of_pos hZ _) P hPj
    nlinarith

theorem power_pool_tuples_eventually_injective :
    ∀ᶠZ : ℝ in atTop,∀P:(∀i,pool C S (a i) (b i) <| Z^ell i),
      Function.Injective fun i=>P i |>.val := by
  filter_upwards [power_pools_eventually_disjoint C S a b ell ha hab hell] with Z hZ P
  intro i j heq
  by_contra hn
  have hq := heq
  exact Finset.disjoint_left.mp (hZ i j hn) (P i).property <| by grind

end
open scoped ContDiff
open PrincipalSignalComparison ProbePrincipalResidueActual

theorem power_pool_thresholds {ι : Type*} [Fintype ι]
    (C : Set HeckeIdeal) (S : HeckeIdeals) (η : Character) (c d ellMin : ℝ)
    (hc : 0<c) (hd : c≤d) (hmin : 0<ellMin)
    (ell : ι→ℝ) (hell : ∀j,ellMin≤ell j) :
    ∀ᶠZ : ℝ in atTop,
      1≤Z ∧ 480≤c*Z^ellMin ∧ 1440*(c*Z^ellMin)^(-(7/8:ℝ))≤1 ∧
      (∀j,480≤c*Z^ell j ∧ (η.modulus.absNorm:ℝ)<c*Z^ell j) ∧
      (∀j,∀P∈pool C S c d <| Z^ell j,
        c*Z^ellMin≤(P.val.absNorm:ℝ) ∧ IsCoprime P.val η.modulus ∧ P.val∉S) := by
  have ht := tendsto_rpow_atTop hmin |>.const_mul_atTop hc
  have hs : Tendsto (fun Z : ℝ=>1440*(c*Z^ellMin)^(-(7/8:ℝ))) atTop <| nhds 0 := by
    simpa only [mul_zero,Function.comp_def] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/8) |>.comp ht |>.const_mul (1440:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop (480:ℝ)),
    ht.eventually (eventually_gt_atTop (η.modulus.absNorm:ℝ)),
    hs.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))] with Z hZ h480 hmod hsmall
  have hZ0 : 0<Z := by linarith
  have hmono (j : ι) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hZ <| hell j) hc.le
  refine ⟨hZ,h480,hsmall.le,fun j=>⟨h480.trans <| hmono j,hmod.trans_le <| hmono j⟩,?_⟩
  intro j P hP
  have hn := hmono j |>.trans_lt <| by simpa only [mul_comm] using pool_norm_bounds C S hc.le hd (Real.rpow_pos_of_pos hZ0 _) P hP |>.1
  exact ⟨hn.le,prime_coprime_of_norm_gt η P <| hmod.trans hn,(mem_pool C S c d _ P).mp hP |>.2.2.2⟩

variable (M : HeckeIdeal) [NeZero M]
variable (H : Subgroup (HeckeFamily.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
include hH

theorem power_ray_mass_and_normalizer {ι : Type*} [Fintype ι]
    (S : HeckeIdeals) (W : ι→ℝ→ℝ) (c d : ℝ) (hc : 0<c) (hd : c≤d)
    (hsupp : ∀j,Function.support (W j)⊆Set.Ioo c d)
    (hW : ∀j,ContDiff ℝ ∞ <| W j) (hcompact : ∀j,HasCompactSupport <| W j)
    (hp : ∀j,tsupport (W j)⊆Set.Ioi 0) (hW0 : ∀j y,0≤W j y) (hne : ∀j,W j≠0)
    (ell : ι→ℝ) (hell : ∀j,0<ell j) (eps : ℝ) (heps : 0<eps) :
    ∀ᶠZ : ℝ in atTop,
      let T := fun j=>pool (RayQuotient.identityClass M H) S c d <| Z^ell j
      (∀j,0<slotMass T (residueWeights W fun j=>Z^ell j) j) ∧
      |(Probe.principalScalar Finset.univ Z (∑j,ell j)
        <| slotMass T <| residueWeights W fun j=>Z^ell j)⁻¹|≤Z^eps := by
  have hm : ∀ᶠZ : ℝ in atTop,∀j,0<slotMass
      (fun j=>pool (RayQuotient.identityClass M H) S c d <| Z^ell j)
      (residueWeights W fun j=>Z^ell j) j := by
    apply Filter.eventually_all.mpr
    intro j
    exact tendsto_rpow_atTop (hell j) |>.eventually
      <| ray_pool_mass_eventually_positive M H hH S (W j) c d hc hd (hsupp j)
        (hW j) (hcompact j) (hp j) (hW0 j) <| hne j
  have hi := ProbeRayNormalization.ray_principalScalar_inverse_subpower M H hH Finset.univ S W
    (fun _=>c) (fun _=>d) ell (fun _ _=>hc) (fun _ _=>hd) (fun j _=>hsupp j)
    (fun j _=>hW j) (fun j _=>hcompact j) (fun j _=>hp j) (fun j _=>hW0 j) (fun j _=>hne j)
    (fun j _=>hell j) eps heps
  filter_upwards [hm,hi] with Z hmass hinv
  exact ⟨hmass,hinv⟩

end OAI.SevenEighths.ProbeRaySlots
