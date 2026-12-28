module

public import OAI.NumberTheory.DirichletL.Detector.PrincipalPhysicalRemainder
public import OAI.NumberTheory.DirichletL.Detector.PrincipalResidueActual
public import OAI.NumberTheory.DirichletL.Detector.RayPoolThresholds

public section

namespace OAI

open Complex Filter

open scoped ContDiff

namespace SevenEighths.ProbePrincipalNormalized

open HeckeFamily ProbePhysical CompletedGauss PrincipalMellinResidues PrincipalSignalComparison ProbePrincipalResidueActual ProbeRaySlots

local notation "Id" => Ideal HeckeFamily.O

lemma normalized_error (A R F N : ℂ) (c d v)
    (hc : 0≤c) (hA : ‖A-R‖≤c) (hN : ‖N⁻¹‖≤v)
    (hR : ‖R/N-F‖≤d) : ‖A/N-F‖≤c*v+d := by
  calc
    _ = ‖(A-R)*N⁻¹+(R/N-F)‖ := by ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ c*v+d := by rw [norm_mul];gcongr

theorem actual_ray_principal_comparison {K }
    (M) [NeZero M] [Finite (HeckeFamily.O ⧸ M)]
    (H) (hH : RayOrthogonality.globalUnits M≤H)
    (η) (S : Finset Id) (hS : SourceExclusions S)
    (c d B ellMin) (hc : 0<c) (hd : c≤d) (hB : 0≤B) (hmin : 0<ellMin)
    (ell) (hell : ∀j,ellMin≤ell j) (hdis : Function.Injective ell)
    (hsum : ∑j,ell j =1/6)
    (W : Fin K→ℝ→ℝ) (hW : ∀j,ContDiff ℝ ∞ (W j))
    (hcompact : ∀j,HasCompactSupport (W j))
    (hsupp : ∀j,Function.support (W j)⊆Set.Ioo c d)
    (hWbounds : ∀j y,0≤W j y ∧ W j y≤B) (hne : ∀j,W j≠0)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hr0 : ∀y,(W0 y).im=0) (hr1 : ∀y,(W1 y).im=0)
    (hp0 : ∀y,0≤(W0 y).re) (hp1 : ∀y,0≤(W1 y).re) (hn0 : W0≠0) (hn1 : W1≠0)
    (e nu) (he : 0<e) (hehi : e≤1/1000) (hnu : 0<nu)
    (ha : 7/8<HeckeZeroSupremum.beta+e) (ha2 : HeckeZeroSupremum.beta+e≤2) :
    letI : NeZero (∏p∈S,p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in atTop,
      let T := fun j=>pool (RayQuotient.identityClass M H) S c d (Z^ ell j)
      let normer := sourceResidueConstant W0 W1 (∏p∈S,p)*
        (Probe.principalScalar Finset.univ Z (1/6)
          (slotMass T (residueWeights W (fun j=>Z^ ell j))) : ℂ)
      normer≠0 ∧
      ‖(∑P: ∀j,T j,(∏j,(W j ((Ideal.absNorm (P j).val.val:ℝ)/Z^ ell j):ℂ))*
        principalRowIntegral η S (fun j=>primaryGenerator (P j).val.val)
          W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z)/normer-
        HeckeSignal.signal (η.excludePrimes S hS.prime) (sourceCorrection η S) (-11/16) Z‖≤
      C*(Z^(HeckeZeroSupremum.beta-11/16-17/48000+nu)+
        Z^(HeckeZeroSupremum.beta-11/16+e- 7/8 *ellMin)) := by
  let : NeZero (∏p∈S,p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  obtain ⟨C0,hC0,hrem⟩ := ProbePrincipalPhysical.physical_principal_residue_remainder
    η S hS c d B hc hd hB W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 e he hehi ha ha2 (K:=K)
  obtain ⟨D,hD,hres⟩ := normalized_actual_window_residue S hS η ha ha2 (by linarith) (Finset.univ : Finset (Fin K))
  let cs := sourceResidueConstant W0 W1 (∏p∈S,p)
  let C := C0/e*‖cs⁻¹‖+D*c^(-(7/8:ℝ))+1
  refine ⟨C,by positivity,?_⟩
  have hpos (j : Fin K) : tsupport (W j)⊆Set.Ioi 0 := by
    apply subset_trans (closure_minimal (Set.Subset.trans (hsupp j) Set.Ioo_subset_Icc_self) isClosed_Icc)
    intro y hy; exact lt_of_lt_of_le hc hy.1
  filter_upwards [show ∀ᶠZ : ℝ in atTop, 1≤Z ∧ 480≤c*Z^ellMin ∧ 1440*(c*Z^ellMin)^(-(7/8:ℝ))≤1 ∧ (∀j,480≤c*Z^ ell j ∧ (η.modulus.absNorm:ℝ)<c*Z^ ell j) ∧ ∀j,∀P∈pool (RayQuotient.identityClass M H) S c d (Z^ ell j), c*Z^ellMin≤(P.val.absNorm:ℝ) ∧ IsCoprime P.val η.modulus ∧ P.val∉S by
      have ht := (tendsto_rpow_atTop hmin).const_mul_atTop hc
      filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop (480:ℝ)),
        ht.eventually (eventually_gt_atTop (η.modulus.absNorm:ℝ)),
        (show Tendsto (fun Z : ℝ=>1440*(c*Z^ellMin)^(-(7/8:ℝ))) atTop (nhds 0) by simpa  using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/8)).comp ht).const_mul (1440:ℝ)).eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))] with Z hZ h480 hmod hsmall
      have hmono (j : (Fin K)) : c*Z^ellMin≤c*Z^ ell j := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hZ (hell j)) hc.le
      refine ⟨hZ,h480,hsmall.le,fun j=>⟨h480.trans (hmono j),hmod.trans_le (hmono j)⟩,?_⟩
      intro j P hP
      have hp := pool_norm_bounds (RayQuotient.identityClass M H) S hc.le hd (Real.rpow_pos_of_pos (by linarith) _) P hP
      have hn : c*Z^ellMin<(P.val.absNorm:ℝ) := by grind
      exact ⟨hn.le,prime_coprime_of_norm_gt η P (hmod.trans hn),(mem_pool (RayQuotient.identityClass M H) S c d _ P).mp hP |>.2.2.2⟩,
    power_ray_mass_and_normalizer M H hH S W c d hc hd hsupp hW hcompact hpos
      (fun j y=>(hWbounds j y).1) hne ell (fun j=>hmin.trans_le (hell j)) nu hnu,
    power_pool_tuples_eventually_injective (RayQuotient.identityClass M H) S
      (fun _=>c) (fun _=>d) ell (fun _=>hc) (fun _=>hd) hdis] with Z hthreshold hmass htuple
  rcases hthreshold with ⟨hZ,h480,hsmall,hslot,hpool⟩
  have hZ0 : 0<Z := by linarith
  let T := fun j=>pool (RayQuotient.identityClass M H) S c d (Z^ ell j)
  let normer := cs* Probe.principalScalar Finset.univ Z (1/6)
    (slotMass T (residueWeights W (fun j=>Z^ ell j)))
  have hr := hres W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
    T W (fun j=>Z^ ell j) _ (Z^(23/48:ℝ)) Z h480 hsmall
    (fun j _ p _=>(hWbounds j _).1) (fun j _ p hp=>(hpool j p hp).1)
    (fun j _ p hp=>(hpool j p hp).2.1) (fun j _=>hmass.1 j) hZ
  refine ⟨hr.1,?_⟩
  have hraw := hrem ell hsum W hWbounds (fun j=>Set.Subset.trans (hsupp j) Set.Ioo_subset_Icc_self)
    T (fun j p hp=>(hpool j p hp).2.2) htuple Z hZ (fun j=>(hslot j).1) (fun j=>(hslot j).2)
  have hinv : ‖normer⁻¹‖≤‖cs⁻¹‖*Z^nu := by
    rw [mul_inv_rev,norm_mul,←Complex.ofReal_inv,norm_real]
    simpa only [hsum,Real.norm_eq_abs,mul_comm] using mul_le_mul_of_nonneg_left hmass.2 (norm_nonneg cs⁻¹)
  apply (normalized_error _ _ _ normer _ _ _ (by positivity) hraw hinv hr.2.2).trans
  rw [show C0/e*Z^(HeckeZeroSupremum.beta-11/16-17/48000) *(‖cs⁻¹‖*Z^nu)= C0/e*‖cs⁻¹‖ *Z^(HeckeZeroSupremum.beta-11/16-17/48000+nu) by
      rw [Real.rpow_add hZ0]
      ring,show D*Z^(HeckeZeroSupremum.beta+e-11/16)*(c*Z^ellMin)^(-(7/8:ℝ))= D*c^(-(7/8:ℝ)) *Z^(HeckeZeroSupremum.beta-11/16+e- 7/8 *ellMin) by
      rw [show (c*Z^ellMin)^(-(7/8:ℝ))=c^(-(7/8:ℝ))*Z^(-(7/8:ℝ)*ellMin) by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg hZ0.le _),←Real.rpow_mul hZ0.le]
          ring, show HeckeZeroSupremum.beta-11/16+e- 7/8 *ellMin=
        HeckeZeroSupremum.beta+e-11/16 + -(7/8:ℝ)*ellMin by ring,Real.rpow_add hZ0]
      ring]
  have h1 : C0/e*‖cs⁻¹‖≤C := by
    have : 0≤D*c^(-(7/8:ℝ)) := by positivity
    linarith
  have h2 : D*c^(-(7/8:ℝ))≤C := by
    have : 0≤C0/e*‖cs⁻¹‖ := by positivity
    linarith
  calc
    _ ≤ C*Z^(HeckeZeroSupremum.beta-11/16-17/48000+nu)+
        C*Z^(HeckeZeroSupremum.beta-11/16+e- 7/8 *ellMin) := by gcongr
    _ = _ := by ring
