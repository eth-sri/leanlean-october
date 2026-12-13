module

public import OAI.NumberTheory.DirichletL.PrimeRows.CubeCommonProfile
public import OAI.NumberTheory.DirichletL.Detector.RayPhaseBins
public import OAI.NumberTheory.DirichletL.Detector.CentralPrimeSum
public import OAI.NumberTheory.DirichletL.Hecke.DetectorInverseFiberCount

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical Topology
open Filter HeckeFamily HeckeInverseAmplification

theorem cube_height_budget_eventually (n : ℕ) (τ dmin cost : ℝ)
    (hτ : 0<τ) (hc : 0≤cost) (hgap : 2*τ<dmin*cost) :
    ∀ᶠ Z : ℝ in atTop,∀i : ℕ,i≤n → ∀d : ℝ,dmin≤d →
      (3+(3*i+2:ℕ)*Z^τ)^2≤(Z^d)^cost := by
  filter_upwards [(HeckeDyadic.constant_absorbed_eventually
    ((3*(n:ℝ)+5)^2) (dmin*cost-2*τ) <| by linarith),eventually_ge_atTop (1:ℝ)] with Z hC hZ
  intro i hi d hd
  have hZp := zero_lt_one.trans_le hZ
  have hpow := Real.one_le_rpow hZ hτ.le
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi
  have hx : 3+(3*i+2:ℕ)*Z^τ≤(3*(n:ℝ)+5)*Z^τ := by
    push_cast
    nlinarith
  calc
    _ ≤ ((3*(n:ℝ)+5)*Z^τ)^2 := by
      apply sq_le_sq₀ (by positivity) (by positivity) |>.mpr hx
    _ ≤ Z^(dmin*cost-2*τ)*Z^(2*τ) :=
      le_of_eq_of_le (by
      rw [mul_pow]
      congr 1
      rw [←Real.rpow_two,←Real.rpow_mul hZp.le]
      congr 1
      ring) <| mul_le_mul_of_nonneg_right hC <| Real.rpow_nonneg hZp.le _
    _ = Z^(dmin*cost) := by rw [←Real.rpow_add hZp];simp
    _ ≤ _ := by
      rw [←Real.rpow_mul hZp.le]
      gcongr

theorem ray_cube_conductor_eventually (M : HeckeIdeal) (ν : ℝ) (hν : 0<ν) :
    ∀ᶠ Z : ℝ in atTop,∀(u : FreeRow) (d : ℝ),rowNorm u≤Z^(d-ν) →
      (conductorConstant*M.absNorm*(⟮u.val⟯:HeckeIdeal).absNorm:ℝ)≤Z^d := by
  filter_upwards [(HeckeDyadic.constant_absorbed_eventually
    ((conductorConstant*M.absNorm:ℕ):ℝ) ν hν),eventually_gt_atTop (0:ℝ)] with Z hC hZ
  intro u d hu
  exact le_of_eq_of_le
    (by simp [rowNorm])
    <| le_of_le_of_eq
      (mul_le_mul hC hu (by unfold rowNorm;positivity) <| Real.rpow_nonneg hZ.le _)
      <| by rw [←Real.rpow_add hZ];simp

theorem cube_height_power_eventually (n : ℕ) (τ p loss : ℝ)
    (hτ : 0<τ) (hp : 0≤p) (hgap : τ*p<loss) :
    ∀ᶠ Z : ℝ in atTop,∀i : ℕ,i≤n → (3+(3*i+2:ℕ)*Z^τ)^p≤Z^loss := by
  filter_upwards [(HeckeDyadic.constant_absorbed_eventually ((3*(n:ℝ)+5)^p)
    (loss-τ*p) <| by linarith),eventually_ge_atTop (1:ℝ)] with Z hC hZ
  intro i hi
  have hZp := zero_lt_one.trans_le hZ
  have hpow := Real.one_le_rpow hZ hτ.le
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi
  have hx : 3+(3*i+2:ℕ)*Z^τ≤(3*(n:ℝ)+5)*Z^τ := by push_cast;nlinarith
  calc
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hx hp
    _ ≤ Z^(loss-τ*p)*Z^(τ*p) :=
      le_of_eq_of_le (by
      rw [Real.mul_rpow (by positivity) <| Real.rpow_nonneg hZp.le _,←Real.rpow_mul hZp.le]) <| mul_le_mul_of_nonneg_right hC <| Real.rpow_nonneg hZp.le _
    _ = _ := by rw [←Real.rpow_add hZp];simp

end

section
open scoped Classical Topology ContDiff
open Filter Set HeckeFamily HeckeInverseAmplification ProbeHighRowFamily HeckePrimeAmplitudeBins
open ProbeRaySlots
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem actual_phase_bins_on_cube (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (hmax : ∀P∈S,P.IsMaximal)
    (W : ℝ→ℂ) (A B : ℝ) (hA : 0<A) (hAB : A≤B)
    (hWs : Function.support W⊆Ioo A B) (hW : ContDiff ℝ ∞ W)
    (R dmin dmax rmin τ ε e κ cost mesh δ ν : ℝ) (n : ℕ)
    (hR : 0≤R) (hdmin : 0<dmin) (hdmax : 0≤dmax) (hrmin : 0<rmin)
    (hτ : 0<τ) (hε : 0<ε) (he : 0<e) (he' : e<1/1000)
    (hκ : 0<κ) (hcost : 0≤cost) (hmesh : 0<mesh) (hδ : 0<δ)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε<rmin*mesh) (hν : 0<ν) (hheight : 2*τ<dmin*cost) :
    ∀ᶠZ : ℝ in atTop,∀d : ℝ,dmin≤d → d≤dmax → 2≤Z^d → 2<Z^τ →
    ∀(η : Character) (u : FreeRow),Z^δ≤rowNorm u →
      (ProbePhysical.calibrationForSet S hmax).residueMonoid u.val≠0 →
      rowNorm u≤Z^(d-ν) →
    ∀(a : ℝ) (i : ℕ),i≤n → 51/100≤a → a≤1 →
      detectorMaximum (sourceDetectorFamily S hS η u
        <| HeckePrimeRay.twistedFamily M H hH (rawRow u).inverse) (3*(i+1:ℕ)*Z^τ)<a+2*e →
    ∀(r : ℝ) (t : ProbeMellinBoundary.HeightSpace),rmin≤r → r≤R →
      (|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ →
    let z : ℂ := (17/50:ℂ)+t.1.2*Complex.I
    let D := (Z^d)^r
    let Q := HeckePrimeRow.canonicalPrimeAmplitude M H u.val W B D z
    let g := amplitude D (a-1/2) mesh Q
    0≤g ∧ g≤a-1/2 ∧ g∈labels (a-1/2) mesh ∧
      ‖Q‖≤D^(g+mesh) ∧ (0<g → (Z^d)^(2*r*g)≤‖Q‖^2) ∧
      ‖∑P∈pool (RayQuotient.identityClass M H) S A B D,
        W ((P.val.absNorm:ℝ)/D)*(P.val.absNorm:ℂ)^(z-1)*
          (-star (CanonicalRowCompletion.idealRowHom u.val P.val))‖≤D^(z.re-1/2+g+mesh) := by
  have hb := ProbeRayPhaseBins.actual_phase_bins M H hH S hS hbad W A B hA hAB hWs hW
    R dmin dmax rmin τ ε e κ cost mesh (33/50) (33/50) δ
    hR hdmin hdmax hrmin hτ hε he he' hκ hcost hmesh hδ hbudget hgap
  filter_upwards [hb,cube_height_budget_eventually n τ dmin cost hτ hcost hheight,
    ray_cube_conductor_eventually M ν hν,eventually_gt_atTop (0:ℝ)] with Z hb hh hc hZ
  intro d hd hd' hU hT η u hu hcal hrow a i hi ha ha' hbin r t hr hr' ht
  have hs := calibration_nonzero_supported S hmax hbad u.val hcal
  have hfreq := cube_buffered_heights t ((3*i+1:ℕ)*Z^τ) (Z^τ) i ht (Real.rpow_nonneg hZ.le _) (by
    push_cast
    nlinarith) |>.2.2
  exact hb d hd hd' hU hT η u hu hs (hc u d hrow) a i ha ha' hbin r
    ((17/50:ℂ)+t.1.2*Complex.I) hr hr'
    (by norm_num) (by norm_num) (by simpa using hfreq) <| hh i hi d hd

end

section
open scoped Classical Topology ContDiff
open Filter Set HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open ProbeRaySlots ProbeCentralAllSlots HeckePrimeAmplitudeBins
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

omit [NeZero M] in
theorem poolOutside (S : HeckeIdeals) (N : ℕ) (c b : ℝ) (Y : Fin N→ℝ) :
    ∀j P,P∈pool (RayQuotient.identityClass M H) S c b (Y j) → P.val∉S :=
  fun j P hP=>(mem_pool _ S c b (Y j) P).mp hP |>.2.2.2

theorem actual_cube_prime_bound (N n : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss : ℝ)
    (he : 0<e) (he1 : e<1/1000) (heps : 0<eps) (hc : 0<c) (hcb : c≤b) (hA : 0≤A)
    (hR : 0≤R) (hdmin : 0<dmin) (hdmax : 0≤dmax) (hrmin : 0<rmin)
    (hτ : 0<τ) (hε : 0<ε) (hκ : 0<κ) (hcost : 0≤cost) (hmesh : 0<mesh) (hδ : 0<δ)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε<rmin*mesh) (hmargin : 0<margin)
    (hheight : 2*τ<dmin*cost) (hloss : τ*(2+4*eps)<loss)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal) (W : Fin N→ℝ→ℂ)
    (hWs : ∀j,Function.support (W j)⊆Ioo c b) (hW : ∀j,ContDiff ℝ ∞ <| W j) (hWB : ∀j t,‖W j t‖≤A) :
    ∃C : ℝ,0<C ∧ ∀η : Character,∀ᶠ Z : ℝ in atTop,
      ∀d : ℝ,dmin≤d → d≤dmax → ∀(u : FreeRow),u.val≠1 → Z^δ≤rowNorm u →
      (calibrationForSet S hmax).residueMonoid u.val≠0 → rowNorm u≤Z^(d-margin) →
      ∀(a : ℝ) (i : ℕ),i≤n → 51/100≤a → a≤1 →
      detectorMaximum (sourceDetectorFamily S hS.prime η u <| rayCubeFamily M H hH u)
        (3*(i+1:ℕ)*Z^τ)<a+2*e →
      ∀r : Fin N→ℝ,(∀j,rmin≤r j) → (∀j,r j≤R) →
      let Y : Fin N→ℝ := fun j=>(Z^d)^r j
      let T : Fin N→Finset ProbePhysical.PrimeIdeal := fun j=>pool (RayQuotient.identityClass M H) S c b <| Y j
      (∀j l,j≠l → Disjoint (T j) (T l)) →
      ∀t : HeightSpace,(|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ →
      let x : ℂ := ((a+16*e:ℝ):ℂ)+t.1.1*Complex.I
      let w : ℂ := ((1-a-6*e:ℝ):ℂ)+t.2*Complex.I
      let z : ℂ := (17/50:ℂ)+t.1.2*Complex.I
      let Q : Fin N→ℂ := fun j=>HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Y j) z
      let g : Fin N→ℝ := fun j=>amplitude (Y j) (a-1/2) mesh <| Q j
      (∀j,0≤g j ∧ g j≤a-1/2 ∧ g j∈labels (a-1/2) mesh ∧
        ‖Q j‖≤Y j^(g j+mesh) ∧ (0<g j → (Z^d)^(2*r j*g j)≤‖Q j‖^2)) ∧
      ‖∑P:(∀j,T j),calibratedTupleValue S hS hmax η u (fun j=>P j |>.val)
          (fun j=>poolOutside M H S N c b Y j (P j).val (P j).property) W Y x w z‖≤
        C*(η.modulus.absNorm:ℝ)^(2*eps)*rowNorm u^(a-1/2+12*e+eps*(N+8))*Z^loss*
          (∏j,Y j^(-(4/25:ℝ)+g j+mesh)) := by
  have hb (j : Fin N) := actual_phase_bins_on_cube M H hH S hS.prime hS.bad hmax (W j) c b hc hcb
    (hWs j) (hW j) R dmin dmax rmin τ ε e κ cost mesh δ margin n
    hR hdmin hdmax hrmin hτ hε he he1 hκ hcost hmesh hδ hbudget hgap hmargin hheight
  have hbAll := Filter.eventually_all.mpr hb
  obtain ⟨C,hC,hbound⟩ := ProbeCentralPrimeSum.actual_central_prime_sum N e eps c b A
    he he1 heps hc (hc.trans_le hcb) hA S hS hfirst hmax
  refine ⟨C,hC,?_⟩
  intro η
  filter_upwards [hbAll,central_pool_good_eventually η e c b dmin rmin he hc hcb hdmin hrmin,
    cube_height_power_eventually n τ (2+4*eps) loss hτ (by positivity) hloss,
    (HeckeDetectorDyadicGeometry.uniform_scale_threshold dmin 2 hdmin),source_cube_height_eventually τ hτ] with Z hb hg hheightZ hscaleZ hZ
  intro d hd hd' u hu hulo hcal huhi a i hi ha ha1 hbin r hr hr'
  dsimp only
  intro hdis t ht
  let Y := fun j=>(Z^d)^r j
  let T := fun j=>pool (RayQuotient.identityClass M H) S c b <| Y j
  let z := (17/50:ℂ)+t.1.2*Complex.I
  let g := fun j=>amplitude (Y j) (a-1/2) mesh
    <| HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Y j) z
  have hU := hscaleZ d hd
  have hUp : 0<Z^d := by linarith
  have hY (j : Fin N) : 1≤Y j := Real.one_le_rpow (by linarith) (hrmin.trans_le <| hr j).le
  have hYp (j : Fin N) : 0<Y j := zero_lt_one.trans_le <| hY j
  have hphase (j : Fin N) := hb j d hd hd' hU hZ.2 η u hulo hcal huhi a i hi ha ha1 hbin (r j) t (hr j) (hr' j) ht
  refine ⟨fun j=>⟨hphase j |>.1,hphase j |>.2.1,hphase j |>.2.2.1,hphase j |>.2.2.2.1,hphase j |>.2.2.2.2.1⟩,?_⟩
  let p := fun j=>Y j^(g j+mesh)
  have hp (j : Fin N) : 1≤p j := Real.one_le_rpow (hY j) <| by have := hphase j |>.1;linarith
  have hph (j : Fin N) : ‖phaseSlot u (T j) (W j) (Y j) z‖≤Y j^(-(4/25:ℝ))*p j := by
    have hj := hphase j |>.2.2.2.2.2
    have hsum : phaseSlot u (T j) (W j) (Y j) z=
        ∑P∈T j,W j ((P.val.absNorm:ℝ)/Y j)*(P.val.absNorm:ℂ)^(z-1)*
          (-star (CanonicalRowCompletion.idealRowHom u.val P.val)) :=
      Finset.sum_coe_sort (T j) fun P=>W j ((P.val.absNorm:ℝ)/Y j)*(P.val.absNorm:ℂ)^(z-1)*
        (-star (CanonicalRowCompletion.idealRowHom u.val P.val))
    have hj' : ‖phaseSlot u (T j) (W j) (Y j) z‖≤Y j^(-(4/25:ℝ)+g j+mesh) := by
      rw [hsum]
      convert hj using 1
      simp only [Y,g,z]
      congr 1
      norm_num
    apply hj'.trans_eq
    dsimp only [p]
    rw [←Real.rpow_add <| hYp j]
    congr 1
    ring
  have hgood (j : Fin N) (P : ProbePhysical.PrimeIdeal) (hP : P∈T j) := hg (RayQuotient.identityClass M H) S d (r j) hd (hr j) P hP
  have hfreq := cube_buffered_heights t ((3*i+1:ℕ)*Z^τ) (Z^τ) i ht
    (Real.rpow_nonneg (zero_le_one.trans hZ.1) _) <| by push_cast;linarith
  have hbound' := hbound u hu η (rayCubeFamily M H hH u) (Z^τ) a i hZ.2 ha ha1 hbin T
    (poolOutside M H S N c b Y) hdis (fun j P hP=>hgood j P hP |>.2.1)
    (fun j P hP=>hgood j P hP |>.2.2.1) (fun j P hP=>hgood j P hP |>.2.2.2)
    W Y hY (fun j=>hWs j |>.trans Ioo_subset_Icc_self) hWB
    (((a+16*e:ℝ):ℂ)+t.1.1*Complex.I) (((1-a-6*e:ℝ):ℂ)+t.2*Complex.I) z
    (by simp) (by simp) (by simp [z]) (by simpa using hfreq.1) (by simpa using hfreq.2.1) p hp hph
  have hprod : (∏j,Y j^(-(4/25:ℝ)))*(∏j,p j)=∏j,Y j^(-(4/25:ℝ)+g j+mesh) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    dsimp only [p]
    rw [←Real.rpow_add <| hYp j]
    congr 1
    ring
  calc
    _ ≤ C*(η.modulus.absNorm:ℝ)^(2*eps)*rowNorm u^(a-1/2+12*e+eps*(N+8))*
        (3+(3*i+2:ℕ)*Z^τ)^(2+4*eps)*((∏j,Y j^(-(4/25:ℝ)))*(∏j,p j)) := hbound'.trans_eq <| by ring
    _ ≤ C*(η.modulus.absNorm:ℝ)^(2*eps)*rowNorm u^(a-1/2+12*e+eps*(N+8))*Z^loss*
        ((∏j,Y j^(-(4/25:ℝ)))*(∏j,p j)) := by
      apply mul_le_mul_of_nonneg_right _ <| mul_nonneg
        (Finset.prod_nonneg fun j _=>Real.rpow_nonneg (hYp j).le _)
        <| Finset.prod_nonneg fun j _=>zero_le_one.trans <| hp j
      exact mul_le_mul_of_nonneg_left (hheightZ i hi) <| by unfold rowNorm;positivity
    _ = _ := by rw [hprod]

end

section
open scoped Classical Topology ContDiff
open Filter Set HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open ProbeRaySlots HeckePrimeAmplitudeBins
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

omit [NeZero M] in
theorem fixedPoolOutside (S : HeckeIdeals) (N : ℕ) (c b : ℝ) (Y : Fin N→ℝ) :
    ∀j P,P∈pool (RayQuotient.identityClass M H) S c b (Y j) → P.val∉S :=
  fun j P hP=>(mem_pool _ S c b (Y j) P).mp hP |>.2.2.2

theorem actual_fixed_cube_prime_bound (N n : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss : ℝ)
    (he : 0<e) (he1 : e<1/1000) (heps : 0<eps) (hc : 0<c) (hcb : c≤b) (hA : 0≤A)
    (hR : 0≤R) (hdmin : 0<dmin) (hdmax : 0≤dmax) (_hdRange : dmin≤dmax) (hrmin : 0<rmin)
    (hτ : 0<τ) (hε : 0<ε) (hκ : 0<κ) (hcost : 0≤cost) (hmesh : 0<mesh) (hδ : 0<δ)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε<rmin*mesh) (hmargin : 0<margin)
    (hheight : 2*τ<dmin*cost) (hloss : τ*(2+4*eps)<loss)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal)
    (ell : Fin N→ℝ) (hell : Function.Injective ell)
    (hello : ∀j,dmax*rmin≤ell j) (hellhi : ∀j,ell j≤dmin*R)
    (W : Fin N→ℝ→ℂ)
    (hWs : ∀j,Function.support (W j)⊆Ioo c b) (hW : ∀j,ContDiff ℝ ∞ <| W j) (hWB : ∀j t,‖W j t‖≤A) :
    ∃C : ℝ,0<C ∧ ∀η : Character,∀ᶠ Z : ℝ in atTop,
      ∀d : ℝ,dmin≤d → d≤dmax → ∀(u : FreeRow),u.val≠1 → Z^δ≤rowNorm u →
      (calibrationForSet S hmax).residueMonoid u.val≠0 → rowNorm u≤Z^(d-margin) →
      ∀(a : ℝ) (i : ℕ),i≤n → 51/100≤a → a≤1 →
      detectorMaximum (sourceDetectorFamily S hS.prime η u <| rayCubeFamily M H hH u)
        (3*(i+1:ℕ)*Z^τ)<a+2*e →
      let Y : Fin N→ℝ := fun j=>Z^ell j
      let T : Fin N→Finset ProbePhysical.PrimeIdeal := fun j=>pool (RayQuotient.identityClass M H) S c b <| Y j
      ∀t : HeightSpace,(|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ →
      let x : ℂ := ((a+16*e:ℝ):ℂ)+t.1.1*Complex.I
      let w : ℂ := ((1-a-6*e:ℝ):ℂ)+t.2*Complex.I
      let z : ℂ := (17/50:ℂ)+t.1.2*Complex.I
      let Q : Fin N→ℂ := fun j=>HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Y j) z
      let g : Fin N→ℝ := fun j=>amplitude (Y j) (a-1/2) mesh <| Q j
      (∀j,0≤g j ∧ g j≤a-1/2 ∧ g j∈labels (a-1/2) mesh ∧
        ‖Q j‖≤Y j^(g j+mesh) ∧ (0<g j → (Z^d)^(2*(ell j/d)*g j)≤‖Q j‖^2)) ∧
      ‖∑P:(∀j,T j),calibratedTupleValue S hS hmax η u (fun j=>P j |>.val)
          (fun j=>fixedPoolOutside M H S N c b Y j (P j).val (P j).property) W Y x w z‖≤
        C*(η.modulus.absNorm:ℝ)^(2*eps)*rowNorm u^(a-1/2+12*e+eps*(N+8))*Z^loss*
          (∏j,Y j^(-(4/25:ℝ)+g j+mesh)) := by
  obtain ⟨C,hC,hbound⟩ := actual_cube_prime_bound M H hH N n e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss
    he he1 heps hc hcb hA hR hdmin hdmax hrmin hτ hε hκ hcost hmesh hδ hbudget hgap hmargin hheight hloss
    S hS hfirst hmax W hWs hW hWB
  have hdj := power_pools_eventually_disjoint (RayQuotient.identityClass M H) S
    (fun _ : Fin N=>c) (fun _=>b) ell (fun _=>hc) (fun _=>hcb) hell
  refine ⟨C,hC,?_⟩
  intro η
  filter_upwards [hbound η,hdj,eventually_ge_atTop (1:ℝ)] with Z hbound hdis hZ
  intro d hd hd' u hu hulo hcal huhi a i hi ha ha1 hbin
  dsimp only
  intro t ht
  have hd0 := hdmin.trans_le hd
  have hZp := zero_lt_one.trans_le hZ
  have hr (j : Fin N) : rmin≤ell j/d := by
    apply le_div_iff₀ hd0 |>.mpr
    exact (by nlinarith [mul_le_mul_of_nonneg_right hd' hrmin.le] : rmin*d≤dmax*rmin).trans <| hello j
  have hr' (j : Fin N) : ell j/d≤R := by
    apply div_le_iff₀ hd0 |>.mpr
    exact hellhi j |>.trans <| by nlinarith [mul_le_mul_of_nonneg_right hd hR]
  have heq (j : Fin N) : (Z^d)^(ell j/d)=Z^ell j := by
    rw [←Real.rpow_mul hZp.le,mul_div_cancel₀ _ hd0.ne']
  have hb := hbound d hd hd' u hu hulo hcal huhi a i hi ha ha1 hbin (ell ·/d) hr hr'
  rw [funext heq] at hb
  exact hb hdis t ht

end
open scoped Classical
open HeckeDetectorPhysicalSelection

variable {Slot : Type*} (slots : Finset Slot)

lemma source_slot_length_sum (ell : Slot→ℝ)
    (d : ℝ) (hell : ∑j∈slots,ell j=1/6) :
    (∑j∈slots,ell j/d)=1/(6*d) := by
  rw [←Finset.sum_div,hell]
  ring

variable (ell g : Slot→ℝ)

lemma source_slot_weightedMean (d : ℝ) (hd : d≠0) (hell : ∑j∈slots,ell j=1/6) :
    weightedMean slots (ell ·/d) g=6*(∑j∈slots,ell j*g j) := by
  unfold weightedMean
  simp_rw [div_mul_eq_mul_div]
  rw [←Finset.sum_div,←Finset.sum_div,hell]
  field_simp

lemma source_slot_product
    (Z d mesh : ℝ) (hZ : 0<Z) (hd : d≠0) (hell : ∑j∈slots,ell j=1/6) :
    (∏j∈slots,(Z^ell j)^(-(4/25:ℝ)+g j+mesh))=
      Z^(-(2/75:ℝ)+weightedMean slots (ell ·/d) g/6+mesh/6) := by
  simp_rw [←Real.rpow_mul hZ.le]
  rw [←Real.rpow_sum_of_pos hZ]
  congr 1
  rw [source_slot_weightedMean slots ell g d hd hell]
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [←Finset.sum_mul,←Finset.sum_mul,hell]
  ring

end OAI.SevenEighths.ProbeHighRowFamily
