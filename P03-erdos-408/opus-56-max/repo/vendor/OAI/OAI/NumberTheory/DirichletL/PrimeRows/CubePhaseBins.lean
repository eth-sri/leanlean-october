module

public import OAI.NumberTheory.DirichletL.Detector.RayPhaseBins
public import OAI.NumberTheory.DirichletL.PrimeRows.CubeScale

@[expose] public noncomputable section

namespace OAI

open Filter Set

open scoped ContDiff

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbeHighRowFamily HeckePrimeAmplitudeBins ProbeRaySlots

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem actual_phase_bins_on_cube (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (hmax : ∀P∈S,P.IsMaximal)
    (W) (A B) (hA : 0<A) (hAB : A≤B)
    (hWs : Function.support W⊆Ioo A B) (hW : ContDiff ℝ ∞ W)
    (R dmin dmax rmin τ ε e κ cost mesh δ ν : ℝ) (n)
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
        (HeckePrimeRay.twistedFamily M H hH (rawRow u).inverse)) (3*(i+1:ℕ)*Z^τ)<a+2*e →
    ∀(r : ℝ) (t : ProbeMellinBoundary.HeightSpace),rmin≤r → r≤R →
      (|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ →
    let z : ℂ := 17/50 +t.1.2*Complex.I
    let D := (Z^d)^r
    let Q := HeckePrimeRow.canonicalPrimeAmplitude M H u.val W B D z
    let g := amplitude D (a-1/2) mesh Q
    0≤g ∧ g≤a-1/2 ∧ g∈labels (a-1/2) mesh ∧
      ‖Q‖≤D^(g+mesh) ∧ (0<g → (Z^d)^(2*r*g)≤‖Q‖^2) ∧
      ‖∑P∈pool (RayQuotient.identityClass M H) S A B D,
        W (P.val.absNorm /D)* P.val.absNorm ^(z-1)*
          (-star (CanonicalRowCompletion.idealRowHom u.val P.val))‖≤D^(z.re-1/2+g+mesh) := by
  have hb := ProbeRayPhaseBins.actual_phase_bins M H hH S hS hbad W A B hA hAB hWs hW
    R dmin dmax rmin τ ε e κ cost mesh (33/50) (33/50) δ
    hR hdmin hdmax hrmin hτ hε he he' hκ hcost hmesh hδ hbudget hgap
  filter_upwards [hb, show ∀ᶠ Z : ℝ in atTop,∀i : ℕ,i≤n → ∀d : ℝ,dmin≤d → (3+(3*i+2:ℕ)*Z^τ)^2≤(Z^d)^cost by
      filter_upwards [HeckeDyadic.constant_absorbed_eventually
            ((3*n+5)^2) (dmin*cost-2*τ) (by linarith),eventually_ge_atTop 1] with Z hC hZ
      intro i hi d hd
      have hZp := zero_lt_one.trans_le hZ
      have hpow : 1≤Z^τ := Real.one_le_rpow hZ hτ.le
      have hi' : (i:ℝ)≤n := by exact_mod_cast hi
      have hx : 3+(3*i+2:ℕ)*Z^τ≤(3*(n:ℝ)+5)*Z^τ := by
        push_cast
        nlinarith
      calc
        _ ≤ ((3*(n:ℝ)+5)*Z^τ)^2 := by
          gcongr
        _ = (3*(n:ℝ)+5)^2*Z^(2*τ) := by
          rw [mul_pow]
          congr 1
          rw [←Real.rpow_two,←Real.rpow_mul hZp.le]
          congr 1
          ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hZp.le _)
        _ = Z^(dmin*cost) := by rw [←Real.rpow_add hZp];simp
        _ ≤ (Z^d)^cost := by
          rw [←Real.rpow_mul hZp.le]
          gcongr,
    show ∀ᶠ Z : ℝ in atTop,∀(u : FreeRow) (d : ℝ),rowNorm u≤Z^(d-ν) → (conductorConstant*M.absNorm*(Ideal.span {u.val}:Ideal O).absNorm:ℝ)≤Z^d by
        filter_upwards [HeckeDyadic.constant_absorbed_eventually
              (conductorConstant*M.absNorm) ν hν,eventually_gt_atTop 0] with Z hC hZ
        intro u d hu
        calc
          _ = _ := by simp [rowNorm]
          _ ≤ _ := mul_le_mul hC hu (by unfold rowNorm;positivity) (Real.rpow_nonneg hZ.le _)
          _ = _ := by rw [←Real.rpow_add hZ];simp,eventually_gt_atTop 0] with Z hb hh hc hZ
  intro d hd hd' hU hT η u hu hcal hrow a i hi ha ha' hbin r t hr hr' ht
  exact hb d hd hd' hU hT η u hu (calibration_nonzero_supported S hmax hbad u.val hcal) (hc u d hrow) a i ha ha' hbin r
        _ hr hr'
        (by norm_num) (by norm_num) (by simpa using (cube_buffered_heights t ((3*i+1:ℕ)*Z^τ) (Z^τ) i ht (Real.rpow_nonneg hZ.le _) (by
                push_cast
                nlinarith)).2.2) (hh i hi d hd)
