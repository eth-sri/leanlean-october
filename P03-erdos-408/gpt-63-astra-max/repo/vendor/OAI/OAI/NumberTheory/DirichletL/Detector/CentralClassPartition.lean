module

public import OAI.NumberTheory.DirichletL.PrimeRows.CubeSlotExponent
public import OAI.NumberTheory.DirichletL.Detector.CentralMixedMargins
public import OAI.NumberTheory.DirichletL.Hecke.DetectorAmplitudeFirst
public import OAI.NumberTheory.DirichletL.Hecke.DetectorClassBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical Topology ContDiff
open Filter Set HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open ProbeRaySlots HeckeDetectorPhysicalSelection
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

omit [NeZero M] in
theorem classPoolOutside (S : HeckeIdeals) (N : ℕ) (c b : ℝ) (Y : Fin N→ℝ) :
    ∀j P,P∈pool (RayQuotient.identityClass M H) S c b (Y j) → P.val∉S :=
  fun j P hP=>(mem_pool _ S c b (Y j) P).mp hP |>.2.2.2

theorem actual_class_cube_arithmetic (N n : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss : ℝ)
    (he : 0<e) (he1 : e<1/1000) (heps : 0<eps) (hc : 0<c) (hcb : c≤b) (hA : 0≤A)
    (hR : 0≤R) (hdmin : 0<dmin) (hdmax : 0≤dmax) (hdRange : dmin≤dmax) (hrmin : 0<rmin)
    (hτ : 0<τ) (hε : 0<ε) (hκ : 0<κ) (hcost : 0≤cost) (hmesh : 0<mesh) (hδ : 0<δ)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε<rmin*mesh) (hmargin : 0<margin)
    (hheight : 2*τ<dmin*cost) (hloss : τ*(2+4*eps)<loss)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal)
    (ell : Fin N→ℝ) (hell : Function.Injective ell)
    (hello : ∀j,dmax*rmin≤ell j) (hellhi : ∀j,ell j≤dmin*R)
    (W : Fin N→ℝ→ℂ)
    (hWs : ∀j,Function.support (W j)⊆Ioo c b) (hW : ∀j,ContDiff ℝ ∞ <| W j) (hWB : ∀j t,‖W j t‖≤A)
    (hellsum : ∑j,ell j=1/6) :
    ∃C : ℝ,0<C ∧ ∀η : Character,∀ᶠ Z : ℝ in atTop,
      ∀d : ℝ,dmin≤d → d≤dmax → ∀(v a q D Rcount : ℝ),0≤v → 51/100≤a → a≤1 → 0≤D → ∀rows : Finset FreeRow,
      (∀u∈rows,u.val≠1 ∧ Z^δ≤rowNorm u ∧
        (calibrationForSet S hmax).residueMonoid u.val≠0 ∧ rowNorm u≤Z^(d-margin)) →
      (∀u∈rows,Z^v≤rowNorm u ∧ rowNorm u≤2*Z^v) →
      (rows.card:ℝ)≤D*(Z^d)^Rcount →
      ∀i : ℕ,i≤n →
      (∀u∈rows,detectorMaximum (sourceDetectorFamily S hS.prime η u <| rayCubeFamily M H hH u)
        (3*(i+1:ℕ)*Z^τ)<a+2*e) →
      let Y : Fin N→ℝ := fun j=>Z^ell j
      let T : Fin N→Finset ProbePhysical.PrimeIdeal := fun j=>pool (RayQuotient.identityClass M H) S c b <| Y j
      ∀t : HeightSpace,(|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ →
      (∀u∈rows,weightedMean Finset.univ (ell ·/d)
        (fun j=>HeckePrimeAmplitudeBins.amplitude (Y j) (a-1/2) mesh
          <| HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Y j) <| (17/50:ℂ)+t.1.2*Complex.I)=q) →
      ‖cubeArithmeticSum S hS hmax η rows T (classPoolOutside M H S N c b Y) W Y a e t‖≤
        C*D*(η.modulus.absNorm:ℝ)^(2*eps)*
          Z^(d*Rcount+v*(a-1/2+12*e+eps*(N+8)-17/50)+loss-2/75+q/6+mesh/6) := by
  obtain ⟨C,hC,hbound⟩ := actual_fixed_cube_prime_bound M H hH N n e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss
    he he1 heps hc hcb hA hR hdmin hdmax hdRange hrmin hτ hε hκ hcost hmesh hδ hbudget hgap hmargin hheight hloss
    S hS hfirst hmax ell hell hello hellhi W hWs hW hWB
  let AA := max 1 <| (2:ℝ)^(4/25+12*e+eps*(N+8))
  refine ⟨C*AA,mul_pos hC <| lt_of_lt_of_le zero_lt_one <| le_max_left _ _,?_⟩
  intro η
  filter_upwards [hbound η,eventually_ge_atTop (1:ℝ)] with Z hb hZ
  intro d hd hd' v a q D Rcount hv ha ha' hD rows hrows hnorm hcard i hi hbin
  dsimp only
  intro t ht hq
  have hZp := zero_lt_one.trans_le hZ
  have hd0 := hdmin.trans_le hd
  let Y := fun j=>Z^ell j
  let T := fun j=>pool (RayQuotient.identityClass M H) S c b <| Y j
  let z := (17/50:ℂ)+t.1.2*Complex.I
  let α := a-1/2+12*e+eps*(N+8)
  let F := fun u=>‖∑P:(∀j,T j),calibratedTupleValue S hS hmax η u (fun j=>P j |>.val)
    (fun j=>classPoolOutside M H S N c b Y j _ (P j).property) W Y
    (((a+16*e:ℝ):ℂ)+t.1.1*Complex.I) (((1-a-6*e:ℝ):ℂ)+t.2*Complex.I) z‖
  let E := C*(η.modulus.absNorm:ℝ)^(2*eps)*Z^loss*Z^(-2/75+q/6+mesh/6)
  have hE : 0≤E := by dsimp [E];positivity
  have hF (u : FreeRow) (hu : u∈rows) : F u≤E*rowNorm u^α := by
    rcases hrows u hu with ⟨hu1,hulo,hcal,huhi⟩
    have hh := hb d hd hd' u hu1 hulo hcal huhi a i hi ha ha' (hbin u hu) t ht
    dsimp only at hh
    let g : Fin N→ℝ := fun j=>HeckePrimeAmplitudeBins.amplitude (Y j) (a-1/2) mesh
      <| HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Y j) z
    have hp : (∏j,Y j^(-(4/25:ℝ)+g j+mesh))=Z^(-2/75+q/6+mesh/6) := by
      rw [show (∏j,Y j^(-(4/25:ℝ)+g j+mesh))=
        Z^(-(2/75:ℝ)+weightedMean Finset.univ (ell ·/d) g/6+mesh/6) from
        source_slot_product Finset.univ ell g Z d mesh hZp hd0.ne' hellsum,
        show weightedMean Finset.univ (ell ·/d) g=q from hq u hu]
      congr 1 ; ring
    have hh' := hh.2
    rw [hp] at hh'
    convert hh' using 1 ; dsimp [F,E,α,Y,z,g] ; ring
  have hh := dyadic_weighted_rows_card α (17/50) E (Z^v) (D*(Z^d)^Rcount) hE
    (Real.rpow_pos_of_pos hZp _) rows hcard hnorm F hF z <| by simp [z]
  have hsum : ‖cubeArithmeticSum S hS hmax η rows T (classPoolOutside M H S N c b Y) W Y a e t‖≤
      ∑u∈rows,‖frequencyWeight z ⟨u.val,u.property.1⟩‖*F u := by
    unfold cubeArithmeticSum
    exact norm_sum_le _ _ |>.trans_eq <| by apply Finset.sum_congr rfl;intro u hu;rw [norm_mul]
  have hAp : ProbeSelectedPrimeSums.annularPower 1 2 (α-17/50)≤AA :=
    annular_power_uniform _ _ <| by dsimp [α];linarith
  apply hsum.trans hh |>.trans
  have hpow : (Z^d)^Rcount*Z^loss*Z^(-2/75+q/6+mesh/6)*(Z^v)^(α-17/50)=
      Z^(d*Rcount+v*(a-1/2+12*e+eps*(N+8)-17/50)+loss-2/75+q/6+mesh/6) := by
    simp_rw [←Real.rpow_mul hZp.le]
    rw [←Real.rpow_add hZp,←Real.rpow_add hZp,←Real.rpow_add hZp]
    congr 1
    dsimp [α]
    ring
  calc
    _ ≤ D*(Z^d)^Rcount*E*AA*(Z^v)^(α-17/50) := by gcongr
    _ = _ := by
      dsimp [E]
      trans C*AA*D*(η.modulus.absNorm:ℝ)^(2*eps)*
          ((Z^d)^Rcount*Z^loss*Z^(-2/75+q/6+mesh/6)*(Z^v)^(α-17/50))
      · ring
      · rw [hpow]

end
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open HeckeDetectorAmplitudeFirst HeckeDetectorFiberPartition

lemma sum_amplitudeRows {Slot : Type*} (rows : Finset FreeRow) (slots : Finset Slot)
    (U cap mesh : ℝ) (hm : 0<mesh) (widths : Slot→ℝ) (Q : FreeRow→Slot→ℂ)
    (f : FreeRow→ℂ) :
    (∑u∈rows,f u)=∑bin : BinLabel slots cap mesh,
      ∑u∈amplitudeRows rows slots U cap mesh hm widths Q bin,f u := by
  exact Finset.sum_fiberwise_of_maps_to (by simp) f |>.symm

variable {N : ℕ} {Slot : Type*} (S : Finset <| Ideal O) (hS : SourceExclusions S)
  (hmax : ∀P∈S,P.IsMaximal) (η : Character) (rows : Finset FreeRow)
  (T : Fin N→Finset ProbePhysical.PrimeIdeal) (hT : ∀j P,P∈T j→P.val∉S) (W : Fin N→ℝ→ℂ)
  (Yp : Fin N→ℝ) (a e : ℝ) (t : HeightSpace) (slots : Finset Slot) (U cap mesh : ℝ) (hm : 0<mesh)
  (hcap : cap≤1/2) (widths : Slot→ℝ) (Q : FreeRow→Slot→ℂ)

lemma cubeArithmeticSum_amplitude_partition :
    cubeArithmeticSum S hS hmax η rows T hT W Yp a e t=
      ∑bin : BinLabel slots cap mesh,cubeArithmeticSum S hS hmax η
        (amplitudeRows rows slots U cap mesh hm widths Q bin) T hT W Yp a e t := by
  exact sum_amplitudeRows rows slots U cap mesh hm widths Q _

include hcap in
theorem cubeArithmeticSum_class_uniform (A : ℝ) (hA : 0≤A)
    (hclass : ∀bin : BinLabel slots cap mesh,
      (amplitudeRows rows slots U cap mesh hm widths Q bin).Nonempty →
      ‖cubeArithmeticSum S hS hmax η (amplitudeRows rows slots U cap mesh hm widths Q bin)
        T hT W Yp a e t‖≤A) :
    ‖cubeArithmeticSum S hS hmax η rows T hT W Yp a e t‖≤
      (HeckeDetectorClassBudget.alphabetBound mesh:ℝ)^slots.card*A := by
  rw [cubeArithmeticSum_amplitude_partition S hS hmax η rows T hT W Yp a e t slots U cap mesh hm widths Q]
  calc
    _ ≤ ∑bin : BinLabel slots cap mesh,A := by
      apply norm_sum_le _ _ |>.trans
      apply Finset.sum_le_sum
      intro bin _
      by_cases hn : (amplitudeRows rows slots U cap mesh hm widths Q bin).Nonempty
      · exact hclass bin hn
      · simpa only [Finset.not_nonempty_iff_eq_empty.mp hn,cubeArithmeticSum,Finset.sum_empty,norm_zero] using hA
    _ = (Fintype.card <| BinLabel slots cap mesh:ℝ)*A := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast HeckeDetectorClassBudget.bin_card_le slots cap mesh hcap hm

end OAI.SevenEighths.ProbeHighRowFamily
