module

public import OAI.NumberTheory.DirichletL.Descent.DensityAssembly
public import OAI.NumberTheory.DirichletL.Descent.SecondCorrelatedCutoff

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section

theorem firstRootScale_rpow (Z : ℝ) (hZ : 0 < Z) (s : Fin 9 → ℝ) :
    firstRootScale (fun i => Z^s i) = Z^(s 3+s 4/2+s 5+s 7/2+s 8/2) := by
  have hs (x : ℝ) : Real.sqrt (Z^x) = Z^(x/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hZ.le]
    congr 1
    ring
  unfold firstRootScale
  rw [hs,hs,hs,← Real.rpow_add hZ,← Real.rpow_add hZ,← Real.rpow_add hZ,← Real.rpow_add hZ]

def firstKappa (M r ell V δ A B R : ℝ) : ℝ := M-2*r-2*ell-V-δ+A+B-R/2
def firstPhysicalHeight (M r ell V δ B j : ℝ) : ℝ := 2*r-2*B-M+4*ell+2*V+δ-j

def secondLambda (M r ell V δ A B j t g θ : ℝ) : ℝ :=
  firstPhysicalHeight M r ell V δ B j - θ - (r-A-B-t-g)

def secondCount (ell R j t g θ : ℝ) : ℝ := ell+R/2-j+t+g-θ
def secondFormalColumn (r A B t g v : ℝ) : ℝ := r-A-B-t-g-v
def secondFormalLabel (B θ v j : ℝ) : ℝ := B+θ+v+j

section
variable (Z : ℝ) (hZ : 0 < Z)
include hZ

theorem first_physical_scalar (M r ell V δ A₁ A₂ B R t h : ℝ) :
    Z^(-r-2*ell-V) * Z^M /
      firstRootScale (fun i => Z^![A₁,A₂,B,δ,R,t,h,r-A₁-B-t,r-A₂-B-t] i) =
    Z^((firstKappa M r ell V δ A₁ B R+firstKappa M r ell V δ A₂ B R)/2) := by
  rw [firstRootScale_rpow Z hZ,←Real.rpow_add hZ,←Real.rpow_sub hZ]
  congr 1
  norm_num [firstKappa]
  ring

theorem second_physical_scalar (M r ell V δ A B j t g θ v η τ : ℝ) :
    Z^(firstPhysicalHeight M r ell V δ B j+12*η+τ) /
      (Z^θ*Z^v*Z^secondFormalColumn r A B t g v) * Real.exp (6*(η*Real.log Z)) =
    Z^(secondLambda M r ell V δ A B j t g θ+18*η+τ) := by
  rw [show Real.exp (6*(η*Real.log Z)) = Z^(6*η) by
    rw [Real.rpow_def_of_pos hZ]
    congr 1
    ring,←Real.rpow_add hZ,←Real.rpow_add hZ,←Real.rpow_sub hZ,←Real.rpow_add hZ]
  congr 1
  unfold secondLambda secondFormalColumn
  ring

end

theorem physical_prefactor_identity (M r ell V δ A B R j t g θ v : ℝ) :
    firstKappa M r ell V δ A B R + secondLambda M r ell V δ A B j t g θ +
      secondCount ell R j t g θ +
      2*(secondFormalColumn r A B t g v+secondFormalLabel B θ v j) = r+3*ell+V := by
  unfold firstKappa secondLambda firstPhysicalHeight secondCount secondFormalColumn secondFormalLabel
  ring

theorem physical_step_energy_exponent (M r ell V δ A B R j t g θ v η τ π ε clip : ℝ)
    (hclip : clip ≤ 6*η) :
    firstKappa M r ell V δ A B R + secondLambda M r ell V δ A B j t g θ +
      secondCount ell R j t g θ +
      2*(secondFormalColumn r A B t g v+secondFormalLabel B θ v j+clip) +
      (9/2+18+11/2)*η+τ+π+ε ≤ r+3*ell+V+40*η+τ+π+ε :=
  step_energy_exponent (physical_prefactor_identity M r ell V δ A B R j t g θ v) hclip

end

section
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)

lemma first_whole_frequency_numeric (K P dn an cn a1 a2 sn tn hn L : ℝ)
    (hK : 0<K) (hP : 0<P) (hdn : 0<dn) (han : 0<an)
    (hcn : 0<cn) (ha1 : 0<a1) (ha2 : 0<a2)
    (hsn : 0<sn) (htn : 0<tn) (_hhn : 0≤hn) (hL : 0<L)
    (hS : a1*cn*sn≤L) (hT : a2*cn*tn≤L)
    (hratio : K/(dn*(sn*tn*an))*hn≤P) :
    hn≤L^2*an*dn/(K/P*a1*a2*cn^2) := by
  have hprod : sn*tn*(a1*a2*cn^2)≤L^2 := by
    nlinarith [(mul_le_mul hS hT (by positivity : 0≤a2*cn*tn) hL.le)]
  have hraw : K*hn≤P*(dn*(sn*tn*an)) := by
    rw [div_mul_eq_mul_div] at hratio
    exact div_le_iff₀ (by positivity) |>.mp hratio
  have hfull : K*hn*(a1*a2*cn^2)≤P*dn*an*L^2 := by
    have hh := mul_le_mul_of_nonneg_right hraw (by positivity : 0≤a1*a2*cn^2)
    have hh' := mul_le_mul_of_nonneg_left hprod (by positivity : 0≤P*dn*an)
    nlinarith [hh,hh']
  apply le_div_iff₀ (by positivity) |>.mpr
  convert div_le_div_of_nonneg_right hfull hP.le using 1 <;> field_simp

theorem first_ratio_actual_row {ι : Type*} [DecidableEq ι]
    (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
    (S N Q : Finset ι) (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (hv : ∀ i∈S,0<v₁ i+v₂ i)
    (hNQ : Disjoint N Q) (hNS : Disjoint N S) (hQS : Disjoint Q S)
    (common divisor : Finset ι) (f : EisIdeal) (h : Eis)
    (K P L B F : ℝ) (hK : 0<K) (hP : 0<P) (hL : 0<L) (hB : 0<B) (hF : 0<F)
    (hb₁ : ‖eisEmbedding <| primeProduct p S v₁‖^2≤B)
    (hb₂ : ‖eisEmbedding <| primeProduct p S v₂‖^2≤B)
    (hf : 𝒩 f≤F)
    (hcol₁ : ‖eisEmbedding <| aLabel p S ε₁‖^2*primeProductNorm p common*primeProductNorm p N≤L)
    (hcol₂ : ‖eisEmbedding <| aLabel p S ε₂‖^2*primeProductNorm p common*primeProductNorm p Q≤L)
    (hratio : K/(primeProductNorm p divisor *
      primeProductNorm p (N∪Q∪cubeActiveSupport S (fun i=>v₁ i+v₂ i) ε₁ ε₂))*‖eisEmbedding h‖^2≤P) :
    ‖eisEmbedding <| DescentWeightedCauchy.firstElementRowMap
      (dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂) (f,h)‖^2 ≤
    P*L^2*B^4*F^2*primeProductNorm p divisor /
      (K*primeProductNorm p common^2*‖eisEmbedding <| jLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂‖^2) := by
  let active := cubeActiveSupport S (fun i=>v₁ i+v₂ i) ε₁ ε₂
  let e := dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂
  let j := jLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂
  let a1 := aLabel p S ε₁
  let a2 := aLabel p S ε₂
  have hactive : active ⊆ S := Finset.filter_subset _ _
  have hnorm : primeProductNorm p (N∪Q∪active)=
      primeProductNorm p N*primeProductNorm p Q*primeProductNorm p active := by
    rw [primeProductNorm_union p (N∪Q) active <| Finset.disjoint_union_left.mpr
      ⟨hNS.mono_right hactive,hQS.mono_right hactive⟩,
      primeProductNorm_union p _ _ hNQ]
  change K/(primeProductNorm p divisor*primeProductNorm p (N∪Q∪active))*‖eisEmbedding h‖^2≤P at hratio
  rw [hnorm] at hratio
  have hpos (v : ι→ℕ) : 0<‖eisEmbedding <| primeProduct p S v‖^2 :=
    SecondPassIntegration.elementNorm_pos _ <| primeProduct_ne_zero p hp _ _
  have hfreq := first_whole_frequency_numeric K P (primeProductNorm p divisor)
    (primeProductNorm p active) (primeProductNorm p common) (‖eisEmbedding a1‖^2)
    (‖eisEmbedding a2‖^2) (primeProductNorm p N) (primeProductNorm p Q)
    (‖eisEmbedding h‖^2) L hK hP (primeProductNorm_pos p hp _) (primeProductNorm_pos p hp _)
    (primeProductNorm_pos p hp _) (hpos _) (hpos _) (primeProductNorm_pos p hp _)
    (primeProductNorm_pos p hp _) (sq_nonneg _) hL hcol₁ hcol₂ hratio
  have hnum := first_row_numeric_bound (primeProductNorm p active) (‖eisEmbedding e‖^2)
    (‖eisEmbedding j‖^2) (‖eisEmbedding a1‖^2) (‖eisEmbedding a2‖^2)
    (primeProductNorm p common) (primeProductNorm p divisor) (‖eisEmbedding h‖^2)
    (Ideal.absNorm f) L (K/P) B F (primeProductNorm_pos p hp _).le (sq_nonneg _)
    (hpos _) (hpos _) (hpos _) (primeProductNorm_pos p hp _) (primeProductNorm_pos p hp _).le
    (sq_nonneg _) (Nat.cast_nonneg _) hL (div_pos hK hP) hB hF (first_conductor_norm_bound p hp S v₁ v₂ ε₁ ε₂ hv B hB.le hb₁ hb₂) hfreq hf
  have hrow : ‖eisEmbedding <| DescentWeightedCauchy.firstElementRowMap e (f,h)‖^2 =
      ‖eisEmbedding h‖^2*𝒩 f^2*‖eisEmbedding e‖^2 := by
    simp only [DescentWeightedCauchy.firstElementRowMap,map_mul,map_pow,norm_mul,norm_pow,mul_pow]
    rw [show ‖eisEmbedding <| ConcretePrimeRowBridge.idealGenerator f‖^2=𝒩 f by
      rw [eisEmbedding_norm_sq_eq_absNorm_span,ConcretePrimeRowBridge.span_idealGenerator]]
  rw [hrow]
  apply hnum.trans_eq
  field_simp
  ring

theorem first_physical_row_scale_bound
    (Z M r ell V delta B j eta tau dn cn jn : ℝ) (hZ : 0<Z)
    (_hdn : 0≤dn) (hcn : 0<cn) (_hjn : 0<jn)
    (hd : dn≤Z^(delta+eta)) (hc : Z^(B-eta)≤cn) (hj : Z^(j-eta)≤jn) :
    Z^tau*(Z^(r+eta))^2*(Z^(ell+eta))^4*(Z^(V+eta))^2*dn /
      (Z^M*cn^2*jn) ≤ Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau) := by
  have hpow (x : ℝ) (n : ℕ) : (Z^x)^n=Z^(x*n) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le]
  calc
    _ ≤ Z^tau*(Z^(r+eta))^2*(Z^(ell+eta))^4*(Z^(V+eta))^2*Z^(delta+eta) /
        (Z^M*(Z^(B-eta))^2*Z^(j-eta)) := by
      gcongr
    _ = _ := by
      simp only [hpow,←Real.rpow_add hZ,←Real.rpow_sub hZ]
      congr 1
      unfold firstPhysicalHeight
      norm_num
      ring

section
variable {ι : Type*}

theorem first_ratio_canonical_row [DecidableEq ι]
    (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
    (S N Q : Finset ι) (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (hv : ∀ i∈S,0<v₁ i+v₂ i)
    (hNQ : Disjoint N Q) (hNS : Disjoint N S) (hQS : Disjoint Q S)
    (common divisor : Finset ι) (f : EisIdeal) (h : Eis)
    (Z M r ell V delta B j eta tau : ℝ) (hZ : 0<Z)
    (hb₁ : ‖eisEmbedding <| primeProduct p S v₁‖^2≤Z^(ell+eta))
    (hb₂ : ‖eisEmbedding <| primeProduct p S v₂‖^2≤Z^(ell+eta))
    (hf : 𝒩 f≤Z^(V+eta))
    (hd : primeProductNorm p divisor≤Z^(delta+eta))
    (hc : Z^(B-eta)≤primeProductNorm p common)
    (hj : Z^(j-eta)≤‖eisEmbedding <| jLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂‖^2)
    (hcol₁ : ‖eisEmbedding <| aLabel p S ε₁‖^2*primeProductNorm p common*primeProductNorm p N≤Z^(r+eta))
    (hcol₂ : ‖eisEmbedding <| aLabel p S ε₂‖^2*primeProductNorm p common*primeProductNorm p Q≤Z^(r+eta))
    (hratio : Z^M/(primeProductNorm p divisor *
      primeProductNorm p (N∪Q∪cubeActiveSupport S (fun i=>v₁ i+v₂ i) ε₁ ε₂))*‖eisEmbedding h‖^2≤Z^tau) :
    ‖eisEmbedding <| DescentWeightedCauchy.firstElementRowMap
      (dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂) (f,h)‖^2 ≤
      Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau) := by
  have hrow := first_ratio_actual_row p hp S N Q v₁ v₂ ε₁ ε₂ hv hNQ hNS hQS common divisor f h
    (Z^M) (Z^tau) (Z^(r+eta)) (Z^(ell+eta)) (Z^(V+eta))
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _)
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) hb₁ hb₂ hf hcol₁ hcol₂ hratio
  exact hrow.trans <| first_physical_row_scale_bound Z M r ell V delta B j eta tau
    (primeProductNorm p divisor) (primeProductNorm p common)
    (‖eisEmbedding <| jLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂‖^2) hZ
    (primeProductNorm_pos p hp _).le (primeProductNorm_pos p hp _)
    (SecondPassIntegration.elementNorm_pos _ <| primeProduct_ne_zero p hp _ _) hd hc hj

section
variable (p : ι→Eis)

def firstPhysicalMultiplier (S : Finset ι)
    (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool) (f : EisIdeal) : Eis :=
  ConcretePrimeRowBridge.idealGenerator f^2 * dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂

lemma firstPhysicalMultiplier_ne_zero (hp : ∀ i,p i≠0)
    [MaximalSpans p]
    (S : Finset ι) (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool) (f : EisIdeal) (hf : f≠0) :
    firstPhysicalMultiplier p S v₁ v₂ ε₁ ε₂ f≠0 :=
  mul_ne_zero (pow_ne_zero _ <| ConcretePrimeRowBridge.idealGenerator_ne_zero f hf)
    <| primeProduct_ne_zero p hp _ _

lemma firstPhysicalMultiplier_row (S : Finset ι)
    (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool) (f : EisIdeal) (h : Eis) :
    firstPhysicalMultiplier p S v₁ v₂ ε₁ ε₂ f*h =
      DescentWeightedCauchy.firstElementRowMap (dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂) (f,h) := by
  unfold firstPhysicalMultiplier DescentWeightedCauchy.firstElementRowMap
  ring

end

theorem first_physical_cutoff_raw_tail [DecidableEq ι]
    (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
    (S N Q : Finset ι) (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (hv : ∀ i∈S,0<v₁ i+v₂ i)
    (hNQ : Disjoint N Q) (hNS : Disjoint N S) (hQS : Disjoint Q S)
    (common divisor : Finset ι) (f : EisIdeal) (hf0 : f≠0) (h : Eis)
    (Z M r ell V delta B j eta tau : ℝ) (hZ : 0<Z)
    (hb₁ : ‖eisEmbedding <| primeProduct p S v₁‖^2≤Z^(ell+eta))
    (hb₂ : ‖eisEmbedding <| primeProduct p S v₂‖^2≤Z^(ell+eta))
    (hf : 𝒩 f≤Z^(V+eta))
    (hd : primeProductNorm p divisor≤Z^(delta+eta))
    (hc : Z^(B-eta)≤primeProductNorm p common)
    (hj : Z^(j-eta)≤‖eisEmbedding <| jLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂‖^2)
    (hcol₁ : ‖eisEmbedding <| aLabel p S ε₁‖^2*primeProductNorm p common*primeProductNorm p N≤Z^(r+eta))
    (hcol₂ : ‖eisEmbedding <| aLabel p S ε₂‖^2*primeProductNorm p common*primeProductNorm p Q≤Z^(r+eta))
    (hout : h∉childFrequencyBall (firstPhysicalMultiplier p S v₁ v₂ ε₁ ε₂ f)
      (Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau))) :
    Z^tau ≤ Z^M/(primeProductNorm p divisor *
      primeProductNorm p (N∪Q∪cubeActiveSupport S (fun i=>v₁ i+v₂ i) ε₁ ε₂))*‖eisEmbedding h‖^2 := by
  by_contra hbad
  have hrow := first_ratio_canonical_row p hp S N Q v₁ v₂ ε₁ ε₂ hv hNQ hNS hQS common divisor f h
    Z M r ell V delta B j eta tau hZ hb₁ hb₂ hf hd hc hj hcol₁ hcol₂ (lt_of_not_ge hbad).le
  apply hout
  apply mem_childFrequencyBall _ (firstPhysicalMultiplier_ne_zero p hp S v₁ v₂ ε₁ ε₂ f hf0) _ h |>.mpr
  simpa only [firstPhysicalMultiplier_row] using hrow

end
open scoped SchwartzMap

theorem full_first_physical_tail (order : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (Ct : ℝ),0<Ct ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
      (_hinj : Function.Injective <| spans p)
      (hcop : CoprimeSpans p)
      (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hchar : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool S common divisor : Finset ι) (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool),
      (∀ i∈S,0<v₁ i+v₂ i) → Disjoint pool S →
      ∀ (f : EisIdeal),f≠0 → ∀ (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ)
      (G₁ G₂ Z M r ell V delta B j eta tau : ℝ),0≤G₁ → 0≤G₂ → 0<Z →
      (∀ U∈pool.powerset,‖C₁ U‖≤G₁) → (∀ U∈pool.powerset,‖C₂ U‖≤G₂) →
      ‖eisEmbedding <| primeProduct p S v₁‖^2≤Z^(ell+eta) →
      ‖eisEmbedding <| primeProduct p S v₂‖^2≤Z^(ell+eta) →
      𝒩 f≤Z^(V+eta) → primeProductNorm p divisor≤Z^(delta+eta) →
      Z^(B-eta)≤primeProductNorm p common →
      Z^(j-eta)≤‖eisEmbedding <| jLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂‖^2 →
      (∀ N∈pool.powerset,C₁ N≠0 →
        ‖eisEmbedding <| aLabel p S ε₂‖^2*primeProductNorm p common*primeProductNorm p N≤Z^(r+eta)) →
      (∀ Q∈pool.powerset,C₂ Q≠0 →
        ‖eisEmbedding <| aLabel p S ε₁‖^2*primeProductNorm p common*primeProductNorm p Q≤Z^(r+eta)) →
      let U₁ := Z^(r+eta)/(‖eisEmbedding <| aLabel p S ε₂‖^2*primeProductNorm p common)
      let U₂ := Z^(r+eta)/(‖eisEmbedding <| aLabel p S ε₁‖^2*primeProductNorm p common)
      let active := cubeActiveSupport S (fun i=>v₁ i+v₂ i) ε₁ ε₂
      let slow := Z^M/(primeProductNorm p divisor*primeProductNorm p active*U₁*U₂)
      let T := childFrequencyBall (firstPhysicalMultiplier p S v₁ v₂ ε₁ ε₂ f)
        <| Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau)
      ‖∑' h : {h : Eis // h∉T},actualFirstKernel p hp hcop hg pool S (fun i=>v₁ i+v₂ i) ε₁ ε₂
        C₁ C₂ W (fun _=>1) (fun _=>1) 1 1 (Z^M)
        (primeSubsetGenerator (spans p) divisor) h.val‖ ≤
      128*U₁*(128*U₂)*(G₁*G₂*Z^M)*
        (Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W/(min 1 slow^2*(1+Z^tau)^order)) := by
  obtain ⟨s,Ct,hCt,hfull⟩ := full_first_supported_remainder order
  refine ⟨s,Ct,hCt,?_⟩
  intro ι _ p hp _ hinj hcop hg hchar pool S common divisor v₁ v₂ ε₁ ε₂ hv hpool f hf0
    C₁ C₂ W G₁ G₂ Z M r ell V delta B j eta tau hG₁ hG₂ hZ hC₁ hC₂ hb₁ hb₂ hf hd hc hj hcol₁ hcol₂
    U₁ U₂ active slow T
  have hA (ε : ι→Bool) : 0<‖eisEmbedding <| aLabel p S ε‖^2 :=
    SecondPassIntegration.elementNorm_pos _ <| primeProduct_ne_zero p hp _ _
  have hU₁ : 0<U₁ := div_pos (Real.rpow_pos_of_pos hZ _)
    <| mul_pos (hA ε₂) <| primeProductNorm_pos p hp _
  have hU₂ : 0<U₂ := div_pos (Real.rpow_pos_of_pos hZ _)
    <| mul_pos (hA ε₁) <| primeProductNorm_pos p hp _
  have hlog₁ (N : Finset ι) (hN : N∈pool.powerset) (hn : C₁ N≠0) : columnLog p 1 N≤Real.log U₁ := by
    unfold columnLog
    rw [div_one]
    apply Real.log_le_log <| primeProductNorm_pos p hp _
    apply le_div_iff₀ (mul_pos (hA ε₂) <| primeProductNorm_pos p hp _) |>.mpr
    simpa only [mul_comm] using hcol₁ N hN hn
  have hlog₂ (N : Finset ι) (hN : N∈pool.powerset) (hn : C₂ N≠0) : columnLog p 1 N≤Real.log U₂ := by
    unfold columnLog
    rw [div_one]
    apply Real.log_le_log <| primeProductNorm_pos p hp _
    apply le_div_iff₀ (mul_pos (hA ε₁) <| primeProductNorm_pos p hp _) |>.mpr
    simpa only [mul_comm] using hcol₂ N hN hn
  have hb := hfull p hp hinj hcop hg hchar pool S (fun i=>v₁ i+v₂ i) ε₁ ε₂ hpool C₁ C₂ W
    G₁ G₂ 1 1 (Z^M) (Z^tau) (Real.log U₁) (Real.log U₂) hG₁ hG₂ zero_lt_one zero_lt_one
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _).le hC₁ hC₂ hlog₁ hlog₂
    (primeSubsetGenerator (spans p) divisor) (primeSubsetGenerator_ne_zero _ _) T
    fun N hN Q hQ hNQ hn hq h hout=>by
      simpa only [primeSubsetGenerator_norm_eq_productNorm, Finset.union_comm] using
        first_physical_cutoff_raw_tail p hp S Q N v₁ v₂ ε₁ ε₂ hv hNQ.symm
          (hpool.mono_left <| Finset.mem_powerset.mp hQ) (hpool.mono_left <| Finset.mem_powerset.mp hN)
          common divisor f hf0 h Z M r ell V delta B j eta tau hZ hb₁ hb₂ hf hd hc hj
          (hcol₂ Q hQ hq) (hcol₁ N hN hn) hout
  simpa only [Real.exp_log hU₁,Real.exp_log hU₂,one_mul,primeSubsetGenerator_norm_eq_productNorm]
    using hb

end

section
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι]

theorem cube_whole_column_norm (p : ι→Eis) (b : CubeCoordinates ι) (hb : b.Admissible)
    (C N : Finset ι) (hC : Disjoint C b.support) (hN : Disjoint N <| b.support∪C)
    (negative : Bool) :
    primeProductNorm p ((if negative then b.rightDivisor else b.leftDivisor)∪C∪N) =
      ‖eisEmbedding <| aLabel p b.support <| if negative then b.rightBit else b.leftBit‖^2 *
        primeProductNorm p C * primeProductNorm p N := by
  have hd : (if negative then b.rightDivisor else b.leftDivisor) ⊆ b.support := by
    cases negative
    · exact hb.1
    · exact hb.2
  rw [primeProductNorm_union p _ _ <| hN.symm.mono_left <| Finset.union_subset_union hd <| Finset.Subset.refl C,
    primeProductNorm_union p _ _ <| hC.symm.mono_left hd]
  congr 2
  cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rw [CubeCoordinates.aLabel_left p b hb]; rfl
  · rw [CubeCoordinates.aLabel_right p b hb]; rfl

variable (p : ι→Eis) [MaximalSpans p]
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (b : CubeCoordinates ι) (C : Finset ι) (negative : Bool) (Ψ : Eis→*ℂ) (hΨ : ∀ u,‖Ψ u‖≤1)
  (m f : Eis) (H : Finset ι→ℂ) (N : Finset ι)

include hΨ in
theorem canonical_residual_norm :
    ‖canonicalCubeResidual p hg b C negative Ψ m f H N‖ ≤
      ‖H <| (if negative then b.rightDivisor else b.leftDivisor)∪C∪N‖ := by
  apply originalLabelColumn_core_norm_le <;> assumption

theorem canonical_residual_test_nonzero
    (hn : canonicalCubeResidual p hg b C negative Ψ m f H N≠0) :
    H ((if negative then b.rightDivisor else b.leftDivisor)∪C∪N)≠0 := originalLabelColumn_core_test_ne_zero p hg b.support b.leftBit b.rightBit negative
    Ψ m (∏i∈C,p i) f _ N hn

end
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

theorem primeProductNorm_union_le_mul {ι : Type*} [DecidableEq ι]
    (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p] (A U : Finset ι) :
    primeProductNorm p (A∪U)≤primeProductNorm p A*primeProductNorm p U := by
  rw [show A∪U=A∪(U\A) by ext i;simp only [Finset.mem_union,Finset.mem_sdiff];tauto,primeProductNorm_union p A (U\A) Finset.disjoint_sdiff]
  exact mul_le_mul_of_nonneg_left (primeProductNorm_mono p hp Finset.sdiff_subset)
    (primeProductNorm_pos p hp A).le

theorem whole_cube_marked_test_uniform (ε : ℝ) (hε : 0<ε) :
    ∃ Cm : ℝ,0<Cm ∧ ∀ {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
      (p : ι→Eis) (_hp : ∀ i,p i≠0) [MaximalSpans p]
      (_hcop : CoprimeSpans p)
      (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ),
      (slots : Set σ).PairwiseDisjoint lists → (∀ i∈slots,∀ k∈lists i,‖a i k‖≤1) →
      ∀ (extra : Finset ι) (test : Finset ι→ℂ) (E G L : ℝ),0≤E → 0≤G → 0≤L →
      primeProductNorm p extra≤E → (∀ U,‖test U‖≤G) →
      (∀ U,test U≠0→primeProductNorm p U≤L) →
      ∀ U,‖primeMark slots lists a (extra∪U)*test U‖≤Cm*(E*L)^ε*G := by
  obtain ⟨Cm,hCm,hmark⟩ := finite_primeMark_small_power ε hε
  refine ⟨Cm,hCm,?_⟩
  intro ι σ _ _ p hp _ hcop slots lists a hslots ha extra test E G L hE hG hL he hb hs U
  by_cases hz : test U=0
  · simp only [hz,mul_zero,norm_zero];positivity
  have hnorm :=
    primeProductNorm_union_le_mul p hp extra U |>.trans
      <| mul_le_mul he (hs U hz) (primeProductNorm_pos p hp U).le hE
  have hnorm0 := primeProductNorm_pos p hp (extra∪U) |>.le
  rw [norm_mul]
  exact le_trans (mul_le_mul (hmark p hp hcop slots lists a hslots ha _) (hb U) (norm_nonneg _) <| by positivity) <| by gcongr

open scoped SchwartzMap
open ConcreteTraceCRT (eisEmbedding)

theorem first_whole_cube_canonical_tail (ε : ℝ) (hε : 0<ε) (order : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (Ct Cm : ℝ),0<Ct ∧ 0<Cm ∧
    ∀ {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
      (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
      (_hinj : Function.Injective <| spans p)
      (hcop : CoprimeSpans p)
      (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hchar : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool : Finset ι) (b : CubeCoordinates ι),b.Admissible →
      ∀ (common divisor : Finset ι),Disjoint common b.support →
      ∀ (f : EisIdeal),f≠0 →
      ∀ (Ψ₁ Ψ₂ : Eis→*ℂ),(∀ u,‖Ψ₁ u‖≤1) → (∀ u,‖Ψ₂ u‖≤1) →
      ∀ (m₁ m₂ : Eis) (extra₁ extra₂ : Finset ι) (E : ℝ) (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ),
      0≤E → primeProductNorm p extra₁≤E → primeProductNorm p extra₂≤E →
      (slots : Set σ).PairwiseDisjoint lists → (∀ i∈slots,∀ k∈lists i,‖a i k‖≤1) →
      ∀ (test₁ test₂ : Finset ι→ℂ) (W : 𝒮ℂ)
      (G₁ G₂ Z M r ell V delta B j eta tau : ℝ),0≤G₁ → 0≤G₂ → 0<Z →
      (∀ U,‖test₁ U‖≤G₁) → (∀ U,‖test₂ U‖≤G₂) →
      (∀ U,test₁ U≠0 → primeProductNorm p U≤Z^(r+eta)) →
      (∀ U,test₂ U≠0 → primeProductNorm p U≤Z^(r+eta)) →
      ‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤Z^(ell+eta) →
      ‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤Z^(ell+eta) →
      𝒩 f≤Z^(V+eta) → primeProductNorm p divisor≤Z^(delta+eta) →
      Z^(B-eta)≤primeProductNorm p common →
      Z^(j-eta)≤‖eisEmbedding <| jLabel p b.support (fun i=>b.leftExponent i+b.rightExponent i)
        b.leftBit b.rightBit‖^2 →
      let residualPool := pool\(b.support∪common)
      let C₁ := canonicalCubeResidual p hg b common true Ψ₁ m₁ (ConcretePrimeRowBridge.idealGenerator f)
        fun U=>primeMark slots lists a (extra₁∪U)*test₁ U
      let C₂ := canonicalCubeResidual p hg b common false Ψ₂ m₂ (ConcretePrimeRowBridge.idealGenerator f)
        fun U=>primeMark slots lists a (extra₂∪U)*test₂ U
      let U₁ := Z^(r+eta)/(‖eisEmbedding <| aLabel p b.support b.rightBit‖^2*primeProductNorm p common)
      let U₂ := Z^(r+eta)/(‖eisEmbedding <| aLabel p b.support b.leftBit‖^2*primeProductNorm p common)
      let G₁' := Cm*(E*Z^(r+eta))^ε*G₁
      let G₂' := Cm*(E*Z^(r+eta))^ε*G₂
      let active := cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
      let slow := Z^M/(primeProductNorm p divisor*primeProductNorm p active*U₁*U₂)
      let T := childFrequencyBall (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit f)
        <| Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau)
      ‖∑' h : {h : Eis // h∉T},actualFirstKernel p hp hcop hg residualPool b.support
        (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit C₁ C₂ W
        (fun _=>1) (fun _=>1) 1 1 (Z^M)
        (primeSubsetGenerator (spans p) divisor) h.val‖ ≤
      128*U₁*(128*U₂)*(G₁'*G₂'*Z^M)*
        (Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W/(min 1 slow^2*(1+Z^tau)^order)) := by
  obtain ⟨s,Ct,hCt,htail⟩ := full_first_physical_tail order
  obtain ⟨Cm,hCm,hmark⟩ := whole_cube_marked_test_uniform ε hε
  refine ⟨s,Ct,Cm,hCt,hCm,?_⟩
  intro ι σ _ _ p hp _ hinj hcop hg hchar pool b hb common divisor hcommon f hf0 Ψ₁ Ψ₂ hΨ₁ hΨ₂
    m₁ m₂ extra₁ extra₂ E slots lists a hE he₁ he₂ hslots ha test₁ test₂ W G₁ G₂ Z M r ell V delta B j eta tau hG₁ hG₂ hZ
    htest₁ htest₂ hs₁ hs₂ hb₁ hb₂ hf hd hc hj residualPool C₁ C₂ U₁ U₂ G₁' G₂' active slow T
  have hdis : Disjoint residualPool <| b.support∪common := by
    apply Finset.disjoint_left.mpr
    intro i hi hi2
    exact Finset.mem_sdiff.mp hi |>.2 hi2
  apply htail p hp hinj hcop hg hchar residualPool b.support common divisor b.leftExponent b.rightExponent
    b.leftBit b.rightBit b.support_pos (hdis.mono_right Finset.subset_union_left) f hf0 C₁ C₂ W
    G₁' G₂' Z M r ell V delta B j eta tau (by positivity) (by positivity) hZ
  · intro N hN
    exact canonical_residual_norm p hg b common true Ψ₁ hΨ₁ m₁ _ _ N |>.trans
      <| hmark p hp hcop slots lists a hslots ha extra₁ test₁ E G₁ (Z^(r+eta)) hE hG₁
        (Real.rpow_pos_of_pos hZ _).le he₁ htest₁ hs₁ _
  · intro N hN
    exact canonical_residual_norm p hg b common false Ψ₂ hΨ₂ m₂ _ _ N |>.trans
      <| hmark p hp hcop slots lists a hslots ha extra₂ test₂ E G₂ (Z^(r+eta)) hE hG₂
        (Real.rpow_pos_of_pos hZ _).le he₂ htest₂ hs₂ _
  · exact hb₁
  · exact hb₂
  · exact hf
  · exact hd
  · exact hc
  · exact hj
  · intro N hN hn
    have hn' := hs₁ _ (mul_ne_zero_iff.mp <| canonical_residual_test_nonzero p hg b common true Ψ₁ m₁
      (ConcretePrimeRowBridge.idealGenerator f) _ N hn).2
    have he := cube_whole_column_norm p b hb common N hcommon
      (hdis.mono_left <| Finset.mem_powerset.mp hN) true
    exact he ▸ hn'
  · intro N hN hn
    have hn' := hs₂ _ (mul_ne_zero_iff.mp <| canonical_residual_test_nonzero p hg b common false Ψ₂ m₂
      (ConcretePrimeRowBridge.idealGenerator f) _ N hn).2
    have he := cube_whole_column_norm p b hb common N hcommon
      (hdis.mono_left <| Finset.mem_powerset.mp hN) false
    exact he ▸ hn'

end OAI.SevenEighths.InverseMoment
