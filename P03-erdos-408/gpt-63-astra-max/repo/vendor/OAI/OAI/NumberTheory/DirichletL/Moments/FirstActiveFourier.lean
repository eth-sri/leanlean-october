module

public import OAI.NumberTheory.DirichletL.Detector.CalibrationCRT
public import OAI.NumberTheory.DirichletL.Moments.Smooth

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstMixed
open scoped Classical
open ActualEisensteinCubic CubicEisenstein CenteredMomentCommonSupport CenteredMomentFourier

theorem frequencyReduction_comp (d n M : Eis) (hd : d∣n) (hn : n∣M) (x : Residue M) :
    frequencyReduction d n hd (frequencyReduction n M hn x)=frequencyReduction d M (hd.trans hn) x := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem three_factor_mixed_fourier (a b c : Eis) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : IsCoprime a <| b*c) (hbc : IsCoprime b c)
    [Fintype <| Residue a] [Fintype <| Residue b] [Fintype <| Residue c]
    [Fintype <| Residue <| b*c] [Fintype <| Residue <| a*(b*c)]
    (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ) (G : Residue c → ℂ)
    (h : Residue <| a*(b*c)) :
    (∑ x : Residue (a*(b*c)),
      χa (frequencyReduction a (a*(b*c)) (dvd_mul_right _ _) x)*
      χb (frequencyReduction b (a*(b*c)) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) x)*
      G (frequencyReduction c (a*(b*c)) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) x)*
        quotientTrace (a*(b*c)) (mul_ne_zero ha <| mul_ne_zero hb hc) (h*x)) =
      χa (Ideal.Quotient.mk _ <| b*c)*χb (Ideal.Quotient.mk _ <| a*c)*
        residueGauss a ha χa (frequencyReduction a (a*(b*c)) (dvd_mul_right _ _) h)*
        residueGauss b hb χb (frequencyReduction b (a*(b*c)) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) h)*
        (∑ y : Residue c,G (Ideal.Quotient.mk _ (a*b)*y)*
          quotientTrace c hc (frequencyReduction c (a*(b*c)) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) h*y)) := by
  let F := fun y =>
    χb (frequencyReduction b (b*c) (dvd_mul_right _ _) y)*
      G (frequencyReduction c (b*c) (dvd_mul_left _ _) y)
  let h' := frequencyReduction (b*c) (a*(b*c)) (dvd_mul_left _ _) h
  have he (x : Residue <| a*(b*c)) :
      χa (frequencyReduction a (a*(b*c)) (dvd_mul_right _ _) x)*
        F (frequencyReduction (b*c) (a*(b*c)) (dvd_mul_left _ _) x) =
      χa (frequencyReduction a (a*(b*c)) (dvd_mul_right _ _) x)*
        χb (frequencyReduction b (a*(b*c)) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) x)*
        G (frequencyReduction c (a*(b*c)) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) x) := by
    dsimp only [F]
    rw [frequencyReduction_comp,frequencyReduction_comp]
    ring
  simp_rw [← he]
  rw [ProbePhysical.coprime_mixed_fourier a (b*c) ha (mul_ne_zero hb hc) habc χa F h]
  have hf (y : Residue <| b*c) : F (Ideal.Quotient.mk _ a*y)=
      χb (Ideal.Quotient.mk _ a)*
        (χb (frequencyReduction b (b*c) (dvd_mul_right _ _) y)*
          G (Ideal.Quotient.mk _ a*frequencyReduction c (b*c) (dvd_mul_left _ _) y)) := by
    simp only [F,map_mul,frequencyReduction_mk]
    ring
  simp_rw [hf,mul_assoc]
  rw [← Finset.mul_sum]
  have hh := ProbePhysical.coprime_mixed_fourier b c hb hc hbc χb
    (fun y => G <| Ideal.Quotient.mk _ a*y) h'
  simp only [mul_assoc] at hh
  rw [hh]
  simp only [h',frequencyReduction_comp,map_mul,mul_assoc]
  ring

end OAI.SevenEighths.CenteredMomentFirstMixed

namespace OAI.SevenEighths.CenteredMomentFirstReduced
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein EisensteinSchwartzPoisson
open CenteredMomentCommonSupport CenteredMomentFourier CenteredMomentActive

section
variable (a b r : Eis)

section
variable (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ) (G : Residue r → ℂ)

def tripleRow (z : Eis) : ℂ :=
  χa (Ideal.Quotient.mk _ z)*χb (Ideal.Quotient.mk _ z)*G (Ideal.Quotient.mk _ z)

def tripleResidue (x : Residue <| a*(b*r)) : ℂ :=
  χa (frequencyReduction a _ (dvd_mul_right _ _) x)*
    χb (frequencyReduction b _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) x)*
    G (frequencyReduction r _ (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) x)

@[simp] theorem tripleResidue_mk (z : Eis) :
    tripleResidue a b r χa χb G (Ideal.Quotient.mk _ z)=tripleRow a b r χa χb G z := rfl

theorem tripleRow_mul (hG : ∀ x y,G (x*y)=G x*G y) (x y : Eis) :
    tripleRow a b r χa χb G (x*y)=tripleRow a b r χa χb G x*tripleRow a b r χa χb G y := by
  simp only [tripleRow,map_mul,hG]
  ring

end

variable (ha : a≠0) (hb : b≠0) (hr : r≠0) (χa : MulChar (Residue a) ℂ)
  (χb : MulChar (Residue b) ℂ) (G : Residue r → ℂ)
include ha hb hr

def tripleFourier (h : Eis) : ℂ :=
  ∑' x : Residue (a*(b*r)),tripleResidue a b r χa χb G x*
    quotientTrace (a*(b*r)) (mul_ne_zero ha <| mul_ne_zero hb hr) (Ideal.Quotient.mk _ h*x)

variable (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
include hK

theorem tripleRow_radial_summable :
    Summable fun z : Eis => tripleRow a b r χa χb G z*W (‖eisEmbedding z‖^2/K) := by
  let := finite_quotient_span <| mul_ne_zero ha <| mul_ne_zero hb hr
  let : Fintype <| Residue <| a*(b*r) := Fintype.ofFinite _
  have hh := actual_eisenstein_periodic_summable (scaledRadialTest W K hK)
    (Ideal.Quotient.mk ⟮a*(b*r)⟯) <| tripleResidue a b r χa χb G
  simpa using hh

theorem tripleRow_poisson :
    (∑' z : Eis,tripleRow a b r χa χb G z*W (‖eisEmbedding z‖^2/K)) =
      ((K/‖eisEmbedding <| a*(b*r)‖^2:ℝ):ℂ)*∑' h : Eis,
        tripleFourier a b r ha hb hr χa χb G h*
          paperRadialFourier W (K*‖eisEmbedding h‖^2/‖eisEmbedding <| a*(b*r)‖^2) := by
  let := finite_quotient_span <| mul_ne_zero ha <| mul_ne_zero hb hr
  let : Fintype <| Residue <| a*(b*r) := Fintype.ofFinite _
  simpa only [tripleResidue_mk,tripleFourier,quotientTrace,tsum_fintype,Complex.real_smul] using (actual_radial_paper_poisson_trace W K hK (a*(b*r))
    (mul_ne_zero ha <| mul_ne_zero hb hr) <| tripleResidue a b r χa χb G)

end

theorem masked_triple_poisson {α : Type*} (P : α → EisIdeal)
    [∀ i,P i |>.IsMaximal] (hinj : Function.Injective P) (S : Finset α)
    (a b r : Eis) (ha : a≠0) (hb : b≠0) (hr : r≠0)
    (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ)
    (G : Residue r → ℂ) (hG : ∀ x y,G (x*y)=G x*G y)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    (∑' z : Eis,rowCoprimeMask P S z*tripleRow a b r χa χb G z*W (‖eisEmbedding z‖^2/K)) =
      ∑ E ∈ S.powerset,
        let e := primeSubsetGenerator P E
        let k := K/‖eisEmbedding e‖^2
        (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E,P i:ℂ)*tripleRow a b r χa χb G e*
          (((k/‖eisEmbedding <| a*(b*r)‖^2:ℝ):ℂ)*∑' h : Eis,
            tripleFourier a b r ha hb hr χa χb G h*
              paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding <| a*(b*r)‖^2)) := by
  rw [tsum_masked_radial_dilations P hinj S _ (tripleRow_mul a b r χa χb G hG) W K
    <| tripleRow_radial_summable a b r ha hb hr χa χb G W K hK]
  apply Finset.sum_congr rfl
  intro E hE
  rw [tripleRow_poisson a b r ha hb hr χa χb G W _ <| primeSubset_reducedScale_pos P E hK]

theorem principalSexticRow_mul {ι : Type*} [Fintype ι]
    (P : ι → EisIdeal) [∀ i,P i |>.IsMaximal]
    (hcop : Pairwise <| Function.onFun IsCoprime P) (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ P i)
    (j : ι → ℕ) (r : Eis) (hr : ⟮r⟯=∏ i,P i) (x y : Residue r) :
    principalSexticRow P hcop hg j r hr (x*y)=
      principalSexticRow P hcop hg j r hr x*principalSexticRow P hcop hg j r hr y := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul,principalSexticRow_mk P hcop hg j r hr <| x*y,
    principalSexticRow_mk P hcop hg j r hr x,principalSexticRow_mk P hcop hg j r hr y,
    finiteSexticRow_mul P hg j x y]

theorem common_residual_reduced_poisson {ι : Type*}
    (P : ι → EisIdeal) [∀ i,P i |>.IsMaximal] (hinj : Function.Injective P)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ P i) (hchar : ∀ i,ringChar (Eis ⧸ P i)≠2)
    (B : Finset ι) (c d : ι → ℕ) (hc : ∀ i∈B,c i≠0) (hd : ∀ i∈B,d i≠0)
    (a b : Eis) (ha : a≠0) (hb : b≠0)
    (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    let Q := fun i : activeSupport B c d => P i.val
    let hj := fun i : activeSupport B c d => netExponent (c i.val) <| d i.val
    let r := finitePrimeModulus Q
    let G := principalSexticRow Q (activePrimes_pairwise_coprime P hinj B c d)
      (fun i => hg i.val) hj r <| span_finitePrimeModulus Q
    (∑' z : Eis,χa (Ideal.Quotient.mk _ z)*χb (Ideal.Quotient.mk _ z)*
      (CanonicalRowCompletion.idealRowHom z (∏ i∈B,P i^c i)*
        star (CanonicalRowCompletion.idealRowHom z <| ∏ i∈B,P i^d i))*
      W (‖eisEmbedding z‖^2/K)) =
      ∑ E ∈ principalSupport B c d |>.powerset,
        let e := primeSubsetGenerator P E
        let k := K/‖eisEmbedding e‖^2
        (UniqueFactorizationMonoid.moebius <| ∏ i∈E,P i:ℂ)*tripleRow a b r χa χb G e*
          (((k/‖eisEmbedding <| a*(b*r)‖^2:ℝ):ℂ)*∑' h : Eis,
            tripleFourier a b r ha hb (finitePrimeModulus_ne_zero Q) χa χb G h*
              paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding <| a*(b*r)‖^2)) := by
  dsimp only
  rw [← masked_triple_poisson P hinj (principalSupport B c d) a b _ ha hb
    (finitePrimeModulus_ne_zero _) χa χb _
    (principalSexticRow_mul _ _ _ _ _ _) W K hK]
  apply tsum_congr
  intro z
  rw [common_ideal_pair_active P hg hchar B c d hc hd]
  simp only [tripleRow,principalSexticRow_mk (fun i : activeSupport B c d => P i.val)
    (activePrimes_pairwise_coprime P hinj B c d) (fun i => hg i.val)
    (fun i => netExponent (c i.val) <| d i.val) _ (span_finitePrimeModulus _) z]
  ring

end OAI.SevenEighths.CenteredMomentFirstReduced

namespace OAI.SevenEighths.CenteredMomentFirstActiveFourier
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein CenteredMomentCommonSupport
open CenteredMomentFourier CenteredMomentFirstMixed CenteredMomentFirstReduced

variable {ι : Type*} [Fintype ι] (P : ι → EisIdeal) [∀ i,P i |>.IsMaximal]
  (hcop : Pairwise <| Function.onFun IsCoprime P)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ P i) (hchar : ∀ i,ringChar (Eis ⧸ P i)≠2)
  (j : ι → ℕ) (hj0 : ∀ i,j i≠0) (hj6 : ∀ i,j i<6)
include hchar hj0 hj6

theorem shifted_active_fourier (v h : Eis) :
    let r := finitePrimeModulus P
    let G := principalSexticRow P hcop hg j r <| span_finitePrimeModulus P
    (∑' x : Residue r,G (Ideal.Quotient.mk _ v*x)*
      quotientTrace r (finitePrimeModulus_ne_zero P) (Ideal.Quotient.mk _ h*x)) =
      finiteSexticRow P hg j v*star (finiteSexticRow P hg j h)*canonicalGaussSum P hcop hg j := by
  dsimp only
  let := finite_quotient_span <| finitePrimeModulus_ne_zero P
  let : Fintype <| Residue <| finitePrimeModulus P := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq <| span_finitePrimeModulus P
  let := Fintype.ofEquiv (Residue <| finitePrimeModulus P) e.toEquiv
  let (i : ι) : Fintype <| Eis ⧸ P i := Fintype.ofFinite _
  rw [tsum_fintype]
  simp_rw [CenteredMomentFirstReduced.principalSexticRow_mul P hcop hg j
    (finitePrimeModulus P) <| span_finitePrimeModulus P,
    principalSexticRow_mk P hcop hg j (finitePrimeModulus P) <| span_finitePrimeModulus P,mul_assoc]
  rw [← Finset.mul_sum,canonical_principal_gauss_transform P hcop hg hchar j hj0 hj6,
    principalSexticRow_mk P hcop hg j (finitePrimeModulus P) <| span_finitePrimeModulus P]
  rfl

theorem tripleFourier_active (a b : Eis) (ha : a≠0) (hb : b≠0)
    (har : IsCoprime a <| b*finitePrimeModulus P) (hbr : IsCoprime b <| finitePrimeModulus P)
    (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ) (h : Eis) :
    let r := finitePrimeModulus P
    let G := principalSexticRow P hcop hg j r <| span_finitePrimeModulus P
    tripleFourier a b r ha hb (finitePrimeModulus_ne_zero P) χa χb G h =
      χa (Ideal.Quotient.mk _ <| b*r)*χb (Ideal.Quotient.mk _ <| a*r)*
        residueGauss a ha χa (Ideal.Quotient.mk _ h)*residueGauss b hb χb (Ideal.Quotient.mk _ h)*
        (finiteSexticRow P hg j (a*b)*star (finiteSexticRow P hg j h)*canonicalGaussSum P hcop hg j) := by
  dsimp only
  let := finite_quotient_span ha
  let := finite_quotient_span hb
  let := finite_quotient_span <| finitePrimeModulus_ne_zero P
  let := finite_quotient_span <| mul_ne_zero hb <| finitePrimeModulus_ne_zero P
  let := finite_quotient_span <| mul_ne_zero ha <| mul_ne_zero hb <| finitePrimeModulus_ne_zero P
  let : Fintype <| Residue a := Fintype.ofFinite _
  let : Fintype <| Residue b := Fintype.ofFinite _
  let : Fintype <| Residue <| finitePrimeModulus P := Fintype.ofFinite _
  let : Fintype <| Residue <| b*finitePrimeModulus P := Fintype.ofFinite _
  let : Fintype <| Residue <| a*(b*finitePrimeModulus P) := Fintype.ofFinite _
  unfold tripleFourier tripleResidue
  rw [tsum_fintype,three_factor_mixed_fourier a b (finitePrimeModulus P) ha hb
    (finitePrimeModulus_ne_zero P) har hbr]
  simp only [frequencyReduction_mk]
  have hs := shifted_active_fourier P hcop hg hchar j hj0 hj6 (a*b) h
  dsimp only at hs
  rw [tsum_fintype] at hs
  rw [hs]

end OAI.SevenEighths.CenteredMomentFirstActiveFourier
