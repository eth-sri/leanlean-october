module

public import OAI.NumberTheory.DirichletL.Moments.FirstMixed
public import OAI.NumberTheory.DirichletL.Moments.Active

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstReduced

open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein EisensteinSchwartzPoisson CenteredMomentCommonSupport CenteredMomentFourier CenteredMomentActive

local notation "O" => ActualEisensteinCubic.O

section
variable (a b r : O)

section
variable (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ) (G : Residue r → ℂ)

def tripleRow (z)  :=
  χa (Ideal.Quotient.mk _ z)*χb (Ideal.Quotient.mk _ z)*G (Ideal.Quotient.mk _ z)

def tripleResidue (x : Residue (a*(b*r)))  :=
  χa (frequencyReduction a _ (dvd_mul_right _ _) x)*
    χb (frequencyReduction b _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) x)*
    G (frequencyReduction r _ (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) x)

@[simp] theorem tripleResidue_mk (z : O) :
    tripleResidue a b r χa χb G (Ideal.Quotient.mk _ z)=tripleRow a b r χa χb G z := by
  simp only [tripleResidue,tripleRow,frequencyReduction_mk]

theorem tripleRow_mul
    (hG : ∀ x y,G (x*y)=G x*G y) (x y) :
    tripleRow a b r χa χb G (x*y)=tripleRow a b r χa χb G x*tripleRow a b r χa χb G y := by
  simp only [tripleRow,map_mul,hG]
  ring

end

def tripleFourier (ha : a≠0) (hb : b≠0) (hr : r≠0)
    (χa) (χb)
    (G) (h : O)  :=
  ∑' x : Residue (a*(b*r)),tripleResidue a b r χa χb G x*
    quotientTrace (a*(b*r)) (mul_ne_zero ha (mul_ne_zero hb hr)) (Ideal.Quotient.mk _ h*x)

end

theorem masked_triple_poisson {α } (P : α → Ideal O)
    [∀ i,(P i).IsMaximal] (hinj : Function.Injective P) (S)
    (a b r) (ha : a≠0) (hb : b≠0) (hr : r≠0)
    (χa) (χb)
    (G) (hG : ∀ x y,G (x*y)=G x*G y)
    (W : 𝓢(ℝ,ℂ)) (K) (hK : 0<K) :
    ∑' z : O,rowCoprimeMask P S z*tripleRow a b r χa χb G z*W (‖eisEmbedding z‖^2/K) =
      ∑ E ∈ S.powerset,
        let e := primeSubsetGenerator P E
        let k := K/‖eisEmbedding e‖^2
        UniqueFactorizationMonoid.moebius (∏ i ∈ E,P i) *tripleRow a b r χa χb G e*
          ((k/‖eisEmbedding (a*(b*r))‖^2:ℝ) *∑' h : O,
            tripleFourier a b r ha hb hr χa χb G h*
              paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding (a*(b*r))‖^2)) := by
  rw [tsum_masked_radial_dilations P hinj S _ (tripleRow_mul a b r χa χb G hG) W K
    (by
        let := finite_quotient_span (mul_ne_zero ha (mul_ne_zero hb hr))
        let : Fintype (Residue (a*(b*r))) := Fintype.ofFinite _
        simpa  using actual_eisenstein_periodic_summable (scaledRadialTest W K hK)
              (Ideal.Quotient.mk (Ideal.span {a*(b*r)})) (tripleResidue a b r χa χb G))]
  apply Finset.sum_congr rfl
  intro E hE
  rw [show ∑' z : O,tripleRow a b r χa χb G z*W (‖eisEmbedding z‖^2/(K / ‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.ActualEisensteinCubic.primeSubsetGenerator P E)‖ ^ 2)) = ((K / ‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.ActualEisensteinCubic.primeSubsetGenerator P E)‖ ^ 2 /‖eisEmbedding (a*(b*r))‖^2:ℝ):ℂ)*∑' h : O, tripleFourier a b r ha hb hr χa χb G h* paperRadialFourier W (K / ‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.ActualEisensteinCubic.primeSubsetGenerator P E)‖ ^ 2 *‖eisEmbedding h‖^2/‖eisEmbedding (a*(b*r))‖^2) by
      let := finite_quotient_span (mul_ne_zero ha (mul_ne_zero hb hr))
      let : Fintype (Residue (a*(b*r))) := Fintype.ofFinite _
      have hh := actual_radial_paper_poisson_trace W (K / ‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.ActualEisensteinCubic.primeSubsetGenerator P E)‖ ^ 2) (primeSubset_reducedScale_pos P E hK) (a*(b*r))
        (mul_ne_zero ha (mul_ne_zero hb hr)) (tripleResidue a b r χa χb G)
      simpa only [tripleResidue_mk,tripleFourier,quotientTrace,tsum_fintype,Complex.real_smul] using hh]

variable {ι : Type*}

theorem principalSexticRow_mul [Fintype ι]
    (P : ι → Ideal O) [∀ i,(P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P)) (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ P i)
    (j) (r) (hr : Ideal.span {r}=∏ i,P i) (x y : Residue r) :
    principalSexticRow P hcop hg j r hr (x*y)=
      principalSexticRow P hcop hg j r hr x*principalSexticRow P hcop hg j r hr y := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul,principalSexticRow_mk P hcop hg j r hr (x*y),
    principalSexticRow_mk P hcop hg j r hr x,principalSexticRow_mk P hcop hg j r hr y,
    finiteSexticRow_mul P hg j x y]

theorem common_residual_reduced_poisson
    (P : ι → Ideal O) [∀ i,(P i).IsMaximal] (hinj : Function.Injective P)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ P i) (hchar : ∀ i,ringChar (O ⧸ P i)≠2)
    (B) (c d) (hc : ∀ i∈B,c i≠0) (hd : ∀ i∈B,d i≠0)
    (a b) (ha : a≠0) (hb : b≠0)
    (χa) (χb)
    (W : 𝓢(ℝ,ℂ)) (K) (hK : 0<K) :
    let Q := fun i : activeSupport B c d => P i.val
    let hj := fun i : activeSupport B c d => netExponent (c i.val) (d i.val)
    let r := finitePrimeModulus Q
    let G := principalSexticRow Q (activePrimes_pairwise_coprime P hinj B c d)
      (fun i => hg i.val) hj r (span_finitePrimeModulus Q)
    ∑' z : O,χa (Ideal.Quotient.mk _ z)*χb (Ideal.Quotient.mk _ z)*
      (CanonicalRowCompletion.idealRowHom z (∏ i∈B,P i^c i)*
        star (CanonicalRowCompletion.idealRowHom z (∏ i∈B,P i^d i)))*
      W (‖eisEmbedding z‖^2/K) =
      ∑ E ∈ (principalSupport B c d).powerset,
        let e := primeSubsetGenerator P E
        let k := K/‖eisEmbedding e‖^2
        UniqueFactorizationMonoid.moebius (∏ i∈E,P i) *tripleRow a b r χa χb G e*
          ((k/‖eisEmbedding (a*(b*r))‖^2:ℝ) *∑' h : O,
            tripleFourier a b r ha hb (finitePrimeModulus_ne_zero Q) χa χb G h*
              paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding (a*(b*r))‖^2)) := by
  dsimp only
  rw [← masked_triple_poisson P hinj (principalSupport B c d) a b _ ha hb
    (finitePrimeModulus_ne_zero _) χa χb _
    (principalSexticRow_mul _ _ _ _ _ _) W K hK]
  apply tsum_congr
  intro z
  rw [common_ideal_pair_active P hg hchar B c d hc hd]
  simp only [tripleRow,principalSexticRow_mk (fun i : activeSupport B c d => P i.val)
    (activePrimes_pairwise_coprime P hinj B c d) (fun i => hg i.val)
    (fun i => netExponent (c i.val) (d i.val)) _ (span_finitePrimeModulus _) z]
  ring
