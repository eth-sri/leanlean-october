module

public import OAI.NumberTheory.DirichletL.Moments.FirstMixedAllowance
public import OAI.NumberTheory.DirichletL.Moments.CommonRadiusSaving

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstMixedCommonRadius
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CenteredMomentDescentLedger
open CenteredMomentFirstAmplificationChoice CenteredMomentAmplifiedRetainedRadius
open CenteredMomentSectorLocalization CenteredMomentCompleteCommon CenteredMomentCanonicalFirst
open CenteredMomentRankinRadical ActualEisensteinCubic CenteredMomentFirstMixedAllowance
open CenteredMomentCommonRadiusSaving

variable (η τ : Character) (m : Eis)

theorem column_saving_gates
    (I J : EisIdeal) (A : Finset <| CommonIndex I J) (Z : ℝ) (hZ : 1<Z)
    (hmod : τ.modulus=η.modulus*⟮m⟯*⟮(72:Eis)⟯*
      ⟮primeSubsetGenerator (fun P : CommonIndex I J => P.val) A*activeConductor I J⟯) :
    let c := Real.logb Z 𝒩 (commonPart I J)
    let d := Real.logb Z 𝒩 (commonPart J I)
    let q := Real.logb Z (τ.modulus.absNorm:ℝ)
    0≤c ∧ 0≤q ∧ 0≤extractedAllowance I J Z ∧
      3*c-5*d≤6*extractedAllowance I J Z+q := by
  dsimp only
  have hq := canonical_active_log_le η τ m I J A Z hZ hmod
  have hc : 0≤Real.logb Z 𝒩 (commonPart I J) := by
    apply Real.logb_nonneg hZ
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| commonPart_ne_zero I J
  have hm := le_max_left (3*Real.logb Z 𝒩 (commonPart I J)-
    5*Real.logb Z 𝒩 (commonPart J I)-
    Real.logb Z 𝒩 ⟮activeConductor I J⟯) (0:ℝ)
  refine ⟨hc,hq.1,?_,?_⟩
  · unfold extractedAllowance; positivity
  · unfold extractedAllowance; linarith [hq.2]

variable (I J E : EisIdeal) (_hI : Supported I) (_hJ : Supported J) (A : Finset <| CommonIndex I J)
  (K X Z j sigma delta reserve : ℝ) (hZ : 1<Z)
  (hmod : τ.modulus=η.modulus*⟮m⟯*⟮(72:Eis)⟯*
    ⟮primeSubsetGenerator (fun P : CommonIndex I J => P.val) A*activeConductor I J⟯)
include _hI _hJ hZ hmod

theorem actual_main_column_saving :
    let c := Real.logb Z 𝒩 (commonPart I J)
    let d := Real.logb Z 𝒩 (commonPart J I)
    let _p := Real.logb Z 𝒩 (commonRadical I J)
    let _R := Real.logb Z 𝒩 ⟮activeConductor I J⟯
    let K0 := nominalLog I J E K X Z
    2*c/3-4*sigma/3-5*(delta+reserve)/6≤
      firstSaving c (d+K0-j) 0 (Real.logb Z (τ.modulus.absNorm:ℝ)) 0
        (extractedAllowance I J Z)
        (Real.logb Z (mainCommonRadius Z d K0 c sigma delta reserve)-j) (sigma/3) := by
  dsimp only
  rw [main_radius_gain _ _ _ _ _ _ _ _ hZ]
  obtain ⟨hc,hq,hB,hallow⟩ := column_saving_gates η τ m I J A Z hZ hmod
  convert main_saving_lower _ _ (nominalLog I J E K X Z-j) _ _ sigma delta reserve
    hc hq hB hallow using 1
  congr 1
  ring

theorem actual_error_column_saving
    (M : EisIdeal) [NeZero M] (H : Subgroup (Eis ⧸ M)ˣ)
    (Sbad : EisIdeals) (hbad : fixedBadPrimes⊆Sbad)
    (p0 : Eis) (hp0 : p0∈CenteredMomentPrimeElements.elementPool
      (CenteredMomentPrimePool.primePool M H Sbad (1/2) 1 <| Z^(sigma/3)))
    (k : ℕ) (hk : k=1 ∨ k=6 ∨ k=7) :
    let c := Real.logb Z 𝒩 (commonPart I J)
    let d := Real.logb Z 𝒩 (commonPart J I)
    let _p := Real.logb Z 𝒩 (commonRadical I J)
    let _R := Real.logb Z 𝒩 ⟮activeConductor I J⟯
    let K0 := nominalLog I J E K X Z
    2*(c+errorRemoval p0 Z k)/3-3*sigma/2-5*(delta+reserve)/6≤
      firstSaving c (d+K0-j) (errorRemoval p0 Z k)
        (Real.logb Z (τ.modulus.absNorm:ℝ)) (errorMoving p0 Z k) (extractedAllowance I J Z)
        (Real.logb Z (errorCommonRadius Z d K0 c sigma delta reserve p0 k)-j) 0 := by
  dsimp only
  rw [error_radius_gain _ _ _ _ _ _ _ _ hZ]
  obtain ⟨hc,hq,hB,hallow⟩ := column_saving_gates η τ m I J A Z hZ hmod
  obtain ⟨hl,hu⟩ := pool_prime_log_range M H Sbad hbad Z sigma hZ p0 hp0
  unfold errorRemoval errorMoving
  convert error_saving_lower _ _ (nominalLog I J E K X Z-j) _ _ sigma delta reserve
    (Real.logb Z <| normValue p0) hc hq hB hallow hl hu k hk using 1
  congr 1
  ring

end OAI.SevenEighths.CenteredMomentFirstMixedCommonRadius

namespace OAI.SevenEighths.CenteredMomentFirstMixedNormalization
open scoped Classical
open CenteredMomentDescentLedger CenteredMomentSectorLocalization
open CenteredMomentAmplificationErrorEnergy CenteredMomentFirstAmplificationChoice

theorem exceptional_reference_identity (Z V C D NE NR K Q w wo B j g ell:ℝ)
    (hZ:1<Z)(hV:0<V)(hC:0<C)(hD:0<D)(hE:0<NE)(hR:0<NR)(hK:0<K)(hQ:0<Q):
    let c:=Real.logb Z C;
    let d:=Real.logb Z D;
    let q:=Real.logb Z Q;
    let K0:=Real.logb Z <| NE*NR*V^2/(K*C*D);
    let M:=Real.logb Z K+q-Real.logb Z NE-Real.logb Z NR;
    V/C*Z^(-wo)*(V/C/Z^w)^((1:ℝ)/3)*(Z^(j+g))^((5:ℝ)/6)*Z^(-ell)/
      (Q*(V/C)^2*Z^B)=
      Z^(Real.logb Z V-5*M/6-firstSaving c (d+K0-j) w q wo B g ell):=by
  have hzlog :=ne_of_gt <| Real.log_pos hZ
  dsimp only
  apply Real.log_injOn_pos
  · simp only [Set.mem_Ioi];positivity
  · simp only [Set.mem_Ioi];positivity
  · simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_rpow,Real.log_pow]
    unfold firstSaving Real.logb
    rw [Real.log_div,Real.log_mul,Real.log_mul,Real.log_pow,
      Real.log_mul,Real.log_mul] <;> try positivity
    field_simp
    ; ring

theorem actual_error_weight (p:Eis)(hp:p≠0)(Z:ℝ)(hZ:1<Z)(k:ℕ)
    (hk:k=1 ∨ k=6 ∨ k=7):
    localErrorCost p (k-1)≤Z^(-errorMoving p Z k):=by
  have hnpos :=normValue_pos p hp
  have he:Z^(-(Real.logb Z <| normValue p))=(normValue p)⁻¹:=by
    rw [Real.rpow_neg (zero_lt_one.trans hZ).le,
      Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hnpos]
  rcases hk with rfl|rfl|rfl
  · exact he.ge
  · norm_num only [Nat.reduceSub,localErrorCost,errorMoving,ite_true,neg_zero,Real.rpow_zero]
    change (1-(normValue p)⁻¹)^2≤1
    have hi :=inv_nonneg.mpr hnpos.le
    have hu :=inv_le_one_of_one_le₀ <| normValue_ge_one p hp
    nlinarith
  · exact he.ge

end OAI.SevenEighths.CenteredMomentFirstMixedNormalization
