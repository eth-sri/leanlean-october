module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedOriginalRow
public import OAI.NumberTheory.DirichletL.Descent.HybridBound

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical SchwartzMap ContDiff
open MeasureTheory ActualEisensteinCubic CanonicalRowCompletion CanonicalCubeSeparation
open JointLogSeparation FirstPassCubeLabels SecondPassArithmetic
variable {ι : Type*} [DecidableEq ι]
  (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem varyingReopenedRow_integrand
    (pool : Finset ι) (Q : Finset (ι →₀ ℕ)) (β : (ι →₀ ℕ) → ℂ)
    (Ψ : Eis →* ℂ) (m f z : Eis) (H : (ι→₀ℕ)→Finset ι → ℂ) :
    varyingReopenedRow p hp hcop hg pool Q β Ψ m f H z =
      ∑ v ∈ Q, ∑ T ∈ pool.powerset,
        β v * (multiplicityRow (spans p) hg pool v z ^ 3 *
          canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _ => 1) T *
          finiteSquarefreeRow (spans p) hg T z) * H v T := by
  unfold varyingReopenedRow
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro T hT
  simp only [canonicalSourceCoefficient]
  ring

theorem varying_canonical_bin_separation
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (V : 𝒮ℂ) (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (pool : Finset ι) (Q : Finset (ι →₀ ℕ)) (β : (ι →₀ ℕ) → ℂ)
    (n : (ι →₀ ℕ) → ℝ) (mark : (ι→₀ℕ)→Finset ι→ℂ) (Ψ : Eis →* ℂ) (m f z : Eis) (B ell X : ℝ)
    (hB : 0 < B) (hell : 0 < ell) (hX : X = B^3*ell)
    (hn : ∀ v ∈ Q, B ≤ n v) (hn' : ∀ v ∈ Q, n v ≤ Real.exp 1*B) :
    (∑ v ∈ Q, β v * (n v : ℂ)⁻¹ * (Real.sqrt <| X/n v^3 : ℂ)⁻¹ *
      multiplicityRow (spans p) hg pool v z ^ 3 *
      fixedChildRow p hp hcop hg pool Ψ m
        (fun T => mark v T*W (primeProductNorm p T/(X/n v^3))) f z) =
      ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, reopeningCoefficient W a b ha hs hW ξ *
          varyingReopenedRow p hp hcop hg pool Q
            (separatedCubeCoefficient β n B ξ) Ψ m f
            (fun v T => mark v T*frequencyTwist V ξ (columnLog p ell T)) z := by
  let A : (ι →₀ ℕ) → Finset ι → ℂ := fun v T =>
    multiplicityRow (spans p) hg pool v z ^ 3 *
      canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _ => 1) T *
      finiteSquarefreeRow (spans p) hg T z*mark v T
  calc
    _ = ∑ v ∈ Q, ∑ T ∈ pool.powerset, β v * A v T *
        ((n v : ℂ)⁻¹ * (Real.sqrt <| X/n v^3 : ℂ)⁻¹ *
          W (primeProductNorm p T/(X/n v^3))) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [fixedChildRow_coefficient_expansion p hp hcop hg, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      ring
    _ = _ := by
      rw [reopening_finite_sum W a b ha hs hW V hV Q pool.powerset β A n
        (primeProductNorm p) B ell X hB hell hX hn hn'
        fun T _ => primeProductNorm_pos p hp T]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [varyingReopenedRow_integrand p hp hcop hg]
      simp only [A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro T hT
      dsimp only [columnLog]
      ring

end

section
open scoped Classical SchwartzMap ContDiff
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion ConcretePrimeRowBridge
open CanonicalQuadraticSieve FirstPassCubeLabels CanonicalCubeSeparation JointLogSeparation

theorem markedReopenedCubeBin_separated {σ : Type*} [DecidableEq σ]
    (S : EisIdeals) (D : ℕ) (hbad : fixedBadPrimes⊆S) (hSp : ∀ P∈S,Prime P)
    (Q : Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ))
    (Ψ : Eis→*ℂ) (m f z : Eis) (W : ℝ→ℂ)
    (a b : ℝ) (ha : 0<a) (hb : 0≤b) (hs : Function.support W⊆Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (V : 𝒮ℂ)
    (hV : ∀ u,|u|≤columnWindowRadius a b→V u=1)
    (B ell X H₀ : ℝ) (hB : 0<B) (hell : 0<ell) (hX : X=B^3*ell)
    (hD : b*X≤D)
    (hn : ∀ v∈Q,B≤𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v))
    (hn' : ∀ v∈Q,𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)≤Real.exp 1*B)
    (slots : Finset σ)
    (lists : σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
    (weights : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ) :
    let F := InitialMeanSquare.outsideSquarefreeIdeals S D
    let hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
    letI : ∀ i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    let β := fun v=>reopenedCubeCoefficient H₀ (rowTwist Ψ (m*excludedGenerator S) f 1) <| cubeIdeal F v
    let n := fun v=>𝒩 (cubeIdeal F v)
    markedReopenedCubeBin S D Q Ψ m f z W X H₀ slots lists weights =
      ((B*Real.sqrt ell:ℝ):ℂ)⁻¹ * ∫ ξ:ℝ,reopeningCoefficient W a b ha hs hW ξ*
        varyingReopenedRow (poolPrimary F) (poolPrimary_ne_zero F hF)
          (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Q
          (separatedCubeCoefficient β n B ξ) Ψ m f
          (fun v T=>primeMark slots lists weights (T∪v.support)*frequencyTwist V ξ (columnLog (poolPrimary F) ell T)) z := by
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
  let : ∀ i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  let β := fun v=>reopenedCubeCoefficient H₀ (rowTwist Ψ (m*excludedGenerator S) f 1) <| cubeIdeal F v
  let n := fun v=>𝒩 (cubeIdeal F v)
  have hXp := hX ▸ mul_pos (pow_pos hB _) hell
  dsimp only
  rw [←varying_canonical_bin_separation (poolPrimary F) (poolPrimary_ne_zero F hF)
    (poolPrimary_coprime F hF) (poolPrimary_good F hF) W a b ha hs hW V hV
    Finset.univ Q β n (fun v T=>primeMark slots lists weights <| T∪v.support)
    Ψ m f z B ell X hB hell hX hn hn']
  unfold markedReopenedCubeBin
  dsimp only
  apply Finset.sum_congr rfl
  intro v hv
  rw [reopened_marked_global_column S D hbad hSp Ψ m f z W b X hb hXp (fun t ht=>hs ht |>.2) hD slots lists weights v,
    cubeWeight_row_factor,cubeIdeal_row F hF v z]
  have hc := cube_coefficient_restore H₀ (rowTwist Ψ (m*excludedGenerator S) f 1)
    (cubeIdeal F v) <| cubeIdeal_ne_zero F v
  rw [show β v*(n v:ℂ)⁻¹=largeCubeCoefficient H₀ (cubeIdeal F v)*
      cubeWeight (rowTwist Ψ (m*excludedGenerator S) f 1) (cubeIdeal F v) by
    simpa only [β,n,Complex.ofReal_natCast] using hc]
  ring

end

section
open scoped Classical SchwartzMap ContDiff
open MeasureTheory ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge
open CanonicalCubeSeparation JointLogSeparation FirstPassCubeLabels SecondPassArithmetic
variable {ι : Type*} [DecidableEq ι]
  (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (pool : Finset ι) (Q : Finset (ι →₀ ℕ))

theorem varying_separated_canonical_integrable (β : (ι →₀ ℕ) → ℂ)
    (n : (ι →₀ ℕ) → ℝ) (mark : (ι→₀ℕ)→Finset ι→ℂ) (Ψ : Eis →* ℂ) (m f z : Eis)
    (b V : 𝒮ℂ) (B ell : ℝ) :
    Integrable fun ξ : ℝ => b ξ *
      varyingReopenedRow p hp hcop hg pool Q (separatedCubeCoefficient β n B ξ)
        Ψ m f (fun v T => mark v T*frequencyTwist V ξ (columnLog p ell T)) z := by
  let A : (ι →₀ ℕ) → Finset ι → ℂ := fun v T =>
    multiplicityRow (spans p) hg pool v z ^ 3 *
      canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _ => 1) T *
      finiteSquarefreeRow (spans p) hg T z*mark v T
  convert (reopening_finite_sum_integrable Q pool.powerset β A n (primeProductNorm p) B ell b V) using 1
  funext ξ
  rw [varyingReopenedRow_integrand p hp hcop hg]
  simp only [A,Finset.mul_sum,columnLog]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro T hT
  ring

theorem varying_separated_canonical_family_energy (labels : EisIdeals)
    (β : EisIdeal → (ι →₀ ℕ) → ℂ) (n : (ι →₀ ℕ) → ℝ) (mark : (ι→₀ℕ)→Finset ι→ℂ)
    (Ψ : Eis →* ℂ) (m : Eis) (b V : 𝒮ℂ)
    (B ell K E : ℝ) (d : ℕ) (hB : 0 < B) (hell : 0 < ell) (hK : 0 < K) (hE : 0 ≤ E)
    (hbound : ∀ ξ : ℝ,
      rowFamilyEnergy labels (fun I z =>
        varyingReopenedRow p hp hcop hg pool Q (separatedCubeCoefficient (β I) n B ξ)
          Ψ m (idealGenerator I) (fun v T => mark v T*frequencyTwist V ξ (columnLog p ell T)) z) K ≤
        E*(1+|ξ|)^(2*d)) :
    rowFamilyEnergy labels (fun I z => ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, b ξ *
        varyingReopenedRow p hp hcop hg pool Q (separatedCubeCoefficient (β I) n B ξ)
          Ψ m (idealGenerator I) (fun v T => mark v T*frequencyTwist V ξ (columnLog p ell T)) z) K ≤
      (B^2*ell)⁻¹ * E*(∫ ξ : ℝ, ‖b ξ‖*(1+|ξ|)^d)^2 := by
  have hb : Integrable fun ξ : ℝ => ‖b ξ‖*(1+|ξ|)^d := by
    simpa only [Real.norm_eq_abs,mul_comm] using weighted_schwartz_integrable b d
  have hφ (I : EisIdeal) (z : Eis) :=
    varying_separated_canonical_integrable p hp hcop hg pool Q (β I) n mark Ψ m (idealGenerator I) z b V B ell
  have hm := rowFamilyEnergy_integral_polynomial labels K hK b
    (fun I z ξ => varyingReopenedRow p hp hcop hg pool Q (separatedCubeCoefficient (β I) n B ξ)
      Ψ m (idealGenerator I) (fun v T => mark v T*frequencyTwist V ξ (columnLog p ell T)) z)
    d E hE hb hφ hbound
  rw [rowFamilyEnergy_const_mul labels _ K hK, show ‖((B*Real.sqrt ell : ℝ) : ℂ)⁻¹‖^2 = (B^2*ell)⁻¹ by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos <| mul_pos hB <| Real.sqrt_pos.mpr hell,inv_pow,mul_pow,Real.sq_sqrt hell.le]]
  convert mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (B^2*ell)⁻¹) using 1 ; ring

end

section
open scoped Classical SchwartzMap ContDiff
open ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve
open FirstPassCubeLabels CanonicalCubeSeparation JointLogSeparation

theorem markedReopenedCubeBin_energy
    {σ : Type*} [DecidableEq σ]
    (S : EisIdeals) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (hSp : ∀P∈S,Prime P)
    (Q : Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ))
    (labels : EisIdeals) (Ψ : Eis →* ℂ) (m : Eis) (W : ℝ → ℂ)
    (a b : ℝ) (ha : 0 < a) (hb : 0≤b) (hs : Function.support W ⊆ Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (V : 𝒮ℂ)
    (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (B ell X H₀ K E : ℝ) (d : ℕ)
    (hB : 0 < B) (hell : 0 < ell) (hX : X = B^3*ell) (hD : b*X≤D) (hK : 0 < K) (hE : 0 ≤ E)
    (hn : ∀ v ∈ Q, B ≤ 𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v))
    (hn' : ∀ v ∈ Q, 𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ≤ Real.exp 1*B)
    (slots : Finset σ)
    (lists : σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
    (weights : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ) :
    let F := InitialMeanSquare.outsideSquarefreeIdeals S D
    let hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
    letI : ∀ i : primePool F, ⟮poolPrimary F i⟯.IsMaximal :=
      fun i => by rw [poolPrimary_span F hF i]; infer_instance
    let β := fun I v => reopenedCubeCoefficient H₀
      (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) 1) <| cubeIdeal F v
    let n := fun v => 𝒩 (cubeIdeal F v)
    (∀ ξ : ℝ, rowFamilyEnergy labels (fun I z =>
      varyingReopenedRow (poolPrimary F) (poolPrimary_ne_zero F hF)
        (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Q
        (separatedCubeCoefficient (β I) n B ξ) Ψ m (idealGenerator I)
        (fun v T => primeMark slots lists weights (T∪v.support)*frequencyTwist V ξ (columnLog (poolPrimary F) ell T)) z) K ≤
      E*(1+|ξ|)^(2*d)) →
    rowFamilyEnergy labels (fun I z =>
      markedReopenedCubeBin S D Q Ψ m (idealGenerator I) z W X H₀ slots lists weights) K ≤
      (B^2*ell)⁻¹ * E *
        (∫ ξ : ℝ, ‖reopeningCoefficient W a b ha hs hW ξ‖*(1+|ξ|)^d)^2 := by
  dsimp only
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
  let : ∀ i : primePool F, ⟮poolPrimary F i⟯.IsMaximal :=
    fun i => by rw [poolPrimary_span F hF i]; infer_instance
  let β := fun I v => reopenedCubeCoefficient H₀
    (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) 1) <| cubeIdeal F v
  let n := fun v => 𝒩 (cubeIdeal F v)
  intro hbound
  have hrows : (fun I z => markedReopenedCubeBin S D Q Ψ m (idealGenerator I) z W X H₀ slots lists weights) =
      (fun I z => ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ,
        reopeningCoefficient W a b ha hs hW ξ *
          varyingReopenedRow (poolPrimary F) (poolPrimary_ne_zero F hF)
            (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Q
            (separatedCubeCoefficient (β I) n B ξ) Ψ m (idealGenerator I)
            (fun v T => primeMark slots lists weights (T∪v.support)*frequencyTwist V ξ (columnLog (poolPrimary F) ell T)) z) := by
    funext I z
    exact markedReopenedCubeBin_separated S D hbad hSp Q Ψ m (idealGenerator I) z W a b ha hb hs hW V hV
      B ell X H₀ hB hell hX hD hn hn' slots lists weights
  rw [hrows]
  apply varying_separated_canonical_family_energy <;> assumption

open CompletedGauss

theorem marked_column_zero_of_subunit (Ψ : Eis→*ℂ) (W : ℝ→ℂ) (b Y : ℝ)
    (hY : 0<Y) (hW : ∀ t,W t≠0→t≤b) (hsub : b*Y<1) (mark : EisIdeal→ℂ) :
    (∑' I:EisIdeal,columnWeight Ψ I*W (𝒩 I/Y)*mark I)=0 := by
  suffices hz : ∀ I:EisIdeal,columnWeight Ψ I*W (𝒩 I/Y)*mark I=0 by
    simp only [hz,tsum_zero]
  intro I
  by_cases hI : I=0
  · simp only [hI,columnWeight_zero,zero_mul]
  simp only [show W (𝒩 I/Y)=0 by
    by_contra hn
    have hh := div_le_iff₀ hY |>.mp <| hW _ hn
    have hone := norm_at_least_one I hI
    linarith,mul_zero,zero_mul]

variable {σ : Type*} [DecidableEq σ]
  (S : EisIdeals) (D : ℕ)
  (Ψ : Eis→*ℂ) (m f z : Eis) (W : ℝ→ℂ) (b X H₀ : ℝ)
  (slots : Finset σ)
  (lists : σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
  (a : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ)

theorem markedReopenedCubeBin_eq_active (hX : 0<X) (hW : ∀ t,W t≠0→t≤b) :
    markedReopenedCubeBin S D
      (outsideIdealsUpTo S D |>.image <| cubeIndex <| InitialMeanSquare.outsideSquarefreeIdeals S D)
      Ψ m f z W X H₀ slots lists a =
    markedReopenedCubeBin S D (activeCubeExponents S D b X) Ψ m f z W X H₀ slots lists a := by
  unfold markedReopenedCubeBin activeCubeExponents
  dsimp only
  symm
  apply Finset.sum_subset <| Finset.filter_subset _ _
  intro v hv hn
  have hlarge := lt_of_not_ge fun hh=>hn <| Finset.mem_filter.mpr ⟨hv,hh⟩
  have hN :=
    lt_of_lt_of_le zero_lt_one <| norm_at_least_one _ <| cubeIdeal_ne_zero _ v
  rw [marked_column_zero_of_subunit _ W b _ (div_pos hX <| pow_pos hN _) hW <| by
    rw [←mul_div_assoc]
    exact div_lt_one (pow_pos hN _) |>.mpr hlarge,mul_zero]

theorem markedReopenedCubeBin_log_bins :
    markedReopenedCubeBin S D (activeCubeExponents S D b X) Ψ m f z W X H₀ slots lists a =
    ∑ j∈cubeLogRange b X,
      markedReopenedCubeBin S D (activeCubeLogBin S D b X j) Ψ m f z W X H₀ slots lists a := by
  exact sum_activeCubeLogBins S D b X _

def markedShortCompletedSum (Ψrow : Eis→*ℂ) (W : ℝ→ℂ) (X H₀ : ℝ) (mark : EisIdeal→ℂ) : ℂ :=
  ∑' H:EisIdeal,if 𝒩 H<H₀ then
    (UniqueFactorizationMonoid.moebius H:ℂ)*cubeWeight Ψrow H*
      markedCompletedT Ψrow W (X/𝒩 H^3) (fun I=>mark <| H^3*I) else 0

variable (hbad : fixedBadPrimes⊆S) (hSp : ∀ P∈S,Prime P) (hWc : HasCompactSupport W) (hX : 0<X)
  (hW : ∀ t,W t≠0→t≤b) (hD : b*X≤D)
include hSp hWc hX hW hD

theorem original_marked_reopened_binned :
    (Real.sqrt X:ℂ)⁻¹*outsideCanonicalMarkedRow S D hbad Ψ m f z slots lists a W X =
    markedShortCompletedSum (rowTwist Ψ (m*excludedGenerator S) f z) W X H₀
      (indexedIdealMark (fun i:primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D=>i.val) slots lists a) +
    ∑ j∈cubeLogRange b X,
      markedReopenedCubeBin S D (activeCubeLogBin S D b X j) Ψ m f z W X H₀ slots lists a := by
  rw [original_marked_split_to_bins S D hbad hSp Ψ m f z W hWc b X H₀ hX hW hD,
    markedReopenedCubeBin_eq_active S D Ψ m f z W b X H₀ slots lists a hX hW,
    markedReopenedCubeBin_log_bins]
  rfl

theorem original_marked_binned_energy :
    ‖outsideCanonicalMarkedRow S D hbad Ψ m f z slots lists a W X‖^2 ≤
    2*X*(‖markedShortCompletedSum (rowTwist Ψ (m*excludedGenerator S) f z) W X H₀
      <| indexedIdealMark (fun i:primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D=>i.val) slots lists a‖^2 +
    (cubeLogRange b X).card*∑ j∈cubeLogRange b X,
      ‖markedReopenedCubeBin S D (activeCubeLogBin S D b X j) Ψ m f z W X H₀ slots lists a‖^2) := by
  have hs := norm_add_sum_sq_le (cubeLogRange b X)
    (markedShortCompletedSum (rowTwist Ψ (m*excludedGenerator S) f z) W X H₀
      <| indexedIdealMark (fun i:primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D=>i.val) slots lists a)
    fun j=>markedReopenedCubeBin S D (activeCubeLogBin S D b X j) Ψ m f z W X H₀ slots lists a
  rw [←original_marked_reopened_binned S D Ψ m f z W b X H₀ slots lists a hbad hSp hWc hX hW hD] at hs
  have hn : ‖outsideCanonicalMarkedRow S D hbad Ψ m f z slots lists a W X‖^2 =
      X*‖(Real.sqrt X:ℂ)⁻¹*outsideCanonicalMarkedRow S D hbad Ψ m f z slots lists a W X‖^2 := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg X,
      mul_pow,inv_pow,Real.sq_sqrt hX.le]
    field_simp
  rw [hn]
  convert mul_le_mul_of_nonneg_left hs hX.le using 1 ; ring

end

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve

theorem markedShortCompletedSum_eq (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (X H₀ : ℝ) (mark : EisIdeal→ℂ) :
    markedShortCompletedSum Ψ W X H₀ mark = ∑H∈shortCubeRange H₀,
      (UniqueFactorizationMonoid.moebius H:ℂ)*cubeWeight Ψ H*
        markedCompletedT Ψ W (X/𝒩 H^3) (fun I=>mark <| H^3*I) := by
  unfold markedShortCompletedSum
  rw [tsum_eq_sum (s:=shortCubeRange H₀)]
  · exact Finset.sum_congr rfl fun H hH => ite_eq_left (mem_shortCubeRange H₀ H |>.mp hH).2
  · intro H hH
    by_cases hz : H=0
    · simp [hz]
    · exact ite_eq_right fun hn => hH <| mem_shortCubeRange H₀ H |>.mpr ⟨hz,hn⟩

theorem marked_short_completed_energy {κ : Type*} [Fintype κ]
    (Ψ : κ → Eis →* ℂ) (hΨ : ∀k z,‖Ψ k z‖≤1)
    (mark : κ→EisIdeal→ℂ) (W : ℝ → ℂ) (X H₀ A : ℝ) (hA : 0≤A)
    (hcompleted : ∀H∈shortCubeRange H₀,
      (∑k,‖markedCompletedT (Ψ k) W (X/𝒩 H^3) fun I=>mark k <| H^3*I‖^2)≤A) :
    (∑k,‖markedShortCompletedSum (Ψ k) W X H₀ <| mark k‖^2)≤
      A*(256*(columnDyadicLength H₀+1:ℝ))^2 := by
  let S := shortCubeRange H₀
  let lengthScale := ∑H∈S,1/𝒩 H
  have hS (H : EisIdeal) (hH : H∈S) := mem_shortCubeRange H₀ H |>.mp hH |>.1
  have hn (H : EisIdeal) (hH : H∈S) : 0<𝒩 H := by
    exact_mod_cast Nat.pos_of_ne_zero fun hz => hS H hH <| Ideal.absNorm_eq_zero_iff.mp hz
  have hL : 0≤lengthScale := Finset.sum_nonneg fun H hH => by positivity
  have hb (k : κ) : ‖markedShortCompletedSum (Ψ k) W X H₀ <| mark k‖^2≤
      lengthScale*∑H∈S,1/𝒩 H*‖markedCompletedT (Ψ k) W (X/𝒩 H^3) fun I=>mark k <| H^3*I‖^2 := by
    rw [markedShortCompletedSum_eq]
    apply ideal_reciprocal_cauchy S hS _ |>.trans
    apply mul_le_mul_of_nonneg_left _ hL
    apply Finset.sum_le_sum
    intro H hH
    rw [norm_mul]
    calc
      _ ≤ 𝒩 H*(1/𝒩 H*‖markedCompletedT (Ψ k) W (X/𝒩 H^3) fun I=>mark k <| H^3*I‖)^2 := by
        gcongr
        exact cube_inverse_weight_norm (Ψ k) (hΨ k) H
      _ = _ := by field_simp
  have hsum : (∑k,‖markedShortCompletedSum (Ψ k) W X H₀ <| mark k‖^2)≤A*lengthScale^2 := by
    calc
      _ ≤ lengthScale*∑H∈S,1/𝒩 H*∑k,‖markedCompletedT (Ψ k) W (X/𝒩 H^3) fun I=>mark k <| H^3*I‖^2 :=
        le_of_le_of_eq (Finset.sum_le_sum fun k _ => hb k) <| by
        rw [←Finset.mul_sum,Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro H hH
        rw [←Finset.mul_sum]
      _ ≤ lengthScale*∑H∈S,1/𝒩 H*A := by
        gcongr with H hH
        exact hcompleted H hH
      _ = _ := by rw [←Finset.sum_mul]; ring
  exact hsum.trans <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (finite_inverse_norm_sum S H₀ hS fun H hH => mem_shortCubeRange H₀ H |>.mp hH |>.2.le) 2) hA

end

section
open scoped Classical
open CompletedGauss
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def slotTupleProduct (p : ι → EisIdeal) : EisIdeal := ∏ i, p i

section
variable (L : ι → EisIdeals) (hL : Pairwise fun i j => Disjoint (L i) <| L j)
  (hp : ∀ i, ∀ P ∈ L i, Prime P)
include hL hp

theorem slotTupleProduct_injective_on :
    Set.InjOn (slotTupleProduct (ι := ι)) {p | ∀ i, p i ∈ L i} := by
  intro p hpL q hqL he
  funext i
  change (∏ i, p i) = ∏ i, q i at he
  obtain ⟨j, hj, hd⟩ := hp i (p i) (hpL i) |>.dvd_finsetProd_iff q |>.mp <| by
    rw [← he]
    exact Finset.dvd_prod_of_mem p <| Finset.mem_univ i
  have hpq := associated_iff_eq.mp
    <| hp i (p i) (hpL i) |>.associated_of_dvd (hp j (q j) <| hqL j) hd
  simpa only [← show i = j by
    by_contra hne
    exact Finset.disjoint_left.mp (hL hne) (hpL i) <| hpq.symm ▸ hqL j] using hpq

omit [DecidableEq ι] in
theorem slotTupleProduct_admissible
    (hgen : ∀ i, ∀ P ∈ L i, primaryGenerator P ≠ 0)
    (p : ι → EisIdeal) (hpL : ∀ i, p i ∈ L i) :
    CubicSieve.Admissible <| slotTupleProduct p := by
  constructor
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      have hpi := hp i (p i) <| hpL i
      have hpj := hp j (p j) <| hpL j
      let := Ideal.isPrime_of_prime hpi |>.isMaximal hpi.ne_zero
      let := Ideal.isPrime_of_prime hpj |>.isMaximal hpj.ne_zero
      apply Ideal.isCoprime_of_isMaximal ?_ |>.isRelPrime
      intro he
      exact Finset.disjoint_left.mp (hL hij) (hpL i) <| he.symm ▸ hpL j
    · intro i hi
      exact hp i (p i) (hpL i) |>.squarefree
  · change primaryGeneratorHom (∏ i, p i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hgen i (p i) <| hpL i

end

variable (tuples : Finset (ι → EisIdeal))
  (hinj : Set.InjOn slotTupleProduct (↑tuples : Set (ι → EisIdeal))) (a : (ι → EisIdeal) → ℂ)

def slotProductCoefficient (P : EisIdeal) : ℂ :=
  ∑ p ∈ tuples, if slotTupleProduct p = P then a p else 0

include hinj in
omit [DecidableEq ι] in
theorem slotProductCoefficient_at_product (p : ι → EisIdeal) (hp : p ∈ tuples) :
    slotProductCoefficient tuples a (slotTupleProduct p) = a p := by
  unfold slotProductCoefficient
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    exact ite_eq_right fun he => hqp <| hinj hq hp he
  · exact fun hn => hn hp |>.elim

end
open scoped Classical
open MeasureTheory

theorem common_measure_energy {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μ : Measure Ω) (b : Ω → ℂ) (φ : κ → Ω → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hb : Integrable (‖b ·‖) μ)
    (hφ : ∀ k, Integrable (fun t => b t * φ k t) μ)
    (hbound : ∀ t, (∑ k, ‖φ k t‖ ^ 2) ≤ E) :
    (∑ k, ‖∫ t, b t * φ k t ∂μ‖ ^ 2) ≤ E * (∫ t, ‖b t‖ ∂μ) ^ 2 := by
  let e := PiLp.continuousLinearEquiv 2 ℂ fun _ : κ => ℂ
  let F := fun t => e.symm (b t * φ · t)
  have hF (t : Ω) : ‖F t‖ ≤ ‖b t‖ * Real.sqrt E := by
    apply sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mp
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hE]
    change (∑ k, ‖b t * φ k t‖ ^ 2) ≤ ‖b t‖ ^ 2 * E
    simp only [norm_mul, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hbound t) <| sq_nonneg _
  have he : (∫ t, F t ∂μ) = e.symm (∫ t, b t * φ · t ∂μ) := by
    rw [show F = (fun t => e.symm (b t * φ · t)) from rfl,
      e.symm.integral_comp_comm]
    congr 1
    funext k
    exact eval_integral hφ k
  have hn : ‖e.symm (∫ t, b t * φ · t ∂μ)‖ ≤
      (∫ t, ‖b t‖ ∂μ) * Real.sqrt E := by
    rw [← he, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hb.mul_const _) <| Filter.Eventually.of_forall hF
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hE] at hs
  simpa [e, mul_comm] using hs

end OAI.SevenEighths.InverseMoment
