module

public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalMass
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCommonGates
public import OAI.NumberTheory.DirichletL.Moments.SecondMaskedWindow
public import OAI.NumberTheory.DirichletL.Moments.CommonWindowColumn

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentReflectedSource
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CanonicalUnitEuler
open CenteredMomentHeckeColumnWindow

def reflected (η:Character):Character:=η.product <| HeckeUnitRows.character (-1:HeckeOˣ)

theorem unit_ideal (I:HeckeIdeal)(hI:Supported I):
    idealCoeff (HeckeUnitRows.character (-1:HeckeOˣ)) I=idealRowHom (-1) I:=by
  rw [←ConcretePrimeRowBridge.span_idealGenerator I,
    idealCoeff_span _ <| ConcretePrimeRowBridge.idealGenerator_ne_zero I hI.1,
    HeckeUnitRows.elementCoeff_character]
  change (if Supported ⟮ConcretePrimeRowBridge.idealGenerator I⟯ then _ else 0)=_
  rw [ConcretePrimeRowBridge.span_idealGenerator,ite_eq_left hI]
  rfl

variable (η:Character)

theorem reflected_height (t:ℝ)(I:HeckeIdeal)(hI:Supported I):
    heightCoeff (reflected η) t I=heightCoeff η t I*idealRowHom (-1) I:=by
  rw [heightCoeff,reflected,idealCoeff_product,unit_ideal I hI,heightCoeff]
  ring

theorem reflected_row (m A z n:HeckeO)
    (hmLam:ConcretePrimeRowBridge.goodLambda∣m)(hm2:(2:HeckeO)∣m):
    rowTwist (HeckeRowClosure.elementHom η) m 1 (A*(-z)) n=
      rowTwist (HeckeRowClosure.elementHom <| reflected η) m 1 (A*z) n:=by
  by_cases hn:Supported ⟮n⟯
  · rw [rowTwist_extract_sixth_mask _ m 1 _ n hn,rowTwist_extract_sixth_mask _ m 1 _ n hn]
    simp only [one_pow,one_mul]
    change elementCoeff η n*coprimalityMask m n*idealRowHom (A*(-z)) ⟮n⟯=
      elementCoeff (reflected η) n*coprimalityMask m n*idealRowHom (A*z) ⟮n⟯
    rw [reflected,elementCoeff_product,HeckeUnitRows.elementCoeff_character]
    have hu:unitSupplement (-1:HeckeOˣ) n=idealRowHom (-1) ⟮n⟯:=by
      change (if Supported ⟮n⟯ then idealRowHom (-1) ⟮n⟯ else 0)=_
      rw [ite_eq_left hn]
    rw [hu,show A*(-z)=(-1)*(A*z) by ring,idealRowHom_argument_mul]
    ring
  · rw [CanonicalRowCompletion.rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hn,
      CanonicalRowCompletion.rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hn]

theorem reflected_inducing (Q:HeckeIdeal)(m A z:HeckeO)
    (hmLam:ConcretePrimeRowBridge.goodLambda∣m)(hm2:(2:HeckeO)∣m):
    CenteredExceptionalProfile.FixedInducingRow η Q m A (-z) ↔
      CenteredExceptionalProfile.FixedInducingRow (reflected η) Q m A z:=by
  unfold CenteredExceptionalProfile.FixedInducingRow
  simp_rw [←reflected_row η m A z _ hmLam hm2]

end OAI.SevenEighths.CenteredMomentReflectedSource

namespace OAI.SevenEighths.CenteredMomentCommonSectorWindow
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentCommonRadialData CenteredMomentCommonWindowColumn CenteredMomentReflectedSource
open CenteredMomentSecondMaskedWindow CenteredMomentSecondSectorEnergy
open CenteredMomentSecondSectorColumns CenteredMomentSecondScaled CenteredMomentChildAssembly
open CenteredMomentRowNorm CenteredMomentHeckeColumnWindow CenteredMomentSourceRow
open CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentExceptionalAmplitudePair CenteredMomentExceptionalWholeWindow
open CenteredMomentSmooth CenteredMomentSecondWindowSource RayFourExpansion CenteredMomentLogDyadic

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (s:Input ι)

omit [DecidableEq ι] in
theorem actual_sector_window (η τ:Character)(χ:RayCharacter)(A:HeckeO)
    (C:HeckeIdeal)(hC:Supported C)(R seed L:HeckeIdeal)(t θ X:ℝ)(V:ℝ→ℂ)(z:HeckeO)
    (hτ:∀I:HeckeIdeal,Supported I → IsCoprime C I → ∀v:ℝ,
      heightCoeff τ v I=heightCoeff η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)):
    let S:=finiteColumns <| Fintype.piFinset s.pools
    let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
      <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
    (Real.sqrt <| volume s.toData:ℂ)⁻¹*
    rowPolynomial Finset.univ (sectorElement C hC.1 S)
      (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
        (movingCoefficient A (sectorElement C hC.1 S)
          fun I:sectorPool C hC.1 S=>β (C*I)*heightCoeff η t I) χ I*
        columnPhase V (Real.log <| 𝒩 (I:HeckeIdeal)/X) θ) z=
      windowColumn s C hC R seed L τ t θ X V z:=by
  dsimp only
  simp_rw [masked_divisor_coefficient η τ χ A C hC hτ]
  rw [sector_rowPolynomial _ (fun I=>(if L∣I then finiteColumnCoefficient (Fintype.piFinset s.pools)
      (profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed) <| C*I else 0)*
      heightCoeff τ t I*columnPhase V (Real.log <| 𝒩 I/X) θ) C hC z]
  unfold windowColumn
  rw [←rowPolynomial_factor]
  apply congrArg (rowPolynomial Finset.univ (sourceGenerator <| columns s C hC) · z)
  funext I
  dsimp only [coefficient]
  split_ifs <;> simp_all ; ring

omit [DecidableEq ι] in
theorem window_neg (C:HeckeIdeal)(hC:Supported C)(R seed L:HeckeIdeal)
    (η:Character)(t θ X:ℝ)(V:ℝ→ℂ)(z:HeckeO):
    windowColumn s C hC R seed L η t θ X V (-z)=
      windowColumn s C hC R seed L (reflected η) t θ X V z:=by
  unfold windowColumn rowPolynomial
  apply Finset.sum_congr rfl
  intro I hI
  dsimp only
  rw [reflected_height η t I (Finset.mem_filter.mp I.property).2,
    show -z=(-1)*z by ring,idealRowHom_argument_mul,sourceGenerator_span]
  ring

omit [DecidableEq ι] in
theorem actual_reflected_sector_window (η τ:Character)(χ:RayCharacter)(A:HeckeO)
    (C:HeckeIdeal)(hC:Supported C)(R seed L:HeckeIdeal)(t θ X:ℝ)(z:HeckeO)
    (hτ:∀I:HeckeIdeal,Supported I → IsCoprime C I → ∀v:ℝ,
      heightCoeff τ v I=heightCoeff η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)):
    let S:=finiteColumns <| Fintype.piFinset s.pools
    let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
      <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
    (Real.sqrt <| volume s.toData:ℂ)⁻¹*
    rowPolynomial Finset.univ (sectorElement C hC.1 S)
      (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
        (movingCoefficient A (sectorElement C hC.1 S)
          fun I:sectorPool C hC.1 S=>β (C*I)*heightCoeff η t I) χ I*
        star (columnPhase logAnnulus (Real.log <| 𝒩 (I:HeckeIdeal)/X) θ)) (-z)=
      windowColumn s C hC R seed L (reflected τ) t (-θ) X logAnnulus z:=by
  dsimp only
  simp only [star_logAnnulus_column]
  rw [actual_sector_window s η τ χ A C hC R seed L t (-θ) X logAnnulus (-z) hτ,window_neg]

end OAI.SevenEighths.CenteredMomentCommonSectorWindow

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalPairDictionary
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open UniqueFactorizationMonoid CenteredMomentCommonRadialData CenteredMomentCommonWindowColumn
open CenteredMomentReflectedSource CenteredMomentCommonSectorWindow
open CenteredMomentSecondSectorColumns CenteredMomentSecondScaled CenteredMomentChildAssembly
open CenteredMomentRowNorm CenteredMomentHeckeColumnWindow CenteredMomentSourceMass
open CenteredMomentSourceProfileMass CenteredMomentExceptionalAmplitudePair CenteredMomentLogDyadic
open RayFourExpansion CenteredMomentSmooth

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma raw_pair (V:ℝ)(hV:0<V)(a b:ℂ):
    ‖a‖*‖b‖=V*‖(Real.sqrt V:ℂ)⁻¹*a‖*‖(Real.sqrt V:ℂ)⁻¹*b‖:=by
  simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| Real.sqrt_pos.mpr hV]
  field_simp
  rw [Real.sq_sqrt hV.le]

omit [DecidableEq ι] in
theorem original_pair (s:Input ι)(η τ₁ τ₂:Character)(χ ξ:RayCharacter)(A:HeckeO)
    (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R seed:HeckeIdeal)
    (t w X Y:ℝ)(Ds:HeckeIdeals)(rows:Finset HeckeO)
    (hτ₁:∀I:HeckeIdeal,Supported I → IsCoprime C I → ∀v:ℝ,
      heightCoeff τ₁ v I=heightCoeff η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I))
    (hτ₂:∀I:HeckeIdeal,Supported I → IsCoprime D I → ∀v:ℝ,
      heightCoeff τ₂ v I=heightCoeff η v I*idealRowHom A I*rayCharacter ξ (primaryGenerator I)):
    let S:=finiteColumns <| Fintype.piFinset s.pools
    let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
      <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
    (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
      ‖rowPolynomial Finset.univ (sectorElement C hC.1 S)
        (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
          (movingCoefficient A (sectorElement C hC.1 S)
            fun I:sectorPool C hC.1 S=>β (C*I)*heightCoeff η t I) χ I*
          columnPhase logAnnulus (Real.log <| 𝒩 (I:HeckeIdeal)/X) w) z‖*
      ‖rowPolynomial Finset.univ (sectorElement D hD.1 S)
        (fun I=>divisorCoefficient L (sectorElement D hD.1 S)
          (movingCoefficient A (sectorElement D hD.1 S)
            fun I:sectorPool D hD.1 S=>β (D*I)*heightCoeff η t I) ξ I*
          star (columnPhase logAnnulus (Real.log <| 𝒩 (I:HeckeIdeal)/Y) w)) <| -z‖)=
      volume s.toData*(∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
        ‖windowColumn s C hC R seed L τ₁ t w X logAnnulus z‖*
        ‖windowColumn s D hD R seed L (reflected τ₂) t (-w) Y logAnnulus z‖):=by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L hL
  rw [mul_left_comm (volume s.toData) ‖(moebius L:ℂ)‖]
  apply congrArg (‖(moebius L:ℂ)‖*·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [raw_pair (volume s.toData) <| volume_pos s.toData,
    actual_sector_window s η τ₁ χ A C hC R seed L t w X logAnnulus z hτ₁,
    actual_reflected_sector_window s η τ₂ ξ A D hD R seed L t w Y z hτ₂]
  ring

end OAI.SevenEighths.CenteredMomentSecondExceptionalPairDictionary

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalPairBound
open scoped Classical ContDiff
open HeckeFamily CanonicalQuadraticSieve UniqueFactorizationMonoid CenteredMomentCommonRadialData
open CenteredMomentCommonWindowColumn CenteredMomentSecondSectorColumns CenteredMomentSecondScaled
open CenteredMomentChildAssembly CenteredMomentRowNorm CenteredMomentHeckeColumnWindow
open CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentLogDyadic
open RayFourExpansion CenteredMomentSmooth CenteredMomentCommonHeightEnvelope

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

def originalPair (s:Input ι)(η:Character)(χ ξ:RayCharacter)(A:HeckeO)
    (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R seed:HeckeIdeal)
    (t w X Y:ℝ)(Ds:HeckeIdeals)(rows:Finset HeckeO):ℝ:=
    let S:=finiteColumns <| Fintype.piFinset s.pools
    let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
      <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
    (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
      ‖rowPolynomial Finset.univ (sectorElement C hC.1 S)
        (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
          (movingCoefficient A (sectorElement C hC.1 S)
            fun I:sectorPool C hC.1 S=>β (C*I)*heightCoeff η t I) χ I*
          columnPhase logAnnulus (Real.log <| 𝒩 (I:HeckeIdeal)/X) w) z‖*
      ‖rowPolynomial Finset.univ (sectorElement D hD.1 S)
        (fun I=>divisorCoefficient L (sectorElement D hD.1 S)
          (movingCoefficient A (sectorElement D hD.1 S)
            fun I:sectorPool D hD.1 S=>β (D*I)*heightCoeff η t I) ξ I*
          star (columnPhase logAnnulus (Real.log <| 𝒩 (I:HeckeIdeal)/Y) w)) <| -z‖)

omit [DecidableEq ι] in
lemma window_withHeight (s:Input ι)(τ η:Character)(v t θ X:ℝ)(C:HeckeIdeal)(hC:Supported C)
    (R seed L:HeckeIdeal)(V:ℝ→ℂ)(z:HeckeO):
    windowColumn (withHeight s τ v) C hC R seed L η t θ X V z=
      windowColumn s C hC R seed L η t θ X V z:=rfl

end OAI.SevenEighths.CenteredMomentSecondExceptionalPairBound

namespace OAI.SevenEighths.CenteredMomentSecondDivisorSupport
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondSectorColumns
open CenteredMomentSecondScaled CenteredMomentChildAssembly CenteredMomentRowNorm
open CenteredMomentHeckeColumnWindow CenteredMomentCommonRadialData CenteredMomentSourceMass
open CenteredMomentSourceProfileMass CenteredMomentSecondExceptionalPairBound RayFourExpansion

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

theorem live_right_divisor_norm (D I L:HeckeIdeal)(hD:D≠0)(hI:I≠0)
    (β:HeckeIdeal→ℂ)(H:ℝ)(hβ:∀J,β J≠0→𝒩 J≤H)
    (hne:β (D*I)≠0)(hLI:L∣I):
    𝒩 L≤H/𝒩 D:=by
  have hDpos:(0:ℝ)<D.absNorm:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD
  have hnorm:𝒩 L≤I.absNorm:=by
    exact_mod_cast Nat.le_of_dvd
      (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI) <| map_dvd Ideal.absNorm hLI
  have hb:=hβ (D*I) hne
  rw [map_mul,Nat.cast_mul] at hb
  apply hnorm.trans
  apply le_div_iff₀ hDpos |>.mpr
  simpa only [mul_comm] using hb

section
variable (D:HeckeIdeal) (hD:Supported D) (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (H:ℝ)
  (hβ:∀J,β J≠0→𝒩 J≤H) (L:HeckeIdeal) (hL:H/𝒩 D<L.absNorm) (η:Character) (t:ℝ)
  (A:HeckeO) (ξ:RayCharacter)
include hβ hL

theorem right_divisor_coefficient_zero (I:sectorPool D hD.1 S):
    divisorCoefficient L (sectorElement D hD.1 S)
      (movingCoefficient A (sectorElement D hD.1 S)
        fun I:sectorPool D hD.1 S=>β (D*I)*heightCoeff η t I) ξ I=0:=by
  unfold divisorCoefficient
  rw [sectorElement_span]
  split_ifs with hd
  · have hz:β (D*I)=0:=by
      by_contra hn
      exact not_le_of_gt hL <| live_right_divisor_norm D I L hD.1
        (sectorPool_supported D hD.1 S I).1 β H hβ hn hd
    simp only [movingCoefficient,hz,zero_mul]
  · rfl

theorem right_divisor_row_zero (v:sectorPool D hD.1 S→ℂ)(z:HeckeO):
    rowPolynomial Finset.univ (sectorElement D hD.1 S)
      (fun I=>divisorCoefficient L (sectorElement D hD.1 S)
        (movingCoefficient A (sectorElement D hD.1 S)
          fun I:sectorPool D hD.1 S=>β (D*I)*heightCoeff η t I) ξ I*v I) z=0:=by
  unfold rowPolynomial
  apply Finset.sum_eq_zero
  intro I hI
  exact mul_eq_zero_of_left
    (mul_eq_zero_of_left (right_divisor_coefficient_zero D hD S β H hβ L hL η t A ξ I) _) _

end

theorem originalPair_filter_right {ι:Type*}[Fintype ι][DecidableEq ι]
    (s:Input ι)(η:Character)(χ ξ:RayCharacter)(A:HeckeO)
    (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R seed:HeckeIdeal)
    (t w X Y H:ℝ)(Ds:HeckeIdeals)(rows:Finset HeckeO)
    (hβ:∀I:HeckeIdeal,finiteColumnCoefficient (Fintype.piFinset s.pools)
      (profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed) I≠0→
      𝒩 I≤H):
    originalPair s η χ ξ A C D hC hD R seed t w X Y Ds rows=
      originalPair s η χ ξ A C D hC hD R seed t w X Y
        (Ds.filter fun L=>𝒩 L≤H/𝒩 D) rows:=by
  unfold originalPair
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro L hLD
  by_cases hL:𝒩 L≤H/𝒩 D
  · rw [ite_eq_left hL]
  · rw [ite_eq_right hL]
    have hz:=right_divisor_row_zero D hD (finiteColumns <| Fintype.piFinset s.pools)
      (finiteColumnCoefficient (Fintype.piFinset s.pools)
        <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed)
      H hβ L (lt_of_not_ge hL) η t A ξ
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro z hzr
    apply mul_eq_zero_of_right
    exact norm_eq_zero.mpr <| hz _ _

end OAI.SevenEighths.CenteredMomentSecondDivisorSupport
