module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawEnergy
public import OAI.NumberTheory.DirichletL.Dictionary.InverseClippedUniform

public section

namespace OAI

open MeasureTheory

namespace SevenEighths.DetectorDictionaryInverseRawUniform

open HeckeFamily HeckeInverseAmplification InverseMoment DetectorDictionaryInverseUniform DetectorDictionaryInverseClippedUniform DetectorDictionaryInverseRawFourier

private theorem rawMoment_mono (data) (W) (c κ A B)
    (hAB : A≤B) (h : RawMoment data W c κ A) : RawMoment data W c κ B := by
  intro H D hH hD hHD rows hrows
  apply (h H D hH hD hHD rows hrows).trans
  gcongr

variable (J : ℕ)

theorem raw_pair_uniform :
    ∃K,∃C,0<C ∧ ∀ data c κ A,0≤A →
      (∀s,RawMoment data (childLogTest referenceWindow s) c κ (A*(1+‖s‖)^(2*J))) →
      ∀reverse,∀n,n≤2 → ∀U,0<U →
      ∀tstar r,∀σ∈Set.Icc 0 1,∀t,
      let W:=twistProfile
        (logTest (HeckeDetectorCoefficientTransfer.orientedProfile reverse
          (HeckeDetectorInverseFiberCount.inverseTest U tstar r)) n) σ t
      RawMoment data W c κ (A*C*(1+‖t‖)^K) ∧
      RawMoment data (scaleProfile W) c κ (A*C*(1+‖t‖)^K) := by
  obtain ⟨K,C,hC,hb⟩:=show ∃K : ℕ,∃C : ℝ,0<C ∧ ∀(data : RowData)(c κ A : ℝ),0≤A → (∀s,RawMoment data (childLogTest referenceWindow s) c κ (A*(1+‖s‖)^(2*J))) → ∀scaled reverse : Bool,∀n : ℕ,n≤2 → ∀U : ℝ,0<U → ∀tstar r : ℝ,∀σ∈Set.Icc (0:ℝ) 1,∀t : ℝ, RawMoment data (inverseSourceSchwartz scaled reverse n U tstar r σ t) c κ (A*C*(1+‖t‖)^K) by
      obtain ⟨K,B,hB,hmass⟩:=familyDensity_moment J
      refine ⟨2*K,B^2,sq_pos_of_pos hB,?_⟩
      intro data c κ A hA href scaled reverse n hn U hU tstar r σ hσ t
      let W:=inverseSourceSchwartz scaled reverse n U tstar r σ t
      let hs:=source_support scaled reverse n U tstar r σ t
      let g:=CubicReflectionKernel.logSchwartz W (1/4) (9/4) (by norm_num) hs (W.smooth ⊤)
      apply rawMoment_mono data W c κ _ _ _ (rawMoment_reference data W (1/4) (9/4) (by norm_num) hs (W.smooth ⊤)
            referenceWindow (13/4) c κ A J hA (by
                intro x hx
                exact (referenceWindow_support (subset_tsupport _ hx)).2) (by
                intro y hy
                simpa only [one_mul,W] using referenceWindow_agrees scaled reverse n U tstar r σ t 1 y
                  (by norm_num) (by norm_num) hy) href)
      calc
        _≤_:=mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (integral_nonneg (fun _=>by positivity)) (by
              have hb:=hmass scaled reverse n hn U hU tstar r σ hσ t 1
              simpa only [familyDensity_norm,logSource_eq_logSchwartz,g,W,hs] using hb) 2) hA
        _= _:=by ring
  refine ⟨K,C,hC,?_⟩
  intro data c κ A hA href reverse n hn U hU tstar r σ hσ t
  dsimp only
  have hefalse : inverseSourceSchwartz false reverse n U tstar r σ t =
      twistProfile (logTest (HeckeDetectorCoefficientTransfer.orientedProfile reverse
        (HeckeDetectorInverseFiberCount.inverseTest U tstar r)) n) σ t := by
    funext x
    simpa  using inverseSourceSchwartz_apply false reverse n U tstar r σ t x
  have hetrue : inverseSourceSchwartz true reverse n U tstar r σ t =
      scaleProfile (twistProfile (logTest (HeckeDetectorCoefficientTransfer.orientedProfile reverse
        (HeckeDetectorInverseFiberCount.inverseTest U tstar r)) n) σ t) := by
    funext x
    simpa  using inverseSourceSchwartz_apply true reverse n U tstar r σ t x
  grind

theorem raw_pair_height_uniform :
    ∃K,∃C,0<C ∧ ∀ data c κ A,0≤A →
      (∀s,RawMoment data (childLogTest referenceWindow s) c κ (A*(1+‖s‖)^(2*J))) →
      ∀reverse,∀n,n≤2 → ∀U,0<U →
      ∀tstar r,∀σ∈Set.Icc 0 1,∀height t,0≤height →
      t∈Set.Icc (-height) height →
      let W:=twistProfile
        (logTest (HeckeDetectorCoefficientTransfer.orientedProfile reverse
          (HeckeDetectorInverseFiberCount.inverseTest U tstar r)) n) σ t
      RawMoment data W c κ (A*C*(1+height)^K) ∧
      RawMoment data (scaleProfile W) c κ (A*C*(1+height)^K) := by
  obtain ⟨K,C,hC,hb⟩:=raw_pair_uniform J
  refine ⟨K,C,hC,?_⟩
  intro data c κ A hA href reverse n hn U hU tstar r σ hσ height t hheight ht
  have hh:=hb data c κ A hA href reverse n hn U hU tstar r σ hσ t
  have hnorm : ‖t‖≤height := by simpa only [Real.norm_eq_abs,abs_le,Set.mem_Icc] using ht
  have hbound : A*C*(1+‖t‖)^K≤A*C*(1+height)^K := by gcongr
  grind [rawMoment_mono]
