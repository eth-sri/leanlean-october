module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve
open CanonicalCubeSeparation FirstPassCubeLabels

def actualLongCoefficient {ι:Type*}(p:ι→Eis)(Ψ:Eis→*ℂ)(m:Eis)(H₀ B ξ:ℝ)
    (I:EisIdeal)(v:ι→₀ℕ) : ℂ :=
  separatedCubeCoefficient
    (fun u:ι→₀ℕ=>reopenedCubeCoefficient H₀ (rowTwist Ψ m (idealGenerator I) 1)
      ⟮primeProduct p u.support u⟯)
    (fun u:ι→₀ℕ=>𝒩 ⟮primeProduct p u.support u⟯) B ξ v

theorem actualLongCoefficient_uniform (eps:ℝ)(heps:0<eps) :
    ∃C:ℝ,0<C ∧ ∀{ι:Type*}(p:ι→Eis)(_hp:∀i,p i≠0)(Ψ:Eis→*ℂ)(_hΨ:∀x,‖Ψ x‖≤1)
      (m:Eis)(H₀ B ξ:ℝ)(I:EisIdeal)(v:ι→₀ℕ),0<B→
      B≤‖ConcreteTraceCRT.eisEmbedding <| primeProduct p v.support v‖^2→
      ‖ConcreteTraceCRT.eisEmbedding <| primeProduct p v.support v‖^2≤Real.exp 1*B→
      ‖actualLongCoefficient p Ψ m H₀ B ξ I v‖≤C*(Real.exp 1*B)^eps := by
  obtain ⟨C,hC,hbound⟩:=reopenedCubeCoefficient_small_power eps heps
  refine ⟨C*Real.exp (1/2),mul_pos hC <| Real.exp_pos _,?_⟩
  intro ι p hp Ψ hΨ m H₀ B ξ I v hB hlo hhi
  have hne:⟮primeProduct p v.support v⟯≠0 := by
    apply Ideal.span_singleton_eq_bot.not.mpr
    exact Finset.prod_ne_zero_iff.mpr fun i hi=>pow_ne_zero _ <| hp i
  rw [eisEmbedding_norm_sq_eq_absNorm_span] at hlo hhi
  have hb :=
    hbound H₀ (rowTwist Ψ m (idealGenerator I) 1)
      (rowTwist_norm Ψ hΨ m (idealGenerator I) 1) _ hne |>.trans <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhi heps.le) hC.le
  have hs:=separatedCubeCoefficient_bound
    (fun u:ι→₀ℕ=>reopenedCubeCoefficient H₀ (rowTwist Ψ m (idealGenerator I) 1)
      ⟮primeProduct p u.support u⟯)
    (fun u =>𝒩 ⟮primeProduct p u.support u⟯) B ξ
    (C*(Real.exp 1*B)^eps) hB (by positivity) v hlo hhi hb
  unfold actualLongCoefficient
  convert hs using 1 ; ring

theorem actualLongCoefficient_complete
    (S:EisIdeals)(D:ℕ)(hbad:fixedBadPrimes⊆S)
    (Ψ:Eis→*ℂ)(m:Eis)(H₀ B ξ:ℝ)(I:EisIdeal)
    (v:primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ) :
    actualLongCoefficient (poolPrimary <| InitialMeanSquare.outsideSquarefreeIdeals S D)
      Ψ (m*excludedGenerator S) H₀ B ξ I v=
    separatedCubeCoefficient
      (fun u=>reopenedCubeCoefficient H₀ (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) 1)
        <| cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) u)
      (fun u=>𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) u)) B ξ v := by
  simp only [actualLongCoefficient,cubeIdeal_eq_primeProduct_span _
    <| InitialMeanSquare.outsideSquarefree_admissible S D hbad]

open scoped SchwartzMap ContDiff
open JointLogSeparation

theorem actual_long_bin_normalized_energy
    {σ : Type*} [DecidableEq σ]
    (S : EisIdeals) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (hSp : ∀P∈S,Prime P)
    (Q : Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ))
    (labels : EisIdeals) (Ψ : Eis →* ℂ) (m : Eis) (W : ℝ → ℂ)
    (a b : ℝ) (ha : 0 < a) (hb : 0≤b) (hs : Function.support W ⊆ Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (V : 𝒮ℂ)
    (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (Z r cubeLength Vheight H₀ K E : ℝ) (d : ℕ)
    (hZ : 0 < Z) (hD : b*Z^(r+3*cubeLength)≤D) (hK : 0 < K) (hE : 0 ≤ E)
    (hn : ∀ v ∈ Q, Z^cubeLength ≤ 𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v))
    (hn' : ∀ v ∈ Q, 𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ≤ Real.exp 1*Z^cubeLength)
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
    (∀ ξ : ℝ, Z^(-r-2*cubeLength-Vheight)*rowFamilyEnergy labels (fun I z =>
      varyingReopenedRow (poolPrimary F) (poolPrimary_ne_zero F hF)
        (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Q
        (separatedCubeCoefficient (β I) n (Z^cubeLength) ξ) Ψ m (idealGenerator I)
        (fun v T => primeMark slots lists weights (T∪v.support)*frequencyTwist V ξ (columnLog (poolPrimary F) (Z^r) T)) z) K ≤
      E*(1+|ξ|)^(2*d)) →
    Z^(-Vheight)*rowFamilyEnergy labels (fun I z =>
      markedReopenedCubeBin S D Q Ψ m (idealGenerator I) z W (Z^(r+3*cubeLength)) H₀ slots lists weights) K ≤
      E *
        (∫ ξ : ℝ, ‖reopeningCoefficient W a b ha hs hW ξ‖*(1+|ξ|)^d)^2 := by
  dsimp only
  let F:=InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF:=InitialMeanSquare.outsideSquarefree_admissible S D hbad
  let : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal:=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  let β:=fun I v=>reopenedCubeCoefficient H₀ (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) 1) <| cubeIdeal F v
  let n:=fun v=>𝒩 (cubeIdeal F v)
  intro hsource
  have hpoint:∀ξ:ℝ,rowFamilyEnergy labels (fun I z=>
      varyingReopenedRow (poolPrimary F) (poolPrimary_ne_zero F hF) (poolPrimary_coprime F hF)
        (poolPrimary_good F hF) Finset.univ Q (separatedCubeCoefficient (β I) n (Z^cubeLength) ξ)
        Ψ m (idealGenerator I)
        (fun v T=>primeMark slots lists weights (T∪v.support)*frequencyTwist V ξ (columnLog (poolPrimary F) (Z^r) T)) z) K≤
      Z^(r+2*cubeLength+Vheight)*E*(1+|ξ|)^(2*d) := by
    intro ξ
    have hh:=mul_le_mul_of_nonneg_left (hsource ξ) <| Real.rpow_nonneg hZ.le <| r+2*cubeLength+Vheight
    rw [←mul_assoc,show Z^(r+2*cubeLength+Vheight)*Z^(-r-2*cubeLength-Vheight)=1 by
      rw [←Real.rpow_add hZ]
      convert Real.rpow_zero Z using 2 ; ring,one_mul] at hh
    simpa only [mul_assoc] using hh
  have hbnd:=markedReopenedCubeBin_energy S D hbad hSp Q labels Ψ m W a b ha hb hs hW V hV
    (Z^cubeLength) (Z^r) (Z^(r+3*cubeLength)) H₀ K (Z^(r+2*cubeLength+Vheight)*E) d
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) (by
      rw [←Real.rpow_mul_natCast hZ.le,←Real.rpow_add hZ]
      congr 1
      ring) hD hK (by positivity)
    hn hn' slots lists weights hpoint
  have hc:Z^(-Vheight)*((Z^cubeLength)^2*Z^r)⁻¹*Z^(r+2*cubeLength+Vheight)=1 := by
    rw [←Real.rpow_mul_natCast hZ.le,←Real.rpow_add hZ,←Real.rpow_neg hZ.le,
      ←Real.rpow_add hZ,←Real.rpow_add hZ]
    convert Real.rpow_zero Z using 2 ; ring
  apply mul_le_mul_of_nonneg_left hbnd (Real.rpow_nonneg hZ.le <| -Vheight) |>.trans_eq
  grind

end OAI.SevenEighths.InverseMoment
