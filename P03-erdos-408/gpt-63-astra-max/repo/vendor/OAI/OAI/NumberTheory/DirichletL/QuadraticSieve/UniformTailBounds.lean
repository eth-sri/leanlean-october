module

public import OAI.NumberTheory.DirichletL.MeanSquare.TransformedColumns

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Finset
open scoped Classical LSeries.notation ArithmeticFunction.Moebius ContDiff

namespace CanonicalQuadraticSieve
open CompletedGauss IdealMobiusDivisorSum

theorem product_fiber_card (P : Finset (Ideal O×Ideal O)) (I : Ideal O) (hI : I≠0) :
    (P.filter fun p => p.1*p.2=I).card≤(idealDivisors I).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    apply mem_idealDivisors hI |>.mpr
    rw [←Finset.mem_filter.mp hp |>.2]
    exact dvd_mul_right _ _
  · intro p hp q hq he
    have hp' := Finset.mem_filter.mp hp |>.2
    have hq' := Finset.mem_filter.mp hq |>.2
    have hz : p.1≠0 := by intro hz; simp only [hz,zero_mul] at hp'; exact hI hp'.symm
    apply Prod.ext he
    apply mul_left_cancel₀ hz
    rw [hp',he,hq']

end CanonicalQuadraticSieve

namespace CompletedGauss

section
open CanonicalQuadraticSieve ConcretePrimeRowBridge

def shortCubeRange (H₀ : ℝ) : Finset <| Ideal O :=
  idealsUpTo ⌈H₀⌉₊ |>.filter fun H => 𝒩 H<H₀

theorem mem_shortCubeRange (H₀ : ℝ) (H : Ideal O) :
    H∈shortCubeRange H₀ ↔ H≠0 ∧ 𝒩 H<H₀ := by
  rw [shortCubeRange,Finset.mem_filter,mem_idealsUpTo]
  constructor
  · grind
  · rintro ⟨hH,hn⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr fun hz => hH <| Ideal.absNorm_eq_zero_iff.mp hz,
      Nat.cast_le.mp <| hn.le.trans <| Nat.le_ceil H₀⟩,hn⟩

theorem cube_inverse_weight_norm (Ψ : O →* ℂ) (hΨ : ∀z,‖Ψ z‖≤1) (H : Ideal O) :
    ‖(UniqueFactorizationMonoid.moebius H:ℂ)*cubeWeight Ψ H‖≤1/𝒩 H := by
  have hang : ‖FiniteGaussPhase.angularFactor <| primaryGenerator H‖≤1 := by
    by_cases hz : primaryGenerator H=0
    · simp [hz,FiniteGaussPhase.angularFactor]
    · exact FiniteGaussPhase.norm_angularFactor _ hz |>.le
  have hw : ‖cubeWeight Ψ H‖≤1/𝒩 H := by
    change ‖star (FiniteGaussPhase.angularFactor <| primaryGenerator H)^3*Ψ (primaryGenerator H)^3/(Ideal.absNorm H:ℂ)‖≤_
    rw [norm_div,norm_mul,norm_pow,norm_pow,norm_star,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ <| Nat.cast_nonneg _
    have h1 : ‖FiniteGaussPhase.angularFactor <| primaryGenerator H‖^3≤1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hang 3
    have h2 : ‖Ψ <| primaryGenerator H‖^3≤1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hΨ _) 3
    nlinarith [pow_nonneg (norm_nonneg <| Ψ <| primaryGenerator H) 3]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (QuadraticInitialBound.norm_ideal_moebius_le_one H) |>.trans hw

end

end CompletedGauss

namespace CanonicalQuadraticSieve
open CompletedGauss

theorem squarefree_all_column_energy {n : Type*} [Fintype n]
    (cols : n → Ideal O) (hinj : Function.Injective cols) (X K : ℝ)
    (hcols : ∀j,Squarefree (cols j) ∧ 𝒩 (cols j)≤X) (a : n → ℂ) :
    (∑k : idealRange K,‖∑j,quadraticRow k.val (primaryGenerator <| cols j)*a j‖^2)≤
      4*sieveNorm X K*∑j,‖a j‖^2 := by
  classical
  let sector (E : fixedBadPrimes.powerset) := {j : n // badPrimeSector (cols j)=E}
  have hsector (E : fixedBadPrimes.powerset) :
      (∑k : idealRange K,‖∑j : sector E,quadraticRow k.val (primaryGenerator <| cols j.val)*a j.val‖^2)≤
        sieveNorm X K*∑j : sector E,‖a j.val‖^2 := by
    let good : sector E → Ideal O := fun j => goodSquarefreePart <| cols j.val
    have hg : Function.Injective good := by
      intro i j hij
      apply Subtype.ext
      apply hinj
      exact goodSquarefreePart_injective_on_sector _ _ (hcols i.val).1 (hcols j.val).1
        (i.property.trans j.property.symm) hij
    have hgood (j : sector E) :=
      mem_idealRange.mp <| goodSquarefreePart_mem_idealRange _ (hcols j.val).1 X (hcols j.val).2
    let B : Matrix (sector E) (idealRange K) ℂ := fun j k => quadraticRow k.val <| primaryGenerator <| good j
    have hB := family_squared_norm_le good (fun k : idealRange K => k.val) hg Subtype.val_injective X K
      hgood fun k => mem_idealRange.mp k.property
    change ‖FiniteSieveOperator.operator B‖^2≤sieveNorm X K at hB
    have hBT : B.conjTranspose=(fun k j => quadraticRow k.val <| primaryGenerator <| good j) := by
      ext k j
      exact canonical_quadraticRow_star _ (mem_idealRange.mp k.property).1 _
    have he := FiniteSieveOperator.energy_bound B.conjTranspose fun j => a j.val
    rw [FiniteSieveOperator.operator_conjTranspose_norm,hBT] at he
    have hrow (k : idealRange K) :
        (∑j : sector E,quadraticRow k.val (primaryGenerator <| cols j.val)*a j.val)=
          quadraticRow k.val (primaryGenerator <| sectorBadIdeal E)*
          ∑j : sector E,quadraticRow k.val (primaryGenerator <| good j)*a j.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hq : quadraticRow k.val (primaryGenerator <| cols j.val)=
          quadraticRow k.val (primaryGenerator <| sectorBadIdeal E)*quadraticRow k.val (primaryGenerator <| good j) := by
        conv_lhs => rw [←sector_bad_good_product (cols j.val) (hcols j.val).1 E j.property]
        rw [primaryGenerator_mul,canonical_quadraticRow_argument_mul _ (mem_idealRange.mp k.property).1]
      rw [hq]
      ring
    have hpoint (k : idealRange K) :
        ‖∑j : sector E,quadraticRow k.val (primaryGenerator <| cols j.val)*a j.val‖^2≤
          ‖∑j : sector E,quadraticRow k.val (primaryGenerator <| good j)*a j.val‖^2 := by
      rw [hrow,norm_mul]
      apply pow_le_pow_left₀ <| by positivity
      exact mul_le_of_le_one_left (norm_nonneg _) <| quadraticRow_norm_le_one _ _
    exact Finset.sum_le_sum (fun k _ => hpoint k) |>.trans
      <| he.trans <| mul_le_mul_of_nonneg_right hB <| by positivity
  have hpoint (k : idealRange K) :
      ‖∑j,quadraticRow k.val (primaryGenerator <| cols j)*a j‖^2≤
        4*∑E : fixedBadPrimes.powerset,‖∑j : sector E,quadraticRow k.val (primaryGenerator <| cols j.val)*a j.val‖^2 := by
    rw [←Fintype.sum_fiberwise fun j => badPrimeSector <| cols j]
    have hn := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le Finset.univ (∑j : sector ·,quadraticRow k.val (primaryGenerator <| cols j.val)*a j.val)) 2
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : fixedBadPrimes.powerset => (1:ℝ))
      (‖∑j : sector ·,quadraticRow k.val (primaryGenerator <| cols j.val)*a j.val‖)
    have hcard : Fintype.card fixedBadPrimes.powerset=4 := by
      rw [Fintype.card_coe,fixedBadPrimes_powerset_card]
    apply hn.trans
    simpa [hcard,fixedBadPrimes_card] using hc
  calc
    _ ≤ 4*∑E : fixedBadPrimes.powerset,∑k : idealRange K,‖∑j : sector E,quadraticRow k.val (primaryGenerator <| cols j.val)*a j.val‖^2 :=
      le_of_le_of_eq (Finset.sum_le_sum fun k _ => hpoint k) <| by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ 4*∑E : fixedBadPrimes.powerset,sieveNorm X K*∑j : sector E,‖a j.val‖^2 := by
      gcongr with E
      exact hsector E
    _ = _ := by
      rw [←Finset.mul_sum,Fintype.sum_fiberwise (fun j => badPrimeSector <| cols j) fun j => ‖a j‖^2]
      ring

end CanonicalQuadraticSieve

end OAI

namespace OAI.SecondPassArithmetic
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open FirstPassCubeLabels (columnLog primeProductNorm)
open FirstCauchyArithmetic (supportMobius activeGaussRowFactor)
open JointLogSeparation (frequencyTwist frequencyTwist_apply)

variable (A : ℕ)

theorem full_uniform_secondPairRadialMode_tail :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (hg : ∀ i, lambda ∉ ⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2),
    ∀ (S T : Finset ι) (e : O), e ≠ 0 → ∀ (W : 𝒮ℂ) (Y H : ℝ),
      0 < Y → 0 ≤ H →
      let n := ∏ i : activeSupport T S, p i.val
      let scale := Y / (‖eisEmbedding e‖^2 * ‖eisEmbedding n‖^2)
      (∑' k : {k : O // H ≤ scale * ‖eisEmbedding k‖^2},
        ‖secondPairRadialMode p hp hg hinj S T e k.val W Y‖) ≤
      Y / ‖eisEmbedding n‖ *
        (C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /
          (min 1 scale^2 * (1+H)^A)) := by
  obtain ⟨s,C,hC,hbound⟩ := EisensteinSchwartzPoisson.paperRadialFourier_lattice_tail A
  refine ⟨s,C,hC,?_⟩
  intro ι _ p hp _ hg hinj hc
    S T e he W Y H hY hH
  dsimp only
  let n := ∏ i : activeSupport T S, p i.val
  let scale := Y / (‖eisEmbedding e‖^2 * ‖eisEmbedding n‖^2)
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => hp i.val
  have hnorm := norm_pos_iff.mpr <| eisEmbedding_ne_zero hn
  have hscale := div_pos hY
    <| mul_pos (sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero he) <| sq_pos_of_pos hnorm
  let tailSet := {k | H ≤ scale * ‖eisEmbedding k‖^2}
  let c := Y / ‖eisEmbedding n‖
  have hc0 := div_pos hY hnorm |>.le
  have hpnt (k : tailSet) : ‖secondPairRadialMode p hp hg hinj S T e k.val W Y‖ ≤
      c * ‖EisensteinSchwartzPoisson.paperRadialFourier W <| scale * ‖eisEmbedding k.val‖^2‖ := by
    have ha : Y * ‖eisEmbedding k.val‖^2 / (‖eisEmbedding e‖^2 * ‖eisEmbedding n‖^2) =
        scale * ‖eisEmbedding k.val‖^2 := by dsimp [scale]; ring
    simp only [secondPairRadialMode, norm_mul]
    change ‖(Y : ℂ) / (‖eisEmbedding n‖ : ℂ)‖ * _ * _ ≤ _
    rw [ha, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hY, abs_of_pos hnorm]
    exact mul_le_of_le_one_right (by positivity)
      <| activeGaussRowFactor_norm_le_one p hp hg hinj hc T S e k.val
  have hmajor :=
    EisensteinSchwartzPoisson.paperRadialFourier_lattice_summable_norm W scale hscale |>.subtype tailSet |>.mul_left c
  exact le_trans (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpnt hmajor |>.tsum_le_tsum hpnt hmajor) <| le_of_eq_of_le tsum_mul_left <| mul_le_mul_of_nonneg_left (hbound W scale H hscale hH) hc0

theorem full_uniform_secondPairRadialMode_remainder :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (hg : ∀ i, lambda ∉ ⟮p i⟯)
      (hinj : Function.Injective (spans p))
      (_hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2),
    ∀ (S T : Finset ι) (e : O), e ≠ 0 → ∀ (W : 𝒮ℂ) (Y H : ℝ),
      0 < Y → 0 ≤ H → ∀ K : Finset O,
      let n := ∏ i : activeSupport T S, p i.val
      let scale := Y / (‖eisEmbedding e‖^2 * ‖eisEmbedding n‖^2)
      (∀ k : O, k ∉ K → H ≤ scale * ‖eisEmbedding k‖^2) →
      ‖∑' k : {k : O // k ∉ K}, secondPairRadialMode p hp hg hinj S T e k.val W Y‖ ≤
        (Y/‖eisEmbedding n‖) *
          ((C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/((min 1 scale)^2*(1+H)^A)) := by
  obtain ⟨s,C,hC,hb⟩ := full_uniform_secondPairRadialMode_tail A
  refine ⟨s,C,hC,?_⟩
  intro ι _ p hp _ hg hinj hc
  have hb := hb p hp hg hinj hc
  intro S T e he W Y H hY hH K
  dsimp only
  intro hK
  let n := ∏ i : activeSupport T S, p i.val
  let scale := Y / (‖eisEmbedding e‖^2 * ‖eisEmbedding n‖^2)
  let small := {k | k ∉ K}
  let large := {k | H ≤ scale * ‖eisEmbedding k‖^2}
  let f : small → large := fun k => ⟨k.val,hK k.val k.property⟩
  have hi : Function.Injective f := fun a b heq => Subtype.ext (congrArg (fun z => z.val) heq)
  have hs := secondPairRadialMode_summable_norm p hp hg hinj hc S T e he W Y hY
  exact le_trans
    (norm_tsum_le_tsum_norm (hs.subtype small))
    (le_trans
      ((hs.subtype small).tsum_le_tsum_of_inj f hi (fun _ _ => norm_nonneg _) (fun _ => le_rfl)
        (hs.subtype large))
      (hb S T e he W Y H hY hH))

theorem full_uniform_residualSecondMode_tail_bound :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (hg : ∀ i, lambda ∉ ⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2),
    ∀ (F G : Finset ι) (Ψ₁ Ψ₂ : O →* ℂ) (m c d : O) (H₁ H₂ : Finset ι → ℂ)
      (e : O), e ≠ 0 → ∀ (W : 𝒮ℂ) (Y H : ℝ), 0 < Y → 0 ≤ H → ∀ K : Finset O,
      (∀ S ∈ (F\G).powerset, ∀ T ∈ (F\G).powerset, Disjoint S T →
        residualPairWeight p hg Ψ₁ Ψ₂ m c d H₁ H₂ S T ≠ 0 →
        ∀ k : O, k ∉ K →
          H ≤ Y / (‖eisEmbedding e‖^2 * ‖eisEmbedding <| ∏ i : activeSupport T S, p i.val‖^2) *
            ‖eisEmbedding k‖^2) →
      ‖∑' k : {k : O // k ∉ K}, residualSecondMode p hp hg hinj F G Ψ₁ Ψ₂ m c d H₁ H₂ e k.val W Y‖ ≤
      residualTailCost p hg F G Ψ₁ Ψ₂ m c d H₁ H₂ e Y H A (C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) := by
  obtain ⟨s,C,hC,hb⟩ := full_uniform_secondPairRadialMode_remainder A
  refine ⟨s,C,hC,?_⟩
  intro ι _ p hp _ hg hinj hc
  have hb := hb p hp hg hinj hc
  intro F G Ψ₁ Ψ₂ m c d H₁ H₂ e he W Y H hY hH K hK
  rw [residualSecondMode_tail_eq p hp hg hinj F G Ψ₁ Ψ₂ m c d H₁ H₂ e he W Y hY K]
  unfold residualTailCost
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro S hS
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro T hT
  by_cases hd : Disjoint S T
  · simp only [ite_eq_left hd, norm_mul]
    by_cases hw : residualPairWeight p hg Ψ₁ Ψ₂ m c d H₁ H₂ S T = 0
    · simp [*]
    · exact mul_le_mul_of_nonneg_left (hb S T e he W Y H hY hH K <| hK S hS T hT hd hw) <| norm_nonneg _
  · simp [hd]

theorem full_uniform_secondSourceTail_bound :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (hg : ∀ i, lambda ∉ ⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2),
    ∀ (F : Finset ι) (Ψ : O →* ℂ) (m c d : O) (Hcol : Finset ι → ℂ)
      (W : 𝒮ℂ) (Y H : ℝ), 0 < Y → 0 ≤ H →
      ∀ K : Finset ι → Finset ι → Finset O,
      (∀ G ∈ F.powerset, ∀ E : G.powerset,
        ∀ S ∈ (F\G).powerset, ∀ T ∈ (F\G).powerset, Disjoint S T →
        residualPairWeight p hg Ψ Ψ m c d (fun U => Hcol <| G∪U) (fun U => Hcol <| G∪U) S T ≠ 0 →
        ∀ k : O, k ∉ K G E.val →
          H ≤ Y / (‖eisEmbedding <| primeSubsetGenerator (spans p) E.val‖^2 *
            ‖eisEmbedding <| ∏ i : activeSupport T S, p i.val‖^2) * ‖eisEmbedding k‖^2) →
      ‖secondSourceTail p hp hg hinj F Ψ m c d Hcol W Y K‖ ≤
      ∑ G ∈ F.powerset, ∑ E : G.powerset, ‖secondSourceCommonCoefficient p hg Ψ m c d G E.val‖ *
        residualTailCost p hg F G Ψ Ψ m c d (fun U => Hcol <| G∪U) (fun U => Hcol <| G∪U)
          (primeSubsetGenerator (spans p) E.val) Y H A
          (C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) := by
  obtain ⟨s,C,hC,hb⟩ := full_uniform_residualSecondMode_tail_bound A
  refine ⟨s,C,hC,?_⟩
  intro ι _ p hp _ hg hinj hc
  have hb := hb p hp hg hinj hc
  intro F Ψ m c d Hcol W Y H hY hH K hK
  unfold secondSourceTail
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro G hG
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro E hE
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ <| norm_nonneg _
  simp_rw [← residualSecondMode_eq_frequencyKernel p hp hg hinj F G E.val
    (Finset.mem_powerset.mp E.property) Ψ Ψ m c d (fun U => Hcol <| G∪U) fun U => Hcol <| G∪U]
  exact hb F G Ψ Ψ m c d (fun U => Hcol <| G∪U) (fun U => Hcol <| G∪U)
    (primeSubsetGenerator (spans p) E.val) (primeSubsetGenerator_ne_zero _ _)
    W Y H hY hH (K G E.val) <| hK G hG E

end OAI.SecondPassArithmetic
