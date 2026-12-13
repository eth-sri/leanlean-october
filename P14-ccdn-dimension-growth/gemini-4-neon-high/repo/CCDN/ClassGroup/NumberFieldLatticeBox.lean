/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.NormPolynomial
public import CCDN.ClassGroup.NumberFieldEuclideanLattice
public import CCDN.ClassGroup.TwoTorsion
public import CCDN.Height.Box
import CCDN.ClassGroup.BalancedGenerator
import CCDN.ForMathlib.FieldTheory

@[expose] public section
namespace CCDN
noncomputable section
open NumberField NumberField.InfinitePlace MeasureTheory MeasureTheory.Measure
open scoped NumberField Pointwise NNReal

variable (K : Type*) [Field K] [NumberField K]

def boundedSquareNormIntegers (B : ℝ) : Set (𝓞 K) :=
  {β | β ≠ 0 ∧ (∀ w : InfinitePlace K, w (β : K) ≤ B) ∧ ∃ m : ℕ, (Algebra.norm ℤ β).natAbs = m ^ 2}

lemma boundedSquareNormIntegers_finite (B : ℝ) : (boundedSquareNormIntegers K B).Finite :=
  ((Embeddings.finite_of_norm_le K ℂ B).preimage (f := fun β : 𝓞 K => (β : K))
    RingOfIntegers.coe_injective.injOn).subset fun β hβ => ⟨β.isIntegral_coe, fun φ => hβ.2.1 (InfinitePlace.mk φ)⟩

theorem classGroupTwoTorsionCard_le_boundedSquareNormIntegers :
    classGroupTwoTorsionCard K ≤
      (boundedSquareNormIntegers K (9 * |(discr K : ℝ)| ^ (1 / (Module.finrank ℚ K : ℝ)))).ncard := by
  obtain ⟨β, hinj, hβ⟩ := exists_injective_balanced_two_torsion_generators K
  rw [classGroupTwoTorsionCard, ← Set.ncard_range_of_injective hinj]
  refine Set.ncard_le_ncard ?_ (boundedSquareNormIntegers_finite K _)
  rintro _ ⟨c, rfl⟩
  obtain ⟨h0, hw, J, _, _, hnorm⟩ := hβ c
  exact ⟨h0, fun w => (hw w).le, Ideal.absNorm (J : Ideal (𝓞 K)), hnorm⟩

def squareNormTranslateFiber (β : 𝓞 K) (B : ℝ) : Set (𝓞 K) :=
  {α | α ∈ boundedSquareNormIntegers K B ∧ ∃ x : ℤ, α = algebraMap ℤ (𝓞 K) x - β}

lemma squareNormTranslateFiber_finite (β : 𝓞 K) (B : ℝ) : (squareNormTranslateFiber K β B).Finite :=
  (boundedSquareNormIntegers_finite K B).subset fun _ h => h.1

def signedNormCurveLocus (β : 𝓞 K) (ε : ℤ) : Set (RatPoint 2) :=
  zeroLocus (MvPolynomial.map (Int.castRingHom ℚ) (signedNormCurvePolynomial K β ε))

theorem squareNormTranslateFiber_count_le (β : 𝓞 K) {B : ℝ}
    (hβ : ∀ w : InfinitePlace K, w (β : K) ≤ B) :
    (squareNormTranslateFiber K β B).ncard ≤
      count (signedNormCurveLocus K β 1) (max (2 * B) (Real.sqrt (B ^ Module.finrank ℚ K))) +
      count (signedNormCurveLocus K β (-1)) (max (2 * B) (Real.sqrt (B ^ Module.finrank ℚ K))) := by
  classical
  let S := squareNormTranslateFiber K β B
  let H := max (2 * B) (Real.sqrt (B ^ Module.finrank ℚ K))
  let Z := signedNormCurveLocus K β 1 ∪ signedNormCurveLocus K β (-1)
  choose x hx using fun α : S => α.2.2
  choose m hm using fun α : S => α.2.1.2.2
  have hpoint (α : S) : ![(m α : ℤ), x α] ∈ integralPoints Z H := by
    refine mem_integralPoints.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · have hnorm : ((Algebra.norm ℤ α.1).natAbs : ℝ) ≤ B ^ Module.finrank ℚ K := by
          have he : (∏ w : InfinitePlace K, w (α.1 : K) ^ mult w) = ((Algebra.norm ℤ α.1).natAbs : ℝ) := by
            rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]; norm_cast
            exact (Nat.cast_natAbs (Algebra.norm ℤ α.1)).symm
          rw [← he, ← sum_mult_eq (K := K), ← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
            pow_le_pow_left₀ (apply_nonneg _ _) (α.2.1.2.1 w) _
        have hsq : (m α : ℝ) ^ 2 ≤ B ^ Module.finrank ℚ K := by rw [← Nat.cast_pow, ← hm α]; exact hnorm
        change |((m α : ℤ) : ℝ)| ≤ H
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (m α))]
        exact (Real.le_sqrt_of_sq_le hsq).trans (le_max_right _ _)
      · let w : InfinitePlace K := Classical.arbitrary _
        have hxK : (x α : K) = (α.1 : K) + (β : K) := by
          have h := congrArg (fun z : 𝓞 K => (z : K)) (hx α)
          simp only [map_sub, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply] at h
          change (α.1 : K) = (x α : K) - (β : K) at h
          exact (eq_sub_iff_add_eq.mp h).symm
        have hle : |(x α : ℝ)| ≤ 2 * B := calc
          |(x α : ℝ)| = w (x α : K) := by rw [w.map_intCast, Int.norm_eq_abs]
          _ = w ((α.1 : K) + (β : K)) := congrArg w hxK
          _ ≤ w (α.1 : K) + w (β : K) := w.val.add_le _ _
          _ ≤ 2 * B := by linarith [α.2.1.2.1 w, hβ w]
        exact hle.trans (le_max_left _ _)
    · rcases square_norm_yields_signedNormCurve_point K β (x α) (m α) (hx α ▸ hm α) with h | h
      · left; exact show MvPolynomial.eval (Int.castRingHom ℚ ∘ ![(m α : ℤ), x α]) _ = 0 by
          rw [MvPolynomial.eval_map]
          exact (MvPolynomial.hom_eval₂ _ (RingHom.id ℤ) (Int.castRingHom ℚ) ![(m α : ℤ), x α]).symm.trans
            (by change (Int.castRingHom ℚ) (MvPolynomial.eval _ _) = 0; rw [h, map_zero])
      · right; exact show MvPolynomial.eval (Int.castRingHom ℚ ∘ ![(m α : ℤ), x α]) _ = 0 by
          rw [MvPolynomial.eval_map]
          exact (MvPolynomial.hom_eval₂ _ (RingHom.id ℤ) (Int.castRingHom ℚ) ![(m α : ℤ), x α]).symm.trans
            (by change (Int.castRingHom ℚ) (MvPolynomial.eval _ _) = 0; rw [h, map_zero])
  have hcard : S.ncard ≤ count Z H := by
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe, count] using
      Nat.card_le_card_of_injective (fun α : S => (⟨![(m α : ℤ), x α], hpoint α⟩ : integralPoints Z H))
        fun α γ he => Subtype.ext (by
          have h : x α = x γ := congrArg (fun p : integralPoints Z H => p.1 1) he
          rw [hx α, hx γ, h])
  exact hcard.trans (count_union_le _ _ _)

abbrev IntegerTranslationQuotient := (𝓞 K) ⧸ AddSubgroup.zmultiples (1 : 𝓞 K)

def boundedSquareNormTranslationClasses (B : ℝ) : Finset (IntegerTranslationQuotient K) := by
  classical
  exact (boundedSquareNormIntegers_finite K B).toFinset.image (fun α : 𝓞 K => (α : IntegerTranslationQuotient K))

theorem exists_norm_curve_family (B : ℝ) :
    ∃ β : (boundedSquareNormTranslationClasses K B) → 𝓞 K,
      Function.Injective β ∧ (∀ q, ∀ w : InfinitePlace K, w (β q : K) ≤ B) ∧
      (boundedSquareNormIntegers K B).ncard ≤
        ∑ q : boundedSquareNormTranslationClasses K B,
          (count (signedNormCurveLocus K (β q) 1) (max (2 * B) (Real.sqrt (B ^ Module.finrank ℚ K))) +
           count (signedNormCurveLocus K (β q) (-1)) (max (2 * B) (Real.sqrt (B ^ Module.finrank ℚ K)))) := by
  classical
  let Q := boundedSquareNormTranslationClasses K B
  let sf := (boundedSquareNormIntegers_finite K B).toFinset
  choose r hr hq using fun q : Q => Finset.mem_image.mp q.2
  let β : Q → 𝓞 K := fun q => -r q
  have hb (q : Q) (w : InfinitePlace K) : w (β q : K) ≤ B := by
    change w.val (-((r q : 𝓞 K) : K)) ≤ B; rw [AbsoluteValue.map_neg]
    exact ((boundedSquareNormIntegers_finite K B).mem_toFinset.mp (hr q)).2.1 w
  refine ⟨β, fun q t h => Subtype.ext (by rw [← hq q, ← hq t, neg_injective h]), hb, ?_⟩
  let tf (q : Q) := (squareNormTranslateFiber_finite K (β q) B).toFinset
  have hcover : sf ⊆ Finset.univ.biUnion tf := fun α hα => by
    let q : Q := ⟨(α : IntegerTranslationQuotient K), Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
    obtain ⟨x, hx⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp (hq q).symm)
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
      (squareNormTranslateFiber_finite K (β q) B).mem_toFinset.mpr
        ⟨(boundedSquareNormIntegers_finite K B).mem_toFinset.mp hα, x, ?_⟩⟩
    have hx' : algebraMap ℤ (𝓞 K) x = α - r q := by simpa using hx
    change α = algebraMap ℤ (𝓞 K) x - -r q; rw [hx']; abel
  calc _ = sf.card := Set.ncard_eq_toFinset_card _ _
    _ ≤ ∑ q : Q, (tf q).card := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ = ∑ q : Q, (squareNormTranslateFiber K (β q) B).ncard :=
      Finset.sum_congr rfl fun q _ => (Set.ncard_eq_toFinset_card _ _).symm
    _ ≤ _ := Finset.sum_le_sum fun q _ => squareNormTranslateFiber_count_le K (β q) (hb q)

def boundedArchimedeanIntegers (B : ℝ) : Set (𝓞 K) := {α | ∀ w : InfinitePlace K, w (α : K) ≤ B}

lemma boundedArchimedeanIntegers_finite (B : ℝ) : (boundedArchimedeanIntegers K B).Finite :=
  ((Embeddings.finite_of_norm_le K ℂ B).preimage (f := fun β : 𝓞 K => (β : K))
    RingOfIntegers.coe_injective.injOn).subset fun β hβ => ⟨β.isIntegral_coe, fun φ => hβ (InfinitePlace.mk φ)⟩

def boundedSmallSubfieldIntegers (B : ℝ) : Set (𝓞 K) :=
  {β | β ∈ boundedArchimedeanIntegers K B ∧
    ∃ L : IntermediateField ℚ K, 4 * Module.finrank ℚ L ≤ Module.finrank ℚ K ∧ (β : K) ∈ L}

lemma boundedSmallSubfieldIntegers_finite (B : ℝ) : (boundedSmallSubfieldIntegers K B).Finite :=
  (boundedArchimedeanIntegers_finite K B).subset fun _ h => h.1

def smallSubfieldIntegerCountConstant (n : ℕ) : ℝ := (2 : ℝ) ^ n * (2 * Real.sqrt (n : ℝ) + 1) ^ n

lemma smallSubfieldIntegerCountConstant_pos (n : ℕ) : 0 < smallSubfieldIntegerCountConstant n := by
  unfold smallSubfieldIntegerCountConstant; positivity

private lemma boundedArchimedeanIntegers_separated_count {B : ℝ} (hB : 0 ≤ B) :
    ((boundedArchimedeanIntegers K B).ncard : ℝ) ≤
      (2 * Real.sqrt (Module.finrank ℚ K) * B + 1) ^ Module.finrank ℚ K := by
  classical
  let E := mixedEmbedding.euclidean.mixedSpace K
  let R := Real.sqrt (Module.finrank ℚ K) * B
  let e : 𝓞 K → E := fun x => euclideanNumberFieldEmbedding K (x : K)
  have he : Function.Injective e := fun _ _ h => RingOfIntegers.coe_injective (euclideanNumberFieldEmbedding_injective K h)
  let s : Finset E := (boundedArchimedeanIntegers_finite K B).toFinset.image e
  have hs : ∀ x ∈ s, ‖x‖ ≤ R := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact euclideanNumberFieldEmbedding_norm_le K hB (z : K) ((boundedArchimedeanIntegers_finite K B).mem_toFinset.mp hz)
  have hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖ := fun x hx y hy hxy => by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
    have hh := one_le_euclidean_norm_integer K (sub_ne_zero.mpr fun h => hxy (congrArg e h))
    change 1 ≤ ‖euclideanNumberFieldEmbedding K ((z : K) - (w : K))‖ at hh
    simpa only [e, map_sub] using hh
  have hd : Set.PairwiseDisjoint (s : Set E) (fun x => Metric.ball x (1 / 2 : ℝ)) := fun x hx y hy hxy =>
    Set.disjoint_left.mpr fun z hzx hzy => by
      have := dist_triangle x z y
      have h1 : dist x z < 1 / 2 := by simpa only [dist_comm] using Metric.mem_ball.mp hzx
      have h2 : dist z y < 1 / 2 := Metric.mem_ball.mp hzy
      have := hsep x hx y hy hxy; rw [← dist_eq_norm] at this; linarith
  have hsub : (⋃ x ∈ s, Metric.ball x (1 / 2 : ℝ)) ⊆ Metric.ball (0 : E) (R + 1 / 2) := fun z hz => by
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    have hzx' := Metric.mem_ball.mp hzx; rw [dist_eq_norm] at hzx'
    exact mem_ball_zero_iff.mpr (by linarith [norm_le_norm_sub_add z x, hs x hx])
  have hm : (s.card : ENNReal) * volume (Metric.ball (0 : E) (1 / 2 : ℝ)) ≤ volume (Metric.ball (0 : E) (R + 1 / 2)) := by
    have hmono : volume (⋃ x ∈ s, Metric.ball x (1 / 2 : ℝ)) ≤ volume (Metric.ball (0 : E) (R + 1 / 2)) := measure_mono hsub
    rw [measure_biUnion_finset hd fun _ _ => measurableSet_ball] at hmono
    simpa only [addHaar_ball_center volume, Finset.sum_const, nsmul_eq_mul] using hmono
  have ht := ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top) hm
  have hR0 : 0 ≤ R := by positivity
  rw [addHaar_ball_of_pos volume (0 : E) (by norm_num : (0 : ℝ) < 1 / 2),
    addHaar_ball_of_pos volume (0 : E) (by linarith : 0 < R + 1 / 2)] at ht
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 2) ^ Module.finrank ℝ E),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (R + 1 / 2) ^ Module.finrank ℝ E)] at ht
  have hv : 0 < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)) (ne_of_lt measure_ball_lt_top)
  have hpow : (s.card : ℝ) * (1 / 2) ^ Module.finrank ℝ E ≤ (R + 1 / 2) ^ Module.finrank ℝ E := by nlinarith only [ht, hv]
  have hscale := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ 2 ^ Module.finrank ℝ E)
  rw [mul_assoc, ← mul_pow, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one,
    show (R + 1 / 2) * 2 = 2 * R + 1 by ring] at hscale
  have hcard : s.card = (boundedArchimedeanIntegers K B).ncard :=
    (Finset.card_image_of_injective _ he).trans (Set.ncard_eq_toFinset_card _ (boundedArchimedeanIntegers_finite K B)).symm
  simpa only [hcard, E, R, mixedEmbedding.euclidean.finrank, mul_assoc] using hscale

theorem boundedSmallSubfieldIntegers_balanced_count {D : ℝ} (hD : 1 ≤ D) :
    ((boundedSmallSubfieldIntegers K (9 * D ^ (1 / (Module.finrank ℚ K : ℝ)))).ncard : ℝ) ≤
      (smallSubfieldIntegerCountConstant (Module.finrank ℚ K) *
        (9 : ℝ) ^ ((Module.finrank ℚ K : ℝ) / 4)) * D ^ (1 / 4 : ℝ) := by
  classical
  let n := Module.finrank ℚ K
  have hn : (0 : ℝ) < n := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  let B := 9 * D ^ (1 / (n : ℝ))
  have hB : 1 ≤ B := by dsimp [B]; linarith [Real.one_le_rpow hD (by positivity : 0 ≤ 1 / (n : ℝ))]
  let T := {L : IntermediateField ℚ K // 4 * Module.finrank ℚ L ≤ n}
  let : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K (Field.exists_primitive_element ℚ K)
  let : Fintype (IntermediateField ℚ K) := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  let sf := (boundedSmallSubfieldIntegers_finite K B).toFinset
  let subSet (L : IntermediateField ℚ K) : Set (𝓞 K) := {β | β ∈ boundedArchimedeanIntegers K B ∧ (β : K) ∈ L}
  have hsubFin (L : IntermediateField ℚ K) : (subSet L).Finite := (boundedArchimedeanIntegers_finite K B).subset fun _ h => h.1
  let tf (L : T) := (hsubFin L.1).toFinset
  have hcover : sf ⊆ Finset.univ.biUnion tf := fun β hβ => by
    have hh := (boundedSmallSubfieldIntegers_finite K B).mem_toFinset.mp hβ
    obtain ⟨L, hL, hβL⟩ := hh.2
    exact Finset.mem_biUnion.mpr ⟨⟨L, hL⟩, Finset.mem_univ _, (hsubFin L).mem_toFinset.mpr ⟨hh.1, hβL⟩⟩
  have hcard : Fintype.card T ≤ 2 ^ n :=
    (Fintype.card_subtype_le _).trans ((Nat.card_eq_fintype_card.symm.trans_le
      (IntermediateField.card_le_two_pow_finrank ℚ K)))
  have hterm (L : T) : ((tf L).card : ℝ) ≤ (2 * Real.sqrt (n : ℝ) + 1) ^ n * B ^ ((n : ℝ) / 4) := by
    have hmn : Module.finrank ℚ L.1 ≤ n := by have := L.2; omega
    let emb : subSet L.1 → boundedArchimedeanIntegers L.1 B := fun β =>
      ⟨⟨⟨(β.1 : K), β.2.2⟩, (isIntegral_algebraMap_iff (R := ℤ) (A := L.1) (B := K)).mp β.1.isIntegral_coe⟩, fun w => by
        obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (K := K) w; exact β.2.1 v⟩
    have hemb : Function.Injective emb := fun _ _ h => Subtype.ext <| RingOfIntegers.coe_injective <|
      congrArg (fun z : boundedArchimedeanIntegers L.1 B => ((z.1 : L.1) : K)) h
    let := (hsubFin L.1).fintype; let := (boundedArchimedeanIntegers_finite L.1 B).fintype
    have hsubc : (subSet L.1).ncard ≤ (boundedArchimedeanIntegers L.1 B).ncard := by
      simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective emb hemb
    have hpack : (2 * Real.sqrt (Module.finrank ℚ L.1 : ℝ) * B + 1) ^ Module.finrank ℚ L.1 ≤
        (2 * Real.sqrt (n : ℝ) + 1) ^ n * B ^ ((n : ℝ) / 4) := by
      have hsq : Real.sqrt (Module.finrank ℚ L.1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn)
      have hbase : 2 * Real.sqrt (Module.finrank ℚ L.1 : ℝ) * B + 1 ≤ (2 * Real.sqrt (n : ℝ) + 1) * B := by nlinarith
      refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (n : ℝ)]) hmn) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hB (by
        have : 4 * (Module.finrank ℚ L.1 : ℝ) ≤ n := by exact_mod_cast L.2
        linarith)
    simpa only [tf, ← Set.ncard_eq_toFinset_card] using
      ((Nat.cast_le.mpr hsubc).trans (boundedArchimedeanIntegers_separated_count L.1 (by linarith))).trans hpack
  have hcnt : ((boundedSmallSubfieldIntegers K B).ncard : ℝ) ≤ smallSubfieldIntegerCountConstant n * B ^ ((n : ℝ) / 4) := by
    rw [Set.ncard_eq_toFinset_card _ (boundedSmallSubfieldIntegers_finite K B)]
    have hle : (sf.card : ℝ) ≤ ∑ L : T, ((tf L).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    refine hle.trans <| (Finset.sum_le_sum fun L _ => hterm L).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (Fintype.card T : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast hcard)
      (by positivity)).trans_eq (by unfold smallSubfieldIntegerCountConstant; ring)
  rw [show B ^ ((n : ℝ) / 4) = (9 : ℝ) ^ ((n : ℝ) / 4) * D ^ (1 / 4 : ℝ) by
    dsimp [B]
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD0.le _), ← Real.rpow_mul hD0.le,
      show 1 / (n : ℝ) * ((n : ℝ) / 4) = 1 / 4 by field_simp]] at hcnt
  exact hcnt.trans_eq (by ring)

def numberFieldLatticeBoxConstant (n : ℕ) (C : ℝ) : ℝ :=
  (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 * Real.sqrt n + n * C) ^ n

lemma numberFieldLatticeBoxConstant_nonneg (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ numberFieldLatticeBoxConstant n C := by unfold numberFieldLatticeBoxConstant; positivity

private lemma superlattice_finite_packing_polynomial
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hb : ∀ i, b i ∈ L) (s : Finset L) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hs : ∀ x ∈ s, ‖(x : E)‖ ≤ B) (hnorm : ∀ i, ‖b i‖ ≤ M) :
    (s.card : ℝ) * ZLattice.covolume L ≤
      (2 * B + Fintype.card ι * M) ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1) := by
  classical
  let L₀ := Submodule.span ℤ (Set.range b)
  have hcoset_pack (u : Finset E) (hu : ∀ x ∈ u, ‖x‖ ≤ B) (hc : ∀ x ∈ u, ∀ y ∈ u, x - y ∈ L₀) :
      (u.card : ℝ) * volume.real (ZSpan.fundamentalDomain b) ≤
        volume.real (Metric.closedBall (0 : E) (2 * B + ∑ i, ‖b i‖)) := by
    obtain rfl | ⟨y, hy⟩ := u.eq_empty_or_nonempty
    · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; exact ENNReal.toReal_nonneg
    let : MeasurableVAdd L₀ E := inferInstanceAs (MeasurableVAdd L₀.toAddSubgroup E)
    let : VAddInvariantMeasure L₀ E volume := inferInstanceAs (VAddInvariantMeasure L₀.toAddSubgroup E volume)
    let e : u ↪ L₀ := ⟨fun x ↦ ⟨x.1 - y, hc x.1 x.2 y hy⟩,
      fun _ _ h ↦ Subtype.ext (sub_left_injective (congrArg Subtype.val h))⟩
    let t : Finset L₀ := Finset.univ.map e
    have hF := ZSpan.isAddFundamentalDomain b volume
    have hm := measure_iUnion₀
      (fun (a c : t) hac => hF.aedisjoint fun h => hac (Subtype.ext h))
      (fun g : t => hF.nullMeasurableSet.vadd g.1)
    have hle : (t.card : ENNReal) * volume (ZSpan.fundamentalDomain b) ≤
        volume (Metric.closedBall (0 : E) (2 * B + ∑ i, ‖b i‖)) := by
      rw [show (t.card : ENNReal) * volume (ZSpan.fundamentalDomain b) = ∑' g : t, volume (g.1 +ᵥ ZSpan.fundamentalDomain b) by
        simp [measure_vadd, tsum_fintype], ← hm]
      refine measure_mono (Set.iUnion_subset fun g w hw => ?_)
      obtain ⟨z, hz, rfl⟩ := Set.mem_vadd_set.mp hw; obtain ⟨x, _, hxg⟩ := Finset.mem_map.mp g.2
      refine mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [← hxg]; change ‖x.1 - y‖ ≤ 2 * B; exact (norm_sub_le _ _).trans (by linarith [hu x.1 x.2, hu y hy])
      · rw [← ZSpan.fract_eq_self.mpr hz]; exact ZSpan.norm_fract_le b z
    simpa only [t, Finset.card_map, Finset.card_univ, Fintype.card_coe, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, Measure.real] using
      ENNReal.toReal_mono (isCompact_closedBall (0 : E) _).measure_lt_top.ne hle
  have hle : L₀ ≤ L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb i)
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' L₀ L hle
  have hpos : (0 : ℝ) < L₀.toAddSubgroup.relIndex L.toAddSubgroup :=
    hratio ▸ div_pos (ZLattice.covolume_pos L₀) (ZLattice.covolume_pos L)
  have hindex : L₀.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0 := by exact_mod_cast hpos.ne'
  let H := L₀.toAddSubgroup.addSubgroupOf L.toAddSubgroup
  let Q := L ⧸ H
  let : Fintype Q := H.fintypeOfIndexNeZero hindex
  let q : L → Q := QuotientAddGroup.mk
  have hp : (s.card : ℝ) * volume.real (ZSpan.fundamentalDomain b) ≤
      (L₀.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) *
        volume.real (Metric.closedBall (0 : E) (2 * B + ∑ i, ‖b i‖)) := by
    have hcard : s.card = ∑ a : Q, (s.filter fun x => q x = a).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    rw [hcard, Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_le_sum (g := fun _ => volume.real (Metric.closedBall (0 : E) (2 * B + ∑ i, ‖b i‖))) fun a _ => ?_).trans_eq (by
      simp [show Fintype.card Q = L₀.toAddSubgroup.relIndex L.toAddSubgroup from
        (Nat.card_eq_fintype_card (α := Q)).symm])
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using
      hcoset_pack ((s.filter fun x => q x = a).image Subtype.val)
        (fun _ hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hs y (Finset.mem_filter.mp hy).1)
        (fun _ hx _ hy => by
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx; obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
          exact QuotientAddGroup.eq_iff_sub_mem.mp ((Finset.mem_filter.mp hx').2.trans (Finset.mem_filter.mp hy').2.symm))
  have hc : volume.real (ZSpan.fundamentalDomain b) =
      (L₀.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) * ZLattice.covolume L :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L₀ volume (ZSpan.isAddFundamentalDomain b volume)).symm.trans
      ((div_eq_iff (ZLattice.covolume_pos L).ne').mp hratio)
  rw [hc] at hp
  have hpack : (s.card : ℝ) * ZLattice.covolume L ≤
      volume.real (Metric.closedBall (0 : E) (2 * B + ∑ i, ‖b i‖)) :=
    (mul_le_mul_iff_right₀ hpos).mp (by nlinarith only [hp])
  have hsum : ∑ i, ‖b i‖ ≤ Fintype.card ι * M := (Finset.sum_le_sum fun i _ => hnorm i).trans_eq (by simp)
  exact hpack.trans <| (measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))
    (isCompact_closedBall (0 : E) _).measure_lt_top.ne).trans_eq
    (volume.addHaar_real_closedBall (0 : E) (by positivity))

open Classical in
theorem boundedSquareNormTranslationClasses_count_of_relative_short_basis
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (mixedEmbedding.euclidean.mixedSpace K))
    (hb : ∀ i, b i ∈ mixedEmbedding.euclidean.integerLattice K)
    {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hnorm : ∀ i, ‖b i‖ ≤ C * B) :
    ((boundedSquareNormTranslationClasses K B).card : ℝ) * Real.sqrt |(discr K : ℝ)| ≤
      (numberFieldLatticeBoxConstant (Module.finrank ℚ K) C * (2 : ℝ) ^ Module.finrank ℚ K) *
        B ^ (Module.finrank ℚ K - 1) := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let E := mixedEmbedding.euclidean.mixedSpace K
  let c := stdOrthonormalBasis ℝ E
  let f : E → (Fin (Module.finrank ℝ E) → ℝ) := fun x ↦ (MeasurableEquiv.toLp 2 _).symm (c.repr x)
  have hunit : volume.real (Metric.ball (0 : E) 1) ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
    have hm : MeasurePreserving f := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).comp c.measurePreserving_repr
    let U : Set (Fin (Module.finrank ℝ E) → ℝ) := Set.Icc (fun _ ↦ -1) (fun _ ↦ 1)
    have hvol : volume (f ⁻¹' U) = (2 : ENNReal) ^ Module.finrank ℝ E := by
      rw [hm.measure_preimage (show MeasurableSet U from measurableSet_Icc).nullMeasurableSet]; norm_num [U, Real.volume_Icc_pi]
    have hsub : Metric.ball (0 : E) 1 ⊆ f ⁻¹' U := fun x hx =>
      have hc (i) : |f x i| ≤ 1 := by
        have := PiLp.norm_apply_le (c.repr x) i; rw [c.repr.norm_map] at this; exact this.trans (by simpa using hx : ‖x‖ < 1).le
      ⟨fun i => (abs_le.mp (hc i)).1, fun i => (abs_le.mp (hc i)).2⟩
    simpa only [E, Measure.real, ENNReal.toReal_pow, ENNReal.toReal_ofNat, mixedEmbedding.euclidean.finrank] using
      ENNReal.toReal_mono (by finiteness) ((measure_mono hsub).trans_eq hvol)
  let e : 𝓞 K → mixedEmbedding.euclidean.integerLattice K :=
    fun x ↦ ⟨euclideanNumberFieldEmbedding K (x : K), euclideanNumberFieldEmbedding_mem_integerLattice K x⟩
  have he : Function.Injective e := fun _ _ h =>
    RingOfIntegers.coe_injective (euclideanNumberFieldEmbedding_injective K (congrArg Subtype.val h))
  let s := (boundedArchimedeanIntegers_finite K (2 * B)).toFinset.image e
  have hp := superlattice_finite_packing_polynomial b (mixedEmbedding.euclidean.integerLattice K) hb s
    (by positivity : 0 ≤ Real.sqrt (Module.finrank ℚ K) * (2 * B)) (by positivity : 0 ≤ C * (2 * B))
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact euclideanNumberFieldEmbedding_norm_le K (by positivity) (z : K)
        ((boundedArchimedeanIntegers_finite K (2 * B)).mem_toFinset.mp hz))
    (fun i => (hnorm i).trans (by nlinarith [mul_nonneg hC hBpos.le]))
  rw [Finset.card_image_of_injective _ he, ← Set.ncard_eq_toFinset_card _ (boundedArchimedeanIntegers_finite K (2 * B)),
    euclidean_integerLattice_covolume, mixedEmbedding.euclidean.finrank,
    show Fintype.card ι = Module.finrank ℚ K by rw [← Module.finrank_eq_card_basis b, mixedEmbedding.euclidean.finrank]] at hp
  have hcount : ((boundedArchimedeanIntegers K (2 * B)).ncard : ℝ) * Real.sqrt |(discr K : ℝ)| ≤
      numberFieldLatticeBoxConstant (Module.finrank ℚ K) C * (2 * B) ^ Module.finrank ℚ K := by
    have hp' := hp.trans (mul_le_mul_of_nonneg_left hunit (by positivity))
    have hpow : (2 : ℝ)⁻¹ ^ Module.finrank ℚ K ≤ (2 : ℝ)⁻¹ ^ nrComplexPlaces K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := card_add_two_mul_card_eq_rank K; omega)
    have hs := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)).trans hp'
    rw [show ((boundedArchimedeanIntegers K (2 * B)).ncard : ℝ) * ((2 : ℝ)⁻¹ ^ Module.finrank ℚ K * Real.sqrt |(discr K : ℝ)|) =
        (((boundedArchimedeanIntegers K (2 * B)).ncard : ℝ) * Real.sqrt |(discr K : ℝ)|) / (2 : ℝ) ^ Module.finrank ℚ K by
      rw [inv_pow, div_eq_mul_inv]; ring] at hs
    have ht := (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mp hs
    rw [show 2 * (Real.sqrt (Module.finrank ℚ K) * (2 * B)) + (Module.finrank ℚ K : ℝ) * (C * (2 * B)) =
        (2 * Real.sqrt (Module.finrank ℚ K) + Module.finrank ℚ K * C) * (2 * B) by ring, mul_pow] at ht
    exact ht.trans_eq (by unfold numberFieldLatticeBoxConstant; ring)
  have hpackN : (boundedSquareNormTranslationClasses K B).card * (2 * ⌊B⌋ + 1).toNat ≤
      (boundedArchimedeanIntegers K (2 * B)).ncard := by
    let Q := boundedSquareNormTranslationClasses K B; let Z := Finset.Icc (-⌊B⌋) ⌊B⌋
    choose r hr hq using fun q : Q => Finset.mem_image.mp q.2
    let a : Q × Z → 𝓞 K := fun t => r t.1 + (t.2.1 : 𝓞 K)
    have ha (t : Q × Z) : a t ∈ boundedArchimedeanIntegers K (2 * B) := fun w => by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp t.2.2
      have hzb : |(t.2.1 : ℝ)| ≤ B := abs_le.mpr
        ⟨by have := Int.le_floor.mp (show -t.2.1 ≤ ⌊B⌋ by omega); push_cast at this; linarith, Int.le_floor.mp hu⟩
      have htri : w (((r t.1 : 𝓞 K) : K) + (t.2.1 : K)) ≤ w ((r t.1 : 𝓞 K) : K) + w (t.2.1 : K) := w.1.add_le _ _
      exact htri.trans (by
        rw [w.map_intCast, Int.norm_eq_abs, two_mul]
        exact add_le_add (((boundedSquareNormIntegers_finite K B).mem_toFinset.mp (hr t.1)).2.1 w) hzb)
    have haQ (t : Q × Z) : (a t : IntegerTranslationQuotient K) = t.1.1 := by
      have hz : ((t.2.1 : 𝓞 K) : IntegerTranslationQuotient K) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.intCast_mem_zmultiples_one t.2.1)
      change QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : 𝓞 K)) (r t.1 + (t.2.1 : 𝓞 K)) = _
      rw [map_add]; change (r t.1 : IntegerTranslationQuotient K) + ((t.2.1 : 𝓞 K) : IntegerTranslationQuotient K) = _
      rw [hz, add_zero, hq]
    have hi : Function.Injective (fun t : Q × Z => (⟨a t, ha t⟩ : boundedArchimedeanIntegers K (2 * B))) := by
      rintro ⟨q, z⟩ ⟨q', z'⟩ h
      have he : a (q, z) = a (q', z') := congrArg Subtype.val h
      have hqeq : q = q' := Subtype.ext (by rw [← haQ (q, z), ← haQ (q', z'), he])
      subst q'
      exact Prod.ext rfl (Subtype.ext (Int.cast_injective (add_left_cancel he : (z.1 : 𝓞 K) = (z'.1 : 𝓞 K))))
    let := (boundedArchimedeanIntegers_finite K (2 * B)).fintype
    have hZ : Z.card = (2 * ⌊B⌋ + 1).toNat := by simp only [Z, Int.card_Icc]; congr 1; omega
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Set.fintypeCard_eq_ncard, hZ] using
      Nat.card_le_card_of_injective _ hi
  have hpR : ((boundedSquareNormTranslationClasses K B).card : ℝ) * ((2 * ⌊B⌋ + 1).toNat : ℝ) ≤
      (boundedArchimedeanIntegers K (2 * B)).ncard := by exact_mod_cast hpackN
  have htr : B ≤ ((2 * ⌊B⌋ + 1).toNat : ℝ) := by
    have hfl : (0 : ℤ) ≤ 2 * ⌊B⌋ + 1 := by have := Int.floor_nonneg.mpr hBpos.le; omega
    rw [show ((2 * ⌊B⌋ + 1).toNat : ℝ) = ((2 * ⌊B⌋ + 1 : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg hfl]
    push_cast; linarith [Int.lt_floor_add_one B]
  have hh := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)).trans hpR)
    (Real.sqrt_nonneg _)).trans hcount
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [mul_pow, show B ^ Module.finrank ℚ K = B ^ (Module.finrank ℚ K - 1) * B by rw [← pow_succ]; congr 1; omega] at hh
  exact (mul_le_mul_iff_left₀ hBpos).mp (by nlinarith only [hh])

end
end CCDN
