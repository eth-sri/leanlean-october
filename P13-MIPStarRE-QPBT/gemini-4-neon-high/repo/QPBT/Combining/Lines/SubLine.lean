module

public import QPBT.Combining.Defs
public import QPBT.Combining.Witnesses

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT

noncomputable section

/-! ## Restricted line-point mixtures and inflation -/

private theorem clDistribution_eq_bind_restricted (L : LdParams) (CL : LdSpace L → LdSpace L)
    (desc : LdSpace L → LineDesc L) (hseed : ∀ z, (CL z).seed = z.seed)
    (hpos : ∀ i, 0 < ∑ s ∈ (clDistribution CL (ldPointCL L)).support.filter (restrictedLineSeedEvent L i),
      (clDistribution CL (ldPointCL L)).weight s) :
    (clDistribution CL (ldPointCL L)).map (fun s => (desc s.1, LdSpace.point s.2)) =
      Distribution.bind (uniformDistribution (Fin L.m))
        (fun i => (Distribution.restrict (clDistribution CL (ldPointCL L)) (restrictedLineSeedEvent L i) (hpos i)).map
          fun s => (desc s.1, LdSpace.point s.2)) := by
  classical
  haveI : Nonempty (ScalarQ L) := ⟨0⟩
  haveI : Nonempty (Fin L.m) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le Nat.zero_lt_one L.hm)
  have hchi : (uniformDistribution (LdSpace L)).map (fun z : LdSpace L => chiIndex L z.seed) =
      uniformDistribution (Fin L.m) := by
    rw [← Distribution.map_map _ (fun z : LdSpace L => LdSpace.seed z) (chiIndex L),
      uniformDistribution_map_ldSeed, uniformDistribution_map_chiIndex]
  have hmass (i : Fin L.m) : ∑ s ∈ (clDistribution CL (ldPointCL L)).support.filter (restrictedLineSeedEvent L i),
      (clDistribution CL (ldPointCL L)).weight s = 1 / (Fintype.card (Fin L.m) : ℝ) := by
    rw [Distribution.sum_filter_weight_eq_avgOver, clDistribution, Distribution.avgOver_map]
    have hpt (z : LdSpace L) : (if restrictedLineSeedEvent L i (CL z, ldPointCL L z) then (1 : ℝ) else 0) =
        (fun j : Fin L.m => if j = i then (1 : ℝ) else 0) (chiIndex L z.seed) := by
      change (if chiIndex L (CL z).seed = i then (1 : ℝ) else 0) = _; rw [hseed]
    rw [avgOver_congr _ _ _ hpt, ← Distribution.avgOver_map (uniformDistribution (LdSpace L))
      (fun z : LdSpace L => chiIndex L z.seed) (fun j => if j = i then (1 : ℝ) else 0), hchi]
    unfold avgOver; simp [uniformDistribution_weight_apply, mul_ite]
  have hmix := Distribution.bind_uniform_restrict_eq (clDistribution CL (ldPointCL L))
    (restrictedLineSeedEvent L) hpos hmass
    (fun s => ⟨chiIndex L (LdSpace.seed s.1), rfl, fun i hi => hi.symm⟩)
  conv_lhs => rw [← hmix]
  rw [Distribution.bind_map]

theorem avgOver_prod_restrictedLinePointDist_le {P : AdmissibleParams}
    (f : ((LineDesc P.toLdParams × (Fin P.m → PauliScalar P)) ×
      (LineDesc P.toLdParams × (Fin P.m → PauliScalar P))) → ℝ)
    (hf : ∀ sample, 0 ≤ f sample) (kindX kindZ : LineKind) (i j : Fin P.m) :
    avgOver (Distribution.prod (restrictedLinePointDist P kindX i) (restrictedLinePointDist P kindZ j)) f ≤
      4 * (P.m : ℝ) ^ 2 * avgOver (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams)) f := by
  classical
  haveI : Nonempty (Fin P.m) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le Nat.zero_lt_one P.one_le_m)
  have hm : (0 : ℝ) < (P.m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one P.one_le_m
  have hone (g : LineDesc P.toLdParams × (Fin P.m → PauliScalar P) → ℝ) (hg : ∀ s, 0 ≤ g s)
      (kind : LineKind) (idx : Fin P.m) :
      avgOver (restrictedLinePointDist P kind idx) g ≤ 2 * (P.m : ℝ) * avgOver (linePointDist P.toLdParams) g := by
    have hsum : 2 * avgOver (linePointDist P.toLdParams) g =
        avgOver (aLinePointDist P.toLdParams) g + avgOver (dLinePointDist P.toLdParams) g := by
      rw [linePointDist, avgOver_mix]; ring
    have hcomp (ν : Fin P.m → Distribution (LineDesc P.toLdParams × (Fin P.m → PauliScalar P)))
        (μ : Distribution (LineDesc P.toLdParams × (Fin P.m → PauliScalar P)))
        (hb : μ = Distribution.bind (uniformDistribution (Fin P.m)) ν)
        (hle : avgOver μ g ≤ 2 * avgOver (linePointDist P.toLdParams) g) :
        avgOver (ν idx) g ≤ 2 * (P.m : ℝ) * avgOver (linePointDist P.toLdParams) g := by
      have hc := avgOver_bind_uniform_component_le ν g hg idx
      rw [Fintype.card_fin, ← hb, div_mul_eq_mul_div, one_mul, div_le_iff₀ hm] at hc
      nlinarith
    cases kind
    · exact hcomp (restrictedALineDist P.toLdParams) _
        (clDistribution_eq_bind_restricted P.toLdParams (ldALineCL P.toLdParams) (aLineDescOf P.toLdParams)
          (fun _ => rfl) (restrictedALineSeedEvent_positive P.toLdParams))
        (by rw [hsum]; exact le_add_of_nonneg_right (avgOver_nonneg _ _ hg))
    · exact hcomp (restrictedDLineDist P.toLdParams) _
        (clDistribution_eq_bind_restricted P.toLdParams (ldDLineCL P.toLdParams) (dLineDescOf P.toLdParams)
          (fun _ => rfl) (restrictedDLineSeedEvent_positive P.toLdParams))
        (by rw [hsum]; exact le_add_of_nonneg_left (avgOver_nonneg _ _ hg))
  rw [SandwichProduct.avgOver_distribution_prod, SandwichProduct.avgOver_distribution_prod]
  calc _ ≤ avgOver (restrictedLinePointDist P kindX i)
          (fun s1 => 2 * (P.m : ℝ) * avgOver (linePointDist P.toLdParams) (fun s2 => f (s1, s2))) :=
        avgOver_mono _ _ _ fun s1 => hone (fun s2 => f (s1, s2)) (fun s2 => hf (s1, s2)) kindZ j
    _ = 2 * (P.m : ℝ) * avgOver (restrictedLinePointDist P kindX i)
          (fun s1 => avgOver (linePointDist P.toLdParams) (fun s2 => f (s1, s2))) := avgOver_const_mul _ _ _
    _ ≤ 2 * (P.m : ℝ) * (2 * (P.m : ℝ) * avgOver (linePointDist P.toLdParams)
          (fun s1 => avgOver (linePointDist P.toLdParams) (fun s2 => f (s1, s2)))) :=
        mul_le_mul_of_nonneg_left (hone _ (fun s1 => avgOver_nonneg _ _ fun s2 => hf (s1, s2)) kindX i) (by positivity)
    _ = _ := by ring

/-! ## Block decompositions and generating form of restricted line-point laws -/

def ldSpaceBlockEquiv (L : LdParams) :
    LdSpace L ≃ (Fin L.m → ScalarQ L) × (ScalarQ L × (Fin L.m → ScalarQ L)) where
  toFun z := (LdSpace.point z, LdSpace.seed z, LdSpace.direction z)
  invFun w := fun i => match i with | .inl (.inl j) => w.1 j | .inl (.inr _) => w.2.1 | .inr j => w.2.2 j
  left_inv z := by funext i; rcases i with (j | u) | j <;> rfl
  right_inv _ := rfl

def ldSeedIndexEvent (L : LdParams) (i : Fin L.m) (s : ScalarQ L) : Prop := chiIndex L s = i

instance ldSeedIndexEvent_decidablePred (L : LdParams) (i : Fin L.m) : DecidablePred (ldSeedIndexEvent L i) :=
  fun _ => by unfold ldSeedIndexEvent; infer_instance

theorem ldSeedIndexEvent_positive (L : LdParams) (i : Fin L.m) :
    0 < ∑ s ∈ (uniformDistribution (ScalarQ L)).support.filter (ldSeedIndexEvent L i),
      (uniformDistribution (ScalarQ L)).weight s := by
  classical
  refine Finset.sum_pos' (fun a _ => (uniformDistribution (ScalarQ L)).nonnegative a)
    ⟨seedOfIndexResidue L i ⟨0, L.seedFiberCard_pos⟩,
      Finset.mem_filter.mpr ⟨by simp, chiIndex_seedOfIndexResidue L i _⟩, ?_⟩
  simp only [uniformDistribution, Distribution.uniformOnFinset_weight, Finset.mem_univ, if_true]; positivity

def subLineSeedDist (P : AdmissibleParams) (i : Fin P.m) : Distribution (ScalarQ P.toLdParams) :=
  Distribution.restrict (uniformDistribution (ScalarQ P.toLdParams))
    (ldSeedIndexEvent P.toLdParams i) (ldSeedIndexEvent_positive P.toLdParams i)

theorem subLineSeedDist_isProbability (P : AdmissibleParams) (i : Fin P.m) :
    (subLineSeedDist P i).IsProbability :=
  Distribution.restrict_isProbability _ _ (ldSeedIndexEvent_positive P.toLdParams i)

def aLineDescOfBlock (L : LdParams) (w : (Fin L.m → ScalarQ L) × (ScalarQ L × (Fin L.m → ScalarQ L))) : LineDesc L :=
  aLineDescOf L ((ldSpaceBlockEquiv L).symm w)

def dLineDescOfBlock (L : LdParams) (w : (Fin L.m → ScalarQ L) × (ScalarQ L × (Fin L.m → ScalarQ L))) : LineDesc L :=
  dLineDescOf L ((ldSpaceBlockEquiv L).symm w)

def subLineSourceLine (P : AdmissibleParams) (kind : LineKind)
    (b : Fin P.m → PauliScalar P) (s : ScalarQ P.toLdParams) (d : Fin P.m → PauliScalar P) : LineDesc P.toLdParams :=
  match kind with
  | .axis => aLineDescOfBlock P.toLdParams (b, (s, d))
  | .diagonal => dLineDescOfBlock P.toLdParams (b, (s, d))

private theorem lineDesc_axis_congr {L : LdParams} {b b' : Fin L.m → ScalarQ L} {s : ScalarQ L} (h : b = b')
    (hb : lineRepMap (coordinateDirection (chiIndex L s)) b = b)
    (hb' : lineRepMap (coordinateDirection (chiIndex L s)) b' = b') :
    LineDesc.axis b s hb = LineDesc.axis b' s hb' := by subst h; rfl

private theorem lineDesc_diagonal_congr {L : LdParams} {b b' d d' : Fin L.m → ScalarQ L} {s : ScalarQ L}
    (hb : b = b') (hd : d = d')
    (h1 : lineRepMap d b = b) (h2 : ∀ j : Fin L.m, j.val < (chiIndex L s).val → d j = 0)
    (h1' : lineRepMap d' b' = b') (h2' : ∀ j : Fin L.m, j.val < (chiIndex L s).val → d' j = 0) :
    LineDesc.diagonal b s d h1 h2 = LineDesc.diagonal b' s d' h1' h2' := by subst hb; subst hd; rfl

theorem aLineDescOf_ldALineCL (L : LdParams) (z : LdSpace L) :
    aLineDescOf L (ldALineCL L z) = aLineDescOf L z :=
  lineDesc_axis_congr (lineRepMap_apply_self _ _) _ _

theorem dLineDescOf_ldDLineCL (L : LdParams) (z : LdSpace L) :
    dLineDescOf L (ldDLineCL L z) = dLineDescOf L z := by
  have hdir : prefixProjection (chiIndex L (LdSpace.seed (ldDLineCL L z))) (LdSpace.direction (ldDLineCL L z)) =
      prefixProjection (chiIndex L (LdSpace.seed z)) (LdSpace.direction z) := prefixProjection_idempotent _ _
  exact lineDesc_diagonal_congr (by rw [hdir]; exact lineRepMap_apply_self _ _) hdir _ _ _ _

theorem restrictedLinePointDist_eq_map_prod (P : AdmissibleParams) (kind : LineKind) (i : Fin P.m) :
    restrictedLinePointDist P kind i =
      (Distribution.prod (uniformDistribution (Fin P.m → PauliScalar P))
          (Distribution.prod (subLineSeedDist P i) (uniformDistribution (Fin P.m → PauliScalar P)))).map
        (fun w => (subLineSourceLine P kind w.1 w.2.1 w.2.2, w.1)) := by
  classical
  let L := P.toLdParams
  let evZ : LdSpace L → Prop := fun z => chiIndex L (LdSpace.seed z) = i
  have hposZ : 0 < ∑ z ∈ (uniformDistribution (LdSpace L)).support.filter evZ, (uniformDistribution (LdSpace L)).weight z := by
    refine Finset.sum_pos' (fun a _ => (uniformDistribution (LdSpace L)).nonnegative a)
      ⟨fun _ => seedOfIndexResidue L i ⟨0, L.seedFiberCard_pos⟩,
        Finset.mem_filter.mpr ⟨by simp, chiIndex_seedOfIndexResidue L i _⟩, ?_⟩
    simp only [uniformDistribution, Distribution.uniformOnFinset_weight, Finset.mem_univ, if_true]; positivity
  have hposSD : 0 < ∑ sw ∈ (uniformDistribution (ScalarQ L × (Fin L.m → ScalarQ L))).support.filter
      (fun sw => ldSeedIndexEvent L i sw.1),
      (uniformDistribution (ScalarQ L × (Fin L.m → ScalarQ L))).weight sw := by
    rw [Distribution.sum_filter_weight_eq_avgOver, uniformDistribution_prod, SandwichProduct.avgOver_distribution_prod]
    change 0 < avgOver (uniformDistribution (ScalarQ L)) (fun s => avgOver (uniformDistribution (Fin L.m → ScalarQ L))
      (fun _ => if ldSeedIndexEvent L i s then (1 : ℝ) else 0))
    simp_rw [avgOver_const_of_isProbability _ (uniformDistribution_isProbability _)]
    rw [← Distribution.sum_filter_weight_eq_avgOver]
    exact ldSeedIndexEvent_positive L i
  have hposP : 0 < ∑ w ∈ (uniformDistribution ((Fin L.m → ScalarQ L) × (ScalarQ L × (Fin L.m → ScalarQ L)))).support.filter
      (fun w => ldSeedIndexEvent L i w.2.1),
      (uniformDistribution ((Fin L.m → ScalarQ L) × (ScalarQ L × (Fin L.m → ScalarQ L)))).weight w := by
    rw [uniformDistribution_snd_event_mass (fun sw : ScalarQ L × (Fin L.m → ScalarQ L) => ldSeedIndexEvent L i sw.1)]
    exact hposSD
  have hposA : 0 < ∑ w ∈ ((uniformDistribution (LdSpace L)).map (ldSpaceBlockEquiv L)).support.filter
      (fun w => ldSeedIndexEvent L i w.2.1),
      ((uniformDistribution (LdSpace L)).map (ldSpaceBlockEquiv L)).weight w := by
    rw [uniformDistribution_map_equiv]; exact hposP
  have hblk : (Distribution.restrict (uniformDistribution (LdSpace L)) evZ hposZ).map (ldSpaceBlockEquiv L) =
      Distribution.prod (uniformDistribution (Fin L.m → ScalarQ L))
        (Distribution.prod (subLineSeedDist P i) (uniformDistribution (Fin L.m → ScalarQ L))) := by
    rw [← Distribution.restrict_map (uniformDistribution (LdSpace L)) (ldSpaceBlockEquiv L)
        (fun w => ldSeedIndexEvent L i w.2.1) evZ (fun _ => Iff.rfl) hposA hposZ,
      Distribution.restrict_congr (uniformDistribution_map_equiv (ldSpaceBlockEquiv L)) _ hposA hposP,
      restrict_uniform_prod_snd (fun sw : ScalarQ L × (Fin L.m → ScalarQ L) => ldSeedIndexEvent L i sw.1) hposSD hposP,
      restrict_uniform_prod_fst (ldSeedIndexEvent L i) (ldSeedIndexEvent_positive L i) hposSD]
    rfl
  have hgen (CL : LdSpace L → LdSpace L) (desc : LdSpace L → LineDesc L)
      (hseed : ∀ z, (CL z).seed = z.seed) (hinv : ∀ z, desc (CL z) = desc z)
      (hposC : 0 < ∑ s ∈ (clDistribution CL (ldPointCL L)).support.filter (restrictedLineSeedEvent L i),
        (clDistribution CL (ldPointCL L)).weight s) :
      (Distribution.restrict (clDistribution CL (ldPointCL L)) (restrictedLineSeedEvent L i) hposC).map
        (fun s => (desc s.1, LdSpace.point s.2)) =
        (Distribution.prod (uniformDistribution (Fin L.m → ScalarQ L))
          (Distribution.prod (subLineSeedDist P i) (uniformDistribution (Fin L.m → ScalarQ L)))).map
          (fun w => (desc ((ldSpaceBlockEquiv L).symm w), w.1)) := by
    rw [← hblk, Distribution.map_map]
    unfold clDistribution at hposC ⊢
    rw [Distribution.restrict_map (uniformDistribution (LdSpace L)) (fun z => (CL z, ldPointCL L z))
        (restrictedLineSeedEvent L i) evZ (fun z => by
          change chiIndex L z.seed = i ↔ chiIndex L (CL z).seed = i; rw [hseed])
        hposC hposZ, Distribution.map_map]
    exact congrArg _ (funext fun z => by
      change (desc (CL z), LdSpace.point z) = (desc ((ldSpaceBlockEquiv L).symm (ldSpaceBlockEquiv L z)), LdSpace.point z)
      rw [hinv, (ldSpaceBlockEquiv L).symm_apply_apply])
  cases kind
  · exact hgen (ldALineCL L) (aLineDescOf L) (fun _ => rfl) (aLineDescOf_ldALineCL L) (restrictedALineSeedEvent_positive L i)
  · exact hgen (ldDLineCL L) (dLineDescOf L) (fun _ => rfl) (dLineDescOf_ldDLineCL L) (restrictedDLineSeedEvent_positive L i)

/-! ## Uniform resampling along a line and coordinate blocks -/

theorem uniformDistribution_map_lineRepMap_add_smul {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} (v : Fin m → K) :
    (uniformDistribution ((Fin m → K) × K)).map (fun w => lineRepMap v w.1 + w.2 • v) =
      uniformDistribution (Fin m → K) := by
  refine uniformDistribution_map_of_card_fiber _ (Fintype.card K) fun x => ?_
  by_cases hv : v = 0
  · subst hv
    have hz (u : Fin m → K) : lineRepMap (0 : Fin m → K) u = u := by
      have h := sub_lineRepMap_mem_span (0 : Fin m → K) u
      rw [show Submodule.span K ({0} : Set (Fin m → K)) = ⊥ by simp, Submodule.mem_bot, sub_eq_zero] at h
      exact h.symm
    have hf : ((Finset.univ : Finset ((Fin m → K) × K)).filter
        fun w => lineRepMap (0 : Fin m → K) w.1 + w.2 • (0 : Fin m → K) = x) =
        ({x} : Finset (Fin m → K)) ×ˢ (Finset.univ : Finset K) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton,
        and_true, smul_zero, add_zero, hz]
    rw [hf, Finset.card_product]; simp
  · have hinj : Function.Injective (fun c : K => (lineRepMap v x + c • v, directLineRepParameter v x)) := by
      intro c₁ c₂ hc
      have hsub : (c₁ - c₂) • v = 0 := by rw [sub_smul, show c₁ • v = c₂ • v by simpa using congrArg Prod.fst hc, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
    have himg : ((Finset.univ : Finset ((Fin m → K) × K)).filter fun w => lineRepMap v w.1 + w.2 • v = x) =
        (Finset.univ : Finset K).image (fun c => (lineRepMap v x + c • v, directLineRepParameter v x)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        have hrep : lineRepMap v w.1 = lineRepMap v x := by rw [← hw, lineRepMap_add_smul, lineRepMap_apply_self]
        have ht : directLineRepParameter v x = w.2 := directLineRepParameter_eq_of_nonzero hv (by rw [← hrep]; exact hw.symm)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (sub_lineRepMap_mem_span v w.1)
        exact ⟨c, Prod.ext (by rw [← hrep, hc]; abel) ht⟩
      · rintro ⟨c, rfl⟩
        change lineRepMap v (lineRepMap v x + c • v) + directLineRepParameter v x • v = x
        rw [lineRepMap_add_smul, lineRepMap_apply_self]; exact (directLineRepParameter_spec v x).symm
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]

theorem avgOver_uniform_lineRepMap_resample_parameter {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} (v : Fin m → K) (value : (Fin m → K) → (Fin m → K) → ℝ) :
    avgOver (uniformDistribution (Fin m → K)) (fun point => value (lineRepMap v point) point) =
      avgOver (uniformDistribution (Fin m → K)) (fun point =>
        avgOver (uniformDistribution K) (fun param =>
          value (lineRepMap v point) (lineRepMap v point + param • v))) := by
  have havg := congrArg (fun d => avgOver d (fun pt => value (lineRepMap v pt) pt))
    (uniformDistribution_map_lineRepMap_add_smul v)
  rw [Distribution.avgOver_map, uniformDistribution_prod, SandwichProduct.avgOver_distribution_prod] at havg
  simpa only [lineRepMap_add_smul, lineRepMap_apply_self] using havg.symm

theorem projX_add {K : Type*} [AddCommMonoid K] {m : ℕ} (u v : Fin (2 * m + 2) → K) :
    projX (u + v) = projX u + projX v := rfl

theorem projZ_add {K : Type*} [AddCommMonoid K] {m : ℕ} (u v : Fin (2 * m + 2) → K) :
    projZ (u + v) = projZ u + projZ v := rfl

theorem projX_coordinateDirection_alphaVar {K : Type*} [Field K] {m : ℕ} :
    projX (coordinateDirection (alphaVar m) : Fin (2 * m + 2) → K) = 0 := by
  funext j; simp [projX, coordinateDirection, embX, alphaVar, (finCombineEquiv m).symm.injective.eq_iff]

theorem projX_coordinateDirection_betaVar {K : Type*} [Field K] {m : ℕ} :
    projX (coordinateDirection (betaVar m) : Fin (2 * m + 2) → K) = 0 := by
  funext j; simp [projX, coordinateDirection, embX, betaVar, (finCombineEquiv m).symm.injective.eq_iff]

theorem projZ_coordinateDirection_alphaVar {K : Type*} [Field K] {m : ℕ} :
    projZ (coordinateDirection (alphaVar m) : Fin (2 * m + 2) → K) = 0 := by
  funext j; simp [projZ, coordinateDirection, embZ, alphaVar, (finCombineEquiv m).symm.injective.eq_iff]

theorem projZ_coordinateDirection_betaVar {K : Type*} [Field K] {m : ℕ} :
    projZ (coordinateDirection (betaVar m) : Fin (2 * m + 2) → K) = 0 := by
  funext j; simp [projZ, coordinateDirection, embZ, betaVar, (finCombineEquiv m).symm.injective.eq_iff]

theorem directPointToPauli_add (P : AdmissibleParams)
    (u v : Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) :
    directPointToPauli P (u + v) = directPointToPauli P u + directPointToPauli P v :=
  funext fun _ => map_add (extendedDirectScalarEquiv P) _ _

theorem directPointToPauli_smul (P : AdmissibleParams) (t : DirectScalarQ P.extendedDirectLd)
    (u : Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) :
    directPointToPauli P (t • u) = extendedDirectScalarEquiv P t • directPointToPauli P u :=
  funext fun _ => map_mul (extendedDirectScalarEquiv P) _ _

theorem directPointToPauli_coordinateDirection (P : AdmissibleParams) (k : Fin P.extendedDirectLd.m) :
    directPointToPauli P (coordinateDirection k) = coordinateDirection k := by
  change Fin (2 * P.m + 2) at k; funext j
  by_cases h : k = j
  · subst j
    change extendedDirectScalarEquiv P ((Pi.single k 1 : Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd) k) =
      (Pi.single k 1 : Fin (2 * P.m + 2) → PauliScalar P) k
    rw [Pi.single_eq_same, map_one]
  · change extendedDirectScalarEquiv P ((Pi.single k 1 : Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd) j) =
      (Pi.single k 1 : Fin (2 * P.m + 2) → PauliScalar P) j
    rw [Pi.single_eq_of_ne (Ne.symm h), map_zero]

theorem uniformDistribution_map_projX_projZ_pauli (P : AdmissibleParams) :
    (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd)).map
      (fun u => (projX (directPointToPauli P u), projZ (directPointToPauli P u))) =
      Distribution.prod (uniformDistribution (Fin P.m → PauliScalar P))
        (uniformDistribution (Fin P.m → PauliScalar P)) := by
  classical
  let eBlock : (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd) ≃
      ((Fin P.m → DirectScalarQ P.extendedDirectLd) × (Fin P.m → DirectScalarQ P.extendedDirectLd)) ×
        (Fin 2 → DirectScalarQ P.extendedDirectLd) :=
    (Equiv.arrowCongr (finCombineEquiv P.m) (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)))
  let ePauli : (Fin P.m → DirectScalarQ P.extendedDirectLd) ≃ (Fin P.m → PauliScalar P) :=
    Equiv.arrowCongr (Equiv.refl _) (extendedDirectScalarEquiv P).toEquiv
  have h1 : (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd)).map (fun u => (projX u, projZ u)) =
      uniformDistribution ((Fin P.m → DirectScalarQ P.extendedDirectLd) × (Fin P.m → DirectScalarQ P.extendedDirectLd)) := by
    have hfun : (fun u : Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd => (projX u, projZ u)) =
        fun u => (eBlock u).1 := funext fun u => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
    rw [hfun, ← Distribution.map_map _ eBlock Prod.fst, uniformDistribution_map_equiv, uniformDistribution_map_fst]
  have hfun2 : (fun u : Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd =>
      (projX (directPointToPauli P u), projZ (directPointToPauli P u))) =
      fun u => (Equiv.prodCongr ePauli ePauli) (projX u, projZ u) := rfl
  rw [hfun2, ← Distribution.map_map _ (fun u => (projX u, projZ u)), h1, uniformDistribution_map_equiv, uniformDistribution_prod]

/-! ## Sub-line sampling construction and witness -/

private abbrev SubLinePointDir (P : AdmissibleParams) :=
  (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) ×
    (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd)

private abbrev SubLineSamplingData (P : AdmissibleParams) :=
  SubLinePointDir P × (ScalarQ P.toLdParams × ScalarQ P.toLdParams)

private def subLineFirstIndex (P : AdmissibleParams) : Fin P.m :=
  ⟨0, lt_of_lt_of_le Nat.zero_lt_one P.one_le_m⟩

private def subLineXIndex (P : AdmissibleParams) (k : Fin (2 * P.m + 2)) : Fin P.m :=
  if h : k.val < P.m then ⟨k.val, h⟩ else subLineFirstIndex P

private def subLineZIndex (P : AdmissibleParams) (k : Fin (2 * P.m + 2)) : Fin P.m :=
  if h : P.m ≤ k.val ∧ k.val < 2 * P.m then ⟨k.val - P.m, by omega⟩ else subLineFirstIndex P

private def subLineExtDirection (P : AdmissibleParams) (kind : LineKind)
    (k : Fin (2 * P.m + 2)) (w : Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) :
    Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd :=
  match kind with | .axis => coordinateDirection k | .diagonal => directPrefixProjection (D := P.extendedDirectLd) k w

private def subLineSourceDirection (P : AdmissibleParams) (kind : LineKind)
    (i : Fin P.m) (v : Fin P.m → PauliScalar P) : Fin P.m → PauliScalar P :=
  match kind with | .axis => coordinateDirection i | .diagonal => prefixProjection (P := P.toLdParams) i v

private def subLineExtLineOfSample (P : AdmissibleParams) (kind : LineKind)
    (s : DirectLdSpace P.extendedDirectLd) : DirectLineDesc P.extendedDirectLd :=
  match kind with | .axis => directALineDescOf P.extendedDirectLd s | .diagonal => directDLineDescOf P.extendedDirectLd s

private def subLineTripleOf (P : AdmissibleParams) (kind : LineKind)
    (k : Fin (2 * P.m + 2)) (w : SubLineSamplingData P) : SubLineTriple P :=
  (subLineExtLineOfSample P kind ⟨w.1.1, k, w.1.2⟩,
    (subLineSourceLine P kind (projX (directPointToPauli P w.1.1)) w.2.1 (projX (directPointToPauli P w.1.2)),
      subLineSourceLine P kind (projZ (directPointToPauli P w.1.1)) w.2.2 (projZ (directPointToPauli P w.1.2))))

private def subLineSamplingDist (P : AdmissibleParams) :
    Distribution (Fin (2 * P.m + 2) × SubLineSamplingData P) :=
  Distribution.bind (uniformDistribution (Fin (2 * P.m + 2))) fun k =>
    (Distribution.prod (uniformDistribution (SubLinePointDir P))
        (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (subLineSeedDist P (subLineZIndex P k)))).map
      fun w => (k, w)

private def subLineBranchDist (P : AdmissibleParams) (kind : LineKind) : Distribution (SubLineTriple P) :=
  (subLineSamplingDist P).map fun w => subLineTripleOf P kind w.1 w.2

private def subLineDist (P : AdmissibleParams) : Distribution (SubLineTriple P) :=
  Distribution.bind (uniformDistribution (Fin 2)) ![subLineBranchDist P .axis, subLineBranchDist P .diagonal]

private theorem subLineExtDirection_mem_span (P : AdmissibleParams) (kind : LineKind)
    (k : Fin (2 * P.m + 2)) (w : Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) :
    projX (directPointToPauli P (subLineExtDirection P kind k w)) ∈
        Submodule.span (PauliScalar P) {subLineSourceDirection P kind (subLineXIndex P k) (projX (directPointToPauli P w))} ∧
      projZ (directPointToPauli P (subLineExtDirection P kind k w)) ∈
        Submodule.span (PauliScalar P) {subLineSourceDirection P kind (subLineZIndex P k) (projZ (directPointToPauli P w))} := by
  have heX (i : Fin P.m) : (embX P.m i).val = i.val := rfl
  have heZ (i : Fin P.m) : (embZ P.m i).val = P.m + i.val := rfl
  have haV : (alphaVar P.m).val = 2 * P.m := by simp [alphaVar, finCombineEquiv]
  have hbV : (betaVar P.m).val = 2 * P.m + 1 := by simp [betaVar, finCombineEquiv]
  have hcases : (∃ i : Fin P.m, k = embX P.m i) ∨ (∃ j : Fin P.m, k = embZ P.m j) ∨ k = alphaVar P.m ∨ k = betaVar P.m := by
    rcases lt_or_ge k.val P.m with h1 | h1
    · exact Or.inl ⟨⟨k.val, h1⟩, Fin.ext rfl⟩
    · rcases lt_or_ge k.val (2 * P.m) with h2 | h2
      · exact Or.inr (Or.inl ⟨⟨k.val - P.m, by omega⟩, Fin.ext (by rw [heZ]; change k.val = P.m + (k.val - P.m); omega)⟩)
      · have := k.isLt
        rcases lt_or_ge k.val (2 * P.m + 1) with h3 | h3
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by rw [haV]; omega))))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by rw [hbV]; omega))))
  have hzeroX {s : Set (Fin P.m → PauliScalar P)} (h : projX (directPointToPauli P (subLineExtDirection P kind k w)) = 0) :
      projX (directPointToPauli P (subLineExtDirection P kind k w)) ∈ Submodule.span (PauliScalar P) s := by
    rw [h]; exact Submodule.zero_mem _
  have hzeroZ {s : Set (Fin P.m → PauliScalar P)} (h : projZ (directPointToPauli P (subLineExtDirection P kind k w)) = 0) :
      projZ (directPointToPauli P (subLineExtDirection P kind k w)) ∈ Submodule.span (PauliScalar P) s := by
    rw [h]; exact Submodule.zero_mem _
  rcases hcases with ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl <;> cases kind
  · refine ⟨?_, hzeroZ ?_⟩
    · have h1 : subLineXIndex P (embX P.m i) = i := by
        rw [subLineXIndex, dif_pos (by rw [heX]; exact i.isLt)]; exact Fin.ext (heX i)
      rw [h1]; change projX (directPointToPauli P (coordinateDirection (embX P.m i))) ∈ Submodule.span _ {coordinateDirection i}
      rw [directPointToPauli_coordinateDirection]
      have : projX (coordinateDirection (embX P.m i) : Fin (2 * P.m + 2) → PauliScalar P) = coordinateDirection i := by
        funext a; simp [projX, coordinateDirection, embX, (finCombineEquiv P.m).symm.injective.eq_iff, Pi.single_apply]
      rw [this]; exact Submodule.mem_span_singleton_self _
    · change projZ (directPointToPauli P (coordinateDirection (embX P.m i))) = 0
      rw [directPointToPauli_coordinateDirection]
      funext a; simp [projZ, coordinateDirection, embX, embZ, (finCombineEquiv P.m).symm.injective.eq_iff]
  · refine ⟨?_, ?_⟩
    · have h1 : subLineXIndex P (embX P.m i) = i := by
        rw [subLineXIndex, dif_pos (by rw [heX]; exact i.isLt)]; exact Fin.ext (heX i)
      rw [h1]
      have : projX (directPointToPauli P (directPrefixProjection (D := P.extendedDirectLd) (embX P.m i) w)) =
          prefixProjection (P := P.toLdParams) i (projX (directPointToPauli P w)) := by
        funext a; change extendedDirectScalarEquiv P (if (embX P.m a).val < (embX P.m i).val then 0 else w (embX P.m a)) = _
        rw [heX, heX]; split_ifs with h <;> simp [prefixProjection, h, projX, directPointToPauli]
      change projX (directPointToPauli P (directPrefixProjection (D := P.extendedDirectLd) (embX P.m i) w)) ∈
        Submodule.span _ {prefixProjection (P := P.toLdParams) i _}
      rw [this]; exact Submodule.mem_span_singleton_self _
    · have h1 : subLineZIndex P (embX P.m i) = subLineFirstIndex P := by
        rw [subLineZIndex, dif_neg (by rw [heX]; have := i.isLt; omega)]
      rw [h1]
      have : projZ (directPointToPauli P (directPrefixProjection (D := P.extendedDirectLd) (embX P.m i) w)) =
          prefixProjection (P := P.toLdParams) (subLineFirstIndex P) (projZ (directPointToPauli P w)) := by
        funext a; change extendedDirectScalarEquiv P (if (embZ P.m a).val < (embX P.m i).val then 0 else w (embZ P.m a)) = _
        rw [heZ, heX, if_neg (by have := i.isLt; omega)]; simp [prefixProjection, subLineFirstIndex, projZ, directPointToPauli]
      change projZ (directPointToPauli P (directPrefixProjection (D := P.extendedDirectLd) (embX P.m i) w)) ∈
        Submodule.span _ {prefixProjection (P := P.toLdParams) (subLineFirstIndex P) _}
      rw [this]; exact Submodule.mem_span_singleton_self _
  · refine ⟨hzeroX ?_, ?_⟩
    · change projX (directPointToPauli P (coordinateDirection (embZ P.m j))) = 0
      rw [directPointToPauli_coordinateDirection]
      funext a; simp [projX, coordinateDirection, embX, embZ, (finCombineEquiv P.m).symm.injective.eq_iff]
    · have h1 : subLineZIndex P (embZ P.m j) = j := by
        rw [subLineZIndex, dif_pos (by rw [heZ]; have := j.isLt; omega)]; exact Fin.ext (by change (embZ P.m j).val - P.m = j.val; rw [heZ]; omega)
      rw [h1]; change projZ (directPointToPauli P (coordinateDirection (embZ P.m j))) ∈ Submodule.span _ {coordinateDirection j}
      rw [directPointToPauli_coordinateDirection]
      have : projZ (coordinateDirection (embZ P.m j) : Fin (2 * P.m + 2) → PauliScalar P) = coordinateDirection j := by
        funext a; simp [projZ, coordinateDirection, embZ, (finCombineEquiv P.m).symm.injective.eq_iff, Pi.single_apply]
      rw [this]; exact Submodule.mem_span_singleton_self _
  · refine ⟨hzeroX ?_, ?_⟩
    · funext a; change extendedDirectScalarEquiv P (if (embX P.m a).val < (embZ P.m j).val then 0 else w (embX P.m a)) = 0
      rw [heX, heZ, if_pos (by have := a.isLt; omega), map_zero]
    · have h1 : subLineZIndex P (embZ P.m j) = j := by
        rw [subLineZIndex, dif_pos (by rw [heZ]; have := j.isLt; omega)]; exact Fin.ext (by change (embZ P.m j).val - P.m = j.val; rw [heZ]; omega)
      rw [h1]
      have : projZ (directPointToPauli P (directPrefixProjection (D := P.extendedDirectLd) (embZ P.m j) w)) =
          prefixProjection (P := P.toLdParams) j (projZ (directPointToPauli P w)) := by
        funext a; change extendedDirectScalarEquiv P (if (embZ P.m a).val < (embZ P.m j).val then 0 else w (embZ P.m a)) = _
        rw [heZ, heZ]; by_cases h : a.val < j.val
        · rw [if_pos (by omega), map_zero]; simp [prefixProjection, h]
        · rw [if_neg (by omega)]; simp [prefixProjection, h, projZ, directPointToPauli]
      change projZ (directPointToPauli P (directPrefixProjection (D := P.extendedDirectLd) (embZ P.m j) w)) ∈
        Submodule.span _ {prefixProjection (P := P.toLdParams) j _}
      rw [this]; exact Submodule.mem_span_singleton_self _
  · exact ⟨hzeroX (by change projX (directPointToPauli P (coordinateDirection (alphaVar P.m))) = 0; rw [directPointToPauli_coordinateDirection]; exact projX_coordinateDirection_alphaVar),
      hzeroZ (by change projZ (directPointToPauli P (coordinateDirection (alphaVar P.m))) = 0; rw [directPointToPauli_coordinateDirection]; exact projZ_coordinateDirection_alphaVar)⟩
  · exact ⟨hzeroX (by funext a; change extendedDirectScalarEquiv P (if (embX P.m a).val < (alphaVar P.m).val then 0 else _) = 0; rw [heX, haV, if_pos (by have := a.isLt; omega), map_zero]),
      hzeroZ (by funext a; change extendedDirectScalarEquiv P (if (embZ P.m a).val < (alphaVar P.m).val then 0 else _) = 0; rw [heZ, haV, if_pos (by have := a.isLt; omega), map_zero])⟩
  · exact ⟨hzeroX (by change projX (directPointToPauli P (coordinateDirection (betaVar P.m))) = 0; rw [directPointToPauli_coordinateDirection]; exact projX_coordinateDirection_betaVar),
      hzeroZ (by change projZ (directPointToPauli P (coordinateDirection (betaVar P.m))) = 0; rw [directPointToPauli_coordinateDirection]; exact projZ_coordinateDirection_betaVar)⟩
  · exact ⟨hzeroX (by funext a; change extendedDirectScalarEquiv P (if (embX P.m a).val < (betaVar P.m).val then 0 else _) = 0; rw [heX, hbV, if_pos (by have := a.isLt; omega), map_zero]),
      hzeroZ (by funext a; change extendedDirectScalarEquiv P (if (embZ P.m a).val < (betaVar P.m).val then 0 else _) = 0; rw [heZ, hbV, if_pos (by have := a.isLt; omega), map_zero])⟩

private theorem lineRepMap_proj_lineRepMap (P : AdmissibleParams)
    (pr : (Fin (2 * P.m + 2) → PauliScalar P) → Fin P.m → PauliScalar P)
    (hadd : ∀ u v, pr (u + v) = pr u + pr v) (hsmul : ∀ (c : PauliScalar P) u, pr (c • u) = c • pr u)
    (v x : Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) (d : Fin P.m → PauliScalar P)
    (hdir : pr (directPointToPauli P v) ∈ Submodule.span (PauliScalar P) {d}) :
    lineRepMap d (pr (directPointToPauli P (lineRepMap v x))) = lineRepMap d (pr (directPointToPauli P x)) := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (sub_lineRepMap_mem_span v x)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdir
  have hstep : pr (directPointToPauli P x) =
      pr (directPointToPauli P (lineRepMap v x)) + (extendedDirectScalarEquiv P t * c) • d := by
    conv_lhs => rw [show x = lineRepMap v x + t • v by rw [ht]; abel]
    rw [directPointToPauli_add, directPointToPauli_smul, hadd, hsmul, ← hc]; module
  rw [hstep, lineRepMap_add_smul]

private theorem subLineBranchSamplingData_map_joint (P : AdmissibleParams) (kind : LineKind)
    (k : Fin (2 * P.m + 2)) :
    (Distribution.prod (Distribution.prod (uniformDistribution (SubLinePointDir P))
        (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (subLineSeedDist P (subLineZIndex P k))))
      (uniformDistribution (DirectScalarQ P.extendedDirectLd))).map
      (fun p => ((subLineTripleOf P kind k p.1).2,
        (projX (directPointToPauli P ((subLineTripleOf P kind k p.1).1.base + p.2 • (subLineTripleOf P kind k p.1).1.direction)),
          projZ (directPointToPauli P ((subLineTripleOf P kind k p.1).1.base + p.2 • (subLineTripleOf P kind k p.1).1.direction))))) =
      (Distribution.prod
        (Distribution.prod (uniformDistribution (Fin P.m → PauliScalar P))
          (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (uniformDistribution (Fin P.m → PauliScalar P))))
        (Distribution.prod (uniformDistribution (Fin P.m → PauliScalar P))
          (Distribution.prod (subLineSeedDist P (subLineZIndex P k)) (uniformDistribution (Fin P.m → PauliScalar P))))).map
        (fun w => ((subLineSourceLine P kind w.1.1 w.1.2.1 w.1.2.2, subLineSourceLine P kind w.2.1 w.2.2.1 w.2.2.2), (w.1.1, w.2.1))) := by
  classical
  have hshuf : Distribution.prod (Distribution.prod (uniformDistribution (SubLinePointDir P))
        (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (subLineSeedDist P (subLineZIndex P k))))
        (uniformDistribution (DirectScalarQ P.extendedDirectLd)) =
      (Distribution.prod (Distribution.prod (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd))
          (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (subLineSeedDist P (subLineZIndex P k))))
        (Distribution.prod (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd))
          (uniformDistribution (DirectScalarQ P.extendedDirectLd)))).map (fun w => (((w.2.1, w.1.1), w.1.2), w.2.2)) := by
    rw [uniformDistribution_prod (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd)]
    refine (Distribution.map_bijective_eq _ _
      (fun w : (((Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd) × (ScalarQ P.toLdParams × ScalarQ P.toLdParams)) ×
        ((Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd) × DirectScalarQ P.extendedDirectLd)) => (((w.2.1, w.1.1), w.1.2), w.2.2))
      (fun u => ((u.1.1.2, u.1.2), (u.1.1.1, u.2))) (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp only [Distribution.prod_support, Finset.mem_product]; tauto)
      (fun _ => by simp only [Distribution.prod_weight]; ring)).symm
  have hfin : (Distribution.prod (Distribution.prod
        (Distribution.prod (uniformDistribution (Fin P.m → PauliScalar P)) (uniformDistribution (Fin P.m → PauliScalar P)))
        (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (subLineSeedDist P (subLineZIndex P k))))
      (Distribution.prod (uniformDistribution (Fin P.m → PauliScalar P)) (uniformDistribution (Fin P.m → PauliScalar P)))).map
        (fun w => ((w.2.1, (w.1.2.1, w.1.1.1)), (w.2.2, (w.1.2.2, w.1.1.2)))) =
      Distribution.prod (Distribution.prod (uniformDistribution (Fin P.m → PauliScalar P))
          (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (uniformDistribution (Fin P.m → PauliScalar P))))
        (Distribution.prod (uniformDistribution (Fin P.m → PauliScalar P))
          (Distribution.prod (subLineSeedDist P (subLineZIndex P k)) (uniformDistribution (Fin P.m → PauliScalar P)))) :=
    Distribution.map_bijective_eq _ _
      (fun w : ((((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)) × (ScalarQ P.toLdParams × ScalarQ P.toLdParams)) ×
        ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P))) => ((w.2.1, (w.1.2.1, w.1.1.1)), (w.2.2, (w.1.2.2, w.1.1.2))))
      (fun u => (((u.1.2.2, u.2.2.2), (u.1.2.1, u.2.2.1)), (u.1.1, u.2.1))) (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp only [Distribution.prod_support, Finset.mem_product]; tauto)
      (fun _ => by simp only [Distribution.prod_weight]; ring)
  have hsrcCongr (b b' : Fin P.m → PauliScalar P) (s : ScalarQ P.toLdParams) (d : Fin P.m → PauliScalar P)
      (h : lineRepMap (subLineSourceDirection P kind (chiIndex P.toLdParams s) d) b =
        lineRepMap (subLineSourceDirection P kind (chiIndex P.toLdParams s) d) b') :
      subLineSourceLine P kind b s d = subLineSourceLine P kind b' s d := by
    cases kind
    · exact lineDesc_axis_congr h _ _
    · exact lineDesc_diagonal_congr h rfl _ _ _ _
  rw [hshuf, Distribution.map_map, Distribution.prod_map_eq_bind]
  refine (Distribution.bind_congr_support _ _ (fun r => (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd)).map
    (fun y => ((subLineSourceLine P kind (projX (directPointToPauli P y)) r.2.1 (projX (directPointToPauli P r.1)),
      subLineSourceLine P kind (projZ (directPointToPauli P y)) r.2.2 (projZ (directPointToPauli P r.1))),
      (projX (directPointToPauli P y), projZ (directPointToPauli P y))))) fun r hr => ?_).trans ?_
  · obtain ⟨-, hseeds⟩ := Finset.mem_product.mp hr
    obtain ⟨hsx, hsz⟩ := Finset.mem_product.mp hseeds
    have hx : chiIndex P.toLdParams r.2.1 = subLineXIndex P k := (Finset.mem_filter.mp hsx).2
    have hz : chiIndex P.toLdParams r.2.2 = subLineZIndex P k := (Finset.mem_filter.mp hsz).2
    have hs := subLineExtDirection_mem_span P kind k r.1
    have hptEq (pr : (Fin (2 * P.m + 2) → PauliScalar P) → Fin P.m → PauliScalar P)
        (hadd : ∀ a b, pr (a + b) = pr a + pr b) (hsmul : ∀ (c : PauliScalar P) a, pr (c • a) = c • pr a)
        (idx : Fin P.m) (hsp : pr (directPointToPauli P (subLineExtDirection P kind k r.1)) ∈
          Submodule.span (PauliScalar P) {subLineSourceDirection P kind idx (pr (directPointToPauli P r.1))})
        (x : Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd) (t : DirectScalarQ P.extendedDirectLd) :
        lineRepMap (subLineSourceDirection P kind idx (pr (directPointToPauli P r.1))) (pr (directPointToPauli P x)) =
          lineRepMap (subLineSourceDirection P kind idx (pr (directPointToPauli P r.1)))
            (pr (directPointToPauli P (lineRepMap (subLineExtDirection P kind k r.1) x + t • subLineExtDirection P kind k r.1))) := by
      have h1 := lineRepMap_proj_lineRepMap P pr hadd hsmul (subLineExtDirection P kind k r.1)
        (lineRepMap (subLineExtDirection P kind k r.1) x + t • subLineExtDirection P kind k r.1) _ hsp
      have h2 := lineRepMap_proj_lineRepMap P pr hadd hsmul (subLineExtDirection P kind k r.1) x _ hsp
      rw [lineRepMap_add_smul, lineRepMap_apply_self] at h1; rw [← h2, h1]
    have hfun : (fun p : (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd) × DirectScalarQ P.extendedDirectLd =>
        ((subLineTripleOf P kind k ((p.1, r.1), r.2)).2,
          (projX (directPointToPauli P ((subLineTripleOf P kind k ((p.1, r.1), r.2)).1.base +
            p.2 • (subLineTripleOf P kind k ((p.1, r.1), r.2)).1.direction)),
           projZ (directPointToPauli P ((subLineTripleOf P kind k ((p.1, r.1), r.2)).1.base +
            p.2 • (subLineTripleOf P kind k ((p.1, r.1), r.2)).1.direction))))) =
        fun p => (fun y => ((subLineSourceLine P kind (projX (directPointToPauli P y)) r.2.1 (projX (directPointToPauli P r.1)),
          subLineSourceLine P kind (projZ (directPointToPauli P y)) r.2.2 (projZ (directPointToPauli P r.1))),
          (projX (directPointToPauli P y), projZ (directPointToPauli P y))))
          (lineRepMap (subLineExtDirection P kind k r.1) p.1 + p.2 • subLineExtDirection P kind k r.1) := by
      funext p
      have hb : (subLineTripleOf P kind k ((p.1, r.1), r.2)).1.base = lineRepMap (subLineExtDirection P kind k r.1) p.1 := by cases kind <;> rfl
      have hd : (subLineTripleOf P kind k ((p.1, r.1), r.2)).1.direction = subLineExtDirection P kind k r.1 := by cases kind <;> rfl
      have hcx : subLineSourceLine P kind (projX (directPointToPauli P p.1)) r.2.1 (projX (directPointToPauli P r.1)) =
          subLineSourceLine P kind (projX (directPointToPauli P
            (lineRepMap (subLineExtDirection P kind k r.1) p.1 + p.2 • subLineExtDirection P kind k r.1)))
            r.2.1 (projX (directPointToPauli P r.1)) :=
        hsrcCongr _ _ r.2.1 _ (by rw [hx]; exact hptEq projX (fun _ _ => rfl) (fun _ _ => rfl) _ hs.1 p.1 p.2)
      have hcz : subLineSourceLine P kind (projZ (directPointToPauli P p.1)) r.2.2 (projZ (directPointToPauli P r.1)) =
          subLineSourceLine P kind (projZ (directPointToPauli P
            (lineRepMap (subLineExtDirection P kind k r.1) p.1 + p.2 • subLineExtDirection P kind k r.1)))
            r.2.2 (projZ (directPointToPauli P r.1)) :=
        hsrcCongr _ _ r.2.2 _ (by rw [hz]; exact hptEq projZ (fun _ _ => rfl) (fun _ _ => rfl) _ hs.2 p.1 p.2)
      change ((_, _), _) = _; rw [hb, hd, hcx, hcz]
    rw [hfun, ← uniformDistribution_prod, ← uniformDistribution_map_lineRepMap_add_smul (subLineExtDirection P kind k r.1),
      Distribution.map_map]
  · refine (Distribution.prod_map_eq_bind
      (Distribution.prod (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd))
        (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (subLineSeedDist P (subLineZIndex P k))))
      (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd))
      (fun w => ((subLineSourceLine P kind (projX (directPointToPauli P w.2)) w.1.2.1 (projX (directPointToPauli P w.1.1)),
        subLineSourceLine P kind (projZ (directPointToPauli P w.2)) w.1.2.2 (projZ (directPointToPauli P w.1.1))),
        (projX (directPointToPauli P w.2), projZ (directPointToPauli P w.2))))).symm.trans ?_
    rw [← hfin, Distribution.map_map, ← uniformDistribution_map_projX_projZ_pauli,
      Distribution.prod_map_left (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd)),
      Distribution.prod_map_right _ (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd)),
      Distribution.prod_map_left _ (uniformDistribution (Fin (2 * P.m + 2) → DirectScalarQ P.extendedDirectLd)),
      Distribution.map_map, Distribution.map_map]

theorem exists_subLineWitness (P : AdmissibleParams) : Nonempty (SubLineWitness P) := by
  classical
  have hBaseSpan (kind : LineKind) (k : Fin (2 * P.m + 2)) (w : SubLineSamplingData P)
      (hx : chiIndex P.toLdParams w.2.1 = subLineXIndex P k) (hz : chiIndex P.toLdParams w.2.2 = subLineZIndex P k) :
      ((subLineTripleOf P kind k w).2.1.base =
        lineRepMap (subLineTripleOf P kind k w).2.1.direction (projX (directPointToPauli P (subLineTripleOf P kind k w).1.base))) ∧
      ((subLineTripleOf P kind k w).2.2.base =
        lineRepMap (subLineTripleOf P kind k w).2.2.direction (projZ (directPointToPauli P (subLineTripleOf P kind k w).1.base))) ∧
      (projX (directPointToPauli P (subLineTripleOf P kind k w).1.direction) ∈
        Submodule.span (PauliScalar P) {(subLineTripleOf P kind k w).2.1.direction}) ∧
      (projZ (directPointToPauli P (subLineTripleOf P kind k w).1.direction) ∈
        Submodule.span (PauliScalar P) {(subLineTripleOf P kind k w).2.2.direction}) := by
    have hs := subLineExtDirection_mem_span P kind k w.1.2
    have hdirE : (subLineTripleOf P kind k w).1.direction = subLineExtDirection P kind k w.1.2 := by cases kind <;> rfl
    have hbaseE : (subLineTripleOf P kind k w).1.base = lineRepMap (subLineExtDirection P kind k w.1.2) w.1.1 := by cases kind <;> rfl
    have hdirX : (subLineTripleOf P kind k w).2.1.direction = subLineSourceDirection P kind (subLineXIndex P k) (projX (directPointToPauli P w.1.2)) := by
      rw [← hx]; cases kind <;> rfl
    have hdirZ : (subLineTripleOf P kind k w).2.2.direction = subLineSourceDirection P kind (subLineZIndex P k) (projZ (directPointToPauli P w.1.2)) := by
      rw [← hz]; cases kind <;> rfl
    have hbaseX : (subLineTripleOf P kind k w).2.1.base = lineRepMap (subLineSourceDirection P kind (subLineXIndex P k) (projX (directPointToPauli P w.1.2))) (projX (directPointToPauli P w.1.1)) := by
      rw [← hx]; cases kind <;> rfl
    have hbaseZ : (subLineTripleOf P kind k w).2.2.base = lineRepMap (subLineSourceDirection P kind (subLineZIndex P k) (projZ (directPointToPauli P w.1.2))) (projZ (directPointToPauli P w.1.1)) := by
      rw [← hz]; cases kind <;> rfl
    refine ⟨?_, ?_, by rw [hdirE, hdirX]; exact hs.1, by rw [hdirE, hdirZ]; exact hs.2⟩
    · rw [hbaseX, hdirX, hbaseE]; exact (lineRepMap_proj_lineRepMap P projX (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ hs.1).symm
    · rw [hbaseZ, hdirZ, hbaseE]; exact (lineRepMap_proj_lineRepMap P projZ (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ hs.2).symm
  have hSupp {sample : SubLineTriple P} (hs : sample ∈ (subLineDist P).support) :
      ∃ kind k w, chiIndex P.toLdParams w.2.1 = subLineXIndex P k ∧ chiIndex P.toLdParams w.2.2 = subLineZIndex P k ∧
        sample = subLineTripleOf P kind k w := by
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp (hs : sample ∈ (uniformDistribution (Fin 2)).support.biUnion _)
    obtain ⟨kind, hkind⟩ : ∃ kind, sample ∈ (subLineBranchDist P kind).support := by
      fin_cases c
      · exact ⟨.axis, by simpa using hc⟩
      · exact ⟨.diagonal, by simpa using hc⟩
    obtain ⟨kw, hkw, hkw'⟩ := Finset.mem_image.mp hkind
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (hkw : kw ∈ (uniformDistribution (Fin (2 * P.m + 2))).support.biUnion _)
    obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp hk
    obtain ⟨-, hseeds⟩ := Finset.mem_product.mp hw
    obtain ⟨hsx, hsz⟩ := Finset.mem_product.mp hseeds
    exact ⟨kind, k, w, (Finset.mem_filter.mp hsx).2, (Finset.mem_filter.mp hsz).2, by rw [← hkw', ← hw']⟩
  have hSampProb : (subLineSamplingDist P).IsProbability :=
    Distribution.bind_isProbability _ _ (uniformDistribution_isProbability _) fun _ _ =>
      Distribution.IsProbability.map (Distribution.prod_isProbability _ _ (uniformDistribution_isProbability _)
        (Distribution.prod_isProbability _ _ (subLineSeedDist_isProbability P _) (subLineSeedDist_isProbability P _))) _
  refine ⟨{
    D := subLineDist P, isProbability := ?_, extended_marginal := ?_, incidence := ?_,
    compatibility := ?_, source_mixture := ?_, axis_closure := ?_ }⟩
  · refine Distribution.bind_isProbability _ _ (uniformDistribution_isProbability _) fun c _ => ?_
    fin_cases c <;> exact Distribution.IsProbability.map hSampProb _
  · have hbr (kind : LineKind) : (subLineBranchDist P kind).map Prod.fst =
        (uniformDistribution (DirectLdSpace P.extendedDirectLd)).map (subLineExtLineOfSample P kind) := by
      let eS : DirectLdSpace P.extendedDirectLd ≃ Fin (2 * P.m + 2) × SubLinePointDir P :=
        { toFun := fun s => (s.index, s.point, s.direction), invFun := fun w => ⟨w.2.1, w.1, w.2.2⟩,
          left_inv := fun s => by cases s; rfl, right_inv := fun _ => rfl }
      rw [subLineBranchDist, Distribution.map_map, subLineSamplingDist, Distribution.bind_map]
      refine (Distribution.bind_congr_support _ _
        (fun k => (uniformDistribution (SubLinePointDir P)).map fun pd => subLineExtLineOfSample P kind ⟨pd.1, k, pd.2⟩)
        fun k _ => by
          rw [Distribution.map_map]
          exact Distribution.prod_map_of_fst (uniformDistribution (SubLinePointDir P)) _
            (Distribution.prod_isProbability _ _ (subLineSeedDist_isProbability P _) (subLineSeedDist_isProbability P _))
            (fun pd => subLineExtLineOfSample P kind ⟨pd.1, k, pd.2⟩)).trans ?_
      rw [← Distribution.prod_map_eq_bind (uniformDistribution (Fin (2 * P.m + 2))) (uniformDistribution (SubLinePointDir P))
          (fun w => subLineExtLineOfSample P kind ⟨w.2.1, w.1, w.2.2⟩),
        ← uniformDistribution_prod, ← uniformDistribution_map_equiv eS, Distribution.map_map]; rfl
    rw [subLineDist, Distribution.bind_map, directLinePointDist, ← Distribution.bind_uniform_fin_two, Distribution.bind_map]
    refine Distribution.bind_congr_support _ _ _ fun c _ => ?_
    fin_cases c
    · change (subLineBranchDist P .axis).map Prod.fst = (directALinePointDist P.extendedDirectLd).map Prod.fst
      rw [hbr .axis, directALinePointDist, Distribution.map_map]; rfl
    · change (subLineBranchDist P .diagonal).map Prod.fst = (directDLinePointDist P.extendedDirectLd).map Prod.fst
      rw [hbr .diagonal, directDLinePointDist, Distribution.map_map]; rfl
  · intro sample hsample u hu
    obtain ⟨kind, k, w, hx, hz, rfl⟩ := hSupp hsample
    obtain ⟨hbX, hbZ, hsX, hsZ⟩ := hBaseSpan kind k w hx hz
    obtain ⟨t, rfl⟩ := hu
    have hmem (pr : (Fin (2 * P.m + 2) → PauliScalar P) → Fin P.m → PauliScalar P)
        (hadd : ∀ a b, pr (a + b) = pr a + pr b) (hsmul : ∀ (c : PauliScalar P) a, pr (c • a) = c • pr a)
        (L : LineDesc P.toLdParams) (hb : L.base = lineRepMap L.direction (pr (directPointToPauli P (subLineTripleOf P kind k w).1.base)))
        (hd : pr (directPointToPauli P (subLineTripleOf P kind k w).1.direction) ∈ Submodule.span (PauliScalar P) {L.direction}) :
        pr (directPointToPauli P ((subLineTripleOf P kind k w).1.base + t • (subLineTripleOf P kind k w).1.direction)) ∈ L.pointSet := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hd
      rw [LineDesc.pointSet, hb, linePoints_eq_of_mem _ L.direction _ (mem_linePoints_lineRepMap L.direction _)]
      exact ⟨extendedDirectScalarEquiv P t * c, by rw [directPointToPauli_add, directPointToPauli_smul, hadd, hsmul, ← hc]; module⟩
    exact ⟨hmem projX (fun _ _ => rfl) (fun _ _ => rfl) _ hbX hsX, hmem projZ (fun _ _ => rfl) (fun _ _ => rfl) _ hbZ hsZ⟩
  · intro sample hsample
    obtain ⟨kind, k, w, hx, hz, rfl⟩ := hSupp hsample
    obtain ⟨hbX, hbZ, hsX, hsZ⟩ := hBaseSpan kind k w hx hz
    obtain ⟨aX, haX⟩ := Submodule.mem_span_singleton.mp (sub_lineRepMap_mem_span (subLineTripleOf P kind k w).2.1.direction (projX (directPointToPauli P (subLineTripleOf P kind k w).1.base)))
    obtain ⟨aZ, haZ⟩ := Submodule.mem_span_singleton.mp (sub_lineRepMap_mem_span (subLineTripleOf P kind k w).2.2.direction (projZ (directPointToPauli P (subLineTripleOf P kind k w).1.base)))
    obtain ⟨bX, hbX'⟩ := Submodule.mem_span_singleton.mp hsX
    obtain ⟨bZ, hbZ'⟩ := Submodule.mem_span_singleton.mp hsZ
    have hcb (u v : Fin (2 * P.m + 2) → PauliScalar P) (uX vX uZ vZ : Fin P.m → PauliScalar P)
        (hX : projX u = uX + aX • vX) (hXv : projX v = bX • vX)
        (hZ : projZ u = uZ + aZ • vZ) (hZv : projZ v = bZ • vZ) :
        IsCombineLineCompatible u v uX vX uZ vZ aX bX aZ bZ (u (alphaVar P.m)) (v (alphaVar P.m)) (u (betaVar P.m)) (v (betaVar P.m)) :=
      ⟨rfl, rfl, rfl, rfl, fun t => ⟨by rw [projX_add, show projX (t • v) = t • projX v from rfl, hX, hXv]; module,
        by rw [projZ_add, show projZ (t • v) = t • projZ v from rfl, hZ, hZv]; module⟩⟩
    exact ⟨aX, bX, aZ, bZ, _, _, _, _, hcb _ _ _ _ _ _ (by rw [hbX, haX]; abel) hbX'.symm (by rw [hbZ, haZ]; abel) hbZ'.symm⟩
  · let compBr (kind : LineKind) : Distribution (SubLineComponent P) :=
      (uniformDistribution (Fin (2 * P.m + 2))).map fun k => (kind, (subLineXIndex P k, subLineZIndex P k))
    let compDist : Distribution (SubLineComponent P) :=
      Distribution.bind (uniformDistribution (Fin 2)) ![compBr .axis, compBr .diagonal]
    have hmix (proj : SubLineTriple P × (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) →
          (LineDesc P.toLdParams × LineDesc P.toLdParams) × (Fin P.m → PauliScalar P))
        (comp : SubLineComponent P → Distribution ((LineDesc P.toLdParams × LineDesc P.toLdParams) × (Fin P.m → PauliScalar P)))
        (sel : ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)) → Fin P.m → PauliScalar P)
        (hproj : ∀ t u, proj (t, u) = (t.2, sel (projX (directPointToPauli P u), projZ (directPointToPauli P u))))
        (hcomp : ∀ kind i j, comp (kind, (i, j)) = (Distribution.prod (restrictedLinePointDist P kind i) (restrictedLinePointDist P kind j)).map
          fun s => ((s.1.1, s.2.1), sel (s.1.2, s.2.2))) :
        (subLinePointDist P (subLineDist P)).map proj = Distribution.bind compDist comp := by
      have hbr (kind : LineKind) : (subLinePointDist P (subLineBranchDist P kind)).map proj =
          Distribution.bind (compBr kind) comp := by
        have h1 : subLineBranchDist P kind = Distribution.bind (uniformDistribution (Fin (2 * P.m + 2))) fun k =>
            (Distribution.prod (uniformDistribution (SubLinePointDir P))
              (Distribution.prod (subLineSeedDist P (subLineXIndex P k)) (subLineSeedDist P (subLineZIndex P k)))).map
              fun w => subLineTripleOf P kind k w := by
          rw [subLineBranchDist, subLineSamplingDist, Distribution.bind_map]
          exact Distribution.bind_congr_support _ _ _ fun k _ => Distribution.map_map _ _ _
        rw [h1, subLinePointDist, Distribution.prod_bind_left, Distribution.bind_map, Distribution.bind_map,
          Distribution.bind_map_left]
        refine Distribution.bind_congr_support _ _ _ fun k _ => ?_
        rw [Distribution.prod_map_left, Distribution.map_map, Distribution.map_map]
        have hj := congrArg (fun d => d.map fun z => (z.1, sel z.2)) (subLineBranchSamplingData_map_joint P kind k)
        simp only [Distribution.map_map] at hj
        have hproj' : (fun x : SubLineSamplingData P × DirectScalarQ P.extendedDirectLd =>
            proj (subLineTripleOf P kind k x.1,
              (subLineTripleOf P kind k x.1).1.base + x.2 • (subLineTripleOf P kind k x.1).1.direction)) =
            fun x => ((subLineTripleOf P kind k x.1).2, sel (projX (directPointToPauli P
              ((subLineTripleOf P kind k x.1).1.base + x.2 • (subLineTripleOf P kind k x.1).1.direction)),
              projZ (directPointToPauli P
                ((subLineTripleOf P kind k x.1).1.base + x.2 • (subLineTripleOf P kind k x.1).1.direction)))) :=
          funext fun x => hproj _ _
        change (Distribution.prod _ _).map (fun x => proj (subLineTripleOf P kind k x.1,
          (subLineTripleOf P kind k x.1).1.base + x.2 • (subLineTripleOf P kind k x.1).1.direction)) = _
        rw [hproj', hj, hcomp, restrictedLinePointDist_eq_map_prod, restrictedLinePointDist_eq_map_prod,
          Distribution.prod_map_left, Distribution.prod_map_right, Distribution.map_map, Distribution.map_map]
      rw [subLineDist, subLinePointDist, Distribution.prod_bind_left, Distribution.bind_map, Distribution.bind_map,
        Distribution.bind_bind]
      refine Distribution.bind_congr_support _ _ _ fun c _ => ?_
      fin_cases c
      · exact hbr .axis
      · exact hbr .diagonal
    refine ⟨compDist, Distribution.bind_isProbability _ _ (uniformDistribution_isProbability _) fun c _ => by
        fin_cases c <;> exact Distribution.IsProbability.map (uniformDistribution_isProbability _) _,
      hmix subLineXProjection (subLineXComponentDist P) Prod.fst (fun _ _ => rfl)
        (fun kind i j => by unfold subLineXComponentDist; rw [Distribution.prod_map_right, Distribution.map_map]),
      hmix subLineZProjection (subLineZComponentDist P) Prod.snd (fun _ _ => rfl)
        (fun kind i j => by unfold subLineZComponentDist; rw [Distribution.prod_map_left, Distribution.map_map])⟩
  · intro sample hsample haxis
    obtain ⟨kind, k, w, _, _, rfl⟩ := hSupp hsample
    have hk : kind = .axis := by rw [← show (subLineTripleOf P kind k w).1.kind = kind by cases kind <;> rfl]; exact haxis
    subst hk; exact ⟨rfl, rfl⟩

end

end MIPStarRE.QPBT
