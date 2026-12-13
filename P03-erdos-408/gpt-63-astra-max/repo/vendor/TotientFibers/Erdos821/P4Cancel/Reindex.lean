module

public import Erdos821.P4Probe.Bridge
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public noncomputable section

namespace Erdos821.P4Cancel

section
open Blueprint.Graph P4Probe
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {M : ℕ}

section
variable (π : P.BigPermutations M) (a : P.BigLabels M)

lemma actBig_inv_actBig :
    P.actBig π⁻¹ (P.actBig π a) = a := by
  funext g i
  simp [PrimeGroups.actBig]

lemma actBig_actBig_inv :
    P.actBig π (P.actBig π⁻¹ a) = a := by
  funext g i
  simp [PrimeGroups.actBig]

end

lemma actBig_actBig (π ρ : P.BigPermutations M) (a : P.BigLabels M) :
    P.actBig π (P.actBig ρ a) = P.actBig (ρ * π) a := rfl

/-- The action of one permutation tuple, as an equivalence of label tuples. -/
def actEquiv (π : P.BigPermutations M) : P.BigLabels M ≃ P.BigLabels M where
  toFun := P.actBig π
  invFun := P.actBig π⁻¹
  left_inv a := actBig_inv_actBig π a
  right_inv a := actBig_actBig_inv π a

/-- Permutation average of a test. -/
def symTest (P : PrimeGroups) (M : ℕ) (f : P.BigLabels M → ℂ) (a : P.BigLabels M) : ℂ :=
  ((Fintype.card <| P.BigPermutations M : ℂ))⁻¹ * ∑ π : P.BigPermutations M, f (P.actBig π a)

lemma symTest_invariant (f : P.BigLabels M → ℂ) (ρ : P.BigPermutations M)
    (a : P.BigLabels M) : symTest P M f (P.actBig ρ a) = symTest P M f a := by
  unfold symTest
  congr 1
  simp_rw [actBig_actBig]
  exact Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => rfl

lemma pair_transport (K : P.BigLabels M → P.BigLabels M → ℂ)
    (f g : P.BigLabels M → ℂ) (π τ : P.BigPermutations M) :
    (∑ a, ∑ b, (P.idealMass a : ℂ) * star (f a) * K (P.actBig π a) (P.actBig τ b) * g b) =
      ∑ a, ∑ b, (P.idealMass a : ℂ) * star (f <| P.actBig π⁻¹ a) * K a b *
        g (P.actBig τ⁻¹ b) := by
  apply Fintype.sum_equiv <| actEquiv π
  intro a
  apply Fintype.sum_equiv <| actEquiv τ
  intro b
  simp only [actEquiv, Equiv.coe_fn_mk, idealMass_act, actBig_inv_actBig]

lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (φ : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ x, ∑ y, φ a b x y) = ∑ x, ∑ y, ∑ a, ∑ b, φ a b x y := Eq.trans
    (Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm) Finset.sum_comm)
    <| Eq.trans
      (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm)
      <| Finset.sum_congr rfl fun x _ => Finset.sum_comm

lemma star_symTest (f : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    star (symTest P M f a) =
      ((Fintype.card <| P.BigPermutations M : ℂ))⁻¹ *
        ∑ π : P.BigPermutations M, star (f <| P.actBig π a) := by
  unfold symTest
  rw [star_mul, star_sum, mul_comm]
  congr 1
  simp

lemma symmetrized_pair (K : P.BigLabels M → P.BigLabels M → ℂ)
    (f g : P.BigLabels M → ℂ) :
    idealFullPair (fun a b => ((Fintype.card <| P.BigPermutations M : ℂ) ^ 2)⁻¹ *
        ∑ π : P.BigPermutations M, ∑ τ : P.BigPermutations M,
          K (P.actBig π a) (P.actBig τ b)) f g =
      idealFullPair K (symTest P M f) (symTest P M g) := by
  have hc2 : ((Fintype.card <| P.BigPermutations M : ℂ) ^ 2)⁻¹ =
      ((Fintype.card <| P.BigPermutations M : ℂ))⁻¹ *
        ((Fintype.card <| P.BigPermutations M : ℂ))⁻¹ := by
    rw [sq, mul_inv]
  set c : ℂ := ((Fintype.card <| P.BigPermutations M : ℂ))⁻¹ with hc
  have hL : idealFullPair (fun a b => ((Fintype.card <| P.BigPermutations M : ℂ) ^ 2)⁻¹ *
        ∑ π : P.BigPermutations M, ∑ τ : P.BigPermutations M,
          K (P.actBig π a) (P.actBig τ b)) f g =
      ∑ a, ∑ b, ∑ π : P.BigPermutations M, ∑ τ : P.BigPermutations M,
        c * c * ((P.idealMass a : ℂ) * star (f a) * K (P.actBig π a) (P.actBig τ b) * g b) := by
    unfold idealFullPair
    rw [hc2]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro π _
    apply Finset.sum_congr rfl; intro τ _
    ring
  have hR : idealFullPair K (symTest P M f) (symTest P M g) =
      ∑ a, ∑ b, ∑ π : P.BigPermutations M, ∑ τ : P.BigPermutations M,
        c * c * ((P.idealMass a : ℂ) * star (f <| P.actBig π a) * K a b *
          g (P.actBig τ b)) := by
    unfold idealFullPair
    simp only [star_symTest]
    unfold symTest
    rw [← hc]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro π _
    apply Finset.sum_congr rfl; intro τ _
    ring
  rw [hL, hR]
  conv_lhs => rw [sum4_swap]
  conv_rhs => rw [sum4_swap]
  have hX : ∀ π τ : P.BigPermutations M,
      (∑ a, ∑ b, c * c * ((P.idealMass a : ℂ) * star (f a) *
        K (P.actBig π a) (P.actBig τ b) * g b)) =
      ∑ a, ∑ b, c * c * ((P.idealMass a : ℂ) * star (f <| P.actBig π⁻¹ a) * K a b *
          g (P.actBig τ⁻¹ b)) := by
    intro π τ
    have h := congrArg (c * c * ·) <| pair_transport K f g π τ
    simpa only [Finset.mul_sum] using h
  refine Finset.sum_congr rfl (fun π _ => Finset.sum_congr rfl fun τ _ => hX π τ) |>.trans ?_
  apply Fintype.sum_equiv <| Equiv.inv <| P.BigPermutations M
  intro π
  apply Fintype.sum_equiv <| Equiv.inv <| P.BigPermutations M
  intro τ
  rfl

variable (hV : ∀ g, 0 < P.V g) (f : P.BigLabels M → ℂ)
include hV

lemma symTest_sqNorm_le :
    (∑ a, P.idealMass a * ‖symTest P M f a‖ ^ 2) ≤ ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  set N : ℕ := Fintype.card <| P.BigPermutations M with hN
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  have hpt : ∀ a, ‖symTest P M f a‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ π : P.BigPermutations M, ‖f <| P.actBig π a‖ ^ 2 := by
    intro a
    have h1 : ‖symTest P M f a‖ ≤ (N : ℝ)⁻¹ * ∑ π : P.BigPermutations M, ‖f <| P.actBig π a‖ := by
      unfold symTest
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) <| by positivity
    have h2 : (∑ π : P.BigPermutations M, ‖f <| P.actBig π a‖) ^ 2 ≤
        (N : ℝ) * ∑ π : P.BigPermutations M, ‖f <| P.actBig π a‖ ^ 2 := by
      simpa [hN] using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (P.BigPermutations M)))
        (f := fun π => ‖f <| P.actBig π a‖))
    calc _ ≤ (N : ℝ)⁻¹ ^ 2 * (∑ π : P.BigPermutations M, ‖f <| P.actBig π a‖) ^ 2 :=
        le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) h1 2) <| by ring
      _ ≤ _ :=
          mul_le_mul_of_nonneg_left h2 <| by positivity
      _ = _ := by field_simp
  calc _ ≤ (N : ℝ)⁻¹ * ∑ π : P.BigPermutations M, ∑ a, P.idealMass a * ‖f <| P.actBig π a‖ ^ 2 :=
      le_of_le_of_eq (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) <| (fun a => idealMass_pos P M hV a |>.le) a) <| by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro π _
        apply Finset.sum_congr rfl; intro a _
        ring
    _ = (N : ℝ)⁻¹ * ∑ _π : P.BigPermutations M, ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
        congr 1
        apply Finset.sum_congr rfl; intro π _
        apply Fintype.sum_equiv <| actEquiv π
        intro a
        simp only [actEquiv, Equiv.coe_fn_mk, idealMass_act]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
        field_simp

lemma symTest_norm_le :
    idealVectorNorm P M (symTest P M f) ≤ idealVectorNorm P M f :=
  Real.sqrt_le_sqrt <| symTest_sqNorm_le hV f

end

/-! Transport of big label tuples to the flat row world `Fin s × Fin M`
used by `SymmetricFullComponentTask` and `RowBridge`. -/

section
open Blueprint.Graph P4Probe
attribute [local instance] Classical.propDecidable

local instance (priority := high) rowSiteDecEq (s M : ℕ) : DecidableEq <| RowSite s M :=
  Classical.decEq _

variable (P : PrimeGroups) (M : ℕ)

abbrev rowCount : ℕ := Fintype.card P.BigGroup
def rowEquiv : Fin (rowCount P) ≃ P.BigGroup := Fintype.equivFin P.BigGroup |>.symm

attribute [irreducible] rowEquiv

abbrev rowAlpha : Fin (rowCount P) → Type := fun g => P.Prime (rowEquiv P g).val
def rowW : ∀ g, rowAlpha P g → ℝ := fun g p => P.mu (rowEquiv P g).val p
abbrev FlatSample := ProductSample <| FlatAlphabet (rowAlpha P) M

abbrev flatW : ∀ z : RowSite (rowCount P) M, FlatAlphabet (rowAlpha P) M z → ℝ :=
  flatWeight <| rowW P

def toRows : P.BigLabels M ≃ ProbeSample (rowAlpha P) M :=
  Equiv.piCongrLeft (fun h : P.BigGroup => Fin M → P.Prime h.val) (rowEquiv P) |>.symm

def toFlat : P.BigLabels M ≃ FlatSample P M := toRows P M |>.trans flattenRows

variable {P M}

@[simp] lemma toRows_apply (a : P.BigLabels M) (g : Fin <| rowCount P) (i : Fin M) :
    toRows P M a g i = a (rowEquiv P g) i := rfl

@[simp] lemma toRows_symm_apply (x : ProbeSample (rowAlpha P) M) (g : Fin <| rowCount P) :
    (toRows P M).symm x (rowEquiv P g) = x g := by
  simp [toRows, Equiv.piCongrLeft_apply_apply]

@[simp] lemma toFlat_apply (a : P.BigLabels M) (z : RowSite (rowCount P) M) :
    toFlat P M a z = a (rowEquiv P z.1) z.2 := rfl

section
variable (hV : ∀ g, 0 < P.V g)
include hV

lemma rowW_nonneg : ∀ g a, 0 ≤ rowW P g a :=
  fun _ a => graph_mu_pos P _ (hV _) a |>.le

lemma rowW_sum : ∀ g, ∑ a, rowW P g a = 1 :=
  fun _ => graph_mu_sum P _ <| hV _

lemma flatW_nonneg : ∀ z a, 0 ≤ flatW P M z a :=
  fun z a => rowW_nonneg hV z.1 a

lemma flatW_sum : ∀ z, ∑ a, flatW P M z a = 1 :=
  fun z => rowW_sum hV z.1

end

lemma rows_weight (a : P.BigLabels M) :
    sampleWeight (rowW P) (toRows P M a) = P.idealMass a := by
  exact Equiv.prod_comp (rowEquiv P) fun g => ∏ i, P.mu g.val (a g i)

lemma flat_weight (a : P.BigLabels M) :
    productWeight (flatW P M) (toFlat P M a) = P.idealMass a := by
  rw [← rows_weight a, ← flatWeight_eq]
  rfl

section
variable (F : P.BigLabels M → ℂ)

/-- A test on big labels, viewed on the flat sample space. -/
def flatTest : FlatSample P M → ℂ :=
  fun x => F <| toFlat P M |>.symm x

@[simp] lemma flatTest_toFlat (a : P.BigLabels M) :
    flatTest F (toFlat P M a) = F a := by
  simp [flatTest]

end

lemma flatTest_of (H : FlatSample P M → ℂ) :
    flatTest (fun a => H <| toFlat P M a) = H := by
  funext x
  simp [flatTest]

section
variable (F : P.BigLabels M → ℂ)

lemma flat_sqNorm :
    productSqNorm (flatW P M) (flatTest F) = ∑ a, P.idealMass a * ‖F a‖ ^ 2 := by
  unfold productSqNorm
  symm
  exact Fintype.sum_equiv (toFlat P M) (fun a => P.idealMass a * ‖F a‖ ^ 2)
    (fun x => productWeight (flatW P M) x * ‖flatTest F x‖ ^ 2)
    fun a => by rw [flat_weight, flatTest_toFlat]

lemma idealVectorNorm_flat :
    idealVectorNorm P M F = Real.sqrt (productSqNorm (flatW P M) <| flatTest F) := by
  rw [flat_sqNorm]
  rfl

end

section
variable (T : Finset <| RowSite (rowCount P) M)

section
variable (a b : P.BigLabels M)

/-- Mix the coordinates of a flat site set. -/
def siteMix : P.BigLabels M :=
  fun h i => if (rowEquiv P |>.symm h, i) ∈ T then b h i else a h i

lemma toFlat_mix :
    mixCoords T (toFlat P M a) (toFlat P M b) = toFlat P M (siteMix T a b) := by
  funext z
  by_cases hz : z ∈ T
  · simp [mixCoords, siteMix, hz]
  · simp [mixCoords, siteMix, hz]

end

variable (F : P.BigLabels M → ℂ) (a : P.BigLabels M)

/-- Average over a flat site set, on big labels. -/
def siteAvg : ℂ :=
  ∑ b, (P.idealMass b : ℂ) * F (siteMix T a b)

lemma flat_average :
    productAverage (flatW P M) T (flatTest F) (toFlat P M a) = siteAvg T F a := by
  unfold productAverage siteAvg
  symm
  apply Fintype.sum_equiv <| toFlat P M
  intro b
  rw [flat_weight, toFlat_mix, flatTest_toFlat]

end

section
variable (S : P.BigGroup → Finset (Fin M))

/-- Flat site set of a big-coordinate selection. -/
def siteSet : Finset <| RowSite (rowCount P) M :=
  Finset.univ.filter fun z => z.2 ∈ S (rowEquiv P z.1)

lemma siteAvg_siteSet (F : P.BigLabels M → ℂ) :
    siteAvg (siteSet S) F = bigCoordinateAverage P M S F := by
  funext a
  unfold siteAvg bigCoordinateAverage
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  funext h i
  simp [siteMix, siteSet]

end

lemma siteAvg_empty (hV : ∀ g, 0 < P.V g) (F : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    siteAvg ∅ F a = F a := by
  unfold siteAvg
  simp only [show ∀ b, siteMix (∅ : Finset (RowSite (rowCount P) M)) a b = a by
    intro b; funext h i; simp [siteMix]]
  rw [← Finset.sum_mul]
  rw [show (∑ y : P.BigLabels M, (P.idealMass y : ℂ)) = 1 by
    exact_mod_cast idealMass_sum P M hV, one_mul]

/-- Row symmetry of a big test transports to the flat row world. -/
lemma rows_symmetric (F : P.BigLabels M → ℂ)
    (hF : ∀ (π : P.BigPermutations M) a, F (P.actBig π a) = F a)
    (π : Fin (rowCount P) → Equiv.Perm (Fin M)) (x : ProbeSample (rowAlpha P) M) :
    F (toRows P M |>.symm fun g i => x g <| π g i) = F (toRows P M |>.symm x) := by
  have h : (toRows P M).symm (fun g i => x g <| π g i) =
      P.actBig (fun h => π <| rowEquiv P |>.symm h) (toRows P M |>.symm x) := by
    apply toRows P M |>.injective
    rw [Equiv.apply_symm_apply]
    funext g i
    simp [PrimeGroups.actBig]
  rw [h, hF]

/-! The two side sets and the tail set, in the exact form of
`SymmetricFullComponentTask`. -/

section
variable (m : ℕ) (block : P.BigGroup → Bool) (side : Bool)

def blockSet : Finset <| Fin <| rowCount P :=
  Finset.univ.filter fun g => block (rowEquiv P g) = side

def sideSites :
    Finset <| RowSite (rowCount P) M :=
  Finset.univ.filter fun z : RowSite (rowCount P) M => z.1 ∈ blockSet block side ∧ z.2.val < m

end

def tailSites (J ell : ℕ) : Finset <| RowSite (rowCount P) <| J + ell :=
  Finset.univ.filter fun z : RowSite (rowCount P) <| J + ell => J ≤ z.2.val

lemma blockSet_card (block : P.BigGroup → Bool) (side : Bool) :
    (blockSet (P := P) block side).card =
      (Finset.univ.filter (block · = side)).card := by
  unfold blockSet
  apply Finset.card_bij fun g _ => rowEquiv P g
  · intro g hg; simpa using hg
  · simp
  · intro g hg
    exact ⟨rowEquiv P |>.symm g, by simpa using hg, by simp⟩

lemma siteSet_tail (J ell : ℕ) :
    siteSet (P := P) (tailCoordinates P J ell) = tailSites J ell := by
  ext z
  simp [siteSet, tailSites, tailCoordinates]

section
variable (I : Finset <| RowSite (rowCount P) M) (F : P.BigLabels M → ℂ)

/-- Alternating full component on one side, as a big-label test. -/
def sideFull (a : P.BigLabels M) : ℂ :=
  productFull (flatW P M) I (flatTest F) <| toFlat P M a

lemma flatTest_sideFull :
    flatTest (sideFull I F) = productFull (flatW P M) I (flatTest F) := by
  exact flatTest_of _

end

variable (hV : ∀ g, 0 < P.V g)
include hV

section
variable (I : Finset <| RowSite (rowCount P) M) (F : P.BigLabels M → ℂ)

lemma sub_sideFull (a : P.BigLabels M) :
    F a - sideFull I F a =
      ∑ U ∈ I.powerset.erase ∅, (-((-1 : ℂ) ^ U.card)) * siteAvg U F a := by
  unfold sideFull productFull
  simp_rw [flat_average]
  rw [← Finset.add_sum_erase _ _ <| Finset.empty_mem_powerset I]
  simp only [Finset.card_empty, pow_zero, one_mul, siteAvg_empty hV]
  rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
  simp

lemma sub_sideFull_norm_le :
    idealVectorNorm P M (fun a => F a - sideFull I F a) ≤ idealVectorNorm P M F := by
  rw [idealVectorNorm_flat, idealVectorNorm_flat]
  apply Real.sqrt_le_sqrt
  rw [show flatTest (fun a => F a - sideFull I F a) =
      fun x => flatTest F x - productFull (flatW P M) I (flatTest F) x by
    rw [← flatTest_sideFull]
    rfl]
  exact productFull_complement_sqNorm_le (flatW P M) (flatW_nonneg hV) (flatW_sum hV) I _

end

lemma tail_sideFull (J ell : ℕ)
    (I : Finset <| RowSite (rowCount P) <| J + ell) (F : P.BigLabels (J + ell) → ℂ) :
    bigCoordinateAverage P (J + ell) (tailCoordinates P J ell) (sideFull I F) =
      fun a => productProbeProjection (flatW P <| J + ell) (tailSites J ell) I
        (flatTest F) <| toFlat P (J + ell) a := by
  funext a
  rw [← siteAvg_siteSet, siteSet_tail, ← flat_average, flatTest_sideFull]
  unfold productProbeProjection
  rw [productFull_average_commute (flatW P <| J + ell) <| flatW_sum hV]

end
open Blueprint.Graph P4Probe
attribute [local instance] Classical.propDecidable

local instance (priority := high) rowSiteDecEq' (s M : ℕ) : DecidableEq <| RowSite s M :=
  Classical.decEq _

variable {P : PrimeGroups} {J ell m : ℕ}

/-- Flat sites of one side of a probe choice. -/
def siteOf (hj : m ≤ J) (block : P.BigGroup → Bool) (c : P.BigGroup → Finset (Fin m))
    (side : Bool) : Finset <| RowSite (rowCount P) <| J + ell :=
  Finset.univ.filter fun z : RowSite (rowCount P) <| J + ell =>
    block (rowEquiv P z.1) = side ∧
      z.2 ∈ (c <| rowEquiv P z.1).map (Fin.castLEEmb <| hj.trans <| Nat.le_add_right J ell)

lemma mem_siteSet {M : ℕ} (S : P.BigGroup → Finset (Fin M)) (z : RowSite (rowCount P) M) :
    z ∈ siteSet (P := P) S ↔ z.2 ∈ S (rowEquiv P z.1) := by
  unfold siteSet
  rw [Finset.mem_filter]
  simp

lemma siteSet_patternSide (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (c : ProbeChoice P m block) (side : Bool) :
    siteSet (P := P) (M := J + ell)
      (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m) block side) =
      siteOf hj block c.val side := by
  ext z
  rw [mem_siteSet]
  simp only [siteOf, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold patternSideCoordinates
  by_cases hb : block (rowEquiv P z.1) = side
  · rw [ite_eq_left_of_eq_true _ _ <| eq_true hb]
    simp only [hb, true_and]
    show z.2 ∈ (liftChoice hj c.val (rowEquiv P z.1).val).image _ ↔ _
    rw [liftChoice_big]
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, hx, by rw [← hy]; rfl⟩
    · rintro ⟨x, hx, hxz⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [← hxz]; rfl⟩
  grind

lemma card_filter_rows {s M : ℕ} (p : Fin s → Prop) (S : Fin s → Finset (Fin M))
    (q : RowSite s M → Prop) [DecidablePred q] (hq : ∀ z, q z ↔ p z.1 ∧ z.2 ∈ S z.1) :
    (Finset.univ.filter q).card = ∑ g, if p g then S g |>.card else 0 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hp : p g
  · simp [*]
  · simp [hq, hp]

section
variable (hj : m ≤ J)

lemma sign_card (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (c : ProbeChoice P m block) :
    (∑ j, ((signedPattern hj block Q h ξ c : Pattern P J ell m).changed j).card) =
      (siteOf (ell := ell) hj block c.val false).card +
        (siteOf (ell := ell) hj block c.val true).card := by
  change (∑ j : P.Group, (liftChoice hj c.val j).card) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (P.big · = true)]
  rw [show (∑ j : {j : P.Group // ¬ P.big j = true}, (liftChoice hj c.val j.val).card) = 0 by
    apply Finset.sum_eq_zero
    intro j _
    rw [liftChoice_small hj c.val j.val <| by simpa using j.property]
    rfl, add_zero]
  have h1 : (∑ g : P.BigGroup, (liftChoice hj c.val g.val).card) =
      ∑ g : P.BigGroup, (c.val g).card := by
    apply Finset.sum_congr rfl
    intro g _
    rw [liftChoice_big, Finset.card_image_of_injective _ <| Fin.castLE_injective hj]
  refine h1.trans ?_
  unfold siteOf
  rw [card_filter_rows (fun g => block (rowEquiv P g) = false)
      (fun g => c.val (rowEquiv P g) |>.map <| Fin.castLEEmb <| hj.trans <| Nat.le_add_right J ell)
      _ fun z => Iff.rfl,
    card_filter_rows (fun g => block (rowEquiv P g) = true)
      (fun g => c.val (rowEquiv P g) |>.map <| Fin.castLEEmb <| hj.trans <| Nat.le_add_right J ell)
      _ fun z => Iff.rfl, ← Finset.sum_add_distrib,
    ← Equiv.sum_comp <| rowEquiv P]
  apply Finset.sum_congr rfl
  intro g _
  cases hb : block <| rowEquiv P g <;> simp

/-- Inverse of the site map: rebuild a choice from two site sets. -/
def choiceOf (p : Finset (RowSite (rowCount P) <| J + ell) ×
    Finset (RowSite (rowCount P) <| J + ell)) : P.BigGroup → Finset (Fin m) :=
  fun g => Finset.univ.filter fun k : Fin m =>
    (rowEquiv P |>.symm g, Fin.castLE (hj.trans <| Nat.le_add_right J ell) k) ∈ p.1 ∪ p.2

lemma mem_siteOf (block : P.BigGroup → Bool) (c : P.BigGroup → Finset (Fin m))
    (side : Bool) (z : RowSite (rowCount P) <| J + ell) :
    z ∈ siteOf hj block c side ↔ block (rowEquiv P z.1) = side ∧
      z.2 ∈ (c <| rowEquiv P z.1).map (Fin.castLEEmb <| hj.trans <| Nat.le_add_right J ell) := by
  unfold siteOf
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

lemma mem_choiceOf (p : Finset (RowSite (rowCount P) <| J + ell) ×
    Finset (RowSite (rowCount P) <| J + ell)) (g : P.BigGroup) (k : Fin m) :
    k ∈ choiceOf hj p g ↔
      (rowEquiv P |>.symm g, Fin.castLE (hj.trans <| Nat.le_add_right J ell) k) ∈ p.1 ∪ p.2 := by
  unfold choiceOf
  simp

end

lemma mem_sideSites {M : ℕ} (block : P.BigGroup → Bool) (side : Bool)
    (z : RowSite (rowCount P) M) :
    z ∈ sideSites (P := P) (M := M) m block side ↔
      block (rowEquiv P z.1) = side ∧ z.2.val < m := by
  unfold sideSites blockSet
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

lemma choice_sum (hj : m ≤ J) (block : P.BigGroup → Bool)
    (ψ : Finset (RowSite (rowCount P) <| J + ell) → Finset (RowSite (rowCount P) <| J + ell) → ℂ) :
    (∑ c : ProbeChoice P m block,
      ψ (siteOf hj block c.val false) (siteOf hj block c.val true)) =
      ∑ U ∈ (sideSites (P := P) (M := J + ell) m block false).powerset.erase ∅,
        ∑ V ∈ (sideSites (P := P) (M := J + ell) m block true).powerset.erase ∅, ψ U V := by
  have hmM := hj.trans <| Nat.le_add_right J ell
  rw [← Finset.sum_product']
  -- membership of the site sets
  have hsub : ∀ (c : ProbeChoice P m block) (side : Bool),
      siteOf (ell := ell) hj block c.val side ⊆ sideSites (P := P) (M := J + ell) m block side := by
    intro c side z hz
    rw [mem_siteOf, Finset.mem_map] at hz
    rw [mem_sideSites]
    obtain ⟨hb, x, _, hx⟩ := hz
    refine ⟨hb, ?_⟩
    rw [← hx]
    exact x.isLt
  have hne : ∀ (c : ProbeChoice P m block) (side : Bool),
      siteOf (ell := ell) hj block c.val side ≠ ∅ := by
    intro c side
    obtain ⟨g, hg, k, hk⟩ := c.property side
    apply Finset.nonempty_iff_ne_empty.mp
    refine ⟨((rowEquiv P).symm g, Fin.castLE hmM k), ?_⟩
    rw [mem_siteOf]
    simp only [Equiv.apply_symm_apply]
    exact ⟨hg, Finset.mem_map_of_mem _ hk⟩
  -- the inverse is a probe choice
  have hchoice : ∀ p ∈ ((sideSites (P := P) (M := J + ell) m block false).powerset.erase ∅) ×ˢ
      ((sideSites (P := P) (M := J + ell) m block true).powerset.erase ∅),
      ∀ side : Bool, ∃ g : P.BigGroup, block g = side ∧ (choiceOf hj p g).Nonempty := by
    intro p hp side
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset] at hp
    obtain ⟨⟨hU0, hU⟩, ⟨hV0, hV⟩⟩ := hp
    have key : ∀ (W : Finset <| RowSite (rowCount P) <| J + ell), W ≠ ∅ →
        W ⊆ sideSites m block side → W ⊆ p.1 ∪ p.2 →
        ∃ g : P.BigGroup, block g = side ∧ (choiceOf hj p g).Nonempty := by
      intro W hW0 hW hWp
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
      have hz' := (mem_sideSites block side z).mp <| hW hz
      refine ⟨rowEquiv P z.1, hz'.1, ⟨⟨z.2.val, hz'.2⟩, ?_⟩⟩
      rw [mem_choiceOf, Equiv.symm_apply_apply]
      have : (z.1, Fin.castLE hmM ⟨z.2.val, hz'.2⟩) = z := Prod.ext rfl <| Fin.ext rfl
      rw [this]
      exact hWp hz
    cases side
    · exact key p.1 hU0 hU Finset.subset_union_left
    · exact key p.2 hV0 hV Finset.subset_union_right
  refine Finset.sum_bij'
    (fun c _ => (siteOf hj block c.val false, siteOf hj block c.val true))
    (fun p hp => ⟨choiceOf hj p, hchoice p hp⟩) ?_ ?_ ?_ ?_ ?_
  · grind
  · intro p _
    exact Finset.mem_univ _
  · intro c _
    apply Subtype.ext
    funext g
    ext k
    change k ∈ choiceOf hj (siteOf hj block c.val false, siteOf hj block c.val true) g ↔ k ∈ c.val g
    rw [mem_choiceOf, Finset.mem_union, mem_siteOf, mem_siteOf]
    simp only [Equiv.apply_symm_apply]
    rw [show Fin.castLE hmM k ∈ (c.val g).map (Fin.castLEEmb hmM) ↔ k ∈ c.val g by
      rw [← Fin.castLEEmb_apply hmM k, Finset.mem_map']]
    cases block g <;> simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset] at hp
    obtain ⟨⟨_, hU⟩, ⟨_, hV⟩⟩ := hp
    have hside : ∀ (side : Bool) (W W' : Finset <| RowSite (rowCount P) <| J + ell),
        W ⊆ sideSites m block side → W' ⊆ sideSites m block (!side) →
        ∀ z, (block (rowEquiv P z.1) = side ∧
          ∃ k : Fin m, ((rowEquiv P).symm <| rowEquiv P z.1, Fin.castLE hmM k) ∈ W ∪ W' ∧
            Fin.castLE hmM k = z.2) ↔ z ∈ W := by
      intro side W W' hW hW' z
      simp only [Equiv.symm_apply_apply]
      constructor
      · rintro ⟨hb, k, hk, hkz⟩
        have hz : (z.1, Fin.castLE hmM k) = z := Prod.ext rfl hkz
        rw [hz] at hk
        rcases Finset.mem_union.mp hk with hk | hk
        · exact hk
        · have := (mem_sideSites block (!side) z).mp <| hW' hk
          rw [hb] at this
          cases side <;> simp at this
      · intro hz
        have hz' := (mem_sideSites block side z).mp <| hW hz
        refine ⟨hz'.1, ⟨z.2.val, hz'.2⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_union_left _ hz
    have hmem : ∀ side z, z ∈ siteOf (ell := ell) hj block (choiceOf hj p) side ↔
        (block (rowEquiv P z.1) = side ∧
          ∃ k : Fin m, ((rowEquiv P).symm <| rowEquiv P z.1, Fin.castLE hmM k) ∈ p.1 ∪ p.2 ∧
            Fin.castLE hmM k = z.2) := by
      intro side z
      rw [mem_siteOf, Finset.mem_map]
      simp only [mem_choiceOf, Fin.castLEEmb_apply]
    apply Prod.ext
    · ext z
      rw [hmem]
      exact hside false p.1 p.2 hU hV z
    · ext z
      rw [hmem, Finset.union_comm]
      exact hside true p.2 p.1 hV hU z
  simp

/-- The signed all-choice correction is the pairing of the two side complements. -/
lemma correction_sum_eq (hV : ∀ g, 0 < P.V g) (hj : m ≤ J) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ : ℝ) (K : P.BigLabels (J + ell) → P.BigLabels (J + ell) → ℂ)
    (F G : P.BigLabels (J + ell) → ℂ) :
    (∑ c : ProbeChoice P m block,
      (-1 : ℂ) ^ (∑ j, ((signedPattern hj block Q h ξ c : Pattern P J ell m).changed j).card) *
        idealFullPair K
          (bigCoordinateAverage P (J + ell)
            (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m)
              block false) F)
          (bigCoordinateAverage P (J + ell)
            (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m)
              block true) G)) =
      idealFullPair K
        (fun a => F a - sideFull (sideSites (P := P) (M := J + ell) m block false) F a)
        (fun b => G b - sideFull (sideSites (P := P) (M := J + ell) m block true) G b) := by
  have hl : ∀ c : ProbeChoice P m block,
      (-1 : ℂ) ^ (∑ j, ((signedPattern hj block Q h ξ c : Pattern P J ell m).changed j).card) *
        idealFullPair K
          (bigCoordinateAverage P (J + ell)
            (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m)
              block false) F)
          (bigCoordinateAverage P (J + ell)
            (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m)
              block true) G) =
      (fun U V => (-1 : ℂ) ^ (U.card + V.card) * idealFullPair K (siteAvg U F) (siteAvg V G))
        (siteOf hj block c.val false) (siteOf hj block c.val true) := by
    intro c
    rw [sign_card, ← siteAvg_siteSet, ← siteAvg_siteSet, siteSet_patternSide,
      siteSet_patternSide]
  rw [Finset.sum_congr rfl fun c _ => hl c]
  refine choice_sum hj block (fun U V =>
    (-1 : ℂ) ^ (U.card + V.card) * idealFullPair K (siteAvg U F) (siteAvg V G)) |>.trans ?_
  have hF : (fun a => F a - sideFull (sideSites (P := P) (M := J + ell) m block false) F a) =
      fun a => ∑ U ∈ sideSites (P := P) (M := J + ell) m block false |>.powerset.erase ∅,
        (-((-1 : ℂ) ^ U.card)) * siteAvg U F a := by
    funext a; exact sub_sideFull hV _ F a
  have hG : (fun b => G b - sideFull (sideSites (P := P) (M := J + ell) m block true) G b) =
      fun b => ∑ V ∈ sideSites (P := P) (M := J + ell) m block true |>.powerset.erase ∅,
        (-((-1 : ℂ) ^ V.card)) * siteAvg V G b := by
    funext b; exact sub_sideFull hV _ G b
  rw [hF, hG, idealFullPair_sum_both]
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro V _
  simp only [star_neg, star_pow, star_one, pow_add]
  ring

end Erdos821.P4Cancel
