module

public import Erdos821.P4Marg.PatternAveraging
public import Erdos821.P4Independent.DisjointMarginal

@[expose] public noncomputable section

namespace Erdos821.P4Bridge

section
open P4Probe
attribute [local instance] Classical.propDecidable

lemma weighted_mean_sq_le {A : Type*} [Fintype A] (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) (f : A → ℂ) :
    ‖∑ a, (w a : ℂ) * f a‖ ^ 2 ≤ ∑ a, w a * ‖f a‖ ^ 2 := by
  have h := weighted_pair_le w hw (fun _ => 1) f (fun _ => 1) <| by simp
  simp only [star_one, mul_one, norm_one, one_pow] at h
  rw [hsum, Real.sqrt_one, one_mul] at h
  have he : 0 ≤ ∑ a, w a * ‖f a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) <| sq_nonneg _
  have hh := Real.sq_sqrt he
  nlinarith [norm_nonneg (∑ a, (w a : ℂ) * f a), Real.sqrt_nonneg (∑ a, w a * ‖f a‖ ^ 2)]

lemma sum_pair_factor {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (f : A → ℂ) (g : B → ℂ) (K : ℂ) :
    (∑ a, ∑ b, ((w a * v b : ℝ) : ℂ) * star (f a) * g b * K) =
      star (∑ a, (w a : ℂ) * f a) * (∑ b, (v b : ℂ) * g b) * K := by
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma sum_four_factor {A T B U : Type*} [Fintype A] [Fintype T] [Fintype B] [Fintype U]
    (w : A → ℝ) (wt : T → ℝ) (v : B → ℝ) (vu : U → ℝ)
    (f : A → T → ℂ) (g : B → U → ℂ) (K : ℂ) :
    (∑ a, ∑ t, ∑ b, ∑ u,
      ((w a * wt t * v b * vu u : ℝ) : ℂ) * star (f a t) * g b u * K) =
      star (∑ a, ∑ t, ((w a * wt t : ℝ) : ℂ) * f a t) *
        (∑ b, ∑ u, ((v b * vu u : ℝ) : ℂ) * g b u) * K := by
  simpa only [Fintype.sum_prod_type, mul_assoc] using (sum_pair_factor (fun x : A × T => w x.1 * wt x.2)
    (fun x : B × U => v x.1 * vu x.2) (fun x => f x.1 x.2) (fun x => g x.1 x.2) K)

lemma mean_product_sq_le {A T : Type*} [Fintype A] [Fintype T]
    (w : A → ℝ) (v : T → ℝ) (hw : ∀ a, 0 ≤ w a) (hv : ∀ t, 0 ≤ v t)
    (hsw : ∑ a, w a = 1) (hsv : ∑ t, v t = 1) (f : A → T → ℂ) :
    ‖∑ a, ∑ t, ((w a * v t : ℝ) : ℂ) * f a t‖ ^ 2 ≤
      ∑ a, ∑ t, w a * v t * ‖f a t‖ ^ 2 := by
  simpa only [Fintype.sum_prod_type] using (weighted_mean_sq_le (fun x : A × T => w x.1 * v x.2)
    (fun x => mul_nonneg (hw x.1) <| hv x.2)
    (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hsv, mul_one]; exact hsw)
    fun x => f x.1 x.2)

lemma sum_six_permute {A B C D E F : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    (H : A → B → C → D → E → F → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, H a b c d e f) =
      ∑ b, ∑ d, ∑ a, ∑ c, ∑ e, ∑ f, H a b c d e f := by
  let e : (A × B × C × D × E × F) ≃ (B × D × A × C × E × F) :=
    { toFun := fun x => (x.2.1, x.2.2.2.1, x.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)
      invFun := fun x => (x.2.2.1, x.1, x.2.2.2.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hh : (∑ x : A × B × C × D × E × F,
      H x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) =
      ∑ x : B × D × A × C × E × F,
        H x.2.2.1 x.1 x.2.2.2.1 x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
    apply Fintype.sum_equiv e
    intro x
    rfl
  simpa only [Fintype.sum_prod_type] using hh

end
open Blueprint.Graph P4Probe
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {J ell m : ℕ}

section
variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (g : Fin P.count)

-- Slot counts for the two sides (generic ell).
def kFalse : ℕ :=
  if h : P.big g = true then
    if block ⟨g, h⟩ = false then ν.changed g |>.card else 0
  else 0

def kTrue : ℕ :=
  if h : P.big g = true then
    if block ⟨g, h⟩ = true then ν.changed g |>.card else 0
  else 0

lemma kFalse_le : kFalse ν block g ≤ m := by
  unfold kFalse
  split_ifs with h1 h2
  · exact ν.bound g |>.trans <| by omega
  · omega
  · omega

lemma kTrue_le : kTrue ν block g ≤ m := by
  unfold kTrue
  split_ifs with h1 h2
  · exact ν.bound g |>.trans <| by omega
  · omega
  · omega

variable (hs : g ∈ (P4Probe.analyticGroups P).small)
include hs

lemma kFalse_small :
    kFalse ν block g = 0 := by
  have hb : P.big g = false := by
    have hmem : g ∈ P.smallGroups := hs
    simpa [PrimeGroups.smallGroups] using hmem
  unfold kFalse
  simp [hb]

lemma kTrue_small :
    kTrue ν block g = 0 := by
  have hb : P.big g = false := by
    have hmem : g ∈ P.smallGroups := hs
    simpa [PrimeGroups.smallGroups] using hmem
  unfold kTrue
  simp [hb]

end

section
variable (hj : m ≤ J)

-- Nonempty changed for ProbeChoice witnesses (generic ell).
lemma choiceBase_changed_nonempty
    (c : P.BigGroup → Finset (Fin m)) (g : P.BigGroup)
    (hne : c g |>.Nonempty) :
    (choiceBase hj c : Pattern P J ell m).changed g.val |>.Nonempty := by
  rw [show (choiceBase hj c : Pattern P J ell m).changed g.val =
      (c g).image (Fin.castLE hj) by
    simp [choiceBase, liftChoice, g.property]]
  exact hne.image _

variable (block : P.BigGroup → Bool) (c : ProbeChoice P m block) (g : P.BigGroup)

lemma kFalse_pos (hg : block g = false) (hne : (c.val g).Nonempty) :
    0 < kFalse (choiceBase hj c.val : Pattern P J ell m) block g.val := by
  have hb := g.property
  have hne' : ((choiceBase hj c.val : Pattern P J ell m).changed g.val).Nonempty :=
    choiceBase_changed_nonempty hj c.val g hne
  have hkeq : kFalse (choiceBase hj c.val : Pattern P J ell m) block g.val =
      (((choiceBase hj c.val : Pattern P J ell m).changed g.val).card) := by
    unfold kFalse
    simp [hb, hg]
  rw [hkeq]
  exact Finset.card_pos.mpr hne'

lemma kTrue_pos (hg : block g = true) (hne : (c.val g).Nonempty) :
    0 < kTrue (choiceBase hj c.val : Pattern P J ell m) block g.val := by
  have hb := g.property
  have hne' : ((choiceBase hj c.val : Pattern P J ell m).changed g.val).Nonempty :=
    choiceBase_changed_nonempty hj c.val g hne
  have hkeq : kTrue (choiceBase hj c.val : Pattern P J ell m) block g.val =
      (((choiceBase hj c.val : Pattern P J ell m).changed g.val).card) := by
    unfold kTrue
    simp [hb, hg]
  rw [hkeq]
  exact Finset.card_pos.mpr hne'

lemma kFalse_bigSlots (hg : block g = false) (hne : c.val g |>.Nonempty) :
    Blueprint.Analytic.bigSlots (P4Probe.analyticGroups P)
      (kFalse (choiceBase hj c.val : Pattern P J ell m) block) m := by
  refine ⟨?_, fun g => ⟨kFalse_le _ _ g, kFalse_small _ _ g⟩⟩
  exact lt_of_lt_of_le (kFalse_pos hj block c g hg hne) <| by
    apply Finset.single_le_sum fun i _ => Nat.zero_le _
    exact Finset.mem_univ _

lemma kTrue_bigSlots (hg : block g = true) (hne : c.val g |>.Nonempty) :
    Blueprint.Analytic.bigSlots (P4Probe.analyticGroups P)
      (kTrue (choiceBase hj c.val : Pattern P J ell m) block) m := by
  refine ⟨?_, fun g => ⟨kTrue_le _ _ g, kTrue_small _ _ g⟩⟩
  exact lt_of_lt_of_le (kTrue_pos hj block c g hg hne) <| by
    apply Finset.single_le_sum fun i _ => Nat.zero_le _
    exact Finset.mem_univ _

end

section
variable (ν : Pattern P J ell m)

section
variable (block : P.BigGroup → Bool)

lemma sideCounts_false_eq :
    selectedCounts (patternAuxCoordinates ν block false) = kFalse ν block := by
  funext g
  unfold selectedCounts kFalse patternAuxCoordinates
  split_ifs <;> simp

lemma sideCounts_true_eq :
    selectedCounts (patternAuxCoordinates ν block true) = kTrue ν block := by
  funext g
  unfold selectedCounts kTrue patternAuxCoordinates
  split_ifs <;> simp

end

def sharedRows (g : P.BigGroup) : Finset <| Fin J :=
  Finset.univ \ ν.changed g.val

abbrev SharedRows := BigRowPartial <| sharedRows ν

variable (block : P.BigGroup → Bool)

abbrev SideRows (side : Bool) :=
  BigRowPartial <| patternAuxCoordinates ν block side

lemma mem_sideRows (side : Bool) (g : P.BigGroup) (i : Fin J) :
    i ∈ patternAuxCoordinates ν block side g ↔ block g = side ∧ i ∈ ν.changed g.val := by
  unfold patternAuxCoordinates
  by_cases hb : block g = side <;> simp [hb]

section
variable (s : SharedRows ν) (a : SideRows ν block false) (b : SideRows ν block true)

def rowJoin :
    P.BigLabels J := fun g i =>
  if hi : i ∈ ν.changed g.val then
    if hb : block g = false then a g ⟨i, mem_sideRows ν block false g i |>.mpr ⟨hb, hi⟩⟩
    else b g ⟨i, mem_sideRows ν block true g i |>.mpr ⟨by cases h : block g <;> simp_all, hi⟩⟩
  else s g ⟨i, by simp [sharedRows, hi]⟩

variable (g : P.BigGroup)

@[simp] lemma rowJoin_shared (i : {i // i ∈ sharedRows ν g}) :
    rowJoin ν block s a b g i.val = s g i := by
  simp [rowJoin, show i.val ∉ ν.changed g.val by simpa [sharedRows] using i.property]

@[simp] lemma rowJoin_false (i : {i // i ∈ patternAuxCoordinates ν block false g}) :
    rowJoin ν block s a b g i.val = a g i := by
  have hi := mem_sideRows ν block false g i.val |>.mp i.property
  simp [rowJoin, hi.1, hi.2]

@[simp] lemma rowJoin_true (i : {i // i ∈ patternAuxCoordinates ν block true g}) :
    rowJoin ν block s a b g i.val = b g i := by
  have hi := mem_sideRows ν block true g i.val |>.mp i.property
  simp [rowJoin, hi.1, hi.2]

end

def rowSplit :
    P.BigLabels J ≃ SharedRows ν × SideRows ν block false × SideRows ν block true where
  toFun u := (fun g i => u g i.val, (fun g i => u g i.val), fun g i => u g i.val)
  invFun z := rowJoin ν block z.1 z.2.1 z.2.2
  left_inv u := by
    funext g i
    dsimp only
    unfold rowJoin
    dsimp only
    split_ifs <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext g i
      exact rowJoin_shared ν block z.1 z.2.1 z.2.2 g i
    · apply Prod.ext
      · funext g i
        exact rowJoin_false ν block z.1 z.2.1 z.2.2 g i
      · funext g i
        exact rowJoin_true ν block z.1 z.2.1 z.2.2 g i

end

section
variable (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S)

def rowWeight : ℝ :=
  ∏ g, ∏ i, P.mu g.val (x g i)

def rowProduct : ℕ :=
  ∏ g, ∏ i, (x g i).val

end

section
variable (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin J))
include hV

lemma rowWeight_sum :
    ∑ x : BigRowPartial S, rowWeight S x = 1 := by
  unfold rowWeight
  trans ∏ g : P.BigGroup, ∑ x : {i // i ∈ S g} → P.Prime g.val,
    ∏ i, P.mu g.val (x i)
  · exact Fintype.prod_sum (fun (g : P.BigGroup)
      (x : {i // i ∈ S g} → P.Prime g.val) => ∏ i, P.mu g.val (x i)) |>.symm
  apply Finset.prod_eq_one
  intro g _
  trans ∏ _i : {i // i ∈ S g}, ∑ x : P.Prime g.val, P.mu g.val x
  · exact Fintype.prod_sum (fun (_i : {i // i ∈ S g}) (x : P.Prime g.val) =>
      P.mu g.val x) |>.symm
  · simp only [graph_mu_sum P g.val <| hV g.val, Finset.prod_const_one]

lemma rowWeight_pos (x : BigRowPartial S) : 0 < rowWeight S x := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact graph_mu_pos P g.val (hV g.val) _

end

lemma rowProduct_pos (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S) :
    0 < rowProduct S x := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact P.prime g.val _ (x g i).property |>.pos

lemma row_split_product {R : Type*} [CommMonoid R] (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (v : P.BigGroup → Fin J → R) :
    (∏ g, ∏ i, v g i) =
      (∏ g, ∏ i : {i // i ∈ sharedRows ν g}, v g i.val) *
      (∏ g, ∏ i : {i // i ∈ patternAuxCoordinates ν block false g}, v g i.val) *
      (∏ g, ∏ i : {i // i ∈ patternAuxCoordinates ν block true g}, v g i.val) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  simp only [Finset.prod_coe_sort]
  unfold sharedRows patternAuxCoordinates
  cases hb : block g <;> simp only [ite_true, Bool.false_eq_true,
    Bool.true_eq_false, ite_false, Finset.prod_empty, mul_one]
  all_goals
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset <| Finset.subset_univ _]

section
variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (side : Bool)

def sideCounts :=
  selectedCounts <| patternAuxCoordinates ν block side

abbrev SideTuple :=
  Blueprint.Analytic.Tuple (analyticGroups P) <| sideCounts ν block side

end

instance analyticTupleFintype (P : PrimeGroups) (k : P.Group → ℕ) :
    Fintype <| Blueprint.Analytic.Tuple (analyticGroups P) k :=
  inferInstanceAs (Fintype (∀ g : P.Group, Fin (k g) → P.Prime g))

section
variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

def prefixSplit :
    P.BigLabels J ≃ SharedRows ν × SideTuple ν block false × SideTuple ν block true :=
  rowSplit ν block |>.trans <| Equiv.prodCongr (Equiv.refl _)
    <| Equiv.prodCongr (rowPartialTupleEquiv _) <| rowPartialTupleEquiv _

def labelSplit :
    P.BigLabels (J + ell) ≃
      (SharedRows ν × SideTuple ν block false × SideTuple ν block true) × P.BigLabels ell :=
  splitBigLabels P J ell |>.trans <| Equiv.prodCongr (prefixSplit ν block) <| Equiv.refl _

def labelJoin
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : P.BigLabels <| J + ell :=
  labelSplit ν block |>.symm ((s, a, b), t)

lemma idealMass_rowSplit (u : P.BigLabels J) :
    P.idealMass u = rowWeight (sharedRows ν) ((rowSplit ν block u).1) *
      rowWeight (patternAuxCoordinates ν block false) ((rowSplit ν block u).2.1) *
      rowWeight (patternAuxCoordinates ν block true) ((rowSplit ν block u).2.2) :=
  row_split_product ν block fun g i => P.mu g.val <| u g i

lemma idealMass_prefixSplit (u : P.BigLabels J) :
    P.idealMass u = rowWeight (sharedRows ν) ((prefixSplit ν block u).1) *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
        ((prefixSplit ν block u).2.1) *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
        ((prefixSplit ν block u).2.2) := by
  rw [idealMass_rowSplit ν block u]
  change _ = rowWeight (sharedRows ν) ((rowSplit ν block u).1) *
    Blueprint.Analytic.tupleWeight (analyticGroups P) _
      (rowPartialTuple _ ((rowSplit ν block u).2.1)) *
    Blueprint.Analytic.tupleWeight (analyticGroups P) _
      (rowPartialTuple _ ((rowSplit ν block u).2.2))
  rw [rowPartialTuple_weight, rowPartialTuple_weight]
  rfl

variable (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
  (t : P.BigLabels ell)

lemma idealMass_labelJoin :
    P.idealMass (labelJoin ν block s a b t) = rowWeight (sharedRows ν) s *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b * P.idealMass t := by
  rw [idealMass_split, idealMass_prefixSplit ν block]
  have he := (labelSplit ν block).apply_symm_apply ((s, a, b), t)
  have hp : (prefixSplit ν block) ((splitBigLabels P J ell
      (labelJoin ν block s a b t)).1) = (s, a, b) := congrArg Prod.fst he
  have ht : (splitBigLabels P J ell <| labelJoin ν block s a b t).2 = t :=
    congrArg Prod.snd he
  rw [hp, ht]

@[simp] lemma labelSplit_join : labelSplit ν block (labelJoin ν block s a b t) = ((s, a, b), t) :=
  labelSplit ν block |>.apply_symm_apply _

@[simp] lemma selectedLabelTuple_join_false : selectedLabelTuple ν block false (labelJoin ν block s a b t) = a :=
  congrArg (·.1.2.1) <| labelSplit_join ν block s a b t

@[simp] lemma selectedLabelTuple_join_true : selectedLabelTuple ν block true (labelJoin ν block s a b t) = b :=
  congrArg (·.1.2.2) <| labelSplit_join ν block s a b t

end

section
variable (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin J))
include hV

lemma sideWeight_sum :
    (∑ a : Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S),
      Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S) a) = 1 := by
  rw [← show (∑ x : BigRowPartial S, rowWeight S x) =
      ∑ a : Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S),
        Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S) a by
    apply Fintype.sum_equiv <| rowPartialTupleEquiv S
    intro x
    exact rowPartialTuple_weight S x |>.symm, rowWeight_sum hV S]

lemma sideWeight_pos
    (a : Blueprint.Analytic.Tuple (analyticGroups P) <| selectedCounts S) :
    0 < Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S) a := by
  rw [← rowPartialTupleEquiv S |>.apply_symm_apply a]
  change 0 < Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S)
    (rowPartialTuple S <| rowPartialTupleEquiv S |>.symm a)
  rw [rowPartialTuple_weight]
  exact rowWeight_pos hV S _

end

lemma sideProduct_pos (S : P.BigGroup → Finset (Fin J))
    (a : Blueprint.Analytic.Tuple (analyticGroups P) <| selectedCounts S) :
    0 < Blueprint.Analytic.product (analyticGroups P) (selectedCounts S) a := by
  rw [← rowPartialTupleEquiv S |>.apply_symm_apply a]
  change 0 < Blueprint.Analytic.product (analyticGroups P) (selectedCounts S)
    (rowPartialTuple S <| rowPartialTupleEquiv S |>.symm a)
  rw [rowPartialTuple_product]
  exact rowProduct_pos S _

lemma prod_sharedRows {R : Type*} [CommMonoid R] (ν : Pattern P J ell m)
    (g : P.BigGroup) (v : Fin J → R) :
    (∏ i : {i // i ∈ sharedRows ν g}, v i.val) =
      ∏ i : Fin J, if i ∈ ν.changed g.val then 1 else v i := by
  rw [Finset.prod_coe_sort]
  rw [show sharedRows ν g = Finset.univ.filter (fun i => i ∉ ν.changed g.val) by
    ext i
    simp [sharedRows], Finset.prod_filter]
  apply Finset.prod_congr rfl
  simp

section
variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

section
variable (a : P.BigLabels <| J + ell)

lemma sharedPrefixProduct_rows :
    sharedPrefixProduct ν a = rowProduct (sharedRows ν) ((labelSplit ν block a).1.1) := by
  unfold sharedPrefixProduct rowProduct
  apply Finset.prod_congr rfl
  intro g _
  exact (prod_sharedRows ν g (fun i => (a g (ν.slot i)).val)).symm

lemma sharedLabelMass_rows :
    sharedLabelMass ν a = rowWeight (sharedRows ν) ((labelSplit ν block a).1.1) := by
  unfold sharedLabelMass rowWeight
  apply Finset.prod_congr rfl
  intro g _
  rw [Fin.prod_univ_add]
  rw [show (∏ i : Fin ell, if ν.shared g.val <| Fin.natAdd J i
      then P.mu g.val <| a g <| Fin.natAdd J i else 1) = 1 by
    apply Finset.prod_eq_one
    intro i _
    rw [ite_eq_right <| not_shared_natAdd ν g.val i], mul_one]
  change _ = ∏ i : {i // i ∈ sharedRows ν g}, P.mu g.val (a g <| ν.slot i.val)
  rw [prod_sharedRows ν g fun i => P.mu g.val <| a g <| ν.slot i]
  apply Finset.prod_congr rfl
  intro i _
  rw [shared_castAdd_iff]
  by_cases hi : i ∈ ν.changed g.val <;> simp [hi]; rfl

end

lemma matchesBig_rows (a b : P.BigLabels <| J + ell) :
    ν.matchesBig a b ↔ (labelSplit ν block a).1.1 = (labelSplit ν block b).1.1 := by
  constructor
  · intro hab
    funext g i
    exact hab g (ν.slot i.val) ⟨i.val, rfl, by simpa [sharedRows] using i.property⟩
  · intro hab g i hi
    obtain ⟨j, rfl, hj⟩ := hi
    exact congrFun (congrFun hab g) ⟨j, by simp [sharedRows, hj]⟩

@[simp] lemma matchesBig_join
    (s s' : SharedRows ν) (a a' : SideTuple ν block false)
    (b b' : SideTuple ν block true) (t t' : P.BigLabels ell) :
    ν.matchesBig (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') ↔ s = s' := by
  rw [matchesBig_rows ν block]
  simp only [labelSplit_join]

lemma freshMass_join
    (hV : ∀ g, 0 < P.V g) (s : SharedRows ν) (a : SideTuple ν block false)
    (b : SideTuple ν block true) (t : P.BigLabels ell) :
    ν.freshMass (labelJoin ν block s a b t) =
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b * P.idealMass t := by
  rw [freshMass_eq_div_shared ν hV fun _ _ _ => rfl, idealMass_labelJoin,
    sharedLabelMass_rows ν block, labelSplit_join]
  field_simp [rowWeight_pos hV (sharedRows ν) s |>.ne']

variable (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
  (t : P.BigLabels ell)

lemma selectedEndpoint_join_false : selectedEndpoint ν block false (labelJoin ν block s a b t) =
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a := by
  rw [← selectedLabelTuple_product, selectedLabelTuple_join_false]
  rfl

lemma selectedEndpoint_join_true : selectedEndpoint ν block true (labelJoin ν block s a b t) =
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b := by
  rw [← selectedLabelTuple_product, selectedLabelTuple_join_true]
  rfl

lemma sharedPrefixProduct_join_rows : sharedPrefixProduct ν (labelJoin ν block s a b t) =
      rowProduct (sharedRows ν) s := by
  rw [sharedPrefixProduct_rows ν block, labelSplit_join]

lemma prefixProduct_labelJoin :
    prefixProduct ((splitBigLabels P J ell (labelJoin ν block s a b t)).1) =
      rowProduct (sharedRows ν) s *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b := by
  rw [prefixProduct_split ν block, sharedPrefixProduct_join_rows,
    selectedEndpoint_join_false, selectedEndpoint_join_true]

lemma splitBigLabels_labelJoin : splitBigLabels P J ell (labelJoin ν block s a b t) =
      (prefixSplit ν block |>.symm (s, a, b), t) := by
  exact splitBigLabels P J ell |>.apply_symm_apply _

end

lemma multiplier_factor (C D E : ℕ) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E)
    (θ ζ : ℝ) :
    imaginaryPower (C * D * E) ζ * phase (θ * (C * D * E)) =
      Blueprint.Analytic.mellin C ζ *
        (Blueprint.Analytic.mellin ((D : ℝ) * E) ζ *
          Blueprint.Analytic.e (θ * C * D * E)) := by
  rw [Nat.mul_assoc, imaginaryPower_mul C (D * E) hC <| Nat.mul_pos hD hE]
  simp only [imaginaryPower_eq_mellin, Nat.cast_mul, phase_mul_shift, mul_assoc]

lemma sum_labels {R : Type*} [AddCommMonoid R] (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (H : P.BigLabels (J + ell) → R) :
    (∑ a, H a) = ∑ s : SharedRows ν, ∑ x : SideTuple ν block false,
      ∑ y : SideTuple ν block true, ∑ t : P.BigLabels ell, H (labelJoin ν block s x y t) := by
  calc
    _ = ∑ z, H (labelSplit ν block |>.symm z) := by
      apply Fintype.sum_equiv <| labelSplit ν block
      intro a
      simp only [Equiv.symm_apply_apply]
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

section
variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

def conditionalF
    (f : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν) (y : SideTuple ν block true) : ℂ :=
  ∑ x : SideTuple ν block false, ∑ t : P.BigLabels ell,
    ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
      P.idealMass t : ℝ) : ℂ) * f (labelJoin ν block s x y t)

def conditionalG
    (g : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν) (x : SideTuple ν block false) : ℂ :=
  ∑ y : SideTuple ν block true, ∑ t : P.BigLabels ell,
    ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
      P.idealMass t : ℝ) : ℂ) * g (labelJoin ν block s x y t)

variable (hV : ∀ g, 0 < P.V g)
include hV

lemma conditionalF_energy_le (f : P.BigLabels (J + ell) → ℂ) :
    (∑ s, rowWeight (sharedRows ν) s *
      ∑ y, Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
        ‖conditionalF ν block f s y‖ ^ 2) ≤ ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) <| sideCounts ν block false
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) <| sideCounts ν block true
  have hmean (s : SharedRows ν) (y : SideTuple ν block true) :=
    mean_product_sq_le wx (P.idealMass (M := ell))
      (fun x => sideWeight_pos hV _ x |>.le) (fun t => idealMass_pos P ell hV t |>.le)
      (sideWeight_sum hV _) (idealMass_sum P ell hV) fun x t => f <| labelJoin ν block s x y t
  calc
    _ ≤ ∑ s, rowWeight (sharedRows ν) s * ∑ y, wy y *
        (∑ x, ∑ t : P.BigLabels ell, wx x * P.idealMass t * ‖f <| labelJoin ν block s x y t‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (rowWeight_pos hV _ s).le
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hmean s y) (sideWeight_pos hV _ y).le
    _ = _ := by
      rw [sum_labels ν block]
      simp only [idealMass_labelJoin]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro t _
      ring

lemma conditionalG_energy_le (g : P.BigLabels (J + ell) → ℂ) :
    (∑ s, rowWeight (sharedRows ν) s *
      ∑ x, Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
        ‖conditionalG ν block g s x‖ ^ 2) ≤ ∑ a, P.idealMass a * ‖g a‖ ^ 2 := by
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) <| sideCounts ν block false
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) <| sideCounts ν block true
  have hmean (s : SharedRows ν) (x : SideTuple ν block false) :=
    mean_product_sq_le wy (P.idealMass (M := ell))
      (fun y => sideWeight_pos hV _ y |>.le) (fun t => idealMass_pos P ell hV t |>.le)
      (sideWeight_sum hV _) (idealMass_sum P ell hV) fun y t => g <| labelJoin ν block s x y t
  calc
    _ ≤ ∑ s, rowWeight (sharedRows ν) s * ∑ x, wx x *
        (∑ y, ∑ t : P.BigLabels ell, wy y * P.idealMass t * ‖g <| labelJoin ν block s x y t‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (rowWeight_pos hV _ s).le
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hmean s x) (sideWeight_pos hV _ x).le
    _ = _ := by
      rw [sum_labels ν block]
      simp only [idealMass_labelJoin]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro t _
      ring

end

lemma bigAverage_congr_outside (M : ℕ) (S : P.BigGroup → Finset (Fin M))
    (f : P.BigLabels M → ℂ) (a b : P.BigLabels M)
    (hab : ∀ g i, i ∉ S g → a g i = b g i) :
    bigCoordinateAverage P M S f a = bigCoordinateAverage P M S f b := by
  unfold bigCoordinateAverage
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  funext g i
  by_cases hi : i ∈ S g
  · simp [hi]
  · simp [hi, hab g i hi]

variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

section
variable (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
  (t : P.BigLabels ell) (g : P.BigGroup)

@[simp] lemma labelJoin_slot (i : Fin J) :
    labelJoin ν block s a b t g (ν.slot i) =
      rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g i := by
  change Fin.addCases (motive := fun _ => P.Prime g.val) (rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g)
    (t g) (Fin.castAdd ell i) = _
  simp

@[simp] lemma labelJoin_tail (i : Fin ell) :
    labelJoin ν block s a b t g (Fin.natAdd J i) = t g i := by
  change Fin.addCases (motive := fun _ => P.Prime g.val) (rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g)
    (t g) (Fin.natAdd J i) = _
  simp

end

variable (f : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν)

lemma bigAverage_join_false
    (a a' : SideTuple ν block false) (b : SideTuple ν block true) (t : P.BigLabels ell) :
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block false) f
      (labelJoin ν block s a b t) =
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block false) f
      (labelJoin ν block s a' b t) := by
  apply bigAverage_congr_outside
  intro g i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro hnot
    have hs : Fin.castAdd ell j = ν.slot j := rfl
    rw [hs] at hnot ⊢
    rw [labelJoin_slot, labelJoin_slot]
    by_cases hi : j ∈ ν.changed g.val
    · by_cases hb : block g = false
      · have hmem : ν.slot j ∈ patternSideCoordinates ν block false g := by
          simp only [patternSideCoordinates, hb, ite_true]
          exact Finset.mem_image.mpr ⟨j, hi, rfl⟩
        exact False.elim <| hnot hmem
      · simp [rowJoin, hi, hb]
    · simp only [rowJoin, hi, dite_false]
  simp

lemma bigAverage_join_true
    (a : SideTuple ν block false) (b b' : SideTuple ν block true) (t : P.BigLabels ell) :
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block true) f
      (labelJoin ν block s a b t) =
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block true) f
      (labelJoin ν block s a b' t) := by
  apply bigAverage_congr_outside
  intro g i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro hnot
    have hs : Fin.castAdd ell j = ν.slot j := rfl
    rw [hs] at hnot ⊢
    rw [labelJoin_slot, labelJoin_slot]
    by_cases hi : j ∈ ν.changed g.val
    · by_cases hb : block g = false
      · simp only [rowJoin, hi, hb, dite_true]
      · have hmem : ν.slot j ∈ patternSideCoordinates ν block true g := by
          simp only [patternSideCoordinates, show block g = true by cases h : block g <;> simp_all, ite_true]
          exact Finset.mem_image.mpr ⟨j, hi, rfl⟩
        exact False.elim <| hnot hmem
    · simp only [rowJoin, hi, dite_false]
  simp

end Erdos821.P4Bridge
