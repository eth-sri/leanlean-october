module

public import Erdos821.S2.GhostTasks
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.Interval

@[expose] public section

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

universe u v

private def PiProdTsumProp (ι : Type u) [Fintype ι] : Prop :=
  ∀ (β : ι → Type v) (f : (i : ι) → β i → ℝ), (∀ i x, 0 ≤ f i x) → (∀ i, Summable (f i)) →
    Summable (fun x : (i : ι) → β i => ∏ i, f i (x i)) ∧ (∑' x : (i : ι) → β i, ∏ i, f i (x i)) = ∏ i, ∑' x, f i x

set_option maxHeartbeats 1000000 in
private theorem piProdTsum {ι : Type u} [Fintype ι] (β : ι → Type v) (f : (i : ι) → β i → ℝ)
    (h0 : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) :
    Summable (fun x : (i : ι) → β i => ∏ i, f i (x i)) ∧
      (∑' x : (i : ι) → β i, ∏ i, f i (x i)) = ∏ i, ∑' x, f i x := by
  refine Fintype.induction_empty_option (P := PiProdTsumProp) ?_ ?_ ?_ ι β f h0 hs
  · intro α γ _ e h β f h0 hs
    let : Fintype α := Fintype.ofEquiv γ e.symm
    have hα := h (fun a => β (e a)) (fun a x => f (e a) x) (fun a x => h0 (e a) x) (fun a => hs (e a))
    let E : ((b : γ) → β b) ≃ ((a : α) → β (e a)) := Equiv.piCongrLeft' β e.symm
    have ht (x : (b : γ) → β b) : (∏ a : α, f (e a) (E x a)) = ∏ b : γ, f b (x b) :=
      Fintype.prod_equiv e _ _ fun a => by simp [E, Equiv.piCongrLeft']
    refine ⟨((E.summable_iff).2 hα.1).congr ht, ?_⟩
    rw [← tsum_congr ht, E.tsum_eq (fun y : (a : α) → β (e a) => ∏ a : α, f (e a) (y a)), hα.2]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  · intro β f _ _
    exact ⟨summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _)), by simp [tsum_fintype]⟩
  · intro α _ ih β f h0 hs
    have hr := ih (fun a => β (some a)) (fun a x => f (some a) x) (fun a x => h0 (some a) x) (fun a => hs (some a))
    let rest : ((a : α) → β (some a)) → ℝ := fun y => ∏ a, f (some a) (y a)
    let E : ((o : Option α) → β o) ≃ β none × ((a : α) → β (some a)) := Equiv.piOptionEquivProd
    have hprod : Summable (fun p : β none × ((a : α) → β (some a)) => f none p.1 * rest p.2) :=
      (summable_prod_of_nonneg fun p : β none × ((a : α) → β (some a)) =>
        mul_nonneg (h0 none p.1) (Finset.prod_nonneg fun a _ => h0 (some a) (p.2 a))).2
        ⟨fun x => hr.1.mul_left (f none x),
          ((hs none).mul_right (∑' y, rest y)).congr fun x => (hr.1.tsum_mul_left (f none x)).symm⟩
    have ht (x : (o : Option α) → β o) : f none (x none) * rest (fun a => x (some a)) = ∏ o : Option α, f o (x o) := by
      simp [rest]
    refine ⟨((E.summable_iff).2 hprod).congr ht, ?_⟩
    rw [← tsum_congr ht]
    change (∑' b, f none (E b).1 * rest (E b).2) = _
    rw [E.tsum_eq (fun p : β none × ((a : α) → β (some a)) => f none p.1 * rest p.2),
      hprod.tsum_prod, tsum_congr fun x => hr.1.tsum_mul_left (f none x),
      (hs none).tsum_mul_right, hr.2, Fintype.prod_option]

private theorem birthSeries_bound {α : Type*} [Fintype α] (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hμsum : (∑ a, μ a) ≤ 2) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun c : Σ b : ℕ, Fin b → α => x ^ c.1 / (c.1.factorial : ℝ) * ∏ i, μ (c.2 i)) ∧
      (∑' c : Σ b : ℕ, Fin b → α, x ^ c.1 / (c.1.factorial : ℝ) * ∏ i, μ (c.2 i)) ≤ Real.exp (2 * x) := by
  let f : (Σ b : ℕ, Fin b → α) → ℝ := fun c => x ^ c.1 / (c.1.factorial : ℝ) * ∏ i, μ (c.2 i)
  have hf0 (c) : 0 ≤ f c := mul_nonneg (div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ => hμ _)
  have hfib (b : ℕ) : Summable (fun p : Fin b → α => f ⟨b, p⟩) := summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  have hsum (b : ℕ) : (∑' p : Fin b → α, f ⟨b, p⟩) = (x * ∑ a, μ a) ^ b / (b.factorial : ℝ) := by
    rw [tsum_fintype]; dsimp only [f]; rw [← Finset.mul_sum, ← Fintype.sum_pow]; ring
  have hS : Summable f := (summable_sigma_of_nonneg hf0).2 ⟨hfib, by simpa only [hsum] using Real.summable_pow_div_factorial _⟩
  refine ⟨hS, ?_⟩
  rw [hS.tsum_sigma' hfib, tsum_congr hsum, show (∑' b : ℕ, (x * ∑ a, μ a) ^ b / (b.factorial : ℝ)) = Real.exp (x * ∑ a, μ a) by
    rw [Real.exp_eq_exp_ℝ]; exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _).symm]
  exact Real.exp_le_exp.mpr (by nlinarith)

private theorem deletionFactor_bound {α : Type*} [Fintype α] [DecidableEq α] (Z : Finset α) (N : ℕ) (hZN : Z.card ≤ N)
    (a b v : ℝ) (hv : 0 < v) (hx0 : 0 ≤ a + b / v) (hx1 : a + b / v ≤ 1) :
    (∑' A : {A : Finset α // A ⊆ Z}, a ^ (Z.card - A.1.card) * b ^ A.1.card * v ^ (N - A.1.card)) ≤ v ^ N := by
  rw [tsum_fintype]
  have hpow_sum : (∑ A : {A : Finset α // A ⊆ Z}, (b / v) ^ A.1.card * a ^ (Z.card - A.1.card)) = (a + b / v) ^ Z.card := by
    let e : {A : Finset α // A ⊆ Z} ≃ {A : Finset α // A ∈ Z.powerset} := Equiv.subtypeEquivRight fun _ => Finset.mem_powerset.symm
    rw [Fintype.sum_equiv e (fun A => (b / v) ^ A.1.card * a ^ (Z.card - A.1.card))
      (fun A => (b / v) ^ A.1.card * a ^ (Z.card - A.1.card)) fun _ => rfl,
      Finset.sum_coe_sort Z.powerset (fun A => (b / v) ^ A.card * a ^ (Z.card - A.card)), add_comm]
    exact Finset.sum_pow_mul_eq_add_pow (b / v) a Z
  calc (∑ A : {A : Finset α // A ⊆ Z}, a ^ (Z.card - A.1.card) * b ^ A.1.card * v ^ (N - A.1.card))
      = v ^ N * ∑ A : {A : Finset α // A ⊆ Z}, (b / v) ^ A.1.card * a ^ (Z.card - A.1.card) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
          rw [pow_sub₀ v hv.ne' ((Finset.card_le_card A.2).trans hZN)]; ring_nf
    _ = v ^ N * (a + b / v) ^ Z.card := by rw [hpow_sum]
    _ ≤ v ^ N * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) (pow_nonneg hv.le _)
    _ = v ^ N := mul_one _

private abbrev GroupTrans {P : PrimeGroups} {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup) :=
  {A : Finset (Fin (s.2.2 g).card) // A ⊆ zeroMemoryIndices (s.2.2 g)} × Σ b : ℕ, Fin b → P.Prime g.val

private abbrev groupFactor {P : PrimeGroups} {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (α δ X v : ℝ) (μ : P.Prime g.val → ℝ) (c : GroupTrans s g) : ℝ :=
  (α ^ ((zeroMemoryIndices (s.2.2 g)).card - c.1.1.card) * δ ^ c.1.1.card * v ^ ((s.2.2 g).card - c.1.1.card)) *
    (X ^ c.2.1 / (c.2.1.factorial : ℝ) * ∏ j : Fin c.2.1, μ (c.2.2 j))

private lemma groupFactor_bound {P : PrimeGroups} {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (α δ X v E : ℝ) (μ : P.Prime g.val → ℝ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hX : 0 ≤ X) (hv : 0 < v)
    (hμ : ∀ p, 0 ≤ μ p) (hμsum : (∑ p, μ p) ≤ 2) (hdamp : α + δ / v ≤ 1) (hE : Real.exp (2 * X) ≤ E) :
    (∀ c, 0 ≤ groupFactor s g α δ X v μ c) ∧
    Summable (groupFactor s g α δ X v μ) ∧
    (∑' c, groupFactor s g α δ X v μ c) ≤ v ^ (s.2.2 g).card * E := by
  let D : {A : Finset (Fin (s.2.2 g).card) // A ⊆ zeroMemoryIndices (s.2.2 g)} → ℝ := fun A =>
    α ^ ((zeroMemoryIndices (s.2.2 g)).card - A.1.card) * δ ^ A.1.card * v ^ ((s.2.2 g).card - A.1.card)
  let B : (Σ b : ℕ, Fin b → P.Prime g.val) → ℝ := fun b =>
    X ^ b.1 / (b.1.factorial : ℝ) * ∏ j : Fin b.1, μ (b.2 j)
  have hD0 (A) : 0 ≤ D A := mul_nonneg (mul_nonneg (pow_nonneg hα _) (pow_nonneg hδ _)) (pow_nonneg hv.le _)
  have hB0 (b) : 0 ≤ B b := mul_nonneg (div_nonneg (pow_nonneg hX _) (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ => hμ _)
  have hbirth := birthSeries_bound μ hμ hμsum X hX
  have hsum : Summable (fun c : GroupTrans s g => D c.1 * B c.2) :=
    (summable_prod_of_nonneg fun c => mul_nonneg (hD0 c.1) (hB0 c.2)).2
      ⟨fun A => hbirth.1.mul_left (D A), summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))⟩
  have hZle : (zeroMemoryIndices (s.2.2 g)).card ≤ (s.2.2 g).card := by
    simpa using Finset.card_le_card (Finset.subset_univ (zeroMemoryIndices (s.2.2 g)))
  have hdel := deletionFactor_bound (zeroMemoryIndices (s.2.2 g)) (s.2.2 g).card hZle α δ v hv
    (add_nonneg hα (div_nonneg hδ hv.le)) hdamp
  refine ⟨fun c => mul_nonneg (hD0 c.1) (hB0 c.2), hsum, ?_⟩
  have hDsum : Summable D := summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  have hprod : (∑' c : GroupTrans s g, D c.1 * B c.2) = (∑' A, D A) * ∑' b, B b := by
    rw [hsum.tsum_prod, tsum_congr fun A => hbirth.1.tsum_mul_left (D A), hDsum.tsum_mul_right]
  exact hprod.le.trans (mul_le_mul hdel (hbirth.2.trans hE) (tsum_nonneg hB0) (pow_nonneg hv.le _))

private lemma ghostRows_core (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F)
    (hV : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup, (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)) (rev : Bool) :
    let w : P.MemoryState (J + F.ell) → ℝ := fun t => if rev then ghostReversalFactor d s t else 1
    Summable (fun t => w t * (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t)) ∧
      (∑' t, w t * (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t)) ≤
        (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card * P.memoryWeight r.v s := by
  intro w
  have hq0 : 0 < visitQ F.q n i := by unfold visitQ; split_ifs; exact Real.sqrt_pos.2 F.q_pos; exact F.q_pos
  have hq1 : visitQ F.q n i < 1 := by
    unfold visitQ; split_ifs
    · by_contra h; have := Real.sq_sqrt F.q_pos.le; nlinarith [F.q_lt, le_of_not_gt h]
    · exact F.q_lt
  have heta0 : 0 < eta F n i := by unfold eta; linarith
  have heta1 : eta F n i ≤ 1 := by unfold eta; linarith
  have hd0 : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hd2 : d ≤ 2 := by rcases hd with rfl | rfl <;> norm_num
  have hrv : 0 < r.v := by linarith [r.v_gt]
  have hdamp0 : visitQ F.q n i / r.rho ^ (2 : ℕ) + 2 * max 1 F.vMax * eta F n i / (r.rho * r.v) < 1 := by
    unfold eta visitQ; split_ifs
    · exact r.damping (Real.sqrt F.q) (Or.inr rfl)
    · exact r.damping F.q (Or.inl rfl)
  have hμ0 (g : P.BigGroup) (p : P.Prime g.val) : 0 ≤ tiltedMu F P n g.val p :=
    (inv_pos.mpr (mul_pos (mul_pos (hV g.val).1 (Nat.cast_pos.mpr (P.prime g.val p.val p.property).pos)) (hbase g p))).le
  let E : ℝ := Real.exp (4 * max 1 F.vMax * r.v / r.rho)
  let α : ℝ := visitQ F.q n i / r.rho ^ (2 : ℕ)
  let δ : P.BigGroup → ℝ := fun g => if rev then eta F n i / r.rho * (d * P.V g.val) else eta F n i / r.rho
  let X : P.BigGroup → ℝ := fun g => if rev then eta F n i * r.v / r.rho else d * eta F n i * P.V g.val * r.v / r.rho
  let Fg (g : P.BigGroup) := groupFactor s g α (δ g) (X g) r.v (tiltedMu F P n g.val)
  have hFg (g : P.BigGroup) : (∀ c, 0 ≤ Fg g c) ∧ Summable (Fg g) ∧ (∑' c, Fg g c) ≤ r.v ^ (s.2.2 g).card * E := by
    have hVpos : 0 < P.V g.val := (hV g.val).1
    have hVmax : P.V g.val ≤ max 1 F.vMax := (hV g.val).2.trans (le_max_right 1 F.vMax)
    have hK1 : (1 : ℝ) ≤ max 1 F.vMax := le_max_left 1 F.vMax
    have hDV : d * P.V g.val ≤ 2 * max 1 F.vMax := by nlinarith
    have hrho0 : 0 < r.rho := r.rho_pos
    apply groupFactor_bound s g α (δ g) (X g) r.v E _ (by positivity)
      (by dsimp [δ]; split_ifs <;> positivity)
      (by dsimp [X]; split_ifs <;> positivity) hrv (hμ0 g) (hmu g)
    · dsimp [α, δ]
      have hscale : (if rev then d * P.V g.val else 1) ≤ 2 * max 1 F.vMax := by split_ifs <;> linarith
      have hrate : (if rev then eta F n i / r.rho * (d * P.V g.val) else eta F n i / r.rho) / r.v =
          (if rev then d * P.V g.val else 1) * (eta F n i / (r.rho * r.v)) := by split_ifs <;> field_simp
      rw [hrate]
      have : (if rev then d * P.V g.val else 1) * (eta F n i / (r.rho * r.v)) ≤
          (2 * max 1 F.vMax) * (eta F n i / (r.rho * r.v)) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      nlinarith [show (2 * max 1 F.vMax) * (eta F n i / (r.rho * r.v)) = 2 * max 1 F.vMax * eta F n i / (r.rho * r.v) by ring]
    · apply Real.exp_le_exp.mpr
      have hXle : X g ≤ 2 * max 1 F.vMax * r.v / r.rho := by
        dsimp [X]; split_ifs <;> apply div_le_div_of_nonneg_right _ hrho0.le
        · nlinarith
        · have : d * eta F n i * P.V g.val ≤ 2 * max 1 F.vMax := by
            have : d * eta F n i ≤ d := by nlinarith
            nlinarith
          nlinarith
      linarith [show 4 * max 1 F.vMax * r.v / r.rho = 2 * (2 * max 1 F.vMax * r.v / r.rho) by ring]
  have hPi := piProdTsum (fun g : P.BigGroup => GroupTrans s g) Fg (fun g => (hFg g).1) (fun g => (hFg g).2.1)
  have hGbound : (∑' c : (g : P.BigGroup) → GroupTrans s g, ∏ g, Fg g (c g)) ≤ E ^ P.bigGroups.card * P.memoryWeight r.v s := by
    rw [hPi.2]
    have hcard : Fintype.card P.BigGroup = P.bigGroups.card := by
      have e : P.BigGroup ≃ (↑P.bigGroups : Type) :=
        Equiv.subtypeEquivRight fun g : P.Group => by simp [PrimeGroups.bigGroups]
      rw [Fintype.card_congr e, Fintype.card_coe]
    calc (∏ g : P.BigGroup, ∑' c, Fg g c) ≤ ∏ g : P.BigGroup, (r.v ^ (s.2.2 g).card * E) :=
          Finset.prod_le_prod₀ (fun g _ => tsum_nonneg (hFg g).1) (fun g _ => (hFg g).2.2)
      _ = E ^ P.bigGroups.card * P.memoryWeight r.v s := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, hcard]
          simp [PrimeGroups.memoryWeight, PrimeGroups.memorySize, mul_comm]
  have hrow0 (t : P.MemoryState (J + F.ell)) :
      0 ≤ w t * (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) := by
    have hw : 0 ≤ w t := by
      dsimp [w]; split_ifs
      · exact Finset.prod_nonneg fun g _ => zpow_nonneg (mul_pos hd0 (hV g.val).1).le _
      · norm_num
    refine mul_nonneg hw (mul_nonneg ?_ (pow_nonneg hrv.le _))
    unfold absoluteScaledMemoryGhostKernel; split_ifs
    · exact Finset.sum_nonneg fun c _ => by split_ifs; exact mul_nonneg (abs_nonneg _) (pow_nonneg hd0.le _); exact le_rfl
    · exact le_rfl
  let SuppAt (t : P.MemoryState (J + F.ell)) := {c : GhostChoice s t // ghostChoiceValid c ∧ s.1 = t.1 ∧ s.2.1 = t.2.1}
  let toTrans {t : P.MemoryState (J + F.ell)} (c : SuppAt t) : (g : P.BigGroup) → GroupTrans s g :=
    fun g => (⟨c.1.1 g, (c.2.1 g).1⟩, ⟨(c.1.2.1 g).val, c.1.2.2 g⟩)
  have htarget {t : P.MemoryState (J + F.ell)} (c : SuppAt t) :
      (s.1, s.2.1, fun g : P.BigGroup => deleteMemoryIndices (s.2.2 g) (toTrans c g).1.1 + zeroBirthBatch (toTrans c g).2.2) = t :=
    Prod.ext c.2.2.1 (Prod.ext c.2.2.2 (funext fun g => (c.2.1 g).2))
  have hterm {t : P.MemoryState (J + F.ell)} (c : SuppAt t) :
      w t * (|ghostChoiceWeight F n r.rho i c.1| * d ^ ghostBirthCount c.1 * P.memoryWeight r.v t) =
        ∏ g : P.BigGroup, Fg g (toTrans c g) := by
    have hcards (g : P.BigGroup) : (t.2.2 g).card = (s.2.2 g).card - (c.1.1 g).card + (c.1.2.1 g).val := by
      have hd_c : (deleteMemoryIndices (s.2.2 g) (c.1.1 g)).card = (s.2.2 g).card - (c.1.1 g).card := by
        unfold deleteMemoryIndices
        rw [Multiset.coe_card, List.length_map, Finset.length_toList, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp
      exact (congrArg Multiset.card (c.2.1 g).2).symm.trans (by simp [Multiset.card_add, hd_c, zeroBirthBatch])
    dsimp only [ghostChoiceWeight]
    rw [Finset.abs_prod,
      show d ^ ghostBirthCount c.1 = ∏ g : P.BigGroup, d ^ (c.1.2.1 g).val by
        simpa [ghostBirthCount] using (Finset.prod_pow_eq_pow_sum Finset.univ (fun g : P.BigGroup => (c.1.2.1 g).val) d).symm,
      show P.memoryWeight r.v t = ∏ g : P.BigGroup, r.v ^ (t.2.2 g).card by
        simpa [PrimeGroups.memoryWeight, PrimeGroups.memorySize] using
          (Finset.prod_pow_eq_pow_sum Finset.univ (fun g : P.BigGroup => (t.2.2 g).card) r.v).symm,
      show w t = ∏ g : P.BigGroup, (if rev then (d * P.V g.val) ^ (((s.2.2 g).card : ℤ) - ((t.2.2 g).card : ℤ)) else 1) by
        dsimp [w]; split_ifs; rfl; simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    have hVpos : 0 < P.V g.val := (hV g.val).1
    have hrho0 : 0 < r.rho := r.rho_pos
    have habs : |(-(eta F n i / r.rho)) ^ (c.1.1 g).card *
        (visitQ F.q n i / r.rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - (c.1.1 g).card) *
        (((c.1.2.1 g).val.factorial : ℝ)⁻¹) * (-(eta F n i * P.V g.val / r.rho)) ^ (c.1.2.1 g).val *
        ∏ j : Fin (c.1.2.1 g).val, tiltedMu F P n g.val (c.1.2.2 g j)| =
        (eta F n i / r.rho) ^ (c.1.1 g).card *
        (visitQ F.q n i / r.rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - (c.1.1 g).card) *
        (((c.1.2.1 g).val.factorial : ℝ)⁻¹) * (eta F n i * P.V g.val / r.rho) ^ (c.1.2.1 g).val *
        ∏ j : Fin (c.1.2.1 g).val, tiltedMu F P n g.val (c.1.2.2 g j) := by
      have h1 : 0 ≤ eta F n i / r.rho := by positivity
      have h2 : 0 ≤ visitQ F.q n i / r.rho ^ (2 : ℕ) := by positivity
      have h3 : 0 ≤ eta F n i * P.V g.val / r.rho := by positivity
      have h4 : 0 ≤ (((c.1.2.1 g).val.factorial : ℝ)⁻¹) := by positivity
      have h5 : 0 ≤ ∏ j : Fin (c.1.2.1 g).val, tiltedMu F P n g.val (c.1.2.2 g j) := Finset.prod_nonneg fun _ _ => hμ0 g _
      simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg h4, abs_of_nonneg h5]
    have hpow_v : r.v ^ (t.2.2 g).card = r.v ^ ((s.2.2 g).card - (c.1.1 g).card) * r.v ^ (c.1.2.1 g).val :=
      (congrArg (r.v ^ ·) (hcards g)).trans (pow_add _ _ _)
    rw [neg_mul, neg_div, neg_div, habs, hpow_v]
    dsimp [Fg, groupFactor, toTrans, α, δ, X]
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [show d * eta F n i * P.V g.val * r.v / r.rho = (eta F n i * P.V g.val / r.rho) * d * r.v by ring, mul_pow, mul_pow]
      ring
    · simp only [↓reduceIte]
      have hDV : (d * P.V g.val) ≠ 0 := (mul_pos hd0 hVpos).ne'
      have hdel_le : (c.1.1 g).card ≤ (s.2.2 g).card := by
        simpa using Finset.card_le_card (Finset.subset_univ (c.1.1 g))
      have hrev_pow : (d * P.V g.val) ^ (((s.2.2 g).card : ℤ) - ((t.2.2 g).card : ℤ)) =
          (d * P.V g.val) ^ (c.1.1 g).card / (d * P.V g.val) ^ (c.1.2.1 g).val := by
        have hexp : (((s.2.2 g).card : ℤ) - ((t.2.2 g).card : ℤ)) =
            ((c.1.1 g).card : ℤ) - ((c.1.2.1 g).val : ℤ) := by have := hcards g; omega
        rw [hexp, zpow_sub₀ hDV, zpow_natCast, zpow_natCast]
      rw [hrev_pow,
        show eta F n i * P.V g.val / r.rho = (eta F n i / r.rho) * P.V g.val by ring,
        mul_pow, mul_pow, mul_pow]
      field_simp [hDV]
      rw [show (eta F n i * r.v / r.rho) ^ (c.1.2.1 g).val = (eta F n i / r.rho) ^ (c.1.2.1 g).val * r.v ^ (c.1.2.1 g).val by
        rw [← mul_pow]; congr 1; ring]
      ring
  have hpartial (S : Finset (P.MemoryState (J + F.ell))) :
      (∑ t ∈ S, w t * (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t)) ≤
        E ^ P.bigGroups.card * P.memoryWeight r.v s := by
    let U := S.attach.sigma fun t : {t // t ∈ S} => (Finset.univ : Finset (SuppAt t.val))
    have hsum : (∑ t ∈ S, w t * (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t)) =
        ∑ x ∈ U, ∏ g : P.BigGroup, Fg g (toTrans x.2 g) := by
      dsimp only [U]
      rw [← Finset.sum_attach S, ← Finset.sum_sigma' S.attach (fun t => (Finset.univ : Finset (SuppAt t.val)))
        (fun _ c => ∏ g : P.BigGroup, Fg g (toTrans c g))]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hsides : s.1 = t.1.1 ∧ s.2.1 = t.1.2.1
      · simp only [absoluteScaledMemoryGhostKernel, ite_eq_left hsides]
        rw [Finset.sum_mul, Finset.mul_sum]
        simp_rw [ite_mul, zero_mul, mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        let e : {c : GhostChoice s t.1 // ghostChoiceValid c} ≃ SuppAt t.1 :=
          Equiv.subtypeEquivRight fun _ => by simp [hsides]
        calc (∑ c ∈ Finset.univ.filter (ghostChoiceValid (s := s) (t := t.1)),
              w t.1 * (|ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c * P.memoryWeight r.v t.1))
            = ∑ c : {c : GhostChoice s t.1 // ghostChoiceValid c},
                w t.1 * (|ghostChoiceWeight F n r.rho i c.1| * d ^ ghostBirthCount c.1 * P.memoryWeight r.v t.1) :=
              Finset.sum_subtype _ (fun _ => by simp) _
          _ = ∑ c : SuppAt t.1, ∏ g : P.BigGroup, Fg g (toTrans c g) :=
              Fintype.sum_equiv e _ _ fun c => hterm (e c)
      · have : IsEmpty (SuppAt t.1) := ⟨fun c => hsides c.2.2⟩
        simp [absoluteScaledMemoryGhostKernel, hsides]
    have hinj : Function.Injective (fun x : U => toTrans x.1.2) := by
      intro ⟨⟨tx, cx⟩, _⟩ ⟨⟨ty, cy⟩, _⟩ h
      have hteq : tx = ty := Subtype.ext ((htarget cx).symm.trans ((congrArg (fun tr =>
        (s.1, s.2.1, fun g : P.BigGroup => deleteMemoryIndices (s.2.2 g) (tr g).1.1 + zeroBirthBatch (tr g).2.2)) h).trans (htarget cy)))
      subst hteq
      refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
      rcases cx with ⟨⟨del1, ⟨b1, p1⟩⟩, _, _, _⟩; rcases cy with ⟨⟨del2, ⟨b2, p2⟩⟩, _, _, _⟩
      have hp (g : P.BigGroup) := congrFun h g
      have hdel : del1 = del2 := funext fun g => congrArg (fun q => q.1.1) (hp g)
      have hb : b1 = b2 := funext fun g => Fin.ext (congrArg (fun q => q.2.1) (hp g))
      subst hdel; subst hb
      have hp' : p1 = p2 := funext fun g => eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd (hp g))).2
      subst hp'; rfl
    rw [hsum, ← Finset.tsum_subtype U]
    exact ((summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))).tsum_le_tsum_of_inj
      (fun x : U => toTrans x.1.2) hinj (fun c _ => Finset.prod_nonneg fun g _ => (hFg g).1 (c g))
      (fun _ => le_rfl) hPi.1).trans hGbound
  exact ⟨summable_of_sum_le hrow0 hpartial, Real.tsum_le_of_sum_le hrow0 hpartial⟩

theorem GhostRowsTask_proof : GhostRowsTask := by
  intro F P J n r hV hbase hmu d hd i s
  have hf := ghostRows_core F P J n r hV hbase hmu d hd i s false
  have hr := ghostRows_core F P J n r hV hbase hmu d hd i s true
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hf hr
  have hreq : (fun t => ghostReversalFactor d s t * absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) =
      (fun t => ghostReversalFactor d s t * (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t)) :=
    funext fun _ => mul_assoc _ _ _
  exact ⟨hf.1, hf.2, hreq ▸ hr.1, hreq ▸ hr.2⟩

end Erdos821.S2Core
