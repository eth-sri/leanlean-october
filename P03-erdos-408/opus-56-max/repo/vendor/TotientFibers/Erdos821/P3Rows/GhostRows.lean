module

public import Erdos821.S2.GhostTasks
public import Mathlib.CategoryTheory.Countable
public import Mathlib.Data.Finset.Interval
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public noncomputable section

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

attribute [local instance] Classical.propDecidable

universe u v

private def PiProdTsumProp (ι : Type u) [Fintype ι]  :=
  ∀ (β : ι → Type v) (f : (i : ι) → β i → ℝ),
    (∀ i x, 0 ≤ f i x) → (∀ i, Summable (f i)) →
      Summable (fun x : (i : ι) → β i => ∏ i, f i (x i)) ∧
        ∑' x : (i : ι) → β i, ∏ i, f i (x i) = ∏ i, ∑' x, f i x

set_option maxHeartbeats 1000000 in
private theorem piProdTsum {ι : Type u} [Fintype ι]
    (β : ι → Type v) (f : (i : ι) → β i → ℝ)
    (h0 : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) :
    Summable (fun x : (i : ι) → β i => ∏ i, f i (x i)) ∧
      ∑' x : (i : ι) → β i, ∏ i, f i (x i) = ∏ i, ∑' x, f i x := by
  classical
  refine Fintype.induction_empty_option
    (P := PiProdTsumProp) ?_ ?_ ?_ ι β f h0 hs
  · intro α γ _ e h γfam g hg0 hgs
    let : Fintype α := Fintype.ofEquiv γ e.symm
    let αfam : α → Type v := fun a => γfam (e a)
    let g' : (a : α) → αfam a → ℝ := fun a x => g (e a) x
    have hα := h αfam g' (by grind)
      (by grind)
    let E : ((b : γ) → γfam b) ≃ ((a : α) → αfam a) :=
      Equiv.piCongrLeft' γfam e.symm
    have hcomp : Summable (fun x : (b : γ) → γfam b =>
        ∏ a : α, g' a (E x a)) := (E.summable_iff).2 hα.1
    have hterm (x : (b : γ) → γfam b) :
        ∏ a : α, g' a (E x a) = ∏ b : γ, g b (x b) := by
      apply Fintype.prod_equiv e
      intro a
      simp [g', E, Equiv.piCongrLeft']
    constructor
    · convert hcomp using 1
      funext x
      exact (hterm x).symm
    · calc
        ∑' x : (b : γ) → γfam b, ∏ b : γ, g b (x b) =
            ∑' x : (b : γ) → γfam b, ∏ a : α, g' a (E x a) := by
              apply tsum_congr
              intro x
              exact (hterm x).symm
        _ = ∑' y : (a : α) → αfam a, ∏ a : α, g' a (y a) :=
              E.tsum_eq (fun y : (a : α) → αfam a => ∏ a : α, g' a (y a))
        _ = ∏ a : α, ∑' x : αfam a, g' a x := hα.2
        _ = ∏ b : γ, ∑' x : γfam b, g b x := by
              apply Fintype.prod_equiv e
              intro a
              rfl
  · intro β f h0 hs
    have hfin : Summable (fun x : (i : PEmpty) → β i => ∏ i, f i (x i)) :=
      summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
    constructor
    · exact hfin
    simp
  · intro α _ ih β f h0 hs
    let β' : α → Type v := fun a => β (some a)
    let f' : (a : α) → β' a → ℝ := fun a x => f (some a) x
    have hrest := ih β' f' (by grind)
      (by grind)
    let rest : ((a : α) → β (some a)) → ℝ := fun y => ∏ a, f' a (y a)
    let E : ((o : Option α) → β o) ≃ β none × ((a : α) → β (some a)) :=
      Equiv.piOptionEquivProd
    have hnonneg : ∀ p : β none × ((a : α) → β (some a)),
        0 ≤ f none p.1 * rest p.2 := by
      intro p
      exact mul_nonneg (h0 none p.1)
        (Finset.prod_nonneg fun a _ => h0 (some a) (p.2 a))
    have hrows : ∀ x : β none, Summable (fun y : (a : α) → β (some a) => f none x * rest y) := by
      intro x
      exact hrest.1.mul_left (f none x)
    have houter : Summable (fun x : β none => ∑' y : (a : α) → β (some a), f none x * rest y) := by
      have heq (x : β none) :
          ∑' y : (a : α) → β (some a), f none x * rest y =
            f none x * ∑' y : (a : α) → β (some a), rest y :=
        hrest.1.tsum_mul_left (f none x)
      simpa only [heq] using
        (hs none).mul_right (∑' y : (a : α) → β (some a), rest y)
    have hprod : Summable (fun p : β none × ((a : α) → β (some a)) =>
        f none p.1 * rest p.2) :=
      (summable_prod_of_nonneg hnonneg).2 ⟨hrows, houter⟩
    have hcomp : Summable (fun x : (o : Option α) → β o =>
        f none (x none) * rest (fun a => x (some a))) := (E.summable_iff).2 hprod
    have hterm (x : (o : Option α) → β o) :
        ∏ o : Option α, f o (x o) = f none (x none) * rest (fun a => x (some a)) := by
      simp [rest, f']
    constructor
    · convert hcomp using 1
      funext x
      exact hterm x
    · calc
        ∑' x : (o : Option α) → β o, ∏ o, f o (x o) =
            ∑' x : (o : Option α) → β o, f none (x none) * rest (fun a => x (some a)) := by
              apply tsum_congr
              intro x
              exact hterm x
        _ = ∑' p : β none × ((a : α) → β (some a)), f none p.1 * rest p.2 :=
              E.tsum_eq (fun p : β none × ((a : α) → β (some a)) => f none p.1 * rest p.2)
        _ = ∑' x : β none, ∑' y : (a : α) → β (some a), f none x * rest y :=
              hprod.tsum_prod
        _ = (∑' x : β none, f none x) * ∑' y : (a : α) → β (some a), rest y := by
              calc
                _ = ∑' x : β none, f none x * ∑' y : (a : α) → β (some a), rest y := by
                      apply tsum_congr
                      intro x
                      exact hrest.1.tsum_mul_left (f none x)
                _ = _ := (hs none).tsum_mul_right _
        _ = ∏ o : Option α, ∑' y, f o y := by
              have hrest' :
                  ∑' y : (a : α) → β (some a), rest y =
                    ∏ a : α, ∑' y : β (some a), f (some a) y := by
                grind
              rw [hrest']
              simp

section
variable {α : Type*} [Fintype α]

private theorem ghostBirthSeries_bound
    (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hμsum : ∑ a, μ a ≤ 2)
    (x) (hx : 0 ≤ x) :
    Summable (fun c : Σ b : ℕ, Fin b → α =>
        x ^ c.1 / c.1.factorial * ∏ i, μ (c.2 i)) ∧
      ∑' c : Σ b : ℕ, Fin b → α,
        x ^ c.1 / c.1.factorial * ∏ i, μ (c.2 i) ≤ Real.exp (2 * x) := by
  classical
  let f : (c : Σ b : ℕ, Fin b → α) → ℝ := fun c =>
    x ^ c.1 / (c.1.factorial : ℝ) * ∏ i, μ (c.2 i)
  have hf0 : ∀ c, 0 ≤ f c := by
    intro c
    apply mul_nonneg
    · positivity
    · exact Finset.prod_nonneg fun i _ => hμ (c.2 i)
  have hfiber (b : ℕ) : Summable (fun p => f ⟨b, p⟩) :=
    summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  let S : ℝ := ∑ a, μ a
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => hμ a
  have hS : S ≤ 2 := hμsum
  have hsum (b : ℕ) :
      ∑' p : Fin b → α, f ⟨b, p⟩ = (x * S) ^ b / b.factorial := by
    rw [tsum_fintype]
    calc
      _ =
          x ^ b / (b.factorial : ℝ) * ∑ p : Fin b → α, ∏ i, μ (p i) := by
            rw [Finset.mul_sum]
      _ = (x * S) ^ b / (b.factorial : ℝ) := by
            rw [← Fintype.sum_pow μ b]
            ring
  have houter : Summable (fun b : ℕ => ∑' p : Fin b → α, f ⟨b, p⟩) := by
    simpa only [hsum] using Real.summable_pow_div_factorial (x * S)
  have hsumma : Summable f :=
    (summable_sigma_of_nonneg hf0).2 ⟨hfiber, houter⟩
  refine ⟨hsumma, ?_⟩
  rw [show ∑' c : Σ b : ℕ, Fin b → α, f c = Real.exp (x * S) by
      calc
        _ =
            _ :=
              Summable.tsum_sigma' hfiber hsumma
        _ = _ := by
              exact tsum_congr hsum
        _ = _ := by
              rw [Real.exp_eq_exp_ℝ]
              exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (x * S)).symm]
  apply Real.exp_le_exp.mpr
  nlinarith

section
variable [DecidableEq α] (Z : Finset α)

private theorem ghostDeletedPowerSum (a b : ℝ) :
    ∑ A : {A : Finset α // A ⊆ Z},
      b ^ A.1.card * a ^ (Z.card - A.1.card) = (a + b) ^ Z.card := by
  classical
  let e : {A : Finset α // A ⊆ Z} ≃ {A : Finset α // A ∈ Z.powerset} :=
    Equiv.subtypeEquivRight (fun A => (Finset.mem_powerset (s := A) (t := Z)).symm)

  calc
    _ = ∑ A : {A : Finset α // A ∈ Z.powerset},
        b ^ A.1.card * a ^ (Z.card - A.1.card) := by
          apply Fintype.sum_equiv e
          intro A
          rfl
    _ = _ := by
          simpa using Finset.sum_attach Z.powerset
            (fun A => b ^ A.card * a ^ (Z.card - A.card))
    _ = _ := by
          simpa [add_comm] using Finset.sum_pow_mul_eq_add_pow b a Z

private theorem ghostDeletionFactor_bound (N) (hZN : Z.card ≤ N) (a b v : ℝ)
    (hv : 0 < v) (hx0 : 0 ≤ a + b / v) (hx1 : a + b / v ≤ 1) :
    ∑' A : {A : Finset α // A ⊆ Z},
      a ^ (Z.card - A.1.card) * b ^ A.1.card * v ^ (N - A.1.card) ≤ v ^ N := by
  classical
  have hsum : Summable (fun A : {A : Finset α // A ⊆ Z} =>
      a ^ (Z.card - A.1.card) * b ^ A.1.card * v ^ (N - A.1.card)) :=
    summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  rw [tsum_fintype]
  calc
    _ =
        v ^ N * ∑ A : {A : Finset α // A ⊆ Z},
          (b / v) ^ A.1.card * a ^ (Z.card - A.1.card) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro A hA
            rw [pow_sub₀ v (ne_of_gt hv) ((Finset.card_le_card A.2).trans hZN)]
            ring_nf
    _ = v ^ N * (a + b / v) ^ Z.card := by
          rw [ghostDeletedPowerSum]
    _ ≤ v ^ N * 1 := by
          exact mul_le_mul_of_nonneg_left ((show ∀ n : ℕ, (a + b / v) ^ n ≤ 1 by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                  rw [pow_succ]
                  nlinarith) Z.card) (pow_nonneg hv.le N)
    _ = v ^ N := by ring

end

end

section
variable (F : FixedData)

section
variable (n : ℕ) (i : Fin (n + 1))

lemma visitQ_eq_q_or_sqrt :
    visitQ F.q n i = F.q ∨ visitQ F.q n i = Real.sqrt F.q := by
  unfold visitQ
  grind

lemma visitQ_pos :
    0 < visitQ F.q n i := by
  rcases visitQ_eq_q_or_sqrt F n i with h | h
  · rw [h]; exact F.q_pos
  · rw [h]; exact Real.sqrt_pos.2 F.q_pos

lemma eta_pos :
    0 < eta F n i := by
  unfold eta
  linarith [show visitQ F.q n i < 1 by
      rcases visitQ_eq_q_or_sqrt F n i with h | h
      · rw [h]; exact F.q_lt
      · rw [h]
        by_contra hnot
        nlinarith [F.q_lt, Real.sq_sqrt (le_of_lt F.q_pos), mul_nonneg (Real.sqrt_nonneg F.q) (sub_nonneg.mpr (le_of_not_gt hnot))]]

end

lemma visitQ_memory_damping (r : MemoryParameters F)
    (n) (i) :
    visitQ F.q n i / r.rho ^ (2 : ℕ) +
      2 * max 1 F.vMax * eta F n i / (r.rho * r.v) < 1 := by
  rcases visitQ_eq_q_or_sqrt F n i with h | h
  · simpa [eta, h] using r.damping F.q (Or.inl rfl)
  · simpa [eta, h] using r.damping (Real.sqrt F.q) (Or.inr rfl)

end

section
variable {P : PrimeGroups} {g : P.Group}

lemma rowsDeleteMemoryIndices_card
    (z : P.Memory g) (A : Finset (Fin z.card)) :
    (deleteMemoryIndices z A).card = z.card - A.card := by
  classical
  unfold deleteMemoryIndices
  rw [Multiset.coe_card, List.length_map, Finset.length_toList, Finset.card_sdiff_of_subset (Finset.subset_univ A)]
  simp

lemma rowsZeroBirthBatch_card {b : ℕ}
    (p : Fin b → P.Prime g) : (zeroBirthBatch p).card = b := by
  simp [zeroBirthBatch]

end

variable {P : PrimeGroups}

abbrev GhostBirthBatch (g : P.BigGroup) := Σ b, Fin b → P.Prime g.val

abbrev GhostDeletedChoice {M } (s : P.MemoryState M) (g) :=
  {A : Finset (Fin ((s.2.2 g).card)) // A ⊆ zeroMemoryIndices (s.2.2 g)}

abbrev GhostGroupTransition {M } (s : P.MemoryState M) (g) :=
  GhostDeletedChoice s g × GhostBirthBatch g

/-- A row transition before its target memory is grouped with other choices. -/
abbrev GhostTransition {M } (s : P.MemoryState M) :=
  (g : P.BigGroup) → GhostGroupTransition s g

def ghostTransitionDeleted {M } {s : P.MemoryState M}
    (c : GhostTransition s) (g) := (c g).1.1

def ghostTransitionBirths {M } {s : P.MemoryState M}
    (c : GhostTransition s) (g) := (c g).2

section
variable {M : ℕ} (s : P.MemoryState M) (c : GhostTransition s)

def ghostTransitionTarget : P.MemoryState M :=
  (s.1, s.2.1, fun g =>
    deleteMemoryIndices (s.2.2 g) (ghostTransitionDeleted c g) +
      zeroBirthBatch (ghostTransitionBirths c g).2)

lemma ghostTransitionTarget_card (g) :
    ((ghostTransitionTarget s c).2.2 g).card =
      (s.2.2 g).card - (ghostTransitionDeleted c g).card +
        (ghostTransitionBirths c g).1 := by
  simp [ghostTransitionTarget, ghostTransitionDeleted, ghostTransitionBirths,
    rowsDeleteMemoryIndices_card, rowsZeroBirthBatch_card, Multiset.card_add]

def ghostTransitionAsChoice : GhostChoice s (ghostTransitionTarget s c) := by
  classical
  refine Prod.mk (fun g : P.BigGroup => ghostTransitionDeleted c g)
    (Sigma.mk (fun g : P.BigGroup =>
      (⟨(ghostTransitionBirths c g).1, ?_⟩ :
        Fin (((ghostTransitionTarget s c).2.2 g).card + 1)))
      (fun g : P.BigGroup => (ghostTransitionBirths c g).2))
  have hc := ghostTransitionTarget_card s c g
  omega

end

section
variable (F : FixedData)

section
variable (n : ℕ) (rho d v : ℝ) (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup) (c : GhostGroupTransition s g)

def ghostGroupRowFactor  :=
  let A := c.1.1
  let b := (c.2).1
  (visitQ F.q n i / rho ^ 2) ^
      ((zeroMemoryIndices (s.2.2 g)).card - A.card) *
    (eta F n i / rho) ^ A.card *
    v ^ ((s.2.2 g).card - A.card) *
    ((d * eta F n i * P.V g.val * v / rho) ^ b /
        b.factorial *
      ∏ j : Fin b, tiltedMu F P n g.val ((c.2).2 j))

def ghostGroupRevFactor  :=
  let A := c.1.1
  let b := (c.2).1
  (visitQ F.q n i / rho ^ 2) ^
      ((zeroMemoryIndices (s.2.2 g)).card - A.card) *
    (eta F n i / rho) ^ A.card *
    (d * P.V g.val) ^ A.card *
    v ^ ((s.2.2 g).card - A.card) *
    ((eta F n i * v / rho) ^ b /
        b.factorial *
      ∏ j : Fin b, tiltedMu F P n g.val ((c.2).2 j))

end

section
variable (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F) (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup) (hV : 0 < P.V g.val ∧ P.V g.val ≤ F.vMax) (hbase : ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) (hmu : (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2)
include hd hV hbase hmu

private theorem ghostGroupRowFactor_summable_bound :
    Summable (fun c =>
      ghostGroupRowFactor F n r.rho d r.v i s g c) ∧
    ∑' c : GhostGroupTransition s g,
      ghostGroupRowFactor F n r.rho d r.v i s g c ≤
      r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
  classical
  let Z := zeroMemoryIndices (s.2.2 g)
  let α : ℝ := visitQ F.q n i / r.rho ^ 2
  let δ : ℝ := eta F n i / r.rho
  let X : ℝ := d * eta F n i * P.V g.val * r.v / r.rho
  let D : GhostDeletedChoice s g → ℝ := fun A =>
    α ^ (Z.card - A.1.card) * δ ^ A.1.card * r.v ^ ((s.2.2 g).card - A.1.card)
  let B : GhostBirthBatch g → ℝ := fun b =>
    X ^ b.1 / b.1.factorial * ∏ j : Fin b.1, tiltedMu F P n g.val (b.2 j)
  have hEta := eta_pos F n i
  have hEta1 : eta F n i ≤ 1 := by
    unfold eta
    linarith [visitQ_pos F n i]
  have hdpos : 0 < d := by grind
  have hdle : d ≤ 2 := by grind
  have hmu0 : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p := by
    intro p
    unfold tiltedMu
    exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV.1 (Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property)))) (hbase p)))
  have hXpos : 0 < X := by
    dsimp [X]
    positivity [hEta, hV.1, r.v_gt, r.rho_pos, hdpos]
  have hbirth := ghostBirthSeries_bound _ hmu0 hmu X hXpos.le
  have hD_nonneg : ∀ A : GhostDeletedChoice s g, 0 ≤ D A := by
    intro A
    dsimp [D, α, δ]
    positivity [visitQ_pos F n i, hEta, r.rho_pos, r.v_gt]
  have hB_nonneg : ∀ b : GhostBirthBatch g, 0 ≤ B b := by
    intro b
    dsimp [B]
    apply mul_nonneg
    · positivity
    · exact Finset.prod_nonneg fun j _ => hmu0 _
  have hlocal := (summable_prod_of_nonneg (by
        intro c
        exact mul_nonneg (hD_nonneg c.1) (hB_nonneg c.2))).2 ⟨by
        intro A
        exact hbirth.1.mul_left (D A), summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))⟩
  have hdelrate :
      0 ≤ α + δ / r.v ∧ α + δ / r.v ≤ 1 := by
    constructor
    · positivity [visitQ_pos F n i, hEta, r.rho_pos, r.v_gt]
    · rw [show eta F n i / r.rho / r.v = eta F n i / (r.rho * r.v) by field_simp]
      have hle : eta F n i / (r.rho * r.v) ≤
          2 * max 1 F.vMax * eta F n i / (r.rho * r.v) := by
        calc
          _ =
              1 * (eta F n i / (r.rho * r.v)) := by ring
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right (show 1 ≤ 2 * max 1 F.vMax by grind) (by positivity [hEta, r.rho_pos, r.v_gt])
          _ = 2 * max 1 F.vMax * eta F n i / (r.rho * r.v) := by ring
      linarith [visitQ_memory_damping F r n i]
  have hrv : 0 < r.v := by linarith [r.v_gt]
  have hdel := ghostDeletionFactor_bound Z _ (by
      simpa [Z] using Finset.card_le_card (Finset.subset_univ Z)) α δ r.v
    hrv hdelrate.1 hdelrate.2
  have hdel_nonneg : 0 ≤ ∑' A : GhostDeletedChoice s g, D A := by
    apply tsum_nonneg
    exact hD_nonneg
  have hBtsum : ∑' b : GhostBirthBatch g, B b ≤ Real.exp (2 * X) := by
    exact hbirth.2
  have hVmax : P.V g.val ≤ max 1 F.vMax :=
    by grind
  have hsmall : d * eta F n i * P.V g.val ≤ 2 * max 1 F.vMax := by
    calc
      d * eta F n i * P.V g.val ≤ d * P.V g.val := by
        have hde : d * eta F n i ≤ d := by
          calc
            d * eta F n i ≤ d * 1 := mul_le_mul_of_nonneg_left hEta1 hdpos.le
            _ = d := by ring
        exact mul_le_mul_of_nonneg_right hde hV.1.le
      _ ≤ 2 * P.V g.val := mul_le_mul_of_nonneg_right hdle hV.1.le
      _ ≤ 2 * max 1 F.vMax := by
        linarith
  have hXle : X ≤ 2 * max 1 F.vMax * r.v / r.rho := by
    dsimp [X]
    calc
      d * eta F n i * P.V g.val * r.v / r.rho ≤
          2 * max 1 F.vMax * r.v / r.rho := by
            apply div_le_div_of_nonneg_right _ r.rho_pos.le
            gcongr
      _ = 2 * max 1 F.vMax * r.v / r.rho := by ring
  refine ⟨?_, show ∑' c : GhostGroupTransition s g, D c.1 * B c.2 ≤ r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) by
      rw [show ∑' c : GhostGroupTransition s g, D c.1 * B c.2 = (∑' A : GhostDeletedChoice s g, D A) * ∑' b : GhostBirthBatch g, B b by
          rw [hlocal.tsum_prod]
          calc
            _ =
                _ := by
                  apply tsum_congr
                  intro A
                  exact hbirth.1.tsum_mul_left (D A)
            _ = _ := by
                    simpa  using
                      (Finset.sum_mul Finset.univ D
                        (∑' b : GhostBirthBatch g, B b)).symm]
      calc
        _ ≤
          _ := by
            calc
              _ ≤ _ :=
                mul_le_mul_of_nonneg_right hdel (by
                    apply tsum_nonneg
                    exact hB_nonneg)
              _ ≤ _ := mul_le_mul_of_nonneg_left hBtsum
                (pow_nonneg (le_trans (by norm_num) r.v_gt.le) _)
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left (by
                apply Real.exp_le_exp.mpr
                grind)
              (pow_nonneg (le_trans (by norm_num) r.v_gt.le) _)⟩
  simpa [ghostGroupRowFactor, D, B, X, δ, α] using hlocal

private theorem ghostGroupRevFactor_summable_bound :
    Summable (fun c =>
      ghostGroupRevFactor F n r.rho d r.v i s g c) ∧
    ∑' c : GhostGroupTransition s g,
      ghostGroupRevFactor F n r.rho d r.v i s g c ≤
      r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
  classical
  let Z := zeroMemoryIndices (s.2.2 g)
  let α : ℝ := visitQ F.q n i / r.rho ^ (2 : ℕ)
  let δ : ℝ := eta F n i / r.rho * (d * P.V g.val)
  let X : ℝ := eta F n i * r.v / r.rho
  let D : GhostDeletedChoice s g → ℝ := fun A =>
    α ^ (Z.card - A.1.card) * δ ^ A.1.card * r.v ^ ((s.2.2 g).card - A.1.card)
  let B : GhostBirthBatch g → ℝ := fun b =>
    X ^ b.1 / (b.1.factorial : ℝ) * ∏ j : Fin b.1, tiltedMu F P n g.val (b.2 j)
  have hEta : 0 < eta F n i := eta_pos F n i
  have hEta1 : eta F n i ≤ 1 := by
    unfold eta
    linarith [visitQ_pos F n i]
  have hdpos : 0 < d := by grind
  have hdle : d ≤ 2 := by grind
  have hmu0 : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p := by
    intro p
    have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property))
    unfold tiltedMu
    exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV.1 hp) (hbase p)))
  have hXpos : 0 < X := by
    dsimp [X]
    positivity [eta_pos F n i, r.v_gt, r.rho_pos]
  have hbirth := ghostBirthSeries_bound (fun p : P.Prime g.val =>
      tiltedMu F P n g.val p) hmu0 hmu X hXpos.le
  have hD_nonneg : ∀ A : GhostDeletedChoice s g, 0 ≤ D A := by
    intro A
    dsimp [D, α, δ]
    positivity [visitQ_pos F n i, hEta, hV.1, hdpos, r.rho_pos, r.v_gt]
  have hB_nonneg : ∀ b : GhostBirthBatch g, 0 ≤ B b := by
    intro b
    dsimp [B]
    apply mul_nonneg
    · positivity
    · exact Finset.prod_nonneg fun j _ => hmu0 (b.2 j)
  have hnonneg : ∀ c : GhostGroupTransition s g, 0 ≤ D c.1 * B c.2 := by
    intro c
    exact mul_nonneg (hD_nonneg c.1) (hB_nonneg c.2)
  have hrows : ∀ A : GhostDeletedChoice s g,
      Summable (fun b : GhostBirthBatch g => D A * B b) := by
    intro A
    exact hbirth.1.mul_left (D A)
  have houter : Summable (fun A : GhostDeletedChoice s g =>
      ∑' b : GhostBirthBatch g, D A * B b) :=
    summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  have hlocal : Summable (fun c : GhostGroupTransition s g => D c.1 * B c.2) :=
    (summable_prod_of_nonneg hnonneg).2 ⟨hrows, houter⟩
  have hlocal_eq :
      ∑' c : GhostGroupTransition s g, D c.1 * B c.2 =
        (∑' A : GhostDeletedChoice s g, D A) *
          ∑' b : GhostBirthBatch g, B b := by
    rw [hlocal.tsum_prod]
    calc
      ∑' A : GhostDeletedChoice s g, ∑' b : GhostBirthBatch g, D A * B b =
          ∑' A : GhostDeletedChoice s g, D A * ∑' b : GhostBirthBatch g, B b := by
            apply tsum_congr
            intro A
            exact hbirth.1.tsum_mul_left (D A)
      _ = (∑' A : GhostDeletedChoice s g, D A) *
            ∑' b : GhostBirthBatch g, B b := by
              simpa only [tsum_fintype] using
                (Finset.sum_mul (Finset.univ : Finset (GhostDeletedChoice s g)) D
                  (∑' b : GhostBirthBatch g, B b)).symm
  have hZle : Z.card ≤ (s.2.2 g).card := by
    have hcard := Finset.card_le_card (Finset.subset_univ Z)
    simpa [Z] using hcard
  have hrv : 0 < r.v := by linarith [r.v_gt]
  have hdiv : eta F n i / r.rho * (d * P.V g.val) / r.v =
      d * P.V g.val * (eta F n i / (r.rho * r.v)) := by
    field_simp
  have hfactor : 1 ≤ 2 * max 1 F.vMax := by
    grind
  have hdelrate :
      0 ≤ α + δ / r.v ∧ α + δ / r.v ≤ 1 := by
    constructor
    · dsimp [α, δ]
      positivity [visitQ_pos F n i, hEta, hV.1, hdpos, r.rho_pos, hrv]
    · rw [hdiv]
      have hDV : d * P.V g.val ≤ 2 * max 1 F.vMax := by
        calc
          d * P.V g.val ≤ 2 * P.V g.val := mul_le_mul_of_nonneg_right hdle hV.1.le
          _ ≤ 2 * max 1 F.vMax :=
            mul_le_mul_of_nonneg_left (hV.2.trans (le_max_right 1 F.vMax)) (by norm_num)
      have hle : d * P.V g.val * (eta F n i / (r.rho * r.v)) ≤
          2 * max 1 F.vMax * eta F n i / (r.rho * r.v) := by
        calc
          d * P.V g.val * (eta F n i / (r.rho * r.v)) ≤
              2 * max 1 F.vMax * (eta F n i / (r.rho * r.v)) :=
            mul_le_mul_of_nonneg_right hDV (by positivity [hEta, r.rho_pos, hrv])
          _ = 2 * max 1 F.vMax * eta F n i / (r.rho * r.v) := by ring
      have hdam := visitQ_memory_damping F r n i
      grind
  have hdel := ghostDeletionFactor_bound Z (s.2.2 g).card hZle α δ r.v
    hrv hdelrate.1 hdelrate.2
  have hBtsum : ∑' b : GhostBirthBatch g, B b ≤ Real.exp (2 * X) := hbirth.2
  have hBnonneg : 0 ≤ ∑' b : GhostBirthBatch g, B b := by
    apply tsum_nonneg
    exact hB_nonneg
  have hXle : X ≤ max 1 F.vMax * r.v / r.rho := by
    dsimp [X]
    calc
      eta F n i * r.v / r.rho ≤ r.v / r.rho := by
        apply div_le_div_of_nonneg_right _ r.rho_pos.le
        simpa using mul_le_mul_of_nonneg_right hEta1 hrv.le
      _ ≤ max 1 F.vMax * r.v / r.rho := by
        apply div_le_div_of_nonneg_right _ r.rho_pos.le
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left 1 F.vMax) hrv.le
  have hExp : Real.exp (2 * X) ≤ Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
    apply Real.exp_le_exp.mpr
    grind
  have hbound : ∑' c : GhostGroupTransition s g, D c.1 * B c.2 ≤
      r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
    rw [hlocal_eq]
    calc
      (∑' A : GhostDeletedChoice s g, D A) *
          ∑' b : GhostBirthBatch g, B b ≤
        r.v ^ (s.2.2 g).card * Real.exp (2 * X) := by
          calc
            _ ≤ r.v ^ (s.2.2 g).card * ∑' b : GhostBirthBatch g, B b :=
              mul_le_mul_of_nonneg_right hdel hBnonneg
            _ ≤ _ := mul_le_mul_of_nonneg_left hBtsum
              (pow_nonneg (le_trans (by norm_num) r.v_gt.le) _)
      _ ≤ r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) :=
          mul_le_mul_of_nonneg_left hExp
            (pow_nonneg (le_trans (by norm_num) r.v_gt.le) _)
  have heq (c : GhostGroupTransition s g) :
      ghostGroupRevFactor F n r.rho d r.v i s g c = D c.1 * B c.2 := by
    dsimp [ghostGroupRevFactor, D, B, X, δ, α, Z]
    ring
  have hfun : (fun c : GhostGroupTransition s g =>
      ghostGroupRevFactor F n r.rho d r.v i s g c) = fun c => D c.1 * B c.2 :=
    funext heq
  constructor
  · simpa only [hfun] using hlocal
  · rw [hfun]
    exact hbound

end

section
variable (n : ℕ) (rho : ℝ)

section
variable (d v : ℝ) (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M) (c : GhostTransition s)

def ghostTransitionRowFactor  :=
  ∏ g : P.BigGroup, ghostGroupRowFactor F n rho d v i s g (c g)

def ghostTransitionRevFactor  :=
  ∏ g : P.BigGroup, ghostGroupRevFactor F n rho d v i s g (c g)

end

def ghostTransitionGroupRawWeight
    (i) {M } (s : P.MemoryState M) (g)
    (c : GhostGroupTransition s g)  :=
  let A := c.1.1
  let b := c.2.1
  (-(eta F n i / rho)) ^ A.card *
    (visitQ F.q n i / rho ^ 2) ^
      ((zeroMemoryIndices (s.2.2 g)).card - A.card) *
    (b.factorial : ℝ)⁻¹ *
    (-(eta F n i * P.V g.val / rho)) ^ b *
    ∏ j : Fin b, tiltedMu F P n g.val (c.2.2 j)

end

section
variable (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F) (d : ℝ)

private theorem ghostTransitionRowFactor_eq_kernelWeight (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M)
    (hV : ∀ g, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (c : GhostTransition s) :
    ghostTransitionRowFactor F n r.rho d r.v i s c =
      |ghostChoiceWeight F n r.rho i (ghostTransitionAsChoice s c)| *
        d ^ ghostBirthCount (ghostTransitionAsChoice s c) *
          P.memoryWeight r.v (ghostTransitionTarget s c) := by
  classical
  let t := ghostTransitionTarget s c
  let ch := ghostTransitionAsChoice s c
  have habs : |ghostChoiceWeight F n r.rho i ch| =
      ∏ g : P.BigGroup, |ghostTransitionGroupRawWeight F n r.rho i s g (c g)| := by
    rw [show ghostChoiceWeight F n r.rho i (ghostTransitionAsChoice s c) = ∏ g : P.BigGroup, ghostTransitionGroupRawWeight F n r.rho i s g (c g) by
        classical
        simp [ghostChoiceWeight, ghostTransitionAsChoice, ghostTransitionGroupRawWeight,
          ghostTransitionDeleted, ghostTransitionBirths, neg_div]
        rfl, Finset.abs_prod]
  have hdPow : d ^ ghostBirthCount ch =
      ∏ g : P.BigGroup, d ^ (ghostTransitionBirths c g).1 := by
    rw [show ghostBirthCount ch = ∑ g : P.BigGroup, (ghostTransitionBirths c g).1 by simp [ghostBirthCount, ch, ghostTransitionAsChoice, ghostTransitionBirths]]
    exact (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun g => (ghostTransitionBirths c g).1) d).symm
  have hvPow : P.memoryWeight r.v t =
      ∏ g : P.BigGroup, r.v ^ (t.2.2 g).card := by
    exact (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun g => (t.2.2 g).card) r.v).symm
  calc
    _ =
        _ := by
          unfold ghostTransitionRowFactor
          exact Finset.prod_congr rfl (fun g _ => (show ∀ g : P.BigGroup, ghostGroupRowFactor F n r.rho d r.v i s g (c g) = |ghostTransitionGroupRawWeight F n r.rho i s g (c g)| * d ^ (ghostTransitionBirths c g).1 * r.v ^ (t.2.2 g).card by
              intro g
              rw [ghostGroupRowFactor, show |ghostTransitionGroupRawWeight F n r.rho i s g (c g)| = (eta F n i / r.rho) ^ (c g).1.1.card * (visitQ F.q n i / r.rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - (c g).1.1.card) * ((c g).2.1.factorial : ℝ)⁻¹ * (eta F n i * P.V g.val / r.rho) ^ (c g).2.1 * ∏ j : Fin (c g).2.1, tiltedMu F P n g.val ((c g).2.2 j) by
                  have hV := (hV g.val)
                  classical
                  have heta : 0 ≤ eta F n i / r.rho := div_nonneg (eta_pos F n i).le r.rho_pos.le
                  have hb : 0 ≤ eta F n i * P.V g.val / r.rho :=
                    div_nonneg (mul_nonneg (eta_pos F n i).le hV.le) r.rho_pos.le
                  simp [ghostTransitionGroupRawWeight, abs_mul, abs_pow, show |(-(eta F n i / r.rho))| = eta F n i / r.rho by grind, show |(-(eta F n i * P.V g.val / r.rho))| = eta F n i * P.V g.val / r.rho by grind,
                    abs_of_nonneg (div_nonneg (visitQ_pos F n i).le (pow_nonneg r.rho_pos.le _)), abs_of_nonneg (show 0 ≤ ((c g).2.1.factorial : ℝ)⁻¹ by positivity), abs_of_nonneg (Finset.prod_nonneg fun j _ => (show ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p by
                        intro p
                        unfold tiltedMu
                        exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV (Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property)))) ((hbase g) p)))) _)], ghostTransitionTarget_card, ghostTransitionBirths, ghostTransitionDeleted]
              ring) g)
    _ = _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = _ := by
            grind

private theorem ghostGroupRevFactor_eq_reversal_mul_row (hd : d = 1 ∨ d = 2) (i)
    {M : ℕ} (s : P.MemoryState M) (c) (g)
    (hV : 0 < P.V g.val) :
    ghostGroupRevFactor F n r.rho d r.v i s g (c g) =
      (d * P.V g.val) ^ ((s.2.2 g).card -
        (((ghostTransitionTarget s c).2.2 g).card : ℤ)) *
        ghostGroupRowFactor F n r.rho d r.v i s g (c g) := by
  classical
  let a := (c g).1.1.card
  let b := (c g).2.1
  let V := P.V g.val
  let qpart := visitQ F.q n i / r.rho ^ (2 : ℕ)
  have hdpos : 0 < d := by grind
  have hDV : 0 < d * V := mul_pos hdpos hV
  have htarget : ((ghostTransitionTarget s c).2.2 g).card =
      (s.2.2 g).card - a + b := by
    simp [ghostTransitionTarget, ghostTransitionDeleted, ghostTransitionBirths, a, b,
      rowsDeleteMemoryIndices_card, rowsZeroBirthBatch_card, Multiset.card_add]
  have hExp : ((s.2.2 g).card : ℤ) -
      (((ghostTransitionTarget s c).2.2 g).card : ℤ) = (a : ℤ) - (b : ℤ) := by
    rw [htarget]
    have hZle : (zeroMemoryIndices (s.2.2 g)).card ≤ (s.2.2 g).card := by
      simpa using Finset.card_le_card
        (Finset.subset_univ (zeroMemoryIndices (s.2.2 g)))
    have hdel : a ≤ (s.2.2 g).card := by
      dsimp [a]
      exact (Finset.card_le_card (c g).1.2).trans hZle
    omega
  have hpow :
      (d * V) ^ (((s.2.2 g).card : ℤ) -
        (((ghostTransitionTarget s c).2.2 g).card : ℤ)) *
        (d * V) ^ b = (d * V) ^ a := by
    rw [hExp, zpow_sub₀ (ne_of_gt hDV)]
    simp only [zpow_natCast]
    field_simp [ne_of_gt hDV]
  have hbirth : d * eta F n i * V * r.v / r.rho =
      d * V * (eta F n i * r.v / r.rho) := by ring
  have hbirthpow : (d * V * (eta F n i * r.v / r.rho)) ^ b =
      (d * V) ^ b * (eta F n i * r.v / r.rho) ^ b := mul_pow _ _ _
  let hμprod : ℝ := ∏ j : Fin b, tiltedMu F P n g.val ((c g).2.2 j)
  have hrowFac :
      ghostGroupRowFactor F n r.rho d r.v i s g (c g) =
        qpart ^ ((zeroMemoryIndices (s.2.2 g)).card - a) *
          (eta F n i / r.rho) ^ a * r.v ^ ((s.2.2 g).card - a) *
            ((d * eta F n i * V * r.v / r.rho) ^ b /
              b.factorial * hμprod) := by
    simp [ghostGroupRowFactor, a, b, V, qpart, hμprod]
  have hrevFac :
      ghostGroupRevFactor F n r.rho d r.v i s g (c g) =
        qpart ^ ((zeroMemoryIndices (s.2.2 g)).card - a) *
          (eta F n i / r.rho) ^ a * (d * V) ^ a *
            r.v ^ ((s.2.2 g).card - a) *
              ((eta F n i * r.v / r.rho) ^ b /
                b.factorial * hμprod) := by
    simp [ghostGroupRevFactor, a, b, V, qpart, hμprod]
  grind

end

end

section
variable {M : ℕ} (s t : P.MemoryState M)

/-- Reconstruct the unrestricted per-group transition from a valid literal choice. -/
def ghostTransitionOfChoice
    (c : GhostChoice s t) (hc : ghostChoiceValid c) : GhostTransition s :=
  fun g => (⟨c.1 g, (hc g).1⟩,
    ⟨(c.2.1 g).val, c.2.2 g⟩)

lemma ghostTransitionOfChoice_target
    (hsides : s.1 = t.1 ∧ s.2.1 = t.2.1)
    (c) (hc : ghostChoiceValid c) :
    ghostTransitionTarget s (ghostTransitionOfChoice s t c hc) = t := by
  apply Prod.ext
  · exact hsides.1
  · apply Prod.ext
    · exact hsides.2
    · funext g
      exact (hc g).2

end

private theorem ghostChoiceWeight_ofChoice
    (F : FixedData) (P : PrimeGroups) (n) (rho) (i)
    {M : ℕ} (s t : P.MemoryState M) (c : GhostChoice s t)
    (hc : ghostChoiceValid c) :
    ghostChoiceWeight F n rho i c =
      ghostChoiceWeight F n rho i
        (ghostTransitionAsChoice s (ghostTransitionOfChoice s t c hc)) := by
  classical
  unfold ghostChoiceWeight
  apply Finset.prod_congr rfl
  intro g hg
  rfl

private theorem ghostBirthCount_ofChoice
    {P : PrimeGroups} {M : ℕ} (s t : P.MemoryState M) (c : GhostChoice s t)
    (hc : ghostChoiceValid c) :
    ghostBirthCount c = ghostBirthCount
      (ghostTransitionAsChoice s (ghostTransitionOfChoice s t c hc)) := by
  classical
  simp [ghostBirthCount, ghostTransitionAsChoice, ghostTransitionOfChoice,
    ghostTransitionDeleted, ghostTransitionBirths]

structure GhostSupportedChoice {M : ℕ} (s : P.MemoryState M) where
  target : P.MemoryState M
  choice : GhostChoice s target
  valid : ghostChoiceValid choice
  sides : s.1 = target.1 ∧ s.2.1 = target.2.1

abbrev GhostSupportedChoiceAt {M } (s t : P.MemoryState M) :=
  {c : GhostChoice s t // ghostChoiceValid c ∧
    s.1 = t.1 ∧ s.2.1 = t.2.1}

def ghostRowsChoiceTerm (F) (n) (rho d v)
    (i) {M } (s t : P.MemoryState M)
    (c : GhostChoice s t)  :=
  |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c * P.memoryWeight v t

private theorem sum_ite_eq_subtype_sum {α } [Fintype α]
    (p) [DecidablePred p] (f : α → ℝ) :
    (∑ x : α, if p x then f x else 0) = ∑ x : {x // p x}, f x.1 := by
  classical
  calc
    _ =
        _ := by
          symm
          rw [Finset.sum_filter]
    _ = _ :=
      Finset.sum_subtype (Finset.univ.filter p) (by simp) f

lemma ghostRowTerm_eq_supportedChoiceSum
    (F) (P : PrimeGroups) (J n) (r : MemoryParameters F)
    (d) (i) (s t) :
    absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t =
      ∑ c : GhostSupportedChoiceAt s t,
        ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 := by
  classical
  by_cases hside : s.1 = t.1 ∧ s.2.1 = t.2.1
  · simp only [absoluteScaledMemoryGhostKernel, ite_eq_left hside]
    rw [show (∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c else 0) * P.memoryWeight r.v t = ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c * P.memoryWeight r.v t else 0 by
        calc
          _ = _ :=
                  Finset.sum_mul Finset.univ
                    (fun c =>
                      if ghostChoiceValid c then
                        |ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c else 0)
                    (P.memoryWeight r.v t)
          _ = _ := by simp]
    calc
      _ = _ :=
          sum_ite_eq_subtype_sum _
            _
      _ = _ := by
          let e : {c : GhostChoice s t // ghostChoiceValid c} ≃ GhostSupportedChoiceAt s t :=
            Equiv.subtypeEquivRight (fun c => by grind)
          simpa [e, GhostSupportedChoiceAt, ghostRowsChoiceTerm] using
            Fintype.sum_equiv e
              (fun c =>
                |ghostChoiceWeight F n r.rho i c.1| * d ^ ghostBirthCount c.1 *
                  P.memoryWeight r.v t)
              (fun c =>
                ghostRowsChoiceTerm F n r.rho d r.v i s t c.1)
              (by intro c; rfl)
  · let := show IsEmpty (GhostSupportedChoiceAt s t) from ⟨fun c => hside c.2.2⟩
    simp [absoluteScaledMemoryGhostKernel, hside, ghostRowsChoiceTerm]

section
variable {M : ℕ} {s : P.MemoryState M}

def ghostSupportedChoiceTransition
    (e : GhostSupportedChoice s)  :=
  ghostTransitionOfChoice s e.target e.choice e.valid

section
variable {t : P.MemoryState M} (c : GhostSupportedChoiceAt s t)

def ghostSupportedChoiceAtPackage : GhostSupportedChoice s :=
  ⟨t, c.1, c.2.1, c.2.2⟩

def ghostSupportedChoiceAtTransition  :=
  ghostSupportedChoiceTransition (ghostSupportedChoiceAtPackage c)

end

end

section
variable (F : FixedData) (P : PrimeGroups)

private theorem ghostRowsPartial_eq_transitionPartial (J n) (r : MemoryParameters F)
    (d) (i) (s)
    (S)
    (hV : ∀ g, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    ∑ t ∈ S,
      absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t =
      ∑ x ∈ S.attach.sigma (fun t : {t : P.MemoryState (J + F.ell) // t ∈ S} =>
        (Finset.univ : Finset (GhostSupportedChoiceAt s t.val))),
        ghostTransitionRowFactor F n r.rho d r.v i s
          (ghostSupportedChoiceAtTransition x.2) := by
  classical
  let τ : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) →
      Finset (GhostSupportedChoiceAt s t.val) := fun _ => Finset.univ
  calc
    _ =
        _ :=
      (Finset.sum_attach S
        (fun t =>
          absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t)).symm
    _ = ∑ t ∈ S.attach, ∑ c : GhostSupportedChoiceAt s t.val,
          ghostRowsChoiceTerm F n r.rho d r.v i s t.val c.1 := by
      grind [ghostRowTerm_eq_supportedChoiceSum]
    _ = _ := by
      simpa [τ] using
        Finset.sum_sigma' S.attach τ
          (fun t c => ghostRowsChoiceTerm F n r.rho d r.v i s t.val c.1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      classical
      have hc := x.2.2.1
      have htarget := ghostTransitionOfChoice_target s x.1.val x.2.2.2 x.2.1 hc
      have hweight := ghostChoiceWeight_ofChoice F P n r.rho i s x.1.val x.2.1 hc
      have hcount := ghostBirthCount_ofChoice s x.1.val x.2.1 hc
      change ghostRowsChoiceTerm F n r.rho d r.v i s x.1.val x.2.1 =
        ghostTransitionRowFactor F n r.rho d r.v i s
          (ghostTransitionOfChoice s x.1.val x.2.1 hc)
      rw [ghostTransitionRowFactor_eq_kernelWeight F P n r d i s hV hbase]
      unfold ghostRowsChoiceTerm
      grind

private theorem ghostReverseSupportedChoiceTerm_eq_transitionRevFactor (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i)
    {M : ℕ} (s t : P.MemoryState M)
    (hV : ∀ g, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (c : GhostSupportedChoiceAt s t) :
    ghostReversalFactor d s t *
      ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 =
    ghostTransitionRevFactor F n r.rho d r.v i s
      (ghostSupportedChoiceAtTransition c) := by
  classical
  have hc := c.2.1
  have hs := c.2.2
  have htarget := ghostTransitionOfChoice_target s t hs c.1 hc
  have hweight := ghostChoiceWeight_ofChoice F P n r.rho i s t c.1 hc
  have hcount := ghostBirthCount_ofChoice s t c.1 hc
  change ghostReversalFactor d s t *
      (|ghostChoiceWeight F n r.rho i c.1| * d ^ ghostBirthCount c.1 *
        P.memoryWeight r.v t) =
    ghostTransitionRevFactor F n r.rho d r.v i s
      (ghostTransitionOfChoice s t c.1 hc)
  rw [show ghostTransitionRevFactor F n r.rho d r.v i s (ghostTransitionOfChoice s t c.1 hc) = ghostReversalFactor d s (ghostTransitionTarget s (ghostTransitionOfChoice s t c.1 hc)) * |ghostChoiceWeight F n r.rho i (ghostTransitionAsChoice s (ghostTransitionOfChoice s t c.1 hc))| * d ^ ghostBirthCount (ghostTransitionAsChoice s (ghostTransitionOfChoice s t c.1 hc)) * P.memoryWeight r.v (ghostTransitionTarget s (ghostTransitionOfChoice s t c.1 hc)) by
      classical
      calc
        _ =
            ∏ g : P.BigGroup,
              (d * P.V g.val) ^ ((s.2.2 g).card -
                  (((ghostTransitionTarget s (ghostTransitionOfChoice s t c.1 hc)).2.2 g).card : ℤ)) *
                ghostGroupRowFactor F n r.rho d r.v i s g ((ghostTransitionOfChoice s t c.1 hc) g) := by
              unfold ghostTransitionRevFactor
              apply Finset.prod_congr rfl
              intro g hg
              grind [ghostGroupRevFactor_eq_reversal_mul_row]
        _ = (∏ g : P.BigGroup, (d * P.V g.val) ^
                ((s.2.2 g).card -
                  (((ghostTransitionTarget s (ghostTransitionOfChoice s t c.1 hc)).2.2 g).card : ℤ))) *
              ghostTransitionRowFactor F n r.rho d r.v i s (ghostTransitionOfChoice s t c.1 hc) := by
              rw [Finset.prod_mul_distrib]
              rfl
        _ = _ := rfl
        _ = _ := by
              exact congrArg (fun x => ghostReversalFactor d s
                (ghostTransitionTarget s (ghostTransitionOfChoice s t c.1 hc)) * x)
                (ghostTransitionRowFactor_eq_kernelWeight F P n r d i s hV hbase (ghostTransitionOfChoice s t c.1 hc))
        _ = _ := by ring]
  grind

end

section
variable {M : ℕ}

private theorem ghostTransitionOfChoice_injective_on_fixed_target (s t : P.MemoryState M)
    (c₁ c₂ : GhostChoice s t) (hc₁ : ghostChoiceValid c₁) (hc₂ : ghostChoiceValid c₂)
    (h : ghostTransitionOfChoice s t c₁ hc₁ = ghostTransitionOfChoice s t c₂ hc₂) :
    c₁ = c₂ := by
  classical
  rcases c₁ with ⟨del₁, ⟨b₁, p₁⟩⟩
  rcases c₂ with ⟨del₂, ⟨b₂, p₂⟩⟩
  have hpoint (g : P.BigGroup) := congrFun (show (fun g : P.BigGroup => ((⟨del₁ g, (hc₁ g).1⟩, (⟨(b₁ g).val, p₁ g⟩ : GhostBirthBatch g)) : GhostGroupTransition s g)) = fun g => ((⟨del₂ g, (hc₂ g).1⟩, (⟨(b₂ g).val, p₂ g⟩ : GhostBirthBatch g)) : GhostGroupTransition s g) by
      change (fun g : P.BigGroup => (ghostTransitionOfChoice s t (del₁, ⟨b₁, p₁⟩) hc₁) g) =
        fun g : P.BigGroup => (ghostTransitionOfChoice s t (del₂, ⟨b₂, p₂⟩) hc₂) g
      exact h) g
  have hdel : del₁ = del₂ := by
    grind
  cases show b₁ = b₂ by grind
  have hp : p₁ = p₂ := by
    grind
  grind

private theorem ghostSupportedChoiceAtTransition_injective_on_sigma (S : Finset (P.MemoryState M)) (s : P.MemoryState M) :
    Function.Injective (fun e : Σ t : (↑S : Type), GhostSupportedChoiceAt s t.val =>
      ghostSupportedChoiceAtTransition e.2) := by
  classical
  intro x y h
  rcases x with ⟨tx, cx⟩
  rcases y with ⟨ty, cy⟩
  have htx : tx.val =
      ghostTransitionTarget s (ghostSupportedChoiceAtTransition cx) := (ghostTransitionOfChoice_target s tx.val cx.2.2 cx.1 cx.2.1).symm
  have hty : ghostTransitionTarget s (ghostSupportedChoiceAtTransition cy) = ty.val :=
    ghostTransitionOfChoice_target s ty.val cy.2.2 cy.1 cy.2.1
  cases show tx = ty from Subtype.ext (by grind)
  have hchoice : cx.1 = cy.1 := by
    apply ghostTransitionOfChoice_injective_on_fixed_target s tx.val cx.1 cy.1
      cx.2.1 cy.2.1
    simpa [ghostSupportedChoiceAtTransition, ghostSupportedChoiceAtPackage,
      ghostSupportedChoiceTransition] using h
  grind

end

section
variable (F : FixedData) (P : PrimeGroups)

section
variable (n : ℕ) (r : MemoryParameters F) (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M)
include hd

section
variable (g : P.BigGroup) (hV : 0 < P.V g.val ∧ P.V g.val ≤ F.vMax) (hbase : ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
include hV hbase

private theorem ghostGroupRowFactor_nonneg :
    ∀ c,
      0 ≤ ghostGroupRowFactor F n r.rho d r.v i s g c := by
  classical
  intro c
  have hEta : 0 < eta F n i := eta_pos F n i
  unfold ghostGroupRowFactor
  dsimp
  apply mul_nonneg
  · positivity [visitQ_pos F n i, eta_pos F n i, r.rho_pos, r.v_gt]
  · apply mul_nonneg
    · exact div_nonneg (pow_nonneg (by positivity [eta_pos F n i, hV.1, show 0 < d by grind, r.v_gt, r.rho_pos]) _)
        (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun j _ => (show ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p by
        intro p
        have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property))
        unfold tiltedMu
        exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV.1 hp) (hbase p)))) _

private theorem ghostGroupRevFactor_nonneg :
    ∀ c,
      0 ≤ ghostGroupRevFactor F n r.rho d r.v i s g c := by
  classical
  intro c
  have hEta : 0 < eta F n i := eta_pos F n i
  unfold ghostGroupRevFactor
  dsimp
  apply mul_nonneg
  · positivity [visitQ_pos F n i, eta_pos F n i, r.rho_pos, r.v_gt, hV.1, show 0 < d by grind]
  · apply mul_nonneg
    · exact div_nonneg (pow_nonneg (by positivity [eta_pos F n i, r.v_gt, r.rho_pos]) _)
        (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun j _ => (show ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p by
        intro p
        have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property))
        unfold tiltedMu
        exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV.1 hp) (hbase p)))) _

end

private theorem ghostTransitionRevFactor_summable_bound
    (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup,
      ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2) :
    Summable (fun c => ghostTransitionRevFactor F n r.rho d r.v i s c) ∧
    ∑' c : GhostTransition s, ghostTransitionRevFactor F n r.rho d r.v i s c ≤
      Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card *
        P.memoryWeight r.v s := by
  classical
  let E : ℝ := Real.exp (4 * max 1 F.vMax * r.v / r.rho)
  have hlocalSummable : ∀ g : P.BigGroup,
      Summable (fun c : GhostGroupTransition s g =>
        ghostGroupRevFactor F n r.rho d r.v i s g c) := by
    intro g
    exact (ghostGroupRevFactor_summable_bound F P n r d hd i s g
      (hV g.val) (hbase g) (hmu g)).1
  have hlocalBound : ∀ g : P.BigGroup,
      ∑' c : GhostGroupTransition s g,
        ghostGroupRevFactor F n r.rho d r.v i s g c ≤
        r.v ^ (s.2.2 g).card * E := by
    intro g
    simpa [E] using (ghostGroupRevFactor_summable_bound F P n r d hd i s g
      (hV g.val) (hbase g) (hmu g)).2
  have hnonneg : ∀ g : P.BigGroup, ∀ c : GhostGroupTransition s g,
      0 ≤ ghostGroupRevFactor F n r.rho d r.v i s g c := by
    intro g c
    exact ghostGroupRevFactor_nonneg F P n r d hd i s g
      (hV g.val) (hbase g) c
  have hPi := piProdTsum (fun g : P.BigGroup => GhostGroupTransition s g)
    (fun g c => ghostGroupRevFactor F n r.rho d r.v i s g c) hnonneg hlocalSummable
  have hprod :
      ∏ g : P.BigGroup,
        ∑' c : GhostGroupTransition s g, ghostGroupRevFactor F n r.rho d r.v i s g c ≤
      ∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E := by
    apply Finset.prod_le_prod₀
    · intro g hg
      apply tsum_nonneg
      exact hnonneg g
    grind
  have hcard : Fintype.card P.BigGroup = P.bigGroups.card := by
    let e : P.BigGroup ≃ (↑P.bigGroups : Type) :=
      Equiv.subtypeEquivRight (fun g : P.Group => by
        simp [PrimeGroups.bigGroups])
    calc
      Fintype.card P.BigGroup = Fintype.card (↑P.bigGroups : Type) := Fintype.card_congr e
      _ = P.bigGroups.card := Fintype.card_coe P.bigGroups
  have hprodEq :
      ∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E =
        E ^ P.bigGroups.card * P.memoryWeight r.v s := by
    calc
      ∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E =
          (∏ g : P.BigGroup, r.v ^ (s.2.2 g).card) *
            ∏ g : P.BigGroup, E := Finset.prod_mul_distrib
      _ = r.v ^ (∑ g : P.BigGroup, (s.2.2 g).card) *
            E ^ Fintype.card P.BigGroup := by
              rw [Finset.prod_pow_eq_pow_sum]
              simp
      _ = E ^ P.bigGroups.card * P.memoryWeight r.v s := by
              rw [hcard]
              simp [PrimeGroups.memoryWeight, PrimeGroups.memorySize]
              ring
  constructor
  · simpa [ghostTransitionRevFactor] using hPi.1
  · have hsum :
        ∑' c : GhostTransition s, ghostTransitionRevFactor F n r.rho d r.v i s c =
          ∏ g : P.BigGroup, ∑' c : GhostGroupTransition s g,
            ghostGroupRevFactor F n r.rho d r.v i s g c := by
      simpa [ghostTransitionRevFactor] using hPi.2
    linarith

end

private theorem ghostRows_reversed_bound (J n) (r : MemoryParameters F)
    (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup,
      ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (d) (hd : d = 1 ∨ d = 2) (i)
    (s) :
    Summable (fun t => ghostReversalFactor d s t *
      absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ∧
    ∑' t, ghostReversalFactor d s t *
      absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t ≤
      Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card *
        P.memoryWeight r.v s := by
  classical
  have hglobal := ghostTransitionRevFactor_summable_bound F P n r d hd i s hV hbase hmu
  have hdpos : 0 < d := by grind
  have hrow0 : ∀ t : P.MemoryState (J + F.ell),
      0 ≤ ghostReversalFactor d s t *
        absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t := by
    intro t
    calc
      0 ≤ _ :=
        mul_nonneg (show 0 ≤ ghostReversalFactor d s t by
            unfold ghostReversalFactor
            apply Finset.prod_nonneg
            intro g hg
            have hbasePos : 0 < d * P.V g.val := mul_pos hdpos (hV g.val).1
            positivity) ((show ∀ t : P.MemoryState (J + F.ell), 0 ≤ absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t by
            intro t
            by_cases hsides : s.1 = t.1 ∧ s.2.1 = t.2.1
            · simp only [absoluteScaledMemoryGhostKernel, ite_eq_left hsides]
              apply mul_nonneg
              · positivity
              · exact pow_nonneg (le_trans (by norm_num) r.v_gt.le) _
            · simp [absoluteScaledMemoryGhostKernel, hsides]) t)
      _ = _ := by ring
  have hpartial : ∀ S : Finset (P.MemoryState (J + F.ell)),
      ∑ t ∈ S, ghostReversalFactor d s t *
        absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t ≤
        Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card *
          P.memoryWeight r.v s := by
    intro S
    let τ : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) →
        Finset (GhostSupportedChoiceAt s t.val) := fun _ => Finset.univ
    let U := S.attach.sigma τ
    let mapRaw : (x : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) ×
        GhostSupportedChoiceAt s t.val) → GhostTransition s :=
      fun x => ghostSupportedChoiceAtTransition x.2
    let mapU : (x : U) → GhostTransition s := fun x => mapRaw x.1
    have hsource : Summable (fun x =>
        ghostTransitionRevFactor F n r.rho d r.v i s (mapU x)) :=
      summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
    calc
      _ =
        _ := by
            calc
              ∑ t ∈ S, ghostReversalFactor d s t *
                  absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t =
                  ∑ t ∈ S, ghostReversalFactor d s t *
                    (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) := by
                      ring
              _ = ∑ t ∈ S, ∑ c : GhostSupportedChoiceAt s t,
                    ghostReversalFactor d s t *
                      ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 := by
                      apply Finset.sum_congr rfl
                      intro t ht
                      rw [ghostRowTerm_eq_supportedChoiceSum F P J n r d i s t]
                      exact Finset.mul_sum Finset.univ
                        (fun c : GhostSupportedChoiceAt s t =>
                          ghostRowsChoiceTerm F n r.rho d r.v i s t c.1)
                        (ghostReversalFactor d s t)
              _ = ∑ t ∈ S.attach, ∑ c : GhostSupportedChoiceAt s t.val,
                    ghostReversalFactor d s t.val *
                      ghostRowsChoiceTerm F n r.rho d r.v i s t.val c.1 := by
                      exact (Finset.sum_attach S (fun t =>
                        ∑ c : GhostSupportedChoiceAt s t,
                          ghostReversalFactor d s t *
                            ghostRowsChoiceTerm F n r.rho d r.v i s t c.1)).symm
              _ = ∑ x ∈ U, ghostReversalFactor d s x.1.val *
                    ghostRowsChoiceTerm F n r.rho d r.v i s x.1.val x.2.1 := by
                      simpa [U, τ] using
                        Finset.sum_sigma' S.attach τ
                          (fun t c => ghostReversalFactor d s t.val *
                            ghostRowsChoiceTerm F n r.rho d r.v i s t.val c.1)
              _ = ∑ x ∈ U, ghostTransitionRevFactor F n r.rho d r.v i s (mapRaw x) := by
                      apply Finset.sum_congr rfl
                      intro x hx
                      exact ghostReverseSupportedChoiceTerm_eq_transitionRevFactor
                        F P n r d hd i s x.1.val (fun g => (hV g).1) hbase x.2
      _ = _ := by
        simpa [mapU] using (Finset.tsum_subtype U (fun x =>
          ghostTransitionRevFactor F n r.rho d r.v i s (mapRaw x))).symm
      _ ≤ _ := show ∑' x : U, ghostTransitionRevFactor F n r.rho d r.v i s (mapU x) ≤ ∑' c : GhostTransition s, ghostTransitionRevFactor F n r.rho d r.v i s c by
          exact hsource.tsum_le_tsum_of_inj mapU (by
              intro x y h
              apply Subtype.ext
              exact (ghostSupportedChoiceAtTransition_injective_on_sigma S s) h)
            (fun c hc => (show ∀ c : GhostTransition s, 0 ≤ ghostTransitionRevFactor F n r.rho d r.v i s c by
                intro c
                unfold ghostTransitionRevFactor
                apply Finset.prod_nonneg
                intro g hg
                exact ghostGroupRevFactor_nonneg F P n r d hd i s g
                  (hV g.val) (hbase g) _) c) (fun x => le_rfl) hglobal.1
      _ ≤ _ := hglobal.2
  exact ⟨summable_of_sum_le hrow0 hpartial,
    Real.tsum_le_of_sum_le hrow0 hpartial⟩

end

theorem GhostRowsTask_proof : GhostRowsTask := by
  intro F P J n r hV hbase hmu d hd i s
  have hforward := show Summable (fun t => absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ∧ ∑' t, absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t ≤ Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card * P.memoryWeight r.v s by
      classical
      have hglobal := show Summable (fun c : GhostTransition s => ghostTransitionRowFactor F n r.rho d r.v i s c) ∧ ∑' c : GhostTransition s, ghostTransitionRowFactor F n r.rho d r.v i s c ≤ Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card * P.memoryWeight r.v s by
          classical
          let E : ℝ := Real.exp (4 * max 1 F.vMax * r.v / r.rho)
          have hlocalBound : ∀ g : P.BigGroup,
              ∑' c : GhostGroupTransition s g,
                ghostGroupRowFactor F n r.rho d r.v i s g c ≤
                r.v ^ (s.2.2 g).card * E := by
            intro g
            simpa [E] using (ghostGroupRowFactor_summable_bound F P n r d hd i s g
              (hV g.val) (hbase g) (hmu g)).2
          have hnonneg : ∀ g : P.BigGroup, ∀ c : GhostGroupTransition s g,
              0 ≤ ghostGroupRowFactor F n r.rho d r.v i s g c := by
            intro g c
            exact ghostGroupRowFactor_nonneg F P n r d hd i s g
              (hV g.val) (hbase g) c
          have hPi := piProdTsum _
            (fun g c => ghostGroupRowFactor F n r.rho d r.v i s g c) hnonneg (by
                intro g
                exact (ghostGroupRowFactor_summable_bound F P n r d hd i s g
                  (hV g.val) (hbase g) (hmu g)).1)
          have hprod :
              ∏ g : P.BigGroup,
                ∑' c : GhostGroupTransition s g, ghostGroupRowFactor F n r.rho d r.v i s g c ≤
              ∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E := by
            apply Finset.prod_le_prod₀
            · intro g hg
              apply tsum_nonneg
              exact hnonneg g
            grind
          have hprodEq :
              ∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E =
                E ^ P.bigGroups.card * P.memoryWeight r.v s := by
            calc
              ∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E =
                  (∏ g : P.BigGroup, r.v ^ (s.2.2 g).card) *
                    ∏ g : P.BigGroup, E := Finset.prod_mul_distrib
              _ = r.v ^ (∑ g : P.BigGroup, (s.2.2 g).card) *
                    E ^ Fintype.card P.BigGroup := by
                      rw [Finset.prod_pow_eq_pow_sum]
                      simp
              _ = E ^ P.bigGroups.card * P.memoryWeight r.v s := by
                      rw [show Fintype.card P.BigGroup = P.bigGroups.card by
                          let e : P.BigGroup ≃ ↑P.bigGroups :=
                            Equiv.subtypeEquivRight (fun g => by
                              simp [PrimeGroups.bigGroups])
                          calc
                            _ = _ := Fintype.card_congr e
                            _ = P.bigGroups.card := Fintype.card_coe P.bigGroups]
                      simp [PrimeGroups.memoryWeight, PrimeGroups.memorySize]
                      ring
          constructor
          · simpa [ghostTransitionRowFactor] using hPi.1
          · have hsum :
                ∑' c : GhostTransition s, ghostTransitionRowFactor F n r.rho d r.v i s c =
                  ∏ g : P.BigGroup, ∑' c : GhostGroupTransition s g,
                    ghostGroupRowFactor F n r.rho d r.v i s g c := by
              simpa [ghostTransitionRowFactor] using hPi.2
            linarith
      have hdpos : 0 < d := by grind
      have hrow0 : ∀ t : P.MemoryState (J + F.ell),
          0 ≤ absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t := by
        intro t
        by_cases hsides : s.1 = t.1 ∧ s.2.1 = t.2.1
        · simp only [absoluteScaledMemoryGhostKernel, ite_eq_left hsides]
          apply mul_nonneg
          · positivity
          · exact pow_nonneg (le_trans (by norm_num) r.v_gt.le) _
        · simp [absoluteScaledMemoryGhostKernel, hsides]
      have hpartial : ∀ S : Finset (P.MemoryState (J + F.ell)),
          ∑ t ∈ S, absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
            P.memoryWeight r.v t ≤
            Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card *
              P.memoryWeight r.v s := by
        intro S
        let τ : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) →
            Finset (GhostSupportedChoiceAt s t.val) := fun _ => Finset.univ
        let U := S.attach.sigma τ
        let mapRaw : (x : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) ×
            GhostSupportedChoiceAt s t.val) → GhostTransition s :=
          fun x => ghostSupportedChoiceAtTransition x.2
        let mapU : (x : U) → GhostTransition s := fun x => mapRaw x.1
        calc
          _ =
            _ := by
                simpa [U, τ, mapRaw, mapU] using
                  ghostRowsPartial_eq_transitionPartial F P J n r d i s S
                    (fun g => (hV g).1) (fun g p => hbase g p)
          _ = _ := by
            simpa [mapU] using (Finset.tsum_subtype U (fun x =>
              ghostTransitionRowFactor F n r.rho d r.v i s (mapRaw x))).symm
          _ ≤ _ := show ∑' x : U, ghostTransitionRowFactor F n r.rho d r.v i s (mapU x) ≤ ∑' c : GhostTransition s, ghostTransitionRowFactor F n r.rho d r.v i s c by
              exact (summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))).tsum_le_tsum_of_inj mapU (by
                  intro x y h
                  apply Subtype.ext
                  exact (ghostSupportedChoiceAtTransition_injective_on_sigma S s) h)
                (fun c hc => (show ∀ c : GhostTransition s, 0 ≤ ghostTransitionRowFactor F n r.rho d r.v i s c by intro c
                                                                                                                  classical
                                                                                                                  unfold ghostTransitionRowFactor
                                                                                                                  apply Finset.prod_nonneg
                                                                                                                  intro g hg
                                                                                                                  exact ghostGroupRowFactor_nonneg F P n r d hd i s g (hV g.val) (hbase g) _) c) (fun x => le_rfl) hglobal.1
          _ ≤ _ := hglobal.2
      exact ⟨summable_of_sum_le hrow0 hpartial,
        Real.tsum_le_of_sum_le hrow0 hpartial⟩
  have hreverse := ghostRows_reversed_bound F P J n r hV hbase hmu d hd i s
  grind
