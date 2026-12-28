module

public import Erdos821.S2.MemoryTailTask
public import Erdos821.P3Tail.PathBound
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star

/-! The doubled-ghost memory tail estimate on the literal cutoff tail.

An omitted valid history has `B < totalGhostBirths + n*M*#Big`, so its weight norm is at
most `2^(n*M*#Big - B)` times the weight with every original ghost birth doubled. Summing
the doubled weights over any finite set of valid histories is controlled by expanding the
local choices for a fixed state path and then eliminating the state path chronologically
with the explicit row bounds. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Tail

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- The local doubled absolute ghost factor of one choice. -/
def ghostTerm (F) (n) (rho) (i) {M }
    {s t : P.MemoryState M} (c : GhostChoice s t)  :=
  if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * 2 ^ ghostBirthCount c
  else 0

/-- The local absolute edge factor of one choice, including the symmetry factor. -/
def edgeTerm (A : Model F P J m) (n) (rho theta) (i)
    (s t) (c)  :=
  if edgeChoiceValid A .all i s t c then
    edgeSymmetryFactor P (J + F.ell) * ‖edgeChoiceCoefficient A n rho theta i s t c‖
  else 0

theorem ghostKernel_nonneg (F : FixedData) (J n) (rho) (i)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ absoluteScaledMemoryGhostKernel F J n rho 2 i s t := by
  unfold absoluteScaledMemoryGhostKernel
  split_ifs
  · exact Finset.sum_nonneg fun c _ => by positivity
  · exact le_rfl

theorem edgeKernel_nonneg (A : Model F P J m) (n) (rho theta) (i)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ absoluteMemoryEdgeKernel A n rho theta i .all s t := by
  unfold absoluteMemoryEdgeKernel
  apply mul_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell))
  exact Finset.sum_nonneg fun c _ => by positivity

section
variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

section
variable (rho theta : ℝ)

/-- The absolute history weight with every original ghost birth multiplied by 2. -/
def doubledWeight  :=
  |P.memoryMass F J n (H.before 0)| * (∏ i, ghostTerm F n rho i (H.ghost i)) *
    ∏ i, edgeTerm A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i)

theorem norm_weight_mul_pow (hH : H.Valid) :
    ‖H.Weight rho theta‖ * 2 ^ H.totalGhostBirths = doubledWeight H rho theta := by
  simp only [doubledWeight, show ∀ i, ghostTerm F n rho i (H.ghost i) = |ghostChoiceWeight F n rho i (H.ghost i)| * 2 ^ ghostBirthCount (H.ghost i) from fun i => ite_eq_left (hH.2.2.1 i).2.2, show ∀ i, edgeTerm A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i) = edgeSymmetryFactor P (J + F.ell) * ‖edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i)‖ from fun i => ite_eq_left (hH.2.2.2 i), MemoryHistory.Weight, MemoryHistory.totalGhostBirths,
    norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell)), Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  ring

/-- The cutoff tail bound for one omitted valid history. -/
theorem tail_norm_le
    (B) (hH : H.Valid) (htail : ¬ H.Truncated B) :
    ‖H.Weight rho theta‖ ≤
      2 ^ ((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) - (B : ℤ)) *
        doubledWeight H rho theta := by
  have hlt := H.tail_requires_births B hH htail
  have hz : B < H.totalGhostBirths +
      ((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) := by
    exact_mod_cast hlt
  rw [← norm_weight_mul_pow H rho theta hH]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) -
      (B : ℤ)) * (2 : ℝ) ^ H.totalGhostBirths := by
    rw [← zpow_natCast (2 : ℝ) H.totalGhostBirths, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    apply one_le_zpow₀ (by norm_num)
    linarith
  calc _ = _ := (mul_one _).symm
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

end

/-- The sequence of `(before, after)` ghost states. -/
def statePath  :=
  fun i => (H.before i, H.after i)

end

variable (A : Model F P J m) (n : ℕ)

/-- The initial boundary states of valid histories have empty memory. -/
theorem start_sum_le (T)
    (hT : ∀ s ∈ T, ∀ g, s.2.2 g = 0) :
    ∑ s ∈ T, |P.memoryMass F J n s| ≤ initialMemoryBoundaryMass A n := by
  let emb : P.SmallResidues × P.Labels (J + F.ell) → P.MemoryState (J + F.ell) :=
    fun p => (p.1, p.2, fun _ => 0)
  calc _
      ≤ _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (show T ⊆ Finset.univ.image emb by
            intro s hs
            rw [Finset.mem_image]
            exact ⟨(s.1, s.2.1), Finset.mem_univ _,
              Prod.ext rfl (Prod.ext rfl (funext fun g => (hT s hs g).symm))⟩) fun _ _ _ => abs_nonneg _
    _ = _ := Finset.sum_image fun p _ q _ h => (show Function.Injective emb by
        intro p q h
        grind) h
    _ = _ := by
        rw [Fintype.sum_prod_type]
        rfl

/-- A stronger finite-subset form: any finite set of valid histories has total doubled
absolute weight at most `CG^(n+1) * CE^n * initialMemoryBoundaryMass`. -/
theorem finite_doubled_sum_le (rho theta v CG CE)
    (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ i s,
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t *
        P.memoryWeight v t) ∧
      ∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t *
        P.memoryWeight v t ≤ CG * P.memoryWeight v s)
    (hE : ∀ i s,
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t *
        P.memoryWeight v t) ∧
      ∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t *
        P.memoryWeight v t ≤ CE * P.memoryWeight v s)
    (S : Finset (MemoryHistory A n)) (hS : ∀ H ∈ S, H.Valid) :
    ∑ H ∈ S, doubledWeight H rho theta ≤
      CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n := by
  let G : Fin (n + 1) → P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ :=
    absoluteScaledMemoryGhostKernel F J n rho 2
  let E : Fin n → P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ :=
    fun i => absoluteMemoryEdgeKernel A n rho theta i .all
  let w := P.memoryWeight (M := J + F.ell) v
  have hw0 : ∀ t, 0 ≤ w t := fun t => pow_nonneg (by linarith) _
  let Z := S.image statePath
  let St := Z.image (fun z => (z 0).1)
  have hempty : ∀ s ∈ St, ∀ g, s.2.2 g = 0 := by
    intro s hs g
    obtain ⟨H, hH, rfl⟩ := (show ∀ s ∈ St, ∃ H ∈ S, H.before 0 = s by
        intro s hs
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨H, hH, rfl⟩) s hs
    exact (hS H hH).1 g
  have hw1 : ∀ s ∈ St, w s = 1 := by
    intro s hs
    simp [w, PrimeGroups.memoryWeight, show P.memorySize s = 0 by simp [PrimeGroups.memorySize, hempty s hs]]
  calc _
      = _ :=
        (Finset.sum_fiberwise_of_maps_to (fun H hH => Finset.mem_image_of_mem statePath hH) _).symm
    _ ≤ ∑ z ∈ Z, |P.memoryMass F J n (z 0).1| * pathWeight w n G E z := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨H0, hH0, rfl⟩ := Finset.mem_image.1 hz
        have hH0 := (hS H0 hH0)
        let : Fintype ((i : Fin (n + 1)) → GhostChoice (H0.before i) (H0.after i)) := Pi.instFintype
        let : Fintype ((i : Fin n) → EdgeChoice A (H0.after i.castSucc)) := Pi.instFintype
        let : Fintype (((i : Fin (n + 1)) → GhostChoice (H0.before i) (H0.after i)) ×
            ((i : Fin n) → EdgeChoice A (H0.after i.castSucc))) := instFintypeProd _ _
        let mk : ((i : Fin (n + 1)) → GhostChoice (H0.before i) (H0.after i)) ×
            ((i : Fin n) → EdgeChoice A (H0.after i.castSucc)) → MemoryHistory A n :=
          fun c => ⟨H0.before, H0.after, c.1, c.2⟩
        have h1 : ∑ c1 : (i : Fin (n + 1)) → GhostChoice (H0.before i) (H0.after i),
            ∏ i, ghostTerm F n rho i (c1 i) =
            ∏ i, absoluteScaledMemoryGhostKernel F J n rho 2 i (H0.before i) (H0.after i) := by
          rw [← Fintype.prod_sum (fun i c => ghostTerm F n rho i c)]
          exact Finset.prod_congr rfl fun i _ => by
              simp only [absoluteScaledMemoryGhostKernel, ite_eq_left ((show ∀ i, (H0.before i).1 = (H0.after i).1 ∧ (H0.before i).2.1 = (H0.after i).2.1 from fun i => ⟨(hH0.2.2.1 i).1, (hH0.2.2.1 i).2.1⟩) i)]
              rfl
        have h2 : ∑ c2 : (i : Fin n) → EdgeChoice A (H0.after i.castSucc),
            ∏ i, edgeTerm A n rho theta i (H0.after i.castSucc) (H0.before i.succ) (c2 i) =
            ∏ i : Fin n, absoluteMemoryEdgeKernel A n rho theta i .all
              (H0.after i.castSucc) (H0.before i.succ) := by
          rw [← Fintype.prod_sum (fun i c =>
            edgeTerm A n rho theta i (H0.after i.castSucc) (H0.before i.succ) c)]
          exact Finset.prod_congr rfl fun i _ => by
              unfold absoluteMemoryEdgeKernel
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro c _
              unfold edgeTerm
              simp
        calc _
            ≤ _ :=
              Finset.sum_le_sum_of_subset_of_nonneg (show S.filter (fun H => statePath H = statePath H0) ⊆ Finset.univ.image mk by
                  intro H hH
                  have hp := (Finset.mem_filter.1 hH).2
                  have hb : H.before = H0.before := funext fun i => congrArg Prod.fst (congrFun hp i)
                  have ha : H.after = H0.after := funext fun i => congrArg Prod.snd (congrFun hp i)
                  rw [Finset.mem_image]
                  obtain ⟨b, a, g, e⟩ := H
                  simp only at hb ha
                  subst hb
                  subst ha
                  exact ⟨(g, e), Finset.mem_univ _, rfl⟩) fun H _ _ => by
                      unfold doubledWeight
                      apply mul_nonneg (mul_nonneg (abs_nonneg _)
                        (Finset.prod_nonneg fun i _ => by
                            unfold ghostTerm
                            positivity))
                      exact Finset.prod_nonneg fun i _ => by
                          unfold edgeTerm
                          split_ifs
                          · exact mul_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell)) (norm_nonneg _)
                          · exact le_rfl
          _ = _ :=
              Finset.sum_image fun c _ c' _ h => (show Function.Injective mk by
                  intro c c' h
                  grind) h
          _ = |P.memoryMass F J n (H0.before 0)| *
                ((∑ c1 : (i : Fin (n + 1)) → GhostChoice (H0.before i) (H0.after i),
                  ∏ i, ghostTerm F n rho i (c1 i)) *
                ∑ c2 : (i : Fin n) → EdgeChoice A (H0.after i.castSucc),
                  ∏ i, edgeTerm A n rho theta i (H0.after i.castSucc) (H0.before i.succ) (c2 i)) := by
              rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
              simp only [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro c1 _
              apply Finset.sum_congr rfl
              intro c2 _
              simp only [doubledWeight, mk]
              ring
          _ = |P.memoryMass F J n (H0.before 0)| *
                ((∏ i, absoluteScaledMemoryGhostKernel F J n rho 2 i (H0.before i) (H0.after i)) *
                ∏ i : Fin n, absoluteMemoryEdgeKernel A n rho theta i .all
                  (H0.after i.castSucc) (H0.before i.succ)) := by
              grind
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              calc _ = _ := (mul_one _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hv) (mul_nonneg (Finset.prod_nonneg fun i _ => ghostKernel_nonneg F J n rho i _ _) (Finset.prod_nonneg fun i _ => edgeKernel_nonneg A n rho theta i _ _))
          _ = _ := rfl
    _ = ∑ s ∈ St, ∑ z ∈ Z.filter (fun z => (z 0).1 = s),
          |P.memoryMass F J n (z 0).1| * pathWeight w n G E z :=
        (Finset.sum_fiberwise_of_maps_to
          (fun z hz => Finset.mem_image_of_mem (fun z => (z 0).1) hz) _).symm
    _ = ∑ s ∈ St, |P.memoryMass F J n s| *
          ∑ z ∈ Z.filter (fun z => (z 0).1 = s), pathWeight w n G E z := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        grind
    _ ≤ ∑ s ∈ St, |P.memoryMass F J n s| * (CG ^ (n + 1) * CE ^ n * w s) := by
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact path_bound w hw0 CG CE hCG hCE n G E
          (fun i => ghostKernel_nonneg F J n rho i) (fun i => edgeKernel_nonneg A n rho theta i)
          hG hE _ s (fun z hz => (Finset.mem_filter.1 hz).2)
    _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        grind
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (start_sum_le A n St hempty) (by positivity)

end Erdos821.P3Tail

open Erdos821.Blueprint.Graph Erdos821.S2Core Erdos821.P3Tail in
theorem Erdos821.S2Core.MemoryTailTask_proof : Erdos821.S2Core.MemoryTailTask := by
  intro F P J m n A rho v theta CG CE hv hCG hCE hG hE B
  have h0 : Set.Finite {H : MemoryHistory A n | H.Valid ∧ H.DistinctBirths} :=
    @Set.toFinite (MemoryHistory A n) {H | H.Valid ∧ H.DistinctBirths}
      (MemoryHistory.valid_distinct_finite A n)
  have hfin : Set.Finite
      {H : MemoryHistory A n | H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B} :=
    h0.subset fun H hH => ⟨hH.1, hH.2.1⟩
  rw [tsum_eq_sum (s := hfin.toFinset) (fun H hH => by
    rw [Set.Finite.mem_toFinset] at hH
    exact ite_eq_right hH)]
  calc _
      = _ :=
        Finset.sum_congr rfl fun H hH => ite_eq_left (hfin.mem_toFinset.1 hH)
    _ ≤ _ :=
        Finset.sum_le_sum fun H hH =>
          tail_norm_le H rho theta B (hfin.mem_toFinset.1 hH).1 (hfin.mem_toFinset.1 hH).2.2
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (finite_doubled_sum_le A n rho theta v CG CE hv hCG hCE hG hE
          hfin.toFinset fun H hH => (hfin.mem_toFinset.1 hH).1) (by positivity)
    _ = _ := by ring
