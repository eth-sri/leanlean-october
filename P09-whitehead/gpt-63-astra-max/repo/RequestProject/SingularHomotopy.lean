module

public import RequestProject.Subdivision

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped Classical

namespace FiniteChains.SingularPrism

section

open CategoryTheory

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Vertex maps for the standard triangulation of a prism -/

def cut (i : ℕ) {m : ℕ} (j : Fin m) : Fin 2 := if j.val ≤ i then 0 else 1

theorem cut_left {n : ℕ} (i : Fin (n + 1)) j (h : j ≤ i.castSucc) :
    cut i.succ.val ∘ j.castSucc.succAbove = (cut i.val) := by
  funext k
  have hh := h
  simp only [Function.comp_apply, cut, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.val_succ]
  grind

theorem cut_right {n : ℕ} (i : Fin (n + 1)) j (h : i.castSucc < j) :
    cut i.castSucc.val ∘ j.succ.succAbove = (cut i.val) := by
  funext k
  have hh := h
  have hv : (j.succ.succAbove k).val = if k.val < j.val + 1 then k.val else k.val + 1 := by
    by_cases hk : k.val < j.val + 1 <;> simp_all [Fin.succAbove_of_castSucc_lt, if_pos, Fin.succAbove_of_le_castSucc, if_neg]
  grind [cut]

theorem cut_middle {n : ℕ} (i : Fin n) :
    cut i.succ.val ∘ i.succ.castSucc.succAbove =
      (cut i.castSucc.val ∘ i.succ.castSucc.succAbove) := by
  funext k
  simp only [Function.comp_apply, cut, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.val_succ]
  grind

theorem cut_first n :
    cut 0 ∘ (0 : Fin (n + 2)).succAbove = (fun _ : Fin (n + 1) => 1) := rfl

theorem cut_last n :
    cut n ∘ (Fin.last (n + 1)).succAbove = (fun _ : Fin (n + 1) => 0) := by
  funext k
  simp only [Function.comp_apply, Fin.succAbove_last, cut, Fin.val_castSucc]
  exact if_pos (Nat.le_of_lt_succ k.isLt)

theorem base_left {n : ℕ} (i : Fin (n + 1)) j (h : j ≤ i.castSucc) :
    i.succ.predAbove ∘ j.castSucc.succAbove = j.succAbove ∘ i.predAbove := by
  funext k
  exact congrArg (fun f : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk (n + 1) => f k)
    (SimplexCategory.δ_comp_σ_of_le h)

theorem base_right {n : ℕ} (i : Fin (n + 1)) j (h : i.castSucc < j) :
    i.castSucc.predAbove ∘ j.succ.succAbove = j.succAbove ∘ i.predAbove := by
  funext k
  exact congrArg (fun f : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk (n + 1) => f k)
    (SimplexCategory.δ_comp_σ_of_gt h)

theorem base_same {n : ℕ} (i : Fin (n + 1)) :
    i.predAbove ∘ i.castSucc.succAbove = id := by
  funext k <;> simp_all

theorem base_next {n : ℕ} (i : Fin (n + 1)) :
    i.predAbove ∘ i.succ.succAbove = id := by
  funext k
  exact congrArg (fun f : SimplexCategory.mk n ⟶ SimplexCategory.mk n => f k)
    SimplexCategory.δ_comp_σ_succ

end

section

open Set Topology TopologicalSingular

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Continuous prism simplices and all their face identities -/

theorem stdMap_const {m n : ℕ} (b : Fin n) (z : stdSimplex ℝ (Fin m)) :
    stdSimplex.map (fun _ : Fin m => b) z = stdSimplex.vertex b := by
  apply Subtype.ext
  funext j
  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  by_cases h : b = j <;> simp_all

def prismMap {n : ℕ} (i : Fin (n + 1)) : C(Domain (n + 1), unitInterval × Domain n) :=
  ⟨fun z => (stdSimplexHomeomorphUnitInterval (stdSimplex.map (cut i.val) z),
      stdSimplex.map i.predAbove z),
    (stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map _)).prodMk
      (stdSimplex.continuous_map _)⟩

theorem prismMap_left {n : ℕ} i j (h : j ≤ i.castSucc)
    (z : Domain (n + 1)) :
    prismMap i.succ (stdSimplex.map j.castSucc.succAbove z) =
      ((prismMap i z).1, stdSimplex.map j.succAbove (prismMap i z).2) := by
  simp only [prismMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply]
  rw [cut_left i j h, base_left i j h]

theorem prismMap_right {n : ℕ} i j (h : i.castSucc < j)
    (z : Domain (n + 1)) :
    prismMap i.castSucc (stdSimplex.map j.succ.succAbove z) =
      ((prismMap i z).1, stdSimplex.map j.succAbove (prismMap i z).2) := by
  simp only [prismMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply]
  rw [cut_right i j h, base_right i j h]

theorem prismMap_middle {n : ℕ} (i : Fin n) (z : Domain n) :
    prismMap i.castSucc (stdSimplex.map i.succ.castSucc.succAbove z) =
      prismMap i.succ (stdSimplex.map i.succ.castSucc.succAbove z) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply]
    rw [cut_middle]
  · change stdSimplex.map i.castSucc.predAbove (stdSimplex.map i.succ.castSucc.succAbove z) =
      stdSimplex.map i.succ.predAbove (stdSimplex.map i.succ.castSucc.succAbove z)
    grind [stdSimplex.map_comp_apply, base_next, base_same]

theorem prismMap_first n z :
    prismMap 0 (stdSimplex.map (0 : Fin (n + 2)).succAbove z) = (1, z) := by
  apply Prod.ext
  · change stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (cut 0) (stdSimplex.map (0 : Fin (n + 2)).succAbove z)) = 1
    rw [stdSimplex.map_comp_apply, cut_first, stdMap_const]
    exact stdSimplexHomeomorphUnitInterval_one
  · change stdSimplex.map (0 : Fin (n + 1)).predAbove
      (stdSimplex.map (0 : Fin (n + 2)).succAbove z) = z
    rw [stdSimplex.map_comp_apply]
    change stdSimplex.map ((0 : Fin (n + 1)).predAbove ∘ (0 : Fin (n + 1)).castSucc.succAbove) z = z
    rw [base_same, stdSimplex.map_id_apply]

theorem prismMap_last n z :
    prismMap (Fin.last n) (stdSimplex.map (Fin.last (n + 1)).succAbove z) = (0, z) := by
  apply Prod.ext
  · change stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (cut n) (stdSimplex.map (Fin.last (n + 1)).succAbove z)) = 0
    rw [stdSimplex.map_comp_apply, cut_last, stdMap_const]
    exact stdSimplexHomeomorphUnitInterval_zero
  · change stdSimplex.map (Fin.last n).predAbove
      (stdSimplex.map (Fin.last (n + 1)).succAbove z) = z
    grind [stdSimplex.map_comp_apply, base_next, stdSimplex.map_id_apply]

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
  (H : ContinuousMap.Homotopy f g)

def simplex {n : ℕ} (σ : Simplex X n) (i : Fin (n + 1)) :=
  H.toContinuousMap.comp ⟨fun z => ((prismMap i z).1, σ (prismMap i z).2),
    (prismMap i).continuous.fst.prodMk (σ.continuous.comp (prismMap i).continuous.snd)⟩

theorem simplex_left {n : ℕ} (σ : Simplex X (n + 1)) i j
    (h : j ≤ i.castSucc) :
    face j.castSucc (simplex H σ i.succ) = simplex H (face j σ) i := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap i.succ (stdSimplex.map j.castSucc.succAbove z)).1,
      σ (prismMap i.succ (stdSimplex.map j.castSucc.succAbove z)).2) = _
  rw [prismMap_left i j h]
  rfl

theorem simplex_right {n : ℕ} (σ : Simplex X (n + 1)) i j
    (h : i.castSucc < j) :
    face j.succ (simplex H σ i.castSucc) = simplex H (face j σ) i := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap i.castSucc (stdSimplex.map j.succ.succAbove z)).1,
      σ (prismMap i.castSucc (stdSimplex.map j.succ.succAbove z)).2) = _
  rw [prismMap_right i j h]
  rfl

theorem simplex_middle {n : ℕ} (σ : Simplex X n) (i : Fin n) :
    face i.succ.castSucc (simplex H σ i.castSucc) = face i.succ.castSucc (simplex H σ i.succ) := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap i.castSucc (stdSimplex.map i.succ.castSucc.succAbove z)).1,
      σ (prismMap i.castSucc (stdSimplex.map i.succ.castSucc.succAbove z)).2) = _
  rw [prismMap_middle]
  rfl

theorem simplex_first n σ :
    face 0 (simplex H σ 0) = simplexMap g n σ := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap 0 (stdSimplex.map (0 : Fin (n + 2)).succAbove z)).1,
      σ (prismMap 0 (stdSimplex.map (0 : Fin (n + 2)).succAbove z)).2) = _
  rw [prismMap_first]
  exact H.apply_one _

theorem simplex_last n σ :
    face (Fin.last (n + 1)) (simplex H σ (Fin.last n)) = simplexMap f n σ := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap (Fin.last n) (stdSimplex.map (Fin.last (n + 1)).succAbove z)).1,
      σ (prismMap (Fin.last n) (stdSimplex.map (Fin.last (n + 1)).succAbove z)).2) = _
  rw [prismMap_last]
  exact H.apply_zero _

end

section
variable {V : Type*} [AddCommGroup V]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### The alternating-sum cancellation in a prism, in every dimension -/

def altSum {n : ℕ} (f : Fin n → V) := ∑ i, (-1) ^ i.val • f i

theorem altSum_sub {n : ℕ} (f g : Fin n → V) :
    altSum (fun i => f i - g i) = altSum f - altSum g := by
  simp only [altSum, smul_sub, Finset.sum_sub_distrib]

theorem altSum_succ {n : ℕ} (f : Fin (n + 1) → V) :
    altSum f = f 0 - altSum fun i : Fin n => f i.succ := by
  rw [altSum, Fin.sum_univ_succ]
  simp [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg, altSum]

theorem altSum_comm {m n : ℕ} (f : Fin m → Fin n → V) :
    altSum (fun i => altSum (f i)) = altSum fun j => altSum fun i => f i j := by
  simp only [altSum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [mul_comm]

def side {n : ℕ} (A : Fin (n + 1) → Fin (n + 2) → V) (i : Fin n) (j : Fin (n + 1)) :=
  if j ≤ i.castSucc then A i.succ j.castSucc else A i.castSucc j.succ

section

omit [AddCommGroup V]

theorem side_zero_zero {n : ℕ} (A : Fin (n + 2) → Fin (n + 3) → V) :
    side A 0 0 = A 1 0 := by simp [side]

theorem side_zero_succ {n : ℕ} (A : Fin (n + 2) → Fin (n + 3) → V) (j : Fin (n + 1)) :
    side A 0 j.succ = A 0 j.succ.succ := rfl

theorem side_succ_zero {n : ℕ} (A : Fin (n + 2) → Fin (n + 3) → V) (i : Fin n) :
    side A i.succ 0 = A i.succ.succ 0 := by simp [side]

theorem side_succ_succ {n : ℕ} (A : Fin (n + 2) → Fin (n + 3) → V)
    i j :
    side A i.succ j.succ = side (fun i j => A i.succ j.succ) i j := by
  simp [side]

end

theorem prism_cancellation n (A : Fin (n + 1) → Fin (n + 2) → V)
    (hd : ∀ i : Fin n, A i.castSucc i.succ.castSucc = A i.succ i.succ.castSucc) :
    altSum (fun i => altSum (A i)) + altSum (fun i => altSum (side A i)) =
      A 0 0 - A (Fin.last n) (Fin.last (n + 1)) := by
  induction n with
  | zero =>
    simp [altSum, Fin.sum_univ_two, sub_eq_add_neg]
  | succ n ih =>
    let D : Fin (n + 1) → Fin (n + 2) → V := fun i j => A i.succ j.succ
    have hdD : ∀ i : Fin n, D i.castSucc i.succ.castSucc = D i.succ i.succ.castSucc := fun i => hd i.succ
    have hi := ih D hdD
    have hrow0 : altSum (A 0) = A 0 0 - A 0 1 +
        altSum fun j : Fin (n + 1) => A 0 j.succ.succ := by
      rw [altSum_succ, altSum_succ]
      simp only [Fin.succ_zero_eq_one]
      abel
    have hrow i : altSum (A i.succ) = A i.succ 0 - altSum (D i) :=
      altSum_succ _
    have hA : altSum (fun i => altSum (A i)) = A 0 0 - A 0 1 +
        altSum (fun j : Fin (n + 1) => A 0 j.succ.succ) -
        altSum (fun i : Fin (n + 1) => A i.succ 0) + altSum fun i => altSum (D i) := by
      rw [altSum_succ, hrow0]
      simp_rw [hrow]
      rw [altSum_sub]
      abel
    have hbrow0 : altSum (side A 0) = A 1 0 -
        altSum fun j : Fin (n + 1) => A 0 j.succ.succ := by
      rw [altSum_succ, side_zero_zero]
      simp only [side_zero_succ]
    have hbrow i : altSum (side A i.succ) =
        A i.succ.succ 0 - altSum (side D i) := by
      rw [altSum_succ, side_succ_zero]
      simp only [side_succ_succ]
      rfl
    have hB : altSum (fun i => altSum (side A i)) =
        altSum (fun i : Fin (n + 1) => A i.succ 0) -
        altSum (fun j : Fin (n + 1) => A 0 j.succ.succ) + altSum (fun i => altSum (side D i)) := by
      rw [altSum_succ, hbrow0]
      simp_rw [hbrow]
      rw [altSum_sub, altSum_succ (fun i : Fin (n + 1) => A i.succ 0)]
      simp only [Fin.succ_zero_eq_one]
      abel
    rw [hA, hB]
    calc
      _ = A 0 0 - A 0 1 +
          (altSum (fun i => altSum (D i)) + altSum fun i => altSum (side D i)) := by abel
      _ = A 0 0 - A 0 1 + (D 0 0 - D (Fin.last n) (Fin.last (n + 1))) := by rw [hi]
      _ = A 0 0 - A (Fin.last (n + 1)) (Fin.last (n + 2)) := by
        have hm : A 0 1 = A 1 1 := hd 0
        change A 0 0 - A 0 1 + (A 1 1 - A (Fin.last (n + 1)) (Fin.last (n + 2))) = _
        rw [hm]
        abel

end

section

open Set Topology TopologicalSingular
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
  (H : ContinuousMap.Homotopy f g)

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### The singular prism identity for actual continuous homotopies -/

def prism n :=
  ∑ i : Fin (n + 1), (-1) ^ i.val • Finsupp.lmapDomain ℤ ℤ fun σ => simplex H σ i

theorem prism_single n σ r :
    prism H n (Finsupp.single σ r) = altSum fun i => Finsupp.single (simplex H σ i) r := by
  simp only [prism, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, altSum]

theorem boundary_prism_single n σ r :
    boundary n (prism H n (Finsupp.single σ r)) =
      altSum fun i => altSum fun j => Finsupp.single (face j (simplex H σ i)) r := by
  simp only [prism_single, altSum, map_sum, map_zsmul, boundary_single]

theorem prism_boundary_single n σ r :
    prism H n (boundary n (Finsupp.single σ r)) =
      altSum fun j => altSum fun i => Finsupp.single (simplex H (face j σ) i) r := by
  simp only [boundary_single, map_sum, map_zsmul, prism_single, altSum]

theorem prism_identity_zero_single σ r :
    boundary 0 (prism H 0 (Finsupp.single σ r)) =
      TopologicalSingular.map g 0 (Finsupp.single σ r) - TopologicalSingular.map f 0 (Finsupp.single σ r) := by
  let A := fun i j => Finsupp.single (face j (simplex H σ i)) r
  have hh := prism_cancellation 0 A fun i => Fin.elim0 i
  have hz : altSum (fun i : Fin 0 => altSum (side A i)) = 0 := by simp [altSum]
  rw [hz, add_zero] at hh
  rw [boundary_prism_single, TopologicalSingular.map_single, TopologicalSingular.map_single]
  simpa only [A, simplex_first, simplex_last] using hh

theorem prism_identity_succ_single n σ r :
    boundary (n + 1) (prism H (n + 1) (Finsupp.single σ r)) +
      prism H n (boundary n (Finsupp.single σ r)) =
      TopologicalSingular.map g (n + 1) (Finsupp.single σ r) -
        TopologicalSingular.map f (n + 1) (Finsupp.single σ r) := by
  let A :=
    fun i j => Finsupp.single (face j (simplex H σ i)) r
  have hd : ∀ i : Fin (n + 1), A i.castSucc i.succ.castSucc = A i.succ i.succ.castSucc := fun i => congrArg (fun τ => Finsupp.single τ r) (simplex_middle H σ i)
  have hh := prism_cancellation (n + 1) A hd
  have hs : side A = fun i j => Finsupp.single (simplex H (face j σ) i) r := by
    funext i j
    unfold side
    split_ifs with hij
    · exact congrArg (fun τ => Finsupp.single τ r) (simplex_left H σ i j hij)
    · exact congrArg (fun τ => Finsupp.single τ r) (simplex_right H σ i j (lt_of_not_ge hij))
  rw [hs, altSum_comm fun i j => Finsupp.single (simplex H (face j σ) i) r] at hh
  rw [boundary_prism_single, prism_boundary_single, TopologicalSingular.map_single, TopologicalSingular.map_single]
  simpa only [A, simplex_first, simplex_last] using hh

theorem prism_identity_zero c :
    boundary 0 (prism H 0 c) = TopologicalSingular.map g 0 c - TopologicalSingular.map f 0 c := by
  have he : (boundary 0).comp (prism H 0) = TopologicalSingular.map g 0 - TopologicalSingular.map f 0 := by
    apply Finsupp.lhom_ext
    exact prism_identity_zero_single H
  exact DFunLike.congr_fun he c

theorem prism_identity_succ n c :
    boundary (n + 1) (prism H (n + 1) c) + prism H n (boundary n c) =
      TopologicalSingular.map g (n + 1) c - TopologicalSingular.map f (n + 1) c := by
  have he : (boundary (n + 1)).comp (prism H (n + 1)) + (prism H n).comp (boundary n) =
      TopologicalSingular.map g (n + 1) - TopologicalSingular.map f (n + 1) := by
    apply Finsupp.lhom_ext
    exact prism_identity_succ_single H n
  exact DFunLike.congr_fun he c

include H in
theorem homotopic_maps_difference_bounds n c (hc : boundary n c = 0) :
    TopologicalSingular.map g (n + 1) c - TopologicalSingular.map f (n + 1) c ∈
      LinearMap.range (boundary (n + 1)) := by
  refine ⟨prism H (n + 1) c, ?_⟩
  simpa only [hc, map_zero, add_zero] using prism_identity_succ H n c

end

open TopologicalSingular in
open scoped unitInterval in
variable {A : Type u} {B : Type v} {X : Type w} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] {f g : C(A, X)} {f' g' : C(B, X)} in
/-- A prism depends only on the homotopy restricted to its input simplex. -/
theorem prism_single_congr (H : f.Homotopy g) (K : f'.Homotopy g')
    {n : ℕ} tau eta
    (h : ∀ t z, H (t, tau z) = K (t, eta z)) r :
    prism H n (Finsupp.single tau r) = prism K n (Finsupp.single eta r) := by
  have he i : simplex H tau i = simplex K eta i := by
    apply ContinuousMap.ext
    solve_by_elim
  simp_all [prism_single]

end FiniteChains.SingularPrism

namespace FiniteChains.TopologicalSingular

section

open scoped unitInterval
variable {X : Type u} [TopologicalSpace X]

def simplexHomotopyPrism {n : ℕ} {f g : Simplex X n} (H : f.Homotopy g) :=
  SingularPrism.prism H n (Finsupp.single (ContinuousMap.id (Domain n)) 1)

def homotopyFamilyPrism n (g : Simplex X n → Simplex X n)
    (H : ∀ tau : Simplex X n, tau.Homotopy (g tau)) :=
  Finsupp.linearCombination ℤ fun tau => simplexHomotopyPrism (H tau)

theorem homotopyFamilyPrism_single n g
    H (tau : Simplex X n) r :
    homotopyFamilyPrism n g H (Finsupp.single tau r) = r • simplexHomotopyPrism (H tau) :=
  Finsupp.linearCombination_single ℤ r tau

def simplexFamilyMap n (g : Simplex X n → Simplex X n) := Finsupp.lmapDomain ℤ ℤ g

theorem simplexFamilyMap_single n g
    (tau : Simplex X n) r : simplexFamilyMap n g (Finsupp.single tau r) =
      Finsupp.single (g tau) r := Finsupp.mapDomain_single

variable (n : ℕ) (lo : Simplex X n → Simplex X n) (hi : Simplex X (n + 1) → Simplex X (n + 1))
  (L : ∀ tau : Simplex X n, tau.Homotopy (lo tau))
  (H : ∀ tau : Simplex X (n + 1), tau.Homotopy (hi tau))
  (compat : ∀ (tau : Simplex X (n + 1)) (i : Fin (n + 2)) (t : I) (z : Domain n),
    H tau (t, stdSimplex.map (SimplexCategory.δ i) z) = L (face i tau) (t, z))
include compat

theorem coherentPrism_boundary_single tau :
    SingularPrism.prism (H tau) n
      (boundary n (Finsupp.single (ContinuousMap.id (Domain (n + 1))) 1)) =
        homotopyFamilyPrism n lo L (boundary n (Finsupp.single tau 1)) := by
  simp only [boundary_single, map_sum, map_zsmul, homotopyFamilyPrism_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg fun c : Chain X (n + 1) => (-1) ^ i.val • c
  exact SingularPrism.prism_single_congr (H tau) (L (face i tau))
    (face i (ContinuousMap.id (Domain (n + 1)))) (ContinuousMap.id (Domain n))
    (compat tau i) 1

theorem coherentPrism_identity_single tau :
    boundary (n + 1) (simplexHomotopyPrism (H tau)) +
      homotopyFamilyPrism n lo L (boundary n (Finsupp.single tau 1)) =
        Finsupp.single (hi tau) 1 - Finsupp.single tau 1 := by
  have he := SingularPrism.prism_identity_succ_single (H tau) n
    (ContinuousMap.id (Domain (n + 1))) 1
  simp_all [coherentPrism_boundary_single n lo hi L H compat, simplexHomotopyPrism, map_single, simplexMap, ContinuousMap.comp_id]

/-- The prism formula remains valid when each singular simplex has its own
homotopy, provided those homotopies agree on every face. -/
theorem coherentPrism_identity c :
    boundary (n + 1) (homotopyFamilyPrism (n + 1) hi H c) +
      homotopyFamilyPrism n lo L (boundary n c) = simplexFamilyMap (n + 1) hi c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, add_zero, sub_zero]
  | add a b ha hb =>
    simp only [map_add]
    linear_combination (norm := abel) ha + hb
  | single tau r =>
    have hr : Finsupp.single tau r = r • Finsupp.single tau 1 := by simp
    rw [hr]
    simpa only [map_smul, homotopyFamilyPrism_single, one_smul, simplexFamilyMap_single,
      smul_add, smul_sub] using
      congrArg (fun b : Chain X (n + 1) => r • b) (coherentPrism_identity_single n lo hi L H compat tau)

theorem coherentPrism_cycle_difference_bounds c (hc : boundary n c = 0) :
    simplexFamilyMap (n + 1) hi c - c ∈ LinearMap.range (boundary (n + 1)) := by
  refine ⟨homotopyFamilyPrism (n + 1) hi H c, ?_⟩
  simpa only [hc, map_zero, add_zero] using coherentPrism_identity n lo hi L H compat c

theorem coherentPrism_preserves_cycles c (hc : boundary n c = 0) :
    boundary n (simplexFamilyMap (n + 1) hi c) = 0 := by
  obtain ⟨b, hb⟩ := coherentPrism_cycle_difference_bounds n lo hi L H compat c hc
  have he := boundary_boundary n b
  simpa [hb, map_sub, hc, sub_zero] using he

end

section

open Set Topology SingularPrism
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Exact singular chains in all positive degrees for contractible spaces -/

def constantCone (y : Y) n : Chain X n →ₗ[ℤ] Chain Y (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ fun _ => ContinuousMap.const (Domain (n + 1)) y

theorem constantCone_single (y : Y) n (σ : Simplex X n) r :
    constantCone y n (Finsupp.single σ r) = Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r :=
  Finsupp.mapDomain_single

theorem face_constant {n : ℕ} (y : Y) i :
    face i (ContinuousMap.const (Domain (n + 1)) y) = ContinuousMap.const (Domain n) y := rfl

theorem constantCone_identity_single (y : Y) n σ r :
    boundary (n + 1) (constantCone y (n + 1) (Finsupp.single σ r)) +
      constantCone y n (boundary n (Finsupp.single σ r)) =
        map (ContinuousMap.const X y) (n + 1) (Finsupp.single σ r) := by
  simp only [constantCone_single, boundary_single, face_constant, map_sum, map_zsmul, map_single]
  change altSum (fun _ : Fin (n + 3) => Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r) +
    altSum (fun _ : Fin (n + 2) => Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r) =
      Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r
  simp [altSum_succ]

theorem constantCone_identity (y : Y) n c :
    boundary (n + 1) (constantCone y (n + 1) c) + constantCone y n (boundary n c) =
      map (ContinuousMap.const X y) (n + 1) c := by
  have he : (boundary (n + 1)).comp (constantCone y (n + 1)) +
      (constantCone y n).comp (boundary n) = map (ContinuousMap.const X y) (n + 1) := by
    apply Finsupp.lhom_ext
    exact constantCone_identity_single y n
  exact DFunLike.congr_fun he c

theorem constantMap_cycle_bounds (y : Y) n c (hc : boundary n c = 0) :
    map (ContinuousMap.const X y) (n + 1) c ∈ LinearMap.range (boundary (n + 1)) := by
  refine ⟨constantCone y (n + 1) c, ?_⟩
  simpa only [hc, map_zero, add_zero] using constantCone_identity y n c

theorem nullhomotopic_cycle_bounds (f : C(X, Y)) (hf : f.Nullhomotopic)
    n c (hc : boundary n c = 0) :
    map f (n + 1) c ∈ LinearMap.range (boundary (n + 1)) := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  have h₁ := homotopic_maps_difference_bounds H n c hc
  have h₂ := constantMap_cycle_bounds y n c hc
  have hm := (LinearMap.range (boundary (n + 1))).sub_mem h₂ h₁
  convert hm using 1
  abel

theorem contractible_ker_boundary_eq_range [ContractibleSpace X] n :
    LinearMap.ker (boundary (X := X) n) = LinearMap.range (boundary (n + 1)) := by
  apply le_antisymm
  · intro c hc
    have hm := nullhomotopic_cycle_bounds (ContinuousMap.id X) (id_nullhomotopic X) n c hc
    simp_all [map_id, LinearMap.id_apply]
  · rintro c ⟨b, rfl⟩
    exact boundary_boundary n b

theorem contractible_cycle_bounds [ContractibleSpace X] n c
    (hc : boundary n c = 0) : ∃ b : Chain X (n + 2), boundary (n + 1) b = c := by
  have hm : c ∈ LinearMap.ker (boundary (X := X) n) := hc
  simp_all [contractible_ker_boundary_eq_range]

end

section

open CategoryTheory AlgebraicTopology
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Continuous homotopies induce actual chain homotopies -/

def simplicesMap (f : C(X, Y)) : simplices X ⟶ simplices Y where
  app n := TypeCat.ofHom (simplexMap f n.unop.len)
  naturality _ _ _ := rfl

def chainMap (f : C(X, Y)) : complex X ⟶ complex Y :=
  AlternatingFaceMapComplex.map (Functor.whiskerRight (simplicesMap f) freeZ)

theorem chainMap_f (f : C(X, Y)) n :
    (chainMap f).f n = ModuleCat.ofHom (map f n) := rfl

theorem chainMap_id : chainMap (ContinuousMap.id X) = 𝟙 (complex X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  exact map_id n

theorem chainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    chainMap (g.comp f) = chainMap f ≫ chainMap g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  exact map_comp f g n

def prismComponent {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)
    i j : (complex X).X i ⟶ (complex Y).X j :=
  if h : j = i + 1 then h ▸ ModuleCat.ofHom (SingularPrism.prism H i) else 0

theorem prismComponent_succ {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) i :
    prismComponent H i (i + 1) = ModuleCat.ofHom (SingularPrism.prism H i) := by
  simp [prismComponent]

def chainHomotopy {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) :
    _root_.Homotopy (chainMap g) (chainMap f) where
  hom := prismComponent H
  zero i j hij := by
    have hne : j ≠ i + 1 := by
      intro he
      apply hij
      subst j
      exact rfl
    simp only [prismComponent, dif_neg hne]
  comm i := by
    cases i with
    | zero =>
      rw [_root_.Homotopy.dNext_zero_chainComplex, zero_add,
        _root_.Homotopy.prevD_chainComplex, prismComponent_succ, complex_d, chainMap_f, chainMap_f]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change map g 0 c = boundary 0 (SingularPrism.prism H 0 c) + map f 0 c
      rw [SingularPrism.prism_identity_zero]
      abel
    | succ i =>
      rw [_root_.Homotopy.dNext_succ_chainComplex, _root_.Homotopy.prevD_chainComplex,
        prismComponent_succ, prismComponent_succ, complex_d, complex_d, chainMap_f, chainMap_f]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change map g (i + 1) c = SingularPrism.prism H i (boundary i c) +
        boundary (i + 1) (SingularPrism.prism H (i + 1) c) + map f (i + 1) c
      have hh := SingularPrism.prism_identity_succ H i c
      rw [add_comm (SingularPrism.prism H i (boundary i c)), hh]
      abel

def chainHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    _root_.HomotopyEquiv (complex X) (complex Y) where
  hom := chainMap e.toFun
  inv := chainMap e.invFun
  homotopyHomInvId := by
    rw [← chainMap_comp, ← chainMap_id]
    exact (chainHomotopy e.left_inv.some).symm
  homotopyInvHomId := by
    rw [← chainMap_comp, ← chainMap_id]
    exact (chainHomotopy e.right_inv.some).symm

def homologyIsoOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) n :=
  (chainHomotopyEquiv e).toHomologyIso n

end

section

open CategoryTheory

def shortComplexCycleClass (S : ShortComplex (ModuleCat ℤ))
    c (hc : S.g c = 0) :=
  S.homologyπ (S.moduleCatCyclesIso.inv ⟨c, hc⟩)

theorem shortComplexCycleClass_i (S : ShortComplex (ModuleCat ℤ))
    c hc :
    S.homologyι (shortComplexCycleClass S c hc) = S.pOpcycles c := by
  have he := congrArg (fun f => f (S.moduleCatCyclesIso.inv ⟨c, hc⟩)) S.homology_π_ι
  change S.homologyι (shortComplexCycleClass S c hc) =
    S.pOpcycles (S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩)) at he
  have hi : S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩) = c :=
    congrArg (fun f => f ⟨c, hc⟩) S.moduleCatCyclesIso_inv_iCycles
  simp_all

theorem shortComplexCycleClass_eq_iff S
    c d hc hd :
    shortComplexCycleClass S c hc = shortComplexCycleClass S d hd ↔
      c - d ∈ LinearMap.range S.f.hom := by
  constructor
  · intro h
    apply (S.moduleCat_pOpcycles_eq_iff c d).mp
    simpa only [shortComplexCycleClass_i] using congrArg S.homologyι h
  · intro h
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    rw [shortComplexCycleClass_i, shortComplexCycleClass_i]
    exact (S.moduleCat_pOpcycles_eq_iff c d).mpr h

theorem shortComplexCycleClass_zero S :
    shortComplexCycleClass S 0 (map_zero S.g.hom) = 0 := by
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  simp [shortComplexCycleClass_i]

theorem shortComplexCycleClass_add S
    c d hc hd :
    shortComplexCycleClass S (c + d) (by simp_all) =
      shortComplexCycleClass S c hc + shortComplexCycleClass S d hd := by
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  simp only [map_add, shortComplexCycleClass_i]

theorem shortComplexCycleClass_natural {S T : ShortComplex (ModuleCat ℤ)}
    (φ : S ⟶ T) c hc ht :
    (ShortComplex.homologyMap φ) (shortComplexCycleClass S c hc) =
      shortComplexCycleClass T (φ.τ₂ c) ht := by
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  rw [shortComplexCycleClass_i]
  have he := congrArg (fun f => f (S.moduleCatCyclesIso.inv ⟨c, hc⟩))
    (ShortComplex.π_homologyMap_ι φ)
  change T.homologyι ((ShortComplex.homologyMap φ) (shortComplexCycleClass S c hc)) =
    T.pOpcycles (φ.τ₂ (S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩))) at he
  have hi : S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩) = c :=
    congrArg (fun f => f ⟨c, hc⟩) S.moduleCatCyclesIso_inv_iCycles
  simp_all

section
variable {X : Type u} [TopologicalSpace X]

theorem singularCycle_condition n {c : Chain X (n + 1)} (hc : boundary n c = 0) :
    ((complex X).sc (n + 1)).g c = 0 := by
  change (complex X).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) c = 0
  rw [ChainComplex.next_nat_succ, complex_d]
  exact hc

/-- The actual Mathlib homology class of an explicit positive-degree cycle. -/
def singularCycleClass n c hc :=
  shortComplexCycleClass ((complex X).sc (n + 1)) c (singularCycle_condition n hc)

theorem singularCycleClass_eq_iff n (c d : Chain X (n + 1))
    hc hd :
    singularCycleClass n c hc = singularCycleClass n d hd ↔
      c - d ∈ LinearMap.range (boundary (n + 1)) := by
  rw [singularCycleClass, singularCycleClass, shortComplexCycleClass_eq_iff]
  change c - d ∈ LinearMap.range
    ((complex X).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1)).hom ↔ _
  rw [ChainComplex.prev, complex_d]
  rfl

theorem singularCycleClass_zero n : singularCycleClass (X := X) n 0 (map_zero _) = 0 :=
  shortComplexCycleClass_zero _

theorem singularCycleClass_add n (c d : Chain X (n + 1))
    hc hd :
    singularCycleClass n (c + d) (by simp_all) =
      singularCycleClass n c hc + singularCycleClass n d hd :=
  shortComplexCycleClass_add ..

theorem singularCycleClass_natural {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    n c hc :
    (HomologicalComplex.homologyMap (chainMap f) (n + 1)) (singularCycleClass n c hc) =
      singularCycleClass n (map f (n + 1) c) (by rw [← map_boundary, hc, map_zero]) := shortComplexCycleClass_natural
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) (n + 1)).map
      (chainMap f)) c (singularCycle_condition n hc) _

end

theorem shortComplexCycleClass_smul S
    (r : ℤ) c hc :
    shortComplexCycleClass S (r • c) (by simp_all [zsmul_zero]) =
      r • shortComplexCycleClass S c hc := by
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  simp only [map_zsmul, shortComplexCycleClass_i]

theorem shortComplexCycleClass_surjective S
    q : ∃ (c : S.X₂) (hc : S.g c = 0), shortComplexCycleClass S c hc = q := by
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance q
  have hc := congrArg (fun f => f y) S.iCycles_g
  refine ⟨S.iCycles y, hc, ?_⟩
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  rw [shortComplexCycleClass_i, ← hy]
  exact (congrArg (fun f => f y) S.homology_π_ι).symm

variable {X : Type u} [TopologicalSpace X]

theorem singularCycleClass_smul n (r : ℤ) (c : Chain X (n + 1)) hc :
    singularCycleClass n (r • c) (by simp_all) =
      r • singularCycleClass n c hc := shortComplexCycleClass_smul ((complex X).sc (n + 1)) r c (singularCycle_condition n hc)

/-- Taking a homology class is linear on the actual kernel of the boundary. -/
def singularCycleClassLinear n :
    LinearMap.ker (boundary (X := X) n) →ₗ[ℤ] (complex X).homology (n + 1) where
  toFun c := singularCycleClass n c.val c.property
  map_add' c d := singularCycleClass_add n c.val d.val c.property d.property
  map_smul' r c := by
    exact (singularCycleClass_smul n r c.val c.property).trans
      (int_smul_eq_zsmul inferInstance r _).symm

theorem singularCycleClass_representative n q :
    ∃ (c : Chain X (n + 1)) (hc : boundary n c = 0), singularCycleClass n c hc = q := by
  obtain ⟨c, hc, hq⟩ := shortComplexCycleClass_surjective ((complex X).sc (n + 1)) q
  have hz : boundary n c = 0 := by
    change (complex X).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) c = 0 at hc
    rw [ChainComplex.next_nat_succ, complex_d] at hc
    exact hc
  exact ⟨c, hz, hq⟩

end

section

open Set Topology
variable {X : Type u} [TopologicalSpace X]

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### A path homotopy gives an explicit bounding singular two-chain -/

theorem boundary_two_single (σ : Simplex X 2) r :
    boundary 1 (Finsupp.single σ r) =
      Finsupp.single (face 0 σ) r - Finsupp.single (face 1 σ) r + Finsupp.single (face 2 σ) r := by
  rw [boundary_single, Fin.sum_univ_three]
  simp [one_smul, neg_smul, sub_eq_add_neg]

theorem boundary_constant_two (x : X) r :
    boundary 1 (Finsupp.single (ContinuousMap.const (Domain 2) x) r) =
      Finsupp.single (ContinuousMap.const (Domain 1) x) r := by
  rw [boundary_two_single]
  exact sub_add_cancel ..

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Exactness of the augmented singular complex in degree zero -/

def pathSimplex {a b : X} (γ : Path a b) : Simplex X 1 :=
  ⟨fun z => γ (stdSimplexHomeomorphUnitInterval z),
    γ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩

@[simp] theorem face_pathSimplex_zero {a b : X} (γ : Path a b) :
    face 0 (pathSimplex γ) = ContinuousMap.const _ b := by
  letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  ext z
  rw [show z = stdSimplex.vertex 0 from Subsingleton.elim ..]
  rw [face_apply, stdSimplex.map_vertex]
  exact γ.target

@[simp] theorem face_pathSimplex_one {a b : X} (γ : Path a b) :
    face 1 (pathSimplex γ) = ContinuousMap.const _ a := by
  letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  ext z
  rw [show z = stdSimplex.vertex 0 from Subsingleton.elim ..]
  rw [face_apply, stdSimplex.map_vertex]
  exact γ.source

theorem boundary_pathSimplex {a b : X} (γ : Path a b) r :
    boundary 0 (Finsupp.single (pathSimplex γ) r) =
      Finsupp.single (ContinuousMap.const _ b) r - Finsupp.single (ContinuousMap.const _ a) r := by
  rw [boundary_single]
  rw [Fin.sum_univ_two]
  simp [one_smul, neg_smul, face_pathSimplex_zero, face_pathSimplex_one, sub_eq_add_neg]

def pathCone [PathConnectedSpace X] (root : X) : Chain X 0 →ₗ[ℤ] Chain X 1 :=
  Finsupp.linearCombination ℤ fun σ : Simplex X 0 =>
    Finsupp.single (pathSimplex (PathConnectedSpace.somePath root (zeroSimplexEquiv σ))) 1

theorem pathCone_single [PathConnectedSpace X] (root : X) σ a :
    pathCone root (Finsupp.single σ a) =
      Finsupp.single (pathSimplex (PathConnectedSpace.somePath root (zeroSimplexEquiv σ))) a := by
  simp [pathCone]

theorem boundary_pathCone [PathConnectedSpace X] (root : X) c :
    boundary 0 (pathCone root c) = c - augmentation c • Finsupp.single (ContinuousMap.const _ root) 1 := by
  have he : (boundary 0).comp (pathCone root) = LinearMap.id -
      augmentation.smulRight (Finsupp.single (ContinuousMap.const _ root) 1) := by
    apply Finsupp.lhom_ext
    intro σ a
    simp only [LinearMap.comp_apply, pathCone_single, boundary_pathSimplex, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, augmentation_single, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    rw [show ContinuousMap.const (Domain 0) (zeroSimplexEquiv σ) = σ from zeroSimplexEquiv.symm_apply_apply σ]
  exact DFunLike.congr_fun he c

theorem ker_augmentation_eq_range_boundary [PathConnectedSpace X] :
    LinearMap.ker (augmentation (X := X)) = LinearMap.range (boundary 0) := by
  apply le_antisymm
  · intro c hc
    let root := Classical.arbitrary X
    refine ⟨pathCone root c, ?_⟩
    simp_all [boundary_pathCone]
  · rintro c ⟨d, rfl⟩
    exact augmentation_boundary d

end

section
variable {X : Type u} [TopologicalSpace X]

/-- Exactness in a contractible subspace gives a filling that stays in it. -/
theorem contractible_supported_cycle_bounds (A : Set X) [ContractibleSpace A]
    n c (hc : c ∈ subChains A (n + 1))
    (hz : boundary n c = 0) :
    ∃ b : Chain X (n + 2), b ∈ subChains A (n + 2) ∧ boundary (n + 1) b = c := by
  obtain ⟨a, rfl⟩ := hc
  have ha : boundary n a = 0 := by
    apply map_inclusion_injective A n
    simp_all [map_boundary, map_zero]
  obtain ⟨b, hb⟩ := contractible_cycle_bounds n a ha
  refine ⟨map (inclusion A) (n + 2) b, ⟨b, rfl⟩, ?_⟩
  rw [← map_boundary, hb]

/-- The same support control holds in augmented degree zero. -/
theorem connected_supported_zero_bounds (A : Set X) [PathConnectedSpace A]
    c (hc : c ∈ subChains A 0) (hz : augmentation c = 0) :
    ∃ b : Chain X 1, b ∈ subChains A 1 ∧ boundary 0 b = c := by
  obtain ⟨a, rfl⟩ := hc
  have ha : a ∈ LinearMap.ker augmentation := by
    simp_all [augmentation_map]
  rw [ker_augmentation_eq_range_boundary] at ha
  obtain ⟨b, hb⟩ := ha
  refine ⟨map (inclusion A) 1 b, ⟨b, rfl⟩, ?_⟩
  rw [← map_boundary, hb]

end

section

open Set Topology

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/
/-! ### Explicit triangle coordinates for singular path relations -/

def coordinate n (i : Fin (n + 1)) : C(Domain n, unitInterval) :=
  ⟨fun z => ⟨z.val i, mem_Icc_of_mem_stdSimplex z.property i⟩,
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩

theorem triangle_face_zero (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ 0) z).val = ![0, z.val 0, z.val 1] := by
  funext j
  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (0 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> simp_all

theorem triangle_face_one (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ 1) z).val = ![z.val 0, 0, z.val 1] := by
  funext j
  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (1 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> simp_all

theorem triangle_face_two (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ 2) z).val = ![z.val 0, z.val 1, 0] := by
  funext j
  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (2 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> norm_num [Fin.succAbove, Fin.ext_iff, Fin.lt_def, Fin.le_def]

def squareTriangle0 : C(Domain 2, unitInterval × unitInterval) :=
  ⟨fun z => (coordinate 2 2 z, unitInterval.symm (coordinate 2 0 z)),
    (coordinate 2 2).continuous.prodMk (unitInterval.continuous_symm.comp (coordinate 2 0).continuous)⟩

def squareTriangle1 : C(Domain 2, unitInterval × unitInterval) :=
  ⟨fun z => (unitInterval.symm (coordinate 2 0 z), coordinate 2 2 z),
    (unitInterval.continuous_symm.comp (coordinate 2 0).continuous).prodMk (coordinate 2 2).continuous⟩

theorem squareTriangle0_faces z :
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ 0) z) =
        (stdSimplexHomeomorphUnitInterval z, 1) ∧
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ 1) z) =
        (stdSimplexHomeomorphUnitInterval z, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ 2) z) =
        (0, stdSimplexHomeomorphUnitInterval z) := by
  have hz := z.property.2
  rw [Fin.sum_univ_two] at hz
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply Prod.ext <;> apply Subtype.ext <;>
      change _ = _ <;>
      simp only [squareTriangle0, ContinuousMap.coe_mk, coordinate, unitInterval.coe_symm_eq,
        triangle_face_zero, triangle_face_one, triangle_face_two,
        stdSimplexHomeomorphUnitInterval] <;>
      (dsimp [Matrix.vecHead, Matrix.vecTail]; all_goals linarith))

theorem squareTriangle1_faces z :
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ 0) z) =
        (1, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ 1) z) =
        (stdSimplexHomeomorphUnitInterval z, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ 2) z) =
        (stdSimplexHomeomorphUnitInterval z, 0) := by
  have hz := z.property.2
  rw [Fin.sum_univ_two] at hz
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply Prod.ext <;> apply Subtype.ext <;>
      change _ = _ <;>
      simp only [squareTriangle1, ContinuousMap.coe_mk, coordinate, unitInterval.coe_symm_eq,
        triangle_face_zero, triangle_face_one, triangle_face_two,
        stdSimplexHomeomorphUnitInterval] <;>
      (dsimp [Matrix.vecHead, Matrix.vecTail]; all_goals linarith))

end

open scoped unitInterval Topology

/-! An explicit retraction of a simplex prism onto its bottom and its sides.
The radial projection is taken from height two above the barycentre. Its
denominator is bounded below by one half, including at the barycentre. -/

def simplexMin {n : ℕ} (z : Domain n) :=
  Finset.univ.inf' Finset.univ_nonempty z.val

theorem simplexMin_nonneg {n : ℕ} (z : Domain n) : 0 ≤ simplexMin z :=
  Finset.le_inf' _ _ fun i _ => z.property.1 i

theorem simplexMin_le {n : ℕ} (z : Domain n) i : simplexMin z ≤ z.val i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem simplexMin_attained {n : ℕ} (z : Domain n) : ∃ i, simplexMin z = z.val i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z.val
  exact ⟨i, hi⟩

theorem simplexMin_continuous n : Continuous (simplexMin (n := n)) := Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ => (continuous_apply i).comp continuous_subtype_val)

def simplexBoundary n : Set (Domain n) := {z | ∃ i, z.val i = 0}

theorem simplexMin_eq_zero_iff {n : ℕ} z :
    simplexMin z = 0 ↔ z ∈ simplexBoundary n := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := simplexMin_attained z
    exact ⟨i, hi.symm.trans h⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ simplexMin_le z i) (simplexMin_nonneg z)

theorem simplexBoundary_isClosed n : IsClosed (simplexBoundary n) := by
  have he : simplexBoundary n = {z | simplexMin z = 0} := by
    ext z
    exact (simplexMin_eq_zero_iff z).symm
  rw [he]
  exact isClosed_eq (simplexMin_continuous n) continuous_const

def prismDenom {n : ℕ} (w : I × Domain n) :=
  max (1 - (w.1 : ℝ) / 2) (1 - (n + 1) * simplexMin w.2)

theorem prismDenom_pos {n : ℕ} (w : I × Domain n) : 0 < prismDenom w := by
  have h := le_max_left (1 - (w.1 : ℝ) / 2) (1 - (n + 1) * simplexMin w.2)
  have ht := w.1.property.2
  change 1 - w.1 / 2 ≤ prismDenom w at h
  linarith

theorem prismDenom_le_one {n : ℕ} (w : I × Domain n) : prismDenom w ≤ 1 := by
  apply max_le
  · grind
  · have hp : 0 ≤ (n + 1 : ℝ) * simplexMin w.2 := mul_nonneg (by positivity) (simplexMin_nonneg _)
    linarith

theorem prismDenom_continuous n : Continuous (prismDenom (n := n)) := (continuous_const.sub (continuous_fst.subtype_val.div_const 2)).max
    (continuous_const.sub (continuous_const.mul ((simplexMin_continuous n).comp continuous_snd)))

theorem prismDenom_eq_one {n : ℕ} w
    (h : w.1 = 0 ∨ w.2 ∈ simplexBoundary n) : prismDenom w = 1 := by
  apply le_antisymm (prismDenom_le_one w)
  rcases h with h | h
  · have he : 1 - (w.1 : ℝ) / 2 = 1 := by simpa
    exact he ▸ le_max_left ..
  · have hm := (simplexMin_eq_zero_iff w.2).mpr h
    have he : 1 - (n + 1) * simplexMin w.2 = 1 := by simp_all
    exact he ▸ le_max_right ..

def prismRetractTime {n : ℕ} (w : I × Domain n) : I :=
  ⟨2 + (w.1 - 2) / prismDenom w, by
    have hd := prismDenom_pos w
    have htime : 1 - (w.1 : ℝ) / 2 ≤ prismDenom w := le_max_left ..
    have hu := prismDenom_le_one w
    constructor
    · have he : (-2) ≤ ((w.1 : ℝ) - 2) / prismDenom w :=
        (le_div_iff₀ hd).mpr (by linarith)
      linarith
    · have he : ((w.1 : ℝ) - 2) / prismDenom w ≤ -1 :=
        (div_le_iff₀ hd).mpr (by grind)
      linarith⟩

def prismRetractPoint {n : ℕ} (w : I × Domain n) : Domain n :=
  ⟨fun i => (w.2.val i - (1 - prismDenom w) / (n + 1)) / prismDenom w, by
    have hd := prismDenom_pos w
    have hk : 0 < (n + 1 : ℝ) := by positivity
    constructor
    · intro i
      apply div_nonneg _ hd.le
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hk).mpr
      have hspace : 1 - (n + 1 : ℝ) * simplexMin w.2 ≤ prismDenom w := le_max_right ..
      have hm := simplexMin_le w.2 i
      nlinarith
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, w.2.property.2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      grind⟩

theorem prismRetractTime_continuous n : Continuous (prismRetractTime (n := n)) := by
  apply Continuous.subtype_mk
  exact continuous_const.add ((continuous_fst.subtype_val.sub continuous_const).div
    (prismDenom_continuous n) fun w => ne_of_gt (prismDenom_pos w))

theorem prismRetractPoint_continuous n : Continuous (prismRetractPoint (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (((continuous_apply i).comp continuous_snd.subtype_val).sub
    ((continuous_const.sub (prismDenom_continuous n)).div_const _)).div
      (prismDenom_continuous n) fun w => ne_of_gt (prismDenom_pos w)

def simplexPrismSide n : Set (I × Domain n) :=
  {w | w.1 = 0 ∨ w.2 ∈ simplexBoundary n}

theorem prismRetract_mem {n : ℕ} w :
    (prismRetractTime w, prismRetractPoint w) ∈ simplexPrismSide n := by
  have hd := prismDenom_pos w
  have hk : (n + 1 : ℝ) ≠ 0 := by positivity
  rcases le_total (1 - (w.1 : ℝ) / 2) (1 - (n + 1) * simplexMin w.2) with h | h
  · right
    obtain ⟨i, hi⟩ := simplexMin_attained w.2
    refine ⟨i, ?_⟩
    change (w.2.val i - (1 - prismDenom w) / (n + 1)) / prismDenom w = 0
    simp_all [prismDenom]
  · left
    apply Subtype.ext
    change 2 + (w.1 - 2) / prismDenom w = 0
    have he : prismDenom w = 1 - (w.1 : ℝ) / 2 := max_eq_left h
    grind

/-- Radial retraction onto the bottom and all boundary faces of a prism. -/
def simplexPrismRetraction n : C(I × Domain n, simplexPrismSide n) where
  toFun w := ⟨(prismRetractTime w, prismRetractPoint w), prismRetract_mem w⟩
  continuous_toFun := (prismRetractTime_continuous n).prodMk
    (prismRetractPoint_continuous n) |>.subtype_mk _

theorem simplexPrismRetraction_fixes {n : ℕ} w (hw : w ∈ simplexPrismSide n) :
    (simplexPrismRetraction n w).val = w := by
  have hd := prismDenom_eq_one w hw
  apply Prod.ext
  · apply Subtype.ext
    change 2 + (w.1 - 2) / prismDenom w = w.1
    rw [hd]
    ring
  · apply Subtype.ext
    funext i
    change (w.2.val i - (1 - prismDenom w) / (n + 1)) / prismDenom w = w.2.val i
    rw [hd]
    simp

section
variable {X : Type u} [TopologicalSpace X]

theorem simplexOne_boundary_endpoints z (hz : z ∈ simplexBoundary 1) :
    stdSimplexHomeomorphUnitInterval z = 0 ∨ stdSimplexHomeomorphUnitInterval z = 1 := by
  have hs := (Fin.sum_univ_two z.val).symm.trans z.property.2
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  · right
    apply Subtype.ext
    change z.val 1 = 1
    change z.val 0 = 0 at hi
    linarith
  · left
    apply Subtype.ext
    exact hi

/-- In a simply connected space, a singular edge whose two vertices are at
the basepoint contracts to the constant edge while fixing both vertices. -/
theorem singularEdge_nullhomotopic [SimplyConnectedSpace X] (x : X) tau
    (h0 : tau (stdSimplex.vertex 0) = x) (h1 : tau (stdSimplex.vertex 1) = x) :
    Nonempty (ContinuousMap.HomotopyRel tau (ContinuousMap.const (Domain 1) x) (simplexBoundary 1)) := by
  let p : Path x x := {
    toFun := fun t => tau (stdSimplexHomeomorphUnitInterval.symm t)
    continuous_toFun := tau.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
    source' := (congrArg tau (stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr
      stdSimplexHomeomorphUnitInterval_zero.symm)).trans h0
    target' := (congrArg tau (stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr
      stdSimplexHomeomorphUnitInterval_one.symm)).trans h1 }
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl x)
  refine ⟨{
    toFun := fun w => G (w.1, stdSimplexHomeomorphUnitInterval w.2)
    continuous_toFun := G.continuous.comp (continuous_fst.prodMk
      (stdSimplexHomeomorphUnitInterval.continuous.comp continuous_snd))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    rw [G.apply_zero]
    change tau (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval z)) = tau z
    rw [stdSimplexHomeomorphUnitInterval.symm_apply_apply]
  · intro z
    exact G.apply_one _
  · intro t z hz
    change G (t, stdSimplexHomeomorphUnitInterval z) = tau z
    rcases simplexOne_boundary_endpoints z hz with he | he
    · have hv := stdSimplexHomeomorphUnitInterval.injective
        (he.trans stdSimplexHomeomorphUnitInterval_zero.symm)
      rw [he, G.source, hv, h0]
    · have hv := stdSimplexHomeomorphUnitInterval.injective
        (he.trans stdSimplexHomeomorphUnitInterval_one.symm)
      rw [he, G.target, hv, h1]

variable {n : ℕ}

def simplexPrismBoundaryValue (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (w : simplexPrismSide n) : X := if h : w.val.2 ∈ simplexBoundary n then H (w.val.1, ⟨w.val.2, h⟩) else f w.val.2

theorem simplexPrismBoundaryValue_bottom (f : C(Domain n, X))
    H (hH : ∀ z : simplexBoundary n, H (0, z) = f z)
    w (hw : w.val.1 = 0) : simplexPrismBoundaryValue f H w = f w.val.2 := by
  grind [simplexPrismBoundaryValue]

theorem simplexPrismBoundaryValue_side (f : C(Domain n, X))
    H w
    hw :
    simplexPrismBoundaryValue f H w = H (w.val.1, ⟨w.val.2, hw⟩) := by
  simp_all [simplexPrismBoundaryValue]

theorem simplexPrismBoundaryValue_continuous (f : C(Domain n, X))
    H (hH : ∀ z : simplexBoundary n, H (0, z) = f z) :
    Continuous (simplexPrismBoundaryValue f H) := by
  let S : Set (simplexPrismSide n) := {w | w.val.1 = 0}
  let T : Set (simplexPrismSide n) := {w | w.val.2 ∈ simplexBoundary n}
  have hS : IsClosed S := isClosed_eq continuous_subtype_val.fst continuous_const
  have hT : IsClosed T := (simplexBoundary_isClosed n).preimage continuous_subtype_val.snd
  have hu : S ∪ T = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact w.property
  have hcS : ContinuousOn (simplexPrismBoundaryValue f H) S := by
    apply (f.continuous.comp continuous_subtype_val.snd).continuousOn.congr
    intro w hw
    exact simplexPrismBoundaryValue_bottom f H hH w hw
  have hcT : ContinuousOn (simplexPrismBoundaryValue f H) T := by
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous fun w : T => H (w.val.val.1, ⟨w.val.val.2, w.property⟩) := by
      apply H.continuous.comp
      exact continuous_subtype_val.subtype_val.fst.prodMk
        (continuous_subtype_val.subtype_val.snd.subtype_mk _)
    convert hc using 1
    funext w
    exact simplexPrismBoundaryValue_side f H w.val w.property
  rw [← continuousOn_univ, ← hu]
  exact hcS.union_of_isClosed hcT hS hT

/-- Glue the prescribed initial map and the prescribed boundary homotopy. -/
def simplexPrismBoundaryMap (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z : simplexBoundary n, H (0, z) = f z) :
    C(simplexPrismSide n, X) :=
  ⟨simplexPrismBoundaryValue f H, simplexPrismBoundaryValue_continuous f H hH⟩

/-- Extension over the entire simplex prism. -/
def simplexHomotopyExtension (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z : simplexBoundary n, H (0, z) = f z) :=
  (simplexPrismBoundaryMap f H hH).comp (simplexPrismRetraction n)

theorem simplexHomotopyExtension_zero (f : C(Domain n, X))
    H hH
    z : simplexHomotopyExtension f H hH (0, z) = f z := by
  have he := simplexPrismRetraction_fixes (0, z) (Or.inl rfl)
  change simplexPrismBoundaryValue f H (simplexPrismRetraction n (0, z)) = _
  simp [simplexPrismBoundaryValue_bottom f H hH _ (congrArg Prod.fst he), congrArg Prod.snd he]

theorem simplexHomotopyExtension_boundary (f : C(Domain n, X))
    H hH
    t z : simplexHomotopyExtension f H hH (t, z.val) = H (t, z) := by
  have he := simplexPrismRetraction_fixes (t, z.val) (Or.inr z.property)
  have hz : (simplexPrismRetraction n (t, z.val)).val.2 ∈ simplexBoundary n := by
    rw [congrArg Prod.snd he]
    exact z.property
  change simplexPrismBoundaryValue f H (simplexPrismRetraction n (t, z.val)) = _
  rw [simplexPrismBoundaryValue_side f H _ hz]
  apply congrArg H
  apply Prod.ext
  · grind
  · grind

/-- The standard topological simplex has the homotopy extension property
relative to its entire boundary, with no restriction on the target space. -/
theorem simplex_homotopy_extension (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z : simplexBoundary n, H (0, z) = f z) :
    ∃ g : C(Domain n, X), ∃ F : f.Homotopy g,
      ∀ t z, F (t, z.val) = H (t, z) := by
  let E := simplexHomotopyExtension f H hH
  let g : C(Domain n, X) := ⟨fun z => E (1, z), E.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, {
    toContinuousMap := E
    map_zero_left := simplexHomotopyExtension_zero f H hH
    map_one_left := fun _ => rfl }, ?_⟩
  exact simplexHomotopyExtension_boundary f H hH

end

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ}

/-- Coordinatewise straight-line interpolation stays in the standard simplex. -/
def simplexLinearHomotopy (f g : C(Y, Domain n)) : f.Homotopy g where
  toFun w := ⟨fun i => (1 - w.1) * (f w.2).val i + w.1 * (g w.2).val i, by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr w.1.property.2) ((f w.2).property.1 i))
        (mul_nonneg w.1.property.1 ((g w.2).property.1 i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (f w.2).property.2, (g w.2).property.2]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_fst.subtype_val).mul
      ((continuous_apply i).comp (f.continuous.comp continuous_snd).subtype_val)).add
      (continuous_fst.subtype_val.mul
        ((continuous_apply i).comp (g.continuous.comp continuous_snd).subtype_val))
  map_zero_left z := by
    simp
  map_one_left z := by
    simp

theorem simplexLinearHomotopy_fixed (f g : C(Y, Domain n)) z
    (h : f z = g z) t : simplexLinearHomotopy f g (t, z) = f z := by
  apply Subtype.ext
  funext i
  change (1 - t) * (f z).val i + t * (g z).val i = (f z).val i
  rw [h]
  ring

def simplexLinearHomotopyRel (f g : C(Y, Domain n)) S
    (h : ∀ z ∈ S, f z = g z) : ContinuousMap.HomotopyRel f g S where
  toHomotopy := simplexLinearHomotopy f g
  prop' t z hz := simplexLinearHomotopy_fixed f g z (h z hz) t

end FiniteChains.TopologicalSingular
