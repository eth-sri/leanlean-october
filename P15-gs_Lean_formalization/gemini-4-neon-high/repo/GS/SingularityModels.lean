module

public import GS.Defs
public import GS.SharedOrbit
public import GS.SphereObstruction
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Set Metric Filter Function
open scoped BigOperators Topology ContDiff ComplexOrder MatrixOrder

namespace GS.SingularityModels

section Normed
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

lemma rectEntry_cont {m n : ℕ} {β : Type*} [NormedAddCommGroup β] (i : Fin m) (j : Fin n) :
    Continuous (fun A : Matrix (Fin m) (Fin n) β => A i j) :=
  Metric.continuous_iff.mpr fun A ε hε => ⟨ε, hε, fun B hB => by
    have h1 : ‖B - A‖ < ε := by simpa [dist_eq_norm] using hB
    simpa [dist_eq_norm] using (Matrix.norm_lt_iff hε).mp h1 i j⟩

private lemma tendsto_rect_iff {α : Type*} {l : Filter α} {m n : ℕ} {β : Type*} [NormedAddCommGroup β]
    {f : α → Matrix (Fin m) (Fin n) β} {L : Matrix (Fin m) (Fin n) β} :
    Tendsto f l (𝓝 L) ↔ ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (L i j)) := by
  refine ⟨fun hf i j => ((rectEntry_cont i j).tendsto L).comp hf, fun hf => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  refine (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    Metric.tendsto_nhds.mp (hf i j) ε hε).mono fun x hx => ?_
  rw [dist_eq_norm, Matrix.norm_lt_iff hε]; exact fun i j => by simpa [dist_eq_norm] using hx i j

lemma continuous_rect_mk {X : Type*} [TopologicalSpace X] {m n : ℕ} {β : Type*} [NormedAddCommGroup β]
    {f : X → Matrix (Fin m) (Fin n) β} (h : ∀ i j, Continuous fun x => f x i j) : Continuous f :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_rect_iff.mpr fun i j => (h i j).continuousAt

/-! ### 1. Unified `[RCLike 𝕜]` polar uniqueness, compact quotient, and 3-factor block assembly -/

section UnifiedCore
variable {𝕜 : Type} [RCLike 𝕜]

abbrev M (n : ℕ) (𝕜 : Type) := Matrix (Fin n) (Fin n) 𝕜
abbrev UGrp (n : ℕ) (𝕜 : Type) [RCLike 𝕜] := {A : M n 𝕜 // IsU A}

private lemma matMul_cont {n : ℕ} : Continuous (fun p : M n 𝕜 × M n 𝕜 => p.1 * p.2) :=
  (GS.SharedOrbit.contDiff_matMul contDiff_fst contDiff_snd).continuous

private lemma matConj_cont {n : ℕ} : Continuous (fun A : M n 𝕜 => Aᴴ) :=
  GS.SharedOrbit.contDiff_matConjTranspose.continuous

private lemma positive_polar_unique {n : ℕ} {U V P Q : M n 𝕜}
    (hU : IsU U) (hV : IsU V) (hP : P.PosDef) (hQ : Q.PosDef) (he : U * P = V * Q) :
    U = V ∧ P = Q := by
  have hPQ : P = Q := (CFC.sq_eq_sq_iff P Q hP.posSemidef.nonneg hQ.posSemidef.nonneg).mp <| by
    simpa only [Matrix.conjTranspose_mul, hP.isHermitian.eq, hQ.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, ← Matrix.mul_assoc Vᴴ V,
      hU.1, hV.1, Matrix.one_mul, pow_two] using congrArg (fun T : M n 𝕜 => Tᴴ * T) he
  subst hPQ; exact ⟨hP.isUnit.mul_right_cancel he, rfl⟩

private lemma positive_polar_unique_right {n : ℕ} {U V P Q : M n 𝕜}
    (hU : IsU U) (hV : IsU V) (hP : P.PosDef) (hQ : Q.PosDef) (he : P * U = Q * V) :
    U = V ∧ P = Q := by
  obtain ⟨hUV, hPQ⟩ := positive_polar_unique hU.conjTranspose hV.conjTranspose hP hQ <| by
    simpa only [Matrix.conjTranspose_mul, hP.isHermitian.eq, hQ.isHermitian.eq] using
      congrArg Matrix.conjTranspose he
  exact ⟨Matrix.conjTranspose_injective hUV, hPQ⟩

private lemma posDef_conj_diagonal {n : ℕ} {U : M n 𝕜} (hU : IsU U) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Uᴴ * Matrix.diagonal (fun i => (d i : 𝕜)) * U).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change (Uᴴ * Matrix.diagonal (fun i => (d i : 𝕜)) * U)ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.diagonal_conjTranspose]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  · let y := U *ᵥ x
    have hy0 : y ≠ 0 := fun h => hx <| by
      simpa [y, Matrix.mulVec_mulVec, hU.1] using congrArg (Uᴴ *ᵥ ·) h
    have hdot : star x ⬝ᵥ ((Uᴴ * Matrix.diagonal (fun i => (d i : 𝕜)) * U) *ᵥ x) =
        ∑ i, ((d i * ‖y i‖ ^ 2 : ℝ) : 𝕜) := by
      set w := Matrix.diagonal (fun i => (d i : 𝕜)) *ᵥ y
      have hw : (Uᴴ * Matrix.diagonal (fun i => (d i : 𝕜)) * U) *ᵥ x = Uᴴ *ᵥ w := by
        simp only [w, y, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      have h1 : star x ⬝ᵥ (Uᴴ *ᵥ w) = star y ⬝ᵥ w := by
        simp only [dotProduct, y, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hw, h1]; simp only [w, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.ofReal_mul, RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def]; ring
    rw [hdot, ← map_sum, RCLike.ofReal_pos]
    obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by by_contra h; push Not at h; exact hy0 (funext h)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩

private lemma compact_equal_fibre_homeo {K Y Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    (F : K → Y) (G : K → Z) (hF : Continuous F) (hG : Continuous G)
    (hfib : ∀ x y, F x = F y ↔ G x = G y) :
    ∃ h : Set.range F ≃ₜ Set.range G, ∀ x, h ⟨F x, x, rfl⟩ = ⟨G x, x, rfl⟩ := by
  let F' : K → Set.range F := fun x => ⟨F x, x, rfl⟩
  let G' : K → Set.range G := fun x => ⟨G x, x, rfl⟩
  have hF' : Continuous F' := hF.subtype_mk _
  have hG' : Continuous G' := hG.subtype_mk _
  let toF : Set.range F → Set.range G := fun y => G' (Classical.choose y.2)
  let invF : Set.range G → Set.range F := fun z => F' (Classical.choose z.2)
  have hto : ∀ x, toF (F' x) = G' x := fun x =>
    Subtype.ext ((hfib _ _).mp (Classical.choose_spec (F' x).2))
  have hinv : ∀ x, invF (G' x) = F' x := fun x =>
    Subtype.ext ((hfib _ _).mpr (Classical.choose_spec (G' x).2))
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun ⟨_, x, hx⟩ => by rw [show (⟨_, x, hx⟩ : Set.range F) = F' x from Subtype.ext hx.symm, hto, hinv]
    right_inv := fun ⟨_, x, hx⟩ => by rw [show (⟨_, x, hx⟩ : Set.range G) = G' x from Subtype.ext hx.symm, hinv, hto]
    continuous_toFun := (hF'.isClosedMap.isQuotientMap hF' fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩).continuous_iff.mpr
      (by rwa [show toF ∘ F' = G' from funext hto])
    continuous_invFun := (hG'.isClosedMap.isQuotientMap hG' fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩).continuous_iff.mpr
      (by rwa [show invF ∘ G' = F' from funext hinv]) }, hto⟩

instance instCompactSpaceUGrp (n : ℕ) : CompactSpace (UGrp n 𝕜) :=
  isCompact_iff_compactSpace.mp GS.SharedOrbit.isCompact_isU

def assemble {q : ℕ} (L R : Fin q → M 2 𝕜) (A B : M q 𝕜) : M (q * 2) 𝕜 := fun u v =>
  let ri := finProdFinEquiv.symm u; let rj := finProdFinEquiv.symm v
  (L ri.1 * Matrix.diagonal ![A ri.1 rj.1, B ri.1 rj.1] * R rj.1) ri.2 rj.2

private def assembleH {q : ℕ} (L R : Fin q → M 2 𝕜) (H : Fin q → Fin q → M 2 𝕜) : M (q * 2) 𝕜 := fun u v =>
  let ri := finProdFinEquiv.symm u; let rj := finProdFinEquiv.symm v
  (L ri.1 * H ri.1 rj.1 * R rj.1) ri.2 rj.2

private def blockOf {q : ℕ} (X : M (q * 2) 𝕜) (i j : Fin q) : M 2 𝕜 := fun a b =>
  X (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))

@[simp] private lemma blockOf_assemble {q : ℕ} (L R : Fin q → M 2 𝕜) (A B : M q 𝕜) (i j : Fin q) :
    blockOf (assemble L R A B) i j = L i * Matrix.diagonal ![A i j, B i j] * R j := by
  ext a b; simp [blockOf, assemble]

@[simp] private lemma blockOf_assembleH {q : ℕ} (L R : Fin q → M 2 𝕜) (H : Fin q → Fin q → M 2 𝕜) (i j : Fin q) :
    blockOf (assembleH L R H) i j = L i * H i j * R j := by
  ext a b; simp [blockOf, assembleH]

omit [RCLike 𝕜] in
private lemma blockOf_injective {q : ℕ} {X Y : M (q * 2) 𝕜} (h : ∀ i j, blockOf X i j = blockOf Y i j) :
    X = Y := by
  ext u v
  simpa only [blockOf, Prod.mk.eta, Equiv.apply_symm_apply] using
    congrFun (congrFun (h (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1)
      (finProdFinEquiv.symm u).2) (finProdFinEquiv.symm v).2

def Family (q : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (M (q * 2) 𝕜) :=
  let P : M (q * 2) 𝕜 := pMat (scalarShuffle q 2)
  {X | ∃ B₁ B₂ B₃ : M (q * 2) 𝕜,
    Supp (fun i : Fin (q * 2) => i.val / 2) B₁ ∧
    Supp (fun i : Fin (q * 2) => i.val / q) B₂ ∧
    Supp (fun i : Fin (q * 2) => i.val / 2) B₃ ∧
    IsU B₁ ∧ IsU B₂ ∧ IsU B₃ ∧ X = B₃ * Pᴴ * B₂ * P * B₁}

def basePointK {q : ℕ} (Q₀ : M q 𝕜) : M (q * 2) 𝕜 :=
  assemble (fun _ => 1) (fun _ => 1) Q₀ Q₀

private lemma finProd_div_two {q : ℕ} (p : Fin q × Fin 2) : (finProdFinEquiv p).val / 2 = p.1.val := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]; have := p.2.isLt; omega

private lemma scalarShuffle_div_q {q : ℕ} (hq : 0 < q) (p : Fin q × Fin 2) :
    (scalarShuffle q 2 (finProdFinEquiv p)).val / q = p.2.val := by
  have hcast : ∀ {m n : ℕ} (h : m = n) (x : Fin m), (cast (congrArg Fin h) x).val = x.val := by
    rintro m _ rfl x; rfl
  rcases p with ⟨i, a⟩
  have hv : (scalarShuffle q 2 (finProdFinEquiv (i, a))).val = a.val * q + i.val := by
    simp only [scalarShuffle, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Equiv.cast_apply, hcast (Nat.mul_comm 2 q)]
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring
  rw [hv, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.isLt, zero_add]

private lemma isU_of_blk {N m k : ℕ} (e : Fin N ≃ Fin m × Fin k) {B : M N 𝕜}
    (hS : ∀ u v, (e u).1 ≠ (e v).1 → B u v = 0) (hU : IsU B) (i : Fin m) :
    IsU (fun a b => B (e.symm (i, a)) (e.symm (i, b))) := isU_of_left <| by
  ext a b
  have h1 : (Bᴴ * B) (e.symm (i, a)) (e.symm (i, b)) = (1 : M N 𝕜) (e.symm (i, a)) (e.symm (i, b)) := by rw [hU.1]
  rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i] at h1
  · simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] using h1
  · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by
      simp [Matrix.conjTranspose_apply, hS (e.symm (j, c)) (e.symm (i, a)) (by simp [hji])]
  · simp

private lemma isU_blkMat {N m k : ℕ} (e : Fin N ≃ Fin m × Fin k) (F : Fin m → UGrp k 𝕜) :
    IsU (fun u v : Fin N => if (e u).1 = (e v).1 then (F (e u).1).1 (e u).2 (e v).2 else 0) :=
  isU_of_left <| by
    ext u v
    rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
    by_cases h1 : (e u).1 = (e v).1
    · rw [Finset.sum_eq_single (e u).1]
      · have h1eq : (1 : M N 𝕜) u v = (1 : M k 𝕜) (e u).2 (e v).2 := by
          simp only [Matrix.one_apply]
          have : u = v ↔ (e u).2 = (e v).2 := by
            rw [← e.injective.eq_iff]; exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext h1 h⟩
          simp [this]
        rw [h1eq, ← (F (e u).1).2.1, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun c _ => by simp [Matrix.conjTranspose_apply, h1]
      · intro j _ hju; exact Finset.sum_eq_zero fun c _ => by simp [Matrix.conjTranspose_apply, hju]
      · simp
    · have huv : u ≠ v := fun h => h1 (by simp [h])
      simp only [Matrix.one_apply, huv, ite_false]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => ?_
      simp only [Matrix.conjTranspose_apply, Equiv.apply_symm_apply]
      by_cases hj : j = (e u).1
      · subst hj; simp [h1]
      · simp [hj]

private lemma prod_eq_assemble {q : ℕ} {B₁ B₂ B₃ : M (q * 2) 𝕜}
    {L R : Fin q → M 2 𝕜} {A B : M q 𝕜}
    (hS₁ : Supp (fun i : Fin (q * 2) => i.val / 2) B₁)
    (hS₃ : Supp (fun i : Fin (q * 2) => i.val / 2) B₃)
    (hL : ∀ i a b, B₃ (finProdFinEquiv (i, a)) (finProdFinEquiv (i, b)) = L i a b)
    (hR : ∀ j a b, B₁ (finProdFinEquiv (j, a)) (finProdFinEquiv (j, b)) = R j a b)
    (hmid : ∀ x y : Fin q × Fin 2,
      ((pMat (scalarShuffle q 2) : M (q * 2) 𝕜)ᴴ * B₂ * (pMat (scalarShuffle q 2) : M (q * 2) 𝕜))
        (finProdFinEquiv x) (finProdFinEquiv y) =
      if x.2 = y.2 then (if x.2 = 0 then A x.1 y.1 else B x.1 y.1) else 0) :
    B₃ * (pMat (scalarShuffle q 2) : M (q * 2) 𝕜)ᴴ * B₂ * (pMat (scalarShuffle q 2) : M (q * 2) 𝕜) * B₁ =
      assemble L R A B := by
  let P : M (q * 2) 𝕜 := pMat (scalarShuffle q 2)
  apply blockOf_injective; intro i j; ext a b
  rw [blockOf_assemble]
  set C : M (q * 2) 𝕜 := Pᴴ * B₂ * P
  change (B₃ * Pᴴ * B₂ * P * B₁) (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = _
  rw [show B₃ * Pᴴ * B₂ * P * B₁ = B₃ * C * B₁ by simp only [C, Matrix.mul_assoc]]
  simp only [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single i, hR]
    · congr 1; refine Finset.sum_congr rfl fun c _ => ?_
      rw [hL, hmid]
      by_cases hcd : c = d
      · subst hcd; rcases fin2_cases c with rfl | rfl <;> simp
      · simp [hcd]
    · intro k _ hki; exact Finset.sum_eq_zero fun c _ => by
        simp [hS₃ (finProdFinEquiv (i, a)) (finProdFinEquiv (k, c))
          (by dsimp only; rw [finProd_div_two, finProd_div_two]; exact Fin.val_ne_of_ne hki.symm)]
    · simp
  · intro k _ hkj; exact Finset.sum_eq_zero fun d _ => by
      simp [hS₁ (finProdFinEquiv (k, d)) (finProdFinEquiv (j, b))
        (by dsimp only; rw [finProd_div_two, finProd_div_two]; exact Fin.val_ne_of_ne hkj)]
  · simp

lemma mem_family_iff_assemble {q : ℕ} (hq : 0 < q) (X : M (q * 2) 𝕜) :
    X ∈ Family q 𝕜 ↔
      ∃ (L R : Fin q → UGrp 2 𝕜) (A B : UGrp q 𝕜),
        X = assemble (fun i => (L i).1) (fun j => (R j).1) A.1 B.1 := by
  let σ := scalarShuffle q 2
  let P : M (q * 2) 𝕜 := pMat σ
  let e1 : Fin (q * 2) ≃ Fin q × Fin 2 := finProdFinEquiv.symm
  let e2 : Fin (q * 2) ≃ Fin 2 × Fin q := (σ.symm.trans e1).trans (Equiv.prodComm _ _)
  have he1 : ∀ u : Fin (q * 2), u.val / 2 = (e1 u).1.val := fun u => by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply u]
    exact finProd_div_two _
  have he2 : ∀ u : Fin (q * 2), u.val / q = (e2 u).1.val := fun u => by
    conv_lhs => rw [← σ.apply_symm_apply u, ← finProdFinEquiv.apply_symm_apply (σ.symm u)]
    exact scalarShuffle_div_q hq _
  have hconjP : ∀ (B₂ : M (q * 2) 𝕜) (x y : Fin q × Fin 2),
      (Pᴴ * B₂ * P) (finProdFinEquiv x) (finProdFinEquiv y) =
        B₂ (σ (finProdFinEquiv x)) (σ (finProdFinEquiv y)) := fun B₂ x y => by
    rw [Matrix.mul_assoc, pMat_conjTranspose, pMat_mul, mul_pMat]; simp
  constructor
  · rintro ⟨B₁, B₂, B₃, hS₁, hS₂, hS₃, hU₁, hU₂, hU₃, rfl⟩
    have h1S : ∀ {B : M (q * 2) 𝕜}, Supp (fun i : Fin (q * 2) => i.val / 2) B →
        ∀ u v, (e1 u).1 ≠ (e1 v).1 → B u v = 0 :=
      fun hS u v h => hS u v (by dsimp only; rw [he1, he1]; exact Fin.val_ne_of_ne h)
    have h2S : ∀ u v, (e2 u).1 ≠ (e2 v).1 → B₂ u v = 0 :=
      fun u v h => hS₂ u v (by dsimp only; rw [he2, he2]; exact Fin.val_ne_of_ne h)
    refine ⟨fun i => ⟨_, isU_of_blk e1 (h1S hS₃) hU₃ i⟩, fun j => ⟨_, isU_of_blk e1 (h1S hS₁) hU₁ j⟩,
      ⟨_, isU_of_blk e2 h2S hU₂ 0⟩, ⟨_, isU_of_blk e2 h2S hU₂ 1⟩, ?_⟩
    refine prod_eq_assemble hS₁ hS₃ (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun ⟨xi, xa⟩ ⟨yi, ya⟩ => ?_
    rw [hconjP]
    by_cases hxy : xa = ya
    · subst hxy; rcases fin2_cases xa with rfl | rfl <;> simp [e2, e1]
    · simp only [hxy, ite_false]
      exact hS₂ _ _ (by dsimp only [σ]; rw [scalarShuffle_div_q hq, scalarShuffle_div_q hq]; exact Fin.val_ne_of_ne hxy)
  · rintro ⟨L, R, A, B, rfl⟩
    let B₁ : M (q * 2) 𝕜 := fun u v => if (e1 u).1 = (e1 v).1 then (R (e1 u).1).1 (e1 u).2 (e1 v).2 else 0
    let B₃ : M (q * 2) 𝕜 := fun u v => if (e1 u).1 = (e1 v).1 then (L (e1 u).1).1 (e1 u).2 (e1 v).2 else 0
    let M₂ : Fin 2 → UGrp q 𝕜 := ![A, B]
    let B₂ : M (q * 2) 𝕜 := fun u v => if (e2 u).1 = (e2 v).1 then (M₂ (e2 u).1).1 (e2 u).2 (e2 v).2 else 0
    have hS1 : ∀ (F : Fin q → UGrp 2 𝕜),
        Supp (fun i : Fin (q * 2) => i.val / 2)
          (fun u v => if (e1 u).1 = (e1 v).1 then (F (e1 u).1).1 (e1 u).2 (e1 v).2 else 0) :=
      fun F u v huv => ite_eq_right_iff.mpr fun h => (huv (by dsimp only; rw [he1, he1, h])).elim
    have hS2 : Supp (fun i : Fin (q * 2) => i.val / q) B₂ :=
      fun u v huv => ite_eq_right_iff.mpr fun h => (huv (by dsimp only; rw [he2, he2, h])).elim
    refine ⟨B₁, B₂, B₃, hS1 R, hS2, hS1 L, isU_blkMat e1 R, isU_blkMat e2 M₂, isU_blkMat e1 L, ?_⟩
    symm
    refine prod_eq_assemble (hS1 R) (hS1 L)
      (fun i a b => by simp only [B₃, e1, Equiv.symm_apply_apply, ite_true])
      (fun j a b => by simp only [B₁, e1, Equiv.symm_apply_apply, ite_true]) fun ⟨xi, xa⟩ ⟨yi, ya⟩ => ?_
    rw [hconjP]
    by_cases hxy : xa = ya
    · subst hxy; rcases fin2_cases xa with rfl | rfl <;>
        simp only [B₂, M₂, e2, e1, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
          Prod.swap_prod_mk, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
          show (1 : Fin 2) ≠ 0 by decide]
    · simp only [B₂, e2, e1, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, hxy, ite_false]

/-! ### 2. Unified dephasing, base-fibre uniqueness, and compactness full-family coverage -/

def PosAnchor {q : ℕ} (hq : 0 < q) (Q₀ A : M q 𝕜) : Prop :=
  let o : Fin q := ⟨0, hq⟩
  (∀ i, ∃ t : ℝ, 0 < t ∧ A i o = (t : 𝕜) * Q₀ i o) ∧
  (∀ j, ∃ t : ℝ, 0 < t ∧ A o j = (t : 𝕜) * Q₀ o j)

private lemma isU_diagonal_unit {n : ℕ} (d : Fin n → 𝕜) (hd : ∀ i, ‖d i‖ = 1) :
    IsU (Matrix.diagonal d) := isU_of_left <| by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; simp [RCLike.star_def, RCLike.conj_mul, hd i]

private lemma phase_dephase_entry {z qz : 𝕜} (hz : z ≠ 0) (hqz : qz ≠ 0) :
    let u : 𝕜 := (z / qz) / (‖z / qz‖ : 𝕜)
    ‖u‖ = 1 ∧ star u * z = (‖z / qz‖ : 𝕜) * qz ∧ 0 < ‖z / qz‖ := by
  intro u
  have hnpos : 0 < ‖z / qz‖ := norm_pos_iff.mpr (div_ne_zero hz hqz)
  have hn0 : (‖z / qz‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnpos.ne'
  refine ⟨by rw [norm_div, RCLike.norm_ofReal, abs_of_pos hnpos, div_self hnpos.ne'], ?_, hnpos⟩
  rw [show star u = star (z / qz) / (‖z / qz‖ : 𝕜) by simp [u, map_div₀], div_mul_eq_mul_div,
    show star (z / qz) * z = (star (z / qz) * (z / qz)) * qz by rw [mul_assoc, div_mul_cancel₀ _ hqz],
    RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, pow_two, RCLike.ofReal_mul,
    mul_assoc, mul_div_cancel_left₀ _ hn0]

private lemma diag2_conj_mul (x y : 𝕜) :
    (Matrix.diagonal ![x, y])ᴴ * Matrix.diagonal ![x, y] =
      Matrix.diagonal ![(‖x‖ ^ 2 : 𝕜), (‖y‖ ^ 2 : 𝕜)] := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1; ext a; rcases fin2_cases a with rfl | rfl <;> simp [RCLike.star_def, RCLike.conj_mul]

private lemma diag2_const (c : 𝕜) : Matrix.diagonal ![c, c] = c • (1 : M 2 𝕜) := by
  ext a b; rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp

private lemma diag2_isU {x y : 𝕜} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : IsU (Matrix.diagonal ![x, y]) :=
  isU_diagonal_unit ![x, y] fun a => by rcases fin2_cases a with rfl | rfl <;> simp [hx, hy]

private lemma base_fibre_moduli {q : ℕ} (Q₀ : M q 𝕜)
    (L R : Fin q → UGrp 2 𝕜) (A B : UGrp q 𝕜)
    (heq : assemble (fun i => (L i).1) (fun j => (R j).1) A.1 B.1 = basePointK Q₀) :
    ∀ i j, ‖A.1 i j‖ = ‖Q₀ i j‖ ∧ ‖B.1 i j‖ = ‖Q₀ i j‖ := fun i j => by
  have hblk := congrArg (fun X => blockOf X i j) heq
  rw [blockOf_assemble, basePointK, blockOf_assemble, Matrix.one_mul, Matrix.mul_one] at hblk
  have h := congrArg (fun T : M 2 𝕜 => (R j).1 * (Tᴴ * T) * (R j).1ᴴ) hblk
  have hdiag : Matrix.diagonal ![(‖A.1 i j‖ ^ 2 : 𝕜), (‖B.1 i j‖ ^ 2 : 𝕜)] =
      (‖Q₀ i j‖ ^ 2 : 𝕜) • (1 : M 2 𝕜) := by
    have hL : (L i).1ᴴ * (L i).1 = 1 := (L i).2.1
    have hR : (R j).1 * (R j).1ᴴ = 1 := (R j).2.2
    have hRHS : (Matrix.diagonal ![Q₀ i j, Q₀ i j])ᴴ * Matrix.diagonal ![Q₀ i j, Q₀ i j] =
        (‖Q₀ i j‖ ^ 2 : 𝕜) • (1 : M 2 𝕜) := by rw [diag2_conj_mul, diag2_const]
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L i).1ᴴ (L i).1,
      ← Matrix.mul_assoc (R j).1 (R j).1ᴴ, hL, hR, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc (Matrix.diagonal ![A.1 i j, B.1 i j])ᴴ, diag2_conj_mul, hRHS,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using h
  have h0 := congrArg (fun T : M 2 𝕜 => RCLike.re (T 0 0)) hdiag
  have h1 := congrArg (fun T : M 2 𝕜 => RCLike.re (T 1 1)) hdiag
  simp only [Matrix.diagonal_apply, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h0 h1
  exact ⟨by nlinarith [norm_nonneg (A.1 i j), norm_nonneg (Q₀ i j)],
         by nlinarith [norm_nonneg (B.1 i j), norm_nonneg (Q₀ i j)]⟩

private lemma base_fibre_dephased_unique {q : ℕ} (hq : 0 < q) (Q₀ : UGrp q 𝕜)
    (hne : ∀ i j, Q₀.1 i j ≠ 0) (L R : Fin q → UGrp 2 𝕜) (A B : UGrp q 𝕜)
    (hPA : PosAnchor hq Q₀.1 A.1) (hPB : PosAnchor hq Q₀.1 B.1)
    (heq : assemble (fun i => (L i).1) (fun j => (R j).1) A.1 B.1 = basePointK Q₀.1) :
    A.1 = Q₀.1 ∧ B.1 = Q₀.1 ∧
      (∀ i, (L i).1 * (R ⟨0, hq⟩).1 = 1) ∧ (∀ j, (R ⟨0, hq⟩).1ᴴ * (R j).1 = 1) := by
  let o : Fin q := ⟨0, hq⟩
  have hnorm_eq := base_fibre_moduli Q₀.1 L R A B heq
  have hblk : ∀ i j, (L i).1 * Matrix.diagonal ![A.1 i j, B.1 i j] * (R j).1 = Q₀.1 i j • (1 : M 2 𝕜) := fun i j => by
    simpa only [blockOf_assemble, basePointK, Matrix.one_mul, Matrix.mul_one, diag2_const] using
      congrArg (fun X => blockOf X i j) heq
  have hpos_eq : ∀ i j, (∃ t : ℝ, 0 < t ∧ A.1 i j = (t : 𝕜) * Q₀.1 i j) →
      (∃ t : ℝ, 0 < t ∧ B.1 i j = (t : 𝕜) * Q₀.1 i j) → A.1 i j = Q₀.1 i j ∧ B.1 i j = Q₀.1 i j := by
    rintro i j ⟨tA, htA, hA⟩ ⟨tB, htB, hB⟩
    have ⟨hnA, hnB⟩ := hnorm_eq i j
    rw [hA, norm_mul, RCLike.norm_ofReal, abs_of_pos htA] at hnA
    rw [hB, norm_mul, RCLike.norm_ofReal, abs_of_pos htB] at hnB
    have : 0 < ‖Q₀.1 i j‖ := norm_pos_iff.mpr (hne i j)
    exact ⟨by rw [hA, show tA = 1 by nlinarith, RCLike.ofReal_one, one_mul],
           by rw [hB, show tB = 1 by nlinarith, RCLike.ofReal_one, one_mul]⟩
  have hL : ∀ i, (L i).1 * (R o).1 = 1 := fun i => by
    have ⟨hA, hB⟩ := hpos_eq i o (hPA.1 i) (hPB.1 i)
    have h := hblk i o
    rw [hA, hB, diag2_const, Algebra.mul_smul_comm, Matrix.mul_one, Algebra.smul_mul_assoc] at h
    exact smul_right_injective (M 2 𝕜) (hne i o) h
  have hLi_eq : ∀ i, (L i).1 = (R o).1ᴴ := fun i => by
    rw [← Matrix.one_mul (R o).1ᴴ, ← hL i, Matrix.mul_assoc, (R o).2.2, Matrix.mul_one]
  have hR : ∀ j, (R o).1ᴴ * (R j).1 = 1 := fun j => by
    have ⟨hA, hB⟩ := hpos_eq o j (hPA.2 j) (hPB.2 j)
    have h := hblk o j
    rw [hA, hB, diag2_const, Algebra.mul_smul_comm, Matrix.mul_one, Algebra.smul_mul_assoc, hLi_eq o] at h
    exact smul_right_injective (M 2 𝕜) (hne o j) h
  have hRj_eq : ∀ j, (R j).1 = (R o).1 := fun j => by
    rw [← Matrix.mul_one (R o).1, ← hR j, ← Matrix.mul_assoc, (R o).2.2, Matrix.one_mul]
  have hdiag_eq : ∀ i j, Matrix.diagonal ![A.1 i j, B.1 i j] = Q₀.1 i j • (1 : M 2 𝕜) := fun i j => by
    have h := hblk i j; rw [hLi_eq i, hRj_eq j] at h
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (R o).1 (R o).1ᴴ, (R o).2.2,
      Matrix.one_mul, Matrix.mul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using
      congrArg (fun T : M 2 𝕜 => (R o).1 * T * (R o).1ᴴ) h
  exact ⟨Matrix.ext fun i j => by simpa using congrArg (fun T : M 2 𝕜 => T 0 0) (hdiag_eq i j),
         Matrix.ext fun i j => by simpa using congrArg (fun T : M 2 𝕜 => T 1 1) (hdiag_eq i j), hL, hR⟩

private def dOf {q : ℕ} (hq : 0 < q) (Q₀ X : M q 𝕜) (i : Fin q) : 𝕜 :=
  let o : Fin q := ⟨0, hq⟩; (X i o / Q₀ i o) / (‖X i o / Q₀ i o‖ : 𝕜)

private def eOf {q : ℕ} (hq : 0 < q) (Q₀ X : M q 𝕜) (j : Fin q) : 𝕜 :=
  let o : Fin q := ⟨0, hq⟩
  if j = o then 1
  else star ((star (dOf hq Q₀ X o) * X o j / Q₀ o j) / (‖star (dOf hq Q₀ X o) * X o j / Q₀ o j‖ : 𝕜))

private def deph {q : ℕ} (hq : 0 < q) (Q₀ X : M q 𝕜) : M q 𝕜 :=
  Matrix.diagonal (fun i => star (dOf hq Q₀ X i)) * X * Matrix.diagonal (eOf hq Q₀ X)

private lemma deph_props {q : ℕ} (hq : 0 < q) {Q₀ : M q 𝕜} (hne : ∀ i j, Q₀ i j ≠ 0)
    (X : UGrp q 𝕜) (hc : ∀ i, X.1 i ⟨0, hq⟩ ≠ 0) (hr : ∀ j, X.1 ⟨0, hq⟩ j ≠ 0) :
    (∀ i, ‖dOf hq Q₀ X.1 i‖ = 1) ∧ (∀ j, ‖eOf hq Q₀ X.1 j‖ = 1) ∧
    IsU (deph hq Q₀ X.1) ∧ PosAnchor hq Q₀ (deph hq Q₀ X.1) := by
  let o : Fin q := ⟨0, hq⟩
  have hd : ∀ i, ‖dOf hq Q₀ X.1 i‖ = 1 := fun i => (phase_dephase_entry (hc i) (hne i o)).1
  have hd0_ne : star (dOf hq Q₀ X.1 o) ≠ 0 := by
    intro h; have := hd o; rw [← norm_star, h, norm_zero] at this; norm_num at this
  have he : ∀ j, ‖eOf hq Q₀ X.1 j‖ = 1 := fun j => by
    dsimp only [eOf]; split_ifs
    · simp
    · rw [norm_star]; exact (phase_dephase_entry (mul_ne_zero hd0_ne (hr j)) (hne o j)).1
  have hcol : ∀ i, ∃ t : ℝ, 0 < t ∧ deph hq Q₀ X.1 i o = (t : 𝕜) * Q₀ i o := fun i => by
    have h := phase_dephase_entry (hc i) (hne i o)
    refine ⟨_, h.2.2, ?_⟩
    simp only [deph, Matrix.mul_diagonal, Matrix.diagonal_mul, show eOf hq Q₀ X.1 o = 1 by simp [eOf, o], mul_one]
    exact h.2.1
  refine ⟨hd, he, ((isU_diagonal_unit _ fun i => by rw [norm_star]; exact hd i).mul X.2).mul (isU_diagonal_unit _ he),
    hcol, fun j => ?_⟩
  by_cases hj : j = o
  · exact hj ▸ hcol o
  · have h := phase_dephase_entry (mul_ne_zero hd0_ne (hr j)) (hne o j)
    refine ⟨_, h.2.2, ?_⟩
    simp only [deph, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [show eOf hq Q₀ X.1 j = star ((star (dOf hq Q₀ X.1 o) * X.1 o j / Q₀ o j) /
      (‖star (dOf hq Q₀ X.1 o) * X.1 o j / Q₀ o j‖ : 𝕜)) by simp [eOf, o, hj],
      mul_comm (star (dOf hq Q₀ X.1 o) * X.1 o j)]
    exact h.2.1

private lemma deph_diag_cancel {q : ℕ} (hq : 0 < q) {Q₀ A B : M q 𝕜}
    (hdA : ∀ i, ‖dOf hq Q₀ A i‖ = 1) (heA : ∀ j, ‖eOf hq Q₀ A j‖ = 1)
    (hdB : ∀ i, ‖dOf hq Q₀ B i‖ = 1) (heB : ∀ j, ‖eOf hq Q₀ B j‖ = 1) (i j : Fin q) :
    Matrix.diagonal ![dOf hq Q₀ A i, dOf hq Q₀ B i] *
      Matrix.diagonal ![deph hq Q₀ A i j, deph hq Q₀ B i j] *
      Matrix.diagonal ![star (eOf hq Q₀ A j), star (eOf hq Q₀ B j)] =
      Matrix.diagonal ![A i j, B i j] := by
  have hmul1 : ∀ x : 𝕜, ‖x‖ = 1 → x * star x = 1 := fun x hx => by
    rw [mul_comm, RCLike.star_def, RCLike.conj_mul, hx, RCLike.ofReal_one, one_pow]
  have hcancel : ∀ {X : M q 𝕜}, (∀ i, ‖dOf hq Q₀ X i‖ = 1) → (∀ j, ‖eOf hq Q₀ X j‖ = 1) →
      dOf hq Q₀ X i * deph hq Q₀ X i j * star (eOf hq Q₀ X j) = X i j := fun {X} hdX heX => by
    simp only [deph, Matrix.mul_diagonal, Matrix.diagonal_mul]
    calc dOf hq Q₀ X i * (star (dOf hq Q₀ X i) * X i j * eOf hq Q₀ X j) * star (eOf hq Q₀ X j)
        = (dOf hq Q₀ X i * star (dOf hq Q₀ X i)) * X i j * (eOf hq Q₀ X j * star (eOf hq Q₀ X j)) := by ring
      _ = X i j := by rw [hmul1 _ (hdX i), hmul1 _ (heX j), one_mul, mul_one]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext a; fin_cases a
  · exact hcancel hdA heA
  · exact hcancel hdB heB

private lemma continuousAt_unitize {X : Type*} [TopologicalSpace X] {f : X → 𝕜} {x : X}
    (hf : ContinuousAt f x) (hne : f x ≠ 0) : ContinuousAt (fun y => f y / (‖f y‖ : 𝕜)) x :=
  hf.div (RCLike.continuous_ofReal.continuousAt.comp hf.norm)
    (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))

private lemma dOf_contAt {q : ℕ} (hq : 0 < q) {Q₀ X : M q 𝕜}
    (hne : ∀ i j, Q₀ i j ≠ 0) (hc : ∀ i, X i ⟨0, hq⟩ ≠ 0) (i : Fin q) :
    ContinuousAt (fun N => dOf hq Q₀ N i) X :=
  continuousAt_unitize (((rectEntry_cont i ⟨0, hq⟩).div_const _).continuousAt) (div_ne_zero (hc i) (hne i ⟨0, hq⟩))

private lemma eOf_contAt {q : ℕ} (hq : 0 < q) {Q₀ X : M q 𝕜}
    (hne : ∀ i j, Q₀ i j ≠ 0) (hc : ∀ i, X i ⟨0, hq⟩ ≠ 0) (hr : ∀ j, X ⟨0, hq⟩ j ≠ 0) (j : Fin q) :
    ContinuousAt (fun N => eOf hq Q₀ N j) X := by
  let o : Fin q := ⟨0, hq⟩
  by_cases hj : j = o
  · rw [show (fun N : M q 𝕜 => eOf hq Q₀ N j) = fun _ => 1 from funext fun _ => by simp [eOf, o, hj]]
    exact continuousAt_const
  · rw [show (fun N : M q 𝕜 => eOf hq Q₀ N j) = fun N =>
      star ((star (dOf hq Q₀ N o) * N o j / Q₀ o j) / (‖star (dOf hq Q₀ N o) * N o j / Q₀ o j‖ : 𝕜)) from
      funext fun _ => by simp [eOf, o, hj]]
    have hd0 : ‖dOf hq Q₀ X o‖ = 1 := (phase_dephase_entry (hc o) (hne o o)).1
    have hd0_ne : star (dOf hq Q₀ X o) ≠ 0 := by
      intro h; rw [← norm_star, h, norm_zero] at hd0; norm_num at hd0
    exact continuous_star.continuousAt.comp <| continuousAt_unitize
      (((continuous_star.continuousAt.comp (dOf_contAt hq hne hc o)).mul (rectEntry_cont o j).continuousAt).div_const _)
      (div_ne_zero (mul_ne_zero hd0_ne (hr j)) (hne o j))

private lemma deph_contAt {q : ℕ} (hq : 0 < q) {Q₀ X : M q 𝕜}
    (hne : ∀ i j, Q₀ i j ≠ 0) (hc : ∀ i, X i ⟨0, hq⟩ ≠ 0) (hr : ∀ j, X ⟨0, hq⟩ j ≠ 0) :
    ContinuousAt (deph hq Q₀) X := by
  rw [ContinuousAt, tendsto_rect_iff]; intro i j
  have hEq : (fun N : M q 𝕜 => deph hq Q₀ N i j) = fun N => star (dOf hq Q₀ N i) * N i j * eOf hq Q₀ N j :=
    funext fun N => by simp [deph, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change Tendsto (fun N : M q 𝕜 => deph hq Q₀ N i j) (𝓝 X) (𝓝 (deph hq Q₀ X i j))
  rw [hEq, congrFun hEq X]
  exact (((continuous_star.continuousAt.comp (dOf_contAt hq hne hc i)).mul
    (rectEntry_cont i j).continuousAt).mul (eOf_contAt hq hne hc hr j)).tendsto

private abbrev Param (q : ℕ) (𝕜 : Type) [RCLike 𝕜] :=
  (Fin q → UGrp 2 𝕜) × (Fin q → UGrp 2 𝕜) × UGrp q 𝕜 × UGrp q 𝕜

private lemma continuous_assemble {q : ℕ} :
    Continuous (fun q' : Param q 𝕜 => assemble (fun i => (q'.1 i).1) (fun j => (q'.2.1 j).1) q'.2.2.1.1 q'.2.2.2.1) := by
  refine continuous_rect_mk fun u v => ?_
  set ri := finProdFinEquiv.symm u; set rj := finProdFinEquiv.symm v
  have hD : Continuous (fun q' : Param q 𝕜 => Matrix.diagonal ![q'.2.2.1.1 ri.1 rj.1, q'.2.2.2.1 ri.1 rj.1]) :=
    continuous_rect_mk fun a b => by
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp
      · exact (rectEntry_cont ri.1 rj.1).comp (by fun_prop)
      · exact continuous_const
      · exact continuous_const
      · exact (rectEntry_cont ri.1 rj.1).comp (by fun_prop)
  exact (rectEntry_cont ri.2 rj.2).comp (matMul_cont.comp ((matMul_cont.comp
    ((by fun_prop : Continuous fun q' : Param q 𝕜 => (q'.1 ri.1).1).prodMk hD)).prodMk
    (by fun_prop : Continuous fun q' : Param q 𝕜 => (q'.2.1 rj.1).1)))

private def UOf {q : ℕ} (hq : 0 < q) (Q₀ : M q 𝕜)
    (R : Fin q → UGrp 2 𝕜) (A B : UGrp q 𝕜) : M 2 𝕜 :=
  Matrix.diagonal ![star (eOf hq Q₀ A.1 ⟨0, hq⟩), star (eOf hq Q₀ B.1 ⟨0, hq⟩)] * (R ⟨0, hq⟩).1

private def Ltilde {q : ℕ} (hq : 0 < q) (Q₀ : M q 𝕜)
    (L R : Fin q → UGrp 2 𝕜) (A B : UGrp q 𝕜) (i : Fin q) : M 2 𝕜 :=
  (L i).1 * Matrix.diagonal ![dOf hq Q₀ A.1 i, dOf hq Q₀ B.1 i] * UOf hq Q₀ R A B

private def Rtilde {q : ℕ} (hq : 0 < q) (Q₀ : M q 𝕜)
    (R : Fin q → UGrp 2 𝕜) (A B : UGrp q 𝕜) (j : Fin q) : M 2 𝕜 :=
  (UOf hq Q₀ R A B)ᴴ * (Matrix.diagonal ![star (eOf hq Q₀ A.1 j), star (eOf hq Q₀ B.1 j)] * (R j).1)

private lemma assemble_eq_tilde {q : ℕ} (hq : 0 < q) {Q₀ : M q 𝕜}
    (L R : Fin q → UGrp 2 𝕜) (A B : UGrp q 𝕜)
    (hdA : ∀ i, ‖dOf hq Q₀ A.1 i‖ = 1) (heA : ∀ j, ‖eOf hq Q₀ A.1 j‖ = 1)
    (hdB : ∀ i, ‖dOf hq Q₀ B.1 i‖ = 1) (heB : ∀ j, ‖eOf hq Q₀ B.1 j‖ = 1) :
    let U := UOf hq Q₀ R A B
    IsU U ∧
    assemble (fun i => (L i).1) (fun j => (R j).1) A.1 B.1 =
      assembleH (Ltilde hq Q₀ L R A B) (Rtilde hq Q₀ R A B)
        (fun i j => Uᴴ * Matrix.diagonal ![deph hq Q₀ A.1 i j, deph hq Q₀ B.1 i j] * U) := by
  have hU : IsU (UOf hq Q₀ R A B) :=
    (diag2_isU (by rw [norm_star]; exact heA _) (by rw [norm_star]; exact heB _)).mul (R ⟨0, hq⟩).2
  refine ⟨hU, blockOf_injective fun i j => ?_⟩
  rw [blockOf_assemble, blockOf_assembleH, ← deph_diag_cancel hq hdA heA hdB heB i j]
  simp only [Ltilde, Rtilde, Matrix.mul_assoc, ← Matrix.mul_assoc (UOf hq Q₀ R A B) (UOf hq Q₀ R A B)ᴴ,
    hU.2, Matrix.one_mul]

set_option maxHeartbeats 400000 in
private lemma tendsto_tilde_of_limit {q : ℕ} (hq : 0 < q) (Q₀ : UGrp q 𝕜)
    (hne : ∀ i j, Q₀.1 i j ≠ 0) (q_seq : ℕ → Param q 𝕜)
    (L0 R0 : Fin q → UGrp 2 𝕜) (A0 B0 : UGrp q 𝕜) (hφ_lim : Tendsto q_seq atTop (𝓝 (L0, R0, A0, B0)))
    (hAB_ne : ∀ i j, A0.1 i j ≠ 0 ∧ B0.1 i j ≠ 0)
    (hA_eq : deph hq Q₀.1 A0.1 = Q₀.1) (hB_eq : deph hq Q₀.1 B0.1 = Q₀.1)
    (hL_eq : ∀ i, Ltilde hq Q₀.1 L0 R0 A0 B0 i = 1) (hR_eq : ∀ j, Rtilde hq Q₀.1 R0 A0 B0 j = 1) :
    Tendsto (fun n => (q_seq n).2.2.1.1) atTop (𝓝 A0.1) ∧
    Tendsto (fun n => (q_seq n).2.2.2.1) atTop (𝓝 B0.1) ∧
    Tendsto (fun n => deph hq Q₀.1 (q_seq n).2.2.1.1) atTop (𝓝 Q₀.1) ∧
    Tendsto (fun n => deph hq Q₀.1 (q_seq n).2.2.2.1) atTop (𝓝 Q₀.1) ∧
    (∀ i, Tendsto (fun n => Ltilde hq Q₀.1 (q_seq n).1 (q_seq n).2.1 (q_seq n).2.2.1 (q_seq n).2.2.2 i) atTop (𝓝 (1 : M 2 𝕜))) ∧
    (∀ j, Tendsto (fun n => Rtilde hq Q₀.1 (q_seq n).2.1 (q_seq n).2.2.1 (q_seq n).2.2.2 j) atTop (𝓝 (1 : M 2 𝕜))) := by
  let o : Fin q := ⟨0, hq⟩
  have hAc := fun i => (hAB_ne i o).1; have hAr := fun j => (hAB_ne o j).1
  have hBc := fun i => (hAB_ne i o).2; have hBr := fun j => (hAB_ne o j).2
  have hA_lim : Tendsto (fun n => (q_seq n).2.2.1.1) atTop (𝓝 A0.1) :=
    ((by fun_prop : Continuous fun q' : Param q 𝕜 => q'.2.2.1.1).tendsto _).comp hφ_lim
  have hB_lim : Tendsto (fun n => (q_seq n).2.2.2.1) atTop (𝓝 B0.1) :=
    ((by fun_prop : Continuous fun q' : Param q 𝕜 => q'.2.2.2.1).tendsto _).comp hφ_lim
  have hL_lim : ∀ i, Tendsto (fun n => ((q_seq n).1 i).1) atTop (𝓝 (L0 i).1) := fun i =>
    ((by fun_prop : Continuous fun q' : Param q 𝕜 => (q'.1 i).1).tendsto _).comp hφ_lim
  have hR_lim : ∀ j, Tendsto (fun n => ((q_seq n).2.1 j).1) atTop (𝓝 (R0 j).1) := fun j =>
    ((by fun_prop : Continuous fun q' : Param q 𝕜 => (q'.2.1 j).1).tendsto _).comp hφ_lim
  have hdiag2 : ∀ {f g : ℕ → 𝕜} {a b : 𝕜}, Tendsto f atTop (𝓝 a) → Tendsto g atTop (𝓝 b) →
      Tendsto (fun n => (Matrix.diagonal ![f n, g n] : M 2 𝕜)) atTop (𝓝 (Matrix.diagonal ![a, b])) := fun hf hg =>
    tendsto_rect_iff.mpr fun i j => by rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [hf, hg]
  have hmul : ∀ {f g : ℕ → M 2 𝕜} {a b : M 2 𝕜}, Tendsto f atTop (𝓝 a) → Tendsto g atTop (𝓝 b) →
      Tendsto (fun n => f n * g n) atTop (𝓝 (a * b)) := fun hf hg => (matMul_cont.tendsto _).comp (hf.prodMk_nhds hg)
  have heStar : ∀ j, Tendsto (fun n => (Matrix.diagonal
      ![star (eOf hq Q₀.1 (q_seq n).2.2.1.1 j), star (eOf hq Q₀.1 (q_seq n).2.2.2.1 j)] : M 2 𝕜))
      atTop (𝓝 (Matrix.diagonal ![star (eOf hq Q₀.1 A0.1 j), star (eOf hq Q₀.1 B0.1 j)])) := fun j =>
    hdiag2 (continuous_star.continuousAt.tendsto.comp ((eOf_contAt hq hne hAc hAr j).tendsto.comp hA_lim))
      (continuous_star.continuousAt.tendsto.comp ((eOf_contAt hq hne hBc hBr j).tendsto.comp hB_lim))
  have hUOf_lim : Tendsto (fun n => UOf hq Q₀.1 (q_seq n).2.1 (q_seq n).2.2.1 (q_seq n).2.2.2) atTop
      (𝓝 (UOf hq Q₀.1 R0 A0 B0)) := hmul (heStar o) (hR_lim o)
  refine ⟨hA_lim, hB_lim, ?_, ?_, ?_, ?_⟩
  · have h1 := (deph_contAt hq hne hAc hAr).tendsto.comp hA_lim; rwa [hA_eq] at h1
  · have h1 := (deph_contAt hq hne hBc hBr).tendsto.comp hB_lim; rwa [hB_eq] at h1
  · intro i
    have h1 : Tendsto (fun n => Ltilde hq Q₀.1 (q_seq n).1 (q_seq n).2.1 (q_seq n).2.2.1 (q_seq n).2.2.2 i)
        atTop (𝓝 (Ltilde hq Q₀.1 L0 R0 A0 B0 i)) := hmul (hmul (hL_lim i) (hdiag2
      ((dOf_contAt hq hne hAc i).tendsto.comp hA_lim) ((dOf_contAt hq hne hBc i).tendsto.comp hB_lim))) hUOf_lim
    rwa [hL_eq i] at h1
  · intro j
    have h1 : Tendsto (fun n => Rtilde hq Q₀.1 (q_seq n).2.1 (q_seq n).2.2.1 (q_seq n).2.2.2 j)
        atTop (𝓝 (Rtilde hq Q₀.1 R0 A0 B0 j)) := hmul ((matConj_cont.tendsto _).comp hUOf_lim) (hmul (heStar j) (hR_lim j))
    rwa [hR_eq j] at h1

private def GoodRep {q : ℕ} (hq : 0 < q) (Q₀ : UGrp q 𝕜) (ε : ℝ) (X : M (q * 2) 𝕜) : Prop :=
  ∃ (L R : Fin q → UGrp 2 𝕜) (U : UGrp 2 𝕜) (A B : UGrp q 𝕜),
    (R ⟨0, hq⟩).1 = 1 ∧ (∀ i, dist (L i).1 1 < ε) ∧ (∀ j, dist (R j).1 1 < ε) ∧
    PosAnchor hq Q₀.1 A.1 ∧ PosAnchor hq Q₀.1 B.1 ∧ dist A.1 Q₀.1 < ε ∧ dist B.1 Q₀.1 < ε ∧
    X = assembleH (fun i => (L i).1) (fun j => (R j).1) (fun i j => U.1ᴴ * Matrix.diagonal ![A.1 i j, B.1 i j] * U.1)

private lemma exists_normalized_rep_near_base {q : ℕ} (hq : 0 < q) (Q₀ : UGrp q 𝕜)
    (hne : ∀ i j, Q₀.1 i j ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Set (M (q * 2) 𝕜)), IsOpen W ∧ basePointK Q₀.1 ∈ W ∧ ∀ X ∈ Family q 𝕜 ∩ W, GoodRep hq Q₀ ε X := by
  let o : Fin q := ⟨0, hq⟩
  suffices h : ∃ δ > 0, ∀ X ∈ Family q 𝕜, dist X (basePointK Q₀.1) < δ → GoodRep hq Q₀ ε X by
    obtain ⟨δ, hδ, hs⟩ := h; exact ⟨ball _ δ, isOpen_ball, mem_ball_self hδ, fun X hX => hs X hX.1 hX.2⟩
  by_contra hno; push Not at hno
  choose X hX_mem hX_dist hX_bad using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hrep : ∀ n, ∃ p : Param q 𝕜, X n = assemble (fun i => (p.1 i).1) (fun j => (p.2.1 j).1) p.2.2.1.1 p.2.2.2.1 := fun n => by
    obtain ⟨L, R, A, B, h⟩ := (mem_family_iff_assemble hq (X n)).mp (hX_mem n); exact ⟨(L, R, A, B), h⟩
  choose p hp using hrep
  obtain ⟨⟨L0, R0, A0, B0⟩, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq fun n => Set.mem_univ (p n)
  have hX_lim : Tendsto (fun n => X (φ n)) atTop (𝓝 (basePointK Q₀.1)) :=
    Metric.tendsto_atTop.mpr fun η hη => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn => (hX_dist (φ n)).trans <| (one_div_le_one_div_of_le (by positivity) ?_).trans_lt hN⟩
      have : (N : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hn.trans (hφ_mono.id_le n)); linarith
  have hass_lim : Tendsto (fun n => X (φ n)) atTop (𝓝 (assemble (fun i => (L0 i).1) (fun j => (R0 j).1) A0.1 B0.1)) := by
    simpa only [Function.comp_def, ← hp] using (continuous_assemble.tendsto (L0, R0, A0, B0)).comp hφ_lim
  have hlim_eq := tendsto_nhds_unique hass_lim hX_lim
  have hmod := base_fibre_moduli Q₀.1 L0 R0 A0 B0 hlim_eq
  have hAB_ne : ∀ i j, A0.1 i j ≠ 0 ∧ B0.1 i j ≠ 0 := fun i j =>
    ⟨norm_ne_zero_iff.mp ((hmod i j).1.trans_ne (norm_ne_zero_iff.mpr (hne i j))),
     norm_ne_zero_iff.mp ((hmod i j).2.trans_ne (norm_ne_zero_iff.mpr (hne i j)))⟩
  have hlimA := deph_props hq hne A0 (fun i => (hAB_ne i o).1) (fun j => (hAB_ne o j).1)
  have hlimB := deph_props hq hne B0 (fun i => (hAB_ne i o).2) (fun j => (hAB_ne o j).2)
  have hlim_ass : assemble
      (fun i => (L0 i).1 * Matrix.diagonal ![dOf hq Q₀.1 A0.1 i, dOf hq Q₀.1 B0.1 i])
      (fun j => Matrix.diagonal ![star (eOf hq Q₀.1 A0.1 j), star (eOf hq Q₀.1 B0.1 j)] * (R0 j).1)
      (deph hq Q₀.1 A0.1) (deph hq Q₀.1 B0.1) = basePointK Q₀.1 := by
    rw [← hlim_eq]; refine blockOf_injective fun i j => ?_
    rw [blockOf_assemble, blockOf_assemble, ← deph_diag_cancel hq hlimA.1 hlimA.2.1 hlimB.1 hlimB.2.1 i j]
    simp only [Matrix.mul_assoc]
  have hlim_uniq := base_fibre_dephased_unique hq Q₀ hne
    (fun i => ⟨(L0 i).1 * Matrix.diagonal ![dOf hq Q₀.1 A0.1 i, dOf hq Q₀.1 B0.1 i],
      (L0 i).2.mul (diag2_isU (hlimA.1 i) (hlimB.1 i))⟩)
    (fun j => ⟨Matrix.diagonal ![star (eOf hq Q₀.1 A0.1 j), star (eOf hq Q₀.1 B0.1 j)] * (R0 j).1,
      (diag2_isU (by rw [norm_star]; exact hlimA.2.1 j) (by rw [norm_star]; exact hlimB.2.1 j)).mul (R0 j).2⟩)
    ⟨deph hq Q₀.1 A0.1, hlimA.2.2.1⟩ ⟨deph hq Q₀.1 B0.1, hlimB.2.2.1⟩ hlimA.2.2.2 hlimB.2.2.2 hlim_ass
  obtain ⟨hA_lim, hB_lim, hdephA_lim, hdephB_lim, hLt_lim, hRt_lim⟩ :=
    tendsto_tilde_of_limit hq Q₀ hne (p ∘ φ) L0 R0 A0 B0 hφ_lim hAB_ne
      hlim_uniq.1 hlim_uniq.2.1 hlim_uniq.2.2.1 hlim_uniq.2.2.2
  have hev : ∀ {f : ℕ → M q 𝕜} {X : M q 𝕜}, Tendsto f atTop (𝓝 X) → (∀ i, X i o ≠ 0) → (∀ j, X o j ≠ 0) →
      ∀ᶠ n in atTop, (∀ i, f n i o ≠ 0) ∧ (∀ j, f n o j ≠ 0) := fun hf hc hr =>
    (eventually_all.mpr fun i => (((rectEntry_cont i o).tendsto _).comp hf).eventually_ne (hc i)).and
    (eventually_all.mpr fun j => (((rectEntry_cont o j).tendsto _).comp hf).eventually_ne (hr j))
  obtain ⟨n, hnA, hnB, hdA, hdB, hLε, hRε⟩ :=
    ((hev hA_lim (fun i => (hAB_ne i o).1) (fun j => (hAB_ne o j).1)).and
    ((hev hB_lim (fun i => (hAB_ne i o).2) (fun j => (hAB_ne o j).2)).and
    ((hdephA_lim.eventually (Metric.ball_mem_nhds Q₀.1 hε)).and
    ((hdephB_lim.eventually (Metric.ball_mem_nhds Q₀.1 hε)).and
    ((eventually_all.mpr fun i => (hLt_lim i).eventually (Metric.ball_mem_nhds 1 hε)).and
     (eventually_all.mpr fun j => (hRt_lim j).eventually (Metric.ball_mem_nhds 1 hε))))))).exists
  let qn := p (φ n)
  have hpA := deph_props hq hne qn.2.2.1 hnA.1 hnA.2
  have hpB := deph_props hq hne qn.2.2.2 hnB.1 hnB.2
  have ⟨hU_n, hEq_n⟩ := assemble_eq_tilde hq qn.1 qn.2.1 qn.2.2.1 qn.2.2.2 hpA.1 hpA.2.1 hpB.1 hpB.2.1
  exact hX_bad (φ n) ⟨
    fun i => ⟨Ltilde hq Q₀.1 qn.1 qn.2.1 qn.2.2.1 qn.2.2.2 i, ((qn.1 i).2.mul (diag2_isU (hpA.1 i) (hpB.1 i))).mul hU_n⟩,
    fun j => ⟨Rtilde hq Q₀.1 qn.2.1 qn.2.2.1 qn.2.2.2 j,
      hU_n.conjTranspose.mul ((diag2_isU (by rw [norm_star]; exact hpA.2.1 j) (by rw [norm_star]; exact hpB.2.1 j)).mul (qn.2.1 j).2)⟩,
    ⟨UOf hq Q₀.1 qn.2.1 qn.2.2.1 qn.2.2.2, hU_n⟩, ⟨deph hq Q₀.1 qn.2.2.1.1, hpA.2.2.1⟩, ⟨deph hq Q₀.1 qn.2.2.2.1, hpB.2.2.1⟩,
    hU_n.1, hLε, hRε, hpA.2.2.2, hpB.2.2.2, hdA, hdB, (hp (φ n)).trans hEq_n⟩

/-! ### 3. Unified local model homeomorphism and non-Euclidean transport -/

structure AxisSpec (𝕜 : Type) [RCLike 𝕜] (r : ℕ) where
  S : (Fin r → ℝ) → M 2 𝕜
  cont : Continuous S
  trace_zero : ∀ u, (S u).trace = 0
  neg : ∀ u, S (-u) = -S u
  inj : Function.Injective S
  diag_surj : ∀ u : Fin r → ℝ, (∑ i, u i ^ 2) = 1 →
    ∃ U : UGrp 2 𝕜, U.1ᴴ * Matrix.diagonal ![(1 : 𝕜), -1] * U.1 = S u
  of_unitary : ∀ U : UGrp 2 𝕜, ∃ u : Fin r → ℝ, (∑ i, u i ^ 2) = 1 ∧
    U.1ᴴ * Matrix.diagonal ![(1 : 𝕜), -1] * U.1 = S u

private lemma AxisSpec.sq_one {r : ℕ} (ax : AxisSpec 𝕜 r) {u : Fin r → ℝ}
    (hu : (∑ i, u i ^ 2) = 1) : ax.S u * ax.S u = 1 := by
  obtain ⟨U, hU⟩ := ax.diag_surj u hu
  have hsq : Matrix.diagonal ![(1 : 𝕜), -1] * Matrix.diagonal ![(1 : 𝕜), -1] = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext a; rcases fin2_cases a with rfl | rfl <;> simp
  rw [← hU]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.1 U.1ᴴ, U.2.2, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), hsq, U.2.1]

private lemma AxisSpec.ne_zero {r : ℕ} (ax : AxisSpec 𝕜 r) {u : Fin r → ℝ}
    (hu : (∑ i, u i ^ 2) = 1) : ax.S u ≠ 0 := fun h => by
  have h1 := ax.sq_one hu; rw [h, Matrix.zero_mul] at h1
  simpa using congrArg (fun T : M 2 𝕜 => T 0 0) h1

private lemma restrict_range_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {x₀ : X} {T : Set Y} {y₀ : Y} {R₁ : Set X} {R₂ : Set Y}
    (hR₁_sub : R₁ ⊆ S) (hR₂_sub : R₂ ⊆ T) (h : ↥R₁ ≃ₜ ↥R₂) (hxR₁ : x₀ ∈ R₁) (hyR₂ : y₀ ∈ R₂)
    (h0 : h ⟨x₀, hxR₁⟩ = ⟨y₀, hyR₂⟩)
    (W₁ : Set X) (hW₁ : IsOpen W₁) (hxW₁ : x₀ ∈ W₁) (hcov₁ : S ∩ W₁ ⊆ R₁)
    (W₂ : Set Y) (hW₂ : IsOpen W₂) (hyW₂ : y₀ ∈ W₂) (hcov₂ : T ∩ W₂ ⊆ R₂) :
    ∃ (U : Set X) (_ : IsOpen U) (hxU : x₀ ∈ U) (V : Set Y) (_ : IsOpen V) (hyV : y₀ ∈ V)
      (φ : ↥(S ∩ U) ≃ₜ ↥(T ∩ V)), φ ⟨x₀, hR₁_sub hxR₁, hxU⟩ = ⟨y₀, hR₂_sub hyR₂, hyV⟩ := by
  obtain ⟨O₂, hO₂, e₁, he₁, hO₂_iff⟩ := GS.SphereObstruction.homeo_restrict_open h hW₁
  obtain ⟨O₁, hO₁, e₂, he₂, hO₁_iff⟩ := GS.SphereObstruction.homeo_restrict_open e₁.symm hW₂
  have hU_eq : S ∩ (W₁ ∩ O₁) = (R₁ ∩ W₁) ∩ O₁ :=
    Subset.antisymm (fun x hx => ⟨⟨hcov₁ ⟨hx.1, hx.2.1⟩, hx.2.1⟩, hx.2.2⟩)
      fun x hx => ⟨hR₁_sub hx.1.1, hx.1.2, hx.2⟩
  have hV_eq : T ∩ (W₂ ∩ O₂) = (R₂ ∩ O₂) ∩ W₂ :=
    Subset.antisymm (fun y hy => ⟨⟨hcov₂ ⟨hy.1, hy.2.1⟩, hy.2.2⟩, hy.2.1⟩)
      fun y hy => ⟨hR₂_sub hy.1.1, hy.2, hy.1.2⟩
  have hyO₂ : y₀ ∈ O₂ := (hO₂_iff ⟨y₀, hyR₂⟩).mpr (by rw [← h0, h.symm_apply_apply]; exact hxW₁)
  have he₁0 : e₁ ⟨x₀, hxR₁, hxW₁⟩ = ⟨y₀, hyR₂, hyO₂⟩ := Subtype.ext ((he₁ _).trans (congrArg Subtype.val h0))
  have hxO₁ : x₀ ∈ O₁ := (hO₁_iff ⟨x₀, hxR₁, hxW₁⟩).mpr (by rw [e₁.symm_symm, he₁0]; exact hyW₂)
  have he₂0 : e₂ ⟨y₀, ⟨hyR₂, hyO₂⟩, hyW₂⟩ = ⟨x₀, ⟨hxR₁, hxW₁⟩, hxO₁⟩ := Subtype.ext <|
    (he₂ _).trans (by rw [← he₁0, e₁.symm_apply_apply])
  refine ⟨W₁ ∩ O₁, hW₁.inter hO₁, ⟨hxW₁, hxO₁⟩, W₂ ∩ O₂, hW₂.inter hO₂, ⟨hyW₂, hyO₂⟩,
    (Homeomorph.setCongr hU_eq).trans (e₂.symm.trans (Homeomorph.setCongr hV_eq.symm)),
    Subtype.ext <| by change (e₂.symm ⟨x₀, ⟨hxR₁, hxW₁⟩, hxO₁⟩).1 = y₀; rw [← he₂0, e₂.symm_apply_apply]⟩

private lemma outer_eq_iff {r d : ℕ} {u₁ u₂ : Fin r → ℝ} {z₁ z₂ : Fin d → ℝ}
    (hu₁ : (∑ a, u₁ a ^ 2) = 1) (hu₂ : (∑ a, u₂ a ^ 2) = 1) :
    (∀ a b, u₁ a * z₁ b = u₂ a * z₂ b) ↔
      (z₁ = 0 ∧ z₂ = 0) ∨ (u₁ = u₂ ∧ z₁ = z₂) ∨ (u₁ = -u₂ ∧ z₁ = -z₂) := by
  refine ⟨fun h => ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) a b <;> simp⟩
  by_cases hz₁ : z₁ = 0
  · left; refine ⟨hz₁, funext fun b => sq_eq_zero_iff.mp ?_⟩
    rw [← one_mul (z₂ b ^ 2), ← hu₂, Finset.sum_mul]
    exact Finset.sum_eq_zero fun a _ => by
      have h1 := h a b; rw [hz₁, Pi.zero_apply, mul_zero] at h1
      linear_combination -(u₂ a * z₂ b) * h1
  · right
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, z₁ b₀ ≠ 0 := by by_contra hall; push Not at hall; exact hz₁ (funext hall)
    have hsq : z₁ b₀ ^ 2 = z₂ b₀ ^ 2 := by
      have hs : ∀ (u : Fin r → ℝ) (t : ℝ), (∑ a, u a ^ 2) = 1 → t ^ 2 = ∑ a, (u a * t) ^ 2 := fun u t hu => by
        rw [← one_mul (t ^ 2), ← hu, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [hs u₁ _ hu₁, hs u₂ _ hu₂]; exact Finset.sum_congr rfl fun a _ => by rw [h a b₀]
    have hcase : ∀ ε : ℝ, ε ^ 2 = 1 → z₂ b₀ = ε * z₁ b₀ → u₁ = ε • u₂ ∧ z₁ = ε • z₂ := fun ε hε hzb => by
      have hu : u₁ = ε • u₂ := funext fun a => mul_right_cancel₀ hb₀ (by
        simp only [Pi.smul_apply, smul_eq_mul]; linear_combination h a b₀ + u₂ a * hzb)
      refine ⟨hu, funext fun b => sub_eq_zero.mp ?_⟩
      rw [← one_mul (z₁ b - (ε • z₂) b), ← hu₂, Finset.sum_mul]
      exact Finset.sum_eq_zero fun a _ => by
        have h1 := h a b; rw [hu] at h1; simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
        linear_combination u₂ a * ε * h1 - u₂ a ^ 2 * z₁ b * hε
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
    · left; simpa using hcase 1 (by norm_num) (by linarith)
    · right; simpa using hcase (-1) (by norm_num) (by linarith)

theorem local_model_not_euclidean {q r d m_U : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (Q₀ : UGrp q 𝕜) (hne : ∀ i j, Q₀.1 i j ≠ 0) (ax : AxisSpec 𝕜 r)
    (ρ_U : ℝ) (hρ_U : 0 < ρ_U) (φ_U : (Fin m_U → ℝ) → UGrp 2 𝕜)
    (hφ_U_cont : ContinuousOn φ_U (closedBall 0 ρ_U)) (hφ_U_inj : Set.InjOn φ_U (closedBall 0 ρ_U))
    (hφ_U_zero : (φ_U 0).1 = 1) (ε_U : ℝ) (hε_U : 0 < ε_U)
    (hφ_U_surj : ∀ U : UGrp 2 𝕜, dist U.1 1 < ε_U → ∃ x ∈ closedBall (0 : Fin m_U → ℝ) ρ_U, φ_U x = U)
    (δ : ℝ) (hδ : 0 < δ) (ψ : (Fin d → ℝ) → UGrp q 𝕜)
    (hψ_cont : ContinuousOn ψ (closedBall 0 (2 * δ))) (hψ_inj : Set.InjOn ψ (closedBall 0 (2 * δ)))
    (hψ_zero : ψ 0 = Q₀) (hψ_pos : ∀ x ∈ closedBall (0 : Fin d → ℝ) (2 * δ), PosAnchor hq Q₀.1 (ψ x).1)
    (ε_ψ : ℝ) (hε_ψ : 0 < ε_ψ)
    (hψ_surj : ∀ A : UGrp q 𝕜, PosAnchor hq Q₀.1 A.1 → dist A.1 Q₀.1 < ε_ψ →
      ∃ x ∈ closedBall (0 : Fin d → ℝ) δ, ψ x = A)
    (hcone : ¬ EuclideanAtSubset (GS.SphereObstruction.RankOneCone ((2 * q - 1) * m_U + d) r d) (0, 0)) :
    ¬ EuclideanAtSubset (Family q 𝕜) (basePointK Q₀.1) := by
  let o : Fin q := ⟨0, hq⟩
  let e : ℕ := (2 * q - 1) * m_U + d
  have hcard : Fintype.card ((Fin q × Fin m_U) ⊕ (Fin (q - 1) × Fin m_U) ⊕ Fin d) = e := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, e]
    rw [← Nat.add_assoc, ← add_mul, show q + (q - 1) = 2 * q - 1 by omega]
  let idx : ((Fin q × Fin m_U) ⊕ (Fin (q - 1) × Fin m_U) ⊕ Fin d) ≃ Fin e := Fintype.equivFinOfCardEq hcard
  let BoxU := closedBall (0 : Fin m_U → ℝ) ρ_U
  let BoxD := closedBall (0 : Fin d → ℝ) δ
  let Sph := GS.SphereObstruction.UnitSphere (GS.SphereObstruction.E r)
  have : CompactSpace BoxU := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 ρ_U)
  have : CompactSpace BoxD := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 δ)
  have : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let K := (Fin q → BoxU) × (Fin (q - 1) → BoxU) × BoxD × BoxD × Sph
  have hsum_in : ∀ c z : BoxD, c.1 + z.1 ∈ closedBall (0 : Fin d → ℝ) (2 * δ) ∧
      c.1 - z.1 ∈ closedBall (0 : Fin d → ℝ) (2 * δ) := fun c z =>
    ⟨mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp c.2, mem_closedBall_zero_iff.mp z.2])),
     mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp c.2, mem_closedBall_zero_iff.mp z.2]))⟩
  let LOf : (Fin q → BoxU) → Fin q → M 2 𝕜 := fun α i => (φ_U (α i).1).1
  let ROf : (Fin (q - 1) → BoxU) → Fin q → M 2 𝕜 := fun β j =>
    if hj : j.1 = 0 then 1 else (φ_U (β ⟨j.1 - 1, by omega⟩).1).1
  let HOf : BoxD → BoxD → Sph → Fin q → Fin q → M 2 𝕜 := fun c z u i j =>
    let A := (ψ (c.1 + z.1)).1; let B := (ψ (c.1 - z.1)).1
    (((A i j + B i j) / 2) • (1 : M 2 𝕜)) + (((A i j - B i j) / 2) • ax.S u.1.ofLp)
  let F : K → M (q * 2) 𝕜 := fun p => assembleH (LOf p.1) (ROf p.2.1) (HOf p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  let G : K → (Fin e → ℝ) × Matrix (Fin r) (Fin d) ℝ := fun p =>
    (fun k => match idx.symm k with
      | Sum.inl (i, a) => (p.1 i).1 a
      | Sum.inr (Sum.inl (j, a)) => (p.2.1 j).1 a
      | Sum.inr (Sum.inr l) => p.2.2.1.1 l,
     fun a b => p.2.2.2.2.1.ofLp a * p.2.2.2.1.1 b)
  have hu_sq : ∀ u : Sph, (∑ a : Fin r, u.1.ofLp a ^ 2) = 1 := fun u => by
    have h2 := EuclideanSpace.norm_sq_eq u.1
    rw [mem_sphere_zero_iff_norm.mp u.2, one_pow] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2.symm
  have hα_c : ∀ i, Continuous (fun p : K => (p.1 i).1) := fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have hβ_c : ∀ j, Continuous (fun p : K => (p.2.1 j).1) := fun j => continuous_subtype_val.comp ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
  have hc_c : Continuous (fun p : K => p.2.2.1.1) := continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hz_c : Continuous (fun p : K => p.2.2.2.1.1) := continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hu_c : Continuous (fun p : K => p.2.2.2.2.1.ofLp) := (continuous_pi fun a => PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) a).comp
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hF_cont : Continuous F := continuous_rect_mk fun u v => by
    set ri := finProdFinEquiv.symm u; set rj := finProdFinEquiv.symm v
    have hL : Continuous (fun p : K => LOf p.1 ri.1) :=
      continuous_subtype_val.comp (hφ_U_cont.comp_continuous (hα_c ri.1) fun p => (p.1 ri.1).2)
    have hR : Continuous (fun p : K => ROf p.2.1 rj.1) := by
      dsimp only [ROf]; by_cases hj : rj.1.1 = 0
      · simp only [hj, dite_true]; exact continuous_const
      · simp only [hj, dite_false]
        exact continuous_subtype_val.comp (hφ_U_cont.comp_continuous (hβ_c _) fun p => (p.2.1 _).2)
    have hA : Continuous (fun p : K => (ψ (p.2.2.1.1 + p.2.2.2.1.1)).1 ri.1 rj.1) :=
      (rectEntry_cont ri.1 rj.1).comp (continuous_subtype_val.comp (hψ_cont.comp_continuous (hc_c.add hz_c) fun p => (hsum_in _ _).1))
    have hB : Continuous (fun p : K => (ψ (p.2.2.1.1 - p.2.2.2.1.1)).1 ri.1 rj.1) :=
      (rectEntry_cont ri.1 rj.1).comp (continuous_subtype_val.comp (hψ_cont.comp_continuous (hc_c.sub hz_c) fun p => (hsum_in _ _).2))
    exact (rectEntry_cont ri.2 rj.2).comp (matMul_cont.comp ((matMul_cont.comp (hL.prodMk
      ((((hA.add hB).div_const 2).smul continuous_const).add (((hA.sub hB).div_const 2).smul (ax.cont.comp hu_c))))).prodMk hR))
  have hG_cont : Continuous G := Continuous.prodMk (continuous_pi fun k => by
    cases idx.symm k with
    | inl p1 => exact (continuous_apply p1.2).comp (hα_c p1.1)
    | inr p2 => cases p2 with
      | inl p21 => exact (continuous_apply p21.2).comp (hβ_c p21.1)
      | inr l => exact (continuous_apply l).comp hc_c)
    (continuous_rect_mk fun a b => ((continuous_apply a).comp hu_c).mul ((continuous_apply b).comp hz_c))
  have hH_diag : ∀ (a b : 𝕜) (U : UGrp 2 𝕜) (u : Fin r → ℝ),
      U.1ᴴ * Matrix.diagonal ![(1 : 𝕜), -1] * U.1 = ax.S u →
      (((a + b) / 2) • (1 : M 2 𝕜)) + (((a - b) / 2) • ax.S u) = U.1ᴴ * Matrix.diagonal ![a, b] * U.1 := fun a b U u hU => by
    have hsplit : ((a + b) / 2) • (1 : M 2 𝕜) + ((a - b) / 2) • Matrix.diagonal ![(1 : 𝕜), -1] =
        Matrix.diagonal ![a, b] := by
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp <;> ring
    rw [← hU, ← hsplit, mul_add, add_mul]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, U.2.1]
  have hRU : ∀ (β : Fin (q - 1) → BoxU) j, IsU (ROf β j) := fun β j => by
    dsimp only [ROf]; split_ifs; exact isU_one; exact (φ_U _).2
  have hF_sub : Set.range F ⊆ Family q 𝕜 := by
    rintro _ ⟨⟨α, β, c, z, u⟩, rfl⟩
    obtain ⟨U, hU⟩ := ax.diag_surj u.1.ofLp (hu_sq u)
    rw [mem_family_iff_assemble hq]
    refine ⟨fun i => ⟨_, (φ_U (α i).1).2.mul U.2.conjTranspose⟩, fun j => ⟨_, U.2.mul (hRU β j)⟩,
      ψ (c.1 + z.1), ψ (c.1 - z.1), blockOf_injective fun i j => ?_⟩
    rw [blockOf_assemble, blockOf_assembleH]; simp only [HOf, LOf, hH_diag _ _ U _ hU, Matrix.mul_assoc]
  have hG_sub : Set.range G ⊆ GS.SphereObstruction.RankOneCone e r d := by
    rintro _ ⟨p, rfl⟩
    rw [GS.SphereObstruction.RankOneCone, Set.mem_ofPred_eq, GS.SphereObstruction.matrix_rank_le_one_iff]
    exact ⟨p.2.2.2.2.1.ofLp, p.2.2.2.1.1, fun _ _ => rfl⟩
  have hfib : ∀ p₁ p₂ : K, F p₁ = F p₂ ↔ G p₁ = G p₂ := by
    rintro ⟨α₁, β₁, c₁, z₁, u₁⟩ ⟨α₂, β₂, c₂, z₂, u₂⟩
    have hpack : (G (α₁, β₁, c₁, z₁, u₁)).1 = (G (α₂, β₂, c₂, z₂, u₂)).1 ↔ α₁ = α₂ ∧ β₁ = β₂ ∧ c₁ = c₂ :=
      ⟨fun h => ⟨funext fun i => Subtype.ext <| funext fun a => by simpa [G] using congrFun h (idx (Sum.inl (i, a))),
          funext fun j => Subtype.ext <| funext fun a => by simpa [G] using congrFun h (idx (Sum.inr (Sum.inl (j, a)))),
          Subtype.ext <| funext fun l => by simpa [G] using congrFun h (idx (Sum.inr (Sum.inr l)))⟩,
       by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
    have houter : (G (α₁, β₁, c₁, z₁, u₁)).2 = (G (α₂, β₂, c₂, z₂, u₂)).2 ↔
        (z₁.1 = 0 ∧ z₂.1 = 0) ∨ (u₁.1.ofLp = u₂.1.ofLp ∧ z₁.1 = z₂.1) ∨ (u₁.1.ofLp = -u₂.1.ofLp ∧ z₁.1 = -z₂.1) := by
      rw [← outer_eq_iff (hu_sq u₁) (hu_sq u₂)]; exact ⟨fun h a b => congrFun (congrFun h a) b, Matrix.ext⟩
    constructor
    · intro hF
      obtain ⟨U₁, hU₁⟩ := ax.diag_surj u₁.1.ofLp (hu_sq u₁)
      obtain ⟨U₂, hU₂⟩ := ax.diag_surj u₂.1.ofLp (hu_sq u₂)
      have hblk : ∀ i j, LOf α₁ i * HOf c₁ z₁ u₁ i j * ROf β₁ j = LOf α₂ i * HOf c₂ z₂ u₂ i j * ROf β₂ j := fun i j => by
        simpa only [F, blockOf_assembleH] using congrArg (fun X => blockOf X i j) hF
      have hPos_entry : ∀ (c z : BoxD) (u : Sph) (U : UGrp 2 𝕜),
          U.1ᴴ * Matrix.diagonal ![(1 : 𝕜), -1] * U.1 = ax.S u.1.ofLp →
          ∀ i j, (∃ t : ℝ, 0 < t ∧ (ψ (c.1 + z.1)).1 i j = (t : 𝕜) * Q₀.1 i j) →
                 (∃ t : ℝ, 0 < t ∧ (ψ (c.1 - z.1)).1 i j = (t : 𝕜) * Q₀.1 i j) →
          ((Q₀.1 i j)⁻¹ • HOf c z u i j).PosDef := by
        rintro c z u U hU i j ⟨tA, htA, hA⟩ ⟨tB, htB, hB⟩
        have hD : (Q₀.1 i j)⁻¹ • Matrix.diagonal ![(ψ (c.1 + z.1)).1 i j, (ψ (c.1 - z.1)).1 i j] =
            Matrix.diagonal (fun a : Fin 2 => ((![tA, tB] a : ℝ) : 𝕜)) := by
          ext a b; rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
            simp [hA, hB] <;> field_simp [hne i j]
        have hEq : (Q₀.1 i j)⁻¹ • HOf c z u i j =
            U.1ᴴ * Matrix.diagonal (fun a : Fin 2 => ((![tA, tB] a : ℝ) : 𝕜)) * U.1 := by
          dsimp only [HOf]; rw [hH_diag _ _ U _ hU, ← Matrix.smul_mul, ← Matrix.mul_smul, hD]
        rw [hEq]; exact posDef_conj_diagonal U.2 fun a => by rcases fin2_cases a with rfl | rfl <;> simp [htA, htB]
      have hL_eq : ∀ i, LOf α₁ i = LOf α₂ i := fun i => by
        have h := hblk i o; simp only [ROf, o, dite_true, Matrix.mul_one] at h
        exact (positive_polar_unique (φ_U (α₁ i).1).2 (φ_U (α₂ i).1).2
          (hPos_entry c₁ z₁ u₁ U₁ hU₁ i o ((hψ_pos _ (hsum_in c₁ z₁).1).1 i) ((hψ_pos _ (hsum_in c₁ z₁).2).1 i))
          (hPos_entry c₂ z₂ u₂ U₂ hU₂ i o ((hψ_pos _ (hsum_in c₂ z₂).1).1 i) ((hψ_pos _ (hsum_in c₂ z₂).2).1 i))
          (by rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, h])).1
      have hα : α₁ = α₂ := funext fun i => Subtype.ext <| hφ_U_inj (α₁ i).2 (α₂ i).2 (Subtype.ext (hL_eq i))
      have hR_eq : ∀ j, ROf β₁ j = ROf β₂ j := fun j => by
        have h := hblk o j; rw [hL_eq o] at h
        have hLU : (LOf α₂ o)ᴴ * LOf α₂ o = 1 := (φ_U (α₂ o).1).2.1
        have hc : HOf c₁ z₁ u₁ o j * ROf β₁ j = HOf c₂ z₂ u₂ o j * ROf β₂ j := by
          simpa only [← Matrix.mul_assoc, hLU, Matrix.one_mul] using congrArg ((LOf α₂ o)ᴴ * ·) h
        exact (positive_polar_unique_right (hRU β₁ j) (hRU β₂ j)
          (hPos_entry c₁ z₁ u₁ U₁ hU₁ o j ((hψ_pos _ (hsum_in c₁ z₁).1).2 j) ((hψ_pos _ (hsum_in c₁ z₁).2).2 j))
          (hPos_entry c₂ z₂ u₂ U₂ hU₂ o j ((hψ_pos _ (hsum_in c₂ z₂).1).2 j) ((hψ_pos _ (hsum_in c₂ z₂).2).2 j))
          (by rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hc])).1
      have hβ : β₁ = β₂ := funext fun j => Subtype.ext <| by
        have h := hR_eq ⟨j.1 + 1, by omega⟩
        simp only [ROf, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel] at h
        exact hφ_U_inj (β₁ j).2 (β₂ j).2 (Subtype.ext h)
      have hH_eq : ∀ i j, HOf c₁ z₁ u₁ i j = HOf c₂ z₂ u₂ i j := fun i j => by
        have h := hblk i j; rw [hL_eq i, hR_eq j] at h
        have hLU : (LOf α₂ i)ᴴ * LOf α₂ i = 1 := (φ_U (α₂ i).1).2.1
        have hRU2 : ROf β₂ j * (ROf β₂ j)ᴴ = 1 := (hRU β₂ j).2
        calc HOf c₁ z₁ u₁ i j = (LOf α₂ i)ᴴ * (LOf α₂ i * HOf c₁ z₁ u₁ i j * ROf β₂ j) * (ROf β₂ j)ᴴ := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLU, Matrix.one_mul, Matrix.mul_assoc, hRU2, Matrix.mul_one]
          _ = (LOf α₂ i)ᴴ * (LOf α₂ i * HOf c₂ z₂ u₂ i j * ROf β₂ j) * (ROf β₂ j)ᴴ := by rw [h]
          _ = HOf c₂ z₂ u₂ i j := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLU, Matrix.one_mul, Matrix.mul_assoc, hRU2, Matrix.mul_one]
      set A₁ := (ψ (c₁.1 + z₁.1)).1; set B₁ := (ψ (c₁.1 - z₁.1)).1
      set A₂ := (ψ (c₂.1 + z₂.1)).1; set B₂ := (ψ (c₂.1 - z₂.1)).1
      have hsum_AB : ∀ i j, A₁ i j + B₁ i j = A₂ i j + B₂ i j := fun i j => by
        have ht := congrArg Matrix.trace (hH_eq i j)
        simp only [HOf, Matrix.trace_add, Matrix.trace_smul, ax.trace_zero, smul_eq_mul, mul_zero,
          add_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at ht
        simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : 𝕜) ≠ 0)] using ht
      have hdiff_AB : ∀ i j, (A₁ i j - B₁ i j) • ax.S u₁.1.ofLp = (A₂ i j - B₂ i j) • ax.S u₂.1.ofLp := fun i j => by
        have h := hH_eq i j; dsimp only [HOf] at h; rw [hsum_AB i j] at h
        simpa only [smul_smul, mul_div_cancel₀ _ (two_ne_zero : (2 : 𝕜) ≠ 0)] using
          congrArg ((2 : 𝕜) • ·) (add_left_cancel h)
      have h2cancel : ∀ {x y : 𝕜}, (2 : 𝕜) * x = (2 : 𝕜) * y → x = y := fun h => mul_left_cancel₀ two_ne_zero h
      have hcz : c₁ = c₂ ∧ ((z₁.1 = 0 ∧ z₂.1 = 0) ∨ (u₁.1.ofLp = u₂.1.ofLp ∧ z₁.1 = z₂.1) ∨
          (u₁.1.ofLp = -u₂.1.ofLp ∧ z₁.1 = -z₂.1)) := by
        by_cases hAB1 : A₁ = B₁
        · have hAB2 : A₂ = B₂ := Matrix.ext fun i j => sub_eq_zero.mp <|
            (smul_eq_zero.mp (by simpa [hAB1] using (hdiff_AB i j).symm)).resolve_right (ax.ne_zero (hu_sq u₂))
          have hA12 : A₁ = A₂ := Matrix.ext fun i j => h2cancel <| by
            have h := hsum_AB i j; rw [hAB1, hAB2] at h ⊢; linear_combination h
          have h1 := hψ_inj (hsum_in c₁ z₁).1 (hsum_in c₁ z₁).2 (Subtype.ext hAB1)
          have h2 := hψ_inj (hsum_in c₂ z₂).1 (hsum_in c₂ z₂).2 (Subtype.ext hAB2)
          have h12 := hψ_inj (hsum_in c₁ z₁).1 (hsum_in c₂ z₂).1 (Subtype.ext hA12)
          have hz10 : z₁.1 = 0 := funext fun l => by
            have := congrFun h1 l; simp only [Pi.add_apply, Pi.sub_apply] at this; simp only [Pi.zero_apply]; linarith
          have hz20 : z₂.1 = 0 := funext fun l => by
            have := congrFun h2 l; simp only [Pi.add_apply, Pi.sub_apply] at this; simp only [Pi.zero_apply]; linarith
          exact ⟨Subtype.ext <| funext fun l => by simpa [hz10, hz20] using congrFun h12 l, Or.inl ⟨hz10, hz20⟩⟩
        · obtain ⟨i₀, j₀, hne1⟩ : ∃ i₀ j₀, A₁ i₀ j₀ - B₁ i₀ j₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hAB1 (Matrix.ext fun i j => sub_eq_zero.mp (hall i j))
          have hne2 : A₂ i₀ j₀ - B₂ i₀ j₀ ≠ 0 := fun h0 => hne1 <|
            (smul_eq_zero.mp (by simpa [h0] using hdiff_AB i₀ j₀)).resolve_right (ax.ne_zero (hu_sq u₁))
          let lam : 𝕜 := (A₁ i₀ j₀ - B₁ i₀ j₀) / (A₂ i₀ j₀ - B₂ i₀ j₀)
          have hS_eq : ax.S u₂.1.ofLp = lam • ax.S u₁.1.ofLp := by
            simpa only [smul_smul, inv_mul_cancel₀ hne2, one_smul, div_eq_inv_mul, lam] using
              congrArg ((A₂ i₀ j₀ - B₂ i₀ j₀)⁻¹ • ·) (hdiff_AB i₀ j₀).symm
          have hlam2 : lam ^ 2 = 1 := by
            have hsq := congrArg (fun T : M 2 𝕜 => T * T) hS_eq
            rw [ax.sq_one (hu_sq u₂), Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ax.sq_one (hu_sq u₁)] at hsq
            simpa [pow_two] using (congrArg (fun T : M 2 𝕜 => T 0 0) hsq).symm
          have hsolve : ∀ (s : ℝ), c₁.1 + z₁.1 = c₂.1 + s • z₂.1 → c₁.1 - z₁.1 = c₂.1 - s • z₂.1 →
              c₁ = c₂ ∧ z₁.1 = s • z₂.1 := fun s hp1 hp2 =>
            ⟨Subtype.ext <| funext fun l => by have h1 := congrFun hp1 l; have h2 := congrFun hp2 l; simp only [Pi.add_apply, Pi.sub_apply] at h1 h2; linarith,
             funext fun l => by have h1 := congrFun hp1 l; have h2 := congrFun hp2 l; simp only [Pi.add_apply, Pi.sub_apply] at h1 h2; linarith⟩
          rcases sq_eq_one_iff.mp hlam2 with hlam | hlam
          · rw [hlam, one_smul] at hS_eq
            have hdiff : ∀ i j, A₁ i j - B₁ i j = A₂ i j - B₂ i j := fun i j => sub_eq_zero.mp <|
              (smul_eq_zero.mp (by rw [sub_smul, hdiff_AB i j, hS_eq, sub_self])).resolve_right (ax.ne_zero (hu_sq u₁))
            have ⟨hc, hz⟩ := hsolve 1
              (by simpa using hψ_inj (hsum_in c₁ z₁).1 (hsum_in c₂ z₂).1 (Subtype.ext <| Matrix.ext fun i j => h2cancel (by linear_combination hsum_AB i j + hdiff i j)))
              (by simpa using hψ_inj (hsum_in c₁ z₁).2 (hsum_in c₂ z₂).2 (Subtype.ext <| Matrix.ext fun i j => h2cancel (by linear_combination hsum_AB i j - hdiff i j)))
            exact ⟨hc, Or.inr (Or.inl ⟨ax.inj hS_eq.symm, by simpa using hz⟩)⟩
          · rw [hlam, neg_one_smul, ← ax.neg] at hS_eq
            have hdiff : ∀ i j, A₁ i j - B₁ i j = -(A₂ i j - B₂ i j) := fun i j => eq_neg_of_add_eq_zero_left <|
              (smul_eq_zero.mp (by rw [add_smul, hdiff_AB i j, hS_eq, ax.neg, smul_neg, neg_add_cancel])).resolve_right (ax.ne_zero (hu_sq u₁))
            have ⟨hc, hz⟩ := hsolve (-1)
              (by simpa [sub_eq_add_neg] using hψ_inj (hsum_in c₁ z₁).1 (hsum_in c₂ z₂).2 (Subtype.ext <| Matrix.ext fun i j => h2cancel (by linear_combination hsum_AB i j + hdiff i j)))
              (by simpa [sub_neg_eq_add] using hψ_inj (hsum_in c₁ z₁).2 (hsum_in c₂ z₂).1 (Subtype.ext <| Matrix.ext fun i j => h2cancel (by linear_combination hsum_AB i j - hdiff i j)))
            exact ⟨hc, Or.inr (Or.inr ⟨by rw [ax.inj hS_eq, neg_neg], by simpa using hz⟩)⟩
      exact Prod.ext (hpack.mpr ⟨hα, hβ, hcz.1⟩) (houter.mpr hcz.2)
    · intro hG
      obtain ⟨rfl, rfl, rfl⟩ := hpack.mp (congrArg Prod.fst hG)
      rcases houter.mp (congrArg Prod.snd hG) with ⟨hz1, hz2⟩ | ⟨hu, hz⟩ | ⟨hu, hz⟩
      · exact blockOf_injective fun i j => by simp [F, HOf, hz1, hz2]
      · cases Subtype.ext hz; cases Subtype.ext (WithLp.ofLp_injective 2 hu); rfl
      · refine blockOf_injective fun i j => ?_
        simp only [F, blockOf_assembleH, HOf, hu, hz, ax.neg, sub_neg_eq_add, ← sub_eq_add_neg]
        congr 2; rw [add_comm ((ψ (c₁.1 - z₂.1)).1 i j),
          show ((ψ (c₁.1 - z₂.1)).1 i j - (ψ (c₁.1 + z₂.1)).1 i j) / 2 =
            -(((ψ (c₁.1 + z₂.1)).1 i j - (ψ (c₁.1 - z₂.1)).1 i j) / 2) by ring, neg_smul, smul_neg, neg_neg]
  obtain ⟨hFG, hFG_eq⟩ := compact_equal_fibre_homeo F G hF_cont hG_cont hfib
  let u₀ : Sph := ⟨WithLp.toLp 2 fun a : Fin r => if a.1 = 0 then 1 else 0, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ a : Fin r, ‖(if a.1 = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
      · simp
      · intro a _ ha; simp [show a.1 ≠ 0 from fun h => ha (Fin.ext h)]
      · simp
    simp only [hsum, Real.sqrt_one]⟩
  let p₀ : K := (fun _ => ⟨0, mem_closedBall_self hρ_U.le⟩, fun _ => ⟨0, mem_closedBall_self hρ_U.le⟩,
    ⟨0, mem_closedBall_self hδ.le⟩, ⟨0, mem_closedBall_self hδ.le⟩, u₀)
  have hFp₀ : F p₀ = basePointK Q₀.1 := blockOf_injective fun i j => by
    simp only [F, p₀, blockOf_assembleH, basePointK, blockOf_assemble, LOf, ROf, HOf,
      hφ_U_zero, add_zero, hψ_zero, sub_self, zero_div, zero_smul, dite_eq_ite, ite_self,
      Matrix.one_mul, Matrix.mul_one, diag2_const]
    rw [show (Q₀.1 i j + Q₀.1 i j) / 2 = Q₀.1 i j by ring]
  have hGp₀ : G p₀ = (0, 0) := Prod.ext (funext fun k => by
    simp only [G, p₀, Pi.zero_apply]; cases idx.symm k with | inl _ => rfl | inr x => cases x <;> rfl)
    (Matrix.ext fun _ _ => by simp [G, p₀])
  obtain ⟨W₁, hW₁, hxW₁, hcov₁_raw⟩ := exists_normalized_rep_near_base hq Q₀ hne (lt_min hε_U hε_ψ)
  have hcov₁ : Family q 𝕜 ∩ W₁ ⊆ Set.range F := fun X hX => by
    obtain ⟨L, R, U, A, B, hR0, hLε, hRε, hPA, hPB, hdA, hdB, rfl⟩ := hcov₁_raw X hX
    choose α hα_mem hα_eq using fun i => hφ_U_surj (L i) ((hLε i).trans_le (min_le_left _ _))
    choose β hβ_mem hβ_eq using fun j : Fin (q - 1) =>
      hφ_U_surj (R ⟨j.1 + 1, by omega⟩) ((hRε ⟨j.1 + 1, by omega⟩).trans_le (min_le_left _ _))
    obtain ⟨xA, hxA_mem, hxA_eq⟩ := hψ_surj A hPA (hdA.trans_le (min_le_right _ _))
    obtain ⟨xB, hxB_mem, hxB_eq⟩ := hψ_surj B hPB (hdB.trans_le (min_le_right _ _))
    obtain ⟨u, hu_sq', hu_eq⟩ := ax.of_unitary U
    have hhalf : ∀ w : Fin d → ℝ, ‖w‖ ≤ 2 * δ → (1 / 2 : ℝ) • w ∈ BoxD := fun w hw => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    let c : BoxD := ⟨(1 / 2 : ℝ) • (xA + xB), hhalf _ ((norm_add_le _ _).trans
      (by linarith [mem_closedBall_zero_iff.mp hxA_mem, mem_closedBall_zero_iff.mp hxB_mem]))⟩
    let z : BoxD := ⟨(1 / 2 : ℝ) • (xA - xB), hhalf _ ((norm_sub_le _ _).trans
      (by linarith [mem_closedBall_zero_iff.mp hxA_mem, mem_closedBall_zero_iff.mp hxB_mem]))⟩
    let uS : Sph := ⟨WithLp.toLp 2 u, by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simpa [show ∑ a : Fin r, ‖u a‖ ^ 2 = 1 by simpa [Real.norm_eq_abs, sq_abs] using hu_sq']⟩
    refine ⟨(fun i => ⟨α i, hα_mem i⟩, fun j => ⟨β j, hβ_mem j⟩, c, z, uS), blockOf_injective fun i j => ?_⟩
    rw [blockOf_assembleH, blockOf_assembleH]
    have hRj : ROf (fun j => ⟨β j, hβ_mem j⟩) j = (R j).1 := by
      dsimp only [ROf]; split_ifs with hj
      · rw [show j = o from Fin.ext hj, hR0]
      · rw [hβ_eq ⟨j.1 - 1, by omega⟩, show (⟨j.1 - 1 + 1, by omega⟩ : Fin q) = j from Fin.ext (by dsimp only; omega)]
    have hHij : HOf c z uS i j = U.1ᴴ * Matrix.diagonal ![A.1 i j, B.1 i j] * U.1 := by
      dsimp only [HOf]
      rw [show c.1 + z.1 = xA from funext fun l => by simp [c, z]; ring,
          show c.1 - z.1 = xB from funext fun l => by simp [c, z]; ring, hxA_eq, hxB_eq]
      exact hH_diag _ _ U u hu_eq
    simp only [LOf, hα_eq, hRj, hHij]
  let η : ℝ := min ρ_U δ
  let W₂ : Set ((Fin e → ℝ) × Matrix (Fin r) (Fin d) ℝ) := ball 0 η ×ˢ ball 0 (δ / r)
  have hW₂ : IsOpen W₂ := isOpen_ball.prod isOpen_ball
  have hyW₂ : ((0 : Fin e → ℝ), (0 : Matrix (Fin r) (Fin d) ℝ)) ∈ W₂ :=
    ⟨mem_ball_self (lt_min hρ_U hδ), mem_ball_self (by positivity)⟩
  have hcov₂ : GS.SphereObstruction.RankOneCone e r d ∩ W₂ ⊆ Set.range G := by
    rintro ⟨v, W⟩ ⟨hW_rank, hv_b, hW_b⟩
    have hv_lt : ∀ k, |v k| ≤ η := fun k => by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v k).trans (mem_ball_zero_iff.mp hv_b).le
    have hW_lt : ∀ a b, |W a b| < δ / r := fun a b => by simpa [Real.norm_eq_abs] using (Matrix.norm_lt_iff (by positivity)).mp (mem_ball_zero_iff.mp hW_b) a b
    let α : Fin q → BoxU := fun i => ⟨fun a => v (idx (Sum.inl (i, a))),
      mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hρ_U.le).mpr fun a => (hv_lt _).trans (min_le_left _ _))⟩
    let β : Fin (q - 1) → BoxU := fun j => ⟨fun a => v (idx (Sum.inr (Sum.inl (j, a)))),
      mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hρ_U.le).mpr fun a => (hv_lt _).trans (min_le_left _ _))⟩
    let c : BoxD := ⟨fun l => v (idx (Sum.inr (Sum.inr l))),
      mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hδ.le).mpr fun l => (hv_lt _).trans (min_le_right _ _))⟩
    obtain ⟨u', w', hWw'⟩ := (GS.SphereObstruction.matrix_rank_le_one_iff W).mp hW_rank
    have hpack_eq : ∀ (z : BoxD) (u : Sph), (G (α, β, c, z, u)).1 = v := fun z u => funext fun k => by
      dsimp only [G]
      cases h : idx.symm k with
      | inl p1 => simp [α, show k = idx (Sum.inl p1) by rw [← h, idx.apply_symm_apply]]
      | inr p2 => cases p2 with
        | inl p21 => simp [β, show k = idx (Sum.inr (Sum.inl p21)) by rw [← h, idx.apply_symm_apply]]
        | inr l => simp [c, show k = idx (Sum.inr (Sum.inr l)) by rw [← h, idx.apply_symm_apply]]
    by_cases hu' : u' = 0
    · exact ⟨(α, β, c, ⟨0, mem_closedBall_self hδ.le⟩, u₀), Prod.ext (hpack_eq _ _) (Matrix.ext fun a b => by simp [G, hWw', hu'])⟩
    · set s := Real.sqrt (∑ a : Fin r, u' a ^ 2)
      have hssq : 0 < ∑ a : Fin r, u' a ^ 2 := by
        obtain ⟨a₀, ha₀⟩ : ∃ a, u' a ≠ 0 := by by_contra h; push Not at h; exact hu' (funext h)
        exact Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨a₀, Finset.mem_univ a₀, sq_pos_of_ne_zero ha₀⟩
      let u : Sph := ⟨WithLp.toLp 2 fun a => u' a / s, by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        have hsum : ∑ a : Fin r, ‖u' a / s‖ ^ 2 = 1 := by
          simp only [Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
          rw [show s ^ 2 = ∑ a : Fin r, u' a ^ 2 from Real.sq_sqrt hssq.le, div_self hssq.ne']
        simp only [hsum, Real.sqrt_one]⟩
      let z : BoxD := ⟨fun b => s * w' b, mem_closedBall_zero_iff.mpr <| (pi_norm_le_iff_of_nonneg hδ.le).mpr fun b => by
        rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hδ.le, sq_abs]
        have hsq_b : (s * w' b) ^ 2 = ∑ a : Fin r, W a b ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hssq.le, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by rw [hWw']; ring
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
        calc (s * w' b) ^ 2 = ∑ a : Fin r, W a b ^ 2 := hsq_b
          _ ≤ ∑ _a : Fin r, (δ / r) ^ 2 := Finset.sum_le_sum fun a _ => by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (W a b), hW_lt a b]) (hW_lt a b).le
          _ = δ ^ 2 / r := by simp; field_simp [hr_pos.ne']
          _ ≤ δ ^ 2 := div_le_self (sq_nonneg δ) (Nat.one_le_cast.mpr hr)⟩
      exact ⟨(α, β, c, z, u), Prod.ext (hpack_eq z u) (Matrix.ext fun a b => by
        have hs : s ≠ 0 := (Real.sqrt_pos.mpr hssq).ne'
        simp only [G, u, z, hWw']; field_simp [hs])⟩
  have hxR₁ : basePointK Q₀.1 ∈ Set.range F := ⟨p₀, hFp₀⟩
  have hyR₂ : ((0 : Fin e → ℝ), (0 : Matrix (Fin r) (Fin d) ℝ)) ∈ Set.range G := ⟨p₀, hGp₀⟩
  have h0 : hFG ⟨basePointK Q₀.1, hxR₁⟩ = ⟨(0, 0), hyR₂⟩ := by
    rw [show (⟨basePointK Q₀.1, hxR₁⟩ : Set.range F) = ⟨F p₀, p₀, rfl⟩ from Subtype.ext hFp₀.symm, hFG_eq p₀]
    exact Subtype.ext hGp₀
  obtain ⟨U, hU, hxU, V, hV, hyV, φ, hφ0⟩ :=
    restrict_range_homeo hF_sub hG_sub hFG hxR₁ hyR₂ h0 W₁ hW₁ hxW₁ hcov₁ W₂ hW₂ hyW₂ hcov₂
  exact GS.SphereObstruction.not_euclidean_of_local_homeo
    (hF_sub hxR₁) (hG_sub hyR₂) U hU hxU V hV hyV φ hφ0 hcone

end UnifiedCore

end Normed

lemma matrix_normed_top_eq_pi (m n : ℕ) (β : Type*) [NormedAddCommGroup β] :
    (@UniformSpace.toTopologicalSpace (Matrix (Fin m) (Fin n) β)
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        Matrix.normedAddCommGroup.toSeminormedAddCommGroup))) =
    (Pi.topologicalSpace : TopologicalSpace (Matrix (Fin m) (Fin n) β)) := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin n) β) := Matrix.normedAddCommGroup
  exact le_antisymm (continuous_id_iff_le.mp <| continuous_pi fun i => continuous_pi fun j => rectEntry_cont i j)
    (continuous_id_iff_le.mp <| @continuous_rect_mk (Matrix (Fin m) (Fin n) β) Pi.topologicalSpace m n β _ id
      fun i j => (continuous_apply j).comp (continuous_apply i))

end GS.SingularityModels
