module

public import NearlyMinimax.Projection
public import RoughRegime.HolderTaylorApproximation

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff ENNReal Topology

namespace NearlyMinimax

section
/-!
The model's ordered coordinate partials are contractions of its genuine
Fréchet derivatives. The finite-order symmetry proof below is adapted from
`RoughRegime/DerivativeSymmetry.lean` in the supplied related formalization.
It uses Schwarz's theorem and adjacent transpositions; no analytic hypothesis
or derivative comparison is assumed.
-/

namespace CoordinatePartialBridge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite continuous differentiability suffices for interchange of the
first two true Fréchet derivative directions. -/
theorem iteratedFDeriv_swap_head {n : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (n+2 : ℕ) f x) (a b : E) (w : Fin n → E) :
    iteratedFDeriv ℝ (n+2) f x (Fin.cons a (Fin.cons b w)) =
      iteratedFDeriv ℝ (n+2) f x (Fin.cons b (Fin.cons a w)) := by
  let g := fun y => iteratedFDeriv ℝ n f y w
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F w).contDiff.contDiffAt.comp x
      (hf.iteratedFDeriv_right (by simp [add_comm]))
  have hdf :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (n+1))
  have hid (a b : E) : iteratedFDeriv ℝ (n+2) f x (Fin.cons a (Fin.cons b w)) =
      fderiv ℝ (fderiv ℝ g) x a b := by
    rw [hdf.iteratedFDeriv_succ_apply_left']
    simp only [Fin.tail_cons,Fin.cons_zero]
    have heq : (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.cons b w)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ g y b := by
      filter_upwards [hf.eventually (Ne.symm (ne_of_beq_false rfl))] with y hy
      simpa only [Fin.tail_cons,Fin.cons_zero,g] using
        ((hy.differentiableAt_iteratedFDeriv (by exact_mod_cast
          (show n < n+2 by omega))).iteratedFDeriv_succ_apply_left' (m := Fin.cons b w))
    rw [heq.fderiv_eq]
    rw [fderiv_clm_apply ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) (differentiableAt_const b)]
    simp
  rw [hid,hid]
  exact (hg.isSymmSndFDerivAt (by simp)) a b

theorem iteratedFDeriv_adjacent_swap (n : ℕ) {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (n+1 : ℕ) f x) (i : Fin n) (v : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (n+1) f x v := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · have heq : v ∘ Equiv.swap (0 : Fin (n+2)) 1 =
          Fin.cons (v 1) (Fin.cons (v 0) (Fin.tail (Fin.tail v))) := by
        ext j
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
        · simp
        · simp
        rfl
      have hdecomp : Fin.cons (v 0) (Fin.cons (v 1) (Fin.tail (Fin.tail v))) = v := by
        rw [show v 1 = Fin.tail v 0 from rfl,Fin.cons_self_tail,Fin.cons_self_tail]
      simpa only [Fin.castSucc_zero,Fin.succ_zero_eq_one,heq,hdecomp] using
        iteratedFDeriv_swap_head hf (v 1) (v 0) (Fin.tail (Fin.tail v))
    · have hzero : (v ∘ Equiv.swap i.succ.castSucc i.succ.succ) 0 = v 0 := rfl
      have htail : Fin.tail (v ∘ Equiv.swap i.succ.castSucc i.succ.succ) =
          Fin.tail v ∘ Equiv.swap i.castSucc i.succ := by
        funext j
        simp only [Fin.tail,Function.comp_apply,Fin.castSucc_succ]
        rw [← (Fin.succ_injective _).map_swap]
      have hd :=
        hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (n+1))
      rw [hd.iteratedFDeriv_succ_apply_left',hd.iteratedFDeriv_succ_apply_left',hzero,htail]
      have he : (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail v ∘ Equiv.swap i.castSucc i.succ)) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail v) := by
        filter_upwards [hf.eventually (by simp [*])] with y hy
        exact ih (hy.of_le (by bound)) i (Fin.tail v)
      rw [he.fderiv_eq]

/-- The actual q-th Fréchet derivative of a real C^q function is symmetric.
This uses finite differentiability and genuine adjacent transpositions,
rather than analytic regularity. -/
theorem iteratedFDeriv_comp_perm_finite {q : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ q f x) (v : Fin q → E) (σ : Equiv.Perm (Fin q)) :
    iteratedFDeriv ℝ q f x (v ∘ σ) = iteratedFDeriv ℝ q f x v := by
  cases q with
  | zero => rfl
  | succ n =>
    let S : Submonoid (Equiv.Perm (Fin (n+1))) := {
      carrier := {p | ∀ v : Fin (n+1) → E,
        iteratedFDeriv ℝ (n+1) f x (v ∘ p) = iteratedFDeriv ℝ (n+1) f x v}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb v
        simpa only [Equiv.Perm.coe_mul,Function.comp_assoc] using (hb (v ∘ a)).trans (ha v) }
    have hgen : Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ) ⊆ S := by
      rintro p ⟨i,rfl⟩
      exact fun v => iteratedFDeriv_adjacent_swap n hf i v
    have hclosure := Submonoid.closure_le.mpr hgen
    refine hclosure ?_ v
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial

end CoordinatePartialBridge

variable {q d a b : ℕ} (h : a = b) (σ : Fin q → Fin d) {U : Set (Covariate d)}
  (hU : IsOpen U) (F : Covariate d → ℝ) {ℓ : ℕ} (α H : ℝ) (hH : 0 ≤ H)
  (hf : ContDiffOn ℝ ℓ F U) (hNorm : holderNorm U F ℓ α ≤ ENNReal.ofReal H)
  (w : List (Fin d)) (hw : w.length ≤ ℓ) (x : Covariate d) (γ : Fin d → ℕ)

/-- The sorted coordinate word used in the paper's mixed partial definition. -/
def coordinateWord : List (Fin d) :=
  (List.finRange d).flatMap (fun i => List.replicate (γ i) i)

/-- Coordinate directions of a finite word, with the word's actual length. -/
def wordBasis : Fin w.length → Covariate d :=
  fun j => Pi.single (w.get j) 1

/-- Successive coordinate differentiation in the supplied order. -/
def partialWord :
    Covariate d → ℝ :=
  w.foldl (fun G i => coordinatePartial i G) F

theorem wordBasis_cons (i : Fin d) (w : List (Fin d)) :
    wordBasis (i :: w) = Fin.cons (Pi.single i 1) (wordBasis w) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [wordBasis, List.get_eq_getElem]
  rfl

include hU hf hw in
/-- Left folds add their latest differentiation direction at the head of
the true iterated derivative, hence the reversed word on the right. -/
theorem partialWord_eq_iteratedFDeriv
    (hx : x ∈ U) :
    partialWord F w x =
      iteratedFDeriv ℝ w.reverse.length F x (wordBasis w.reverse) := by
  induction w using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton w i ih =>
    have he : partialWord F w =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ w.reverse.length F y (wordBasis w.reverse) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      grind
    have hd :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show w.reverse.length < ℓ by simpa using by simpa using hw))
    simp only [partialWord, List.foldl_append, List.foldl_cons, List.foldl_nil,
      coordinatePartial]
    change fderiv ℝ (partialWord F w) x (Pi.single i 1) = _
    rw [he.fderiv_eq,
        List.reverse_append, List.reverse_singleton, List.singleton_append, wordBasis_cons]
    simpa only [List.length_cons, Fin.tail_cons, Fin.cons_zero] using
      (hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons (Pi.single i 1) (wordBasis w.reverse))).symm

theorem coordinateWord_length :
    (coordinateWord γ).length = ∑ i, γ i := by
  simp only [coordinateWord, List.length_flatMap, List.length_replicate]
  rfl

theorem coordinate_counts_sum :
    (∑ i, w.count i) = w.length := by
  simpa using (Multiset.sum_count_eq_card (s := Finset.univ)
    (m := (w : Multiset (Fin d))) (by simp))

theorem coordinate_fiber_card (i : Fin d) :
    Fintype.card {j : Fin q // σ j = i} = (List.ofFn σ).count i := by
  rw [Fintype.card_subtype, List.ofFn_eq_map]
  change (Finset.univ.filter (fun j => σ j = i)).card = _
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem iteratedFDeriv_cast_order
    (v : Fin b → Covariate d) :
    iteratedFDeriv ℝ a F x (fun j => v (Fin.cast h j)) =
      iteratedFDeriv ℝ b F x v := by
  cases h
  rfl

theorem fin_cast_inverse (k : b = a) (j : Fin a) :
    Fin.cast k (Fin.cast h j) = j := rfl

/-- Directions corresponding to a mixed partial, in the reverse order
required by its left-fold definition. -/
def multiIndexBasis : Fin (∑ i, γ i) → Covariate d :=
  fun j => wordBasis (coordinateWord γ).reverse
    (Fin.cast (by rw [List.length_reverse, coordinateWord_length]) j)

include hU hf

variable {F}

theorem multiPartial_eq_iteratedFDeriv
    (hγ : (∑ i, γ i) ≤ ℓ)
    {x : Covariate d} (hx : x ∈ U) :
    multiPartial F γ x =
      iteratedFDeriv ℝ (∑ i, γ i) F x (multiIndexBasis γ) := by
  have hpart := partialWord_eq_iteratedFDeriv hU F hf (coordinateWord γ)
    (by simpa only [coordinateWord_length] using hγ) x hx
  have hlen : (coordinateWord γ).reverse.length = ∑ i, γ i := by
    rw [List.length_reverse, coordinateWord_length]
  apply hpart.trans
  simpa only [multiIndexBasis, fin_cast_inverse] using
    iteratedFDeriv_cast_order hlen F x (multiIndexBasis γ)

omit hf

/-- Every ordering of coordinate directions represents the model's mixed
partial with the same multiplicities. -/
theorem iteratedFDeriv_coordinates_eq_multiPartial {q : ℕ}
    (hf : ContDiffOn ℝ ℓ F U) (hq : q ≤ ℓ) {σ : Fin q → Fin d}
    {x : Covariate d} (hx : x ∈ U) :
    iteratedFDeriv ℝ q F x (fun j => Pi.single (σ j) 1) =
      multiPartial F (fun i => (List.ofFn σ).count i) x := by
  let γ := fun i => (List.ofFn σ).count i
  let w := coordinateWord γ
  have hlen : w.reverse.length = q := by
    simp only [List.length_reverse, w, coordinateWord_length, γ]
    rw [coordinate_counts_sum, List.length_ofFn]
  let τ := fun j => w.reverse.get (Fin.cast hlen.symm j)
  have hlist : List.ofFn τ = w.reverse := by
    dsimp only [τ]
    rw [← List.ofFn_congr hlen w.reverse.get, List.ofFn_get]
  have hcount (i : Fin d) : (List.ofFn σ).count i = (List.ofFn τ).count i := by
    have coordinateWord_count : (coordinateWord γ).count i = γ i := by
      simp only [coordinateWord, List.count_flatMap]
      rw [← List.sum_toFinset _ (List.nodup_finRange d)]
      simp [List.count_replicate]
    rw [hlist, List.count_reverse, show w = coordinateWord γ from rfl, coordinateWord_count]
  obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (Fin q), τ ∘ p = σ := by
    let e (i : Fin d) : {j : Fin q // σ j = i} ≃ {j : Fin q // τ j = i} :=
      Fintype.equivOfCardEq (by rw [coordinate_fiber_card, coordinate_fiber_card, hcount])
    exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  have hsym := CoordinatePartialBridge.iteratedFDeriv_comp_perm_finite
    ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hq))
    (fun j => Pi.single (τ j) (1 : ℝ)) p
  have hvec : (fun j => (Pi.single (τ j) (1 : ℝ) : Covariate d)) ∘ p =
      fun j => (Pi.single (σ j) (1 : ℝ) : Covariate d) := by
    funext j
    simpa only [Function.comp_apply] using
      congrArg (fun i => (Pi.single i (1 : ℝ) : Covariate d)) (congrFun hp j)
  rw [hvec] at hsym
  have hpart := partialWord_eq_iteratedFDeriv hU F hf w
    (by grind) x hx
  have hder : iteratedFDeriv ℝ w.reverse.length F x (wordBasis w.reverse) =
      iteratedFDeriv ℝ q F x (fun j => Pi.single (τ j) 1) := by
    change iteratedFDeriv ℝ w.reverse.length F x
      (fun j => Pi.single (w.reverse.get j) (1 : ℝ)) = _
    simpa only [τ, fin_cast_inverse] using
      iteratedFDeriv_cast_order hlen F x (fun j => Pi.single (τ j) 1)
  rw [hder] at hpart
  exact hsym.trans hpart.symm

include hH hf hNorm

end

/-! Transport of the original open-domain Hölder model to genuine multivariate
Taylor polynomials. The two covariate representations have different norms;
the transport below retains the manuscript's Euclidean distance exactly. -/

def euclideanCoordinates (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Covariate d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

variable {d : ℕ} (C : ModelConstants d) {θ : RegressionParameter d} (hθ : Admissible C θ)
  {q ℓ : ℕ} (F : Covariate d → ℝ) (hf : ContDiffOn ℝ C.order F C.domain)
  (hNorm : holderNorm C.domain F C.order C.alpha ≤ ENNReal.ofReal C.holderBound)
  (x : Covariate d) (hx : x ∈ unitCube d)

def euclideanPoint : EuclideanSpace ℝ (Fin d) :=
  (euclideanCoordinates d).symm x

def euclideanExtension : EuclideanSpace ℝ (Fin d) → ℝ :=
  F ∘ euclideanCoordinates d

@[simp] theorem euclideanCoordinates_apply (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : euclideanCoordinates d x i = x i := rfl

@[simp] theorem euclideanPoint_apply (i : Fin d) :
    euclideanPoint x i = x i := rfl

@[simp] theorem euclideanCoordinates_point :
    euclideanCoordinates d (euclideanPoint x) = x :=
  (euclideanCoordinates d).apply_symm_apply x

theorem euclideanCoordinates_norm (x : EuclideanSpace ℝ (Fin d)) :
    euclideanNorm (euclideanCoordinates d x) = ‖x‖ := by
  rw [euclideanNorm, EuclideanSpace.norm_eq]
  simp

theorem euclideanPoint_norm :
    ‖euclideanPoint x‖ = euclideanNorm x := by
  rw [← euclideanCoordinates_norm, euclideanCoordinates_point]

/-- Within-cube coordinate derivatives of the transported extension are the
true derivatives of the original function, including cube boundary points. -/
theorem euclideanExtension_coordinateDerivative {q : ℕ}
    {U : Set (Covariate d)} (hU : IsOpen U) {F : Covariate d → ℝ}
    (hf : ContDiffOn ℝ ℓ F U) (hcube : unitCube d ⊆ U) (hq : q ≤ ℓ)
    {σ : Fin q → Fin d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ RoughRegime.Model.cube d) :
    RoughRegime.Model.coordinateDerivative (euclideanExtension F) σ x =
      iteratedFDeriv ℝ q F (euclideanCoordinates d x)
        (fun j => Pi.single (σ j) 1) := by
  have hqf : ContDiffOn ℝ q F U := hf.of_le (by exact_mod_cast hq)
  have hat : ContDiffAt ℝ q (euclideanExtension F) x :=
    (hqf.comp_continuousLinearMap (euclideanCoordinates d).toContinuousLinearMap).contDiffAt ((hU.preimage (euclideanCoordinates d).continuous).mem_nhds (hcube hx))
  rw [RoughRegime.Model.coordinateDerivative_eq_iteratedFDeriv hx hat]
  have he := (euclideanCoordinates d).iteratedFDerivWithin_comp_right
    F uniqueDiffOn_univ (x := x) (mem_univ _) q
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at he
  rw [show euclideanExtension F = F ∘ euclideanCoordinates d by rfl, he]
  rfl

include hf

/-- Pointwise ordered derivative bounds and the Euclidean top-order modulus
control the related library's closed-cube norm. This lemma is a transport
step; the original model supplies its two premises in the final bridge. -/
theorem euclideanExtension_mem_holderBall_of_coordinate_bounds
    (hb : ∀ q ≤ C.order, ∀ σ : Fin q → Fin d, ∀ x ∈ C.domain,
      |iteratedFDeriv ℝ q F x (fun j => Pi.single (σ j) 1)| ≤ C.holderBound)
    (hm : ∀ σ : Fin C.order → Fin d, ∀ x ∈ C.domain, ∀ y ∈ C.domain,
      |iteratedFDeriv ℝ C.order F x (fun j => Pi.single (σ j) 1) -
        iteratedFDeriv ℝ C.order F y (fun j => Pi.single (σ j) 1)| ≤
          C.holderBound * euclideanNorm (x - y) ^ C.alpha) :
    euclideanExtension F ∈ RoughRegime.Model.holderBall C.smoothness (2 * C.holderBound) := by
  have horder : RoughRegime.Model.holderOrder C.smoothness = C.order := C.order_eq.symm
  have halpha : RoughRegime.Model.holderExponent C.smoothness = C.alpha := by
    simp only [RoughRegime.Model.holderExponent, horder, ModelConstants.alpha]
  have hsup : RoughRegime.Model.derivativeSup (euclideanExtension F)
      (RoughRegime.Model.holderOrder C.smoothness) ≤ ENNReal.ofReal C.holderBound := by
    unfold RoughRegime.Model.derivativeSup
    rw [horder]
    apply iSup_le; intro q
    apply iSup_le; intro hq
    apply iSup_le; intro σ
    apply iSup_le; intro x
    apply iSup_le; intro hx
    rw [euclideanExtension_coordinateDerivative C.domain_open hf
      C.cube_subset hq hx]
    exact ENNReal.ofReal_le_ofReal (hb q hq σ _ (C.cube_subset hx))
  have hsem : RoughRegime.Model.holderSeminorm (euclideanExtension F) C.smoothness ≤
      ENNReal.ofReal C.holderBound := by
    unfold RoughRegime.Model.holderSeminorm
    rw [horder, halpha]
    apply iSup_le; intro σ
    apply iSup_le; intro x
    apply iSup_le; intro hx
    apply iSup_le; intro y
    apply iSup_le; intro hy
    apply iSup_le; intro hxy
    apply ENNReal.ofReal_le_ofReal
    have hmod := hm σ _ (C.cube_subset hx) _ (C.cube_subset hy)
    change |iteratedFDeriv ℝ C.order F (euclideanCoordinates d x)
        (fun j => Pi.single (σ j) 1) -
      iteratedFDeriv ℝ C.order F (euclideanCoordinates d y)
        (fun j => Pi.single (σ j) 1)| ≤
      C.holderBound * euclideanNorm (euclideanCoordinates d x - euclideanCoordinates d y) ^
        C.alpha at hmod
    rw [euclideanExtension_coordinateDerivative C.domain_open hf
      C.cube_subset le_rfl hx,
      euclideanExtension_coordinateDerivative C.domain_open hf
      C.cube_subset le_rfl hy]
    rw [← map_sub, euclideanCoordinates_norm] at hmod
    exact (div_le_iff₀ (Real.rpow_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _)).2 hmod
  change RoughRegime.Model.holderNorm (euclideanExtension F) C.smoothness ≤ _
  unfold RoughRegime.Model.holderNorm
  rw [if_pos ⟨C.smoothness_pos, by
    rw [horder]
    apply (hf.comp_continuousLinearMap (euclideanCoordinates d).toContinuousLinearMap).mono
    intro x hx
    exact C.cube_subset hx⟩]
  apply LE.le.trans_eq (add_le_add hsup hsem)
  rw [← ENNReal.ofReal_add C.holderBound_pos.le C.holderBound_pos.le]
  ring

include hNorm

/-- The manuscript's actual open-domain sum norm implies the related
ordered-coordinate closed-cube norm, with the explicit harmless factor two. -/
theorem euclideanExtension_mem_holderBall :
    euclideanExtension F ∈ RoughRegime.Model.holderBall C.smoothness (2 * C.holderBound) := by
  apply euclideanExtension_mem_holderBall_of_coordinate_bounds C F hf
  · intro q hq σ x hx
    let γ : Fin d → Fin (C.order + 1) := fun i =>
      ⟨(List.ofFn σ).count i,
        lt_of_le_of_lt (by simpa using (List.count_le_length (l := List.ofFn σ) (a := i)))
          (Nat.lt_succ_of_le hq)⟩
    rw [iteratedFDeriv_coordinates_eq_multiPartial C.domain_open hf hq hx]
    exact holderNorm_derivative_bound F C.order C.alpha C.holderBound C.holderBound_pos.le hNorm γ
      (by simpa only [γ, coordinate_counts_sum, List.length_ofFn] using hq) hx
  · intro σ x hx y hy
    let γ : Fin d → Fin (C.order + 1) := fun i =>
      ⟨(List.ofFn σ).count i,
        lt_of_le_of_lt (by simpa using (List.count_le_length (l := List.ofFn σ) (a := i)))
          (Nat.lt_succ_self C.order)⟩
    rw [iteratedFDeriv_coordinates_eq_multiPartial C.domain_open hf le_rfl hx,
      iteratedFDeriv_coordinates_eq_multiPartial C.domain_open hf le_rfl hy]
    exact holderNorm_top_derivative_modulus F C.order C.alpha C.holderBound C.holderBound_pos.le hNorm γ
      (by simp only [γ, coordinate_counts_sum, List.length_ofFn]) x y hx hy

/-- Concrete polynomial in the original covariates, obtained from the true
multivariate Taylor coefficients after the Euclidean coordinate transport. -/
def modelTaylorPolynomial : MvPolynomial (Fin d) ℝ :=
  RoughRegime.Model.holderTaylorPolynomial (euclideanExtension F) C.order (euclideanPoint x)

omit hf hNorm

theorem modelTaylorPolynomial_degree :
    (modelTaylorPolynomial C F x).totalDegree ≤ C.order :=
  RoughRegime.Model.holderTaylorPolynomial_degree _ _ _

/-- Taylor approximation from the transported regularity. The final model
bridge establishes membership from the original sum of mixed partial norms. -/
theorem modelTaylorPolynomial_error_of_holderBall
    (hf : euclideanExtension F ∈
      RoughRegime.Model.holderBall C.smoothness (2 * C.holderBound))
    {x y : Covariate d} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |F y - MvPolynomial.eval y (modelTaylorPolynomial C F x)| ≤
      ((d : ℝ) ^ C.order * (2 * C.holderBound) / C.order.factorial) *
        euclideanNorm (y - x) ^ C.smoothness := by
  have herr := RoughRegime.Model.holderTaylorPolynomial_error
    C.smoothness (2 * C.holderBound)
    (mul_nonneg (by norm_num) C.holderBound_pos.le) hf
    (euclideanPoint x) (euclideanPoint y) hx hy
  have horder : RoughRegime.Model.holderOrder C.smoothness = C.order := C.order_eq.symm
  rw [horder] at herr
  have hdiff : euclideanPoint y - euclideanPoint x = euclideanPoint (y - x) :=
    ((euclideanCoordinates d).symm.map_sub y x).symm
  rw [hdiff, euclideanPoint_norm] at herr
  bound

/-- The approximation factor depends only on dimension and smoothness order,
and retains the norm radius as a separate multiplicative factor. -/
def taylorErrorFactor : ℝ :=
  (2 * (d : ℝ) ^ C.order / C.order.factorial) *
    (Real.sqrt (d : ℝ)) ^ C.smoothness

theorem taylorErrorFactor_pos :
    0 < taylorErrorFactor C := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast C.dimension_pos
  unfold taylorErrorFactor
  positivity

include hf hNorm

theorem modelTaylorPolynomial_cell_error {y : Covariate d} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    {h : ℝ} (hh : 0 ≤ h) (hxy : ∀ i, |y i - x i| ≤ h) :
    |F y - MvPolynomial.eval y (modelTaylorPolynomial C F x)| ≤
      taylorErrorFactor C * C.holderBound * h ^ C.smoothness :=
  by
    have he := modelTaylorPolynomial_error_of_holderBall C F (euclideanExtension_mem_holderBall C F hf hNorm) hx
      hy
    have hp := Real.rpow_le_rpow (by unfold euclideanNorm; positivity)
      (euclideanNorm_le_coordinate_radius hh hxy) C.smoothness_pos.le
    have hcoef : 0 ≤ (d : ℝ) ^ C.order * (2 * C.holderBound) / C.order.factorial := div_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg d) _)
        (mul_nonneg (by norm_num) C.holderBound_pos.le)) (Nat.cast_nonneg _)
    apply le_trans he
    apply LE.le.trans_eq (mul_le_mul_of_nonneg_left hp hcoef)
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hh]
    unfold taylorErrorFactor
    ring

omit hf hNorm
include hθ hx

/-- Every admissible regression admits a degree-bounded Taylor polynomial
around each point in the design cube, with the original Hölder radius. -/
theorem admissible_regression_taylor :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ C.order ∧
      ∀ y ∈ unitCube d, |θ.regression y - MvPolynomial.eval y P| ≤
        ((d : ℝ) ^ C.order * (2 * C.holderBound) / C.order.factorial) *
          euclideanNorm (y - x) ^ C.smoothness := by
  rcases hθ with ⟨_, _, _, _, ⟨F, hcube, hreg, hNorm⟩, _, _, _⟩
  refine ⟨modelTaylorPolynomial C F x, modelTaylorPolynomial_degree C F x, ?_⟩
  intro y hy
  simpa only [hcube y hy] using (show |F y - MvPolynomial.eval y (modelTaylorPolynomial C F x)| ≤
      ((d : ℝ) ^ C.order * (2 * C.holderBound) / C.order.factorial) *
        euclideanNorm (y - x) ^ C.smoothness from modelTaylorPolynomial_error_of_holderBall C F
      (euclideanExtension_mem_holderBall C F hreg hNorm) hx hy)

end NearlyMinimax
