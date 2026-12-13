module

public import PottsDiscontinuity.Bethe.Branches
public import PottsDiscontinuity.Bethe.Products
public import PottsDiscontinuity.BetheAnsatz.SpectralParameter
public import PottsDiscontinuity.SixVertex.BlockPerronFrobenius

section
noncomputable section
namespace PottsDiscontinuity.SixVertex
open Finset Matrix Filter Topology PerronFrobenius BetheAnsatz
open scoped Classical

section
open Set
variable {ι : Type} [Fintype ι]
  {A : Matrix ι ι ℝ}

lemma equal_of_overlap {a b : ℝ} {u v : ι → ℝ}
    (hs : A.IsHermitian) (hu : A *ᵥ u = a • u) (hv : A *ᵥ v = b • v) (h : u ⬝ᵥ v ≠ 0) : a = b := by
  have ht : Aᵀ = A := by simpa using hs.eq
  have h1 := Matrix.dotProduct_mulVec u A v
  rw [← Matrix.mulVec_transpose, ht, hu, hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  exact mul_right_cancel₀ h h1.symm

-- The branch has an eigenvector in a specified closed part of the unit sphere.
private def carries (A : ℝ → Matrix ι ι ℝ) (l : ℝ → ℝ) (d : ℝ) (s : Set (ι → ℝ)) : Set ℝ :=
  {x | x ≤ d ∧ ∃ v ∈ s, ‖v‖ = 1 ∧ A x *ᵥ v = l x • v}

private lemma closed_carries {A : ℝ → Matrix ι ι ℝ} {l : ℝ → ℝ} {d : ℝ} (s : Set (ι → ℝ))
    (hs : IsClosed s) (hA : ContinuousOn A (Iic d)) (hl : ContinuousOn l (Iic d)) :
    IsClosed (carries A l d s) := by
  let K := Metric.sphere 0 1 ∩ s
  have : CompactSpace K := isCompact_iff_compactSpace.mp ((isCompact_sphere 0 1).inter_right hs)
  let D := {p : Iic d × K | A p.1 *ᵥ p.2.val = l p.1 • p.2.val}
  have hD : IsClosed D := by
    have hA' := continuousOn_iff_continuous_domRestrict.mp hA
    have hl' := continuousOn_iff_continuous_domRestrict.mp hl
    apply isClosed_eq
    · exact (hA'.comp continuous_fst).matrix_mulVec (continuous_subtype_val.comp continuous_snd)
    · exact (hl'.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)
  have e : carries A l d s = Subtype.val '' (Prod.fst '' D) := by
    ext x; simp [carries,K,D,Set.mem_image,Subtype.exists,and_left_comm,and_comm]
  rw [e]
  exact isClosed_Iic.isClosedMap_subtype_val _ (isClosedMap_fst_of_compactSpace _ hD)

private lemma scale_eig {l : ℝ} {v : ι → ℝ} (h : v ≠ 0) (he : A *ᵥ v = l • v) :
    ∃ u, ‖u‖ = 1 ∧ A *ᵥ u = l • u ∧ ∃ c : ℝ, 0 < c ∧ u = c • v := by
  refine ⟨‖v‖⁻¹ • v,?_,?_,_,inv_pos.mpr (norm_pos_iff.mpr h),rfl⟩
  · simp [norm_smul,h]
  · rw [mulVec_smul,he,smul_comm]

variable [DecidableEq ι] [Nonempty ι]

private lemma perron_of_nonneg {l : ℝ} (hs : A.IsHermitian) (hi : A.IsIrreducible)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hn : ‖v‖ = 1) (he : A *ᵥ v = l • v) : l = pfRoot A := by
  obtain ⟨hnn,hp⟩ := nonneg_and_exists_pow_pos_of_isIrreducible hi
  obtain ⟨u,hu,hu'⟩ := exists_pos_eigenvector hnn hp hs
  apply equal_of_overlap hs he hu'
  have hnz : v ≠ 0 := norm_ne_zero_iff.mp (by simp [hn])
  obtain ⟨i,h⟩ := Function.ne_iff.mp hnz
  exact (Finset.sum_pos' (fun j _ => mul_nonneg (hv j) (hu j).le)
    ⟨i, mem_univ _, mul_pos (lt_of_le_of_ne (hv i) (Ne.symm h)) (hu i)⟩).ne'

/-- A continuous eigenvalue with analytic (possibly vanishing) eigenvector
cannot leave the Perron branch. -/
theorem continue_perron {A : ℝ → Matrix ι ι ℝ} {l : ℝ → ℝ} {d : ℝ} {v : ℝ → ι → ℝ}
    (hA : ContinuousOn A (Iic d)) (hl : ContinuousOn l (Iic d))
    (hs : ∀ x ≤ d, (A x).IsHermitian) (hi : ∀ x ≤ d, (A x).IsIrreducible)
    (hv : AnalyticOnNhd ℝ v (Iic d)) (he : ∀ x ≤ d, A x *ᵥ v x = l x • v x)
    (h₀ : ∃ x ≤ d, v x ≠ 0 ∧ l x = pfRoot (A x)) : l d = pfRoot (A d) := by
  obtain ⟨a,ha,hva,hpa⟩ := h₀
  let P : Set (ι → ℝ) := {w | ∀ i, 0 ≤ w i}
  let M : Set (ι → ℝ) := {w | (∃ i, w i ≤ 0) ∧ ∃ j, 0 ≤ w j}
  have hP : IsClosed P := by
    simp only [P,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply _)
  have hM : IsClosed M := by
    simp only [M,ofPred_and,ofPred_exists]
    exact (isClosed_iUnion_of_finite fun i => isClosed_le (continuous_apply _) continuous_const).inter
      (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (continuous_apply _))
  have hp x (hx : x ∈ carries A l d P) : l x = pfRoot (A x) := by
    obtain ⟨h,w,hw,hn,he⟩ := hx
    exact perron_of_nonneg (hs x h) (hi x h) hw hn he
  have hcover : Iic d ⊆ carries A l d P ∪ carries A l d M := by
    intro x hx
    apply ((closed_carries P hP hA hl).union (closed_carries M hM hA hl)).mem_of_frequently_of_tendsto
      (b := 𝓝[<] x) (f := id) _ nhdsWithin_le_nhds
    have hn : ∃ᶠ y in 𝓝[<] x, v y ≠ 0 := by
      by_contra! h
      exact hva (hv.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_Iic hx
        (h.frequently.filter_mono (nhdsLT_le_nhdsNE _)) ha)
    refine (hn.and_eventually self_mem_nhdsWithin).mono ?_
    rintro y ⟨hy,hyx⟩
    have h : y ≤ d := le_trans (le_of_lt hyx) hx
    obtain ⟨w,hw,he',_⟩ := scale_eig hy (he y h)
    by_cases h₁ : ∃ i, w i ≤ 0
    · by_cases h₂ : ∃ j, 0 ≤ w j
      · exact Or.inr ⟨h,w,⟨h₁,h₂⟩,hw,he'⟩
      push Not at h₂
      exact Or.inl ⟨h,-w,fun i => neg_nonneg.mpr (h₂ i).le,by simpa,
        by rw [id,mulVec_neg,he',smul_neg]⟩
    push Not at h₁
    exact Or.inl ⟨h,w,fun i => (h₁ i).le,hw,he'⟩
  apply hp d
  rcases hcover (show d ∈ Iic d from le_rfl) with h|h
  · exact h
  have hpa' : a ∈ carries A l d P := by
    obtain ⟨hnn,hirr⟩ := nonneg_and_exists_pow_pos_of_isIrreducible (hi a ha)
    obtain ⟨u,hu,hu'⟩ := exists_pos_eigenvector hnn hirr (hs a ha)
    obtain ⟨w,hw,he',c,hc,rfl⟩ := scale_eig (show u ≠ 0 from fun e => (hu (Classical.arbitrary ι)).ne (by simp [e])) hu'
    exact ⟨ha,_,fun i => (mul_pos hc (hu i)).le,hw,by rwa [hpa]⟩
  obtain ⟨x,hx,hp',_,w,⟨⟨i,hw⟩,⟨j,hw'⟩⟩,hn,he'⟩ := isPreconnected_closed_iff.mp isPreconnected_Iic _ _
    (closed_carries P hP hA hl) (closed_carries M hM hA hl) hcover ⟨a,ha,hpa'⟩ ⟨d,le_rfl,h⟩
  obtain ⟨hnn,hirr⟩ := nonneg_and_exists_pow_pos_of_isIrreducible (hi x hx)
  obtain ⟨u,hu,hu'⟩ := exists_pos_eigenvector hnn hirr (hs x hx)
  rw [hp x hp'] at he'
  obtain ⟨c,rfl⟩ := eigenspace_pfRoot_eq hnn hirr (hs x hx) hu hu' he'
  change c * u i ≤ 0 at hw
  change 0 ≤ c * u j at hw'
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact (not_le.mpr (mul_neg_of_neg_of_pos hc (hu _)) hw').elim
  · simp at hn
  · exact (not_le.mpr (mul_pos hc (hu _)) hw).elim

end

variable {N n : ℕ}

/-- Number of vertical arrows which change between the two row states. -/
def arrowDistance (x y : Finset (Fin N)) : ℕ :=
  (univ.filter fun i => Psi x i ≠ Psi y i).card

theorem arrowDistance_eq (x y : Finset (Fin N)) :
    arrowDistance x y = (x \ y).card + (y \ x).card := by
  have he : univ.filter fun i => Psi x i ≠ Psi y i = (x \ y) ∪ (y \ x) := by
    grind [Psi]
  simp_all [arrowDistance, card_union_of_disjoint, disjoint_left.mpr]

theorem arrowDistance_state (x y : State N n) :
    arrowDistance x.1 y.1 = 2 * (x.1 \ y.1).card := by
  grind [arrowDistance_eq, card_sdiff_comm]

theorem arrowDistance_eq_two_mul_iff (x y : State N n) :
    arrowDistance x.1 y.1 = 2 * n ↔ Disjoint x.1 y.1 := by
  grind [arrowDistance_state, x.2, disjoint_iff_inter_eq_empty, card_eq_zero]

/-- Up arrows form an independent set of the cyclic row. -/
def NoConsecutiveUp (x : Finset (Fin N)) : Prop := ∀ i ∈ x, nxt i ∉ x

/-- An interlaced pair admits horizontal arrows satisfying the row ice rule. -/
theorem exists_flux_of_interlaced {x y : Finset (Fin N)} (hi : Interlaced x y) :
    ∃ h : Fin N → Bool, Flux x y h := by
  cases N with
  | zero => exact ⟨fun _ => false, fun i => Fin.elim0 i⟩
  | succ k =>
    rcases (interlaced_iff_validS x y).1 hi with hs | hs
    · exact ⟨hOf x y false, flux_hOf hs⟩
    · exact ⟨hOf x y true, flux_hOf hs⟩

/-- Disjoint interlaced states cannot have adjacent up arrows, even across `N-1 | 0`. -/
theorem noConsecutiveUp_of_interlaced_disjoint {x y : Finset (Fin N)}
    (hi : Interlaced x y) (hd : Disjoint x y) : NoConsecutiveUp x := by
  obtain ⟨h, hf⟩ := exists_flux_of_interlaced hi
  intro i hix hnix
  have hyi := hd.notMem_of_mem_left_finset hix
  have hyni := hd.notMem_of_mem_left_finset hnix
  have h1 := hf i
  have h2 := hf (nxt i)
  have hp : prv (nxt i) = i := (finRotate N).symm_apply_apply i
  rw [hp] at h2
  simp only [hix, hnix, hyi, hyni, decide_true, decide_false, toInt,
    Bool.false_eq_true, ↓reduceIte] at h1 h2
  omega

/-- Up arrows and their cyclic successors are disjoint. -/
theorem NoConsecutiveUp.disjoint_image {x : Finset (Fin N)} (hx : NoConsecutiveUp x) :
    Disjoint x (x.image nxt) := by
  apply disjoint_left.mpr
  intro i hi him
  obtain ⟨j, hj, rfl⟩ := mem_image.mp him
  exact hx j hj hi

/-- Rotate all up arrows one site to the right. -/
def rotateUp (x : Finset (Fin N)) : Finset (Fin N) := x.image nxt

@[simp] theorem mem_rotateUp (x : Finset (Fin N)) (i : Fin N) :
    i ∈ rotateUp x ↔ prv i ∈ x := by
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simpa only [prv, nxt, Equiv.symm_apply_apply] using hj
  · intro hi
    exact mem_image.mpr ⟨prv i, hi, (finRotate N).apply_symm_apply i⟩

@[simp] theorem card_rotateUp (x : Finset (Fin N)) : (rotateUp x).card = x.card :=
  card_image_of_injective _ (finRotate N).injective

/-- The converse to the interlacing-to-flux bridge, including the empty cycle. -/
theorem interlaced_of_flux {x y : Finset (Fin N)} {h : Fin N → Bool}
    (hf : Flux x y h) : Interlaced x y := by
  cases N with
  | zero =>
    have hy : y = x := Subsingleton.elim _ _
    simp [hy, interlaced_refl]
  | succ k =>
    have hs := validS_of_flux hf
    apply (interlaced_iff_validS _ _).mpr
    cases he : h (Fin.last k)
    · grind
    · grind

/-- A row and its one-site rotation interlace, regardless of adjacent up arrows. -/
theorem interlaced_rotateUp (x : Finset (Fin N)) : Interlaced x (rotateUp x) := by
  apply interlaced_of_flux (h := fun i => decide (i ∈ x))
  intro i
  simp
/-- The plane-wave matrix, with positions indexing rows and momenta indexing columns. -/
def planeWaveMatrix {k : ℕ} (z : Fin k → ℂ) (x : Fin k → ℤ) : Matrix (Fin k) (Fin k) ℂ :=
  fun b a => z a ^ x b

/-- A Slater determinant evaluated on integer lifts. -/
def slater {k : ℕ} (z : Fin k → ℂ) (x : Fin k → ℤ) : ℂ := (planeWaveMatrix z x).det

def centeredMomenta (k : ℕ) (q : ℂ) : Fin k → ℂ :=
  fun a => q ^ (2 * (a.val : ℤ) + 1 - k)

/-! # Exact phase of the centered Slater determinant -/

/-- The projective Vandermonde formula cancels the position-dependent phase exactly. -/
theorem slater_centered_eq_pair_product {k : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin k → ℤ) :
    slater (centeredMomenta k q) x =
      ∏ a : Fin k, ∏ b ∈ Ioi a, (q ^ (x b - x a) - q ^ (x a - x b)) := by
  have he : planeWaveMatrix (centeredMomenta k q) x =
      Matrix.projVandermonde (fun a => q ^ x a) (fun a => (q ^ x a)⁻¹) := by
    ext b a
    have hr : (a.rev.val : ℤ) = k - 1 - a.val := by
      grind
    simp only [planeWaveMatrix, centeredMomenta, Matrix.projVandermonde_apply]
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg_one,
      ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_mul,
      ← _root_.zpow_mul, ← zpow_add₀ hq, hr]
    congr 1
    ring
  rw [slater, he, Matrix.det_projVandermonde]
  apply prod_congr rfl
  intro a _
  apply prod_congr rfl
  intro b _
  rw [zpow_sub₀ hq, zpow_sub₀ hq]
  rfl

/-- The unit complex wave with real phase. -/
def unitWave (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem unitWave_ne_zero (t : ℝ) : unitWave t ≠ 0 := Complex.exp_ne_zero _

theorem unitWave_zpow (t : ℝ) (a : ℤ) : unitWave t ^ a = unitWave (t * a) := by
  rw [unitWave, ← Complex.exp_int_mul]
  unfold unitWave
  congr 1
  push_cast
  ring

theorem unitWave_sub_neg (t : ℝ) :
    unitWave t - unitWave (-t) = 2 * Complex.I * Real.sin t := by
  unfold unitWave
  rw [show (-t : ℝ) * Complex.I = -(t * Complex.I) by simp]
  rw [Complex.exp_mul_I]
  rw [show -(t * Complex.I) = (- t) * Complex.I by ring,
    Complex.exp_mul_I]
  grind [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]

/-- The sine Vandermonde on arbitrary integer lifts. -/
def sineLiftWeight {k : ℕ} (L : ℝ) (x : Fin k → ℤ) : ℝ :=
  ∏ a : Fin k, ∏ b ∈ Ioi a,
    Real.sin (Real.pi * (x b - x a) / L)

/-- The fixed, position-independent phase multiplier. -/
def slaterPhase (k : ℕ) : ℂ :=
  ∏ a : Fin k, ∏ _b ∈ Ioi a, (2 * Complex.I)

theorem slaterPhase_ne_zero (k : ℕ) : slaterPhase k ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro a _
  apply prod_ne_zero_iff.mpr
  intro b _
  simp

/-- Exact equality with the real sine product; there is no residual position phase. -/
theorem slater_centered_unitWave {k : ℕ} (L : ℝ) (x : Fin k → ℤ) :
    slater (centeredMomenta k (unitWave (Real.pi / L))) x =
      slaterPhase k * sineLiftWeight L x := by
  rw [slater_centered_eq_pair_product (unitWave_ne_zero _)]
  have he : ∀ a b : Fin k,
      unitWave (Real.pi / L) ^ (x b - x a) -
        unitWave (Real.pi / L) ^ (x a - x b) =
      (2 * Complex.I) * Real.sin (Real.pi * (x b - x a) / L) := by
    grind [unitWave_zpow, unitWave_sub_neg]
  simp_rw [he]
  simp only [prod_mul_distrib, slaterPhase, sineLiftWeight, Complex.ofReal_prod]

open Complex
/-- The number of ordered pairs `k < l` in `Fin n`, equal to `n(n-1)/2`. -/
def cor34_pairCount (n : ℕ) : ℕ := ∑ k : Fin n, (Finset.Ioi k).card

/-- A single amplitude factor after distributing the normalization `(-2Δ)⁻¹` over
one ordered pair. -/
def cor34_amplitudeFactor (ε x y : ℝ) : ℂ :=
  BetheAnsatz.z x *
    (1 + ((-ε / 2 : ℝ) *
      (Complex.exp (-(I * x)) + BetheAnsatz.z y)))

/-- The regularized coefficient `(-2Δ)^(-n(n-1)/2) A_σ`, extended to `ε=0`. -/
def cor34_normalizedAmplitude {n : ℕ} (ε : ℝ) (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℂ :=
  Equiv.Perm.sign σ *
    ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
      cor34_amplitudeFactor ε (p (σ k)) (p (σ l))

@[simp] theorem cor34_normalizedAmplitude_zero {n : ℕ} (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    cor34_normalizedAmplitude 0 p σ =
      Equiv.Perm.sign σ *
        ∏ k : Fin n, ∏ _l ∈ Finset.Ioi k,
          BetheAnsatz.z (p (σ k)) := by
  simp [cor34_normalizedAmplitude, cor34_amplitudeFactor]

/-- At nonzero ε, the regularized coefficient is exactly the source coefficient multiplied by
`(-ε/2)^(n(n-1)/2)`. -/
theorem cor34_normalizedAmplitude_eq_scaled_amplitude {n : ℕ} (ε : ℝ) (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hε : ε ≠ 0) :
    cor34_normalizedAmplitude ε p σ =
      ((-ε / 2 : ℝ) ^ cor34_pairCount n) *
        BetheAnsatz.amplitude (1 / ε) p σ := by
  let q : ℂ := (-ε / 2 : ℝ)
  have hfactor (x y : ℝ) :
      cor34_amplitudeFactor ε x y =
        q * (BetheAnsatz.z x * BetheAnsatz.scattering (1 / ε) x y) := by
    have hInv : BetheAnsatz.z x * Complex.exp (-(I * x)) = 1 := by
      rw [BetheAnsatz.z, ← Complex.exp_add]
      simp
    have hscale : q * (-2 * (1 / ε : ℝ)) = 1 := by
      dsimp [q]
      push_cast
      field_simp [hε]
    have hcancel : q *
        (BetheAnsatz.z x * (-2 * (1 / ε : ℝ))) = BetheAnsatz.z x := by
      grind
    change BetheAnsatz.z x *
      (1 + q * (Complex.exp (-(I * x)) + BetheAnsatz.z y)) =
      q * (BetheAnsatz.z x *
        (Complex.exp (-(I * x)) + BetheAnsatz.z y -
          2 * (1 / ε : ℝ)))
    have hRhs : q * (BetheAnsatz.z x *
        (Complex.exp (-(I * x)) + BetheAnsatz.z y -
          2 * (1 / ε : ℝ))) =
        BetheAnsatz.z x + q + q * (BetheAnsatz.z x * BetheAnsatz.z y) := by
      grind
    grind
  have hinner (k : Fin n) :
      ∏ l ∈ Finset.Ioi k, q *
        (BetheAnsatz.z (p (σ k)) *
          BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l))) =
      q ^ (Finset.Ioi k).card *
        ∏ l ∈ Finset.Ioi k,
          (BetheAnsatz.z (p (σ k)) *
            BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have houter :
      ∏ k : Fin n, ∏ l ∈ Finset.Ioi k, q *
        (BetheAnsatz.z (p (σ k)) *
          BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l))) =
      ∏ k : Fin n, (q ^ (Finset.Ioi k).card *
        ∏ l ∈ Finset.Ioi k,
          (BetheAnsatz.z (p (σ k)) *
            BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l)))) := by
    apply Finset.prod_congr rfl
    tauto
  calc
    _ =
        Equiv.Perm.sign σ *
          ∏ k : Fin n, ∏ l ∈ Finset.Ioi k, q *
            (BetheAnsatz.z (p (σ k)) *
              BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l))) := by
      unfold cor34_normalizedAmplitude
      simp_rw [hfactor]
    _ = q ^ cor34_pairCount n *
          (Equiv.Perm.sign σ *
            ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
              (BetheAnsatz.z (p (σ k)) *
                BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l)))) := by
      simp only [cor34_pairCount]
      rw [houter, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring

/-- The regularized coordinate Bethe wave.  This is defined at ε=0 by the continuous extension
of each coefficient, so no default branch is used. -/
def cor34_normalizedCoordinate {n : ℕ} (ε : ℝ) (p : Fin n → ℝ)
    (x : Fin n → ℤ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n),
    cor34_normalizedAmplitude ε p σ * BetheAnsatz.planeWave p σ x

/-- The regularized coordinate wave is continuous in `(ε,p)`. -/
theorem normalized_continuous (x : Fin n → ℤ) :
    Continuous (fun q : ℝ × (Fin n → ℝ) => cor34_normalizedCoordinate q.1 q.2 x) := by
  unfold cor34_normalizedCoordinate cor34_normalizedAmplitude cor34_amplitudeFactor planeWave z
  fun_prop

/-- Away from `ε=0`, the regularized coordinate is exactly the source coordinate wave multiplied
by `(-ε/2)^(n(n-1)/2)`. -/
theorem cor34_normalizedCoordinate_eq_scaled_coordinateWave {n : ℕ} (ε : ℝ)
    (p : Fin n → ℝ) (x : Fin n → ℤ) (hε : ε ≠ 0) :
    cor34_normalizedCoordinate ε p x =
      ((-ε / 2 : ℝ) ^ cor34_pairCount n) *
        BetheAnsatz.coordinateWave (1 / ε) p x := by
  unfold cor34_normalizedCoordinate BetheAnsatz.coordinateWave
  simp_rw [cor34_normalizedAmplitude_eq_scaled_amplitude ε p _ hε]
  calc
    _ =
      ∑ σ : Equiv.Perm (Fin n),
        ((-ε / 2 : ℝ) ^ cor34_pairCount n) *
          (BetheAnsatz.amplitude (1 / ε) p σ * BetheAnsatz.planeWave p σ x) := by
        ring
    _ = _ := by rw [Finset.mul_sum]

private def slid (x : State N n) (i : Fin n) := positions x i + (n - 1 - i.val : ℕ)

/-- At the free-fermion end the rescaled wave reduces to a Slater determinant. -/
lemma wave_zero (x : State N n) :
    cor34_normalizedCoordinate 0 (Bethe.discreteBaseSolution N n) (positions x) =
      slaterPhase n * sineLiftWeight (↑(N - n)) (slid x) := by
  rw [← slater_centered_unitWave,slater, ← Matrix.det_transpose,Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [cor34_normalizedAmplitude_zero,mul_assoc,planeWave,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro k _
  let q := Real.pi / (N - n : ℕ)
  have hz : centeredMomenta n (unitWave q) (σ k) = z (Bethe.discreteBaseSolution N n (σ k)) := by
    unfold centeredMomenta unitWave z
    rw [← Complex.exp_int_mul]
    unfold Bethe.discreteBaseSolution Bethe.discreteBetheIndex q
    push_cast
    ring
  change _ = centeredMomenta n (unitWave q) (σ k) ^ slid x k
  rw [hz,slid,zpow_add₀ (z_ne_zero _),zpow_natCast,mul_comm]
  simp only [Finset.prod_const, Fin.card_Ioi]
  congr 1
  rw [z,← Complex.exp_int_mul,mul_comm]

lemma slid_bounds (x : State N n) (hx : NoConsecutiveUp x.1)
    (a b : Fin n) (hab : a < b) :
    slid x a < slid x b ∧ slid x b - slid x a < ↑(N - n) := by
  let f := x.1.orderEmbOfFin x.2
  have ht : StrictMono (slid x) := by
    cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hl : f i.castSucc < f i.succ := f.strictMono Fin.castSucc_lt_succ
      have hne : nxt (f i.castSucc) ≠ f i.succ :=
        fun e => hx _ (orderEmbOfFin_mem _ _ _) (e.symm ▸ orderEmbOfFin_mem _ _ _)
      have h := nxt_val_of_lt (f i.castSucc) (by omega)
      change ((f i.castSucc).val : ℤ) + _ < (f i.succ).val + _
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
  refine ⟨ht hab,?_⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨n-1,by omega⟩
  have hne : nxt (f j) ≠ f i :=
    fun e => hx _ (orderEmbOfFin_mem _ _ _) (e.symm ▸ orderEmbOfFin_mem _ _ _)
  have hj := nxt_val_wrap (f j)
  have ha := ht.monotone (show i ≤ a from Nat.zero_le _)
  have hb := ht.monotone (show b ≤ j by simp [j,Fin.le_def]; omega)
  have hzi : slid x i = (f i).val + (n - 1 : ℕ) := by simp [slid,positions,i,f]
  have hzj : slid x j = (f j).val := by simp [slid,positions,j,f]
  by_cases h : (f j).val + 1 = N
  · have := hj h
    omega
  omega

private def normalized (P : ℝ → Fin n → ℝ) (d : ℝ) (x : State N n) : ℝ :=
  (cor34_normalizedCoordinate (1 / d) (P d) (positions x) / slaterPhase n).re

lemma weight_pos (h : n < N) (x : State N n) (hx : NoConsecutiveUp x.1) :
    0 < sineLiftWeight (↑(N - n)) (slid x) := by
  have hL : 0 < (↑(N - n) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  apply prod_pos
  intro a _
  apply prod_pos
  intro b hb
  obtain ⟨h1,h2⟩ := slid_bounds x hx a b (mem_Ioi.mp hb)
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr (by exact_mod_cast h1))) hL
  rw [div_lt_iff₀ hL]
  apply mul_lt_mul_of_pos_left _ Real.pi_pos
  exact_mod_cast h2

private def C (d : ℝ) := Real.sqrt (2 - 2*d)

private lemma Cpos {d : ℝ} (hd : d < -1) : 2 < C d := by
  rw [C,Real.lt_sqrt (by norm_num)]
  linarith

private lemma independent (hs : 2*n ≤ N) : ∃ x : State N n, NoConsecutiveUp x.1 := by
  let f : Fin n → Fin N := fun k => ⟨2 * k.val + 1, by omega⟩
  have hf : Function.Injective f := by
    intro i j e
    have := congrArg Fin.val e
    dsimp [f] at this
    omega
  refine ⟨⟨univ.image f, by rw [card_image_of_injective _ hf];simp⟩, ?_⟩
  intro i hi hi'
  obtain ⟨k,_,hk⟩ := mem_image.mp hi
  obtain ⟨l,_,hl⟩ := mem_image.mp hi'
  have h1 := congrArg Fin.val hk
  have h2 := congrArg Fin.val hl
  dsimp [f] at h1 h2
  by_cases h : i.val + 1 = N
  · have := nxt_val_wrap i h
    omega
  · have := nxt_val_of_lt i (by omega)
    omega

private lemma root_lower (hn : 0 < n) (hs : 2*n ≤ N) {c : ℝ} (hc : 0 < c)
    {u : State N n → ℝ} (hu : ∀ i, 0 < u i) {r : ℝ}
    (he : transferBlock N c n *ᵥ u = r • u) : c^(2*n) ≤ r := by
  obtain ⟨x,hx⟩ := independent hs
  let y : State N n := ⟨rotateUp x.1, by rw [card_rotateUp,x.2]⟩
  have hd : Disjoint x.1 y.1 := hx.disjoint_image
  have hne : x.1 ≠ y.1 := by
    obtain ⟨i,hi⟩ := card_pos.mp (x.2.symm ▸ hn)
    grind [Finset.disjoint_left]
  have hxy : transferBlock N c n x y = c ^ (2*n) := by
    rw [transferBlock_apply, transferMatrix_apply_of_ne hne (interlaced_rotateUp _)]
    change c ^ arrowDistance x.1 y.1 = _
    rw [(arrowDistance_eq_two_mul_iff _ _).mpr hd]
  have hbound (a b : State N n) : transferBlock N c n a b * u b ≤ r * u a := by
    have he' := congrFun he a
    exact (single_le_sum (f := fun j => transferBlock N c n a j * u j)
      (fun j _ => mul_nonneg (transferBlock_nonneg hc.le _ _ _) (hu j).le) (mem_univ b)).trans_eq he'
  rcases le_total (u x) (u y) with h|h
  · have := hbound x y
    rw [hxy] at this
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left h (by positivity)).trans this) (hu x)
  · have := hbound y x
    rw [transferBlock_apply,transferMatrix_symm,← transferBlock_apply,hxy] at this
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left h (by positivity)).trans this) (hu y)

/-- The top degree of a transfer entry can only occur between independent rows. -/
private lemma row_small (hn : 0 < n) (x y : State N n) (hx : ¬ NoConsecutiveUp x.1) :
    Tendsto (fun d => transferBlock N (C d) n y x / C d^(2*n)) atBot (𝓝 0) := by
  have hc : Tendsto C atBot atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_le_atBot (-|b|)] with d hd
    linarith [le_abs_self b, abs_nonneg b]
  simp only [transferBlock_apply,transferMatrix_symm,transferMatrix_apply]
  by_cases h : x.1 = y.1
  · simp only [h,↓reduceIte]
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp hc)
  by_cases hi : Interlaced x.1 y.1
  · have hd := mt (noConsecutiveUp_of_interlaced_disjoint hi) hx
    have hk : arrowDistance x.1 y.1 < 2*n := by
      have := mt (arrowDistance_eq_two_mul_iff x y).mp hd
      have : (x.1 \ y.1).card ≤ n := (card_le_card sdiff_subset).trans_eq x.2
      grind [arrowDistance_state]
    simp only [h,hi,↓reduceIte]
    refine (tendsto_const_nhds (x := 1) |>.div_atTop
      ((tendsto_pow_atTop (n := 2*n-arrowDistance x.1 y.1) (by omega)).comp hc)).congr' ?_
    filter_upwards [hc.eventually (eventually_gt_atTop 0)] with d hd
    change 1 / C d ^ _ = C d ^ arrowDistance x.1 y.1 / _
    rw [pow_sub₀ _ hd.ne' hk.le]
    field_simp
  · simp [h,hi]

/-- Instead of diagonalizing a singular limiting matrix, bound the negative
part of the wave (relative to a positive constant) after one transfer step. -/
private theorem eventually_overlap (hn : 0 < n) (hs : 2*n ≤ N) {P : ℝ → Fin n → ℝ}
    (hp : Tendsto P atBot (𝓝 (Bethe.discreteBaseSolution N n))) :
    ∀ᶠ d in atBot, ∀ u : State N n → ℝ, (∀ i, 0 < u i) → ∀ r : ℝ,
      transferBlock N (C d) n *ᵥ u = r • u → u ⬝ᵥ normalized P d ≠ 0 := by
  let w (x : State N n) := sineLiftWeight (↑(N - n)) (slid x)
  have hw (x : State N n) : Tendsto (fun d => normalized P d x) atBot (𝓝 (w x)) := by
    have ht := (normalized_continuous (positions x)).continuousAt.tendsto.comp
      ((show Tendsto (fun d : ℝ => 1/d) atBot (𝓝 0) by simpa using tendsto_inv_atBot_zero).prodMk_nhds hp)
    rw [wave_zero] at ht
    simpa [normalized, Function.comp_def,w,slaterPhase_ne_zero] using
      (Complex.continuous_re.tendsto _).comp (ht.div_const (slaterPhase n))
  obtain ⟨a,ha⟩ := independent hs
  let : Nonempty (State N n) := ⟨a⟩
  obtain ⟨b,hb,hb'⟩ := (univ.filter fun x : State N n => NoConsecutiveUp x.1).exists_min_image w
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  let δ := w b / 2
  have hd : 0 < δ := half_pos (weight_pos (by omega) _ (mem_filter.mp hb).2)
  let A d := transferBlock N (C d) n
  let loss d (x : State N n) := max (δ - normalized P d x) 0
  have hsmall : ∀ᶠ d in atBot, ∀ y : State N n, (A d *ᵥ loss d) y / C d^(2*n) < δ := by
    refine eventually_all.mpr fun y => ?_
    suffices Tendsto (fun d => (A d *ᵥ loss d) y / C d^(2*n)) atBot (𝓝 0) from
      this.eventually (gt_mem_nhds hd)
    simp only [mulVec,dotProduct,Finset.sum_div]
    rw [← Finset.sum_const_zero]
    refine tendsto_finsetSum _ fun x _ => ?_
    by_cases hx : NoConsecutiveUp x.1
    · have hh : δ < w x := lt_of_lt_of_le (by dsimp [δ] at *; linarith)
        (hb' x (mem_filter.mpr ⟨mem_univ _,hx⟩))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hw x).eventually (lt_mem_nhds hh)] with d h
      simp [loss,max_eq_right (sub_nonpos.mpr (le_of_lt h))]
    · have hm := (row_small hn x y hx).mul
        ((tendsto_const_nhds (x := δ) |>.sub (hw x)).max (tendsto_const_nhds (x := 0)))
      simpa only [div_mul_eq_mul_div,zero_mul,A,loss] using hm
  filter_upwards [hsmall,eventually_lt_atBot (-1)] with d h h'
  intro u hu r he hz
  have hc : 0 < C d := by linarith [Cpos h']
  have hr := root_lower hn hs hc hu he
  let e : State N n → ℝ := fun _ => δ
  have hlt : u ⬝ᵥ A d *ᵥ (e - normalized P d) < u ⬝ᵥ r • e := by
    refine sum_lt_sum_of_nonempty univ_nonempty fun y _ => mul_lt_mul_of_pos_left ?_ (hu y)
    calc
      _ ≤ (A d *ᵥ loss d) y := by
        unfold mulVec dotProduct
        apply sum_le_sum
        intro x _
        exact
          mul_le_mul_of_nonneg_left (le_max_left _ _) (transferBlock_nonneg hc.le n y x)
      _ < δ * C d^(2*n) := (div_lt_iff₀ (by positivity)).mp (h y)
      _ ≤ r * δ := by rw [mul_comm]; gcongr
  have sym : (A d)ᵀ = A d := by simpa [A] using (transferBlock_isHermitian n).eq
  rw [Matrix.dotProduct_mulVec,← mulVec_transpose,sym,show A d *ᵥ u = _ from he,
    smul_dotProduct,dotProduct_sub,hz,sub_zero,dotProduct_smul] at hlt
  exact lt_irrefl _ hlt
theorem cor34_discreteBethe_phase (n : ℕ) (j : Fin n) :
    Complex.exp (I * (2 * Real.pi *
      Bethe.discreteBetheIndex n j : ℝ)) = (-1) ^ (n - 1) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hindex :
      2 * Real.pi * Bethe.discreteBetheIndex n j =
        (2 * j.val - (n - 1)) * Real.pi := by
    unfold Bethe.discreteBetheIndex
    ring
  have harg : I * (2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ) =
      j.val * (2 * Real.pi * I) +
        (n - 1 : ℕ) * (-(Real.pi * I)) := by
    simp [hindex, Nat.cast_sub hn]; ring
  have hperiod : Complex.exp (j.val * (2 * Real.pi * I)) = 1 := by
    simp
  have hsign : Complex.exp ((n - 1 : ℕ) * (-(Real.pi * I))) =
      (-1) ^ (n - 1) := by
    rw [Complex.exp_nat_mul]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [harg, Complex.exp_add, hperiod, hsign, one_mul]

/-- Every solution of the discrete equations with centered indices satisfies the Bethe
equations used by Theorem 3.1. -/
theorem cor34_discreteBetheEquation_to_betheEquations
    {Δ : ℝ} {N n : ℕ} (p : Fin n → ℝ)
    (hBE : Bethe.DiscreteBetheEquation Δ N n p) :
    BetheAnsatz.BetheEquations N Δ p := by
  intro j
  have hphase := cor34_discreteBethe_phase n j
  calc
    _ =
        Complex.exp (I * (N * p j : ℝ)) := by
          congr 1
          push_cast
          ring
    _ = Complex.exp (I *
        (2 * Real.pi * Bethe.discreteBetheIndex n j -
          ∑ k : Fin n, Bethe.theta Δ (p j) (p k) : ℝ)) := by
          rw [hBE]
    _ = Complex.exp (I * (2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ)) *
        Complex.exp (- (I * (∑ k : Fin n, Bethe.theta Δ (p j) (p k)))) := by
          rw [show I *
              (2 * Real.pi * Bethe.discreteBetheIndex n j -
                ∑ k : Fin n, Bethe.theta Δ (p j) (p k) : ℝ) =
                I * (2 * Real.pi * Bethe.discreteBetheIndex n j : ℝ) +
                  - (I * (∑ k : Fin n, Bethe.theta Δ (p j) (p k))) by
                    push_cast
                    ring,
            Complex.exp_add]
    _ = _ := by
          rw [hphase]

/-- For even particle number, symmetry and strict ordering exclude a zero momentum. -/
theorem cor34_even_S_n_roots_nonzero {n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ Bethe.S_n n) (hn : Even n) (j : Fin n) : p j ≠ 0 := by
  intro hj
  have hrev : Fin.rev j = j := hp.2.1.injective (by simp [hp.2.2 j, hj, neg_zero])
  grind

/-- For odd particle number, the fixed middle index is the unique zero momentum. -/
theorem cor34_odd_S_n_center_zero {n q : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ Bethe.S_n n) (hnq : n + 1 = 2 * q) :
    p ⟨q - 1, by omega⟩ = 0 := by
  let l : Fin n := ⟨q - 1, by omega⟩
  have hrev : Fin.rev l = l := by
    grind
  have hs := hp.2.2 l
  grind

/-- The real Bethe eigenvalue `Λ(p)` in the two source formulas, selected by root parity. -/
@[expose] public def cor34BetheLambda (N n : ℕ) (c : ℝ) (p : Fin n → ℝ) : ℝ := by
  exact if he : Even n then
    2 * ∏ j : Fin n, ‖BetheAnsatz.M c (BetheAnsatz.z (p j))‖
  else
    let q : ℕ := n / 2 + 1
    let l : Fin n := ⟨q - 1, by
      have ho : Odd n := Nat.not_even_iff_odd.mp he
      obtain ⟨k, hk⟩ := ho
      omega
    ⟩
    (2 + c ^ 2 * (N - 1) + c ^ 2 *
      ∑ j ∈ Finset.univ.erase l,
        deriv (fun t => Bethe.theta (BetheAnsatz.anisotropy c) t (p j)) 0) *
      ∏ j ∈ Finset.univ.erase l, ‖BetheAnsatz.M c (BetheAnsatz.z (p j))‖

private def wave {N n : ℕ} (p : ℝ → Fin n → ℝ) (d : ℝ) (x : State N n) :=
  (blockWave d (p d) x / slaterPhase n).re

private lemma anisotropy_C {d : ℝ} (hd : d < -1) : anisotropy (C d) = d := by
  rw [anisotropy,C,Real.sq_sqrt (by linarith)]
  ring

private lemma center_zero {p : Fin n → ℝ} (hp : p ∈ Bethe.S_n n) (ho : ¬ Even n) :
    p ⟨n / 2 + 1 - 1, by grind⟩ = 0 :=
  cor34_odd_S_n_center_zero hp (by grind)

private lemma wave_eig {p : ℝ → Fin n → ℝ} {d : ℝ} (hd : d < -1)
    (hp : p d ∈ Bethe.S_n n) (hBE : Bethe.DiscreteBetheEquation d N n (p d)) :
    transferBlock N (C d) n *ᵥ wave p d = cor34BetheLambda N n (C d) (p d) • wave p d := by
  let A := transferBlock N (C d) n
  let B : State N n → ℂ := blockWave d (p d)
  let l := cor34BetheLambda N n (C d) (p d)
  have hc := Cpos hd
  have hBE' := cor34_discreteBetheEquation_to_betheEquations _ hBE
  have h : A.map (algebraMap ℝ ℂ) *ᵥ B = (l : ℂ) • B := by
    dsimp only [l,cor34BetheLambda]
    split
    next he =>
      rw [← Bethe.ratio_eigenvalueRegular hc hp]
      simpa [anisotropy_C hd] using bethe_regular hc (p d) hp.1
        (by rw [anisotropy_C hd]; exact hBE')
        (cor34_even_S_n_roots_nonzero hp he)
    next ho =>
      rw [← Bethe.ratio_eigenvalueZero (N := N) hc hp _ (center_zero hp ho)]
      simpa [anisotropy_C hd] using bethe_zero hc (p d) hp.1
        (by rw [anisotropy_C hd]; exact hBE')
        hp.2.1.injective _ (center_zero hp ho)
  funext x
  have h' := congrArg (fun w => (w / slaterPhase n).re) (congrFun h x)
  simpa [mulVec,dotProduct,Finset.sum_div,mul_div_assoc,A,B,l,wave] using h'

private lemma analytic_wave {p : ℝ → Fin n → ℝ} {d : ℝ} (hp : AnalyticAt ℝ p d) :
    AnalyticAt ℝ (wave (N := N) p) d := by
  refine AnalyticAt.pi fun x => ?_
  have hp' (j : Fin n) : AnalyticAt ℝ (fun t => p t j) d :=
    (show AnalyticAt ℝ (fun x : Fin n → ℝ => x j) (p d) from by
      convert (ContinuousLinearMap.proj (R := ℝ) j).analyticAt (p d) using 1; rfl).comp hp
  have hexp {f : ℝ → ℂ} (h : AnalyticAt ℝ f d) : AnalyticAt ℝ (fun t => Complex.exp (f t)) d :=
    analyticAt_cexp.restrictScalars.comp h
  have hcast {f : ℝ → ℝ} (h : AnalyticAt ℝ f d) : AnalyticAt ℝ (fun t => (f t : ℂ)) d :=
    (Complex.ofRealCLM.analyticAt _).comp h
  unfold wave blockWave coordinateWave amplitude planeWave scattering z
  refine (Complex.reCLM.analyticAt _).comp (AnalyticAt.mul ?_ analyticAt_const)
  repeat' first | exact analyticAt_const | exact analyticAt_id | apply hp' | apply hexp |
    apply hcast | apply AnalyticAt.add | apply AnalyticAt.sub | apply AnalyticAt.mul |
    apply AnalyticAt.neg | apply Finset.analyticAt_fun_prod | apply Finset.analyticAt_fun_sum | intro

private lemma cont_deriv {f g : ℝ → ℝ} {d : ℝ} (hf : ContinuousAt f d) (hg : ContinuousAt g d)
    (hd : f d < -1) : ContinuousAt (fun x => deriv (fun t => Bethe.theta (f x) t (g x)) 0) d := by
  let F (p : ℝ × ℝ × ℝ) := Bethe.theta p.1 p.2.1 p.2.2
  have h₁ : ContinuousAt (fun x => (f x, (0 : ℝ), g x)) d := hf.prodMk (continuousAt_const.prodMk hg)
  have h : ContinuousAt (fun x => fderiv ℝ F (f x,0,g x) (0,1,0)) d :=
    ((Bethe.analyticAt_theta hd 0 (g d)).fderiv.continuousAt.comp (f := fun x => (f x,0,g x)) h₁).clm_apply continuousAt_const
  refine h.congr ?_
  filter_upwards [hf.eventually (gt_mem_nhds hd)] with x hx
  have hG : HasDerivAt (fun t : ℝ => (f x,t,g x)) (0,1,0) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact (HasFDerivAt.comp_hasDerivAt 0
    (Bethe.analyticAt_theta hx 0 (g x)).differentiableAt.hasFDerivAt hG).deriv.symm

private lemma cont_l {d : ℝ} {p : ℝ → Fin n → ℝ} (hd : d < -1) (hp : ContinuousAt p d)
    (hs : p d ∈ Bethe.S_n n) : ContinuousAt (fun t => cor34BetheLambda N n (C t) (p t)) d := by
  have hc : ContinuousAt C d := by unfold C; fun_prop
  have hg (j : Fin n) : ContinuousAt (fun t => p t j) d := (continuous_apply j).continuousAt.comp hp
  have hprod (s : Finset (Fin n)) (hs' : ∀ j ∈ s, p d j ≠ 0) :
      ContinuousAt (fun t => ∏ j ∈ s, ‖M (C t) (z (p t j))‖) d := by
    refine tendsto_finsetProd _ fun j hj => ?_
    have hne := sub_ne_zero.mpr (z_ne_one (hs.1 j) (hs' j hj)).symm
    change ContinuousAt (fun t => ‖M (C t) (z (p t j))‖) d
    unfold M z
    fun_prop (disch := exact hne)
  unfold cor34BetheLambda
  split
  next he => exact continuousAt_const.mul (hprod _ fun j _ => cor34_even_S_n_roots_nonzero hs he j)
  next ho =>
    refine ContinuousAt.mul (ContinuousAt.add ?_ (ContinuousAt.mul (hc.pow _) ?_))
      (hprod _ fun i hi h => (mem_erase.mp hi).1 (hs.2.1.injective (h.trans (center_zero hs ho).symm)))
    · fun_prop
    · refine tendsto_finsetSum _ fun j _ => ?_
      exact cont_deriv
        (by unfold anisotropy; fun_prop) (hg j) (anisotropy_lt_neg_one (Cpos hd))

/-- The fixed-phase wave is not identically zero and identifies the Perron
eigenvalue for sufficiently negative anisotropy. -/
private lemma equals_at_bot {p : ℝ → Fin n → ℝ} {d₀ : ℝ} (hd : d₀ < -1)
    (hn : 0 < n) (hs : 2*n ≤ N)
    (hP : Tendsto p atBot (𝓝 (Bethe.discreteBaseSolution N n))) {l : ℝ → ℝ}
    (he : ∀ d ≤ d₀, transferBlock N (C d) n *ᵥ wave p d = l d • wave p d) :
    ∃ d ≤ d₀, wave (N := N) p d ≠ 0 ∧ l d = pfRoot (transferBlock N (C d) n) := by
  obtain ⟨d,h,h'⟩ := ((eventually_overlap hn hs hP).and (eventually_le_atBot d₀)).exists
  have hc := Cpos (h'.trans_lt hd)
  let : Nonempty (State N n) := (independent hs).nonempty
  obtain ⟨hnn,hpow⟩ := nonneg_and_exists_pow_pos_of_isIrreducible
    (transferBlock_isIrreducible (N := N) (n := n) (by linarith) (by omega))
  obtain ⟨u,hu,hu'⟩ := exists_pos_eigenvector hnn hpow (transferBlock_isHermitian _)
  have hscale : normalized p d = ((- (1 / d) / 2) ^ cor34_pairCount n) • wave (N := N) p d := by
    funext x
    rw [normalized, cor34_normalizedCoordinate_eq_scaled_coordinateWave _ _ _ (div_ne_zero one_ne_zero (by linarith))]
    rw [← Complex.ofReal_pow, mul_div_assoc, Complex.re_ofReal_mul]
    simp [wave,blockWave]
  have hnz := h u hu _ hu'
  rw [hscale,dotProduct_smul] at hnz
  have hov : u ⬝ᵥ wave p d ≠ 0 := fun e => hnz (by rw [e,smul_zero])
  exact ⟨d,h',fun e => hov (by rw [e,dotProduct_zero]),
    (equal_of_overlap (transferBlock_isHermitian _) hu' (he _ h') hov).symm⟩

/-- For every sufficiently wide row, identify the Perron root of the sector
with deficit `r` using rapidities with uniform counting-function bounds. -/
public theorem perron_bethe (r : ℕ) {l c : ℝ} (hl : 0 < l) (hc : 2 < c) (hc' : Real.cosh l = -anisotropy c) :
    ∃ δ B : ℝ, ∀ᶠ N : ℕ in atTop, Even N → ∃ x : Fin (N/2-r) → ℝ,
      Bethe.Roots N (N/2-r) r (Real.exp (-l)) δ B x ∧
      cor34BetheLambda N (N/2-r) c (Bethe.kMap l ∘ x) = Lambda c N r := by
  have hd₀ := anisotropy_lt_neg_one hc
  obtain ⟨δ,B,hfamily⟩ := Bethe.bethe_family r hd₀
  refine ⟨δ,B,?_⟩
  filter_upwards [hfamily,eventually_ge_atTop (2*r+2)] with N hf hN hE
  let n := N/2-r
  have hs : 2*n ≤ N := by dsimp [n];omega
  have hn : 0 < n := by dsimp [n];omega
  have hfit : Bethe.Fit N n r := ⟨hn,by rw [Nat.even_iff] at hE;dsimp [n];omega⟩
  obtain ⟨p,x,hp,hL,hp₀,hx⟩ := hf n hfit
  rw [← Bethe.eq_lamOf hl hc'] at hx hp₀
  refine ⟨x,hx,?_⟩
  have he := fun t (ht : t ≤ anisotropy c) => wave_eig (ht.trans_lt hd₀) (hp _ ht).1 (hp _ ht).2.1
  let : Nonempty (State N n) := (independent hs).nonempty
  have hC : C (anisotropy c) = c := by unfold C anisotropy;ring_nf;exact Real.sqrt_sq (by linarith)
  rw [← hp₀]
  unfold Lambda
  conv_lhs => arg 3; rw [← hC]
  conv_rhs => arg 1; arg 2; rw [← hC]
  refine continue_perron ?_ ?_
    (fun _ _ => transferBlock_isHermitian _)
    (fun t ht => transferBlock_isIrreducible (by linarith [Cpos (ht.trans_lt hd₀)]) (by omega))
    (fun t ht => analytic_wave (hp t ht).2.2) he (equals_at_bot hd₀ hn hs hL he)
  · apply Continuous.continuousOn
    apply continuous_matrix
    intro x y
    simp only [transferBlock_apply,transferMatrix_apply]
    unfold C; split_ifs <;> fun_prop
  · intro t ht
    exact (cont_l (lt_of_le_of_lt ht hd₀) (hp t ht).2.2.continuousAt (hp t ht).1).continuousWithinAt

end PottsDiscontinuity.SixVertex
