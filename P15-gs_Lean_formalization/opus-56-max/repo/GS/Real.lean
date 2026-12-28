import GS.Refl
open Matrix NormedSpace Filter Topology Kronecker
namespace GS
noncomputable section
variable {p : ℕ}
local notation "𝔽" => Fin (p+3)
local notation "𝔸" => Matrix (Fin (p+3) × Fin 2) (Fin (p+3) × Fin 2) ℝ
local notation "𝔻" => Matrix (Fin 2) (Fin 2) ℝ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def Jm : 𝔻 := !![0, -1; 1, 0]
def Sm (w : ℂ) : 𝔻 := !![w.re, w.im; w.im, -w.re]
def Gm (i : 𝔽) : Mat (p+3) := single 0 i 1 - single i 0 1

theorem comm {m s : 𝔻} (h : m * s = s * m) (hs : Rf s) : m 1 0 = m 0 1 ∧ ∃ r : ℝ, (⟨m 0 0 - m 1 1, m 1 0 + m 0 1⟩ : ℂ) = ⟨s 0 0, s 0 1⟩ * r := by
  have e i j := congr($h i j)
  obtain ⟨h1, h2, -, n⟩ := hs
  simp [mul_apply, Fin.forall_fin_two, h1, h2] at e n
  obtain ⟨⟨e1, e2⟩, e3, -⟩ := e
  have h5 : m 1 0 = m 0 1 := by linear_combination (s 0 0 / 2) * (e2 + e3) - s 0 1 * e1 - (m 1 0 - m 0 1) * n
  refine ⟨h5, (m 0 0 - m 1 1) * s 0 0 + 2 * m 0 1 * s 0 1, Complex.ext ?_ ?_⟩ <;> simp
  · linear_combination -(m 0 0 - m 1 1) * n + s 0 1 * e2
  · linear_combination h5 - 2 * m 0 1 * n - s 0 0 * e2

theorem rot_ex {z : ℂ} (hz : ‖z‖ = 1) : Rf (Sm z) ∧ ∃ K ∈ unitary 𝔻, star K * Sm z * K = diagonal ![1, -1] := by
  have h0 := (Complex.sq_norm z).symm
  rw [hz, Complex.normSq_apply] at h0
  refine ⟨by simp [Rf, Sm, h0], ?_⟩
  obtain ⟨κ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hz
  have h := (Complex.sq_norm κ).symm
  rw [hz, Complex.normSq_apply] at h
  refine ⟨!![κ.re, -κ.im; κ.im, κ.re], ?_, ?_⟩
  · refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> linarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Sm, pow_two]
    · linear_combination (κ.re * κ.re + κ.im * κ.im + 1) * h
    · ring
    · ring
    · linear_combination -(κ.re * κ.re + κ.im * κ.im + 1) * h

abbrev WR (p : ℕ) := ((Fin (p+3) → ℝ) × Mat (p+3) × (Fin (p+3) → ℝ)) × (Fin 2 → ℂ)

def bR : WR p →ₗ[ℝ] 𝔸 where
  toFun w := (w.1.2.1 - w.1.2.1ᵀ) ⊗ₖ 1 + (Gm 1 ⊗ₖ Sm (w.2 0) + Gm 2 ⊗ₖ Sm (w.2 1))
  map_add' _ _ := by ext ⟨i, r⟩ ⟨j, s⟩; fin_cases r <;> fin_cases s <;> simp [Sm] <;> ring
  map_smul' _ _ := by ext ⟨i, r⟩ ⟨j, s⟩; fin_cases r <;> fin_cases s <;> simp [Sm] <;> ring

theorem bR_comm (w) (z : ℂ) (t : Fin 2 → ℝ) : Commute (bR (p := p) (w, z • Complex.ofReal ∘ t)) (1 ⊗ₖ Sm z) := by
  have h (t : ℝ) : Sm (z * t) * Sm z = Sm z * Sm (z * t) := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Sm] <;> ring
  change (_ ⊗ₖ 1 + (_ ⊗ₖ Sm (z * t 0) + _ ⊗ₖ Sm (z * t 1))) * _ = _ * (_ ⊗ₖ 1 + (_ ⊗ₖ Sm (z * t 0) + _ ⊗ₖ Sm (z * t 1)))
  simp only [add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, h]

theorem exp_cj {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {K : Matrix n n 𝕜} (B : Matrix n n 𝕜) (h : K ∈ unitary _) : exp (K * B * star K) = K * exp B * star K := by
  have := (Unitary.mem_iff.1 h).1
  rw [← inv_eq_left_inv this]
  exact exp_conj K B ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse this))

def dJ : (𝔽 → ℝ) →ₗ[ℝ] 𝔸 where
  toFun l := diagonal l ⊗ₖ Jm
  map_add' _ _ := by ext ⟨i, _⟩ ⟨j, _⟩; by_cases h : i = j <;> simp [h, add_mul]
  map_smul' _ _ := by ext ⟨i, _⟩ ⟨j, _⟩; by_cases h : i = j <;> simp [h, mul_assoc]

theorem dJ_mem (l : 𝔽 → ℝ) : Sp Prod.fst (dJ l) ∧ star (dJ l) = -dJ l := by
  refine ⟨fun i j h => by simp [dJ, h], ?_⟩
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases h : i = j <;> fin_cases r <;> fin_cases s <;> simp [dJ, Jm, h, eq_comm]

theorem E_comm (Q : Mat (p+3)) (w) (z : ℂ) (t : Fin 2 → ℝ) : Commute (Q ⊗ₖ 1 * exp (bR (w, z • Complex.ofReal ∘ t))) (1 ⊗ₖ Sm z) :=
  .mul_left (by simp [Commute, SemiconjBy, ← mul_kronecker_mul]) (bR_comm ..).exp_left

theorem bR_skew (w) : star (bR (p := p) w) = -bR w := by
  ext ⟨i, r⟩ ⟨j, s⟩; fin_cases r <;> fin_cases s <;> simp [bR, Gm, Sm, single_apply, and_comm] <;> ring

def FR (Q : Mat (p+3)) (w : WR p) : 𝔸 := exp (dJ w.1.1) * Q ⊗ₖ 1 * exp (bR w) * exp (dJ w.1.2.2)

theorem FR_mem {Q : Mat (p+3)} (hQ : Q ∈ unitary _) (w) {z : ℂ} (hz : ‖z‖ = 1) (t : Fin 2 → ℝ) : FR Q (w, z • Complex.ofReal ∘ t) ∈ Fam ℝ 𝔽 (Fin 2) := by
  obtain ⟨-, K, hu, hK⟩ := rot_ex hz
  let U : 𝔸 := 1 ⊗ₖ K
  have hU : U ∈ unitary 𝔸 := kronecker_mem_unitary (one_mem _) hu
  have ⟨U1, U2⟩ := Unitary.mem_iff.1 hU
  have sU : Sp Prod.fst U := fun i j h => by simp [U, h]
  let E : 𝔸 := Q ⊗ₖ 1 * exp (bR (w, z • Complex.ofReal ∘ t))
  have hE : Commute E (1 ⊗ₖ Sm z) := E_comm ..
  have uE : E ∈ unitary _ := mul_mem (kronecker_mem_unitary hQ (one_mem _)) (exp_unit (bR_skew _))
  refine ⟨star U * exp (dJ w.2.2), star U * E * U, exp (dJ w.1) * U, .mul (fun i j h => by simp [sU j i h.symm]) (dJ_mem _).1.exp, ?_, (dJ_mem _).1.exp.mul sU,
    mul_mem (Unitary.star_mem hU) (exp_unit (dJ_mem _).2), mul_mem (mul_mem (Unitary.star_mem hU) uE) hU, mul_mem (exp_unit (dJ_mem _).2) hU, ?_⟩
  · have hS : star U * 1 ⊗ₖ Sm z * U = 1 ⊗ₖ diagonal ![1, -1] := by
      simp only [U, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul]
      rw [← hK]; rfl
    have h3 : star U * E * U * 1 ⊗ₖ diagonal ![1, -1] = 1 ⊗ₖ diagonal ![1, -1] * (star U * E * U) := by
      have c X : U * (star U * X) = X := by rw [← mul_assoc, U2, one_mul]
      clear_value E
      rw [← hS]
      simp only [mul_assoc, c]
      rw [← mul_assoc E, hE.eq, mul_assoc]
    generalize star U * E * U = V at h3
    intro ⟨i, r⟩ ⟨j, s⟩ h
    have := congr($h3 (i, r) (j, s))
    fin_cases r <;> fin_cases s <;> simp [mul_apply, Fintype.sum_prod_type, one_apply] at this h ⊢ <;> linarith
  · rw [FR]
    simp only [mul_assoc, E]
    rw [← mul_assoc U, U2, one_mul, ← mul_assoc U, U2, one_mul]

/-- anticonformal part of a block -/
def wf (M : 𝔸) (x : 𝔽 × 𝔽) : ℂ := ⟨M (x.1, 0) (x.2, 0) - M (x.1, 1) (x.2, 1), M (x.1, 1) (x.2, 0) + M (x.1, 0) (x.2, 1)⟩

theorem PR_eq {M : 𝔸} {s : 𝔻} (hs : Rf s) (h : ∀ i j, M.submatrix (Prod.mk i) (Prod.mk j) * s = s * M.submatrix (Prod.mk i) (Prod.mk j)) :
    (∀ i j, M (i, 1) (j, 0) = M (i, 0) (j, 1)) ∧ ∃ r : 𝔽 × 𝔽 → ℝ, (∀ x, wf M x = ⟨s 0 0, s 0 1⟩ * r x) ∧ ∑ x, wf M x ^ 2 = ⟨s 0 0, s 0 1⟩ ^ 2 * (∑ x, r x ^ 2 : ℝ) := by
  choose h1 r hr using fun x : 𝔽 × 𝔽 => comm (h x.1 x.2) hs
  refine ⟨fun i j => h1 (i, j), r, hr, ?_⟩
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_pow, ← hr]; rfl

def θR : 𝔸 →ₗ[ℝ] 𝔽 → 𝔽 → ℝ :=
  let e := entryLinearMap ℝ ℝ
  .pi fun i => .pi fun j => e (i, 0) (j, 0) + e (i, 1) (j, 1) - e (j, 0) (i, 0) - e (j, 1) (i, 1)

def ρR (Q : Mat (p+3)) : 𝔸 →ₗ[ℝ] (𝔽 → ℝ) × (𝔽 → ℝ) × (𝔽 → 𝔽 → ℝ) :=
  let e := entryLinearMap ℝ ℝ
  (LinearMap.pi fun j => e (0, 1) (j, 0) - e (0, 0) (j, 1)).prod ((LinearMap.pi fun i => e (i, 1) (0, 0) - e (i, 0) (0, 1)).prod (θR ∘ₗ .mulLeft ℝ (star (Q ⊗ₖ 1))))

theorem FR_zero {Q : Mat (p+3)} (hQ : Q ∈ unitary _) {z : ℂ} (hz : ‖z‖ = 1) (t : Fin 2 → ℝ) : ρR Q (FR Q (0, z • Complex.ofReal ∘ t)) = ρR Q (Q ⊗ₖ 1) ∧ ∃ r ≥ (0:ℝ), ∑ x, wf (FR Q (0, z • Complex.ofReal ∘ t)) x ^ 2 = z ^ 2 * r := by
  have e : FR Q (0, z • Complex.ofReal ∘ t) = Q ⊗ₖ 1 * exp (bR (0, z • Complex.ofReal ∘ t)) := by simp [FR]
  have h1 : Sp Prod.fst ((1 : Mat (p+3)) ⊗ₖ Sm z) := fun i j h => by simp [h]
  have h2 (i : 𝔽) : ((1 : Mat (p+3)) ⊗ₖ Sm z).submatrix (Prod.mk i) (Prod.mk i) = Sm z := by ext; simp
  have h i j := congr(submatrix $((E_comm Q 0 z t).eq) (Prod.mk i) (Prod.mk j))
  simp only [(bl_mul _ _).2 h1, (bl_mul _ _).1 h1, h2, ← e] at h
  obtain ⟨c1, r, -, c2⟩ := PR_eq (rot_ex hz).1 h
  refine ⟨Prod.ext (funext fun j => ?_) (Prod.ext (funext fun i => ?_) ?_), _, Finset.sum_nonneg fun x _ => sq_nonneg (r x), c2⟩
  · simp [ρR, c1]
  · simp [ρR, c1]
  · have hJ : Jm ∈ unitary 𝔻 := Unitary.mem_iff.2 (by constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Jm, mul_apply])
    let B : 𝔸 := bR (0, z • Complex.ofReal ∘ t)
    have hB : 1 ⊗ₖ Jm * B * star (1 ⊗ₖ Jm) = star B := by
      have h (w) : Jm * Sm w * star Jm = -Sm w := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Jm, Sm]
      rw [bR_skew, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← star_eq_conjTranspose]
      change 1 ⊗ₖ Jm * ((0 - 0ᵀ) ⊗ₖ 1 + (_ ⊗ₖ Sm _ + _ ⊗ₖ Sm _)) * _ = -((0 - 0ᵀ) ⊗ₖ 1 + (_ ⊗ₖ Sm _ + _ ⊗ₖ Sm _))
      simp only [mul_add, add_mul, ← mul_kronecker_mul, h, one_mul, mul_one]
      ext; simp; ring
    have hE := (exp_cj B (kronecker_mem_unitary (one_mem _) hJ)).symm.trans (congrArg exp hB)
    have hE i j : exp B (i, 1) (j, 1) = exp B (j, 0) (i, 0) := by
      have := congr($hE (i, 0) (j, 0))
      rw [star_eq_conjTranspose B, exp_conjTranspose] at this
      simpa [mul_apply, Fintype.sum_prod_type, Jm, one_apply] using this
    have hx : star (Q ⊗ₖ (1 : 𝔻)) * Q ⊗ₖ 1 = 1 := (Unitary.mem_iff.1 (kronecker_mem_unitary hQ (one_mem _))).1
    have hV : star (Q ⊗ₖ (1 : 𝔻)) * FR Q (0, z • Complex.ofReal ∘ t) = exp B := by rw [e, ← mul_assoc, hx, one_mul]
    refine (congrArg θR hV).trans (.trans ?_ (congrArg θR hx).symm)
    ext i j
    simp [θR, hE, one_apply, eq_comm]

theorem same {m a b : 𝔻} (h : m * b = a * m) (ha : Rf a) (hb : Rf b) (hs : m 1 0 = m 0 1) (hn : m 0 0 + m 1 1 ≠ 0) : a = b := by
  have e i j := congr($h i j)
  simp [mul_apply, Fin.forall_fin_two, ha.1, ha.2.1, hb.1, hb.2.1, hs] at e
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
  have h1 : a 0 0 = b 0 0 := mul_left_cancel₀ hn (by linear_combination e4 - e1)
  have h2 : a 0 1 = b 0 1 := mul_left_cancel₀ hn (by linear_combination -e2 - e3)
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha.1, ha.2.1, hb.1, hb.2.1, h1, h2]

theorem real_h1 {Q : Mat (p+3)} (hQ : Q ∈ unitary _) (hne : ∀ i j, Q i j ≠ 0) : ∀ᶠ M in 𝓝[Fam ℝ 𝔽 (Fin 2)] (Q ⊗ₖ 1), ρR Q M = ρR Q (Q ⊗ₖ 1) → ∑ x, wf M x ^ 2 = 0 → M = Q ⊗ₖ 1 := by
  have e1 : ∀ᶠ M in 𝓝 (Q ⊗ₖ (1 : 𝔻)), ∀ i j, M (i, 0) (j, 0) + M (i, 1) (j, 1) ≠ 0 :=
    eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_ne (by fun_prop) (by simp [← two_mul, hne])
  have hx : Q ⊗ₖ (1 : 𝔻) ∈ unitary _ := kronecker_mem_unitary hQ (one_mem _)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds (unit_near hx)] with M hM e1 e2 hρ hP
  obtain ⟨uM, a, b, ha, hb, hab⟩ := fam_refl hM
  have s1 i j (h : M (i, 1) (j, 0) - M (i, 0) (j, 1) = 0) : a i = b j := same (hab i j) (ha i) (hb j) (sub_eq_zero.1 h) (e1 i j)
  have s2 i := s1 i 0 (congr((($hρ).2.1) i).trans (by simp [ρR]))
  have s3 j := s1 0 j (congr((($hρ).1) j).trans (by simp [ρR]))
  obtain ⟨c1, r, hr, c2⟩ := PR_eq (hb 0) fun i j => by simpa [s2, ← s3 j] using hab i j
  have h6 := (mul_eq_zero.1 (c2.symm.trans hP)).resolve_left (pow_ne_zero _ fun h => by
    have n := (hb 0).2.2.2
    simp [show b 0 0 0 = 0 from congr(($h).re), show b 0 0 1 = 0 from congr(($h).im)] at n)
  norm_cast at h6
  have h7 i j := (hr (i, j)).trans (by rw [show r (i, j) = 0 by simpa using (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).1 h6 (i, j) (Finset.mem_univ _), Complex.ofReal_zero, mul_zero])
  have h8 i j : M (i, 0) (j, 0) = M (i, 1) (j, 1) ∧ M (i, 0) (j, 1) = 0 ∧ M (i, 1) (j, 0) = 0 := by
    have a1 := congr(($(h7 i j)).re)
    have a2 := congr(($(h7 i j)).im)
    simp [wf, c1] at a1 a2
    exact ⟨sub_eq_zero.1 a1, a2, (c1 i j).trans a2⟩
  have hV i r j s : (star (Q ⊗ₖ 1) * M : 𝔸) (i, r) (j, s) = ∑ k, Q k i * M (k, r) (j, s) := by
    simp [mul_apply, Fintype.sum_prod_type, one_apply]
  have h9 : θR (star (Q ⊗ₖ 1) * M) = 0 := congr(($hρ).2.2).trans ((congrArg θR (Unitary.mem_iff.1 hx).1).trans (by ext; simp [θR, one_apply, eq_comm]))
  refine e2 uM ?_
  ext ⟨i, r⟩ ⟨j, s⟩
  have := congr($h9 i j)
  simp [θR, hV, h8] at this
  rw [star_apply, hV, hV]
  fin_cases r <;> fin_cases s <;> simp [h8] <;> linarith

theorem real_sing' {Q : Mat (p+3)} (hQ : Q ∈ unitary _) (hne : ∀ i j, Q i j ≠ 0) : ¬EuclideanAtSubset (Fam ℝ 𝔽 (Fin 2)) (Q ⊗ₖ 1) := by
  have hx : star (Q ⊗ₖ (1 : 𝔻)) * Q ⊗ₖ 1 = 1 := (Unitary.mem_iff.1 (kronecker_mem_unitary hQ (one_mem _))).1
  have cE (f : WR p →ₗ[ℝ] 𝔸) : Continuous fun w => exp (f w) := exp_facts.1.comp f.continuous_of_finiteDimensional
  let a : WR p →ₗ[ℝ] 𝔸 := dJ ∘ₗ .fst .. ∘ₗ .fst ..
  let c : WR p →ₗ[ℝ] 𝔸 := dJ ∘ₗ .snd .. ∘ₗ .snd .. ∘ₗ .fst ..
  let e := entryLinearMap ℝ ℝ (m := 𝔽 × Fin 2) (n := 𝔽 × Fin 2)
  refine quad (F := FR Q) (dF (Q ⊗ₖ 1) a bR c (.mulRight ℝ (Q ⊗ₖ 1) ∘ₗ a + .mulLeft ℝ (Q ⊗ₖ 1) ∘ₗ bR + .mulLeft ℝ (Q ⊗ₖ 1) ∘ₗ c) fun w => rfl) (((cE a).matrix_mul continuous_const |>.matrix_mul (cE bR)).matrix_mul (cE c)) (by simp [FR])
    (fun w z t hz => FR_mem hQ w hz t) (ρR Q) (fun M => ?_) (fun z t hz => (FR_zero hQ hz t).1) (P := fun M => ∑ x, wf M x ^ 2) ?_ (fun z t hz => (FR_zero hQ hz t).2) (real_h1 hQ hne)
    ((LinearMap.pi fun k => (e (0, 0) (![1, 2] k, 0)).smulRight (1 : ℂ) + (e (0, 0) (![1, 2] k, 1)).smulRight Complex.I) ∘ₗ .mulLeft ℝ (star (Q ⊗ₖ 1))) fun w => ?_
  · let V : 𝔸 := star (Q ⊗ₖ 1) * M
    let m j := (M (0, 1) (j, 0) - M (0, 0) (j, 1)) / (2 * Q 0 j)
    let l i := (M (i, 1) (0, 0) - M (i, 0) (0, 1)) / (2 * Q i 0) - m 0
    let X : Mat (p+3) := of fun i j => (V (i, 0) (j, 0) + V (i, 1) (j, 1)) / 4
    have hT : dJ l * Q ⊗ₖ 1 + Q ⊗ₖ 1 * bR ((l, X, m), 0) + Q ⊗ₖ 1 * dJ m = (diagonal l * Q + Q * diagonal m) ⊗ₖ Jm + (Q * (X - Xᵀ)) ⊗ₖ 1 := by
      have : Sm 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sm]
      change diagonal l ⊗ₖ Jm * _ + _ * (_ ⊗ₖ 1 + (_ ⊗ₖ Sm 0 + _ ⊗ₖ Sm 0)) + _ * diagonal m ⊗ₖ Jm = _
      simp [this, ← mul_kronecker_mul, add_kronecker]
      abel
    have hV : star (Q ⊗ₖ 1) * ((diagonal l * Q + Q * diagonal m) ⊗ₖ Jm + (Q * (X - Xᵀ)) ⊗ₖ 1) = (Qᵀ * (diagonal l * Q + Q * diagonal m)) ⊗ₖ Jm + (X - Xᵀ) ⊗ₖ 1 := by
      rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul, ← mul_assoc _ Q, show Qᴴ * Q = 1 from (Unitary.mem_iff.1 hQ).1, one_mul]
      rfl
    refine ⟨(l, X, m), (congrArg (ρR Q) hT).trans (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun i => ?_) ((congrArg θR hV).trans (funext₂ fun i j => ?_))))⟩
    · have := hne 0 j
      have := hne 0 0
      simp [ρR, Jm, l, m]
      field_simp
      ring
    · have := hne i 0
      simp [ρR, Jm, l]
      field_simp
      ring
    · change _ = V (i, 0) (j, 0) + V (i, 1) (j, 1) - V (j, 0) (i, 0) - V (j, 1) (i, 1)
      simp [θR, Jm, X]
      ring
  · exact continuous_finsetSum _ fun x _ => (Complex.equivRealProdCLM.symm.continuous.comp (.prodMk (by fun_prop) (by fun_prop)) : Continuous fun M : 𝔸 => wf M x).pow 2
  · have : star (Q ⊗ₖ 1) * (dJ 0 * Q ⊗ₖ 1 + Q ⊗ₖ 1 * bR (0, w) + Q ⊗ₖ 1 * dJ 0) = bR (0, w) := by
      rw [map_zero, zero_mul, mul_zero, zero_add, add_zero, ← mul_assoc, hx, one_mul]
    ext k
    refine (congrArg₂ (fun a b : ℝ => a • (1 : ℂ) + b • Complex.I) congr($this (0, 0) (![1, 2] k, 0)) congr($this (0, 0) (![1, 2] k, 1))).trans ?_
    fin_cases k <;> apply Complex.ext <;> simp [bR, Gm, Sm, single_apply, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < p + 3 by omega)]
end
end GS
