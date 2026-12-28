module

public import Erdos408.TwoSided.Endpoint.Constant.Glue
public import Erdos408.TwoSided.Endpoint.Constant.Kernel

/-!
# Boxes of the constant part

The factorization step E6 of `blueprint/two_sided_correlation.md` §6.3 for the constant part
`𝒰_con(w) = ψ₁(w/Y) w^{iσ} κ ∑_{p ∈ Ps, p ∣ w} H(w/p)`, with an elementary separation in place
of the Mellin cutoff: split `p` and `n = w/p` along the geometric grid
`⌊e^{iδ}⌋`, `i < I`, and in the box `(j, i)` replace `ψ₁(pn/Y)` by its value at the corner
`r = e^{(j + i)δ}`, at a cost `|ψ₁(pn/Y) - ψ₁(r/Y)| ≤ 12 δ M₁(1)`. In the box the corner term
factors over the classes `n ≡ β (mod k)` as `W ∑_β A_β(t) B_β(t)`, with the small-prime
polynomial `A_β(t) = e^{-jδ} ∑_{p} e(hpβ/k) p^{iσ} p^{it}` and the residual
`B_β(t) = e^{-iδ} ∑_{n ≡ β} H(n) n^{iσ} n^{it}`, split by a divisor model as `B⁰ + B¹`.
-/

@[expose] public section

namespace Erdos408.TwoSided.ConstHigh

open Finset

section
variable (δ : ℝ) (i : ℕ)

/-- The geometric grid `⌊e^{iδ}⌋`. -/
noncomputable def grid  :=
  ⌊Real.exp (i * δ)⌋₊

/-- The grid interval `(⌊e^{iδ}⌋, ⌊e^{(i + 1)δ}⌋]`. -/
noncomputable def gridPiece  :=
  Ioc (grid δ i) (grid δ (i + 1))

end

/-- The additive twist `e(hm/k)`. -/
noncomputable def twist (h : ℤ) (k m : ℕ)  :=
  Complex.exp (2 * Real.pi * Complex.I * (h * m / k : ℝ))

section

variable (Y σ δ : ℝ) (h : ℤ) (k : ℕ) (Ps : Finset ℕ) (κ : ℂ) (H : ℕ → ℂ) (ψ : ℝ → ℂ)

/-- The primes of `Ps` in the grid interval `j`. -/
noncomputable def boxPrimes (j)  :=
  (gridPiece δ j).filter (· ∈ Ps)

section
variable (j i : ℕ)

section
variable (t : ℝ)

/-- The box `(j, i)` of the constant part:
`T_{ji}(t) = κ Y⁻¹ ∑_{p, n} ψ(pn/Y) e(hpn/k) (pn)^{iσ} H(n) (pn)^{it}`. -/
noncomputable def boxSum  :=
  κ * (Y : ℂ)⁻¹ * ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i,
    ψ ((p * n : ℕ) / Y) * twist h k (p * n) * (p * n : ℕ) ^ (σ * Complex.I) *
      H n * (p * n : ℕ) ^ (t * Complex.I)

/-- The corner error of the box: `ψ(pn/Y)` replaced by `ψ(pn/Y) - ψ(r/Y)`, `r = e^{(j + i)δ}`. -/
noncomputable def boxErr  :=
  κ * (Y : ℂ)⁻¹ * ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i,
    (ψ ((p * n : ℕ) / Y) - ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y)) *
      twist h k (p * n) * (p * n : ℕ) ^ (σ * Complex.I) * H n *
      (p * n : ℕ) ^ (t * Complex.I)

end

/-- The corner weight `W = κ Y⁻¹ ψ(r/Y) r` of the box. -/
noncomputable def boxWeight  :=
  κ * (Y : ℂ)⁻¹ * ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y) *
    (Real.exp (j * δ) * Real.exp (i * δ) : ℝ)

end

/-- The small-prime polynomial `A_β(t) = e^{-jδ} ∑_{p} e(hpβ/k) p^{iσ} p^{it}` of the box. -/
noncomputable def boxSmall (j β) (t : ℝ)  :=
  ∑ p ∈ boxPrimes δ Ps j,
    (Real.exp (j * δ))⁻¹ * twist h k (p * β) * p ^ (σ * Complex.I) *
      p ^ (t * Complex.I)

/-- The residual `e^{-iδ} ∑_{n ≡ β} G(n) n^{iσ} n^{it}` of the box, for `G = H` and for the
model part and the model error. -/
noncomputable def boxResidual (G : ℕ → ℂ) (i β) (t : ℝ)  :=
  ∑ n ∈ (gridPiece δ i).filter (· ≡ β [MOD k]),
    (Real.exp (i * δ))⁻¹ * G n * n ^ (σ * Complex.I) *
      n ^ (t * Complex.I)

end

/-! ### The grid -/

/-- The grid starts at `⌊e⁰⌋ = 1`. -/
theorem grid_zero (δ) : grid δ 0 = 1 := by
  simp [grid]

section
variable {δ : ℝ}

section
variable (hδ : 0 ≤ δ)
include hδ

/-- The grid is monotone for `δ ≥ 0`. -/
theorem grid_mono : Monotone (grid δ) := fun i j hij =>
  Nat.floor_mono (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hδ))

/-- Every grid point is at least `1`. -/
theorem one_le_grid (i) : 1 ≤ grid δ i := by
  rw [← grid_zero δ]
  exact grid_mono hδ (Nat.zero_le i)

end

section
variable {i m : ℕ} (hm : m ∈ gridPiece δ i)
include i hm

/-- A point `m` of the grid interval `i` has `e^{iδ} < m ≤ e^{(i + 1)δ}`. -/
theorem mem_gridPiece :
    Real.exp (i * δ) < m ∧ m ≤ Real.exp ((i + 1 : ℕ) * δ) := by
  rw [gridPiece, mem_Ioc, grid, grid] at hm
  exact ⟨(Nat.floor_lt (Real.exp_pos _).le).1 hm.1,
    (Nat.le_floor_iff (Real.exp_pos _).le).1 hm.2⟩

/-- The points of a grid interval are positive. -/
theorem gridPiece_pos : m ≠ 0 := by
  have := (mem_gridPiece hm).1
  intro h0
  rw [h0, Nat.cast_zero] at this
  linarith [Real.exp_pos (i * δ)]

end

end

/-- The grid interval `i` lies in `[1, ⌊e^{(i+1)δ}⌋]`. -/
theorem gridPiece_subset_Icc (δ) (i) : gridPiece δ i ⊆ Icc 1 (grid δ (i + 1)) := by
  intro m hm
  rw [gridPiece, mem_Ioc] at hm
  grind

/-- `e^δ - 1 ≤ 2δ` for `0 ≤ δ ≤ 1`. -/
theorem exp_sub_one_le_two_mul {δ } (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) :
    Real.exp δ - 1 ≤ 2 * δ := by
  have := Real.abs_exp_sub_one_le (x := δ) (by grind)
  grind

section
variable (δ : ℝ) (i : ℕ)

/-- `e^{(i+1)δ} = e^δ e^{iδ}`. -/
theorem exp_succ_mul :
    Real.exp ((i + 1 : ℕ) * δ) = Real.exp δ * Real.exp (i * δ) := by
  rw [← Real.exp_add]
  push_cast
  ring_nf

/-- `⌊e^{iδ}⌋ ≤ e^{iδ}`. -/
theorem grid_le : grid δ i ≤ Real.exp (i * δ) :=
  Nat.floor_le (Real.exp_pos _).le

end

section
variable {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
include hδ0 hδ

/-- `⌊e^{(i+1)δ}⌋ ≤ 2e^{iδ}` for `0 ≤ δ ≤ 1/2`. -/
theorem grid_succ_le (i) :
    grid δ (i + 1) ≤ 2 * Real.exp (i * δ) := by
  refine (grid_le δ _).trans ?_
  rw [exp_succ_mul]
  have := exp_sub_one_le_two_mul hδ0 (by linarith)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The grid interval `i` has at most `3δ e^{iδ}` points once `δ e^{iδ} ≥ 1`. -/
theorem card_gridPiece_le {i : ℕ}
    (h1 : 1 ≤ δ * Real.exp (i * δ)) : ((gridPiece δ i).card : ℝ) ≤ 3 * δ * Real.exp (i * δ) := by
  rw [gridPiece, Nat.card_Ioc, Nat.cast_sub (grid_mono hδ0 (Nat.le_succ i))]
  have hlo : Real.exp (i * δ) < grid δ i + 1 := Nat.lt_floor_add_one _
  have hhi := grid_le δ (i + 1)
  rw [exp_succ_mul] at hhi
  have := exp_sub_one_le_two_mul hδ0 (by linarith)
  have h2 : (Real.exp δ - 1) * Real.exp (i * δ) ≤ 2 * δ * Real.exp (i * δ) :=
    by gcongr
  nlinarith

end

section

variable {Y σ δ : ℝ} {h : ℤ} {k : ℕ} {Ps : Finset ℕ} {κ : ℂ} {H : ℕ → ℂ} {ψ : ℝ → ℂ}

/-! ### The decomposition into boxes -/

/-- The constant part is the sum of its boxes: for `ψ` supported in `[1, 2]`, primes
`p ∈ Ps` with `2p ≤ Y` and a grid reaching `2Y`,
`Y⁻¹ ∑_{w ∈ [Y, 2Y]} 𝒰_con(w) e(hw/k) w^{it} = ∑_{j, i < I} T_{ji}(t)`. -/
theorem twistedPoly_eq_sum_boxSum (hδ : 0 ≤ δ) (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2)
    (hPs : ∀ p ∈ Ps, 2 ≤ p ∧ 2 * p ≤ Y) {I } (hI : 2 * Y ≤ grid δ I) (t) :
    twistedPoly Y (fun w => ψ (w / Y) * w ^ (σ * Complex.I) * κ *
        ∑ p ∈ Ps.filter (· ∣ w), H (w / p)) h k t =
      ∑ j ∈ range I, ∑ i ∈ range I, boxSum Y σ δ h k Ps κ H ψ j i t := by
  set F : ℕ → ℕ → ℂ := fun p n =>
    ψ (((p * n : ℕ) : ℝ) / Y) * twist h k (p * n) * (p * n : ℕ) ^ (σ * Complex.I) *
      H n * (p * n : ℕ) ^ (t * Complex.I) with hF
  set F' : ℕ → ℕ → ℂ := fun w p =>
    ψ _ * twist h k w * w ^ (σ * Complex.I) * H _ *
      w ^ (t * Complex.I) with hF'
  set G := grid δ I with hG
  have hgrid : ∀ g : ℕ → ℂ, ∑ m ∈ Ioc 1 G, g m = ∑ i ∈ range I, ∑ m ∈ gridPiece δ i, g m := by
    intro g
    rw [hG, ← grid_zero δ]
    exact sum_Ioc_eq_sum_range (grid δ) (grid_mono hδ) g I
  have hPsI : Ps ⊆ Ioc 1 G := by
    intro p hp
    obtain ⟨hp2, hpY⟩ := hPs p hp
    refine mem_Ioc.2 ⟨by omega, ?_⟩
    have : (p : ℝ) ≤ G := by linarith
    exact_mod_cast this
  -- the boxes add up to `κ Y⁻¹ ∑_{p ∈ Ps} ∑_{n ∈ (1, G]} F p n`
  have hR : ∑ j ∈ range I, ∑ i ∈ range I, boxSum Y σ δ h k Ps κ H ψ j i t =
      κ * (Y : ℂ)⁻¹ * ∑ p ∈ Ps, ∑ n ∈ Ioc 1 G, F p n := by
    simp only [boxSum, ← mul_sum]
    congr 1
    show ∑ j ∈ range I, ∑ i ∈ range I, ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i, F p n =
      ∑ p ∈ Ps, ∑ n ∈ Ioc 1 G, F p n
    have h1 : ∀ j, ∑ i ∈ range I, ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i, F p n =
        ∑ p ∈ gridPiece δ j, if p ∈ Ps then ∑ n ∈ Ioc 1 G, F p n else 0 := by
      intro j
      rw [sum_comm, boxPrimes, sum_filter]
      grind
    simp_rw [h1]
    rw [← hgrid fun p => if p ∈ Ps then ∑ n ∈ Ioc 1 G, F p n else 0, sum_ite_mem,
      inter_eq_right.2 hPsI]
  rw [hR, twistedPoly]
  -- the left side, as `κ Y⁻¹ ∑_{p ∈ Ps} ∑_{w ∈ [Y, 2Y], p ∣ w} F' w p`
  rw [show ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * κ * (∑ p ∈ Ps.filter (· ∣ w), H (w / p)) * Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) * w ^ (t * Complex.I) = κ * ∑ p ∈ Ps, ∑ w ∈ (Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (p ∣ ·), F' w p by
      rw [sum_congr rfl (show ∀ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * κ * (∑ p ∈ Ps.filter (· ∣ w), H (w / p)) * Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) * (w : ℂ) ^ (t * Complex.I) = ∑ p ∈ Ps.filter (· ∣ w), κ * F' w p by
          intro w _
          rw [mul_sum, sum_mul, sum_mul]
          refine sum_congr rfl fun p _ => ?_
          simp only [hF', twist]
          ring), mul_sum]
      simp_rw [mul_sum]
      refine sum_comm' fun w p => ?_
      grind, ← mul_assoc, mul_comm ((Y : ℂ)⁻¹) κ]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp2, hpY⟩ := hPs p hp
  have hp0 : 0 < p := by omega
  symm
  have hY0 : 0 < Y := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  refine sum_bij_ne_zero (fun n _ _ => p * n) ?_ ?_ ?_ ?_
  · intro n hn hF0
    obtain ⟨h1, h2⟩ := hψ _ (show ψ (((p * n : ℕ) : ℝ) / Y) ≠ 0 by grind)
    rw [le_div_iff₀ hY0, one_mul] at h1
    rw [div_le_iff₀ hY0] at h2
    exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.ceil_le.2 h1, Nat.le_floor (by linarith)⟩,
      dvd_mul_right p n⟩
  · intro n₁ _ _ n₂ _ _ h12
    exact Nat.eq_of_mul_eq_mul_left hp0 h12
  · intro w hw hF0
    obtain ⟨hwI, hpw⟩ := mem_filter.1 hw
    obtain ⟨hw1, hw2⟩ := mem_Icc.1 hwI
    have hFw : F p (w / p) = F' w p := by simp only [hF, hF', Nat.mul_div_cancel' hpw]
    refine ⟨w / p, mem_Ioc.2 ⟨?_, ?_⟩, by grind, Nat.mul_div_cancel' hpw⟩
    · have h2p : 2 * p ≤ w := by
        have : (2 * p : ℝ) ≤ w := by
          push_cast
          exact hpY.trans ((Nat.le_ceil Y).trans (by exact_mod_cast hw1))
        exact_mod_cast this
      have : 2 ≤ w / p := (Nat.le_div_iff_mul_le hp0).2 (by linarith)
      omega
    · exact (Nat.div_le_self w p).trans (by
          have : (w : ℝ) ≤ G :=
            (show (w : ℝ) ≤ ⌊2 * Y⌋₊ by exact_mod_cast hw2).trans
              ((Nat.floor_le (by linarith)).trans hI)
          exact_mod_cast this)
  · intro n _ _
    simp only [hF, hF', Nat.mul_div_cancel_left n hp0]

/-- The residual is linear in its coefficients. -/
theorem boxResidual_add (G₁ G₂) (i β) (t) :
    boxResidual σ δ k (fun n => G₁ n + G₂ n) i β t =
      boxResidual σ δ k G₁ i β t + boxResidual σ δ k G₂ i β t := by
  simp only [boxResidual, ← sum_add_distrib]
  grind

/-- One box splits into its corner term over the classes `n ≡ β (mod k)` and the corner
error: `T_{ji} = W ∑_{β < k} A_β B_β + E_{ji}`. -/
theorem boxSum_eq (hk : k ≠ 0) (j i) (t) :
    boxSum Y σ δ h k Ps κ H ψ j i t =
      boxWeight Y δ κ ψ j i * ∑ β ∈ range k,
          boxSmall σ δ h k Ps j β t * boxResidual σ δ k H i β t +
        boxErr Y σ δ h k Ps κ H ψ j i t := by
  set r := Real.exp (j * δ) * Real.exp (i * δ) with hr
  set X : ℕ → ℕ → ℂ := fun p β => twist h k (p * β) * p ^ (σ * Complex.I) *
    p ^ (t * Complex.I) with hX
  set Z : ℕ → ℂ := fun β => ∑ n ∈ (gridPiece δ i).filter (· ≡ β [MOD k]),
    H n * n ^ (σ * Complex.I) * n ^ (t * Complex.I) with hZ
  -- the corner term
  have hsmall : ∀ β, boxSmall σ δ h k Ps j β t =
      (Real.exp (j * δ))⁻¹ * ∑ p ∈ boxPrimes δ Ps j, X p β := by
    intro β
    simp only [boxSmall, hX, mul_sum]
    grind
  have hres : ∀ β, boxResidual σ δ k H i β t = (Real.exp (i * δ))⁻¹ * Z β := by
    intro β
    simp only [boxResidual, hZ, mul_sum]
    ring
  have hone : (r : ℂ) * ((Real.exp (j * δ))⁻¹ : ℝ) *
      ((Real.exp (i * δ))⁻¹ : ℝ) = 1 := by
    rw [hr]
    push_cast
    field_simp
  rw [← sub_eq_iff_eq_add, show boxSum Y σ δ h k Ps κ H ψ j i t - boxErr Y σ δ h k Ps κ H ψ j i t = κ * (Y : ℂ)⁻¹ * ψ (r / Y) * ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i, twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) * H n * ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) by
      simp only [boxSum, boxErr, ← mul_sub, ← sum_sub_distrib, mul_sum]
      grind, show ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i, twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) * H n * ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = ∑ β ∈ range k, (∑ p ∈ boxPrimes δ Ps j, X p β) * Z β by
      simp_rw [show ∀ p, ∑ n ∈ gridPiece δ i, twist h k (p * n) * (p * n : ℕ) ^ (σ * Complex.I) * H n * (p * n : ℕ) ^ (t * Complex.I) = ∑ β ∈ range k, X p β * Z β by
          intro p
          rw [← sum_fiberwise_of_maps_to (g := (· % k)) (t := range k)
            (fun n _ => mem_range.2 (Nat.mod_lt n (Nat.pos_of_ne_zero hk)))]
          refine sum_congr rfl fun β hβ => ?_
          rw [show (gridPiece δ i).filter (fun n => n % k = β) = (gridPiece δ i).filter (· ≡ β [MOD k]) by
              refine filter_congr fun n _ => ?_
              rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hβ)]]
          simp only [hZ, hX, mul_sum]
          refine sum_congr rfl fun n hn => ?_
          rw [show twist h k (p * n) = twist h k (p * β) from exp_twist_eq_of_modEq h hk ((show n ≡ β [MOD k] by grind).mul_left p), Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.natCast_mul_natCast_cpow]
          ring, sum_mul]
      exact sum_comm, boxWeight, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  grind

/-! ### Norms and continuity -/

/-- The twist has modulus one. -/
theorem norm_twist (h : ℤ) (k m) : ‖twist h k m‖ = 1 := by
  rw [twist, show 2 * Real.pi * Complex.I * (h * m / k : ℝ) =
    (2 * Real.pi * (h * m / k) : ℝ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `t ↦ m^{it}` is continuous for `m ≠ 0`. -/
theorem continuous_natCast_cpow {m : ℕ} (hm : m ≠ 0) :
    Continuous fun t : ℝ => (m : ℂ) ^ ((t : ℂ) * Complex.I) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hm))

/-- The small-prime polynomial of a box is continuous. -/
theorem continuous_boxSmall (j β) : Continuous (boxSmall σ δ h k Ps j β) :=
  continuous_finsetSum _ fun _ hp => continuous_const.mul
    (continuous_natCast_cpow (gridPiece_pos (mem_filter.1 hp).1))

/-- The residual of a box is continuous. -/
theorem continuous_boxResidual (G) (i β) :
    Continuous (boxResidual σ δ k G i β) :=
  continuous_finsetSum _ fun _ hn => continuous_const.mul
    (continuous_natCast_cpow (gridPiece_pos (mem_filter.1 hn).1))

/-- In the box `(j, i)`, `r < pn ≤ e^{2δ} r` for the corner `r = e^{jδ} e^{iδ}`. -/
theorem corner_lt_mul {p n j i } (hp : p ∈ gridPiece δ j) (hn : n ∈ gridPiece δ i) :
    Real.exp (j * δ) * Real.exp (i * δ) < (p * n : ℕ) ∧
      (p * n : ℕ) ≤ Real.exp (2 * δ) * (Real.exp (j * δ) * Real.exp (i * δ)) := by
  obtain ⟨hp1, hp2⟩ := mem_gridPiece hp
  obtain ⟨hn1, hn2⟩ := mem_gridPiece hn
  push_cast
  refine ⟨mul_lt_mul'' hp1 hn1 (Real.exp_pos _).le (Real.exp_pos _).le, ?_⟩
  calc _ ≤ _ :=
        mul_le_mul hp2 hn2 (by positivity) (by positivity)
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        push_cast
        ring_nf

/-- The boxes away from the corner range `Y/4 ≤ r ≤ 2Y`, or without primes, vanish. -/
theorem boxSum_eq_zero (hY : 0 < Y) (hδ : δ ≤ 1 / 2) (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2)
    {j i : ℕ} (hji : boxPrimes δ Ps j = ∅ ∨ Real.exp (j * δ) * Real.exp (i * δ) < Y / 4 ∨
      2 * Y < Real.exp (j * δ) * Real.exp (i * δ)) (t : ℝ) :
    boxSum Y σ δ h k Ps κ H ψ j i t = 0 := by
  rw [boxSum]
  rcases hji with h0 | hji
  · grind
  refine mul_eq_zero_of_right _ (sum_eq_zero fun p hp => sum_eq_zero fun n hn => ?_)
  obtain ⟨h1, h2⟩ := corner_lt_mul (mem_filter.1 hp).1 hn
  have he : Real.exp (2 * δ) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (2 * δ) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have hψ0 : ψ ((p * n : ℕ) / Y) = 0 := by
    by_contra h0
    obtain ⟨h3, h4⟩ := hψ _ h0
    rw [le_div_iff₀ hY, one_mul] at h3
    rw [div_le_iff₀ hY] at h4
    rcases hji with hji | hji
    · have : Real.exp (2 * δ) * (Real.exp (j * δ) * Real.exp (i * δ)) ≤
          3 * (Real.exp (j * δ) * Real.exp (i * δ)) :=
        by gcongr
      linarith
    · linarith
  grind

variable {a b : ℝ} (hab : a ≤ b)
include b hab

/-- **The corner error of a box (E6 separation).**
`∫_a^b |E_{ji}|² ≤ #𝒫_j² (b - a + 8N(1 + log N)) #(n-interval) (‖κ‖ Y⁻¹ 12δM₁(1) H_max)²`
with `N = ⌊e^{(i+1)δ}⌋`, by Cauchy–Schwarz over `p` and the mean value theorem in `n`. -/
theorem integral_boxErr_le (hY : 0 < Y) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) {M : ℝ}
    (hM : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M) {Kc Hc : ℝ} (hκ : ‖κ‖ ≤ Kc) (hH : ∀ n, ‖H n‖ ≤ Hc)
    (j i : ℕ) :
    ∫ t in a..b, ‖boxErr Y σ δ h k Ps κ H ψ j i t‖ ^ 2 ≤
      ((boxPrimes δ Ps j).card : ℝ) ^ 2 * ((b - a + 8 * grid δ (i + 1) *
        (1 + Real.log (grid δ (i + 1)))) * ((gridPiece δ i).card *
          (Kc * Y⁻¹ * (12 * δ * M) * Hc) ^ 2)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hKc : 0 ≤ Kc := (norm_nonneg _).trans hκ
  have hHc : 0 ≤ Hc := (norm_nonneg _).trans (hH 0)
  set s := boxPrimes δ Ps j with hs
  set N := grid δ (i + 1) with hN
  set c : ℕ → ℕ → ℂ := fun p n => κ * (Y : ℂ)⁻¹ *
    (ψ ((p * n : ℕ) / Y) - ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y)) *
      twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) * H n with hc
  set c₀ := Kc * Y⁻¹ * (12 * δ * M) * Hc with hc₀
  have hN0 : 0 ≤ b - a + 8 * N * (1 + Real.log N) := by
    positivity
  simp_rw [show ∀ t, boxErr Y σ δ h k Ps κ H ψ j i t = ∑ p ∈ s, (p : ℂ) ^ ((t : ℂ) * Complex.I) * ∑ n ∈ gridPiece δ i, c p n * n ^ (t * Complex.I) by
      intro t
      simp only [boxErr, hs, mul_sum]
      refine sum_congr rfl fun p _ => sum_congr rfl fun n _ => ?_
      have hcp : ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) =
          (p : ℂ) ^ ((t : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
        rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      grind]
  have hcont : ∀ p ∈ s, Continuous fun t : ℝ => (p : ℂ) ^ ((t : ℂ) * Complex.I) *
      ∑ n ∈ gridPiece δ i, c p n * (n : ℂ) ^ ((t : ℂ) * Complex.I) := fun p hp =>
    (continuous_natCast_cpow (gridPiece_pos (mem_filter.1 hp).1)).mul
      (continuous_sum_cpow (fun n hn => gridPiece_pos hn) _)
  have hCS := integral_norm_sum_sq_le s (fun _ => 1) (fun _ _ => norm_one.le) _ hcont hab
  simp only [one_mul] at hCS
  refine hCS.trans ?_
  have hper : ∀ p ∈ s, ∫ t in a..b, ‖p ^ (t * Complex.I) *
      ∑ n ∈ gridPiece δ i, c p n * n ^ (t * Complex.I)‖ ^ 2 ≤
      (b - a + 8 * N * (1 + Real.log N)) * ((gridPiece δ i).card * c₀ ^ 2) := by
    intro p hp
    refine le_trans (intervalIntegral.integral_mono_on hab ((hcont p hp).norm.pow 2
      |>.intervalIntegrable a b) ((continuous_sum_cpow (fun n hn => gridPiece_pos hn) _).norm.pow
        2 |>.intervalIntegrable a b) fun t _ => ?_) ((integral_norm_sum_cpow_sq_le N (gridPiece δ i) (gridPiece_subset_Icc δ i) (c p) a b).trans ?_)
    · simp only [Pi.pow_apply]
      rw [norm_mul, mul_pow]
      have := IntegerKernel.norm_natCast_cpow_I_mul_le t p
      have h1 : ‖(p : ℂ) ^ (t * Complex.I)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg ((p : ℂ) ^ (t * Complex.I))]
      nlinarith
    · gcongr
      calc _ ≤ _ :=
            sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) ((show ∀ p ∈ s, ∀ n ∈ gridPiece δ i, ‖c p n‖ ≤ c₀ by
                intro p hp n hn
                have hD := show ‖ψ (((p * n : ℕ) : ℝ) / Y) - ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y)‖ ≤ 12 * δ * M by
                    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
                    set r := Real.exp (j * δ) * Real.exp (i * δ) with hr
                    obtain ⟨h1, h2⟩ := corner_lt_mul ((mem_filter.1 hp).1) hn
                    rw [← hr] at h1 h2
                    by_cases hz : ψ ((p * n : ℕ) / Y) = 0 ∧ ψ (r / Y) = 0
                    · rw [hz.1, hz.2, sub_zero, norm_zero]
                      positivity
                    have hr2 : r ≤ 2 * Y := by
                      rcases not_and_or.1 hz with h0 | h0
                      · have := (hψ _ h0).2
                        rw [div_le_iff₀ hY] at this
                        linarith
                      · have := (hψ _ h0).2
                        rwa [div_le_iff₀ hY] at this
                    have hexp : Real.exp (2 * δ) - 1 ≤ 4 * δ := by
                      have := Real.abs_exp_sub_one_le (x := 2 * δ) (by grind)
                      grind
                    refine (show ‖ψ (↑(p * n) / Y) - ψ (r / Y)‖ ≤ M * |(↑(p * n) / Y) - (r / Y)| by
                        have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun w _ => (hψd.differentiable (by simp)) w)
                          (fun w _ => by rw [← iteratedDeriv_one]; exact hM w) (Set.mem_univ (r / Y)) (Set.mem_univ (↑(p * n) / Y))
                        omega).trans ?_
                    rw [← sub_div, abs_div, abs_of_pos hY, abs_of_pos (by linarith)]
                    calc _ ≤ M * ((Real.exp (2 * δ) - 1) * r / Y) := by
                          gcongr
                          linarith
                      _ ≤ M * (4 * δ * (2 * Y) / Y) := by
                          gcongr
                      _ = 8 * δ * M := by field_simp; ring
                      _ ≤ 12 * δ * M := by nlinarith
                simp only [hc, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le, norm_twist,
                  mul_one]
                have hcp : ‖((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I)‖ ≤ 1 :=
                  IntegerKernel.norm_natCast_cpow_I_mul_le σ (p * n)
                calc _
                    ≤ Kc * Y⁻¹ * (12 * δ * M) * 1 * Hc := by
                      gcongr
                      grind
                  _ = c₀ := by ring) p hp n hn) 2
        _ = _ := by simp
  calc s.card * ∑ p ∈ s, ∫ t in a..b, ‖(p : ℂ) ^ ((t : ℂ) * Complex.I) *
        ∑ n ∈ gridPiece δ i, c p n * n ^ ((t : ℂ) * Complex.I)‖ ^ 2
      ≤ s.card * ∑ p ∈ s, (b - a + 8 * N * (1 + Real.log N)) *
          ((gridPiece δ i).card * c₀ ^ 2) := by
        gcongr with p hp
        grind
    _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-- **The corner term of a box.** `∫_a^b |W ∑_{β < k} A_β B_β|² ≤ |W|² k ∑_β ∫_a^b |A_β B_β|²`. -/
theorem integral_corner_le (W) (A B : ℕ → ℝ → ℂ)
    (hA : ∀ β, Continuous (A β)) (hB : ∀ β, Continuous (B β)) :
    ∫ t in a..b, ‖W * ∑ β ∈ range k, A β t * B β t‖ ^ 2 ≤
      ‖W‖ ^ 2 * (k * ∑ β ∈ range k, ∫ t in a..b, ‖A β t * B β t‖ ^ 2) := by
  simp_rw [show ∀ t, ‖W * ∑ β ∈ range k, A β t * B β t‖ ^ 2 = ‖W‖ ^ 2 * ‖∑ β ∈ range k, A β t * B β t‖ ^ 2 from fun t => by rw [norm_mul, mul_pow]]
  rw [intervalIntegral.integral_const_mul]
  gcongr
  have := integral_norm_sum_sq_le (range k) (fun _ => 1) (fun _ _ => norm_one.le)
    (fun β t => A β t * B β t) (fun β _ => (hA β).mul (hB β)) hab
  grind
