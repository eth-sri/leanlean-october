module

public import Erdos408.OneSided.Pairing.Endpoint
public import Erdos408.OneSided.Pairing.Geometry
public import Erdos408.OneSided.Major.Assembly

/-!
# From the moment to the pairing

PD §3.3 (`blueprint/one_sided_type_ii.md` §5.1). A bound on the determinant moment
`∑_P ⟨u_P, (𝒜𝒜^*)^R u_P⟩ ≤ UV L^{-EN}` gives `|⟨f, 𝒜 f⟩| ≪ UV L^{4C - E}`.

* Partition the positions into intervals of slope `P₂/P₁` of length `H/U²`, `H = d₀ Y`. A
  nonzero edge has `|det(P, Q)| ≪ H`, so only a bounded number of neighbouring intervals
  interact. Each interval holds `O(H)` primitive positions (pivot argument).
* Compression: the Gram matrix `⟨u_P, B^R u_Q⟩`, `B = 𝒜𝒜^*`, is positive semidefinite, so
  `⟨f_j, B^R f_j⟩ ≤ (trace) ∑_P |f(P)|² ≪ H sup|f|² d_j`.
* Spectral Hölder: `‖𝒜^* f‖² = ⟨f, B f⟩ ≤ ‖f‖^{2 - 2/R} ⟨f, B^R f⟩^{1/R}`.
* Hölder in the intervals with exponents `(2, 2R/(R-1), 2R)`, and `H^{1/(2R)} = O(1)` since
  `log H = O(L^{0.21})` and `R ≍ L^{1/2}`.
* The endpoint bounds `‖f‖² ≪ UV L^{4C}`, `sup|f| ≤ L^{2C}` (PD (3.18)).
-/

@[expose] public section

namespace Erdos408.OneSided

section
open Filter Finset
open scoped Matrix
variable {K : ℕ}

section
variable {C CX alo ahi g x : ℝ} {d : Data K} {Y d₀ : ℝ}

/-- The bounds of a position: `U ≤ P₁ ≤ 16U` and `P` is primitive. -/
theorem mem_positions_bounds (hU : 0 ≤ d₀ * Y * d.Hm) {P : ℕ × ℕ}
    (hP : P ∈ positions d Y d₀) :
    d₀ * Y * d.Hm ≤ P.1 ∧ (P.1 : ℝ) ≤ 16 * (d₀ * Y * d.Hm) ∧ Nat.Coprime P.1 P.2 := by
  unfold positions at hP
  rw [mem_filter, mem_product, mem_Icc] at hP
  exact ⟨Nat.ceil_le.1 hP.1.1.1, Nat.le_floor_iff (by positivity) |>.1 hP.1.1.2, hP.2⟩

/-- The labels of a state have product at most `exp(4K L^{1/2})`: there are `K (J + 1)`
labels, each at most `exp(2 L^{a_hi})`, and `(J + 1) L^{a_hi} ≤ 2 L^{0.01 + a_hi}`. -/
theorem listProd_le_exp
    (hd : Admissible C CX alo ahi g x d) (hahi : ahi < 1 / 5) (hL : 1 ≤ Real.log x)
    (t : State x d Y d₀) :
    (listProd t.1.2 : ℝ) ≤ Real.exp (4 * K * Real.log x ^ᵣ (1 / 2)) := by
  obtain ⟨-, hband, -, -⟩ := state_props t
  set L := Real.log x
  set J := padCount x
  -- each label is at most `exp(2 L^{a_hi})`
  have hlabel : ∀ i h, (t.1.2 i h : ℝ) ≤ Real.exp (2 * L ^ ahi) := by
    intro i h
    have h₁ := Real.rpow_le_rpow_of_exponent_le hL (hd.window i).2
    exact le_exp_of_mem_band (hband i h) |>.trans <| Real.exp_le_exp.2 <| by linarith
  -- `(J + 1) L^{a_hi} ≤ 2 L^{1/2}`
  have hJ : (J : ℝ) + 1 ≤ 2 * L ^ᵣ (1 / 100) := by
    have h₁ : (J : ℝ) ≤ L ^ᵣ (1 / 100) := Nat.floor_le <| by positivity
    have h₂ : 1 ≤ L ^ᵣ (1 / 100) := Real.one_le_rpow hL <| by norm_num
    linarith
  have hexp : L ^ᵣ (1 / 100) * L ^ ahi ≤ L ^ᵣ (1 / 2) := by
    rw [← Real.rpow_add <| by linarith]
    exact Real.rpow_le_rpow_of_exponent_le hL <| by linarith
  have hLa : 0 ≤ L ^ ahi := by positivity
  have hJa : ((J : ℝ) + 1) * L ^ ahi ≤ 2 * L ^ᵣ (1 / 2) := by nlinarith
  unfold listProd
  push_cast
  calc _ ≤ Real.exp (K * ((J + 1 : ℕ) * (2 * L ^ ahi))) :=
      le_of_le_of_eq (prod_le_prod₀ (fun i _ => prod_nonneg fun h _ => Nat.cast_nonneg _) fun i _ =>
          prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => hlabel i h) <| by
        rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
          ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith

end

/-- PD (3.20): a moment bound with precision `E` bounds the pairing by `UV L^{4C - E}`. -/
theorem eventually_pairing_of_moment {q C CX alo ahi g : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hahi : ahi < 1 / 5) (hg : 0 < g) (A₀ E : ℝ) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ‖detMoment q A₀ x d (2 ^ j) <| 2 ^ k‖ ≤
          2 ^ k * 2 ^ j * d.X * Real.log x ^ (-(E * (2 * momentPower x : ℕ))) →
        ‖pairing q A₀ x d (2 ^ j) <| 2 ^ k‖ ≤
          C₀ * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (4 * C - E) := by
  refine ⟨21 * 64 * 8721 * Real.exp (4 * K), ?_⟩
  filter_upwards [eventually_band_disjoint hg, eventually_not_dvd_of_isRough hahi,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x hE1 hE2 hL hx1 d hd j k hmom
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  -- band facts and the scales
  have hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hE1 _ _ <| hd.gap i j h
    · exact (hE1 _ _ (hd.gap j i h)).symm
  have hrough : ∀ i, ∀ p ∈ band x <| d.a i, ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ p ∣ m :=
    fun i => hE2 (d.a i) (hd.window i).2
  have hγ : 0 < d.γ := (Real.rpow_pos_of_pos hL0 _).trans_le hd.γ_ge
  have hHm : 1 ≤ d.Hm := (Real.one_le_rpow hx1 hγ.le).trans hd.Hm_ge
  have hHn : 1 ≤ d.Hn := (Real.one_le_rpow hx1 hγ.le).trans hd.Hn_ge
  set Y : ℝ := 2 ^ j with hY
  set d₀ : ℝ := 2 ^ k with hd₀
  have hY0 : 0 < Y := by positivity
  have hd₀0 : 0 < d₀ := by positivity
  set H := d₀ * Y with hH
  have hH1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    <| one_le_pow₀ one_le_two
  set U := d₀ * Y * d.Hm with hU
  have hU0 : 0 < U := by positivity
  set Z : ℝ := 2 ^ k * 2 ^ j * d.X with hZ
  have hZU : Z = d₀ * Y * d.Hm * d.Hn := by
    rw [hZ, Data.X]
    ring
  have hZ0 : 0 < Z := by
    rw [hZU]
    positivity
  set C₀ := 21 * 64 * 8721 * Real.exp (4 * K) with hC₀
  -- `R = M - 1` and `L^{1/2} ≤ 2M`
  obtain ⟨R, hR⟩ : ∃ R, momentPower x = R + 1 := by
    have : 0 < momentPower x := Nat.ceil_pos.2 <| by positivity
    exact ⟨momentPower x - 1, by omega⟩
  have hLR : L ^ᵣ (1 / 2) ≤ 2 * (R + 1) := by
    have h₁ : L ^ᵣ (1 / 2) / 2 ≤ (momentPower x : ℝ) := Nat.le_ceil _
    rw [hR] at h₁
    push_cast at h₁
    linarith
  -- the pairing vanishes unless `𝒯 ≠ 0`
  by_cases hT : ∃ t t' : State x d Y d₀, rowOp q A₀ x d Y d₀ t t' ≠ 0
  swap
  · have hA : edgeOp q A₀ x d Y d₀ = 0 := by
      ext s s'
      by_contra h
      obtain ⟨t, t', -, -, h'⟩ := exists_rowOp_ne_zero h
      exact hT ⟨t, t', h'⟩
    rw [pairing, hA, Matrix.zero_mulVec]
    simp only [stateInner, Pi.zero_apply, mul_zero, sum_const_zero, norm_zero]
    positivity
  obtain ⟨t, t', ht⟩ := hT
  -- `H ≤ exp(8 K M)`
  have hHexp : H ≤ Real.exp (8 * K * (R + 1)) := by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H ≤ listProd t.1.2 := le_listProd_of_rowOp_ne_zero hY0 ht
      _ ≤ Real.exp (4 * K * L ^ᵣ (1 / 2)) := listProd_le_exp hd hahi hL t
      _ ≤ _ := Real.exp_le_exp.2 <| by nlinarith
  -- the hypotheses of the cell bound
  set N := ⌊17 * (512 * H + 1)⌋₊ with hN
  set σ := L ^ (4 * C) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hpos : ∀ s : State x d Y d₀, U ≤ s.1.1.1 := fun s =>
    (mem_positions_bounds hU0.le (state_props s).1).1
  have hA : ∀ s s', edgeOp q A₀ x d Y d₀ s s' ≠ 0 →
      |slopeCell (U ^ 2 / H) s.1.1 - slopeCell (U ^ 2 / H) s'.1.1| ≤ ((10 : ℕ) : ℤ) := by
    intro s s' h
    obtain ⟨u, u', hu, hu', h'⟩ := exists_rowOp_ne_zero h
    have hdet := abs_det_lt_of_rowOp_ne_zero hY0 h'
    rw [hu, hu'] at hdet
    exact_mod_cast abs_slopeCell_sub_le hU0 (by positivity) (hpos s) (hpos s') hdet.le
  have hcellN : ∀ c, ((univ.image fun s : State x d Y d₀ => s.1.1).filter
      fun P => slopeCell (U ^ 2 / H) P = c).card ≤ N := by
    intro c
    refine (card_le_card (filter_subset_filter _ fun P hP => ?_)).trans
      <| Nat.le_floor <| card_slopeCell_le hU0 (by positivity) (positions d Y d₀)
        (fun P hP => mem_positions_bounds hU0.le hP) c
    obtain ⟨s, -, rfl⟩ := mem_image.1 hP
    exact (state_props s).1
  have hcells := norm_pow_le_of_cells (edgeOp q A₀ x d Y d₀) (fun s => s.1.1)
    (slopeCell <| U ^ 2 / H) (endVec x d Y d₀) hσ0 R hA
    (fun s s' h => endVec_eq_of_pos_eq hd hdisj hrough (by linarith) h) hcellN
    fun s => norm_endVec_sq_le hd hL0 s
  -- the pairing and the moment through the unnormalized forms
  set m := stateMass x d with hm
  have hm0 : 0 ≤ m := stateMass_nonneg x d
  set P := ‖star (endVec x d Y d₀) ⬝ᵥ (edgeOp q A₀ x d Y d₀ *ᵥ endVec x d Y d₀)‖ with hP
  set S := sqNorm <| endVec x d Y d₀ with hS
  set ρ := ∑ s : State x d Y d₀, ∑ s' : State x d Y d₀, if s.1.1 = s'.1.1 then
    ((edgeOp q A₀ x d Y d₀ * (edgeOp q A₀ x d Y d₀)ᴴ) ^ (R + 1)) s s' else 0 with hρ
  have hpair : ‖pairing q A₀ x d Y d₀‖ = m * P := by
    rw [hP, ← Real.norm_of_nonneg hm0, ← Complex.norm_real, ← norm_mul]
    rfl
  have hmoment : ‖detMoment q A₀ x d Y d₀‖ = m * ‖ρ‖ := by
    have h₁ : detMoment q A₀ x d Y d₀ = (m : ℂ) * ρ := by
      unfold detMoment
      rw [hR]
    rw [h₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0]
  set n := 2 * (R + 1) with hn
  have hn0 : n ≠ 0 := by omega
  have hmom' : m * ‖ρ‖ ≤ Z * L ^ (-(E * (n : ℝ))) := by
    rw [← hmoment]
    rw [hR] at hmom
    exact hmom
  have hS' : m * S ≤ 64 * σ * Z := by
    rw [hZU]
    exact stateMass_mul_sqNorm_endVec_le hd hdisj hHm hHn (by positivity) hσ0
      fun s => norm_endVec_sq_le hd hL0 s
  have hNH : (N : ℝ) ≤ 8721 * Real.exp (8 * K * (R + 1)) := by
    have h₁ : (N : ℝ) ≤ 17 * (512 * H + 1) := Nat.floor_le <| by positivity
    linarith
  -- `σ^{2M} L^{-2ME} = (L^{4C - E})^{2M}`
  have hrpow : σ ^ n * L ^ (-(E * (n : ℝ))) = (L ^ (4 * C - E)) ^ n := by
    rw [hσ, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_mul_natCast hL0.le,
      ← Real.rpow_add hL0]
    congr 1
    ring
  -- `21^M 64^{2M - 1} N ≤ C₀^{2M}`, using `N ≪ H ≤ exp(8 K M)`
  have hnum : (21 : ℝ) ^ (R + 1) * 64 ^ (2 * R + 1) * N ≤ C₀ ^ n := by
    have h₁ : (21 : ℝ) ^ (R + 1) ≤ 21 ^ n := pow_le_pow_right₀ (by norm_num) <| by omega
    have h₂ : (64 : ℝ) ^ (2 * R + 1) ≤ 64 ^ n := pow_le_pow_right₀ (by norm_num) <| by omega
    have h₃ : (N : ℝ) ≤ 8721 ^ n * Real.exp (4 * K) ^ n := by
      have h₄ : (8721 : ℝ) ≤ 8721 ^ n := le_self_pow₀ (by norm_num) hn0
      have h₅ : Real.exp (8 * K * (R + 1)) = Real.exp (4 * K) ^ n := by
        rw [← Real.exp_nat_mul, hn]
        push_cast
        ring_nf
      rw [← h₅]
      exact hNH.trans <| mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
    rw [hC₀, mul_pow, mul_pow, mul_pow]
    calc (21 : ℝ) ^ (R + 1) * 64 ^ (2 * R + 1) * N
        ≤ 21 ^ n * 64 ^ n * (8721 ^ n * Real.exp (4 * K) ^ n) :=
          mul_le_mul (mul_le_mul h₁ h₂ (by positivity) <| by positivity) h₃ (Nat.cast_nonneg _)
            <| by positivity
      _ = _ := by ring
  have hP0 : 0 ≤ P := norm_nonneg _
  have hS0 : 0 ≤ S := sqNorm_nonneg _
  have hρ0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have hNσ : 0 ≤ (N : ℝ) * σ := mul_nonneg (Nat.cast_nonneg _) hσ0
  have hσZ : 0 ≤ 64 * σ * Z := mul_nonneg (mul_nonneg (by norm_num) hσ0) hZ0.le
  rw [hpair]
  refine le_of_pow_le_pow_left₀ hn0
    (mul_nonneg (mul_nonneg (by positivity) hZ0.le) <| by positivity) ?_
  calc (m * P) ^ n = m ^ n * P ^ n := mul_pow _ _ _
    _ ≤ m ^ n * ((2 * ((10 : ℕ) : ℝ) + 1) ^ (R + 1) * S ^ (2 * R + 1) * (N * σ) * ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hcells <| pow_nonneg hm0 _
    _ = 21 ^ (R + 1) * (m * S) ^ (2 * R + 1) * (N * σ) * (m * ‖ρ‖) := by
        rw [hn]
        push_cast
        ring
    _ ≤ 21 ^ (R + 1) * (64 * σ * Z) ^ (2 * R + 1) * (N * σ) * (Z * L ^ (-(E * (n : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hm0 hS0) hS' _) <| by positivity) hNσ) hmom'
          (mul_nonneg hm0 hρ0) <| mul_nonneg (mul_nonneg (by positivity) <| pow_nonneg hσZ _) hNσ
    _ = (21 ^ (R + 1) * 64 ^ (2 * R + 1) * N) * (σ ^ n * L ^ (-(E * (n : ℝ)))) * Z ^ n := by
        rw [hn]
        ring
    _ ≤ C₀ ^ n * (σ ^ n * L ^ (-(E * (n : ℝ)))) * Z ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum
          <| mul_nonneg (pow_nonneg hσ0 _) <| by positivity) <| pow_nonneg hZ0.le _
    _ = (C₀ * Z * L ^ (4 * C - E)) ^ n := by
        rw [hrpow]
        ring

end

/-!
# The major term

Interface 3 of `blueprint/one_sided_type_ii.md` (§6, PD §5). On each major arc
`h/k + λ/Y`, expand `e(h(bmn - ars - b + a)/k)` into products of characters modulo `k`,
and separate `w = bmn / (YX)` from `w' = ars / (YX)` by Mellin inversion of
`ψ(X(w - w')) e(λ X (w - w'))`. The major sum is then controlled by the energy
`∫ |B_λ M_α N_β|²` over `|t| ≤ 2 X L^B`. Peel one prime from the label product. Where its
polynomial is small, the mean value of `M_α N_β` suffices. Where it is large, the
frequencies are sparse, P4 makes `M_α` small, and the kernel premise (G) bounds the
energy of `N_β` on the sparse set (PD Lemma 5.3).

The Lean route is §6.4. `majorSquare_eq_sum_arcs` (`Major/Arcs.lean`) writes the major sum
arc by arc. `norm_arcTerm_le` (`Major/Assembly.lean`) bounds one arc term by the energy
(`eventually_energy_le`) and the mean values, through the three regions of
`Major/Regions.lean`. `arcBound_le` below does the parameter bookkeeping.
-/

/-! ### Thresholds and bookkeeping -/

open Filter Finset Real
variable {K : ℕ}

/-- `L^A < W = exp(L^{0.24})` eventually, for any fixed `A`. -/
private theorem eventually_rpow_lt_roughLevel (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A < roughLevel x := by
  have hexp := tendsto_exp_div_rpow_atTop (A / 0.24) |>.comp
    <| tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.24) |>.comp Real.tendsto_log_atTop
  filter_upwards [hexp.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL
  have hx' : 1 < Real.exp (Real.log x ^ᵣ 0.24) / (Real.log x ^ᵣ 0.24) ^ (A / 0.24) :=
    hx
  -- `(L^{0.24})^{A/0.24} = L^A`
  rw [← Real.rpow_mul <| by linarith, mul_div_cancel₀ _ <| by norm_num,
    one_lt_div <| by positivity] at hx'
  exact hx'

/-- There are at most `L^{2A₀}` arcs: at most `k` for each `k ≤ L^{A₀}`. -/
private theorem card_arcSet_le (A₀ x : ℝ) (hL : 0 < Real.log x) :
    (#(arcSet A₀ x) : ℝ) ≤ Real.log x ^ (2 * A₀) := by
  set N := ⌊Real.log x ^ A₀⌋₊
  have hcard : #(arcSet A₀ x) ≤ N * N := by
    rw [arcSet, card_sigma]
    exact le_of_le_of_eq (sum_le_sum fun k hk =>
          card_filter_le _ _ |>.trans <| card_range k |>.le.trans (mem_Icc.1 hk).2) <| by rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have hN : (N : ℝ) ≤ Real.log x ^ A₀ := Nat.floor_le <| by positivity
  exact le_trans
    (by exact_mod_cast hcard)
    <| le_of_le_of_eq (mul_le_mul hN hN (by positivity) <| by positivity) <| by rw [← Real.rpow_add hL, two_mul]

/-- The bookkeeping of one arc term (blueprint §6.4, "Parameters"). With `ε = L^{A' - P}`,
`E = |C_E| L^{-A'}`, `M = 165888 L^{C₄}`, `T = X L^B`, `Λ = 2 L^{A₀}` and at most `L^{3A₀}`
character triples, where `P = D + 13A₀`, `B = P + C₄` and `A' = 5P + 4C₄`, the bound of
`norm_arcTerm_le` is `O(X Y² L^{10A₀ - P})`: the three terms are `O(L^{-P})`. -/
private theorem arcBound_le {L X Y C₀ CE n A₀ P C₄ B A' : ℝ} (hL : 1 ≤ L) (hX : 0 < X)
    (hY : 0 < Y) (hn0 : 0 ≤ n) (hn : n ≤ L ^ (3 * A₀)) (hP : 0 ≤ P) (hC₄ : 0 ≤ C₄)
    (hB : B = P + C₄) (hA' : A' = 5 * P + 4 * C₄) :
    |C₀| * (2 * L ^ A₀) ^ 4 / X * (X * Y) ^ 2 *
      (π * ((L ^ (A' - P) * (n ^ 2 * (|CE| * L ^ (-A'))) +
          (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (1 + 2 * (X * L ^ B) / X))) / 2 +
        8 * (n ^ 2 * (165888 * L ^ C₄)) * X / (X * L ^ B))) ≤
      16 * π * |C₀| * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * X * Y ^ 2 *
        L ^ (10 * A₀ - P) := by
  have hL0 : 0 < L := by linarith
  set u := L ^ (-P) with hu
  have hu0 : 0 ≤ u := by positivity
  -- the energy term: `ε E = |C_E| L^{-P}`
  have e₁ : L ^ (A' - P) * L ^ (-A') = u := by
    rw [hu, ← Real.rpow_add hL0]
    congr 1
    ring
  -- the mean-value term on `[-T, T]`: `ε⁻¹ L^{C₄} L^B = L^{-3P - 2C₄} ≤ L^{-P}`
  have e₂ : (L ^ (A' - P))⁻¹ * L ^ C₄ * L ^ B ≤ u := by
    rw [hu, ← Real.rpow_neg hL0.le, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL <| by linarith
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL <| by linarith
  have e₃ : 1 + 2 * (X * L ^ B) / X ≤ 3 * L ^ B := by
    rw [show 2 * (X * L ^ B) / X = 2 * L ^ B by field_simp]
    linarith
  -- the `τ`-tail: `L^{C₄} X / T = L^{C₄ - B} = L^{-P}`
  have e₄ : L ^ C₄ * X / (X * L ^ B) = u := by
    rw [hu, show -P = C₄ - B by rw [hB]; ring, Real.rpow_sub hL0]
    field_simp
  have hΦ : (L ^ (A' - P) * (n ^ 2 * (|CE| * L ^ (-A'))) +
        (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (1 + 2 * (X * L ^ B) / X))) / 2 +
      8 * (n ^ 2 * (165888 * L ^ C₄)) * X / (X * L ^ B) ≤
      n ^ 2 * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * u := by
    have t₁ : L ^ (A' - P) * (n ^ 2 * (|CE| * L ^ (-A'))) = n ^ 2 * |CE| * u := by
      rw [← e₁]
      ring
    have t₂ : (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (1 + 2 * (X * L ^ B) / X)) ≤
        n ^ 2 * 165888 * 3 * u :=
      calc _
          ≤ (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (3 * L ^ B)) := by gcongr
        _ = n ^ 2 * 165888 * 3 * ((L ^ (A' - P))⁻¹ * L ^ C₄ * L ^ B) := by ring
        _ ≤ _ := by gcongr
    rw [t₁, show 8 * (n ^ 2 * (165888 * L ^ C₄)) * X / (X * L ^ B) = n ^ 2 * (8 * 165888) * u by
      rw [← e₄]
      ring]
    linarith
  have hcoef : |C₀| * (2 * L ^ A₀) ^ 4 / X * (X * Y) ^ 2 =
      16 * |C₀| * L ^ (4 * A₀) * X * Y ^ 2 := by
    rw [mul_pow, show (L ^ A₀) ^ 4 = L ^ (4 * A₀) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring]
    field_simp
    ring
  have hn2 :=
    calc _ ≤ (L ^ (3 * A₀)) ^ 2 := pow_le_pow_left₀ hn0 hn 2
      _ = L ^ (6 * A₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
  have hexp : L ^ (4 * A₀) * L ^ (6 * A₀) * u = L ^ (10 * A₀ - P) := by
    rw [hu, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  rw [hcoef]
  calc _
      ≤ 16 * |C₀| * L ^ (4 * A₀) * X * Y ^ 2 *
          (π * (n ^ 2 * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * u)) := by gcongr
    _ ≤ 16 * |C₀| * L ^ (4 * A₀) * X * Y ^ 2 *
          (π * (L ^ (6 * A₀) * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * u)) := by gcongr
    _ = 16 * π * |C₀| * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * X * Y ^ 2 *
          (L ^ (4 * A₀) * L ^ (6 * A₀) * u) := by ring
  rw [hexp]

/-! ### The major term -/

/-- Interface 3: under P4 and (G), the major sum is `O(X Y L^{-D₁ - 1})` for every dyadic
`Y`. Write it as `∑_{k, h} ∫_{|θ| ≤ 2L^{A₀}/Y}` of the arc terms (`majorSquare_eq_sum_arcs`).
Each arc term is `O(X Y² L^{-D - 3A₀})` (`norm_arcTerm_le`, `arcBound_le`), there are at most
`L^{2A₀}` arcs, and each has length `4L^{A₀}/Y`. -/
theorem eventually_majorSquare {C CX alo ahi Dstar g c₄ cG : ℝ} (hC : 0 < C) (hD : 0 < Dstar)
    (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) :
    ∃ C₃ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      TwistBound (arcExp Dstar C) (freqExp Dstar C) (twistExp Dstar C) c₄ x d →
      KernelBound (freqExp Dstar C) cG x d → ∀ j : ℕ,
      ‖majorSquare (arcExp Dstar C) x d <| 2 ^ j‖ ≤
        C₃ * d.X * 2 ^ j * Real.log x ^ (-(squarePrec Dstar + 1)) := by
  obtain ⟨C₀, hsep⟩ := exists_plateauTwist_separation
  obtain ⟨CE, hEn⟩ := eventually_energy_le (K := K) (g := g) (c₄ := c₄) (cG := cG) hC hD hCX
    halo hahi
  set A₀ := arcExp Dstar C with hA₀
  set B := freqExp Dstar C with hB
  set A' := energyExp Dstar C with hA'
  set C₄ := meanExp C with hC₄
  set P := majorPrec Dstar + 13 * A₀ with hP
  set c₁ : ℝ := |CE| / 2 + 3 * 165888 / 2 + 8 * 165888 with hc₁
  have hA₀0 : 0 < A₀ := by
    simp only [hA₀, arcExp, edgePrec, momentPrec, squarePrec]
    linarith
  have hC₄0 : 0 < C₄ := by
    simp only [hC₄, meanExp]
    linarith
  have hP0 : 0 < P := by
    simp only [hP, majorPrec, squarePrec]
    linarith
  have hBP : B = P + C₄ := by simp only [hB, hP, hC₄, hA₀, freqExp]
  have hA'P : A' = 5 * P + 4 * C₄ := by
    simp only [hA', hP, hC₄, hA₀, energyExp, freqExp]
    ring
  have hCX0 : 0 < CX := by linarith
  refine ⟨64 * π * |C₀| * c₁, ?_⟩
  filter_upwards [hEn, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log <| 4 * CX), eventually_ge_atTop 1,
    (tendsto_id.atTop_div_const hCX0).eventually_ge_atTop 2,
    eventually_rpow_lt_of_mem_band (by linarith : (0 : ℝ) < alo) A₀,
    eventually_rpow_lt_roughLevel A₀] with x hEx hL hL4 hx1 hx2 hband hrough
  intro d hd hP4 hKB j
  set L := Real.log x with hLdef
  set Y : ℝ := 2 ^ j with hYdef
  have hL0 : 0 < L := by linarith
  have hY : 0 < Y := by positivity
  have hx0 : 0 < x := by linarith
  have hHm := Real.rpow_pos_of_pos hx0 _ |>.trans_le hd.Hm_ge
  have hHn := Real.rpow_pos_of_pos hx0 _ |>.trans_le hd.Hn_ge
  have hX := mul_pos hHm hHn
  have hX2 := hx2.trans hd.X_ge
  have hlog : Real.log (4 * d.X) ≤ 2 * L := by
    have h₁ : 4 * d.X ≤ 4 * CX * x := by
      have := hd.X_le
      unfold Data.X
      linarith
    exact le_trans (Real.log_le_log (by positivity) h₁) <| le_of_eq_of_le (Real.log_mul (by positivity) hx0.ne') <| by linarith
  -- the sides: products are positive, and `w_u ∈ [1, 16]` where `c_u ≠ 0`
  have hmem : ∀ u ∈ sideSet x d, u.1 ∈ d.labels x ∧ u.2.1 ∈ d.mRange ∧ u.2.2 ∈ d.nRange :=
    fun u hu => by simpa only [sideSet, mem_product] using hu
  have hpos : ∀ u ∈ sideSet x d, 0 < sideProd u := by
    intro u hu
    obtain ⟨hp, hm, hn⟩ := hmem u hu
    have hl : sideLabel u ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      TypeII.band_prime (Fintype.mem_piFinset.1 hp i) |>.ne_zero
    have hm0 : u.2.1 ≠ 0 :=
      lt_of_lt_of_le (Nat.ceil_pos.2 hHm) (Finset.mem_Icc.1 hm).1 |>.ne'
    exact Nat.pos_of_ne_zero <| Nat.mul_ne_zero (Nat.mul_ne_zero hl hm0) (lt_of_lt_of_le (Nat.ceil_pos.2 hHn) (Finset.mem_Icc.1 hn).1).ne'
  have hcoeff : ∀ u, sideCoeff x d Y u ≠ 0 → dyadicBump (sideLabel u / Y) ≠ 0 ∧
      d.α u.2.1 ≠ 0 ∧ d.β u.2.2 ≠ 0 := by
    intro u hcu
    refine ⟨fun h0 => hcu ?_, fun h0 => hcu ?_, fun h0 => hcu ?_⟩ <;> simp [sideCoeff, h0]
  have hsupp : ∀ u ∈ sideSet x d, sideCoeff x d Y u ≠ 0 →
      1 ≤ (sideProd u : ℝ) / (d.X * Y) ∧ (sideProd u : ℝ) / (d.X * Y) ≤ 16 := by
    intro u _ hcu
    obtain ⟨hη, hα, hβ⟩ := hcoeff u hcu
    obtain ⟨ha₁, ha₂⟩ := lt_of_dyadicBump_ne_zero hη
    rw [lt_div_iff₀ hY, one_mul] at ha₁
    rw [div_lt_iff₀ hY] at ha₂
    obtain ⟨hm₁, hm₂, -, -⟩ := hd.α_supp _ hα
    obtain ⟨hn₁, hn₂, -, -⟩ := hd.β_supp _ hβ
    have hN : (sideProd u : ℝ) = sideLabel u * u.2.1 * u.2.2 := by
      simp only [sideProd, Nat.cast_mul]
    rw [hN, show d.X * Y = Y * d.Hm * d.Hn by unfold Data.X; ring]
    constructor
    · rw [le_div_iff₀ <| by positivity, one_mul]
      exact mul_le_mul (mul_le_mul ha₁.le hm₁ hHm.le <| by positivity) hn₁ hHn.le <| by positivity
    · rw [div_le_iff₀ <| by positivity]
      exact le_of_le_of_eq (mul_le_mul (mul_le_mul ha₂.le hm₂ (by positivity) <| by positivity) hn₂
              (by positivity) <| by positivity) <| by ring
  -- one arc term is `O(X Y² L^{10A₀ - P})`
  set U : ℝ := 16 * π * |C₀| * c₁ * d.X * Y ^ 2 * L ^ (10 * A₀ - P) with hU
  have harc : ∀ kh ∈ arcSet A₀ x,
      ∀ θ ∈ Set.uIoc (-(2 * L ^ A₀ / Y)) <| 2 * L ^ A₀ / Y, ‖arcTerm x d Y kh.1 kh.2 θ‖ ≤ U := by
    rintro ⟨k, h⟩ hkh θ hθ
    simp only [arcSet, mem_sigma, mem_Icc, mem_filter, mem_range] at hkh
    have hk1 : 1 ≤ k := hkh.1.1
    have hkL : (k : ℝ) ≤ L ^ A₀ :=
      Nat.cast_le.2 hkh.1.2 |>.trans <| Nat.floor_le <| by positivity
    have : NeZero k := ⟨by omega⟩
    obtain ⟨lam, rfl⟩ : ∃ lam, θ = lam / Y := ⟨Y * θ, by field_simp⟩
    have hδ : 0 ≤ 2 * L ^ A₀ / Y := by positivity
    rw [Set.uIoc_of_le <| by linarith, Set.mem_Ioc] at hθ
    have hlam : |lam| ≤ 2 * L ^ A₀ := by
      have h₁ : |lam / Y| ≤ 2 * L ^ A₀ / Y := abs_le.2 ⟨hθ.1.le, hθ.2⟩
      rw [abs_div, abs_of_pos hY, div_le_div_iff_of_pos_right hY] at h₁
      exact h₁
    obtain ⟨Kf, hKi, hKb, hK⟩ := hsep (2 * L ^ A₀) d.X lam (by
      have := Real.one_le_rpow hL hA₀0.le
      linarith) hX2 hlam
    -- the variables of a side with `c_u ≠ 0` are units modulo `k`
    have hndvd : ∀ q : ℕ, L ^ A₀ < q → ¬q ∣ k := fun q hq hqk => by
      have : (q : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (by omega) hqk
      linarith
    have hrough' : ∀ m : ℕ, m ≠ 0 → IsRough x m → Nat.Coprime m k := fun m hm hm' =>
      Nat.coprime_of_dvd fun q hq hqm => hndvd q
        <| hrough.trans <| hm' q <| Nat.mem_primeFactors.2 ⟨hq, hqm, hm⟩
    have hunit : ∀ u ∈ sideSet x d, sideCoeff x d Y u ≠ 0 →
        IsUnit (sideLabel u : ZMod k) ∧ IsUnit (u.2.1 : ZMod k) ∧ IsUnit (u.2.2 : ZMod k) := by
      intro u hu hcu
      obtain ⟨hp, -, -⟩ := hmem u hu
      obtain ⟨-, hα, hβ⟩ := hcoeff u hcu
      obtain ⟨hm₁, -, hmr, -⟩ := hd.α_supp _ hα
      obtain ⟨hn₁, -, hnr, -⟩ := hd.β_supp _ hβ
      have hm0 : u.2.1 ≠ 0 := by
        rintro h0
        rw [h0, Nat.cast_zero] at hm₁
        linarith
      refine ⟨ZMod.isUnit_iff_coprime _ _ |>.2 ?_, ZMod.isUnit_iff_coprime _ _ |>.2
        <| hrough' _ hm0 hmr, ZMod.isUnit_iff_coprime _ _ |>.2 <| hrough' _ (by
          rintro h0
          rw [h0, Nat.cast_zero] at hn₁
          linarith) hnr⟩
      exact Nat.Coprime.prod_left fun i _ =>
        Nat.Prime.coprime_iff_not_dvd (TypeII.band_prime <| Fintype.mem_piFinset.1 hp i) |>.2
          <| hndvd _ <| hband _ (hd.window i).1 _ <| Fintype.mem_piFinset.1 hp i
    -- the energy, the mean values and the number of character triples
    have hE : ∀ χ₁ χ₂ χ₃ : DirichletCharacter ℂ k, ∫ τ in (-(d.X * L ^ B))..(d.X * L ^ B),
        ‖labelPoly x d Y lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 ≤
          |CE| * L ^ (-A') := fun χ₁ χ₂ χ₃ =>
      hEx d hd hP4 hKB j lam hlam k hk1 hkL χ₁ χ₂ χ₃ |>.trans
        <| mul_le_mul_of_nonneg_right (le_abs_self CE) <| by positivity
    have hM := fun (χ₁ χ₂ χ₃ : DirichletCharacter ℂ k) (a b : ℝ) (hab : a ≤ b) =>
      integral_norm_labelPoly_mul_sq_le hd hx1 hL hlog hY lam χ₁ χ₂ χ₃ hab
    have hn : (Fintype.card <| DirichletCharacter ℂ k : ℝ) ^ 3 ≤ L ^ (3 * A₀) := by
      exact le_of_le_of_eq (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (card_dirichletCharacter_le k) |>.trans hkL) 3) <| by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
          congr 1
          push_cast
          ring
    have hXT : d.X ≤ d.X * L ^ B :=
      le_mul_of_one_le_right hX.le <| Real.one_le_rpow hL <| by linarith
    refine norm_arcTerm_le hY hHm hHn k h lam (c := |C₀| * (2 * L ^ A₀) ^ 4 / d.X) hKi
      (fun τ σ => hKb τ σ |>.trans <| by gcongr; exact le_abs_self _) hK hsupp hpos hunit hXT
      (Real.rpow_pos_of_pos hL0 <| A' - P) hE hM |>.trans ?_
    exact arcBound_le hL hX hY (by positivity) hn hP0.le hC₄0.le hBP hA'P
  -- sum over the arcs, each of length `4L^{A₀}/Y`
  rw [majorSquare_eq_sum_arcs]
  have hexp : L ^ (2 * A₀) * L ^ (10 * A₀ - P) * L ^ A₀ = L ^ (-(squarePrec Dstar + 1)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    rw [hP, majorPrec]
    ring
  have hδ : 0 ≤ 2 * L ^ A₀ / Y := by positivity
  calc _ ≤ ∑ _kh ∈ arcSet A₀ x, U * |2 * L ^ A₀ / Y - -(2 * L ^ A₀ / Y)| :=
      le_trans (norm_sum_le _ _) <| Finset.sum_le_sum fun kh hkh =>
          intervalIntegral.norm_integral_le_of_norm_le_const <| harc kh hkh
    _ = #(arcSet A₀ x) * (U * (4 * L ^ A₀ / Y)) := by
        rw [Finset.sum_const, nsmul_eq_mul, abs_of_nonneg <| by linarith]
        ring
    _ ≤ L ^ (2 * A₀) * (U * (4 * L ^ A₀ / Y)) := by
        gcongr
        exact card_arcSet_le A₀ x hL0
    _ = 64 * π * |C₀| * c₁ * d.X * Y * (L ^ (2 * A₀) * L ^ (10 * A₀ - P) * L ^ A₀) := by
        rw [hU]
        field_simp
        ring
  rw [hexp]

end Erdos408.OneSided
