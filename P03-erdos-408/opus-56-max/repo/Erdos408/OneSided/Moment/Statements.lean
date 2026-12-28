module

public import Erdos408.OneSided.Moment.Lines
public import Erdos408.OneSided.Moment.RootReplacement.Assembly
public import Erdos408.OneSided.Moment.RootReplacement.Budget
public import Erdos408.OneSided.RootResidue

/-!
# The moment: root replacement

The first analytic statement behind the moment bound (`blueprint/one_sided_type_ii.md` §11).

* `eventually_root_replacement` (PD Lemma 3.4, blueprint §5.4). The normalized physical
  moment `(UV)⁻¹ detMoment` is within `exp(-L^{0.76})` of
  `c₂ n⁻³ ∑_cubes 𝔼_ℓ rootMoment(ϱ_Q, ℓ)`. The sum runs over the grid of side `1/n`,
  `n = ⌈m_*^{1/40}⌉`, `m_* = min(H_m, H_n)`, on `[1, 16] × [1, 2] × [0, 1]`, with `ϱ_Q` the
  lower corner of the cube. `𝔼_ℓ` is the average over independent uniform lines at the
  band primes.

Together with the memory bound `eventually_norm_lineAverage_le` (`Moment/Memory.lean`) and
`c₂ ≤ 2`, this gives `eventually_detMoment`.

The proof is assembled from `Moment/RootReplacement/` (blueprint §15): the expansion over
configurations (`Config.lean`), root equidistribution for functions of the lines
(`Lines.lean`, `Residues.lean`), Bonferroni on one box (`Bonferroni.lean`), the grid of cubes
(`Grid.lean`), the boundary cubes (`Boundary.lean`), the coefficient budget (`Mass.lean`) and
the final budget (`Budget.lean`), put together in `Assembly.lean`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Filter Finset

variable {K : ℕ}

/-- The number `n = ⌈m_*^{1/40}⌉` of grid steps per unit, `m_* = min(H_m, H_n)`. -/
def gridSteps (d : Data K)  := ⌈min d.Hm d.Hn ^ (1 / 40 : ℝ)⌉₊

/-- The Riemann sum `n⁻³ ∑_cubes 𝔼_ℓ rootMoment(ϱ_Q, ℓ)` over the lower corners
`ϱ_Q = (U(1 + i₁/n), V(1 + i₂/n), i₃/n)`, with `U = d₀ Y H_m`, `V = H_n`. -/
def rootRiemannSum (q A₀ x) (d : Data K) (Y d₀)  :=
  ((gridSteps d : ℂ) ^ 3)⁻¹ * ∑ i₁ ∈ range (15 * gridSteps d), ∑ i₂ ∈ range (gridSteps d),
    ∑ i₃ ∈ range (gridSteps d),
      lineAverage x d fun ℓ => rootMoment q A₀ x d Y d₀
        (d₀ * Y * d.Hm * (1 + i₁ / gridSteps d)) (d.Hn * (1 + i₂ / gridSteps d))
        (i₃ / gridSteps d) ℓ

/-- PD Lemma 3.4 (root replacement), with the budgets of blueprint §5.4. -/
theorem eventually_root_replacement {q C CX alo ahi g } (hq : 0 < q) (hq₁ : q < 1)
    (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hg : 0 < g) (A₀) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ‖((2 ^ k * 2 ^ j * d.X : ℝ) : ℂ)⁻¹ * detMoment q A₀ x d (2 ^ j) (2 ^ k) -
          primitiveDensity * rootRiemannSum q A₀ x d (2 ^ j) (2 ^ k)‖ ≤
        Real.exp (-Real.log x ^ (76 / 100 : ℝ)) := by
  obtain ⟨C₀, hC₀, hE⟩ := show ∃ C₀ : ℝ, 0 ≤ C₀ ∧ RootEquidist K C₀ by
      obtain ⟨C, hC⟩ := abs_rootCount_sub_le
      refine ⟨max C 0, le_max_right _ _, fun x d U V hU hV a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂
        hb₂ ha₃ hab₃ hb₃ P hP G M hG hM => ?_⟩
      classical
      have hPp : ∀ p ∈ P, p.Prime := fun p hp => by
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 (hP hp)
        exact prime_of_mem_band hi
      set S := ∏ p ∈ P, p with hS
      have : NeZero S := ⟨prod_ne_zero_iff.2 fun p hp => (hPp p hp).ne_zero⟩
      have hSsq : Squarefree S := Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.1
          ((Nat.coprime_primes (hPp p hp) (hPp q hq)).2 hpq))
        fun p hp => (hPp p hp).prime.squarefree
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
      -- step: the root matrix modulo `S`, an element of `SL₂(ℤ/S)` at the roots of the box
      set mat : ℕ × ℕ → Matrix (Fin 2) (Fin 2) (ZMod S) := fun P₀ =>
        !![(P₀.1 : ZMod S), (rootC P₀.1 P₀.2 : ZMod S); (P₀.2 : ZMod S),
          (rootD P₀.1 P₀.2 : ZMod S)]
      set cls : ℕ × ℕ → Matrix.SpecialLinearGroup (Fin 2) (ZMod S) := fun P₀ =>
        if h : (mat P₀).det = 1 then ⟨mat P₀, h⟩ else 1
      have hcls : ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, (cls P₀).1 = mat P₀ := fun P₀ hP₀ => by
        simp only [cls, (show ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, (mat P₀).det = 1 by
            intro P₀ hP₀
            obtain ⟨hbox, hco, -⟩ := mem_filter.1 hP₀
            have h₁ : ⌈a₁ * U⌉₊ ≤ P₀.1 := by grind
            have h₂ : 0 < ⌈a₁ * U⌉₊ := by positivity
            exact RootResidue.det_root_matrix (h₂.trans_le h₁) hco) P₀ hP₀, ↓reduceDIte]
      -- step: the lines of a root are the kernel lines of its matrix modulo `S`
      have hmain := average_matLine_eq_lineAverage x d hP S rfl G hG
      set E := max C 0 * U * V * min U V ^ (-(1 / 5 : ℝ))
      have hE : 0 ≤ E := by
        positivity
      have hterm : ∀ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
          ‖(((rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) -
              primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
                Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) : ℂ) *
              G (fun p => matLine p g₀.1)‖ ≤ (S : ℝ) ^ 2 * E * M := by
        intro g₀
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul ((hC U V hU hV S hSsq g₀ a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃
          hab₃ hb₃).trans ?_) (hM _) (norm_nonneg _) (by positivity)
        have : 0 ≤ U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ)) := by
          positivity
        calc C * U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ))
            = C * (U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ))) := by ring
          _ ≤ max C 0 * (U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ))) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) this
          _ = (S : ℝ) ^ 2 * E := by ring
      rw [show ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) - ((primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) : ℝ) : ℂ) * lineAverage x d G = ∑ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S), (((rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) - primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) : ℂ) * G (fun p => matLine p g₀.1) by
          rw [show ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) = ∑ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S), rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ * G (fun p => matLine p g₀.1) by
              rw [sum_congr rfl (show ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) = G (fun p => matLine p (cls P₀).1) from fun P₀ hP₀ =>
                hG _ _ fun p hp => by
                  rw [hcls P₀ hP₀, rootLines, matLine, ← lineOf_val_eq (dvd_prod_of_mem (fun p => p) hp)]
                  rfl), ← sum_fiberwise_of_maps_to (t := univ) (g := cls)
                fun _ _ => mem_univ _]
              refine sum_congr rfl fun g₀ _ => ?_
              rw [sum_congr rfl fun P₀ hP₀ => by rw [(mem_filter.1 hP₀).2], sum_const, nsmul_eq_mul]
              refine congrArg (fun n : ℕ => (n : ℂ) * G (fun p => matLine p g₀.1)) ?_
              rw [rootCount, boxRoots, filter_filter]
              refine congrArg card (filter_congr fun P₀ hP₀ => ?_)
              constructor
              · rintro ⟨hQ, hg⟩
                exact ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2, by rw [← hg, hcls P₀ (mem_filter.2 ⟨hP₀, hQ⟩)]⟩
              · rintro ⟨h₁, h₂, h₃, h₄, h₅, hg⟩
                have hP₀' : P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃ :=
                  mem_filter.2 ⟨hP₀, h₁, h₂, h₃, h₄, h₅⟩
                exact ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, Subtype.ext ((hcls P₀ hP₀').trans hg)⟩, ← hmain, mul_sum, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun g₀ _ => ?_
          push_cast
          ring, show ∏ p ∈ P, (p : ℝ) = S by rw [hS, Nat.cast_prod]]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun g₀ _ => hterm g₀).trans ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
      calc _
          = Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) * (S : ℝ) ^ 2 *
              (E * M) := by ring
        _ ≤ _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) ≤ (S : ℝ) ^ 4 by
                exact_mod_cast (Fintype.card_le_of_injective _
                      (Subtype.val_injective (p := fun A : Matrix (Fin 2) (Fin 2) (ZMod S) => A.det = 1))).trans (show Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod S)) = S ^ 4 by
                    rw [Fintype.card_eq_nat_card]
                    simp [Matrix, ← pow_mul]).le) (by positivity)) (mul_nonneg hE hM0)
        _ = M * (S : ℝ) ^ 6 * E := by ring
  filter_upwards [eventually_sum_norm_confCoeff_le (K := K) (C := C) (CX := CX) (g := g)
      halo hahi A₀,
    show ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ω : Conf x d (2 ^ j) (2 ^ k), ConfLive ω → confCoeff A₀ x d (2 ^ j) (2 ^ k) ω ≠ 0 → ((badCubes x d (2 ^ j) (2 ^ k) n ω).card : ℝ) ≤ (n : ℝ) ^ 2 * Real.exp (Real.log x ^ (1 / 2 : ℝ)) by
        classical
        filter_upwards [eventually_visits_le K, Real.tendsto_log_atTop.eventually_ge_atTop 1,
          eventually_ge_atTop 1] with x hvis hL hx d hd j k n hn ω hω hc
        -- step: the scales
        have hY₁ : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have hd₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have hγ : 0 ≤ d.γ := (Real.rpow_pos_of_pos (by linarith) _).le.trans hd.γ_ge
        have hHm : 1 ≤ d.Hm := (Real.one_le_rpow hx hγ).trans hd.Hm_ge
        have hHn : 1 ≤ d.Hn := (Real.one_le_rpow hx hγ).trans hd.Hn_ge
        have hU₁ : 1 ≤ 2 ^ k * 2 ^ j * d.Hm := by
          have := mul_le_mul hd₁ hY₁ zero_le_one (by positivity)
          nlinarith
        have hU : 0 < (2 : ℝ) ^ k * 2 ^ j * d.Hm := by linarith
        have hV : 0 < d.Hn := by linarith
        have hUV : 1 ≤ 2 ^ k * 2 ^ j * d.Hm * d.Hn := by nlinarith
        have hR : 0 < momentPower x := Nat.ceil_pos.2 (by positivity)
        -- step: the labels, band primes and band sizes are at most `Λ = exp(2 L^{1/5})`
        set Λ := Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) with hΛ_def
        have hL5 : 1 ≤ Real.log x ^ (1 / 5 : ℝ) := Real.one_le_rpow hL (by norm_num)
        have hexp : ∀ i, Real.exp (2 * Real.log x ^ d.a i) ≤ Λ := fun i =>
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL
            ((hd.window i).2.trans hahi.le)) zero_le_two)
        have hband : ∀ i, ∀ q ∈ band x (d.a i), q ≤ Λ := fun i q hq =>
          (le_exp_of_mem_band hq).trans (hexp i)
        have hJ : padCount x + 1 ≤ Λ := by
          have hJL : padCount x ≤ Real.log x ^ (1 / 5 : ℝ) :=
            (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
          linarith [Real.add_one_le_exp (2 * Real.log x ^ (1 / 5 : ℝ))]
        have hlab : ∀ (s : (squareModel d (2 ^ j) (2 ^ k)).State x d) i h,
            (s.1.2 i h : ℝ) ≤ Λ := fun s i h => by
          have hs := (mem_product.1 (mem_filter.1 s.2).1).2
          exact hband i _ (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 hs).1 i) h)
        -- step: the tube, with `d₀, Y ≤ ∏ labels ≤ Λ^{K(J+1)}`
        obtain ⟨-, -, hd₀le, hYle⟩ := confCoeff_ne_zero_imp (by positivity) (by positivity) hR hc
        have hM := listProd_le_pow (hlab (ω 0))
        have hY : (2 : ℝ) ^ j ≤ Λ ^ (K * (padCount x + 1)) := hYle.le.trans hM
        have hd₀ : (2 : ℝ) ^ k ≤ Λ ^ (K * (padCount x + 1)) := hd₀le.trans hM
        have hMS : Λ ^ (K * (padCount x + 1)) ≤ Λ ^ (K * (padCount x + 2)) :=
          pow_le_pow_right₀ (by linarith) (by gcongr; omega)
        calc _
            ≤ ((univ.biUnion fun j' => (cubeIndices n).filter (VisitBad x d (2 ^ j)
                (2 ^ k * 2 ^ j * d.Hm) d.Hn (ω j').1.2 n (ω j').1.1.1)).card : ℝ) :=
              Nat.cast_le.2 (card_le_card (badCubes_subset x d hU hV hn ω))
          _ ≤ _ := by
              exact_mod_cast card_biUnion_le
          _ ≤ _ :=
              sum_le_sum fun j' _ => (fun j' =>
            card_filter_visitBad_le_pow hU hV hUV (by linarith [Real.add_one_le_exp (2 * Real.log x ^ (1 / 5 : ℝ))]) (hlab _) hband (fun i =>
                  (card_band_le x (d.a i)).trans (hexp i)) hJ hY₁ hY hn (by
                have : 1 ≤ 2 * momentPower x := by omega
                exact_mod_cast this) ((show ∀ j', |((ω j').1.1.1.2 : ℝ)| ≤ 2560 * (2 * momentPower x : ℕ) * (Λ ^ (K * (padCount x + 2))) ^ 2 by
                intro j'
                have hdY : (2 : ℝ) ^ k * 2 ^ j ≤ (Λ ^ (K * (padCount x + 2))) ^ 2 := by
                  rw [sq]
                  exact mul_le_mul (hd₀.trans hMS) (hY.trans hMS) (by positivity) (by positivity)
                push_cast
                calc _ ≤ _ := (tube_of_live (by positivity) (by positivity) (by linarith) hR hc hω j').1
                  _ ≤ _ := by gcongr) j')) j'
          _ = _ := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring
          _ ≤ _ :=
              mul_le_mul_of_nonneg_left hvis (by positivity),
    show ∀ᶠ x : ℝ in atTop, ∀ d : Data K, (∀ i, alo ≤ d.a i ∧ d.a i ≤ ahi) → ∀ Y d₀ : ℝ, ∀ ω : Conf x d Y d₀, dampMass x d (confActive ω) (fun p l => confLineFactor q p ω l) ≤ K * (2 * momentPower x + 1) by
        filter_upwards [eventually_harmonicMass_band halo.le] with x hx d hd Y d₀ ω
        have hharm : ∑ p ∈ bandPrimes x d, 1 / (p : ℝ) ≤ K := by
          calc _
              ≤ _ :=
                sum_biUnion_le_sum_sum _ _ _ fun p => by positivity
            _ ≤ _ := sum_le_sum fun i _ => (hx _ (hd i).1).2
            _ = K := by simp
        calc _
            ≤ _ :=
              sum_le_sum (show ∀ p ∈ bandPrimes x d \ confActive ω, ((p : ℝ) + 1)⁻¹ * ∑ l ∈ range (p + 1), (1 - confLineFactor q p ω l) ≤ (2 * momentPower x + 1) * (1 / (p : ℝ)) by
                  intro p hp
                  obtain ⟨hpb, hpa⟩ := Finset.mem_sdiff.1 hp
                  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hpb
                  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem_band hpi).pos
                  have hinv : ((p : ℝ) + 1)⁻¹ ≤ 1 / (p : ℝ) := by
                    rw [one_div]
                    exact inv_anti₀ hp₀ (by linarith)
                  calc _
                      ≤ _ := mul_le_mul hinv (by
                          calc _
                              ≤ _ := sum_le_sum fun l _ => (show ∀ l, 1 - confLineFactor q p ω l ≤ ∑ j ∈ range (2 * momentPower x + 1), if l = confLines p ω j then 1 else 0 by
                                      intro l
                                      unfold confLineFactor
                                      rw [show activeSet p ω = ∅ by
                                          refine eq_empty_of_forall_notMem fun j hj => hpa ?_
                                          obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
                                          obtain ⟨i, h, hih⟩ := (mem_filter.1 hj').2
                                          simp only [confActive, mem_biUnion, mem_image, mem_univ, true_and]
                                          exact ⟨j', i, h, hih⟩, prod_empty, one_mul, filter_true_of_mem fun j _ => notMem_empty j]
                                      refine (one_sub_prod_one_sub_le_sum _ _ fun j _ => ?_).trans (sum_le_sum fun j _ => ?_)
                                      · obtain ⟨h₀, h₁⟩ := dampDefect_mem_Icc hq hq₁ (2 * momentPower x) j
                                        split_ifs <;> constructor <;> linarith
                                      · obtain ⟨h₀, h₁⟩ := dampDefect_mem_Icc hq hq₁ (2 * momentPower x) j
                                        split_ifs <;> linarith) l
                            _ = _ := sum_comm
                            _ ≤ ∑ j ∈ range (2 * momentPower x + 1), 1 := sum_le_sum fun j _ => by
                                  rw [sum_ite_eq']
                                  grind
                            _ = 2 * momentPower x + 1 := by simp) (sum_nonneg fun l _ => sub_nonneg.2 (confLineFactor_mem_Icc hq hq₁ p ω l).2) (by positivity)
                    _ = _ := mul_comm _ _)
          _ ≤ _ :=
              sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ => by positivity
          _ = (2 * momentPower x + 1) * ∑ p ∈ bandPrimes x d, 1 / (p : ℝ) := by rw [mul_sum]
          _ ≤ _ := by gcongr
          _ = _ := mul_comm _ _, eventually_budget K hC₀,
    eventually_band_disjoint hg, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with x hmass hbad hdamp hbud hdisj hL hx0 d hd j k
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hdisj' : ∀ i i', i ≠ i' → Disjoint (band x (d.a i)) (band x (d.a i')) := by
    intro i i' h
    rcases lt_or_gt_of_ne h with h | h
    · exact hdisj _ _ (hd.gap i i' h)
    · exact (hdisj _ _ (hd.gap i' i h)).symm
  have hR : 0 < momentPower x := Nat.ceil_pos.2 (by positivity)
  -- step: the scales, `m = min(H_m, H_n) ≥ x^γ ≥ exp(L^{0.99})`
  have hxγ : Real.exp (L ^ (99 / 100 : ℝ)) ≤ x ^ d.γ := by
    rw [Real.rpow_def_of_pos hx0]
    refine Real.exp_le_exp.2 ?_
    have h1 : L ^ (99 / 100 : ℝ) = L * L ^ (-(1 / 100 : ℝ)) := by
      rw [← Real.rpow_one_add' hL0.le (by norm_num)]
      norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_left hd.γ_ge hL0.le
  set m := min d.Hm d.Hn with hmdef
  have hm : Real.exp (L ^ (99 / 100 : ℝ)) ≤ m :=
    le_min (hxγ.trans hd.Hm_ge) (hxγ.trans hd.Hn_ge)
  have hm2 : 2 ≤ m := by
    have h1 : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have h2 := Real.add_one_le_exp (L ^ (99 / 100 : ℝ))
    linarith
  have hY1 : (1 : ℝ) ≤ 2 ^ k * 2 ^ j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hmU : m ≤ 2 ^ k * 2 ^ j * d.Hm :=
    (min_le_left _ _).trans (le_mul_of_one_le_left (by grind) hY1)
  have hmV : m ≤ d.Hn := min_le_right _ _
  have hU2 : 2 ≤ (2 : ℝ) ^ k * 2 ^ j * d.Hm := hm2.trans hmU
  have hV2 : 2 ≤ d.Hn := hm2.trans hmV
  -- step: the grid, `m^{1/40} ≤ n ≤ 2 m^{1/40}`
  set n := gridSteps d with hndef
  have hm40 : 1 ≤ m ^ (1 / 40 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hn₁ : m ^ (1 / 40 : ℝ) ≤ n := Nat.le_ceil _
  have hn₂ : (n : ℝ) ≤ 2 * m ^ (1 / 40 : ℝ) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hn : 1 ≤ n := by exact_mod_cast hm40.trans hn₁
  -- step: the band primes are at most `p_max = exp(2 L^{1/5})`, and number at most `K p_max`
  set pmax := Real.exp (2 * L ^ (1 / 5 : ℝ)) with hpmaxdef
  have hpmax₁ : 1 ≤ pmax := Real.one_le_exp (by positivity)
  have hexp_le : ∀ i, Real.exp (2 * L ^ d.a i) ≤ pmax := fun i => by
    have := Real.rpow_le_rpow_of_exponent_le hL ((hd.window i).2.trans hahi.le)
    exact Real.exp_le_exp.2 (by linarith)
  have hpmax : ∀ p ∈ bandPrimes x d, (p : ℝ) ≤ pmax := fun p hp => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hp
    exact (le_exp_of_mem_band hi).trans (hexp_le i)
  have hN : ((2 * momentPower x + 1 : ℕ) : ℝ) ≤ L ^ (1 / 2 : ℝ) + 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ (1 / 2 : ℝ) / 2 by positivity)
    push_cast
    unfold momentPower at *
    linarith
  have hJ : ((padCount x + 1 : ℕ) : ℝ) ≤ L ^ (1 / 100 : ℝ) + 1 := by
    unfold padCount
    push_cast
    linarith [Nat.floor_le (show 0 ≤ L ^ (1 / 100 : ℝ) by positivity)]
  -- step: rewrite as the configuration estimate
  have hX : (2 : ℝ) ^ k * 2 ^ j * d.X = 2 ^ k * 2 ^ j * d.Hm * d.Hn := by
    rw [Data.X]
    ring
  have hRS : rootRiemannSum q A₀ x d (2 ^ j) (2 ^ k) = ((n : ℂ) ^ 3)⁻¹ *
      ∑ i ∈ cubeIndices n, lineAverage x d fun ℓ => rootMoment q A₀ x d (2 ^ j) (2 ^ k)
        (2 ^ k * 2 ^ j * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n) ℓ := by
    rw [rootRiemannSum, cubeIndices, sum_product]
    congr 1
    refine sum_congr rfl fun i₁ _ => ?_
    rw [sum_product]
  have hexp : 0 < Real.exp (L ^ (74 / 100 : ℝ)) := Real.exp_pos _
  rw [hX, hRS]
  refine (norm_sub_le_of_conf hq (by positivity) (by positivity) hR hdisj' hn
    (div_nonneg (Real.exp_pos _).le hexp.le) (hmass d hd j k) fun ω hω hc => ?_).trans_eq
    (mul_div_cancel₀ _ hexp.ne')
  -- step: one live configuration, by the grid estimate and the budget
  rw [le_div_iff₀' hexp]
  have hlam : ∀ p ∈ bandPrimes x d, ∀ l, 0 ≤ confLineFactor q p ω l ∧ confLineFactor q p ω l ≤ 1 :=
    fun p _ l => confLineFactor_mem_Icc hq hq₁ p ω l
  have hgrid := norm_sum_positions_sub_le hC₀ hE x d hU2 hV2 hn (confInd x d (2 ^ j) (2 ^ k) ω)
    (fun u v r => by
      obtain ⟨h₀, h₁⟩ := confInd_mem_Icc x d (2 ^ j) (2 ^ k) ω u v r
      rw [abs_le]
      constructor <;> linarith)
    (fun p l => confLineFactor q p ω l) hlam (confActive ω) (by
        intro p hp
        simp only [confActive, mem_biUnion, mem_image, mem_univ, true_and] at hp
        obtain ⟨j, i, h, rfl⟩ := hp
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_band_of_mem_lists (mem_lists_of_state _) i h⟩)
    ⌈L ^ (76 / 100 : ℝ)⌉₊ hpmax₁ hpmax (badCubes x d (2 ^ j) (2 ^ k) n ω)
    (fun i hi hib P₀ hP₀ => by
      by_contra hne
      exact hib (mem_filter.2 ⟨hi, P₀, hP₀, hne⟩))
  refine (mul_le_mul_of_nonneg_left hgrid hexp.le).trans ?_
  have ha := show (confActive ω).card ≤ (2 * momentPower x + 1) * (K * (padCount x + 1)) by
      unfold confActive
      refine (card_biUnion_le_card_mul _ _ (K * (padCount x + 1)) fun j _ => ?_).trans (by simp)
      refine (card_biUnion_le_card_mul _ _ (padCount x + 1) fun i _ => ?_).trans (by simp)
      exact card_image_le.trans (by simp)
  refine hbud n _ m _ _ _ _ pmax _ hn hn₂ hn₁ hm hmU hmV
    (dampMass_nonneg fun p hp l => (hlam p hp l).2) ((hdamp d hd.window _ _ ω).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    ((show (bandPrimes x d).card ≤ K * pmax by
        calc _ ≤ _ := by
              exact_mod_cast card_biUnion_le
          _ ≤ _ := sum_le_sum fun i _ => (card_band_le x (d.a i)).trans (hexp_le i)
          _ = _ := by simp).trans_eq (by simp)) hpmax₁ le_rfl ?_ (Nat.cast_nonneg _)
    (hbad d hd j k n hn ω hω hc)
  · calc ((confActive ω).card : ℝ) ≤ ((2 * momentPower x + 1) * (K * (padCount x + 1)) : ℕ) := by
          exact_mod_cast ha
      _ ≤ (L ^ (1 / 2 : ℝ) + 3) * (K * (L ^ (1 / 100 : ℝ) + 1)) := by
          rw [Nat.cast_mul, Nat.cast_mul]
          exact mul_le_mul hN (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _))
            (by positivity) (by positivity)
