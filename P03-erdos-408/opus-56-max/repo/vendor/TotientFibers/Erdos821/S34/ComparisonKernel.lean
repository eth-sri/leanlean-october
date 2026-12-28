module

public import Erdos821.S34.AtomProof
public import Erdos821.S34.CharacterCellBridge
public import Erdos821.S34.RationalCharacterBridge
public import Erdos821.S34.ComparisonGeometry
public import Erdos821.S34.MajorPrecision
public import Erdos821.S34.MinorDyadic
public import Erdos821.S34.DyadicPartition
public import Erdos821.S34.DirichletApproximation

public section

open Filter

namespace Erdos821.Blueprint.Analytic

noncomputable section

open Erdos821.S34Core

theorem comparison_kernel_proof : Erdos821.Blueprint.Analytic.comparison_kernel_statement := by
  intro P m A C₄ hA hC₄
  have hd : 0 < P.d := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  let κ := atomExponent P m
  let B := A + 2 * (P.d + 1) + 20
  let q := comparisonPowerQ B κ P.d
  let hExp := comparisonPowerH B q C₄
  let ξExp := comparisonPowerXi B P.d hExp
  let DExp := comparisonPowerD B q ξExp
  have hκ : 0 ≤ κ := mul_nonneg P.positive.2.1.le (add_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ Nat.factorial m by exact_mod_cast Nat.factorial_pos m)) (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (le_max_left 1 P.vmin⁻¹))))
  have hB : 0 < B := by positivity
  have hq1 : 1 ≤ q := by dsimp [q, comparisonPowerQ]; linarith
  have hq : 0 < q := by linarith
  have hhExp : 0 < hExp := by dsimp [hExp, comparisonPowerH]; linarith
  have hξExp : 0 < ξExp := by dsimp [ξExp, comparisonPowerXi]; linarith
  have hDExp : 0 < DExp := by dsimp [DExp, comparisonPowerD]; linarith
  obtain ⟨K, hK, hCharacter⟩ := characterCellTask_proof Blueprint.classical_inputs.harmonic P m q DExp hq hDExp
  let threshold := 3 + 60 * integerBilinearConstant + 3 * K + 2 * (1 + 64 * Real.pi)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  refine ⟨q, hExp, ξExp, hq, hhExp, hξExp, ?_⟩
  filter_upwards [product_atom_bound_proof P m,
    show ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m → ∀ (Q : ℕ) (h : ℝ), (Q : ℝ) ≤ L x ^ q → 0 < h → ∀ f : Tuple G k → ℂ, tupleNorm G k (cellApply G k Q h (L x ^ (-ξExp)) f) ≤ 2 * tupleNorm G k f ∧ tupleNorm G k (cellTransposeApply G k Q h (L x ^ (-ξExp)) f) ≤ 2 * tupleNorm G k f by
        let D := 2 * q + ξExp + 2
        have hD : 0 < D := by positivity
        obtain ⟨K, hK, hcell⟩ := characterCellTask_proof Blueprint.classical_inputs.harmonic P m q D hq hD
        have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
        filter_upwards [hcell, hL.eventually_ge_atTop (max 1 K)] with x hx hLx
        have hL1 : 1 ≤ L x := by grind
        have hLpos : 0 < L x := by linarith
        intro G hG k hk Q h hQ hh f
        let δ := K * L x ^ (-D)
        have hδ : 0 ≤ δ := by positivity
        have hξ : 0 < L x ^ (-ξExp) := Real.rpow_pos_of_pos hLpos _
        have hgram (j : ℤ) (_hj : L x ^ (-ξExp) ≤ cellMass G k h j)
            (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q)
            (ψ : CharacterIndex Q) (hψ : ψ ∈ primitiveCharacters Q) (hne : χ ≠ ψ) :
            ‖expect G k (fun z => if cell h (product G k z) = j then
              star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ :=
          hx G hG k hk Q h j χ ψ hQ hh hχ hψ hne
        have hfac := show 1 + (Q : ℝ) ^ 2 * (K * Erdos821.Blueprint.Analytic.L x ^ (-(2 * q + ξExp + 2))) / Erdos821.Blueprint.Analytic.L x ^ (-ξExp) ≤ 2 by
            have hLpos : 0 < Erdos821.Blueprint.Analytic.L x := by linarith
            have hξpos : 0 < Erdos821.Blueprint.Analytic.L x ^ (-ξExp) := Real.rpow_pos_of_pos hLpos _
            have hd := (div_le_one₀ hξpos).mpr (by
                calc
                  _ ≤ _ :=
                    mul_le_mul_of_nonneg_right (show Q ^ 2 ≤ Erdos821.Blueprint.Analytic.L x ^ (2 * q) by
                        have he : (Erdos821.Blueprint.Analytic.L x ^ q) ^ 2 = Erdos821.Blueprint.Analytic.L x ^ (2 * q) := by
                          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
                          ring
                        linarith [pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2]) (show 0 ≤ K * Erdos821.Blueprint.Analytic.L x ^ (-(2 * q + ξExp + 2)) by positivity)
                  _ = K * Erdos821.Blueprint.Analytic.L x ^ (-ξExp - 2) := by
                    rw [mul_left_comm, ← Real.rpow_add hLpos]
                    congr 1
                    ring_nf
                  _ = Erdos821.Blueprint.Analytic.L x ^ (-ξExp) * (K / Erdos821.Blueprint.Analytic.L x ^ (2 : ℕ)) := by
                    rw [show -ξExp - 2 = -ξExp + -2 by ring, Real.rpow_add hLpos,
                      Real.rpow_neg hLpos.le 2, Real.rpow_two]
                    ring
                  _ ≤ Erdos821.Blueprint.Analytic.L x ^ (-ξExp) * 1 := mul_le_mul_of_nonneg_left
                    ((div_le_one₀ (by positivity)).mpr (show K ≤ L x ^ (2 : ℕ) by
                          have hkL := (le_max_right 1 K).trans hLx
                          nlinarith)) hξpos.le
                  _ = _ := mul_one _)
            linarith
        have hnorm := mul_le_mul_of_nonneg_right hfac
          (Real.sqrt_nonneg (∑ z, tupleWeight G k z * ‖f z‖ ^ 2))
        constructor
        · exact (cell_operator_norm G k Q h (L x ^ (-ξExp)) δ hξ hδ hgram f).trans hnorm
        · exact (show tupleNorm G k (cellTransposeApply G k Q h (L x ^ (-ξExp)) f) ≤ (1 + (Q : ℝ) ^ 2 * δ / L x ^ (-ξExp)) * tupleNorm G k f by
            rw [cellTransposeApply_eq, tupleNorm_star]
            simpa only [tupleNorm_star] using cell_operator_norm G k Q h (L x ^ (-ξExp)) δ hξ hδ hgram (fun X => star (f X))).trans hnorm, hCharacter,
    show ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m → ((Finset.univ.image (fun z : Tuple G k => cell (L x ^ (-hExp)) (product G k z))).card : ℝ) ≤ L x ^ (P.d + 1 + hExp) by
        have hC₀ : 0 < P.C₀ := P.positive.2.1
        have hd : 0 < P.d := by have h := P.ordered; linarith
        have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
        filter_upwards [eventually_log_count_bound (m * P.C₀) (by positivity),
          hL.eventually_ge_atTop 1] with x hc hL1
        have hLpos : 0 < L x := by linarith
        have hp : 1 ≤ L x ^ (P.d + hExp) := Real.one_le_rpow hL1 (by linarith)
        intro G hG k hk
        apply (product_cell_count P x G hLpos.le (Real.log_nonneg hL1) hG k m hk
              (L x ^ (-hExp)) (Real.rpow_pos_of_pos hLpos _)).trans
        calc
          _ = m * P.C₀ * T x * L x ^ (P.d + hExp) + 1 := by
            rw [Real.rpow_neg hLpos.le, div_inv_eq_mul, Real.rpow_add hLpos]
            ring
          _ ≤ (m * P.C₀ * T x + 1) * L x ^ (P.d + hExp) := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLpos.le _)
          _ = _ := by
            calc
              _ = L x ^ 1 * L x ^ (P.d + hExp) := by simp
              _ = _ := (Real.rpow_add hLpos _ _).symm
              _ = _ := by ring,
    show ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m → ((Finset.univ.image (fun z : Tuple G k => dyadIndex (product G k z))).card : ℝ) ≤ L x ^ (P.d + 1) by
        have hC₀ : 0 < P.C₀ := P.positive.2.1
        have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
        filter_upwards [eventually_log_count_bound (m * P.C₀ / Real.log 2) (by positivity),
          hL.eventually_ge_atTop 1] with x hc hL1
        have hLpos : 0 < L x := by linarith
        intro G hG k hk
        have hcount := product_cell_count P x G hLpos.le (Real.log_nonneg hL1) hG k m hk (Real.log 2) (show 0 < Real.log 2 by positivity)
        apply hcount.trans
        have hp : 1 ≤ L x ^ P.d := Real.one_le_rpow hL1 (show 0 < P.d by
            linarith [P.ordered]).le
        calc
          _ = m * P.C₀ / Real.log 2 * T x * L x ^ P.d + 1 := by ring
          _ ≤ (m * P.C₀ / Real.log 2 * T x + 1) * L x ^ P.d := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLpos.le _)
          _ = _ := by
            calc
              _ = L x ^ 1 * L x ^ P.d := by simp
              _ = _ := (Real.rpow_add hLpos _ _).symm
              _ = _ := by ring, show ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m → ∀ z : Tuple G k, L x ^ q ≤ dyadScale (dyadIndex (product G k z)) by
        filter_upwards [eventually_power_le_label_scale q P.c (1 / 2) (by
            have h := P.ordered
            linarith) (by norm_num),
          Real.tendsto_log_atTop.eventually_ge_atTop 0] with x hx hLx
        intro G hG k hk z
        have hn := tuple_product_pos G k z
        have he : Real.exp (L x ^ P.c) ≤ (product G k z : ℝ) := by
          simpa only [Real.exp_log (show (0 : ℝ) < product G k z by exact_mod_cast hn)] using Real.exp_le_exp.mpr ((log_product_bounds P x G hLx hG k m hk z).1)
        linarith [(product_in_dyad _ hn).2],
    show ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ a b, bigSlots G a m → bigSlots G b m → ∀ (X : Tuple G a) (Y : Tuple G b) (r : ℝ), 1 ≤ r → r ≤ dyadScale (dyadIndex (product G a X)) * dyadScale (dyadIndex (product G b Y)) → Real.log (2 * r) ≤ L x ^ (P.d + 1) by
        have hC₀ : 0 < P.C₀ := P.positive.2.1
        have hd : 0 < P.d := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
        have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
        filter_upwards [eventually_log_count_bound (2 * (m : ℝ) * P.C₀) (by positivity),
          hL.eventually_ge_atTop 1] with x hc hL1
        have hLp : 0 < L x := by linarith
        have hpow : 1 ≤ L x ^ P.d := Real.one_le_rpow hL1 hd.le
        intro G hG a b ha hb X Y r hr hrUV
        let U := dyadScale (dyadIndex (product G a X))
        let V := dyadScale (dyadIndex (product G b Y))
        have hU : 0 < U := dyadScale_pos _
        have hV : 0 < V := dyadScale_pos _
        have hlogU : Real.log U ≤ m * P.C₀ * T x * L x ^ P.d := (Real.log_le_log hU (product_in_dyad _ (tuple_product_pos G a X)).1).trans
            (log_product_bounds P x G hLp.le hG a m ha X).2
        have hlogV : Real.log V ≤ m * P.C₀ * T x * L x ^ P.d := (Real.log_le_log hV (product_in_dyad _ (tuple_product_pos G b Y)).1).trans
            (log_product_bounds P x G hLp.le hG b m hb Y).2
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hrp : 0 < r := by linarith
        have hlogr := Real.log_le_log hrp hrUV
        rw [Real.log_mul hU.ne' hV.ne'] at hlogr
        calc
          _ = _ := Real.log_mul (by norm_num) hrp.ne'
          _ ≤ 1 + 2 * (m : ℝ) * P.C₀ * T x * L x ^ P.d := by linarith
          _ ≤ _ := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLp.le _)
          _ = _ := by
            calc
              _ = L x ^ 1 * L x ^ P.d := by simp
              _ = _ := (Real.rpow_add hLp _ _).symm
              _ = _ := by ring, show ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ g ∈ G.big, ∀ p ∈ G.primes g, L x ^ q < (p : ℝ) by
        filter_upwards [eventually_power_le_label_scale q P.c (1 / 2) (by
            rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩
            linarith) (by norm_num)] with x hx
        intro G hG g hg p hp
        have hbound := hG.2.2.2.1 g p hp
        rw [ite_eq_right ((Finset.mem_sdiff.mp hg).2)] at hbound
        linarith [Real.exp_pos (L x ^ P.c)],
    show ∀ᶠ x in atTop, 0 < L x ^ (-hExp) ∧ L x ^ (-hExp) ≤ Real.log 2 by
        have hL := Real.tendsto_log_atTop
        filter_upwards [((tendsto_rpow_neg_atTop hhExp).comp hL).eventually (eventually_lt_nhds (show 0 < Real.log 2 by positivity)), hL.eventually_gt_atTop 0] with x hx hLx
        exact ⟨Real.rpow_pos_of_pos hLx _, hx.le⟩, hL.eventually_ge_atTop threshold]
    with x hAtom hFrame hGram hCells hDyads hScales hLog hPrimes hWidth hx
  have hL3 : 3 ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos, Real.pi_pos]
  have hL1 : 1 ≤ L x := by linarith
  have hLp : 0 < L x := by linarith
  have hIntK : 60 * integerBilinearConstant ≤ L x := by dsimp [threshold] at hx; linarith [Real.pi_pos]
  have hCharK : 3 * K ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos, Real.pi_pos]
  have hπ : 2 * (1 + 64 * Real.pi) ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos]
  intro G hG a b ha hb θ ζ f g hζ
  let Q := ⌊L x ^ q⌋₊
  let h := L x ^ (-hExp)
  let ξ := L x ^ (-ξExp)
  let S := L x ^ q
  let δ := K * L x ^ (-DExp)
  have hQ : (Q : ℝ) ≤ L x ^ q := Nat.floor_le (Real.rpow_nonneg hLp.le _)
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hLp _
  have hδ : 0 ≤ δ := by positivity
  have hS : 0 < S := Real.rpow_pos_of_pos hLp _
  have hS1 : 1 ≤ S := Real.one_le_rpow hL1 hq.le
  have hρa (n : ℕ) (hn : 0 < n) : rho G a n ≤ L x ^ κ / n := hAtom G hG a ha n hn
  have hρb (n : ℕ) (hn : 0 < n) : rho G b n ≤ L x ^ κ / n := hAtom G hG b hb n hn
  have hMass (j : Fin G.size) : 0 < mass G j := P.positive.2.2.1.trans_le (hG.2.2.1 j).1
  have primeCap (k : Fin G.size → ℕ) (hk : bigSlots G k m) (j : Fin G.size)
      (hj : 0 < k j) (p : ℕ) (hp : p ∈ G.primes j) : Q < p := by
    have hs : j ∉ G.small := by intro hs; have hz := (hk.2 j).2 hs; omega
    have hjB : j ∈ G.big := by simp [PrimeGroups.big, hs]
    exact_mod_cast hQ.trans_lt (hPrimes G hG j hjB p hp)
  have Gram (k : Fin G.size → ℕ) (hk : bigSlots G k m) (j : ℤ) (χ ψ : CharacterIndex Q)
      (hχ : χ ∈ primitiveCharacters Q) (hψ : ψ ∈ primitiveCharacters Q) (hne : χ ≠ ψ) :
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ :=
    hGram G hG k hk Q h j χ ψ hQ hWidth.1 hχ hψ hne
  have hmajorPower := major_power_precision (L x) K B q P.d C₄ hExp ξExp DExp ζ
    (occupiedProductCells G a h) (occupiedProductCells G b h) Q
    hL3 hK hCharK hπ hB.le hq.le hC₄ rfl rfl rfl hQ hζ (hCells G hG a ha) (show (occupiedProductCells G b h : ℝ) ≤ L x ^ (P.d + 1 + hExp) from hCells G hG b hb)
  have hE : 0 ≤ L x ^ (-B) := Real.rpow_nonneg hLp.le _
  have hbound := show ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤ ((occupiedDyads G a).card : ℝ) * (occupiedDyads G b).card * L x ^ (-B) * tupleNorm G b f * tupleNorm G a g by
      have hdyad : ∀ j ∈ occupiedDyads G a, ∀ k ∈ occupiedDyads G b, ‖comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g)‖ ≤ L x ^ (-B) * tupleNorm G b (dyadRestriction G b k f) * tupleNorm G a (dyadRestriction G a j g) := by
            intro j hj k hk
            obtain ⟨X, _, hX⟩ := Finset.mem_image.mp hj
            obtain ⟨Y, _, hY⟩ := Finset.mem_image.mp hk
            let U := dyadScale j
            let V := dyadScale k
            have hU : L x ^ q ≤ U := by simpa only [hX, U] using hScales G hG a ha X
            have hV : L x ^ q ≤ V := by simpa only [hY, V] using hScales G hG b hb Y
            have hU1 := hS1.trans hU
            have hV1 := hS1.trans hV
            have hUp := hS.trans_le hU
            have hUV := mul_pos hUp (hS.trans_le hV)
            obtain ⟨u, r, β, hr, hcop, hrS, hθ, hβ, hβZ⟩ := scaled_dirichlet_approximation θ (U * V) S hUV hS (by
                apply (le_div_iff₀ hS).mpr
                have hm := mul_le_mul hU hV hS.le hUp.le
                nlinarith)
            have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hr
            have hf := dyadRestriction_support G b k f
            have hg := dyadRestriction_support G a j g
            by_cases hrQ : r ≤ Q
            · have hβZ' : |β| * (U * V) ≤ 2 * S := by
                apply hβZ.trans
                exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
              have hm := dyadic_major_comparison rationalFourierTask_proof (by
                  intro Q r hr hQr ψ
                  have hr_pos : 0 < r := by omega
                  have : NeZero r := ⟨by omega⟩
                  have hc_pos : 0 < ψ.conductor := Nat.pos_of_ne_zero ψ.conductor_ne_zero
                  have hc_leQ : ψ.conductor ≤ Q := le_trans (Nat.le_of_dvd hr_pos ψ.conductor_dvd_level) hQr
                  let qFin : Fin Q := ⟨ψ.conductor - 1, by omega⟩
                  have h_eq : qFin.val + 1 = ψ.conductor := by
                    grind
                  let χ₂ : DirichletCharacter ℂ (qFin.val + 1) :=
                    h_eq ▸ ψ.primitiveCharacter
                  have hPrim0 : ψ.primitiveCharacter.IsPrimitive := ψ.primitiveCharacter_isPrimitive
                  have hPrim : χ₂.IsPrimitive := by
                    grind
                  let χ : Erdos821.Blueprint.Analytic.CharacterIndex Q := ⟨qFin, χ₂⟩
                  refine ⟨χ, by
                      simp only [Erdos821.Blueprint.Analytic.primitiveCharacters, Finset.mem_filter, Finset.mem_univ, true_and]
                      grind, fun n hn => ?_⟩
                  show χ₂ _ = ψ _
                  rw [Erdos821.P4Rat.ind_apply_cast_nat_helper h_eq ψ.primitiveCharacter n, ← show ((n : ℤ) : ZMod ψ.conductor) = n by simp, ← show (n : ℤ) = (n : ZMod r) by simp]
                  exact ψ.primitiveCharacter_apply_of_isCoprime hn.isCoprime)
                G a b Q r u h ξ U V S θ β ζ δ hr hrQ hWidth.1 hWidth.2 hξ
                hU1 hV1 hS.le hθ hβZ' hδ hmajorPower.1 hMass
                (primeCap a ha) (primeCap b hb) (Gram a ha) (Gram b hb)
                (dyadRestriction G b k f) (dyadRestriction G a j g) hg hf
              exact hm.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hmajorPower.2 (tuple_norm_nonneg G b (dyadRestriction G b k f)))
                (tuple_norm_nonneg G a (dyadRestriction G a j g)))
            · have hrUV : (r : ℝ) ≤ U * V := hrS.trans (div_le_self hUV.le hS1)
              have hcost := minor_power_precision (L x) integerBilinearConstant B κ P.d U V r
                (by linarith) integerBilinearConstant_pos hIntK hB.le hκ hd.le hU hV hrR (by exact_mod_cast Nat.lt_of_not_ge hrQ) hrS (by
                    have ht := hLog G hG a b ha hb X Y r hrR
                    apply ht
                    simpa only [hX, hY, U, V] using hrUV)
              exact (dyadic_comparison_bilinear G a b Q h ξ U V (L x ^ κ) θ β ζ u r
                    (dyadRestriction G b k f) (dyadRestriction G a j g)
                    hU1 hV1 (Real.rpow_nonneg hLp.le _) hr hcop hθ hβ hWidth.1 hWidth.2 hg hf hρa hρb
                    (fun F => (hFrame G hG a ha Q h hQ hWidth.1 F).2)
                    (fun F => (hFrame G hG b hb Q h hQ hWidth.1 F).2)).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hcost.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))) (tuple_norm_nonneg G b (dyadRestriction G b k f)))
                (tuple_norm_nonneg G a (dyadRestriction G a j g)))
      rw [comparison_dyadic_partition]
      calc
        _ ≤ _ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          apply Finset.sum_le_sum
          intro k hk
          apply (hdyad j hj k hk).trans
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (dyadRestriction_norm_le G b k f) hE)
            (dyadRestriction_norm_le G a j g) (tuple_norm_nonneg G a (dyadRestriction G a j g))
            (mul_nonneg hE (tuple_norm_nonneg G b f))
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by
        calc
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (hDyads G hG a ha) (hDyads G hG b hb) (Nat.cast_nonneg _) (Real.rpow_nonneg hLp.le _)) hE
          _ = L x ^ (2 * (P.d + 1) - B) := by
            rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
            congr 1
            ring
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B]; linarith)) (tuple_norm_nonneg G b f)) (tuple_norm_nonneg G a g))
