module

public import Erdos408.Graph.Assembly
public import Erdos408.Graph.Family
public import Erdos821.P3Final.Transference
public import Erdos821.P3Rare.Proof
public import Erdos821.S34.IdealInputs

/-!
# The graph transference input

`GraphTransference` from the vendored formalization of WD (Yao Xu's
totient-fibers-lean4): WD Corollary 3.11 (`TransferencePairing`) applied to the
residual family of WD Theorem 4.1 (`IdealConstruction`).

* Given `E`, `TransferencePairing` gives the ideal saving `E_id`;
  `IdealConstruction` at `E_id` and `C₄` gives the probe bound `m`, a slot
  threshold, the pattern-mass exponent `C₁` and the kernel exponents; and
  `TransferencePairing` at `m, C₁` gives the slot threshold `J₀`. Take `J` the
  larger threshold, `γ = 1/2`, `k = 1` and `C_f = 0`.
* The groups are reindexed by `Fin n` (`FamilyBound.reindex`) and encoded as
  upstream's admissible `PrimeGroups` (`admissible`).
* The comparison patterns are the cell-character terms of the residual
  family's comparison kernels (`pairing_eq_family`). Their weights sum to at
  most `ξ⁻² Q⁴` times the pattern mass, which is `L^{C₁ + 2ξ_exp + 4q_exp}`.
* Upstream's pairing and norms are `GraphTransference`'s for endpoints of the
  position alone (`pairing_eq_sum`, `normOn_extend`, `normOn_targets`).
-/

public section

namespace Erdos408

open Filter _root_.Erdos408.Graph

open Erdos821.Blueprint.Graph (Family)

open Erdos821.Blueprint.Analytic (cell)

/-- WD Corollary 3.11, from the vendored P3 package. -/
theorem transferencePairing : Erdos821.Blueprint.Graph.TransferencePairing :=
  (show Erdos821.Blueprint.TransferenceInputs by
      have hAbs := by
          change Erdos821.Blueprint.Graph.AbsolutePhysicalBounds
          intro F m C₁
          obtain ⟨Cabs, hSchur⟩ := show ∃ Cabs : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : Erdos821.Blueprint.Graph.PrimeGroups), P.Admissible F x → ∀ A : Erdos821.Blueprint.Graph.Model F P J m, A.patternMass ≤ Erdos821.Blueprint.Graph.L x ^ C₁ → (∀ z : A.State, ∑' z', (A.physicalKernel true z z').re ≤ Erdos821.Blueprint.Graph.L x ^ Cabs) ∧ ∀ z : A.State, ∑' z', (A.physicalKernel true z' z).re ≤ Erdos821.Blueprint.Graph.L x ^ Cabs by
              classical
              obtain ⟨C, hC, hgroupBound⟩ := Erdos821.P3Core.damped_polynomial_factor_bound F.q F.vMin
                F.q_pos F.q_lt F.vMin_pos _
              let Cbar : ℝ := max 1 C
              let E : ℝ := 2 * F.C₀ * Real.log Cbar
              let C₁bar : ℝ := max C₁ 0
              let Cabs : ℝ := C₁bar + E + 1
              let x₀ : ℝ := Real.exp (Real.exp 1)
              refine ⟨Cabs, ?_⟩
              intro J
              refine ⟨x₀, ?_⟩
              intro x hx P hP A hmass
              have hL := (show 1 ≤ Real.exp 1 by simp).trans (by
                    simpa [Erdos821.Blueprint.Graph.L] using Real.log_le_log (Real.exp_pos (Real.exp 1)) hx)
              have hLpos := lt_of_lt_of_le zero_lt_one hL
              have hbound : A.patternMass * C ^ P.count ≤ Erdos821.Blueprint.Graph.L x ^ Cabs := by
                have hLpowNonneg (t : ℝ) : 0 ≤ Erdos821.Blueprint.Graph.L x ^ t := Real.rpow_nonneg hLpos.le t
                have hExp : C₁bar + E ≤ Cabs := by
                  linarith
                calc
                  A.patternMass * C ^ P.count ≤ Erdos821.Blueprint.Graph.L x ^ C₁bar * Erdos821.Blueprint.Graph.L x ^ E :=
                    mul_le_mul (hmass.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_left C₁ 0))) (by exact Erdos821.P3Core.constant_group_power_le_log_power hP hL C hC) (pow_nonneg hC.le _) (hLpowNonneg C₁bar)
                  _ = _ := (Real.rpow_add hLpos C₁bar E).symm
                  _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL hExp
              have hrow (z : A.State) :
                  ∑' z', (A.physicalKernel true z z').re ≤ Erdos821.Blueprint.Graph.L x ^ Cabs := by
                by_cases hz : P.physical (J + F.ell) z.1 z.2
                · exact (Erdos821.P3Core.physicalKernel_row_bound_of_C A x hP z.1 z.2 hz C hC hgroupBound).trans hbound
                · have hnot (π : P.Permutations (J + F.ell)) :
                      ¬ P.physical (J + F.ell) z.1 (P.act π z.2) := by
                    grind [Erdos821.P3Core.physical_act_iff]
                  have hzero (z' : A.State) : A.physicalKernel true z z' = 0 := by
                    simp [Erdos821.Blueprint.Graph.Model.physicalKernel, Erdos821.Blueprint.Graph.Model.physicalRaw, hnot]
                  simp [hzero]
                  positivity
              have hcol (z : A.State) :
                  ∑' z', (A.physicalKernel true z' z).re ≤ Erdos821.Blueprint.Graph.L x ^ Cabs := by
                by_cases hz : P.physical (J + F.ell) z.1 z.2
                · exact (show ∑' z' : A.State, (A.physicalKernel true z' (z.1, z.2)).re ≤ A.patternMass * C ^ P.count by grind [Erdos821.P3Core.physicalKernel_reverse_eq, Erdos821.P3Core.physicalKernel_row_bound_of_C, Erdos821.P3Core.reversePhysicalModel_patternMass]).trans hbound
                · have hnot (τ : P.Permutations (J + F.ell)) :
                      ¬ P.physical (J + F.ell) z.1 (P.act τ z.2) := by
                    grind [Erdos821.P3Core.physical_act_iff]
                  have hzero (z' : A.State) : A.physicalKernel true z' z = 0 := by
                    simp [Erdos821.Blueprint.Graph.Model.physicalKernel, Erdos821.Blueprint.Graph.Model.physicalRaw, hnot]
                  simp [hzero]
                  positivity
              grind
          refine ⟨Cabs, ?_⟩
          intro J
          obtain ⟨x₀, hx₀⟩ := hSchur J
          filter_upwards [Filter.eventually_ge_atTop x₀] with x hge
          intro P A hP hmass
          obtain ⟨hrow, hcol⟩ := hx₀ x hge P hP A hmass
          constructor
          · intro z
            rw [show ∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖ = ∑' z', (A.physicalKernel true z z').re by
                classical
                let S := Erdos821.P3Core.possiblePhysicalTargets A z.1
                calc
                  _ =
                      _ := by
                          exact (Finset.sum_subset (Erdos821.S2Packet.possiblePhysicalTargets_subset_neighbors A z.1) (by
                            intro z' hz' hzS
                            simp [Erdos821.P3Core.physicalKernel_zero_outside_targets A z.1 z.2 z' hzS])).symm
                  _ = _ := by
                    apply Finset.sum_congr rfl
                    intro z' hz'
                    exact Erdos821.S2Packet.physicalKernel_true_norm_eq_re A z z' hP
                  _ = _ := (show ∑' z', (A.physicalKernel true z z').re = ∑ z' ∈ S, (A.physicalKernel true z z').re by
                      apply tsum_eq_sum
                      intro z' hz'
                      simp [Erdos821.P3Core.physicalKernel_zero_outside_targets A z.1 z.2 z' hz']).symm]
            exact hrow z
          · intro z
            rw [show ∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖ = ∑' z', (A.physicalKernel true z' z).re by
                classical
                let R := Erdos821.P3Core.reversePhysicalModel A
                let S := Erdos821.P3Core.possiblePhysicalTargets R z.1
                have hzero (z' : A.State) (hz' : z' ∉ S) : A.physicalKernel true z' z = 0 := by
                  rw [Erdos821.P3Core.physicalKernel_reverse_eq A z.1 z'.1 z.2 z'.2]
                  exact Erdos821.P3Core.physicalKernel_zero_outside_targets R z.1 z.2 z' hz'
                calc
                  _ =
                      _ := by
                          exact (Finset.sum_subset (Erdos821.S2Packet.possiblePhysicalTargets_reverse_subset_neighbors A z.1) (by
                            intro z' hz' hzS
                            simp [hzero z' hzS])).symm
                  _ = _ := by
                    apply Finset.sum_congr rfl
                    intro z' hz'
                    exact Erdos821.S2Packet.physicalKernel_true_norm_eq_re A z' z hP
                  _ = _ := (show ∑' z', (A.physicalKernel true z' z).re = ∑ z' ∈ S, (A.physicalKernel true z' z).re by
                      apply tsum_eq_sum
                      intro z' hz'
                      simp [hzero z' hz']).symm]
            exact hcol z
      have h := (Erdos821.P3Final.remaining_of_rare Erdos821.S2Core.MemoryRareTask_proof)
      have hMoment := show Erdos821.Blueprint.Graph.TransferenceEstimate by
          intro F E hE
          obtain ⟨Eid, hEid, h⟩ := (Erdos821.S2Ltrans.LocalTransferenceAssemblyTask_proof ({
                  ghostParameters := Erdos821.S2Gpar.GhostAnalyticParametersTask_proof
                  emptyBoundary := h.boundary
                  nondiv := by
                      intro F C₂
                      obtain ⟨x₀, hxlarge⟩ := show ∃ x₀ : ℝ, ∀ x ≥ x₀, Erdos821.S2.L x ^ C₂ < Real.exp (Erdos821.S2.L x ^ F.c) by
                          let m : ℕ := Nat.ceil |C₂| + 1
                          obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (((Asymptotics.isLittleO_iff_nat_mul_le').1 (isLittleO_log_rpow_atTop (lt_trans (lt_trans F.a_pos F.ab) F.bc)) m).and (Filter.eventually_gt_atTop 1))
                          refine ⟨Real.exp T, ?_⟩
                          intro x hx
                          rcases hT _ (show T ≤ Erdos821.S2.L x by
                                  change T ≤ Real.log x
                                  calc
                                    T = Real.log (Real.exp T) := by simp
                                    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos T) hx) with ⟨hTbound, hTpos⟩
                          have hlogpos := Real.log_pos hTpos
                          have hLpos : 0 < Erdos821.S2.L x := by linarith
                          have hgap : C₂ * Real.log (Erdos821.S2.L x) < Erdos821.S2.L x ^ F.c := by
                            calc
                              _ ≤ _ :=
                                mul_le_mul_of_nonneg_right (le_abs_self C₂) (le_of_lt hlogpos)
                              _ < _ := mul_lt_mul_of_pos_right (show |C₂| < m by
                                  dsimp [m]
                                  calc
                                    _ ≤ (Nat.ceil |C₂| : ℝ) := Nat.le_ceil _
                                    _ < (Nat.ceil |C₂| : ℝ) + 1 := by linarith
                                    _ = _ := by simp) hlogpos
                              _ ≤ _ := show m * Real.log (Erdos821.S2.L x) ≤ Erdos821.S2.L x ^ F.c by simpa only [Real.norm_eq_abs, abs_of_pos hlogpos, abs_of_pos (Real.rpow_pos_of_pos hLpos F.c)] using hTbound
                          rw [Real.rpow_def_of_pos hLpos C₂]
                          exact Real.exp_lt_exp.mpr (by linarith)
                      refine ⟨x₀, ?_⟩
                      intro x hx P hP k hk hsize g p hdiv
                      have hAd := hP.2.2.2.2.2 g.val p.val p.property
                      rw [g.property] at hAd
                      have hpLower : Real.exp (Erdos821.S2.L x ^ F.c) ≤ p.val := hAd.1
                      have hprimeLarge : Erdos821.S2.L x ^ C₂ < (p.val : ℝ) :=
                        by grind
                      have hsize' : (|k| : ℝ) < (p.val : ℝ) := lt_of_le_of_lt hsize hprimeLarge
                      have hdivBound' : p.val ≤ (|k| : ℝ) := by exact_mod_cast Int.le_of_dvd hk ((dvd_abs _ _).2 hdiv)
                      linarith
                  absoluteEdge := Erdos821.S2Core.MemoryEdgeAbsoluteTask_proof
                  fullMemory := fun F r => (h.fullNorm F r) (Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r) h.boundary
                      (Erdos821.S2Core.MemoryEdgeAbsoluteTask_proof F r) (Erdos821.S2Core.RestoredMemoryNormTask_proof F r
                          (Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r) h.boundary
                          (Erdos821.S2Core.MemoryEdgeAbsoluteTask_proof F r) (h.rare F r) (by
                              obtain ⟨Cs, hclean⟩ := Erdos821.P3Clean.clean_projected_norm F r
                              refine ⟨Cs, ?_⟩
                              intro m C₁ J C₂ Eid hEid
                              obtain ⟨x₀, hx₀⟩ := show ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : Erdos821.Blueprint.Graph.PrimeGroups, P.Admissible F x → (0 < Erdos821.Blueprint.Graph.L x ∧ ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < Erdos821.Blueprint.Graph.baselinePrime F (Erdos821.Blueprint.Graph.N x) p.val) ∧ ∀ A : Erdos821.Blueprint.Graph.Model F P J m, A.patternMass ≤ Erdos821.Blueprint.Graph.L x ^ C₁ → (∀ theta : ℝ, Erdos821.Blueprint.Graph.NormBound P.idealMass (A.idealKernel theta) (Erdos821.Blueprint.Graph.L x ^ (-Eid))) → ∀ theta : ℝ, ∀ forward : Bool, Erdos821.Blueprint.Graph.NormBound (Erdos821.P3Clean.tiltedIdealMass F (Erdos821.Blueprint.Graph.N x)) (Erdos821.P3Clean.tiltedBannedKernel A (Erdos821.Blueprint.Graph.N x) theta forward) (2 * Erdos821.Blueprint.Graph.L x ^ (-Eid)) by
                                  have hC₀ := F.C₀_pos
                                  have hv := F.vMin_pos
                                  have hPolynomial := show 0 ≤ Erdos821.P3Clean.comparisonPolynomial F J by
                                      have hC := F.C₀_pos
                                      have hv := F.vMin_pos
                                      unfold Erdos821.P3Clean.comparisonPolynomial
                                      positivity
                                  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
                                  have hL : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Erdos821.Blueprint.Graph.L x := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
                                  have hprime := Erdos821.P3Clean.eventually_polynomial_exp F.c hc 10 1 0
                                  have hsmall := Erdos821.P3Clean.eventually_polynomial_exp F.c hc (10 * (J + F.ell) * F.C₀) 2 0
                                  have herr := Erdos821.P3Clean.eventually_polynomial_exp F.c hc (Erdos821.P3Clean.comparisonPolynomial F J) (2 + C₁) Eid
                                  have hall : ∀ᶠ x : ℝ in Filter.atTop,
                                      1 ≤ Erdos821.Blueprint.Graph.L x ∧ 10 * Erdos821.Blueprint.Graph.L x / Real.exp (Erdos821.Blueprint.Graph.L x ^ F.c) ≤ 1 ∧
                                      10 * (J + F.ell) * F.C₀ * Erdos821.Blueprint.Graph.L x ^ (2 : ℕ) / Real.exp (Erdos821.Blueprint.Graph.L x ^ F.c) ≤ 1 ∧
                                      Erdos821.P3Clean.comparisonPolynomial F J * Erdos821.Blueprint.Graph.L x ^ (2 + C₁) / Real.exp (Erdos821.Blueprint.Graph.L x ^ F.c) ≤ Erdos821.Blueprint.Graph.L x ^ (-Eid) := by
                                    filter_upwards [hL, hprime, hsmall, herr] with x hL hp hs he
                                    exact ⟨hL, by simpa only [Real.rpow_one, neg_zero, Real.rpow_zero] using hp,
                                      by simpa only [Real.rpow_two, neg_zero, Real.rpow_zero] using hs, he⟩
                                  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hall
                                  refine ⟨x₀, ?_⟩
                                  intro x hx P hP
                                  obtain ⟨hL1, hprime, hsmall, herr⟩ := hx₀ x hx
                                  have hLpos : 0 < Erdos821.Blueprint.Graph.L x := zero_lt_one.trans_le hL1
                                  let pstar := Real.exp (Erdos821.Blueprint.Graph.L x ^ F.c)
                                  let t := pstar⁻¹
                                  have hpstar : 0 < pstar := Real.exp_pos _
                                  have ht : 0 < t := inv_pos.mpr hpstar
                                  have hG := show (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * Erdos821.Blueprint.Graph.L x by
                                      rw [Erdos821.P3Clean.bigGroup_card]
                                      exact hP.2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (zero_le_one.trans hL1)) F.C₀_pos.le)
                                  have hN := show (Erdos821.Blueprint.Graph.N x : ℝ) + 1 ≤ 5 * Erdos821.Blueprint.Graph.L x by
                                      have hp : Erdos821.Blueprint.Graph.L x ^ ((52 : ℝ) / 100) ≤ Erdos821.Blueprint.Graph.L x := by
                                        simpa  using Real.rpow_le_rpow_of_exponent_le hL1
                                          (show (52 : ℝ) / 100 ≤ 1 by norm_num)
                                      have hc := (Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hL1) (52 / 100))).le
                                      unfold Erdos821.Blueprint.Graph.N Erdos821.Blueprint.Graph.R
                                      push_cast
                                      linarith
                                  have hpbound : 10 * Erdos821.Blueprint.Graph.L x ≤ pstar := by
                                    exact (div_le_one hpstar).mp hprime
                                  have hV (g : P.Group) : 0 < P.V g := F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1
                                  have hbase (g : P.BigGroup) (p : P.Prime g.val) :
                                      0 < Erdos821.Blueprint.Graph.baselinePrime F (Erdos821.Blueprint.Graph.N x) p.val ∧ 1 ≤ (Erdos821.Blueprint.Graph.baselinePrime F (Erdos821.Blueprint.Graph.N x) p.val)⁻¹ ∧
                                        (Erdos821.Blueprint.Graph.baselinePrime F (Erdos821.Blueprint.Graph.N x) p.val)⁻¹ ≤ 1 + 10 * Erdos821.Blueprint.Graph.L x * t := by
                                    have hpl := Erdos821.P3Clean.bigPrime_lower F x P hP g p
                                    have hpp : 0 < (p.val : ℝ) := hpstar.trans_le hpl
                                    obtain ⟨hb, h1, h2⟩ := Erdos821.P3Clean.baselinePrime_bounds F (Erdos821.Blueprint.Graph.N x) p.val (P.prime g.val p.val p.property).pos (by exact_mod_cast show 2 * (Erdos821.Blueprint.Graph.N x + 1) ≤ (p.val : ℝ) by linarith)
                                    have hinv : (p.val : ℝ)⁻¹ ≤ t := (inv_le_inv₀ hpp hpstar).mpr hpl
                                    have hfrac : 2 * ((Erdos821.Blueprint.Graph.N x + 1 : ℕ) : ℝ) / p.val ≤ 10 * Erdos821.Blueprint.Graph.L x * t := by
                                      have hnum : 2 * ((Erdos821.Blueprint.Graph.N x + 1 : ℕ) : ℝ) ≤ 10 * Erdos821.Blueprint.Graph.L x := by push_cast; linarith
                                      exact by simpa only [div_eq_mul_inv] using
                                        mul_le_mul hnum hinv (inv_nonneg.mpr hpp.le) (by positivity : 0 ≤ 10 * Erdos821.Blueprint.Graph.L x)
                                    grind
                                  have hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < Erdos821.Blueprint.Graph.baselinePrime F (Erdos821.Blueprint.Graph.N x) p.val :=
                                    fun g p => (hbase g p).1
                                  refine ⟨⟨hLpos, hb⟩, ?_⟩
                                  intro A hpat hideal theta forward
                                  let eps := 10 * Erdos821.Blueprint.Graph.L x * t
                                  let atom := F.vMin⁻¹ * t
                                  let q := (J + F.ell) * Fintype.card P.BigGroup
                                  let D := (1 + eps) ^ q
                                  have heps : 0 ≤ eps := by positivity
                                  have hatom0 : 0 ≤ atom := by positivity
                                  have hatom (g : P.BigGroup) (p : P.Prime g.val) : P.mu g.val p ≤ atom := by
                                    have hden : F.vMin * pstar ≤ P.V g.val * (p.val : ℝ) :=
                                      mul_le_mul (hP.2.2.2.2.1 g.val).1 (Erdos821.P3Clean.bigPrime_lower F x P hP g p)
                                        hpstar.le (hV g.val).le
                                    have hi := (inv_le_inv₀
                                      (mul_pos (hV g.val) (hpstar.trans_le (Erdos821.P3Clean.bigPrime_lower F x P hP g p)))
                                      (mul_pos F.vMin_pos hpstar)).mpr hden
                                    simpa only [Erdos821.Blueprint.Graph.PrimeGroups.mu, atom, t, mul_inv_rev, mul_comm] using hi
                                  have hqeps : q * eps ≤ 10 * (J + F.ell) * F.C₀ * Erdos821.Blueprint.Graph.L x ^ 2 * t := by
                                    have h := mul_le_mul_of_nonneg_left hG
                                      (show 0 ≤ 10 * (J + F.ell) * Erdos821.Blueprint.Graph.L x * t by positivity)
                                    grind
                                  obtain ⟨hD, hDe, hD3⟩ := Erdos821.P3Clean.density_power_error eps heps q (by grind)
                                  have hsqrt (v : Fin A.patternCount) (a b : P.BigLabels (J + F.ell)) :
                                      1 ≤ Real.sqrt (Erdos821.P3Clean.freshDensity F (Erdos821.Blueprint.Graph.N x) (A.pattern v) a) * Real.sqrt (Erdos821.P3Clean.freshDensity F (Erdos821.Blueprint.Graph.N x) (A.pattern v) b) ∧
                                        Real.sqrt (Erdos821.P3Clean.freshDensity F (Erdos821.Blueprint.Graph.N x) (A.pattern v) a) * Real.sqrt (Erdos821.P3Clean.freshDensity F (Erdos821.Blueprint.Graph.N x) (A.pattern v) b) ≤ D :=
                                    by
                                        have hmu := (fun g p => (hbase g p).2)
                                        obtain ⟨ha0, ha1⟩ := Erdos821.P3Clean.freshDensity_bounds F P (Erdos821.Blueprint.Graph.N x) (A.pattern v) eps heps hmu a
                                        obtain ⟨hb0, hb1⟩ := Erdos821.P3Clean.freshDensity_bounds F P (Erdos821.Blueprint.Graph.N x) (A.pattern v) eps heps hmu b
                                        have hsa : 1 ≤ Real.sqrt (Erdos821.P3Clean.freshDensity F (Erdos821.Blueprint.Graph.N x) (A.pattern v) a) := by
                                          simpa  using Real.sqrt_le_sqrt ha0
                                        have hsb : 1 ≤ Real.sqrt (Erdos821.P3Clean.freshDensity F (Erdos821.Blueprint.Graph.N x) (A.pattern v) b) := by
                                          simpa  using Real.sqrt_le_sqrt hb0
                                        refine ⟨by nlinarith, ?_⟩
                                        calc
                                          _ ≤ _ :=
                                            mul_le_mul (Real.sqrt_le_sqrt ha1) (Real.sqrt_le_sqrt hb1)
                                              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                                          _ = _ := Real.mul_self_sqrt (pow_nonneg (by linarith) _)
                                  let banCost := Fintype.card P.BigGroup * J * (J + F.ell) * (2 * atom)
                                  have hLsq : Erdos821.Blueprint.Graph.L x ≤ Erdos821.Blueprint.Graph.L x ^ 2 := by nlinarith
                                  have herror : (D - 1 + D * banCost) * A.patternMass ≤ Erdos821.Blueprint.Graph.L x ^ (-Eid) := by
                                    calc
                                      _ ≤ _ :=
                                        mul_le_mul (show D - 1 + D * banCost ≤ Erdos821.P3Clean.comparisonPolynomial F J * Erdos821.Blueprint.Graph.L x ^ 2 * t by
                                            have hsecond := (mul_le_mul_of_nonneg_right hD3 (show 0 ≤ banCost by
                                                dsimp [banCost]
                                                positivity)).trans (show 3 * banCost ≤ 6 * F.C₀ * J * (J + F.ell) / F.vMin * Erdos821.Blueprint.Graph.L x ^ (2 : ℕ) * t by
                                                have h := mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left hLsq F.C₀_pos.le))
                                                  (show 0 ≤ 6 * (J : ℝ) * (J + F.ell : ℕ) * F.vMin⁻¹ * t by positivity)
                                                grind)
                                            dsimp [Erdos821.P3Clean.comparisonPolynomial]
                                            grind) hpat (by
                                            rw [← Erdos821.P3Clean.sum_patternAmplitude]
                                            exact Finset.sum_nonneg (fun v _ => Erdos821.P3Clean.patternAmplitude_nonneg A v)) (by positivity)
                                      _ = _ := by
                                        rw [Real.rpow_add hLpos, Real.rpow_two]
                                        ring
                                      _ ≤ _ := herr
                                  intro s t f g
                                  exact ((Erdos821.P3Clean.normBound_tiltedBannedKernel A (Erdos821.Blueprint.Graph.N x) (Erdos821.Blueprint.Graph.L x ^ (-Eid)) D atom hD hatom0 (fun g => (hV g.val).ne') hb hatom hsqrt hideal theta forward) s t f g).trans (mul_le_mul_of_nonneg_right
                                    (mul_le_mul_of_nonneg_right (by grind) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
                              refine ⟨x₀, ?_⟩
                              intro x hx P hP A hpat _ _ hideal theta i
                              obtain ⟨⟨hL, hb⟩, hbig⟩ := hx₀ x hx P hP
                              have h := hclean x P hP hL J m _ (Erdos821.Blueprint.Graph.memoryCutoff x) A theta i
                                (2 * Erdos821.Blueprint.Graph.L x ^ (-Eid)) (by positivity) hb (hbig A hpat hideal)
                              rwa [mul_assoc, ← Real.rpow_add hL] at h)
                          (Erdos821.S2Contr.WholeEdgeContractionTask_proof F r) Erdos821.S2Core.LowRankMemoryTask_proof (h.high F r))
                      (by
                          intro Ccap Cpath E hCcap hCpath hE
                          let D : ℝ := 4 * Ccap * Real.log 2 + 5 * Cpath + 4 * E
                          have hlog2 : 0 < Real.log 2 := by positivity
                          have hDsmall : ∀ᶠ x : ℝ in Filter.atTop, D / Real.log 2 ≤ Erdos821.Blueprint.Graph.L x := Real.tendsto_log_atTop.eventually_ge_atTop (D / Real.log 2)
                          obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (show ∀ᶠ x : ℝ in Filter.atTop, ∀ cap : ℕ, (cap : ℝ) ≤ Ccap * (Erdos821.Blueprint.Graph.N x : ℝ) * Erdos821.Blueprint.Graph.T x → (2 : ℝ) ^ ((cap : ℤ) - (Erdos821.Blueprint.Graph.memoryCutoff x : ℤ)) * Erdos821.Blueprint.Graph.L x ^ (Cpath * (Erdos821.Blueprint.Graph.N x + 1 : ℕ)) ≤ Erdos821.Blueprint.Graph.L x ^ (-E * (Erdos821.Blueprint.Graph.N x : ℝ)) by
                              filter_upwards [Erdos821.S2Tail.tail_scale_bounds, hDsmall] with x hs hsD cap hcap
                              rcases hs with ⟨hLone, hTnonneg, hTle, hNT, hNplusT⟩
                              let n : ℝ := (Erdos821.Blueprint.Graph.N x : ℝ)
                              let n1 : ℝ := ((Erdos821.Blueprint.Graph.N x + 1 : ℕ) : ℝ)
                              let l : ℝ := Erdos821.Blueprint.Graph.L x
                              let t : ℝ := Erdos821.Blueprint.Graph.T x
                              have hnT : n * t ≤ 4 * l := by omega
                              have hn1T : n1 * t ≤ 5 * l := by omega
                              have hcap' : (cap : ℝ) ≤ Ccap * n * t := by omega
                              have hLpos : 0 < l := by positivity
                              have hcut : l ^ (2 : ℕ) ≤ (Erdos821.Blueprint.Graph.memoryCutoff x : ℝ) := by
                                dsimp [l, Erdos821.Blueprint.Graph.memoryCutoff]
                                exact Nat.le_ceil _
                              have hCcapLog : 0 ≤ Ccap * Real.log 2 := mul_nonneg hCcap.le hlog2.le
                              have hE : 0 ≤ E := hE.le
                              have htermCap : Ccap * n * t * Real.log 2 ≤ 4 * Ccap * Real.log 2 * l := by
                                calc
                                  Ccap * n * t * Real.log 2 = Ccap * Real.log 2 * (n * t) := by ring
                                  _ ≤ Ccap * Real.log 2 * (4 * l) :=
                                    mul_le_mul_of_nonneg_left hnT hCcapLog
                                  _ = 4 * Ccap * Real.log 2 * l := by ring
                              have htermPath : Cpath * n1 * t ≤ 5 * Cpath * l := by
                                calc
                                  Cpath * n1 * t = Cpath * (n1 * t) := by ring
                                  _ ≤ Cpath * (5 * l) := mul_le_mul_of_nonneg_left hn1T hCpath
                                  _ = 5 * Cpath * l := by ring
                              have htermE : E * n * t ≤ 4 * E * l := by
                                calc
                                  E * n * t = E * (n * t) := by ring
                                  _ ≤ E * (4 * l) := mul_le_mul_of_nonneg_left hnT hE
                                  _ = 4 * E * l := by ring
                              have hsum : Ccap * n * t * Real.log 2 + Cpath * n1 * t + E * n * t ≤ D * l := by
                                linarith
                              have hcapLog : (cap : ℝ) * Real.log 2 ≤ Ccap * n * t * Real.log 2 :=
                                mul_le_mul_of_nonneg_right hcap' hlog2.le
                              have hcutLog : l ^ (2 : ℕ) * Real.log 2 ≤
                                  (Erdos821.Blueprint.Graph.memoryCutoff x : ℝ) * Real.log 2 :=
                                mul_le_mul_of_nonneg_right hcut hlog2.le
                              have hDle : D ≤ Real.log 2 * l := by
                                calc
                                  D ≤ l * Real.log 2 := (div_le_iff₀ hlog2).mp (by omega)
                                  _ = Real.log 2 * l := by ring
                              have hDmul : D * l ≤ l ^ (2 : ℕ) * Real.log 2 := by
                                calc
                                  D * l ≤ Real.log 2 * l * l := mul_le_mul_of_nonneg_right hDle hLpos.le
                                  _ = l ^ (2 : ℕ) * Real.log 2 := by ring
                              have hExponent :
                                  (((cap : ℤ) - (Erdos821.Blueprint.Graph.memoryCutoff x : ℤ) : ℤ) : ℝ) * Real.log 2 +
                                    Cpath * n1 * t + E * n * t ≤ 0 := by
                                have hcast : (((cap : ℤ) - (Erdos821.Blueprint.Graph.memoryCutoff x : ℤ) : ℤ) : ℝ) =
                                    (cap : ℝ) - (Erdos821.Blueprint.Graph.memoryCutoff x : ℝ) := by simp
                                calc
                                  _ = ((cap : ℝ) - (Erdos821.Blueprint.Graph.memoryCutoff x : ℝ)) * Real.log 2 +
                                        Cpath * n1 * t + E * n * t := by simp
                                  _ ≤ Ccap * n * t * Real.log 2 + Cpath * n1 * t + E * n * t -
                                        l ^ (2 : ℕ) * Real.log 2 := by nlinarith
                                  _ ≤ D * l - l ^ (2 : ℕ) * Real.log 2 := by linarith
                                  _ ≤ 0 := sub_nonpos.mpr hDmul
                              have hBase : (2 : ℝ) ^ ((cap : ℤ) - (Erdos821.Blueprint.Graph.memoryCutoff x : ℤ)) =
                                  Real.exp (Real.log 2 *
                                    (((cap : ℤ) - (Erdos821.Blueprint.Graph.memoryCutoff x : ℤ) : ℤ) : ℝ)) := by
                                rw [← Real.rpow_intCast (2 : ℝ) ((cap : ℤ) - (Erdos821.Blueprint.Graph.memoryCutoff x : ℤ))]
                                exact Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _
                              have hPowL (a : ℝ) : l ^ a = Real.exp (Real.log l * a) :=
                                Real.rpow_def_of_pos hLpos a
                              rw [hBase, hPowL, hPowL, ← Real.exp_add]
                              apply Real.exp_le_exp.mpr
                              rw [show Real.log l = t by rfl]
                              linarith)
                          exact ⟨x₀, fun x hx cap hcap => hx₀ x hx cap hcap⟩)
                  structureProofs := (⟨Erdos821.S2Core.SpanEdgeMemoryTask_proof, by
                        intro F P J m n A Q S hQ hS hk y
                        let H := Q.reconstructedHistory S hS y
                        let B := Erdos821.P3Birth.MemoryHistory.birthCutoff H
                        rw [H.distinctBirths_iff_addresses B (by exact Erdos821.P3Birth.MemoryHistory.birthCutoff_truncated H)]
                        exact Erdos821.P3Birth.performed_address_value_injective Q S hQ hS hk y B, by
                        intro hAnchor F P J m n A H hH hd
                        refine ⟨H.lifeAssignment, H.lifeAssignment_lifespanValid hH hd hAnchor, ?_⟩
                        intro i g
                        exact ⟨H.memoryBefore_lifecycle_eq hH hd hAnchor i g,
                          H.memoryAfter_lifecycle_eq hH hd hAnchor i g⟩,
                      Erdos821.S2Core.HistoryAnchorTask_proof, h.reconstruction⟩)
                  ghostWeights := Erdos821.P3Gw.SpanGhostWeightTask_proof
                  markWeights := Erdos821.P3Mark.SpanMarkWeightTask_proof
                  spanSum := (by
                      intro F P J m n A Q g p hbase
                      grind [Erdos821.P3Sum.inactive_span_sum, Erdos821.P3Sum.active_span_sum_formula])
                  residues := h.residues
                  physicalPaths := h.physicalPaths
                  absoluteRoot := h.absoluteRoot
                  crt := h.crt })) F E hE
          refine ⟨Eid, hEid, ?_⟩
          intro m C₁
          obtain ⟨J₀, hJ⟩ := h m C₁
          refine ⟨J₀, ?_⟩
          intro J hJJ gamma C₂ hgamma _
          obtain ⟨x₀, hx⟩ := hJ J hJJ C₂ gamma hgamma
          filter_upwards [Filter.eventually_ge_atTop x₀] with x hxx
          intro P A hP hmass hk hkBound hIdeal X hXlo hXhi
          simpa [Erdos821.Blueprint.Graph.Model.averageMoment, Erdos821.Blueprint.Graph.Model.averagedMoment, Erdos821.Blueprint.Graph.R, Erdos821.Blueprint.Graph.N, Erdos821.Blueprint.Graph.dyad, show (52 : ℝ) / 100 = 0.52 by norm_num,
            div_eq_mul_inv, mul_comm] using hx x hxx P hP A hmass (abs_pos.mpr hk) (by omega) hIdeal X hXlo hXhi
      exact ⟨hAbs, hMoment, Erdos821.S2Core.PairingFromMomentTask_proof hAbs hMoment⟩).pairing

/-- WD Theorem 4.1, from the vendored P4 package. -/
theorem idealConstruction : Erdos821.Blueprint.Graph.IdealConstruction :=
  (show Erdos821.Blueprint.IdealInputs from ⟨Erdos821.S34Core.comparisonEstimate_proof, (show Erdos821.P4Probe.SymmetricProbeTask by
            intro hc F E C₄ hE hC₄
            obtain ⟨m, hm, hbpos, hb1, hblog⟩ :=
              show ∃ m : ℕ, 1 ≤ m ∧ 0 < Erdos821.P4Probe.probeBeta F.ell m ∧ Erdos821.P4Probe.probeBeta F.ell m < 1 ∧ F.c₀ / 6 * Real.log (Erdos821.P4Probe.probeBeta F.ell m) ≤ -(E + 2) by
                  have hell := F.ell_pos
                  have hc₀ := F.c₀_pos
                  let delta := Real.exp (-6 * (E + 2) / F.c₀)
                  have hd : 0 < delta := Real.exp_pos _
                  have hd1 : delta < 1 := by
                    apply Real.exp_lt_one_iff.mpr
                    exact div_neg_of_neg_of_pos (by nlinarith) hc₀
                  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2 * (F.ell : ℝ) ^ F.ell / delta))
                  have hm1 : 1 < (m : ℝ) := by grind
                  have hmpos : 0 < (m : ℝ) := by linarith
                  have hmn : 1 ≤ m := by exact_mod_cast hm1.le
                  have hp : 0 < Erdos821.P4Probe.probeBeta F.ell m := by
                    unfold Erdos821.P4Probe.probeBeta
                    positivity
                  have hbd : Erdos821.P4Probe.probeBeta F.ell m < delta := by
                    have hpow : (m : ℝ) ≤ (m : ℝ) ^ F.ell := le_self_pow₀ hm1.le (by omega)
                    have hfrac : 2 * (F.ell : ℝ) ^ F.ell / delta < (m : ℝ) :=
                      by grind
                    have hnum : 2 * (F.ell : ℝ) ^ F.ell < delta * (m : ℝ) :=
                      by simpa only [mul_comm] using (div_lt_iff₀ hd).mp hfrac
                    unfold Erdos821.P4Probe.probeBeta
                    apply (div_lt_iff₀ (pow_pos hmpos F.ell)).mpr
                    nlinarith
                  refine ⟨m, hmn, hp, hbd.trans hd1, ?_⟩
                  calc
                    _ ≤ _ :=
                      mul_le_mul_of_nonneg_left (by
                          have := Real.log_le_log hp hbd.le
                          simpa only [delta, Real.log_exp] using this) (by positivity)
                    _ = _ := by field_simp
            let A : ℝ := E + 2 + (m : ℝ) * F.C₀ * Real.log 3
            have hC₀ : 0 < F.C₀ := F.C₀_pos
            have hA : 0 < A := by
              positivity
            obtain ⟨q, h, ξ, hq, hh, hξ, hcomp⟩ :=
              show ∃ qexp hexp ξexp : ℝ, 0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ P : Erdos821.Blueprint.Graph.PrimeGroups, P.Admissible F x → Erdos821.Blueprint.Graph.intervalBigGroups P → ∀ ζ : ℝ, |ζ| ≤ Erdos821.Blueprint.Graph.L x ^ C₄ → Erdos821.P4Probe.LocalComparison P m ⌊Erdos821.Blueprint.Graph.L x ^ qexp⌋₊ (Erdos821.Blueprint.Graph.L x ^ (-hexp)) (Erdos821.Blueprint.Graph.L x ^ (-ξexp)) ζ (Erdos821.Blueprint.Graph.L x ^ (-A)) by
                  obtain ⟨q, h, ξ, hq, hh, hξ, he⟩ := hc _ m A C₄ hA hC₄
                  refine ⟨q, h, ξ, hq, hh, hξ, ?_⟩
                  filter_upwards [he] with x hx
                  intro P hP hint ζ hζ a b ha hb α f g
                  exact hx _ (show Erdos821.Blueprint.Analytic.Admissible (Erdos821.P4Probe.analyticGeometry F) x (Erdos821.P4Probe.analyticGroups P) by
                      unfold Erdos821.Blueprint.Analytic.Admissible
                      dsimp only [Erdos821.P4Probe.analyticGroups, Erdos821.P4Probe.analyticGeometry, Erdos821.Blueprint.Analytic.PrimeGroups.big]
                      have hbig : Finset.univ \ P.smallGroups = P.bigGroups := by
                          change Finset.univ \ P.smallGroups = P.bigGroups
                          ext g
                          simp only [Erdos821.Blueprint.Graph.PrimeGroups.smallGroups, Erdos821.Blueprint.Graph.PrimeGroups.bigGroups,
                            Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
                          simp
                      rw [hbig]
                      refine ⟨⟨hP.1, hP.2.1⟩, ⟨hP.2.2.1, hP.2.2.2.1⟩, ?_, ?_, ?_⟩
                      · intro g
                        change F.vMin ≤ ∑ p ∈ P.primes g, 1 / (p : ℝ) ∧
                          ∑ p ∈ P.primes g, 1 / (p : ℝ) ≤ max F.vMin F.vMax
                        simp only [one_div]
                        exact ⟨(hP.2.2.2.2.1 g).1,
                          (hP.2.2.2.2.1 g).2.trans (le_max_right F.vMin F.vMax)⟩
                      · intro g p hp
                        change if g ∈ P.smallGroups then
                          Real.exp (Erdos821.Blueprint.Graph.L x ^ F.a) ≤ p ∧ p ≤ Real.exp (Erdos821.Blueprint.Graph.L x ^ F.b)
                          else Real.exp (Erdos821.Blueprint.Graph.L x ^ F.c) ≤ p ∧ p ≤ Real.exp (Erdos821.Blueprint.Graph.L x ^ F.d)
                        have h := hP.2.2.2.2.2 g p hp
                        have hsmall : g ∈ P.smallGroups ↔ P.big g = false := Finset.mem_filter.trans (by simp)
                        grind
                      · intro g hg
                        exact hint ⟨g, (Finset.mem_filter.mp hg).2⟩) a b ha hb
                    α ζ f g hζ
            let J₀ := m + (m + F.ell) * (m + F.ell - 1)
            let C₁ : ℝ := (m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ + 1
            refine ⟨m, J₀, C₁, q, h, ξ, hq, hh, hξ, ?_⟩
            intro J hJ
            have hmJ : m ≤ J := by omega
            have hlarge : (m + F.ell) * (m + F.ell - 1) ≤ J + F.ell := by
              omega
            filter_upwards [hcomp, show ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ Erdos821.Blueprint.Graph.L x ∧ ∀ P : Erdos821.Blueprint.Graph.PrimeGroups, P.Admissible F x → 3 ≤ Fintype.card P.BigGroup ∧ (∀ g, 0 < P.V g) ∧ (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * Erdos821.Blueprint.Graph.T x by
                have hL := Real.tendsto_log_atTop
                filter_upwards [hL.eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop (3 / F.c₀)] with x hx htx
                refine ⟨hx, ?_⟩
                intro P hP
                exact ⟨by exact_mod_cast (show (3 : ℝ) ≤ (Fintype.card P.BigGroup : ℝ) by
                    rw [Erdos821.P4Probe.bigGroup_card]
                    calc
                      _ = F.c₀ * (3 / F.c₀) := by field_simp [F.c₀_pos.ne']
                      _ ≤ F.c₀ * Erdos821.Blueprint.Graph.T x := mul_le_mul_of_nonneg_left htx F.c₀_pos.le
                      _ ≤ _ := hP.2.2.1),
                  fun g => F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1,
                  by simpa  using hP.2.2.2.1⟩] with x hx hbounds
            intro P hP hint
            obtain ⟨hn, hv, hnupper⟩ := hbounds.2 P hP
            obtain ⟨block, hblock⟩ := show ∃ block : P.BigGroup → Bool, ∀ side : Bool, (Fintype.card P.BigGroup : ℝ) / 3 ≤ ((Finset.univ.filter (fun g => block g = side)).card : ℝ) by
                obtain ⟨block, hfalse, htrue⟩ := show ∃ block : P.BigGroup → Bool, (Finset.univ.filter (fun g => block g = false)).card = Fintype.card P.BigGroup / 2 ∧ (Finset.univ.filter (fun g => block g = true)).card = Fintype.card P.BigGroup - Fintype.card P.BigGroup / 2 by
                    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
                      (s := (Finset.univ : Finset P.BigGroup))
                      (show Fintype.card P.BigGroup / 2 ≤ Finset.univ.card by simp; omega)
                    let block : P.BigGroup → Bool := fun g => if g ∈ s then false else true
                    have htrue : Finset.univ.filter (fun g => block g = true) = Finset.univ \ s := by
                      grind
                    exact ⟨block, show Finset.univ.filter (fun g => block g = false) = s by grind ▸ hcard, by grind⟩
                refine ⟨block, ?_⟩
                intro side
                cases side
                · rw [hfalse]
                  have h : Fintype.card P.BigGroup ≤ 3 * (Fintype.card P.BigGroup / 2) := by omega
                  have h' : (Fintype.card P.BigGroup : ℝ) ≤ 3 * (Fintype.card P.BigGroup / 2 : ℕ) := by exact_mod_cast h
                  linarith
                · rw [htrue]
                  have h : Fintype.card P.BigGroup ≤ 3 * (Fintype.card P.BigGroup - Fintype.card P.BigGroup / 2) := by omega
                  have h' : (Fintype.card P.BigGroup : ℝ) ≤ 3 * (Fintype.card P.BigGroup - Fintype.card P.BigGroup / 2 : ℕ) := by exact_mod_cast h
                  linarith
            let B := Erdos821.P4Probe.probeFamily F P J m hmJ block ⌊Erdos821.Blueprint.Graph.L x ^ q⌋₊ (Erdos821.Blueprint.Graph.L x ^ (-h)) (Erdos821.Blueprint.Graph.L x ^ (-ξ))
            refine ⟨B, Erdos821.P4Probe.probeFamily_residual F P J m hmJ block _ _ _, ?_, ?_⟩
            · have hp : 0 < Erdos821.Blueprint.Graph.L x := by linarith
              have hL1 : 1 ≤ Erdos821.Blueprint.Graph.L x := by linarith
              have hC₀ : 0 < F.C₀ := F.C₀_pos
              calc
                _ ≤ _ := Erdos821.P4Probe.probeFamily_patternMass_le F P J m hmJ block ⌊Erdos821.Blueprint.Graph.L x ^ q⌋₊
                          (Erdos821.Blueprint.Graph.L x ^ (-h)) (Erdos821.Blueprint.Graph.L x ^ (-ξ)) (Real.rpow_pos_of_pos hp _)
                _ ≤ _ :=
                  mul_le_mul (add_le_add (Erdos821.P4Probe.probe_power_le 2 F.C₀ m (Fintype.card P.BigGroup) (Erdos821.Blueprint.Graph.L x)
                        (by norm_num) hL1 hnupper) le_rfl) (show max 1 ((((⌊ Erdos821.Blueprint.Graph.L x ^ q⌋₊ : ℕ) : ℝ) ^ 2 / Erdos821.Blueprint.Graph.L x ^ (-ξ)) ^ 2) ≤ Erdos821.Blueprint.Graph.L x ^ (4 * q + 2 * ξ) by
                            have hp := lt_of_lt_of_le zero_lt_one hL1
                            have hb : ((⌊ Erdos821.Blueprint.Graph.L x ^ q⌋₊ : ℕ) ^ 2 / Erdos821.Blueprint.Graph.L x ^ (-ξ)) ^ 2 ≤
                                ((Erdos821.Blueprint.Graph.L x ^ q) ^ 2 / Erdos821.Blueprint.Graph.L x ^ (-ξ)) ^ 2 :=
                              pow_le_pow_left₀ (by positivity)
                                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hp.le _)) 2)
                                  (Real.rpow_nonneg hp.le _)) 2
                            have he : ((Erdos821.Blueprint.Graph.L x ^ q) ^ 2 / Erdos821.Blueprint.Graph.L x ^ (-ξ)) ^ 2 =
                                Erdos821.Blueprint.Graph.L x ^ (4 * q + 2 * ξ) := by
                              rw [← Real.rpow_natCast (Erdos821.Blueprint.Graph.L x ^ q) 2, ← Real.rpow_mul hp.le,
                                ← Real.rpow_sub hp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le]
                              ring
                            apply max_le
                            · exact Real.one_le_rpow hL1 (by positivity)
                            linarith)
                    (le_trans zero_le_one (le_max_left ..))
                    (by positivity)
                _ ≤ 2 * Erdos821.Blueprint.Graph.L x ^ (m * F.C₀ * Real.log 2) *
                    Erdos821.Blueprint.Graph.L x ^ (4 * q + 2 * ξ) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
                  have hone : 1 ≤ Erdos821.Blueprint.Graph.L x ^ (m * F.C₀ * Real.log 2) :=
                    Real.one_le_rpow hL1 (mul_nonneg (by positivity)
                      (Real.log_nonneg (by norm_num)))
                  linarith
                _ = _ := by
                  rw [mul_assoc, ← Real.rpow_add hp]
                  congr 2
                  ring
                _ ≤ Erdos821.Blueprint.Graph.L x * Erdos821.Blueprint.Graph.L x ^ (m * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) :=
                  mul_le_mul_of_nonneg_right hbounds.1 (Real.rpow_nonneg hp.le _)
                _ = _ := by
                  rw [Real.rpow_add hp (m * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) 1,
                    Real.rpow_one]
                  ring
            · intro θ ζ hζ
              have hB := Erdos821.P4Probe.FiniteProbeCancellationTask_proof (by
                  intro s J ell m α _ w block f hw hsum hm hell hmJ hM hsym
                  let E : Finset (Erdos821.P4Probe.RowSite s (J + ell)) → ℝ := fun S =>
                    Erdos821.P4Probe.productSqNorm (Erdos821.P4Probe.flatWeight w)
                      (Erdos821.P4Probe.productAnova (Erdos821.P4Probe.flatWeight w) Finset.univ S (fun y => f (Erdos821.P4Probe.flattenRows.symm y)))
                  have hc := Erdos821.P4Probe.ProbeCountingTask_proof s J ell m block E hm hell hmJ hM (fun S =>
                        Erdos821.P4Probe.productSqNorm_nonneg (Erdos821.P4Probe.flatWeight w) (fun z a => hw z.1 a) _) (Erdos821.P4Probe.RowAnovaInvariantTask_proof s (J + ell) α w f hsym)
                  dsimp only at hc ⊢
                  rw [Erdos821.P4Probe.flat_fullProbe_energy w hsum]
                  have ht : ∑ S ∈ Finset.univ.powerset, E S =
                      Erdos821.P4Probe.sampleSqNorm w f := by
                    rw [show ∑ S ∈ Finset.univ.powerset, E S =
                      Erdos821.P4Probe.productSqNorm (Erdos821.P4Probe.flatWeight w) (fun y => f _) from
                        Erdos821.P4Probe.productAnova_energy (Erdos821.P4Probe.flatWeight w) (fun z => hsum z.1) Finset.univ _, Erdos821.P4Probe.flatSqNorm_eq]
                  grind) F P J m hmJ block ⌊Erdos821.Blueprint.Graph.L x ^ q⌋₊
                (Erdos821.Blueprint.Graph.L x ^ (-h)) (Erdos821.Blueprint.Graph.L x ^ (-ξ)) θ ζ (Erdos821.Blueprint.Graph.L x ^ (-A)) hv hm hlarge
                (Real.rpow_nonneg (by linarith) _) (hx P hP hint ζ hζ)
              apply Erdos821.P4Probe.normBound_mono _ _ hB
              have hfull (side : Bool) :
                  Real.sqrt (Erdos821.P4Probe.probeBeta F.ell m ^
                    (Finset.univ.filter (fun g : P.BigGroup => block g = side)).card) ≤
                  Erdos821.Blueprint.Graph.L x ^ (-(E + 2)) := by
                apply Erdos821.P4Probe.sqrt_beta_power_le _ F.c₀ E _ _ hbpos hb1
                  (by linarith) hblog
                calc
                  _ ≤ (Fintype.card P.BigGroup : ℝ) / 3 := by
                    apply div_le_div_of_nonneg_right _ (by norm_num)
                    simpa only [Erdos821.P4Probe.bigGroup_card, Erdos821.Blueprint.Graph.T] using hP.2.2.1
                  _ ≤ _ := hblock side
              exact (add_le_add (add_le_add (hfull false) (hfull true)) (show 3 ^ (m * Fintype.card P.BigGroup) * Erdos821.Blueprint.Graph.L x ^ (-A) ≤ Erdos821.Blueprint.Graph.L x ^ (-(E + 2)) by
                      calc
                        _ ≤ _ :=
                          mul_le_mul_of_nonneg_right (Erdos821.P4Probe.probe_power_le 3 F.C₀ m (Fintype.card P.BigGroup) (Erdos821.Blueprint.Graph.L x)
                                (by norm_num) (by linarith) hnupper) (Real.rpow_nonneg (by grind) _)
                        _ = _ := by
                          rw [← Real.rpow_add (by grind)]
                          grind)).trans (by
                convert show 3 * Erdos821.Blueprint.Graph.L x ^ (-(E + 2)) ≤ Erdos821.Blueprint.Graph.L x ^ (-E) by
                    have hp : 0 < Erdos821.Blueprint.Graph.L x := by linarith
                    calc
                      _ ≤ _ :=
                        mul_le_mul_of_nonneg_right (show 3 ≤ Erdos821.Blueprint.Graph.L x ^ 2 by nlinarith) (Real.rpow_nonneg hp.le _)
                      _ = Erdos821.Blueprint.Graph.L x ^ (-E) := by
                        rw [← Real.rpow_natCast, ← Real.rpow_add hp]
                        congr 1
                        norm_num using 1; ring)) Erdos821.S34Core.comparisonEstimate_proof⟩).construction

/-- `√(L^{2C}) = L^C`. -/
private lemma sqrt_rpow_two_mul {L } (hL : 0 ≤ L) (C : ℝ) :
    Real.sqrt (L ^ (2 * C)) = L ^ C := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL]
  ring_nf

/-- The graph transference input (PD Propositions 6.2 and 6.3). -/
theorem graphTransference : GraphTransference := by
  intro q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo E C₃ C₄
  obtain ⟨Eid, hEid, hTP⟩ := transferencePairing (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo)
    (max E 1) (lt_max_of_lt_right one_pos)
  obtain ⟨m, J₀', C₁, qexp, hexp, ξexp, -, hhexp, -, hIC⟩ :=
    idealConstruction (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) Eid (max C₄ 0) hEid
      (le_max_right _ _)
  obtain ⟨J₀, hJ₀⟩ := hTP m C₁
  obtain ⟨K, hK, hev⟩ := hJ₀ (max J₀ J₀') (le_max_left _ _) (1 / 2) 1 C₃ 0 (by norm_num)
    one_pos
  refine ⟨m, max J₀ J₀', C₁ + 2 * ξexp + 4 * qexp, K, ?_⟩
  filter_upwards [hev, hIC (max J₀ J₀') (le_max_right _ _), eventually_ge_atTop (Real.exp 1)]
    with x hTPx hICx hx
  intro ι _ _ P big hdisj hs₁ hs₂ hb₁ hb₂ hV hsmall hbig hint
  show FamilyBound q₀ m (max J₀ J₀') (C₁ + 2 * ξexp + 4 * qexp) K E C₃ C₄ x P big
  refine FamilyBound.reindex (Fintype.equivFin ι) ?_
  -- the scales
  have hL := (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx)).mpr hx
  have hL₀ : 0 < Real.log x := one_pos.trans_le hL
  have hT : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  -- the reindexed groups
  set e := Fintype.equivFin ι
  have hmem : ∀ k, k ∈ big.map e.toEmbedding ↔ e.symm k ∈ big := by simp
  have hcard : (big.map e.toEmbedding).card = big.card := Finset.card_map _
  have hcard' : (Finset.univ \ big.map e.toEmbedding).card = (Finset.univ \ big).card := by
    rw [Finset.card_univ_sdiff, Finset.card_univ_sdiff, hcard, Fintype.card_fin]
  have hprime : ∀ k p, p ∈ P (e.symm k) → p.Prime := fun k p hp => by
    by_cases hk : e.symm k ∈ big
    · exact (mem_primesIcc (hbig _ hk hp)).1
    · exact (mem_primesIcc (hsmall _ hk hp)).1
  have hdisj' : ∀ k k', k ≠ k' → Disjoint (P (e.symm k)) (P _) :=
    fun k k' hkk' => hdisj _ _ (e.symm.injective.ne hkk')
  set G := primeGroups (fun k => P (e.symm k)) (big.map e.toEmbedding) hprime hdisj'
  have hadm := show (primeGroups (fun g => P (e.symm g)) (Finset.map e.toEmbedding big) hprime hdisj').Admissible (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) x by
      have hs₁ : c₀ * Real.log (Real.log x) ≤ (Finset.univ \ Finset.map e.toEmbedding big).card := (by rwa [hcard'])
      have hs₂ : ((Finset.univ \ Finset.map e.toEmbedding big).card : ℝ) ≤ C₀ * Real.log (Real.log x) := (by rwa [hcard'])
      have hb₁ : c₀ * Real.log (Real.log x) ≤ (Finset.map e.toEmbedding big).card := (by rwa [hcard])
      have hb₂ : ((Finset.map e.toEmbedding big).card : ℝ) ≤ C₀ * Real.log (Real.log x) := (by rwa [hcard])
      have hV := (fun k => hV (e.symm k))
      have hsmall : ∀ g ∉ Finset.map e.toEmbedding big, (fun g => P (e.symm g)) g ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ))) (Real.exp (Real.log x ^ (0.36 : ℝ))) := (fun k hk => hsmall _ (by rwa [← hmem]))
      have hbig : ∀ g ∈ Finset.map e.toEmbedding big, (fun g => P (e.symm g)) g ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ))) (Real.exp (Real.log x ^ (0.46 : ℝ))) := (fun k hk => hbig _ (by rwa [← hmem]))
      have hC : C₀ * Real.log (Real.log x) ≤ max C₀ 1 * Real.log (Real.log x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hT
      refine ⟨?_, ?_, ?_, ?_, fun g => ?_, fun g p hp => ?_⟩
      · rwa [smallGroups_primeGroups]
      · rw [smallGroups_primeGroups]; exact hs₂.trans hC
      · rwa [bigGroups_primeGroups]
      · rw [bigGroups_primeGroups]; exact hb₂.trans hC
      · rw [V_primeGroups]
        grind
      · by_cases hg : g ∈ Finset.map e.toEmbedding big
        · rw [ite_eq_left (decide_eq_true hg)]
          exact (mem_primesIcc (hbig g hg hp)).2
        · rw [ite_eq_right (by simpa using hg)]
          exact (mem_primesIcc (hsmall g hg hp)).2
  have hGV : ∀ g, G.V g ≠ 0 := fun g => by
    rw [V_primeGroups]
    exact (hvlo.trans_le (hV (e.symm g)).1).ne'
  -- the residual family
  obtain ⟨B, ⟨raw, block, hraw, hraw', hcomp⟩, hmass, hnorm⟩ := hICx G hadm (show Erdos821.Blueprint.Graph.intervalBigGroups (primeGroups (fun g => P (e.symm g)) (Finset.map e.toEmbedding big) hprime hdisj') by
      rintro ⟨g, hg⟩
      obtain ⟨y, z, hyz⟩ := (fun k hk => hint _ ((hmem k).mp hk)) g (by grind)
      exact ⟨y, z, fun p => by simp only [hyz]; exact mem_primesIcc_iff⟩)
  set Q := ⌊Real.log x ^ qexp⌋₊
  set w := Real.log x ^ (-hexp)
  set ξ := Real.log x ^ (-ξexp) with hξdef
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hL₀ _
  have hw₀ : 0 < w := Real.rpow_pos_of_pos hL₀ _
  have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hhexp.le)
  have hcoef := fun v hv => (hcomp v hv).2.2
  have hpt : ∀ ν, (famPoint B raw block Q w ξ ν).1 ≠ raw := fun ν =>
    Finset.ne_of_mem_erase (Finset.mem_sigma.mp ((famIndex B raw block Q w ξ).equivFin.symm
      ν).property).1
  have hside : ∀ (g : G.BigGroup) (ν : Fin (famIndex B raw block Q w ξ).card) (s : Bool),
      block g = s →
        blockSlots (B.pattern (famPoint B raw block Q w ξ ν).1) block s g.val =
          (B.pattern (famPoint B raw block Q w ξ ν).1).changed g.val := fun g ν s hs => by
    simp [blockSlots, side, g.property, hs]
  refine ⟨(famIndex B raw block Q w ξ).card,
    fun ν => blockSlots (B.pattern (famPoint B raw block Q w ξ ν).1) block false,
    fun ν => blockSlots (B.pattern (famPoint B raw block Q w ξ ν).1) block true,
    fun ν => termWeight (B.pattern (famPoint B raw block Q w ξ ν).1) block w
      (famPoint B raw block Q w ξ ν).2,
    fun ν => cellTest w (famPoint B raw block Q w ξ ν).2.1 (famPoint B raw block Q w ξ ν).2.2.1,
    fun ν => cellTest w (famPoint B raw block Q w ξ ν).2.2.2.1
      (famPoint B raw block Q w ξ ν).2.2.2.2,
    fun ν => cellMark w (famPoint B raw block Q w ξ ν).2.1 (famPoint B raw block Q w ξ ν).2.2.1,
    fun ν => cellMark w (famPoint B raw block Q w ξ ν).2.2.2.1
      (famPoint B raw block Q w ξ ν).2.2.2.2,
    fun ν => Real.exp ((famPoint B raw block Q w ξ ν).2.1 * w),
    fun ν => Real.exp ((famPoint B raw block Q w ξ ν).2.2.2.1 * w),
    fun ν g => ?_, fun ν g hg => ?_, fun ν => ?_, fun ν n => ?_, fun ν n hn => ?_,
    fun ν n hn => ?_, ?_, ?_⟩
  · -- disjoint blocks of at most `m` changed slots
    obtain ⟨h₁, h₂⟩ := blockSlots_disjoint_union (B.pattern (famPoint B raw block Q w ξ ν).1)
      block g
    exact ⟨h₁, h₂ ▸ (B.pattern _).bound g⟩
  · -- no changed slots in small groups
    have : (B.pattern (famPoint B raw block Q w ξ ν).1).changed g = ∅ :=
      (B.pattern _).small g (by simpa [G, primeGroups] using hg)
    simp [blockSlots, this]
  · -- both blocks are changed
    obtain ⟨g, hg, hg'⟩ := (hcomp _ (hpt ν)).2.1 false
    obtain ⟨g', hg₂, hg₂'⟩ := (hcomp _ (hpt ν)).2.1 true
    exact ⟨⟨g.val, by beta_reduce; rwa [hside g ν false hg]⟩,
      ⟨g'.val, by beta_reduce; rwa [hside g' ν true hg₂]⟩⟩
  · exact ⟨norm_cellTest_le _ _ _ _, norm_cellTest_le _ _ _ _, norm_cellMark_le _ _ _ _,
      norm_cellMark_le _ _ _ _⟩
  · -- the auxiliary tests live in log cells
    by_cases hc : 0 < n ∧ cell w n = (famPoint B raw block Q w ξ ν).2.1
    · exact mem_cell hw₀ hw₁ hc.1 hc.2
    · exact absurd (ite_eq_right hc) hn
  · by_cases hc : 0 < n ∧ cell w n = (famPoint B raw block Q w ξ ν).2.2.2.1
    · exact mem_cell hw₀ hw₁ hc.1 hc.2
    · exact absurd (ite_eq_right hc) hn
  · -- the term weights
    refine (show ∑ ν, ‖termWeight (B.pattern (famPoint B raw block Q (Erdos821.Blueprint.Graph.L x ^ (-hexp)) ξ ν).1) block (Erdos821.Blueprint.Graph.L x ^ (-hexp)) (famPoint B raw block Q (Erdos821.Blueprint.Graph.L x ^ (-hexp)) ξ ν).2‖ ≤ ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 * (B.model 1 0).patternMass by
        have hne : ∀ v, v ≠ raw → ∃ g, ((B.pattern v).changed g).Nonempty := (fun v hv => by
                obtain ⟨g, -, hg⟩ := (hcomp v hv).2.1 false
                exact ⟨g.val, hg⟩)
        rw [sum_famPoint B raw block Q (Erdos821.Blueprint.Graph.L x ^ (-hexp)) ξ fun σ => ‖termWeight (B.pattern σ.1) block (Erdos821.Blueprint.Graph.L x ^ (-hexp)) σ.2‖]
        refine (Finset.sum_le_sum (by
            intro v hv
            have hv' := Finset.ne_of_mem_erase hv
            obtain ⟨g, i, -⟩ := hne v hv'
            exact sum_norm_termWeight_le (B.pattern v) block hξ hGV (Fin.pos i) (hcoef v hv'))).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun v _ _ => sSup_norm_nonneg (B.pattern v)).trans ?_
    have hξ' : ξ⁻¹ = Real.log x ^ ξexp := by
      rw [hξdef, Real.rpow_neg hL₀.le, inv_inv]
    have hpm : 0 ≤ (B.model 1 0).patternMass :=
      Finset.sum_nonneg fun v _ => sSup_norm_nonneg (B.pattern v)
    calc _
        ≤ (Real.log x ^ ξexp) ^ 2 * (Real.log x ^ qexp) ^ 4 * Real.log x ^ C₁ := by
          rw [hξ']
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 4)
            (by positivity)) hmass hpm (by positivity)
      _ = Real.log x ^ (C₁ + 2 * ξexp + 4 * qexp) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le,
            ← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
          ring_nf
  · -- the transferred pairing
    intro ζ hζ X hX₁ hX₂ S S' f g hS hf hg hnf hng
    have hX := (Real.sqrt_nonneg x).trans hX₁
    have hbound := hTPx G _ X (targets (B.model 1 ζ) S') (extend S f)
      (fun z => g z.1.toNat) hadm hmass (by simp [Family.model])
      (by simp [Family.model, Erdos821.Blueprint.Graph.L, hL])
      (fun θ => hnorm θ ζ (hζ.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))))
      (by rwa [← Real.sqrt_eq_rpow]) (by norm_num; exact_mod_cast hX₂) (fun n _ => ?_) ?_ ?_
    · rw [show (B.model 1 ζ).pairing X (targets (B.model 1 ζ) S') (extend S f) (fun z => g z.1.toNat) = patternPairing G.primes q₀ (fun _ => (∅ : Finset (Fin (Max.max J₀ J₀')))) (fun _ _ _ => 1) ζ S f g + ∑ ν, patternPairing G.primes q₀ (fun g => blockSlots (B.pattern (famPoint B raw block Q (Erdos821.Blueprint.Graph.L x ^ (-hexp)) ξ ν).1) block false g ∪ blockSlots (B.pattern (famPoint B raw block Q (Erdos821.Blueprint.Graph.L x ^ (-hexp)) ξ ν).1) block true g) (termKernel (B.pattern (famPoint B raw block Q (Erdos821.Blueprint.Graph.L x ^ (-hexp)) ξ ν).1) block (Erdos821.Blueprint.Graph.L x ^ (-hexp)) (famPoint B raw block Q (Erdos821.Blueprint.Graph.L x ^ (-hexp)) ξ ν).2) ζ S f g by
        rw [pairing_eq_sum _ X S S' f g hS]
        change ∑ v : Fin B.count, rawPairing (B.model 1 ζ) v S S' f g = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ raw)]
        congr 1
        · rw [rawPairing_eq B ζ raw (fun _ _ _ => 1) (fun a b u => hraw' _ _ _) hGV S S' f g hg]
          congr 1
          exact funext hraw
        · rw [sum_famPoint B raw block Q (Erdos821.Blueprint.Graph.L x ^ (-hexp)) ξ fun σ => patternPairing G.primes q₀
            (fun g => blockSlots (B.pattern σ.1) block false g ∪ blockSlots (B.pattern σ.1) block true g)
            (termKernel (B.pattern σ.1) block (Erdos821.Blueprint.Graph.L x ^ (-hexp)) σ.2) ζ S f g]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [rawPairing_comparison B ζ v block Q hξ (hcoef v (Finset.ne_of_mem_erase hv)) hGV S S' f g
            hg]
          refine Finset.sum_congr rfl fun τ _ => ?_
          congr 1
          exact funext fun g => (blockSlots_disjoint_union _ block g).2.symm] at hbound
      refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith [le_max_left E 1])
    · unfold extend
      split_ifs
      · simpa using hf _
      · simp
    · unfold Erdos821.Blueprint.Graph.L
      rw [normOn_extend _ X S f hS, ← sqrt_rpow_two_mul hL₀.le, ← Real.sqrt_mul hX]
      exact Real.sqrt_le_sqrt hnf
    · unfold Erdos821.Blueprint.Graph.L
      rw [normOn_targets, ← sqrt_rpow_two_mul hL₀.le, ← Real.sqrt_mul hX]
      exact Real.sqrt_le_sqrt hng
