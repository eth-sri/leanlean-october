module

public import Erdos821.S2.EdgeTasks
public import Erdos821.P3Edge.RowBound
public import Erdos821.P3Edge.ColumnBound

public section

attribute [local instance] Classical.propDecidable

open Erdos821.Blueprint.Graph Erdos821.S2Core Erdos821.P3Edge in
theorem Erdos821.S2Core.MemoryEdgeAbsoluteTask_proof (F) (r) :
    Erdos821.S2Core.MemoryEdgeAbsoluteTask F r :=
  by
      intro m C₁
      obtain ⟨Ca_row, hrow⟩ := show ∃ Ca : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x : ℝ, x ≥ x₀ → ∀ P : Erdos821.Blueprint.Graph.PrimeGroups, P.Admissible F x → ∀ A : Erdos821.Blueprint.Graph.Model F P J m, A.patternMass ≤ Erdos821.Blueprint.Graph.L x ^ C₁ → ∀ (theta : ℝ) (i : Fin (Erdos821.Blueprint.Graph.N x)) (s : P.MemoryState (J + F.ell)), ∑' t, ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t ≤ Erdos821.Blueprint.Graph.L x ^ Ca * P.memoryWeight r.v s by
          classical
          obtain ⟨Cprom, hCprom_pos, hCprom⟩ :=
            Erdos821.P3Edge.promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
          obtain ⟨Csmall0, hCsmall0_pos, hCsmall0⟩ :=
            Erdos821.P3Edge.small_count_damp F.q F.q_pos F.q_lt F.ell
          let Cbig := Erdos821.P3Edge.bigGroupConst F r m Cprom
          have hCbig_ge : 1 ≤ Cbig := Erdos821.P3Edge.bigGroupConst_ge_one F r m Cprom
          have hCbig_pos : 0 < Cbig := by positivity
          let Csmall := max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0)
          have hCsmall_ge : 1 ≤ Csmall := le_max_left _ _
          have hCsmall_pos : 0 < Csmall := lt_of_lt_of_le zero_lt_one hCsmall_ge
          let Kbig : ℝ := F.C₀ * Real.log Cbig
          let Ksmall : ℝ := F.C₀ * Real.log Csmall
          have hKbig_nn : 0 ≤ Kbig := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCbig_ge)
          have hKsmall_nn : 0 ≤ Ksmall := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCsmall_ge)
          refine ⟨C₁ + Kbig + Ksmall, fun J => ?_⟩
          let xfact : ℝ := 10 * ((Erdos821.P3Edge.taylorTerms F).factorial : ℝ)
          refine ⟨max 3 (Real.exp xfact), fun x hx P hP A hA theta i s => ?_⟩
          have hx3 : 3 ≤ x := by grind
          have hxexp : Real.exp xfact ≤ x := by grind
          have hL1 : 1 < Erdos821.Blueprint.Graph.L x := Erdos821.P3Edge.one_lt_L hx3
          have hLpos : 0 < Erdos821.Blueprint.Graph.L x := lt_trans zero_lt_one hL1
          have hLfact : xfact ≤ Erdos821.Blueprint.Graph.L x := by
            have hlog := Real.log_le_log (Real.exp_pos _) hxexp
            rwa [Real.log_exp] at hlog
          have hx1 : 1 ≤ Erdos821.Blueprint.Graph.L x := hL1.le
          have hL10 : 10 * ((Erdos821.P3Edge.taylorTerms F).factorial : ℝ) ≤ Erdos821.Blueprint.Graph.L x := hLfact
          have hVlo : ∀ g : P.Group, F.vMin ≤ P.V g := fun g => (hP.2.2.2.2.1 g).1
          have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => Erdos821.P3Edge.V_pos_of_adm hP g
          have hVne : ∀ g : P.Group, P.V g ≠ 0 := by grind
          have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ Erdos821.Blueprint.Graph.tiltedMu F P (Erdos821.Blueprint.Graph.N x) g.val p :=
            fun g p => (Erdos821.P3Edge.tiltedMu_pos hx1 hP (Erdos821.Blueprint.Graph.N x) rfl hL10 g p).le
          have htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, Erdos821.Blueprint.Graph.tiltedMu F P (Erdos821.Blueprint.Graph.N x) g.val p ≤ 2 :=
            fun g => Erdos821.P3Edge.tiltedMu_sum_le_two hx1 hP (Erdos821.Blueprint.Graph.N x) rfl hL10 g
          have hcard_big : ((Fintype.card P.BigGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (Erdos821.Blueprint.Graph.L x) := by
            have hle : (P.bigGroups.card : ℝ) ≤ F.C₀ * Erdos821.Blueprint.Graph.T x := hP.2.2.2.1
            have hcard_eq : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
              rw [Erdos821.Blueprint.Graph.PrimeGroups.bigGroups]
              simp [Fintype.card_subtype]
            rw [hcard_eq]
            exact hle
          have hcard_small : ((Fintype.card P.SmallGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (Erdos821.Blueprint.Graph.L x) := by
            have hle : (P.smallGroups.card : ℝ) ≤ F.C₀ * Erdos821.Blueprint.Graph.T x := hP.2.1
            have hcard_eq : (Fintype.card P.SmallGroup : ℝ) = (P.smallGroups.card : ℝ) := by
              rw [Erdos821.Blueprint.Graph.PrimeGroups.smallGroups]
              simp [Fintype.card_subtype]
            rw [hcard_eq]
            exact hle
          have hbig_pow : Cbig ^ Fintype.card P.BigGroup ≤ Erdos821.Blueprint.Graph.L x ^ Kbig :=
            Erdos821.P3Edge.pow_groups_le_rpow Cbig hCbig_pos _ F.C₀ (Erdos821.Blueprint.Graph.L x) Kbig
              F.C₀_pos hL1 hKbig_nn (le_refl _) hcard_big
          have hsmall_pow : Csmall ^ Fintype.card P.SmallGroup ≤ Erdos821.Blueprint.Graph.L x ^ Ksmall :=
            Erdos821.P3Edge.pow_groups_le_rpow Csmall hCsmall_pos _ F.C₀ (Erdos821.Blueprint.Graph.L x) Ksmall
              F.C₀_pos hL1 hKsmall_nn (le_refl _) hcard_small
          have hwpos : 0 < P.memoryWeight r.v s := Erdos821.P3Edge.memoryWeight_pos r s
          have hfin : Set.Finite {t : P.MemoryState (J + F.ell) |
              Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t ≠ 0} :=
            Erdos821.P3Edge.row_kernel_set_finite A r.rho theta i s
          have htsum_eq : ∑' t, ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
                P.memoryWeight r.v t =
              ∑ t ∈ hfin.toFinset,
                Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t * P.memoryWeight r.v t := by
            rw [tsum_eq_sum]
            · apply Finset.sum_congr rfl
              intro t _
              rw [Erdos821.P3Edge.norm_cast_absolute]
            · intro b hb
              have hnot : b ∉ {t : P.MemoryState (J + F.ell) |
                  Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t ≠ 0} :=
                fun hcon => hb (hfin.mem_toFinset.mpr hcon)
              simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hnot
              rw [Erdos821.P3Edge.norm_cast_absolute, hnot, zero_mul]
          let P_all : ℝ := Cbig ^ Fintype.card P.BigGroup * Csmall ^ Fintype.card P.SmallGroup
          have hP_all_nn : 0 ≤ P_all :=
            by positivity
          have hrow_fin_le : ∑ t ∈ hfin.toFinset,
                Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t * P.memoryWeight r.v t ≤
              A.patternMass * Cbig ^ Fintype.card P.BigGroup *
                Csmall ^ Fintype.card P.SmallGroup * P.memoryWeight r.v s := by
            have hswap : ∑ t ∈ hfin.toFinset,
                  Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t * P.memoryWeight r.v t =
                Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
                  ∑ c : Erdos821.S2Core.EdgeChoice A s,
                    ∑ t ∈ hfin.toFinset,
                      if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
                        ‖Erdos821.S2Core.edgeChoiceCoefficient A (Erdos821.Blueprint.Graph.N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
                      else 0 := by
              unfold Erdos821.S2Core.absoluteMemoryEdgeKernel
              simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
              rw [Finset.sum_comm]
            rw [hswap]
            have hc_sum : (∑ c : Erdos821.S2Core.EdgeChoice A s,
                  ∑ t ∈ hfin.toFinset,
                    if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
                      ‖Erdos821.S2Core.edgeChoiceCoefficient A (Erdos821.Blueprint.Graph.N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
                    else 0) ≤
                (Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) *
                  (A.patternMass * P_all * P.memoryWeight r.v s) := by
              calc (∑ c : Erdos821.S2Core.EdgeChoice A s,
                    ∑ t ∈ hfin.toFinset,
                      if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
                        ‖Erdos821.S2Core.edgeChoiceCoefficient A (Erdos821.Blueprint.Graph.N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
                      else 0)
                  ≤ ∑ c : Erdos821.S2Core.EdgeChoice A s,
                      Erdos821.P3Edge.patternSup A c.2.2.1 * (A.pattern c.2.2.1).auxMass c.2.2.2.1 * P.memoryWeight r.v s *
                        ∑ b : P.Labels (J + F.ell),
                          (∏ g : P.BigGroup,
                            if Erdos821.P3Edge.bigGroupValid (A.pattern c.2.2.1)
                                (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                                g ((Erdos821.S2Core.permuteActive c.1 s).2.1 g.val) (s.2.2 g)
                                (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val) then
                              Erdos821.P3Edge.bigGroupWeight F r (Erdos821.Blueprint.Graph.N x) (A.pattern c.2.2.1)
                                (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                                g ((Erdos821.S2Core.permuteActive c.1 s).2.1 g.val) (s.2.2 g)
                                (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val)
                            else 0) *
                          ∏ g : P.SmallGroup,
                            if b g.val ∈ Erdos821.P3Edge.smallPrefixFibre J F.ell
                                (Erdos821.S2Core.translateSmallResidues
                                  (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                                  s.1 g)
                                (fun j => (Erdos821.S2Core.permuteActive c.1 s).2.1 g.val (Fin.castAdd F.ell j)) then
                              Erdos821.P3Edge.smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues
                                (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                                s.1 g)
                            else 0 :=
                    Finset.sum_le_sum (fun c _ => Erdos821.P3Edge.sum_target_for_choice_le r (Erdos821.Blueprint.Graph.N x) theta i A s c hfin.toFinset hVpos htilted_nn)
                _ = ∑ π : P.Permutations (J + F.ell),
                      ∑ τ : P.Permutations (J + F.ell),
                        ∑ v : Fin A.patternCount,
                          ∑ u : P.Aux J,
                            Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s *
                              ∑ tr : Erdos821.S2Core.TransferChoice s,
                                ∑ b : P.Labels (J + F.ell),
                                  (∏ g : P.BigGroup,
                                    if Erdos821.P3Edge.bigGroupValid (A.pattern v)
                                        (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                                        g ((Erdos821.S2Core.permuteActive π s).2.1 g.val) (s.2.2 g)
                                        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
                                      Erdos821.P3Edge.bigGroupWeight F r (Erdos821.Blueprint.Graph.N x) (A.pattern v)
                                        (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                                        g ((Erdos821.S2Core.permuteActive π s).2.1 g.val) (s.2.2 g)
                                        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
                                    else 0) *
                                  ∏ g : P.SmallGroup,
                                    if b g.val ∈ Erdos821.P3Edge.smallPrefixFibre J F.ell
                                        (Erdos821.S2Core.translateSmallResidues
                                          (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                                          s.1 g)
                                        (fun j => (Erdos821.S2Core.permuteActive π s).2.1 g.val (Fin.castAdd F.ell j)) then
                                      Erdos821.P3Edge.smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues
                                        (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                                        s.1 g)
                                    else 0 := by
                    unfold Erdos821.S2Core.EdgeChoice
                    rw [Fintype.sum_prod_type]
                    apply Finset.sum_congr rfl (fun π _ => ?_)
                    rw [Fintype.sum_prod_type]
                    apply Finset.sum_congr rfl (fun τ _ => ?_)
                    rw [Fintype.sum_prod_type]
                    apply Finset.sum_congr rfl (fun v _ => ?_)
                    rw [Fintype.sum_prod_type]
                    apply Finset.sum_congr rfl (fun u _ => ?_)
                    dsimp only []
                    rw [← Finset.mul_sum]
                _ ≤ ∑ _π : P.Permutations (J + F.ell),
                      ∑ _τ : P.Permutations (J + F.ell),
                        ∑ v : Fin A.patternCount,
                          ∑ u : P.Aux J,
                            Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s * P_all := by
                    apply Finset.sum_le_sum (fun π _ => Finset.sum_le_sum (fun τ _ =>
                      Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun u _ => ?_))))
                    apply mul_le_mul_of_nonneg_left
                      (Erdos821.P3Edge.sum_transfer_labels_le F r (Erdos821.Blueprint.Graph.N x) Cprom Csmall0 hCprom hCsmall0
                        hVlo htilted_nn htilted_sum (A.pattern v)
                        (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                        (Erdos821.S2Core.permuteActive π s))
                    apply mul_nonneg
                    · apply mul_nonneg (Erdos821.P3Edge.patternSup_nonneg A v)
                      unfold Erdos821.Blueprint.Graph.Pattern.auxMass
                      exact Finset.prod_nonneg (fun g _ =>
                        Finset.prod_nonneg (fun j _ => (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le))
                    positivity
                _ = (Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) *
                      (A.patternMass * P_all * P.memoryWeight r.v s) := by
                    have hu : ∀ v : Fin A.patternCount,
                        ∑ u : P.Aux J, Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s * P_all =
                        Erdos821.P3Edge.patternSup A v * (P.memoryWeight r.v s * P_all) := by
                      intro v
                      have h1 : ∑ u : P.Aux J, Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s * P_all =
                          Erdos821.P3Edge.patternSup A v * (∑ u : P.Aux J, (A.pattern v).auxMass u) * (P.memoryWeight r.v s * P_all) := by
                        rw [Finset.mul_sum, Finset.sum_mul]
                        apply Finset.sum_congr rfl (fun u _ => by ring)
                      rw [h1, Erdos821.P3Edge.auxMass_sum_eq_one (A.pattern v) hVne, mul_one]
                    simp_rw [hu, ← Finset.sum_mul, Erdos821.P3Edge.sum_patternSup_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    ring
            calc (Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
                  ∑ c : Erdos821.S2Core.EdgeChoice A s,
                    ∑ t ∈ hfin.toFinset,
                      if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
                        ‖Erdos821.S2Core.edgeChoiceCoefficient A (Erdos821.Blueprint.Graph.N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
                      else 0)
                ≤ Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
                    ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) *
                      (A.patternMass * P_all * P.memoryWeight r.v s)) :=
                  mul_le_mul_of_nonneg_left hc_sum (Erdos821.S2Core.edgeSymmetryFactor_nonneg P (J + F.ell))
              _ = A.patternMass * Cbig ^ Fintype.card P.BigGroup *
                    Csmall ^ Fintype.card P.SmallGroup * P.memoryWeight r.v s := by
                  unfold Erdos821.S2Core.edgeSymmetryFactor
                  have hcard_pos : (0 : ℝ) < (Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) := by
                    positivity
                  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul]
                  ring
          rw [htsum_eq]
          calc ∑ t ∈ hfin.toFinset,
                Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t * P.memoryWeight r.v t
              ≤ A.patternMass * Cbig ^ Fintype.card P.BigGroup *
                  Csmall ^ Fintype.card P.SmallGroup * P.memoryWeight r.v s := hrow_fin_le
            _ ≤ Erdos821.Blueprint.Graph.L x ^ C₁ * Erdos821.Blueprint.Graph.L x ^ Kbig * Erdos821.Blueprint.Graph.L x ^ Ksmall * P.memoryWeight r.v s := by
                have hCb0 : 0 ≤ Cbig ^ Fintype.card P.BigGroup := pow_nonneg hCbig_pos.le _
                have hCs0 : 0 ≤ Csmall ^ Fintype.card P.SmallGroup := pow_nonneg hCsmall_pos.le _
                have hL10' : 0 ≤ Erdos821.Blueprint.Graph.L x ^ C₁ := Real.rpow_nonneg hLpos.le _
                have hL20 : 0 ≤ Erdos821.Blueprint.Graph.L x ^ Kbig := Real.rpow_nonneg hLpos.le _
                have hL30 : 0 ≤ Erdos821.Blueprint.Graph.L x ^ Ksmall := Real.rpow_nonneg hLpos.le _
                have hmid : A.patternMass * Cbig ^ Fintype.card P.BigGroup *
                    Csmall ^ Fintype.card P.SmallGroup ≤
                    Erdos821.Blueprint.Graph.L x ^ C₁ * Erdos821.Blueprint.Graph.L x ^ Kbig * Erdos821.Blueprint.Graph.L x ^ Ksmall := by
                  gcongr
                exact mul_le_mul hmid (le_refl _) hwpos.le (mul_nonneg (mul_nonneg hL10' hL20) hL30)
            _ = Erdos821.Blueprint.Graph.L x ^ (C₁ + Kbig + Ksmall) * P.memoryWeight r.v s := by
                rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      obtain ⟨Ca_col, hcol⟩ := show ∃ Ca : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x : ℝ, x ≥ x₀ → ∀ P : Erdos821.Blueprint.Graph.PrimeGroups, P.Admissible F x → ∀ A : Erdos821.Blueprint.Graph.Model F P J m, A.patternMass ≤ Erdos821.Blueprint.Graph.L x ^ C₁ → ∀ (theta : ℝ) (i : Fin (Erdos821.Blueprint.Graph.N x)) (t : P.MemoryState (J + F.ell)), ∑' s, P.memoryMass F J (Erdos821.Blueprint.Graph.N x) s * ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s ≤ Erdos821.Blueprint.Graph.L x ^ Ca * P.memoryMass F J (Erdos821.Blueprint.Graph.N x) t * P.memoryWeight r.v t by
          classical
          obtain ⟨Cprom, hCprom_pos, hCprom⟩ :=
            Erdos821.P3Edge.promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
          obtain ⟨Csmall0, hCsmall0_pos, hCsmall0⟩ :=
            Erdos821.P3Edge.small_count_damp F.q F.q_pos F.q_lt F.ell
          let Cbig := Erdos821.P3Edge.colRevConst F m * Erdos821.P3Edge.bigGroupConst F r m Cprom
          have hCbig_ge : 1 ≤ Cbig := by
            calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
              _ ≤ Erdos821.P3Edge.colRevConst F m * Erdos821.P3Edge.bigGroupConst F r m Cprom :=
                mul_le_mul (Erdos821.P3Edge.colRevConst_ge_one F m) (Erdos821.P3Edge.bigGroupConst_ge_one F r m Cprom)
                  zero_le_one (Erdos821.P3Edge.colRevConst_pos F m).le
          have hCbig_pos : 0 < Cbig := lt_of_lt_of_le zero_lt_one hCbig_ge
          let Csmall := max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0)
          have hCsmall_ge : 1 ≤ Csmall := le_max_left _ _
          have hCsmall_pos : 0 < Csmall := lt_of_lt_of_le zero_lt_one hCsmall_ge
          let Kbig : ℝ := F.C₀ * Real.log Cbig
          let Ksmall : ℝ := F.C₀ * Real.log Csmall
          refine ⟨C₁ + Kbig + Ksmall, fun J => ?_⟩
          let xfact : ℝ := 10 * (Erdos821.P3Edge.taylorTerms F).factorial
          refine ⟨max 3 (Real.exp xfact), fun x hx P hP A hA theta i t => ?_⟩
          have hxexp : Real.exp xfact ≤ x := by grind
          have hL1 := Erdos821.P3Edge.one_lt_L (show 3 ≤ x by grind)
          have hLpos := lt_trans zero_lt_one hL1
          have hx1 := hL1.le
          have hL10 := by
              have hlog := Real.log_le_log (Real.exp_pos _) hxexp
              rwa [Real.log_exp] at hlog
          have hVlo := fun g => (hP.2.2.2.2.1 g).1
          have hVhi : ∀ g : P.Group, P.V g ≤ F.vMax := fun g => (hP.2.2.2.2.1 g).2
          have hVpos := Erdos821.P3Edge.V_pos_of_adm hP
          have hVne : ∀ g : P.Group, P.V g ≠ 0 := by grind
          have htilted_nn := fun g p => (Erdos821.P3Edge.tiltedMu_pos hx1 hP (Erdos821.Blueprint.Graph.N x) rfl hL10 g p).le
          have hbig_pow : Cbig ^ Fintype.card P.BigGroup ≤ Erdos821.Blueprint.Graph.L x ^ Kbig :=
            Erdos821.P3Edge.pow_groups_le_rpow Cbig hCbig_pos _ F.C₀ (Erdos821.Blueprint.Graph.L x) Kbig
              F.C₀_pos hL1 (show 0 ≤ Kbig from mul_nonneg F.C₀_pos.le (Real.log_nonneg hCbig_ge)) (le_refl _) (by
                  have hle : (P.bigGroups.card : ℝ) ≤ F.C₀ * Erdos821.Blueprint.Graph.T x := hP.2.2.2.1
                  have hcard_eq : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
                    rw [Erdos821.Blueprint.Graph.PrimeGroups.bigGroups]
                    simp [Fintype.card_subtype]
                  rw [hcard_eq]
                  exact hle)
          have hsmall_pow : Csmall ^ Fintype.card P.SmallGroup ≤ Erdos821.Blueprint.Graph.L x ^ Ksmall :=
            Erdos821.P3Edge.pow_groups_le_rpow Csmall hCsmall_pos _ F.C₀ (Erdos821.Blueprint.Graph.L x) Ksmall
              F.C₀_pos hL1 (mul_nonneg F.C₀_pos.le (Real.log_nonneg hCsmall_ge)) (le_refl _) (by
                  have hle : (P.smallGroups.card : ℝ) ≤ F.C₀ * Erdos821.Blueprint.Graph.T x := hP.2.1
                  have hcard_eq : (Fintype.card P.SmallGroup : ℝ) = (P.smallGroups.card : ℝ) := by
                    rw [Erdos821.Blueprint.Graph.PrimeGroups.smallGroups]
                    simp [Fintype.card_subtype]
                  rw [hcard_eq]
                  exact hle)
          have hfin := Erdos821.P3Edge.col_kernel_set_finite A r.rho theta i t
          let P_base : ℝ := Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
            Csmall ^ Fintype.card P.SmallGroup
          let MW_t : ℝ := P.memoryMass F J (Erdos821.Blueprint.Graph.N x) t * P.memoryWeight r.v t *
            Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup
          have hcol_fin_le : ∑ s ∈ hfin.toFinset,
                P.memoryMass F J (Erdos821.Blueprint.Graph.N x) s *
                  Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t *
                  P.memoryWeight r.v s ≤
              A.patternMass * Cbig ^ Fintype.card P.BigGroup *
                Csmall ^ Fintype.card P.SmallGroup *
                P.memoryMass F J (Erdos821.Blueprint.Graph.N x) t * P.memoryWeight r.v t := by
            rw [show ∑ s ∈ hfin.toFinset, P.memoryMass F J (Erdos821.Blueprint.Graph.N x) s * Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t * P.memoryWeight r.v s = Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) * ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell), ∑ v : Fin A.patternCount, ∑ u : P.Aux J, ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∑ s ∈ hfin.toFinset, Erdos821.P3Edge.colSourceMapSum F r (Erdos821.Blueprint.Graph.N x) theta i A t π τ v u B A_retr s by
                simp_rw [Erdos821.P3Edge.source_choice_sum_eq_colSourceMapSum F r (Erdos821.Blueprint.Graph.N x) theta i A _ t, ← Finset.mul_sum]
                congr 1
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl (fun π _ => ?_)
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl (fun τ _ => ?_)
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl (fun v _ => ?_)
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl (fun u _ => ?_)
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl (fun B _ => Finset.sum_comm)]
            have hBA_le : ∀ (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J),
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ s ∈ hfin.toFinset,
                      Erdos821.P3Edge.colSourceMapSum F r (Erdos821.Blueprint.Graph.N x) theta i A t π τ v u B A_retr s ≤
                Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW_t * P_base := by
              intro π τ v u
              calc _
                  ≤ ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                        Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW_t *
                          ∑ a : P.Labels (J + F.ell),
                            Erdos821.P3Edge.colLabelTerm F r (Erdos821.Blueprint.Graph.N x) (A.pattern v)
                              (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                              (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
                    apply Finset.sum_le_sum (fun B _ => Finset.sum_le_sum (fun A_retr _ => ?_))
                    have h := Erdos821.P3Edge.sum_source_colSourceMapSum_le F r (Erdos821.Blueprint.Graph.N x) theta i A hVlo hVhi htilted_nn
                      π τ v u B A_retr t hfin.toFinset
                    linarith
                _ = Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW_t *
                      ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                        ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                          ∑ a : P.Labels (J + F.ell),
                            Erdos821.P3Edge.colLabelTerm F r (Erdos821.Blueprint.Graph.N x) (A.pattern v)
                              (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                              (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
                    simp_rw [← Finset.mul_sum]
                _ ≤ _ := by
                    apply mul_le_mul_of_nonneg_left
                      (Erdos821.P3Edge.sum_colLabelTerm_le F r _ Cprom Csmall0 hCprom hCsmall0
                        hVlo htilted_nn (fun g => Erdos821.P3Edge.tiltedMu_sum_le_two hx1 hP (Erdos821.Blueprint.Graph.N x) rfl hL10 g) _
                        _
                        _)
                    exact mul_nonneg (mul_nonneg (Erdos821.P3Edge.patternSup_nonneg A v) (by
                        unfold Erdos821.Blueprint.Graph.Pattern.auxMass
                        exact Finset.prod_nonneg (fun g _ =>
                          Finset.prod_nonneg (fun j _ => (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le)))) (mul_nonneg (mul_nonneg (Erdos821.P3Edge.memoryMass_nonneg F J (Erdos821.Blueprint.Graph.N x) hVpos htilted_nn t) (Erdos821.P3Edge.memoryWeight_nonneg r t))
                          (pow_nonneg (Erdos821.P3Edge.colRevConst_pos F m).le _))
            calc _
                ≤ _ :=
                  mul_le_mul_of_nonneg_left (by
                      calc ∑ π : P.Permutations (J + F.ell),
                            ∑ τ : P.Permutations (J + F.ell),
                              ∑ v : Fin A.patternCount,
                                ∑ u : P.Aux J,
                                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                                      ∑ s ∈ hfin.toFinset,
                                        Erdos821.P3Edge.colSourceMapSum F r (Erdos821.Blueprint.Graph.N x) theta i A t π τ v u B A_retr s
                          ≤ ∑ _π : P.Permutations (J + F.ell),
                              ∑ _τ : P.Permutations (J + F.ell),
                                ∑ v : Fin A.patternCount,
                                  ∑ u : P.Aux J,
                                    Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW_t * P_base :=
                            Finset.sum_le_sum (fun π _ => Finset.sum_le_sum (fun τ _ =>
                              Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun u _ => hBA_le π τ v u))))
                        _ = (Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) *
                              (A.patternMass * MW_t * P_base) := by
                            have hu : ∀ v : Fin A.patternCount,
                                ∑ u : P.Aux J, Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW_t * P_base =
                                Erdos821.P3Edge.patternSup A v * (MW_t * P_base) := by
                              intro v
                              have h1 : ∑ u : P.Aux J, Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW_t * P_base =
                                  Erdos821.P3Edge.patternSup A v * (∑ u : P.Aux J, (A.pattern v).auxMass u) * (MW_t * P_base) := by
                                rw [Finset.mul_sum, Finset.sum_mul]
                                apply Finset.sum_congr rfl (fun u _ => by ring)
                              rw [h1, Erdos821.P3Edge.auxMass_sum_eq_one (A.pattern v) hVne, mul_one]
                            simp_rw [hu, ← Finset.sum_mul, Erdos821.P3Edge.sum_patternSup_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                            ring) (Erdos821.S2Core.edgeSymmetryFactor_nonneg P (J + F.ell))
              _ = _ := by
                  unfold Erdos821.S2Core.edgeSymmetryFactor
                  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (by positivity)), one_mul]
                  ring
          rw [show ∑' s, P.memoryMass F J (Erdos821.Blueprint.Graph.N x) s * ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s = ∑ s ∈ hfin.toFinset, P.memoryMass F J (Erdos821.Blueprint.Graph.N x) s * Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t * P.memoryWeight r.v s by
              rw [tsum_eq_sum]
              · apply Finset.sum_congr rfl
                intro s _
                rw [Erdos821.P3Edge.norm_cast_absolute]
              · intro s hs
                have hnot : s ∉ {s : P.MemoryState (J + F.ell) |
                    Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t ≠ 0} :=
                  fun hcon => hs (hfin.mem_toFinset.mpr hcon)
                simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hnot
                rw [Erdos821.P3Edge.norm_cast_absolute, hnot, mul_zero, zero_mul]]
          calc _
              ≤ _ := hcol_fin_le
            _ ≤ Erdos821.Blueprint.Graph.L x ^ C₁ * Erdos821.Blueprint.Graph.L x ^ Kbig * Erdos821.Blueprint.Graph.L x ^ Ksmall *
                  P.memoryMass F J (Erdos821.Blueprint.Graph.N x) t * P.memoryWeight r.v t := by
                have hCb0 : 0 ≤ Cbig ^ Fintype.card P.BigGroup := pow_nonneg hCbig_pos.le _
                have hCs0 : 0 ≤ Csmall ^ Fintype.card P.SmallGroup := pow_nonneg hCsmall_pos.le _
                have hL10' : 0 ≤ Erdos821.Blueprint.Graph.L x ^ C₁ := Real.rpow_nonneg hLpos.le _
                have hL20 : 0 ≤ Erdos821.Blueprint.Graph.L x ^ Kbig := Real.rpow_nonneg hLpos.le _
                have hL30 : 0 ≤ Erdos821.Blueprint.Graph.L x ^ Ksmall := Real.rpow_nonneg hLpos.le _
                have hmid : A.patternMass * Cbig ^ Fintype.card P.BigGroup *
                    Csmall ^ Fintype.card P.SmallGroup ≤
                    Erdos821.Blueprint.Graph.L x ^ C₁ * Erdos821.Blueprint.Graph.L x ^ Kbig * Erdos821.Blueprint.Graph.L x ^ Ksmall := by
                  apply mul_le_mul _ hsmall_pow hCs0 (mul_nonneg hL10' hL20)
                  gcongr
                have hmw_nn : 0 ≤ P.memoryMass F J (Erdos821.Blueprint.Graph.N x) t * P.memoryWeight r.v t :=
                  mul_nonneg (Erdos821.P3Edge.memoryMass_nonneg F J (Erdos821.Blueprint.Graph.N x) hVpos htilted_nn t) (Erdos821.P3Edge.memoryWeight_nonneg r t)
                have h1 := mul_le_mul_of_nonneg_right hmid hmw_nn
                linarith
            _ = Erdos821.Blueprint.Graph.L x ^ (C₁ + Kbig + Ksmall) * P.memoryMass F J (Erdos821.Blueprint.Graph.N x) t * P.memoryWeight r.v t := by
                rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      let Ca : ℝ := max Ca_row Ca_col
      refine ⟨Ca, fun J => ?_⟩
      obtain ⟨x₀_row, hrow_J⟩ := hrow J
      obtain ⟨x₀_col, hcol_J⟩ := hcol J
      let xfact : ℝ := 10 * (Erdos821.P3Edge.taylorTerms F).factorial
      let x₀ : ℝ := max (max 3 (Real.exp xfact)) (max x₀_row x₀_col)
      refine ⟨x₀, fun x hx P hP A hA theta i => ?_⟩
      have hx_base : max 3 (Real.exp xfact) ≤ x := by grind
      have hx_rc : max x₀_row x₀_col ≤ x := by grind
      have hL1 := (Erdos821.P3Edge.one_lt_L (show 3 ≤ x by grind)).le
      refine ⟨fun s => ⟨by
          classical
          have hsup : Function.support (fun t => ‖(Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t : ℂ)‖ * P.memoryWeight r.v t) ⊆
              {t | Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t ≠ 0} := by
            intro t ht
            simp only [Function.support, Set.mem_ofPred_eq] at ht ⊢
            intro h0
            apply ht
            rw [h0]
            simp
          have hfin2 : Function.HasFiniteSupport (fun t => ‖(Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t : ℂ)‖ * P.memoryWeight r.v t) :=
            (Erdos821.P3Edge.row_kernel_set_finite A r.rho theta i s).subset hsup
          exact summable_of_hasFiniteSupport hfin2, ?_⟩,
        fun t => ⟨by
            classical
            have hsup : Function.support (fun s => P.memoryMass F J (Erdos821.Blueprint.Graph.N x) s * ‖(Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t : ℂ)‖ * P.memoryWeight r.v s) ⊆
                {s | Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t ≠ 0} := by
              intro s hs
              simp only [Function.support, Set.mem_ofPred_eq] at hs ⊢
              intro h0
              apply hs
              rw [h0]
              simp
            have hfin2 : Function.HasFiniteSupport (fun s => P.memoryMass F J (Erdos821.Blueprint.Graph.N x) s * ‖(Erdos821.S2Core.absoluteMemoryEdgeKernel A (Erdos821.Blueprint.Graph.N x) r.rho theta i .all s t : ℂ)‖ * P.memoryWeight r.v s) :=
              (Erdos821.P3Edge.col_kernel_set_finite A r.rho theta i t).subset hsup
            exact summable_of_hasFiniteSupport hfin2, ?_⟩⟩
      · calc _
            ≤ _ := hrow_J x (by grind) P hP A hA theta i s
          _ ≤ _ :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) (Erdos821.P3Edge.memoryWeight_nonneg r s)
      · calc _
            ≤ _ :=
              hcol_J x (by grind) P hP A hA theta i t
          _ ≤ _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)) (Erdos821.P3Edge.memoryMass_nonneg F J (Erdos821.Blueprint.Graph.N x) (Erdos821.P3Edge.V_pos_of_adm hP) (fun g p => (Erdos821.P3Edge.tiltedMu_pos hL1 hP (Erdos821.Blueprint.Graph.N x) rfl (by
                      have hlog := Real.log_le_log (Real.exp_pos _) (show Real.exp xfact ≤ x by grind)
                      rwa [Real.log_exp] at hlog) g p).le) t)) (Erdos821.P3Edge.memoryWeight_nonneg r t)
