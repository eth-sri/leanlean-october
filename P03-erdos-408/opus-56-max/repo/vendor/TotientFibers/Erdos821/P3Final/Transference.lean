module

public import Erdos821.S2.ConcreteTransference
public import Erdos821.S2Empty.Final
public import Erdos821.P3High.Final
public import Erdos821.S2Full.FullMemoryNorm
public import Erdos821.S2Hist.HistoryReconstruction
public import Erdos821.S2Resid.ResidueFactorization
public import Erdos821.P3Phys.PhysicalPathExpansion
public import Erdos821.S2Root.AbsoluteClosedRootProof
public import Erdos821.P3.ResidueReplacement
public import Erdos821.S2Packet.AbsolutePhysicalPacket
public import Erdos821.S2Ltrans.TransferenceAssembly

/-! P3 assembled from all accepted task proofs; only the rare-edge task remains an input. -/

public section

namespace Erdos821.P3Final

open Erdos821.S2Core Erdos821.Blueprint.Graph

/-- Every completed P3 input, leaving only `MemoryRareTask`. -/
theorem remaining_of_rare
    (hrare : ∀ F r, MemoryRareTask F r) :
    RemainingP3Proofs where
  boundary := Erdos821.S2Empty.EmptyBoundaryMassTask_proof
  rare := hrare
  high := by
      intro F r
      intro hGR hEA m C₁
      obtain ⟨Cv, hCv0, xG, hxG⟩ := Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r
      obtain ⟨Ca, hCa⟩ := hEA m C₁
      refine ⟨Cv + max Ca 0 + 1, by positivity, ?_⟩
      intro J
      obtain ⟨xE, hxE⟩ := hCa J
      obtain ⟨xB, hxB⟩ := Erdos821.S2Empty.EmptyBoundaryMassTask_proof F J
      have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
      have hvmin := F.vMin_pos
      have ev1 := Erdos821.S2Gpar.eventually_N_plus_one_le_half_exp F
      have hε : 0 < F.vMin / (4 * (J : ℝ) + 4) := by positivity
      have ev2 := Erdos821.S34Core.eventually_power_le_label_scale 0 F.c
        (F.vMin / (4 * (J : ℝ) + 4)) hc hε
      have ev3 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ Real.log x :=
        Real.tendsto_log_atTop.eventually_ge_atTop 2
      obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and ev3))
      refine ⟨16 / F.vMin, div_pos (by norm_num) hvmin, max (max xG xE) (max xB x₁), ?_⟩
      intro x hx P hP A hA theta pi hpi
      have hxG' : x ≥ xG := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
      have hxE' : x ≥ xE := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
      have hxB' : x ≥ xB := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
      obtain ⟨hN, h2, hL2⟩ := hx₁ x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
      have hL2' : 2 ≤ L x := hL2
      set E : ℝ := Real.exp (L x ^ F.c) with hEdef
      have hE0 : 0 < E := Real.exp_pos _
      have hcut : (N x + 1 : ℝ) ≤ E / 2 := by
        linarith
      have h1E : 1 ≤ F.vMin / (4 * (J : ℝ) + 4) * E := by
        have h2' := h2
        simp only [Real.rpow_zero] at h2'
        simpa [Erdos821.Blueprint.Analytic.L, Erdos821.Blueprint.Graph.L, hEdef] using h2'
      have h4J : 4 * (J : ℝ) + 4 ≤ F.vMin * E := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1E
        linarith
      obtain ⟨hV, hbase, hsum2, hCvb⟩ := hxG x hxG' P hP
      have hmb := Erdos821.S2High.tiltedMu_group_mass_bounds F P x (N x) hP hcut
      have hμ : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < tiltedMu F P (N x) g.val q :=
        fun g q => ((hmb g).1 q).1
      have hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ q : P.Prime g.val, tiltedMu F P (N x) g.val q :=
        fun g => (hmb g).2.1
      have hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
          1 / 2 ≤ ∑ q ∈ Finset.univ.filter (fun q => q ∉ forb), tiltedMu F P (N x) g.val q :=
        fun g forb hcard => by
            have hsmall : J * (2 / (F.vMin * Real.exp (L x ^ F.c))) ≤ 1 / 2 := (by
                  rw [show (J : ℝ) * (2 / (F.vMin * E)) = 2 * J / (F.vMin * E) by ring,
                    div_le_iff₀ (by positivity)]
                  linarith)
            classical
            have hm := Erdos821.S2High.tiltedMu_group_mass_bounds F P x (N x) hP hcut g
            let a : ℝ := 2 / (F.vMin * Real.exp (L x ^ F.c))
            have hden : 0 < F.vMin * Real.exp (L x ^ F.c) :=
              mul_pos F.vMin_pos (Real.exp_pos _)
            have hbad : ∑ p ∈ forb, tiltedMu F P (N x) g.val p ≤ J * a := by
              calc
                _ ≤ ∑ p ∈ forb, a :=
                  Finset.sum_le_sum fun p hp => by grind
                _ = forb.card * a := by simp
                _ ≤ _ := by
                  gcongr
            have hsplit : ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p =
                ∑ p ∈ Finset.univ.filter (fun p => p ∈ forb),
                  tiltedMu F P (N x) g.val p +
                ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb),
                  tiltedMu F P (N x) g.val p := by
              rw [← Finset.sum_filter_add_sum_filter_not
                (s := Finset.univ) (p := fun p => p ∈ forb)]
            have hfilter : Finset.univ.filter (fun p => p ∈ forb) = forb := by
              ext p
              simp
            grind
      set CG : ℝ := Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card with hCGdef
      have hCG0 : 0 ≤ CG := by positivity
      have hL0 : 0 < L x := by linarith
      have hCE0 : 0 ≤ L x ^ Ca := Real.rpow_nonneg hL0.le _
      have hEw := hxE x hxE' P hP (Erdos821.S2High.majorantModel A)
        (by rwa [Erdos821.S2High.majorantModel_patternMass]) theta
      have hIBM := hxB x hxB' P hP m A
      have hIBM0 : 0 ≤ Erdos821.S2Core.initialMemoryBoundaryMass A (N x) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc _
          ≤ _ :=
            Erdos821.P3High.highRank_le_assign A (N x) (memoryCutoff x) r.rho theta pi hpi
        _ ≤ _ :=
            Finset.sum_le_sum fun values _ => Erdos821.P3High.prescribed_sum_le A (N x) (memoryCutoff x) r.rho theta
              r.v CG (L x ^ Ca) r.v_gt.le hCG0 hCE0 hμ hmass1 hmassJ (by
                  intro i s
                  have h := hGR F P J _ r hV hbase hsum2 1 (Or.inl rfl) i s
                  exact ⟨h.1, h.2.1⟩) (by
                  intro i s
                  have h := (hEw i).1 s
                  rwa [show (fun t => ‖(Erdos821.S2Core.absoluteMemoryEdgeKernel (Erdos821.S2High.majorantModel A) (N x) r.rho theta i .all s t : ℂ)‖ * P.memoryWeight r.v t) = fun t => Erdos821.S2Core.absoluteMemoryEdgeKernel (Erdos821.S2High.majorantModel A) (N x) r.rho theta i .all s t * P.memoryWeight r.v t by
                      funext t
                      rw [Complex.norm_real, Real.norm_of_nonneg
                        (Erdos821.P3Tail.edgeKernel_nonneg _ _ _ _ _ _ _)]] at h) (Erdos821.S2High.performedAddressSet pi)
              (Erdos821.P3High.blockTarget pi hpi values)
        _ = _ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left (show ∑ values : Erdos821.S2High.PivotAssignment pi hpi, ∏ j ∈ Erdos821.S2High.performedAddressSet pi, 2 * Erdos821.P3High.muHat F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.birthAddressGroup ((Fintype.equivFin _).symm j)) (Erdos821.P3High.blockTarget pi hpi values j) ≤ (16 / (F.vMin * Real.exp (L x ^ F.c))) ^ birthRank pi by
                have hμ := fun g q => (((Erdos821.S2High.tiltedMu_group_mass_bounds F P x (Erdos821.Blueprint.Graph.N x) hP hcut) g).1 q).1
                set X : ℝ := 2 / (F.vMin * Real.exp (L x ^ F.c)) with hX
                have hX0 : 0 ≤ X := by
                  rw [hX]
                  exact div_nonneg (by norm_num) (mul_nonneg F.vMin_pos.le (Real.exp_pos _).le)
                let H : (C : {C // C ∈ pi}) → P.Prime (Erdos821.S2High.blockPivotGroup pi hpi C).val → ℝ := fun C p =>
                  ∏ j ∈ C.val, 2 * Erdos821.P3High.muHat F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.birthAddressGroup ((Fintype.equivFin _).symm j)) p.val
                rw [Finset.sum_congr rfl (fun v _ => (show ∀ values : Erdos821.S2High.PivotAssignment pi hpi, ∏ j ∈ Erdos821.S2High.performedAddressSet pi, 2 * Erdos821.P3High.muHat F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.birthAddressGroup ((Fintype.equivFin _).symm j)) (Erdos821.P3High.blockTarget pi hpi values j) = ∏ C : {C // C ∈ pi}, H C (values C) by
                    intro values
                    unfold Erdos821.S2High.performedAddressSet
                    rw [Finset.prod_biUnion (s := pi) (t := id) (by exact hpi.2), ← Finset.prod_coe_sort pi]
                    apply Finset.prod_congr rfl
                    intro C _
                    apply Finset.prod_congr rfl
                    intro j hj
                    have hjU : j ∈ Erdos821.S2High.performedAddressSet pi := Finset.mem_biUnion.2 ⟨C.val, C.property, hj⟩
                    have hb : Erdos821.P3High.blockTarget pi hpi values j = (values C).val := by
                      unfold Erdos821.P3High.blockTarget
                      rw [dite_eq_left hjU, show Erdos821.S2High.blockContaining pi j hjU = ⟨C.val, C.property⟩ by
                          apply Subtype.ext
                          by_contra hne
                          exact (Finset.disjoint_left.mp (hpi.2 (Erdos821.S2High.blockContaining pi j hjU).property C.property hne) (Erdos821.S2High.blockContaining_mem pi j hjU)) hj]
                    grind) v), show ∑ values : Erdos821.S2High.PivotAssignment pi hpi, ∏ C : {C // C ∈ pi}, H C (values C) = ∏ C : {C // C ∈ pi}, ∑ p : P.Prime (Erdos821.S2High.blockPivotGroup pi hpi C).val, H C p by
                    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
                    rfl, show 16 / (F.vMin * Real.exp (L x ^ F.c)) = 8 * X by ring]
                calc _
                    ≤ _ :=
                      Finset.prod_le_prod₀ (fun C _ => Finset.sum_nonneg fun p _ =>
                        Finset.prod_nonneg fun j _ => mul_nonneg two_pos.le (Erdos821.P3High.muHat_nonneg F P (Erdos821.Blueprint.Graph.N x) hμ _ _))
                        (fun C _ => (show ∀ C : {C // C ∈ pi}, ∑ p : P.Prime (Erdos821.S2High.blockPivotGroup pi hpi C).val, H C p ≤ (8 * X) ^ (C.val.card - 1) by
                            intro C
                            have hk : 2 ≤ C.val.card := hpi.1 C.val C.property
                            have hle : ∀ p, H C p ≤ (2 * tiltedMu F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.blockPivotGroup pi hpi C).val p) ^ C.val.card := by
                              intro p
                              rw [← Finset.prod_const]
                              apply Finset.prod_le_prod₀
                              · intro j _
                                exact mul_nonneg two_pos.le (Erdos821.P3High.muHat_nonneg F P (Erdos821.Blueprint.Graph.N x) hμ _ _)
                              · intro j _
                                exact mul_le_mul_of_nonneg_left (by
                                    by_cases hg : Erdos821.S2High.birthAddressGroup ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) (Erdos821.Blueprint.Graph.N x) (Erdos821.Blueprint.Graph.memoryCutoff x))).symm j) =
                                        Erdos821.S2High.blockPivotGroup pi hpi C
                                    · rw [hg, Erdos821.P3High.muHat_of_mem]
                                    · have h0 : Erdos821.P3High.muHat F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.birthAddressGroup ((Fintype.equivFin _).symm j)) p.val = 0 := by
                                        unfold Erdos821.P3High.muHat
                                        rw [dite_eq_right]
                                        intro hmem
                                        exact hg (by
                                            by_contra hne
                                            exact (Finset.disjoint_left.mp (P.disjoint (Erdos821.S2High.birthAddressGroup ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) (Erdos821.Blueprint.Graph.N x) (Erdos821.Blueprint.Graph.memoryCutoff x))).symm j)).val (Erdos821.S2High.blockPivotGroup pi hpi C).val (by grind)) hmem) p.property)
                                      grind) two_pos.le
                            have hmom := show ∑ p : P.Prime (Erdos821.S2High.blockPivotGroup pi hpi C).val, tiltedMu F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.blockPivotGroup pi hpi C).val p ^ C.val.card ≤ 2 * (2 / (F.vMin * Real.exp (L x ^ F.c))) ^ (C.val.card - 1) by
                                have hk : 1 ≤ C.val.card := (by omega)
                                have hm := Erdos821.S2High.tiltedMu_group_mass_bounds F P x (Erdos821.Blueprint.Graph.N x) hP hcut (Erdos821.S2High.blockPivotGroup pi hpi C)
                                let a : ℝ := 2 / (F.vMin * Real.exp (L x ^ F.c))
                                have hden : 0 < F.vMin * Real.exp (L x ^ F.c) :=
                                  mul_pos F.vMin_pos (Real.exp_pos _)
                                have haPos : 0 < a := by positivity
                                calc
                                  _ ≤
                                      _ := by
                                    apply Finset.sum_le_sum
                                    intro p hp
                                    have hp0 : 0 ≤ tiltedMu F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.blockPivotGroup pi hpi C).val p := by grind
                                    have hpA : tiltedMu F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.blockPivotGroup pi hpi C).val p ≤ a := by
                                      grind
                                    calc
                                      _ =
                                          _ := by
                                        calc
                                          _ = _ :=
                                            (congrArg (fun j => tiltedMu F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.blockPivotGroup pi hpi C).val p ^ j)
                                              (Nat.sub_add_cancel hk)).symm
                                          _ = _ := by ring
                                      _ ≤ _ :=
                                        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hpA _) hp0
                                  _ = _ := by
                                    rw [← Finset.mul_sum]
                                  _ ≤ _ :=
                                    mul_le_mul_of_nonneg_left hm.2.2 (pow_nonneg haPos.le _)
                                  _ = _ := by
                                    ring
                            obtain ⟨r, hr⟩ : ∃ r, C.val.card = r + 1 := ⟨C.val.card - 1, by omega⟩
                            have hr1 : 1 ≤ r := by omega
                            calc ∑ p : P.Prime (Erdos821.S2High.blockPivotGroup pi hpi C).val, H C p
                                ≤ ∑ p : P.Prime (Erdos821.S2High.blockPivotGroup pi hpi C).val,
                                    (2 * tiltedMu F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.blockPivotGroup pi hpi C).val p) ^ C.val.card :=
                                  Finset.sum_le_sum fun p _ => hle p
                              _ = 2 ^ C.val.card * ∑ p : P.Prime (Erdos821.S2High.blockPivotGroup pi hpi C).val,
                                    tiltedMu F P (Erdos821.Blueprint.Graph.N x) (Erdos821.S2High.blockPivotGroup pi hpi C).val p ^ C.val.card := by
                                  rw [Finset.mul_sum]
                                  ring
                              _ ≤ 2 ^ C.val.card * (2 * X ^ (C.val.card - 1)) :=
                                  mul_le_mul_of_nonneg_left hmom (by positivity)
                              _ = 4 * (2 * X) ^ r := by rw [hr, Nat.add_sub_cancel, pow_succ, mul_pow]; ring
                              _ ≤ 4 ^ r * (2 * X) ^ r := by
                                  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
                                  calc (4 : ℝ) = _ := (pow_one 4).symm
                                    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr1
                              _ = (8 * X) ^ (C.val.card - 1) := by rw [hr, Nat.add_sub_cancel, ← mul_pow]; ring) C)
                  _ = _ := by
                      rw [Finset.prod_pow_eq_pow_sum, birthRank]
                      congr 1
                      exact Finset.sum_coe_sort pi (fun C => C.card - 1))
              (mul_nonneg (mul_nonneg (pow_nonneg hCG0 _) (pow_nonneg hCE0 _)) hIBM0)
        _ ≤ _ :=
            Erdos821.P3High.scalar_absorb _ CG Cv Ca _ _ _ hL2' hCG0 hCvb
              hIBM0 hIBM (by positivity)
        _ = _ := by ring
  fullNorm := by
      intro F r
      intro hGA hBoundary hEdge hTruncated hAbsorb E hE
      have hEplus : 0 < E + 1 := by linarith
      obtain ⟨Cv, hCv, xg, hGx⟩ := hGA
      obtain ⟨Eid, hEid, hTruncatedAt⟩ := hTruncated _ hEplus
      refine ⟨Eid, hEid, ?_⟩
      intro m C₁
      obtain ⟨J₀, hJ₀⟩ := hTruncatedAt m C₁
      obtain ⟨Ca, hCa⟩ := hEdge m C₁
      refine ⟨J₀, ?_⟩
      intro J hJ C₂
      obtain ⟨xtr, hxtr⟩ := hJ₀ J hJ C₂
      obtain ⟨xa, hxa⟩ := hCa J
      obtain ⟨xb, hxb⟩ := hBoundary F J
      let Ccap : ℝ := F.C₀ * (J + F.ell : ℕ)
      let Cpath : ℝ := Cv + max Ca 0 + 1
      have hJellNat : 0 < J + F.ell := by
        have hell := F.ell_pos
        omega
      have hCcap : 0 < Ccap := by
        dsimp [Ccap]
        exact mul_pos F.C₀_pos (by exact_mod_cast hJellNat)
      obtain ⟨xtail, hxtail⟩ := hAbsorb Ccap Cpath _ hCcap (by positivity) hEplus
      obtain ⟨xscale, hxscale⟩ :=
        Filter.eventually_atTop.1 ((show Filter.Tendsto (fun x : ℝ => L x) Filter.atTop Filter.atTop by simpa [L] using Real.tendsto_log_atTop).eventually_ge_atTop 2)
      let x3 : ℝ := max xtail xscale
      let x2 : ℝ := max xtr x3
      let x1 : ℝ := max xa x2
      let xlower : ℝ := max xb x1
      let x₀ : ℝ := max xg xlower
      refine ⟨x₀, ?_⟩
      intro x hx P hP A hA hk0 hk hId theta
      have hxlower := (le_max_right xg xlower).trans hx
      have hx1 := (le_max_right xb x1).trans hxlower
      have hx2 := (le_max_right xa x2).trans hx1
      have hx3 := (le_max_right xtr x3).trans hx2
      have hxbx : xb ≤ x := (le_max_left xb x1).trans hxlower
      have hxax : xa ≤ x := (le_max_left xa x2).trans hx1
      have hxtrx : xtr ≤ x := (le_max_left xtr x3).trans hx2
      have hxtailx : xtail ≤ x := (le_max_left xtail xscale).trans hx3
      have hLtwo := hxscale x (show xscale ≤ x from (le_max_right xtail xscale).trans hx3)
      have hLone : 1 ≤ L x := by linarith
      have hLpos : 0 < L x := by linarith
      have hNpos : 1 ≤ N x := by
        have hR : 1 ≤ R x := by
          dsimp [R]
          exact Nat.one_le_ceil_iff.mpr
            (lt_of_lt_of_le (by norm_num)
              (Real.one_le_rpow hLone (by norm_num)))
        dsimp [N]
        omega
      obtain ⟨hV, hBase, hMu, hCGle⟩ := hGx x ((le_max_left xg xlower).trans hx) P hP
      let CG : ℝ :=
        Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card
      let CE : ℝ := L x ^ Ca
      let Cedge : ℝ := max Ca 0
      let U : ℝ := L x ^ (-(E + 1) * (N x : ℝ))
      let V : ℝ := L x ^ (Cpath * (N x + 1 : ℕ))
      have hCG0 : 0 ≤ CG := by
        positivity
      have hCE0 : 0 ≤ CE := by
        positivity
      let cap : ℕ := N x * ((J + F.ell) * Fintype.card P.BigGroup)
      have hbig : Fintype.card P.BigGroup ≤ F.C₀ * T x := by
        rw [show (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) by
            congr 1
            simp only [PrimeGroups.bigGroups, Fintype.card_subtype]]
        exact hP.2.2.2.1
      have hcap : cap ≤ Ccap * (N x : ℝ) * T x := by
        calc
          _ = (N x : ℝ) * ((J + F.ell : ℕ) : ℝ) *
              (Fintype.card P.BigGroup : ℝ) := by
                simp [cap, Nat.cast_mul, Nat.cast_add, mul_assoc]
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left hbig (by positivity)
          _ = Ccap * (N x : ℝ) * T x := by
            ring
      have hpathcost : CG ^ (N x + 1) * CE ^ N x *
          Erdos821.S2Core.initialMemoryBoundaryMass A (N x) ≤ V := by
        have hCGpow : CG ^ (N x + 1) ≤ (L x ^ Cv) ^ (N x + 1) :=
          pow_le_pow_left₀ hCG0 (by omega) _
        have hCEpow : CE ^ N x ≤ (L x ^ Cedge) ^ N x :=
          pow_le_pow_left₀ hCE0 (by
              dsimp [CE, Cedge]
              exact Real.rpow_le_rpow_of_exponent_le hLone (le_max_left Ca 0)) _
        have halpha :
            Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ) + 1 ≤
              Cpath * (N x + 1 : ℕ) := by
          change Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ) + 1 ≤
            (Cv + Cedge + 1) * (N x + 1 : ℕ)
          push_cast
          nlinarith [show 0 ≤ Cedge from le_max_right _ _]
        have htwo :
            2 * L x ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) ≤ V := by
          calc
            _ ≤
                _ := by
              let alpha : ℝ := Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)
              have hnonneg : 0 ≤ L x ^ alpha := Real.rpow_nonneg hLpos.le _
              calc
                _ = _ := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hLtwo hnonneg
                _ = L x ^ alpha * L x := by ring
                _ = _ := show L x ^ alpha * L x = L x ^ (alpha + 1) by simpa only [Real.rpow_one] using (Real.rpow_add hLpos alpha 1).symm
                _ = _ := by ring
            _ ≤ V := by
              dsimp [V]
              gcongr
        calc
          _ ≤
            _ :=
              mul_le_mul_of_nonneg_left (hxb x hxbx P hP m A) (by positivity)
          _ = 2 * (CG ^ (N x + 1) * CE ^ N x) := by ring
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (show CG ^ (N x + 1) * CE ^ N x ≤ (L x ^ Cv) ^ (N x + 1) * (L x ^ Cedge) ^ N x from mul_le_mul hCGpow hCEpow (pow_nonneg hCE0 _)
                  (pow_nonneg (Real.rpow_nonneg hLpos.le _) _)) (by norm_num)
          _ = _ := by rw [show (L x ^ Cv) ^ (N x + 1) * (L x ^ Cedge) ^ N x = L x ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) by
              rw [← Real.rpow_natCast (L x ^ Cv) (N x + 1),
                ← Real.rpow_natCast (L x ^ Cedge) (N x)]
              rw [← Real.rpow_mul hLpos.le Cv (N x + 1 : ℕ),
                ← Real.rpow_mul hLpos.le Cedge (N x : ℝ)]
              rw [← Real.rpow_add hLpos]]
          _ ≤ V := htwo
      have hfull := Erdos821.S2Core.full_memory_norm_le_two A (N x) (memoryCutoff x)
        r.rho r.v theta CG CE U V (by linarith [r.v_gt]) hCG0 hCE0 (by
            intro i s
            have hrow := Erdos821.S2Core.GhostRowsTask_proof F P J (N x) r
              hV hBase hMu (2 : ℝ) (Or.inr rfl) i s
            exact ⟨hrow.1, by simpa [CG] using hrow.2.1⟩) (by
            intro i s
            have hW : WeightedBounds (P.memoryMass F J (N x)) (P.memoryWeight r.v)
                (fun s t => (Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i
                  .all s t : ℂ)) (L x ^ Ca) := hxa x hxax P hP A hA theta i
            have hrow := hW.1 s
            have hnorm (t : P.MemoryState (J + F.ell)) :
                ‖(Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i
                  .all s t : ℂ)‖ =
                  Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t :=
              Erdos821.P3Edge.norm_cast_absolute A (N x) r.rho theta i s t
            refine ⟨?_, ?_⟩
            · simpa only [hnorm] using hrow.1
            · simpa only [hnorm, CE] using hrow.2)
        (by simpa [U] using hxtr x hxtrx P hP A hA hk0 hk hId theta) hpathcost (by simpa [cap, U, V] using hxtail x hxtailx cap hcap)
      have hLpow : 2 ≤ L x ^ (N x : ℝ) := by
        calc
          2 ≤ L x := hLtwo
          _ = _ := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hLone (by exact_mod_cast hNpos)
      have hinv : L x ^ (-(N x : ℝ)) ≤ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hLpos.le]
        simpa [one_div] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hLpow
      have habsorb : 2 * U ≤ L x ^ (-E * (N x : ℝ)) := by
        change 2 * L x ^ (-(E + 1) * (N x : ℝ)) ≤ _
        rw [show -(E + 1) * (N x : ℝ) = -E * (N x : ℝ) + -(N x : ℝ) by ring, Real.rpow_add hLpos]
        calc
          _ =
              L x ^ (-E * (N x : ℝ)) *
                (2 * L x ^ (-(N x : ℝ))) := by ring
          _ ≤ L x ^ (-E * (N x : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (by nlinarith [hinv])
              (Real.rpow_nonneg hLpos.le _)
          _ = L x ^ (-E * (N x : ℝ)) := by ring
      exact hfull.trans habsorb
  reconstruction := Erdos821.S2Hist.HistoryReconstructionTask_proof
  residues := Erdos821.S2Resid.residueFactorizationTask_proof
  physicalPaths := Erdos821.S2Core.PhysicalPathExpansionTask_proof
  absoluteRoot := Erdos821.S2Root.AbsoluteClosedRootTask_proof
  crt := @Erdos821.P3Core.uniform_residue_replacement_proof
