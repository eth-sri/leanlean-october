module

public import Erdos821.S2.SpanMarkWeightTask

/-! The original mark coefficient, separated into its V normalization and
the prime's single reciprocal baseline charge. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Mark

open Erdos821.Blueprint.Graph Erdos821.S2Core

theorem tiltedMu_eq_Vinv_mul_charge (F) (P) (n)
    (g) (p) :
    tiltedMu F P n g p = (P.V g)⁻¹ * (p.val * baselinePrime F n p.val)⁻¹ := by
  simp [tiltedMu, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

section
variable {F : FixedData} {P : PrimeGroups}

section
variable {J m n : ℕ} {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup)

def freshTargetSlots  :=
  Finset.univ.filter (fun j => ¬(A.pattern (Q.pattern i)).shared g.val j ∧
    j ∉ Q.promotionSlots S i g)

theorem freshTargetSlots_card :
    (freshTargetSlots Q S i g).card + (Q.promotionSlots S i g).card =
      (A.pattern (Q.pattern i)).t g.val := by
  classical
  let ν := A.pattern (Q.pattern i)
  let U : Finset (Fin (J + F.ell)) := Finset.univ.filter (fun j => ¬ν.shared g.val j)
  let B := Q.promotionSlots S i g
  have hset : freshTargetSlots Q S i g = U \ B := by
    ext j
    simp [freshTargetSlots, U, B, ν, Finset.mem_sdiff, Finset.mem_filter]
  calc
    _ = (U \ B).card + B.card := by grind
    _ = U.card := Finset.card_sdiff_add_card_eq_card (show B ⊆ U by
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2.1
        grind)
    _ = _ := by simpa [U, ν] using (show (Finset.univ.filter (fun j : Fin (J + F.ell) => ¬ν.shared g.val j)).card = ν.t g.val by
        classical
        let U : Finset (Fin (J + F.ell)) := Finset.univ.filter (fun j => ¬ν.shared g.val j)
        let S : Finset (Fin (J + F.ell)) := Finset.univ.filter (ν.shared g.val)
        let R : Finset (Fin J) := Finset.univ \ ν.changed g.val
        have hpartition : S.card + U.card = J + F.ell := by
          simpa using Finset.card_filter_add_card_filter_not
            (s := Finset.univ)
            (p := ν.shared g.val)
        have hR : R.card + (ν.changed g.val).card = J := by
          simpa [R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ν.changed g.val))
        rw [show S.card = R.card by
            rw [show S = R.image ν.slot by
                ext j
                simp [S, R, Pattern.shared, and_comm, eq_comm]]
            exact Finset.card_image_of_injective _ (by
                intro i j hij
                apply Fin.ext
                simpa [Pattern.slot] using congrArg Fin.val hij)] at hpartition
        change U.card = ν.t g.val
        dsimp [Pattern.t]
        omega)
    _ = _ := by rfl

end

theorem initialMark_factorization {M n }
    (g) (a : Fin M → P.Prime g) :
    ∏ j : Fin M, tiltedMu F P n g (a j) =
      P.V g ^ (-(M : ℤ)) *
        ∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹ := by
  calc
    _ = ∏ j : Fin M, (P.V g)⁻¹ * ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹ := by
      grind [tiltedMu_eq_Vinv_mul_charge]
    _ = (P.V g)⁻¹ ^ M *
        ∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹ := by
      rw [Finset.prod_mul_distrib]
      simp
    _ = P.V g ^ (-(M : ℤ)) *
        ∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹ := by
      simp

end

theorem spanWeight_scalarFactor {F } {P } {J m n }
    {A : Model F P J m} (Q : ResiduePath A n) (S)
    (g) (p)
    (hvalid : Q.spanValid g p (S g p)) :
    (match S g p with
      | none => 1
      | some (birth, _) => if birth ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val)⁻¹ else 1) *
      ∏ i : Fin (n + 1), Q.spanGhostFactor S i g p =
        Q.spanWeight g p (S g p) := by
  classical
  cases hspan : S g p with
  | none =>
      simp [hspan, ResiduePath.spanWeight, ResiduePath.spanGhostFactor, ResiduePath.ghostBirthAt, ResiduePath.ghostStopAt,
        ResiduePath.pendingBefore, ResiduePath.pendingAfter, by simpa [hspan, ResiduePath.spanValid] using hvalid]
  | some pair =>
      rcases pair with ⟨birth, stop⟩
      simpa [hspan] using
        by
            classical
            let I : Finset (Fin (n + 1)) := Finset.univ.filter
              (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p)
            rw [show ∏ i : Fin (n + 1), Q.spanGhostFactor S i g p = (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth * (p.val * baselinePrime F n p.val : ℝ)⁻¹) * (if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) * ∏ i ∈ Finset.univ.filter (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p), if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then visitQ F.q n i else 1 by
                classical
                let active := Q.activeVisits g p
                let charge : ℝ := (p.val * baselinePrime F n p.val)⁻¹
                have hbeforeafter (i : Fin (n + 1)) :
                    Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
                      (Q.offset i - Q.spanAnchor (S g p) : ZMod p.val) = 0 ↔
                      birth < i ∧ i < stop ∧ i ∉ active ∧
                        ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 := by
                  simp only [ResiduePath.pendingBefore, ResiduePath.pendingAfter, hspan,
                    ResiduePath.spanAnchor]
                  grind
                have hbirth (i : Fin (n + 1)) :
                    Q.ghostBirthAt g p (S g p) i ↔ i = birth ∧ birth ∉ active := by
                  simp only [ResiduePath.ghostBirthAt, hspan]
                  grind
                have hstop (i : Fin (n + 1)) :
                    Q.ghostStopAt g p (S g p) i ↔ i = stop ∧ stop ∉ active := by
                  simp only [ResiduePath.ghostStopAt, hspan]
                  grind
                have hpoint (i : Fin (n + 1)) :
                    Q.spanGhostFactor S i g p =
                      (if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) *
                      (if i = stop ∧ stop ∉ active then -eta F n stop else 1) *
                      if birth < i ∧ i < stop ∧ i ∉ active ∧
                          ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
                        then visitQ F.q n i else 1 := by
                  simp only [ResiduePath.spanGhostFactor, hbirth i, hstop i, hbeforeafter i]
                  grind
                have hbprod :
                    (∏ i : Fin (n + 1), if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) =
                      if birth ∈ active then 1 else -eta F n birth * charge := by
                  by_cases hb : birth ∈ active
                  · simp [hb]
                  · have hfac (i : Fin (n + 1)) :
                        (if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) =
                          if i = birth then -eta F n birth * charge else 1 := by
                      by_cases hi : i = birth <;> simp [hi, hb]
                    simp_rw [hfac]
                    simp [Finset.prod_ite_eq', hb]
                have hsprod :
                    (∏ i : Fin (n + 1), if i = stop ∧ stop ∉ active then -eta F n stop else 1) =
                      if stop ∈ active then 1 else -eta F n stop := by
                  by_cases hs : stop ∈ active
                  · simp [hs]
                  · have hfac (i : Fin (n + 1)) :
                        (if i = stop ∧ stop ∉ active then -eta F n stop else 1) =
                          if i = stop then -eta F n stop else 1 := by
                      by_cases hi : i = stop <;> simp [hi, hs]
                    simp_rw [hfac]
                    simp [Finset.prod_ite_eq', hs]
                have hiprod :
                    (∏ i : Fin (n + 1),
                      if birth < i ∧ i < stop ∧ i ∉ active ∧
                          ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
                        then visitQ F.q n i else 1) =
                    ∏ i ∈ Finset.univ.filter (fun i => birth < i ∧ i < stop ∧ i ∉ active),
                      if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
                        then visitQ F.q n i else 1 := by
                  calc
                    _ = ∏ i : Fin (n + 1),
                        if birth < i ∧ i < stop ∧ i ∉ active then
                          if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
                            then visitQ F.q n i else 1
                        else 1 := by
                      apply Finset.prod_congr rfl
                      intro i hi
                      by_cases hbi : birth < i
                      · by_cases hiz : i < stop
                        · by_cases hnot : i ∉ active <;> by_cases hz :
                              ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 <;>
                            simp [hbi, hiz, hnot, hz]
                        grind
                      grind
                    _ = _ := (Finset.prod_filter _ _).symm
                calc
                  _ = ∏ i : Fin (n + 1),
                      (if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) *
                        (if i = stop ∧ stop ∉ active then -eta F n stop else 1) *
                        if birth < i ∧ i < stop ∧ i ∉ active ∧
                            ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
                          then visitQ F.q n i else 1 := by
                    apply Finset.prod_congr rfl
                    intro i hi
                    exact hpoint i
                  _ = _ := by
                    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hbprod, hsprod, hiprod]]
            unfold ResiduePath.spanWeight
            rw [show Finset.prod I (fun i => if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then visitQ F.q n i else 1) = Finset.prod I (fun i => 1 - eta F n i * if (Q.offset i - Q.offset birth : ZMod p.val) = 0 then 1 else 0) by
                apply Finset.prod_congr rfl
                intro i hi
                by_cases hz : ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
                · simp [show Q.offset i - (Q.offset birth : ZMod p.val) = 0 by grind, eta]
                grind]
            let c : ℝ := (p.val * baselinePrime F n p.val)⁻¹
            have hbirthFactor :
                (if birth ∈ Q.activeVisits g p then c else 1) *
                  (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth * c) =
                    c * if birth ∈ Q.activeVisits g p then 1 else -eta F n birth := by
              grind
            grind

section
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m} (Q : ResiduePath A n)

theorem activeVisits_iff_label (g)
    (p) (i) :
    i ∈ Q.activeVisits g p ↔ ∃ j, Q.labels i g.val j = p := by
  simp [ResiduePath.activeVisits]

theorem active_birth_has_freshTarget (S)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (i) (g) (p) (stop)
    (hspan : S g p = some (i.succ, stop))
    (hactive : i.succ ∈ Q.activeVisits g p) :
    ∃ j, j ∈ freshTargetSlots Q S i g ∧ Q.target i g.val j = p := by
  classical
  let ν := A.pattern (Q.pattern i)
  obtain ⟨h, hlabel⟩ := (activeVisits_iff_label Q g p i.succ).mp hactive
  let j := (Q.targetPerm i g.val).symm h
  have htarget : Q.target i g.val j = p := by
    dsimp [j, ResiduePath.target, PrimeGroups.act]
    simpa using hlabel
  have hnotShared : ¬ν.shared g.val j := by
    intro hshared
    have hlabel' : Q.labels i.castSucc g.val (Q.sourcePerm i g.val j) = p := by
      simpa [ResiduePath.source, PrimeGroups.act] using ((hQ.2 i).1 g.val j hshared).trans htarget
    have hv := hS g p
    rw [hspan] at hv
    have hpos : i.castSucc < i.succ := by
      apply Fin.lt_def.mpr
      simp
    have hbound := (hv.2.2.1 i.castSucc (by grind [activeVisits_iff_label])).1
    grind
  have hnotPromotion : j ∉ Q.promotionSlots S i g := by
    intro hj
    have hmem := (Finset.mem_filter.mp ((Finset.mem_filter.mp hj).2.2)).2
    rw [htarget, hspan] at hmem
    simp [ResiduePath.pendingAfter] at hmem
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htarget⟩
  grind

end

theorem SpanMarkWeightTask_proof : Erdos821.S2Core.SpanMarkWeightTask := by
  intro F P J m n A Q S hQ hS hk g hV
  classical
  let initialCharge :=
    (∏ j : Fin (J + F.ell),
      ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val)⁻¹)
  let freshCharge :=
    (∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g,
      ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val)⁻¹)
  let ghostFactor :=
    (∏ i : Fin (n + 1), ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p)
  have hinitV :
      ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j) =
        P.V g.val ^ (-(J + F.ell) : ℤ) * initialCharge := by
    calc
      _ = _ :=
        initialMark_factorization   (M := J + F.ell) (n := n)
          g.val _
      _ = _ := by
        congr 1
  have hedge (i : Fin n) :
      (∏ j : Fin (J + F.ell),
        if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
        else tiltedMu F P n g.val (Q.target i g.val j)) *
          P.V g.val ^ (-((Q.promotionSlots S i g).card : ℤ)) =
        P.V g.val ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) *
          ∏ j ∈ freshTargetSlots Q S i g,
            ((Q.target i g.val j).val * baselinePrime F n
              (Q.target i g.val j).val)⁻¹ :=
    by
        classical
        let ν := A.pattern (Q.pattern i)
        let B := Q.promotionSlots S i g
        let U : Finset (Fin (J + F.ell)) := Finset.univ.filter (fun j => ¬ν.shared g.val j)
        let W := freshTargetSlots Q S i g
        have hset : W = U \ B := by
          ext j
          simp [freshTargetSlots, U, W, B, ν, Finset.mem_sdiff, Finset.mem_filter]
        have hprod :
            (∏ j : Fin (J + F.ell),
              if ν.shared g.val j ∨ j ∈ B then 1 else tiltedMu F P n g.val (Q.target i g.val j)) =
              ∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j) := by
          calc
            _ = ∏ j : Fin (J + F.ell),
                if j ∈ W then tiltedMu F P n g.val (Q.target i g.val j) else 1 := by
              grind
            _ = ∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j) := by simp
        have htilt :
            ∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j) =
              (P.V g.val)⁻¹ ^ W.card *
                ∏ j ∈ W,
                  ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹ := by
          calc
            _ = ∏ j ∈ W,
                (P.V g.val)⁻¹ *
                  ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹ := by
              grind [tiltedMu_eq_Vinv_mul_charge]
            _ = _ := by
              rw [Finset.prod_mul_distrib]
              simp
        have hcard : W.card + B.card = ν.t g.val := by
          grind [freshTargetSlots_card]
        have hpow :
            (P.V g.val)⁻¹ ^ W.card * P.V g.val ^ (-(B.card : ℤ)) =
              P.V g.val ^ (-(ν.t g.val : ℤ)) := by
          rw [show (P.V g.val)⁻¹ ^ W.card =
            P.V g.val ^ (-(W.card : ℤ)) by simp, ← zpow_add₀ hV]
          grind
        grind
  have hedges :
      ∏ i : Fin n,
        (∏ j : Fin (J + F.ell),
          if (A.pattern (Q.pattern i)).shared g.val j ∨
              j ∈ Q.promotionSlots S i g then 1
          else tiltedMu F P n g.val (Q.target i g.val j)) *
          P.V g.val ^ (-((Q.promotionSlots S i g).card : ℤ)) =
      (∏ i : Fin n,
        P.V g.val ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) * freshCharge := by
    calc
      _ = ∏ i : Fin n,
          P.V g.val ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) *
            ∏ j ∈ freshTargetSlots Q S i g,
              ((Q.target i g.val j).val * baselinePrime F n
                (Q.target i g.val j).val)⁻¹ := by
        grind
      _ = _ := by
        rw [Finset.prod_mul_distrib]
  have hcharge := show (∏ j : Fin (J + F.ell), ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val : ℝ)⁻¹) * ∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g, ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹ = ∏ p : P.Prime g.val, match S g p with | none => (1 : ℝ) | some (birth, _) => if birth ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 by
      classical
      have hfresh (i : Fin n) := show ∏ j ∈ freshTargetSlots Q S i g, ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹ = ∏ p : P.Prime g.val, if (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 by
          classical
          calc
            _ = ∏ p ∈ (freshTargetSlots Q S i g).image (Q.target i g.val),
                (p.val * baselinePrime F n p.val)⁻¹ := by
              rw [Finset.prod_image (fun j hj k hk he => Q.target_injective hQ i g.val he)]
            _ = _ := by
              rw [show (freshTargetSlots Q S i g).image (Q.target i g.val) = Finset.univ.filter (fun p : P.Prime g.val => (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p) by
                  classical
                  ext p
                  constructor
                  · intro hp
                    obtain ⟨j, hj, htarget⟩ := Finset.mem_image.mp hp
                    obtain ⟨stop, hborn⟩ := show ∃ stop, S g (Q.target i g.val j) = some (i.succ, stop) by
                        classical
                        let ν := A.pattern (Q.pattern i)
                        let p := Q.target i g.val j
                        have hfresh := (Finset.mem_filter.mp hj).2
                        have htarget := Q.target_activeVisit i g j
                        have hnotPrev : i.castSucc ∉ Q.activeVisits g p := by
                          intro hprev
                          obtain ⟨h, hlab⟩ := (activeVisits_iff_label Q g p i.castSucc).mp hprev
                          let js := (Q.sourcePerm i g.val).symm h
                          have hsource : Q.source i g.val js = Q.target i g.val j := by
                            calc
                              _ = _ := by
                                simp [ResiduePath.source, PrimeGroups.act, js]
                              _ = p := hlab
                              _ = _ := rfl
                          have hhitA := Q.span_active_hit S hS i.castSucc g p hprev
                          have hhitB := Q.span_active_hit S hS i.succ g p htarget
                          have hdivA : (p.val : ℤ) ∣ Q.offset i.castSucc - Q.spanAnchor (S g p) :=
                            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hhitA
                          let kk : ℤ := if edgeForward i then A.k else -A.k
                          have hstep : Q.step i = kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
                            dsimp [ResiduePath.step, kk, edgeDelta]
                            grind
                          have hoff : Q.offset i.succ - Q.spanAnchor (S g p) =
                              Q.offset i.castSucc - Q.spanAnchor (S g p) +
                                kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
                            rw [residuePath_offset_succ, hstep]
                            ring
                          have hdivB : (p.val : ℤ) ∣
                              Q.offset i.castSucc - Q.spanAnchor (S g p) +
                                kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
                            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hhitB
                            grind
                          have hkk : ¬ (p.val : ℤ) ∣ kk := by
                            dsimp [kk]
                            by_cases hf : edgeForward i
                            · grind
                            · simpa [hf] using hk g p
                          have hdivA' : ((Q.source i g.val js).val : ℤ) ∣
                              Q.offset i.castSucc - Q.spanAnchor (S g p) := by
                            grind
                          have hdivB' : ((Q.source i g.val js).val : ℤ) ∣
                              Q.offset i.castSucc - Q.spanAnchor (S g p) +
                                kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
                            grind
                          have hkk' : ¬ ((Q.source i g.val js).val : ℤ) ∣ kk := by
                            grind
                          exact hfresh.1 (Erdos821.S2Core.active_both_shared ν (Q.source i) (Q.target i)
                                (Q.free i) (Q.source_injective hQ i) (Q.target_injective hQ i)
                                (hQ.2 i).1 (hQ.2 i).2 g.val js j hsource
                                (Q.offset i.castSucc - Q.spanAnchor (S g p)) kk
                                hdivA' hdivB' hkk').2.1
                        rcases hspan : S g p with _ | ⟨birth, stop⟩
                        · have hnone := hS g p
                          rw [hspan] at hnone
                          simp [ResiduePath.spanValid] at hnone
                          grind
                        · have hv := hS g p
                          rw [hspan] at hv
                          have hbounds := hv.2.2.1 i.succ htarget
                          by_cases heq : birth = i.succ
                          · grind
                          · have hlt : birth < i.succ := lt_of_le_of_ne hbounds.1 heq
                            have hltVal : birth.val < i.val + 1 := by
                              grind
                            have hlePrevVal : birth.val ≤ i.val := by omega
                            have hstopLeVal : i.val + 1 ≤ stop.val := by
                              grind
                            have hltStopVal : i.val < stop.val := by omega
                            have hlePrev : birth ≤ i.castSucc := by
                              grind
                            have hltStop : i.castSucc < stop := by
                              grind
                            have hpending : Q.pendingAfter g p (some (birth, stop)) i.castSucc := by
                              change birth ≤ i.castSucc ∧ i.castSucc < stop ∧ i.castSucc ∉ Q.activeVisits g p
                              grind
                            have hpendingPrime : p ∈ Q.pendingAfterPrimes S i.castSucc g := by
                              apply Finset.mem_filter.mpr
                              grind
                            have hprom : j ∈ Q.promotionSlots S i g := by
                              apply Finset.mem_filter.mpr
                              grind
                            grind
                    apply Finset.mem_filter.mpr
                    refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
                    · grind
                    · simpa [htarget] using Q.target_activeVisit i g j
                  grind [active_birth_has_freshTarget]]
              symm
              simpa using Fintype.prod_ite_mem
                (s := Finset.univ.filter (fun p =>
                  (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p))
                (f := fun p => (p.val * baselinePrime F n p.val)⁻¹)
      calc
        _ = _ := by
          rw [show ∏ j : Fin (J + F.ell), ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val : ℝ)⁻¹ = ∏ p : P.Prime g.val, if 0 ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 by
              classical
              let f := fun j => Q.labels 0 g.val j
              calc
                _ = ∏ p ∈ Finset.univ.image f, (p.val * baselinePrime F n p.val)⁻¹ := by
                  rw [Finset.prod_image (fun j hj k hk he => hQ.1 0 g.val he)]
                _ = _ := by
                  rw [show Finset.univ.image f = Finset.univ.filter (fun p => 0 ∈ Q.activeVisits g p) by
                      ext p
                      simp [f, ResiduePath.activeVisits]]
                  symm
                  simpa using Fintype.prod_ite_mem
                    (s := Finset.univ.filter (fun p => 0 ∈ Q.activeVisits g p))
                    (f := fun p => (p.val * baselinePrime F n p.val)⁻¹), show ∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g, ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val)⁻¹ = ∏ i : Fin n, ∏ p : P.Prime g.val, if (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val)⁻¹ else 1 by grind, Finset.prod_comm]
        _ = _ := by
          rw [← Finset.prod_mul_distrib]
        _ = _ := by
          apply Finset.prod_congr rfl
          intro p hp
          exact show (if 0 ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) * (∏ i : Fin n, if (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) = match S g p with | none => (1 : ℝ) | some (birth, _) => if birth ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 by
              classical
              have hprod := show (∏ i : Fin n, if ∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) = if ∃ i : Fin n, ∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 by
                  classical
                  have huniq (i j : Fin n)
                      (hi : ∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p)
                      (hj : ∃ stop, S g p = some (j.succ, stop) ∧ j.succ ∈ Q.activeVisits g p) : i = j := by
                    grind
                  simpa using Fintype.prod_ite_eq_ite_exists
                    (fun i : Fin n => ∃ stop, S g p = some (i.succ, stop) ∧
                      i.succ ∈ Q.activeVisits g p) huniq
                    ((p.val * baselinePrime F n p.val)⁻¹)
              cases hspan : S g p with
              | none =>
                  have hactive : Q.activeVisits g p = ∅ := by
                    simpa [hspan, ResiduePath.spanValid] using hS g p
                  grind
              | some pair =>
                  rcases pair with ⟨birth, stop⟩
                  have hprod' :
                      (∏ i : Fin n,
                        if (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
                            i.succ ∈ Q.activeVisits g p then
                          (p.val * baselinePrime F n p.val)⁻¹ else 1) =
                      if ∃ i : Fin n, (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
                          i.succ ∈ Q.activeVisits g p then
                        (p.val * baselinePrime F n p.val)⁻¹ else 1 := by
                    simpa [hspan] using show (∏ i : Fin n, if (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) = if ∃ i : Fin n, (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 by grind
                  have hborn' :
                      (∃ i : Fin n, (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
                        i.succ ∈ Q.activeVisits g p) ↔
                      birth ≠ 0 ∧ birth ∈ Q.activeVisits g p := by
                    simpa [hspan, exists_and_left] using by
                        constructor
                        · grind
                        · rintro ⟨hb, hbact⟩
                          obtain ⟨i, hi⟩ := show ∃ i : Fin n, i.succ = birth by
                              have hbval : 0 < birth.val := by
                                grind
                              let i : Fin n := ⟨birth.val - 1, by omega⟩
                              refine ⟨i, ?_⟩
                              grind
                          grind
                  have hzero : 0 ∈ Q.activeVisits g p ↔ birth = 0 ∧ birth ∈ Q.activeVisits g p := by
                    constructor
                    · intro h0
                      have hle : birth.val ≤ 0 :=
                        Fin.le_iff_val_le_val.mp ((show Q.spanValid g p (some (birth, stop)) by simpa [hspan] using hS g p).2.2.1 0 h0).1
                      grind
                    grind
                  grind
  have hscalar : initialCharge * freshCharge * ghostFactor =
      ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
    calc
      _ = (∏ p : P.Prime g.val,
          match S g p with
          | none => 1
          | some (birth, _) => if birth ∈ Q.activeVisits g p then
              (p.val * baselinePrime F n p.val)⁻¹ else 1) *
          ∏ i : Fin (n + 1), ∏ p : P.Prime g.val,
            Q.spanGhostFactor S i g p := by
        grind
      _ = _ := by
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        exact spanWeight_scalarFactor Q S g p (hS g p)
  grind
