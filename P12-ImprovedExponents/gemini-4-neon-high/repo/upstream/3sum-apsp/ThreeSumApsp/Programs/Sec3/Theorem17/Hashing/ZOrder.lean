module

public import ThreeSumApsp.Lang.Lib.NextPair
public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.ZOrderFacts
public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem17.Strassen

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def spreadTableBody : Stmt :=
  .ite (k 0 <' v 1) (
    .store (v 0) (k 0) ;; .set 2 (k 1) ;; .set 3 (k 0) ;; .set 4 (k 1) ;;
    .while (v 2 <' v 1) (
      .store (v 0 +' v 2) (k 4 *' M (v 0 +' v 3) +' v 4) ;;
      .ite (v 4 =' k 0) (.set 4 (k 1)) (.set 4 (k 0) ;; .set 3 (v 3 +' k 1)) ;;
      .set 2 (v 2 +' k 1)))
    .skip

theorem spreadTable_meets {μ : ℕ → ℤ} {q dst N2 : ℕ} (hP : P[q]? = some spreadTableBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hsq : ((N2 * N2 : ℕ) : ℤ) ≤ lim.word) (hdst : dst + N2 ≤ lim.space) :
    Meets lim P q d [dst, N2] μ (30 * N2 + 17) fun _ μ' =>
      Seg μ' dst (spreadList N2) ∧ SameOutside μ μ' dst N2 := by
  refine Meets.of_body hP (Ends.iteLast (fun hpos => ?_) fun hzero => by
    obtain rfl : N2 = 0 := by simpa using hzero
    exact Ends.skip ⟨by simp [spreadList], .refl⟩)
  have hN : 0 < N2 := by simpa using hpos
  light_store dst 0; light_set (1 : ℕ); light_set (0 : ℕ); light_set (1 : ℕ)
  refine Ends.whileConst (fun r σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [dst, N2, (r + 1 : ℕ), ((r + 1) / 2 : ℕ), ((r + 1) % 2 : ℕ)], μ'⟩ ∧
      Seg μ' dst (spreadList (r + 1)) ∧ SameOutside μ μ' dst N2) (N2 - 1) 26
    ⟨_, rfl, (fun i hi => by
        obtain rfl : i = 0 := by simpa [spreadList] using hi
        simp [spreadList, spread_zero]),
      SameOutside.refl.update ⟨le_rfl, by omega⟩ _⟩
    (fun r _ hr ⟨μ', hσ, hseg, hrest⟩ => by
      subst hσ
      refine ⟨by light_side, by light_side, ?_⟩
      have hcell := seg_spreadList_get hseg (by omega : (r + 1) / 2 < r + 1)
      have hspread := spread_eq (r + 1)
      have hle : spread (r + 1) ≤ N2 * N2 := (spread_le_sq _).trans (Nat.mul_le_mul (by omega) (by omega))
      have heven : (r + 1) % 2 = 0 → (r + 1 + 1) / 2 = (r + 1) / 2 ∧ (r + 1 + 1) % 2 = 1 := by omega
      have hodd : (r + 1) % 2 ≠ 0 → (r + 1 + 1) / 2 = (r + 1) / 2 + 1 ∧ (r + 1 + 1) % 2 = 0 := by omega
      have hj : (r + 1) / 2 < r + 1 := by omega
      have hb : (r + 1) % 2 < 2 := by omega
      have hseg' : Seg (Function.update μ' (dst + (r + 1)) (spread (r + 1) : ℕ)) dst (spreadList (r + 1 + 1)) := by
        have hs := hseg.snoc (spread (r + 1) : ℕ); rw [length_spreadList] at hs; rwa [spreadList_succ]
      have hrest' := hrest.update (b := dst + (r + 1)) ⟨by omega, by omega⟩ (spread (r + 1) : ℕ)
      generalize (r + 1) / 2 = j at *; generalize (r + 1) % 2 = b at *
      light_store (dst + (r + 1)) (spread (r + 1) : ℕ) using hcell
      refine Ends.iteThen (fun h0 => ?_) (fun h0 => ?_)
      · have h0 : b = 0 := by simpa using h0
        exact Ends.setToThen (1 : ℕ) (Ends.setTo (r + 1 + 1 : ℕ) ⟨_, by rw [(heven h0).1, (heven h0).2]; rfl, hseg', hrest'⟩)
      · have h0 : b ≠ 0 := by simpa using h0
        exact Ends.seqAssoc (Ends.setToThen (0 : ℕ) (Ends.setToThen (j + 1 : ℕ) (Ends.setTo (r + 1 + 1 : ℕ)
          ⟨_, by rw [(hodd h0).1, (hodd h0).2]; rfl, hseg', hrest'⟩))))
    (fun _ ⟨μ', hσ, hseg, hrest⟩ => by
      subst hσ; rw [show N2 - 1 + 1 = N2 by omega] at hseg ⊢; exact ⟨by light_side, by light_side, hseg, hrest⟩)
    (by light_time)

def buildZBody : Stmt :=
  (.set 8 (v 0) ;; .set 9 (v 0 +' v 4 *' v 4 *' v 5) ;;
   .while (v 8 <' v 9) (.store (v 8) (k 0) ;; .set 8 (v 8 +' k 1))) ;;
  .set 10 (v 3 *' v 3) ;; .set 12 (k 0) ;; .set 13 (k 0) ;;
  .for 11 (v 10) (
    .store (v 0 +' (v 6 *' M (v 2 +' v 12) +' v 7 *' M (v 2 +' v 13)) *' v 5 +' M (v 1 +' v 11)) (k 1) ;;
    nextPair 12 13 3)

def buildZTime (n N2 p : ℕ) : ℕ := 11 * (N2 * N2 * p) + 50 * (n * n) + 40

structure BuildZPre (lim : Limits) (μ : ℕ → ℤ) (dst r mort n K p : ℕ) (R : List ℕ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  res : IndexAt μ r R (n * n) p lim.space
  table : ListAt μ mort (spreadList (2 ^ K)) (2 ^ K) lim.space
  n_le : n ≤ 2 ^ K
  p_pos : 0 < p
  dst_le : dst + 4 ^ K * p < lim.space
  apartR : Apart dst (4 ^ K * p) r (n * n)
  apartM : Apart dst (4 ^ K * p) mort (2 ^ K)

private def markList (len : ℕ) (idx : ℕ → ℕ) : ℕ → List ℤ
  | 0 => List.replicate len 0
  | t + 1 => (markList len idx t).set (idx t) 1

private theorem length_markList (len : ℕ) (idx : ℕ → ℕ) (t : ℕ) : (markList len idx t).length = len := by
  induction t <;> simp [markList, *]

private theorem markList_eq_zList {n K p m : ℕ} (R : List ℕ) (ρ κ : ℕ → ℕ) (τ : ℕ → ℕ → ℕ)
    (hR : ∀ t < m, R.getD t 0 < p) (hcoords : ∀ t < m, ρ t < n ∧ κ t < n ∧ τ (ρ t) (κ t) = t)
    (hnumber : ∀ a < n, ∀ c < n, τ a c < m ∧ ρ (τ a c) = a ∧ κ (τ a c) = c) :
    markList (4 ^ K * p) (fun t => zIdx (ρ t) (κ t) * p + R.getD t 0) m
      = zList K fun a c => if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p := by
  have hlenM : ∀ a c, (if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p).length = p :=
    fun _ _ => by split_ifs <;> simp [vunit, zeros]
  refine List.ext_getElem (by rw [length_markList, length_zList _ _ hlenM]) fun i hi₁ hi₂ => ?_
  have hi : i < 4 ^ K * p := by rwa [length_markList] at hi₁
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by rw [h] at hi; omega
  have hgetM : ∀ t, (markList (4 ^ K * p) (fun t => zIdx (ρ t) (κ t) * p + R.getD t 0) t).getD i 0 =
      if ∃ s < t, zIdx (ρ s) (κ s) * p + R.getD s 0 = i then 1 else 0 := by
    intro t; induction t with
    | zero => simp [markList, List.getD_eq_getElem?_getD, hi]
    | succ t ih =>
      rw [markList, List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases h : zIdx (ρ t) (κ t) * p + R.getD t 0 = i
      · rw [if_pos h, if_pos (by rw [length_markList, h]; exact hi), if_pos ⟨t, Nat.lt_succ_self t, h⟩]; rfl
      · rw [if_neg h, ← List.getD_eq_getElem?_getD, ih]
        exact if_congr ⟨fun ⟨s, hs, e⟩ => ⟨s, by omega, e⟩, fun ⟨s, hs, e⟩ =>
          ⟨s, by rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | rfl; exact h'; exact absurd e h, e⟩⟩ rfl rfl
  rw [← List.getD_eq_getElem _ 0 hi₁, ← List.getD_eq_getElem _ 0 hi₂, hgetM]
  have hz : i / p < 4 ^ K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have hs : i % p < p := Nat.mod_lt _ hp
  have hsplit : i = i / p * p + i % p := (Nat.div_add_mod' i p).symm
  have hget : (zList K fun a c => if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p).getD i 0 =
      (if zRow (i / p) < n ∧ zCol (i / p) < n then vunit p (R.getD (τ (zRow (i / p)) (zCol (i / p))) 0) else zeros p).getD (i % p) 0 := by
    conv_lhs => rw [hsplit]
    exact List.getD_flatMap_range _ (fun _ _ => hlenM _ _) hz hs 0
  rw [hget]
  have hplace : ∀ t < m, zIdx (ρ t) (κ t) * p + R.getD t 0 = i → zIdx (ρ t) (κ t) = i / p := fun t ht e => by
    rw [← e, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (hR t ht), Nat.add_zero]
  by_cases hac : zRow (i / p) < n ∧ zCol (i / p) < n
  · obtain ⟨g1, g2, g3⟩ := hnumber _ hac.1 _ hac.2
    rw [if_pos hac, vunit, List.getD_eq_getElem _ _ (by simpa using hs)]; simp only [List.getElem_map, List.getElem_range]
    refine if_congr ⟨fun ⟨t, ht, e⟩ => ?_, fun e => ⟨_, g1, by rw [g2, g3, zIdx_zRow_zCol, ← e]; exact hsplit.symm⟩⟩ rfl rfl
    have e1 := hplace t ht e
    have e2 : R.getD t 0 = i % p := by rw [← e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hR t ht)]
    rw [← e1, zRow_zIdx, zCol_zIdx, (hcoords t ht).2.2, e2]
  · rw [if_neg hac, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_neg]
    · split_ifs; rfl
    · rintro ⟨t, ht, e⟩; have e1 := hplace t ht e
      exact hac ⟨by rw [← e1, zRow_zIdx]; exact (hcoords t ht).1, by rw [← e1, zCol_zIdx]; exact (hcoords t ht).2.1⟩

private theorem buildZ_spec {μ : ℕ → ℤ} {dst r mort n K p mx my : ℕ} {R : List ℕ}
    (pre : BuildZPre lim μ dst r mort n K p R)
    (hplace : ∀ x < n, ∀ y < n, mx * spread x + my * spread y < 4 ^ K) :
    Ends lim P d buildZBody ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my], μ⟩
      (buildZTime n (2 ^ K) p) fun σ' =>
      Seg σ'.mem dst (markList (4 ^ K * p)
        (fun t => (mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0) (n * n)) ∧
        SameOutside μ σ'.mem dst (4 ^ K * p) := by
  light_facts pre pre.res pre.table
  have h44 : 2 ^ K * 2 ^ K = 4 ^ K := by rw [← mul_pow]; norm_num
  have h4 : 4 ^ K ≤ 4 ^ K * p := Nat.le_mul_of_pos_right _ pre.p_pos
  unfold buildZBody buildZTime; rw [h44]
  have hclr : Ends lim P d (.set 8 (v 0) ;; .set 9 (v 0 +' v 4 *' v 4 *' v 5) ;;
      .while (v 8 <' v 9) (.store (v 8) (k 0) ;; .set 8 (v 8 +' k 1)))
      ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my], μ⟩ (11 * (4 ^ K * p) + 14) fun σ' =>
      ∃ μ₁ : ℕ → ℤ, σ' = ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, (dst + 4 ^ K * p : ℕ), (dst + 4 ^ K * p : ℕ)], μ₁⟩ ∧
        Seg μ₁ dst (List.replicate (4 ^ K * p) 0) ∧ SameOutside μ μ₁ dst (4 ^ K * p) := by
    have hlen : 2 ^ K * 2 ^ K * p = 4 ^ K * p := by rw [h44]
    have hsq : 2 ^ K * 2 ^ K ≤ 4 ^ K * p := h44 ▸ h4
    have hdst := pre.dst_le; have hw := pre.space_le
    generalize 2 ^ K = N2 at hlen hsq ⊢; generalize 4 ^ K * p = len at hlen hsq hdst ⊢
    have hlenZ : (N2 : ℤ) * N2 * p = len := by exact_mod_cast hlen
    light_set (dst : ℕ); light_set (dst + len : ℕ)
    refine Ends.whileConst (fun i σ => ∃ μ' : ℕ → ℤ,
        σ = ⟨frame [dst, r, mort, n, N2, p, mx, my, (dst + i : ℕ), (dst + len : ℕ)], μ'⟩ ∧
        Seg μ' dst (List.replicate i 0) ∧ SameOutside μ μ' dst len) len 7
      ⟨μ, rfl, by simp, .refl⟩
      (fun i _ hi ⟨μ', hσ, hseg, hrest⟩ => by
        subst hσ; refine ⟨by light_side, by light_side, ?_⟩
        light_store (dst + i) 0; light_set (dst + (i + 1) : ℕ)
        exact ⟨_, rfl, by have hs := hseg.snoc 0; rw [List.length_replicate] at hs; rwa [List.replicate_succ'],
          hrest.update ⟨by omega, by omega⟩ _⟩)
      (fun _ ⟨μ', hσ, hseg, hrest⟩ => by subst hσ; exact ⟨by light_side, by light_side, μ', rfl, hseg, hrest⟩) (by light_time)
  refine Ends.next (11 * (4 ^ K * p) + 14) (hclr.mono le_rfl fun _ ⟨μ₁, hσ, hzero, hrest⟩ => ?_)
  subst hσ
  light_set (n * n : ℕ); light_set (0 : ℕ); light_set (0 : ℕ)
  refine Ends.for (fun t σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, (dst + 4 ^ K * p : ℕ), (dst + 4 ^ K * p : ℕ),
        (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ)], μ'⟩ ∧
      Seg μ' dst (markList (4 ^ K * p) (fun t => (mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0) t) ∧
      SameOutside μ μ' dst (4 ^ K * p)) (n * n) 38
    ⟨μ₁, by rw [update_frame_setLocal, Nat.zero_div, Nat.zero_mod]; rfl, hzero, hrest⟩
    (fun t _ ht _ ⟨μ', hσ, hseg, hr⟩ => by
      subst hσ
      have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at ht
      have hlenM := length_spreadList (2 ^ K)
      have hrow := Nat.div_lt_of_lt_mul' ht; have hcol := Nat.mod_lt_of_lt_mul ht
      have hreadX := seg_spreadList_get (pre.table.keep (μ' := μ')).seg (by omega : t / n < 2 ^ K)
      have hreadY := seg_spreadList_get (pre.table.keep (μ' := μ')).seg (by omega : t % n < 2 ^ K)
      have hreadR := (pre.res.keep (μ' := μ')).read ht
      have hz := hplace _ hrow _ hcol
      have hidx := Nat.mul_add_lt_mul hz (pre.res.getD_lt ht)
      have hmark : Ends lim P d
          (.store (v 0 +' (v 6 *' M (v 2 +' v 12) +' v 7 *' M (v 2 +' v 13)) *' v 5 +' M (v 1 +' v 11)) (k 1))
          ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, (dst + 4 ^ K * p : ℕ), (dst + 4 ^ K * p : ℕ),
            (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ)], μ'⟩ 24
          fun σ' => σ' = ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, (dst + 4 ^ K * p : ℕ),
            (dst + 4 ^ K * p : ℕ), (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ)],
            Function.update μ' (dst + ((mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0)) 1⟩ := by
        have hsx : spread (t / n) < 4 ^ K := (spread_le_sq _).trans_lt (by rw [← h44]; exact Nat.mul_lt_mul'' (lt_of_lt_of_le hrow pre.n_le) (lt_of_lt_of_le hrow pre.n_le))
        have hsy : spread (t % n) < 4 ^ K := (spread_le_sq _).trans_lt (by rw [← h44]; exact Nat.mul_lt_mul'' (lt_of_lt_of_le hcol pre.n_le) (lt_of_lt_of_le hcol pre.n_le))
        generalize R.getD t 0 = rho at hreadR hidx ⊢
        generalize t / n = x at hrow hreadX hz hidx ⊢; generalize t % n = y at hcol hreadY hz hidx ⊢
        generalize spread x = sx at hreadX hz hidx hsx ⊢; generalize spread y = sy at hreadY hz hidx hsy ⊢
        have hidxZ : ((mx : ℤ) * sx + my * sy) * p + rho < (4 ^ K * p : ℕ) := by exact_mod_cast hidx
        have hzZ : (mx : ℤ) * sx + my * sy < (4 ^ K : ℕ) := by exact_mod_cast hz
        have : (0 : ℤ) ≤ (mx : ℤ) * sx := by positivity
        have : (0 : ℤ) ≤ (my : ℤ) * sy := by positivity
        have : (0 : ℤ) ≤ ((mx : ℤ) * sx + my * sy) * p := by positivity
        exact Ends.storeTo (dst + ((mx * sx + my * sy) * p + rho)) 1 rfl (by light_side [hreadX, hreadY, hreadR])
      refine Ends.next 24 (hmark.mono le_rfl fun _ hσ' => by
        subst hσ'
        refine Ends.nextPair ?_ hn (by omega) (by omega) rfl rfl rfl
        exact ⟨by simp, _, by rw [update_frame_setLocal]; rfl,
          hseg.update_in (by rw [length_markList]; exact hidx) 1,
          hr.update ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hidx _⟩ _⟩))
    (fun _ _ ⟨_, hσ, hseg, hr⟩ => hσ ▸ ⟨hseg, hr⟩)
    (fun _ _ _ _ ⟨_, hσ, _⟩ => by subst hσ; simp)

theorem buildZ_P_meets {μ : ℕ → ℤ} {q dst r mort n K p : ℕ} {R : List ℕ}
    (hP : P[q]? = some buildZBody) (pre : BuildZPre lim μ dst r mort n K p R) :
    Meets lim P q d [dst, r, mort, n, (2 ^ K : ℕ), p, 2, 1] μ (buildZTime n (2 ^ K) p) fun _ μ' =>
      Seg μ' dst (matPList n p K R) ∧ SameOutside μ μ' dst (4 ^ K * p) := by
  refine Meets.of_body hP ?_
  have h := buildZ_spec (P := P) (d := d) (mx := 2) (my := 1) pre fun x hx y hy => by
    simpa [zIdx] using zIdx_lt (K := K) (lt_of_lt_of_le hx pre.n_le) (lt_of_lt_of_le hy pre.n_le)
  have heq : markList (4 ^ K * p) (fun t => (2 * spread (t / n) + 1 * spread (t % n)) * p + R.getD t 0) (n * n) =
      matPList n p K R := by
    simpa only [zIdx, Nat.one_mul, matPList] using markList_eq_zList (K := K) (m := n * n) R (· / n) (· % n)
      (fun a c => a * n + c) (fun t ht => pre.res.getD_lt ht)
      (fun _ ht => ⟨Nat.div_lt_of_lt_mul' ht, Nat.mod_lt_of_lt_mul ht, Nat.div_add_mod' _ _⟩)
      fun _ ha _ hc => ⟨Nat.mul_add_lt_mul ha hc, Nat.mul_add_div_of_lt hc, Nat.mul_add_mod_of_lt hc⟩
  rwa [heq] at h

theorem buildZ_Q_meets {μ : ℕ → ℤ} {q dst r mort n K p : ℕ} {R : List ℕ}
    (hP : P[q]? = some buildZBody) (pre : BuildZPre lim μ dst r mort n K p R) :
    Meets lim P q d [dst, r, mort, n, (2 ^ K : ℕ), p, 1, 2] μ (buildZTime n (2 ^ K) p) fun _ μ' =>
      Seg μ' dst (matQList n p K R) ∧ SameOutside μ μ' dst (4 ^ K * p) := by
  refine Meets.of_body hP ?_
  have h := buildZ_spec (P := P) (d := d) (mx := 1) (my := 2) pre fun x hx y hy => by
    have := zIdx_lt (K := K) (lt_of_lt_of_le hy pre.n_le) (lt_of_lt_of_le hx pre.n_le); simp only [zIdx] at this; omega
  have heq : markList (4 ^ K * p) (fun t => (1 * spread (t / n) + 2 * spread (t % n)) * p + R.getD t 0) (n * n) =
      matQList n p K R := by
    simpa only [zIdx, Nat.one_mul, Nat.add_comm (spread (_ / n)), matQList] using
      markList_eq_zList (K := K) (m := n * n) R (· % n) (· / n) (fun c b => b * n + c)
        (fun t ht => pre.res.getD_lt ht)
        (fun _ ht => ⟨Nat.mod_lt_of_lt_mul ht, Nat.div_lt_of_lt_mul' ht, Nat.div_add_mod' _ _⟩)
        fun _ hc _ hb => ⟨Nat.mul_add_lt_mul hb hc, Nat.mul_add_mod_of_lt hc, Nat.mul_add_div_of_lt hc⟩
  rwa [heq] at h

theorem length_matPList (n p K : ℕ) (R : List ℕ) : (matPList n p K R).length = 4 ^ K * p :=
  length_zList _ _ fun _ _ => by split_ifs <;> simp [vunit, zeros]

theorem length_matQList (n p K : ℕ) (R : List ℕ) : (matQList n p K R).length = 4 ^ K * p :=
  length_zList _ _ fun _ _ => by split_ifs <;> simp [vunit, zeros]

private theorem absLe_unitZ {K p : ℕ} {P : ℕ → ℕ → Prop} [∀ a c, Decidable (P a c)] (f : ℕ → ℕ → ℕ) :
    AbsLe (zList K fun a c => if P a c then vunit p (f a c) else zeros p) 1 := fun x hx => by
  obtain ⟨_, _, hz⟩ := List.mem_flatMap.1 hx
  dsimp only at hz; split_ifs at hz
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hz; split_ifs <;> simp
  · rw [zeros, List.mem_replicate] at hz; simp [hz.2]

theorem absLe_matPList (n p K : ℕ) (R : List ℕ) : AbsLe (matPList n p K R) 1 := absLe_unitZ _
theorem absLe_matQList (n p K : ℕ) (R : List ℕ) : AbsLe (matQList n p K R) 1 := absLe_unitZ _

end Light.Sec3
