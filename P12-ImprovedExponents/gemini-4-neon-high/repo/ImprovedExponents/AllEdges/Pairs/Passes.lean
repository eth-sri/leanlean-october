module

public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Lang.Frames
public import ThreeSumApsp.Spec.Sec3.Problems

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

def orBody : Stmt :=
  pass 3 (v 0) (v 2) (M (v 2 +' v 3) +' M (v 1 +' v 3) -' M (v 2 +' v 3) *' M (v 1 +' v 3))

def orL (L F : List ℤ) : List ℤ := List.zipWith (fun o f => o + f - o * f) L F

@[simp] theorem length_orL (L F : List ℤ) : (orL L F).length = min L.length F.length := by
  simp [orL]

theorem or_meets {p : ℕ} (hp : P[p]? = some orBody) {μ : ℕ → ℤ} {fl out len : ℕ} {F L : List ℤ}
    (hF : Seg μ fl F) (hL : Seg μ out L) (hlen : F.length = len ∧ L.length = len)
    (hsep : Apart fl len out len)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ fl + len ≤ lim.space ∧ out + len ≤ lim.space)
    (hflag : ∀ f ∈ F, f = 0 ∨ f = 1) (hL01 : ∀ o ∈ L, o = 0 ∨ o = 1) (hw : 1 ≤ lim.word) :
    Meets lim P p d [(len : ℤ), fl, out] μ (31 * len + 6) fun _ μ' =>
      Seg μ' out (orL L F) ∧ SameOutside μ μ' out len := by
  obtain ⟨lF, lL⟩ := hlen; obtain ⟨hsp, hfl, hout⟩ := hlim
  set f : ℕ → ℤ := fun i => L.getD i 0 + F.getD i 0 - L.getD i 0 * F.getD i 0
  have hfi (i : ℕ) (h1 : i < F.length) (h2 : i < L.length) : f i = L[i] + F[i] - L[i] * F[i] := by
    simp only [f, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  refine .of_body hp (Ends.pass f (fun j hj => ?_) ?_ hsp hout rfl rfl)
  · have hreadF : wrote μ out f j (fl + j) = F[j] :=
      (wrote_rest (by omega)).trans (hF j (by omega))
    have hreadL : wrote μ out f j (out + j) = L[j] :=
      (wrote_rest (by omega)).trans (hL j (by omega))
    rw [update_frame_setLocal]
    rcases hflag _ (List.getElem_mem (show j < F.length by omega)) with h | h <;>
    rcases hL01 _ (List.getElem_mem (show j < L.length by omega)) with h' | h' <;>
    · simp [Limits.Addr, abs_le, hreadF, hreadL, hfi j (by omega) (by omega), h, h']; omega
  · refine ⟨seg_wrote (by simp [orL, lF, lL]) fun i hi => ?_, sameOutside_wrote le_rfl⟩
    simp only [orL, List.length_zipWith] at hi ⊢
    rw [List.getElem_zipWith]; exact (hfi i (by omega) (by omega)).symm

def transposeBody : Stmt :=
  .for 4 (v 0) (.set 5 (v 3 +' v 4 *' v 0) ;;
    pass 6 (v 0) (v 5) (M (v 1 +' v 6 *' v 0 +' v 4) +' v 2))

def transposeL (n : ℕ) (c : ℤ) (Y : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q => Y.getD (q % n * n + q / n) 0 + c

@[simp] theorem length_transposeL (n : ℕ) (c : ℤ) (Y : List ℤ) :
    (transposeL n c Y).length = n * n := by simp [transposeL]

theorem transposeL_getD {n : ℕ} (c : ℤ) (Y : List ℤ) {j k : ℕ} (hj : j < n) (hk : k < n) :
    (transposeL n c Y).getD (j * n + k) 0 = Y.getD (k * n + j) 0 + c := by
  have hq : j * n + k < n * n := by nlinarith
  have hdiv : (j * n + k) / n = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk]; simp
  have hmod : (j * n + k) % n = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  simp [transposeL, List.getD_eq_getElem?_getD, hq, hdiv, hmod]

theorem mem_transposeL_bounds {n : ℕ} {Y : List ℤ} {U : ℤ} (hY : AbsLe Y U)
    (hlen : Y.length = n * n) (c : ℤ) : ∀ z ∈ transposeL n c Y, c - U ≤ z ∧ z ≤ c + U := by
  intro z hz
  simp only [transposeL, List.mem_map, List.mem_range] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  have hn : 0 < n := by rcases n with _ | n <;> simp_all
  have hidx : q % n * n + q / n < n * n := by
    have := Nat.mod_lt q hn; have : q / n < n := (Nat.div_lt_iff_lt_mul hn).2 hq; nlinarith
  have hmem : Y.getD (q % n * n + q / n) 0 ∈ Y := by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hidx)]; exact List.getElem_mem _
  have := abs_le.1 (hY _ hmem); omega

theorem transpose_meets {p : ℕ} (hp : P[p]? = some transposeBody) {μ : ℕ → ℤ} {src dst n : ℕ}
    {c : ℤ} {Y : List ℤ} (hY : Seg μ src Y) (hlen : Y.length = n * n)
    (hsep : Apart src (n * n) dst (n * n))
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ src + n * n ≤ lim.space ∧ dst + n * n ≤ lim.space)
    (hfits : ∀ y ∈ Y, |y + c| ≤ lim.word) :
    Meets lim P p d [(n : ℤ), src, c, dst] μ (30 * (n * n) + 20 * n + 6) fun _ μ' =>
      Seg μ' dst (transposeL n c Y) ∧ SameOutside μ μ' dst (n * n) := by
  obtain ⟨hsp, hsrc, hdst⟩ := hlim
  have hn : (n : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (Nat.le_mul_self n).trans (by omega : n * n ≤ lim.space)) hsp
  let tMem (j : ℕ) := wrote μ dst (fun q => (transposeL n c Y).getD q 0) (j * n)
  refine .of_body hp (Ends.forShape (fun j (s : ℤ × ℤ) μ' => ⟨frame [n, src, c, dst, j, s.1, s.2], μ'⟩)
    (fun j μ' => μ' = tMem j) n (30 * n + 11) (0, 0) (by simp [tMem, wrote_zero]) ?_ ?_
    (first := by rw [update_frame_setLocal]; exact congrArg (State.mk · μ) (frame_append_zeros _ 2).symm)
    (hT := by simp; nlinarith))
  · rintro j s μ' hj rfl
    have hjn : j * n + n ≤ n * n := by nlinarith
    light_set (dst + j * n : ℕ)
    refine Ends.pass (fun i => Y.getD (i * n + j) 0 + c) (fun i hi => ?_) ?_ hsp (by omega) rfl rfl
      (hT := by simp; omega)
    · have hin : i * n + j < n * n := by nlinarith
      have hread : wrote (tMem j) (dst + j * n) (fun i => Y.getD (i * n + j) 0 + c) i
          (src + (i * n + j)) = Y.getD (i * n + j) 0 := by
        rw [wrote_rest (by omega)]; dsimp [tMem]; rw [wrote_rest (by omega), hY.getD (hlen ▸ hin)]
      have hmem : Y.getD (i * n + j) 0 ∈ Y := by
        rw [List.getD_eq_getElem _ _ (hlen ▸ hin)]; exact List.getElem_mem _
      have hfit := abs_le.1 (hfits _ hmem)
      have htoNat : ((src : ℤ) + (i : ℤ) * n + j).toNat = src + (i * n + j) := by omega
      have hin' : ((i * n + j : ℕ) : ℤ) < ((n * n : ℕ) : ℤ) := by exact_mod_cast hin
      have hjn' : ((j * n + n : ℕ) : ℤ) ≤ ((n * n : ℕ) : ℤ) := by exact_mod_cast hjn
      push_cast at hin' hjn'
      simp only [List.getD_eq_getElem?_getD] at hread hfit
      rw [update_frame_setLocal]
      simp [Limits.Addr, abs_le, htoNat, hread]
      omega
    · refine ⟨((dst + j * n : ℕ), n), tMem (j + 1), ?_, rfl⟩
      rw [update_frame_setLocal]; congr 1
      funext a; simp only [tMem, wrote, Nat.succ_mul]
      split_ifs
      · obtain ⟨i, hi, rfl⟩ : ∃ i, i < n ∧ a = dst + (j * n + i) := ⟨a - dst - j * n, by omega, by omega⟩
        rw [show dst + (j * n + i) - (dst + j * n) = i by omega, Nat.add_sub_cancel_left,
          transposeL_getD c Y hj hi]
      · omega
      · rfl
      · omega
      · omega
      · rfl
  · rintro s μ' rfl
    refine ⟨fun i hi => ?_, show SameOutside μ (tMem n) dst (n * n) from sameOutside_wrote le_rfl⟩
    simp only [length_transposeL] at hi
    change wrote μ dst (fun q => (transposeL n c Y).getD q 0) (n * n) (dst + i) = _
    rw [wrote_done hi, List.getD_eq_getElem _ _ (by simpa using hi)]

end ImprovedExponents.AllEdges
