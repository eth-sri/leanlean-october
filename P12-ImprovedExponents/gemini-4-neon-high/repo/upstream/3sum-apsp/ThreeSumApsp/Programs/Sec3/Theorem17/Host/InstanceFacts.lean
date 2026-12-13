module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.InstanceData
public import ThreeSumApsp.Spec.Sec3.Theorem17.Parameters

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

namespace HostData

structure Valid (X : HostData) : Prop where
  n_pos : 1 ≤ X.n
  p_pos : 1 ≤ X.p
  q_pos : 1 ≤ X.q
  cap_pos : 1 ≤ X.cap
  qp_le : X.q * X.p ≤ X.D
  lenAB : X.AB.length = X.n * X.n
  lenBC : X.BC.length = X.n * X.n
  lenAC : X.AC.length = X.n * X.n

variable {X : HostData}

theorem Valid.p_ne (hv : X.Valid) : X.p ≠ 0 := Nat.ne_of_gt hv.p_pos
theorem Valid.rab_lt (hv : X.Valid) (i : ℕ) : X.RAB.getD i 0 < X.p := by rw [RAB, getD_residList]; exact resid_lt hv.p_ne _
theorem Valid.length_sortedIdx (hv : X.Valid) : (sortedIdx X.n X.p X.RAB).length = X.n * X.n := by
  rw [length_sortedIdx_eq, classStart_eq_sq fun i _ => hv.rab_lt i]
theorem div_chunkCount_lt {t : ℕ} (ht : t < X.m) : t / X.chunkCount < X.h := Nat.div_lt_of_lt_mul' ht
theorem mod_chunkCount_lt {t : ℕ} (ht : t < X.m) : t % X.chunkCount < X.chunkCount := Nat.mod_lt_of_lt_mul ht
theorem chunk_mem {t : ℕ} (ht : t < X.m) : X.chunk t ∈ chunkTab X.n X.p X.cap X.RAB := by
  rw [chunk, List.getD_eq_getElem _ _ (mod_chunkCount_lt ht)]; exact List.getElem_mem _
theorem Valid.chunk_entry (hv : X.Valid) {t : ℕ} (ht : t < X.m) : (X.chunk t).Fits X.n X.p X.cap :=
  chunkTab_entry hv.cap_pos (fun i _ => hv.rab_lt i) (chunk_mem ht)
theorem Valid.rho_lt (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.rho t < X.p := (hv.chunk_entry ht).residue_lt
theorem w_le_cap (X : HostData) {t : ℕ} (ht : t < X.m) : X.w t ≤ X.cap := by
  obtain ⟨_, _, _, _, h⟩ := (mem_chunkTab _).1 (chunk_mem ht); rw [w, h]; exact Nat.min_le_left _ _
theorem Valid.lo_add_le (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.lo t + X.w t ≤ X.n * X.n := (hv.chunk_entry ht).end_le
theorem Valid.c0_lt (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.c0 t < X.n := (Nat.lt_ceilDiv_iff hv.q_pos).1 (div_chunkCount_lt ht)
theorem len_le (X : HostData) (t : ℕ) : X.len t ≤ X.q := Nat.min_le_left _ _
theorem Valid.piece_le (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.c0 t + X.len t ≤ X.n := by have := hv.c0_lt ht; rw [len]; omega
theorem Valid.len_mul_le (hv : X.Valid) (t : ℕ) : X.len t * X.p ≤ X.D := (Nat.mul_le_mul_right _ (X.len_le t)).trans hv.qp_le

def place (X : HostData) (t i : ℕ) : ℕ := (sortedIdx X.n X.p X.RAB).getD (X.lo t + i) 0
def rowOf (X : HostData) (t i : ℕ) : ℕ := X.place t i / X.n
def colOf (X : HostData) (t i : ℕ) : ℕ := X.place t i % X.n

theorem getD_WI {t i : ℕ} (hi : i < X.w t) : (X.WI t).getD i 0 = X.rowOf t i := by
  rw [WI, List.getD_take_of_lt _ hi, List.getD_drop, QI, queryRows, rowOf, place]
  simpa using List.getD_map (l := sortedIdx X.n X.p X.RAB) (d := 0) (n := X.lo t + i) (· / X.n)

theorem getD_WJ {t i : ℕ} (hi : i < X.w t) : (X.WJ t).getD i 0 = X.colOf t i := by
  rw [WJ, List.getD_take_of_lt _ hi, List.getD_drop, QJ, queryCols, colOf, place]
  simpa using List.getD_map (l := sortedIdx X.n X.p X.RAB) (d := 0) (n := X.lo t + i) (· % X.n)

theorem Valid.place_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) : X.place t i < X.n * X.n := by
  have := hv.lo_add_le ht; have := hv.length_sortedIdx
  rw [place, List.getD_eq_getElem _ _ (by omega)]; exact lt_of_mem_sortedIdx (List.getElem_mem _)

theorem Valid.rowOf_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) : X.rowOf t i < X.n :=
  Nat.div_lt_of_lt_mul' (hv.place_lt ht hi)
theorem Valid.colOf_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) : X.colOf t i < X.n :=
  Nat.mod_lt_of_lt_mul (hv.place_lt ht hi)
theorem rowOf_mul_add_colOf (X : HostData) (t i : ℕ) : X.rowOf t i * X.n + X.colOf t i = X.place t i := Nat.div_add_mod' _ _
theorem Valid.rab_place (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) : X.RAB.getD (X.place t i) 0 = X.rho t :=
  chunkTab_class hv.cap_pos (chunk_mem ht) hi

theorem nodup_zip (X : HostData) (t : ℕ) : ((X.WI t).zip (X.WJ t)).Nodup := by
  rw [WI, WJ, QI, QJ, queryRows, queryCols, ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take, List.zip_map']
  exact (((sortedIdx_nodup X.n X.p X.RAB).sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)).map fun s s' h => by
    simp only [Prod.mk.injEq] at h; rw [← Nat.div_add_mod s X.n, ← Nat.div_add_mod s' X.n, h.1, h.2]

theorem lt_of_mem_WI {t a : ℕ} (ha : a ∈ X.WI t) : a < X.n :=
  let ⟨_, hs, h⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take ha)); h ▸ Nat.div_lt_of_lt_mul' (lt_of_mem_sortedIdx hs)
theorem lt_of_mem_WJ {t b : ℕ} (hb : b ∈ X.WJ t) : b < X.n :=
  let ⟨_, hs, h⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hb)); h ▸ Nat.mod_lt_of_lt_mul (lt_of_mem_sortedIdx hs)
theorem Valid.length_QI (hv : X.Valid) : X.QI.length = X.n * X.n := by rw [QI, queryRows, List.length_map, hv.length_sortedIdx]
theorem Valid.length_QJ (hv : X.Valid) : X.QJ.length = X.n * X.n := by rw [QJ, queryCols, List.length_map, hv.length_sortedIdx]
theorem Valid.length_WI (hv : X.Valid) {t : ℕ} (ht : t < X.m) : (X.WI t).length = X.w t := by
  have := hv.lo_add_le ht; rw [WI, List.length_take, List.length_drop, hv.length_QI]; omega
theorem Valid.length_WJ (hv : X.Valid) {t : ℕ} (ht : t < X.m) : (X.WJ t).length = X.w t := by
  have := hv.lo_add_le ht; rw [WJ, List.length_take, List.length_drop, hv.length_QJ]; omega
theorem length_matX (X : HostData) (t : ℕ) : (X.matX t).length = X.n * X.D := by simp [matX, xList]
theorem length_matY (X : HostData) (t : ℕ) : (X.matY t).length = X.D * X.n := by simp [matY, yList]
theorem matX_zero_or_one (X : HostData) (t : ℕ) : ∀ e ∈ X.matX t, e = 0 ∨ e = 1 :=
  fun _ he => let ⟨_, _, h⟩ := List.mem_map.1 he; h ▸ (ite_eq_or_eq _ _ _).symm
theorem matY_zero_or_one (X : HostData) (t : ℕ) : ∀ e ∈ X.matY t, e = 0 ∨ e = 1 :=
  fun _ he => let ⟨_, _, h⟩ := List.mem_map.1 he; h ▸ (ite_eq_or_eq _ _ _).symm

theorem Valid.exists_query (hv : X.Valid) {a b c : ℕ} (ha : a < X.n) (hb : b < X.n) (hc : c < X.n) :
    ∃ t < X.m, ∃ i < X.w t, X.rowOf t i = a ∧ X.colOf t i = b ∧ ∃ c' < X.len t, X.c0 t + c' = c := by
  have hmem : a * X.n + b ∈ sortedIdx X.n X.p X.RAB :=
    List.mem_flatMap.2 ⟨X.RAB.getD (a * X.n + b) 0, List.mem_range.2 (hv.rab_lt _), mem_classIdx.2 ⟨Nat.mul_add_lt_mul ha hb, rfl⟩⟩
  obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hmem
  have hplace : (sortedIdx X.n X.p X.RAB).getD j 0 = a * X.n + b := (List.getD_eq_getElem _ _ hj).trans hjs
  obtain ⟨y, hy, hlo, hhi⟩ := chunkTab_cover hv.cap_pos (fun i _ => hv.rab_lt i) (hv.length_sortedIdx ▸ hj)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hpiece : c / X.q < X.h := (Nat.lt_ceilDiv_iff hv.q_pos).2 (lt_of_le_of_lt (Nat.div_mul_le_self c X.q) hc)
  obtain ⟨t, ht, hdiv, hmod⟩ : ∃ t < X.m, t / X.chunkCount = c / X.q ∧ t % X.chunkCount = k :=
    ⟨_, Nat.mul_add_lt_mul hpiece hk, Nat.mul_add_div_of_lt hk, Nat.mul_add_mod_of_lt hk⟩
  have hentry : X.chunk t = (chunkTab X.n X.p X.cap X.RAB)[k] := by rw [chunk, hmod]; exact List.getD_eq_getElem _ _ hk
  have hlo' : X.lo t ≤ j := by rw [lo, hentry]; exact hlo
  have hhi' : j < X.lo t + X.w t := by rw [lo, w, hentry]; exact hhi
  have hpair : X.place t (j - X.lo t) = a * X.n + b := by rw [place, Nat.add_sub_cancel' hlo', hplace]
  refine ⟨t, ht, j - X.lo t, by omega, by rw [rowOf, hpair, Nat.mul_add_div_of_lt hb],
    by rw [colOf, hpair, Nat.mul_add_mod_of_lt hb], c % X.q,
    by have := Nat.mod_lt c hv.q_pos; have := Nat.div_add_mod' c X.q; rw [len, c0, hdiv]; omega,
    by rw [c0, hdiv, Nat.div_add_mod']⟩

def sumAt (X : HostData) (a b c : ℕ) : ℤ :=
  X.AB.getD (a * X.n + b) 0 + X.BC.getD (b * X.n + c) 0 + X.AC.getD (a * X.n + c) 0

theorem acc_iff (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.acc t i = true ↔ ∃ c < X.len t, (X.p : ℤ) ∣ X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) := by
  have hiI : i < (X.WI t).length := hv.length_WI ht ▸ hi
  have hiJ : i < (X.WJ t).length := hv.length_WJ ht ▸ hi
  have hzip : i < ((X.WI t).zip (X.WJ t)).length := by rw [List.length_zip]; omega
  have hans : (X.ans t).getD i 0 = if thinEntry X.n X.D (X.matX t) (X.matY t) (X.rowOf t i) (X.colOf t i) = 0 then 0 else 1 := by
    rw [← getD_WI hi, ← getD_WJ hi, ans, thinOut, List.getD_eq_getElem _ _ (by simpa using hzip),
      List.getElem_map, List.getElem_map, List.getElem_zip, List.getD_eq_getElem _ _ hiI, List.getD_eq_getElem _ _ hiJ]
  have ha := hv.rowOf_lt ht hi; have hb := hv.colOf_lt ht hi
  have hx : ∀ {k}, k < X.D → (X.matX t).getD (X.rowOf t i * X.D + k) 0 =
      if k / X.p < X.len t ∧ k % X.p = (X.RAC.getD (X.rowOf t i * X.n + X.c0 t + k / X.p) 0 + X.rho t) % X.p then 1 else 0 :=
    fun hk => by rw [matX, xList, List.getD_map_range _ (Nat.mul_add_lt_mul ha hk), Nat.mul_add_mod_of_lt hk, Nat.mul_add_div_of_lt hk]
  have hy : ∀ {k}, k < X.D → (X.matY t).getD (k * X.n + X.colOf t i) 0 =
      if k / X.p < X.len t ∧ k % X.p = (X.p - X.RBC.getD (X.colOf t i * X.n + X.c0 t + k / X.p) 0) % X.p then 1 else 0 :=
    fun hk => by rw [matY, yList, List.getD_map_range _ (Nat.mul_add_lt_mul hk hb), Nat.mul_add_mod_of_lt hb, Nat.mul_add_div_of_lt hb]
  have hne : X.acc t i = true ↔ ∃ k < X.D, (X.matX t).getD (X.rowOf t i * X.D + k) 0 * (X.matY t).getD (k * X.n + X.colOf t i) 0 = 1 := by
    have h01 : ∀ k < X.D, (X.matX t).getD (X.rowOf t i * X.D + k) 0 * (X.matY t).getD (k * X.n + X.colOf t i) 0 = 0 ∨
        (X.matX t).getD (X.rowOf t i * X.D + k) 0 * (X.matY t).getD (k * X.n + X.colOf t i) 0 = 1 :=
      fun k hk => by rw [hx hk, hy hk]; split_ifs <;> simp
    have hnn : ∀ k ∈ Finset.range X.D, 0 ≤ (X.matX t).getD (X.rowOf t i * X.D + k) 0 * (X.matY t).getD (k * X.n + X.colOf t i) 0 :=
      fun k hk => by rcases h01 k (Finset.mem_range.1 hk) with h | h <;> omega
    rw [acc, decide_eq_true_eq, hans]; split_ifs with h0
    · simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]; intro k hk h1
      rw [thinEntry, List.sum_map_range, Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
      have := h0 k (Finset.mem_range.2 hk); omega
    · simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
      by_contra hall; apply h0; rw [thinEntry, List.sum_map_range, Finset.sum_eq_zero_iff_of_nonneg hnn]
      intro k hk; exact (h01 k (Finset.mem_range.1 hk)).resolve_right fun h1 => hall ⟨k, Finset.mem_range.1 hk, h1⟩
  rw [hne]
  have hmid : (∃ k < X.D, (X.matX t).getD (X.rowOf t i * X.D + k) 0 * (X.matY t).getD (k * X.n + X.colOf t i) 0 = 1) ↔
      ∃ c < X.len t, (X.RAC.getD (X.rowOf t i * X.n + X.c0 t + c) 0 + X.rho t) % X.p =
        (X.p - X.RBC.getD (X.colOf t i * X.n + X.c0 t + c) 0) % X.p := by
    constructor
    · rintro ⟨k, hk, h1⟩; rw [hx hk, hy hk] at h1; split_ifs at h1 with hX hY
      · exact ⟨k / X.p, hX.1, hX.2.symm.trans hY.2⟩
      all_goals simp at h1
    · rintro ⟨c, hc, heq⟩
      have hσ : (X.RAC.getD (X.rowOf t i * X.n + X.c0 t + c) 0 + X.rho t) % X.p < X.p := Nat.mod_lt _ hv.p_pos
      have hk := (Nat.mul_add_lt_mul hc hσ).trans_le (hv.len_mul_le t)
      exact ⟨_, hk, by rw [hx hk, hy hk, Nat.mul_add_div_of_lt hσ, Nat.mul_add_mod_of_lt hσ, if_pos ⟨hc, rfl⟩, if_pos ⟨hc, heq⟩, mul_one]⟩
  rw [hmid]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [RAC, RBC, getD_residList, getD_residList, ← hv.rab_place ht hi, RAB, getD_residList, ← rowOf_mul_add_colOf, sumAt, Nat.add_assoc, Nat.add_assoc]
  set wAC := X.AC.getD (X.rowOf t i * X.n + (X.c0 t + c)) 0
  set wAB := X.AB.getD (X.rowOf t i * X.n + X.colOf t i) 0
  set wBC := X.BC.getD (X.colOf t i * X.n + (X.c0 t + c)) 0
  have hL : ((resid X.p wAC + resid X.p wAB : ℕ) : ℤ) ≡ wAC + wAB [ZMOD (X.p : ℤ)] := by
    push_cast; rw [resid_cast hv.p_ne, resid_cast hv.p_ne]; exact (Int.mod_modEq wAC X.p).add (Int.mod_modEq wAB X.p)
  have hR : ((X.p - resid X.p wBC : ℕ) : ℤ) ≡ -wBC [ZMOD (X.p : ℤ)] := by
    rw [Nat.cast_sub (resid_lt hv.p_ne wBC).le, resid_cast hv.p_ne]
    simpa using (Int.modEq_zero_iff_dvd.2 (dvd_refl (X.p : ℤ))).sub (Int.mod_modEq wBC X.p)
  have hiff : wAC + wAB ≡ -wBC [ZMOD (X.p : ℤ)] ↔ (X.p : ℤ) ∣ wAB + wBC + wAC := by
    rw [Int.modEq_iff_dvd, ← dvd_neg, show -(-wBC - (wAC + wAB)) = wAB + wBC + wAC by ring]
  rw [← hiff, ← Nat.ModEq, ← Int.natCast_modEq_iff]
  exact ⟨fun h => (hL.symm.trans h).trans hR, fun h => (hL.trans h).trans hR.symm⟩

theorem hit_iff {t i : ℕ} (hi : i < X.w t) :
    X.hit t i = true ↔ ∃ c < X.len t, X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) = 0 := by
  rw [hit, getD_WI hi, getD_WJ hi]; simp [scanHit, sumAt, Nat.add_assoc]

theorem valid_of_params {n D g p : ℕ} {AB BC AC : List ℤ} (h : BigCase n D g)
    (hp : p ∈ primesInRange D) (lenAB : AB.length = n * n) (lenBC : BC.length = n * n) (lenAC : AC.length = n * n) :
    (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).Valid where
  n_pos := le_trans (by norm_num) (h.sixteen_le.trans h.le_n)
  p_pos := (mem_primesInRange.mp hp).1.one_le
  q_pos := by rw [pieceSizeNat_eq D h.one_le_g]; exact (pieceSize_mul_le h.sixteen_le h.one_le_g hp).1
  cap_pos := by
    have hD := h.sixteen_le; have hDn := h.le_n
    rw [queryCapNat, Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]
    have : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n; omega
  qp_le := by rw [pieceSizeNat_eq D h.one_le_g]; exact (pieceSize_mul_le h.sixteen_le h.one_le_g hp).2
  lenAB := lenAB; lenBC := lenBC; lenAC := lenAC

end HostData

end Light.Sec3
