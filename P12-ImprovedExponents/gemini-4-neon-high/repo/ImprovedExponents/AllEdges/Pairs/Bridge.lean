module

public import ImprovedExponents.AllEdges.Task
public import ImprovedExponents.AllEdges.Pairs.Passes
public import ImprovedExponents.MinPlus.ExactTriangle
public import ThreeSumApsp.Spec.Sec3.Theorem21b.NegativeTriangle
public import ThreeSumApsp.Programs.Sec3.Theorem21b.MinPlus.Tasks

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp ThreeSumApsp.Spec

def aeLevels (U : ℕ) : ℕ := Nat.log 2 (3 * U) + 1

theorem lt_two_pow_aeLevels (U : ℕ) : 3 * U < 2 ^ aeLevels U :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem two_pow_aeLevels_le {U : ℕ} (hU : 1 ≤ U) : 2 ^ aeLevels U ≤ 6 * U := by
  have := Nat.pow_log_le_self 2 (show 3 * U ≠ 0 by omega)
  rw [aeLevels, pow_succ]; omega

def pStart (n U : ℕ) (X Y V : List ℤ) : List ℤ :=
  affL 1 U X ++ (transposeL n U Y ++ affL 1 (2 * U) V)

def instAC (U : ℕ) (X : List ℤ) (ℓ : ℕ) : List ℤ := (affL 1 U X).map (prefQ ℓ)
def instBC (n U : ℕ) (Y : List ℤ) (ℓ : ℕ) : List ℤ := (transposeL n U Y).map (prefQ ℓ)
def instAB (U : ℕ) (V : List ℤ) (ℓ : ℕ) (r : ℤ) : List ℤ :=
  affL (-1) r ((affL 1 (2 * U) V).map (prefQ ℓ))

section Lists
variable {n U : ℕ} {X Y V : List ℤ}

theorem length_pStart (hX : X.length = n * n) (hV : V.length = n * n) :
    (pStart n U X Y V).length = 3 * (n * n) := by
  simp only [pStart, List.length_append, length_affL, length_transposeL, hX, hV]; omega

theorem pStart_range (hX : AbsLe X U) (hY : AbsLe Y U) (hV : AbsLe V U) (hlenY : Y.length = n * n) :
    ∀ z ∈ pStart n U X Y V, 0 ≤ z ∧ z ≤ 3 * (U : ℤ) := by
  intro z hz; simp only [pStart, List.mem_append] at hz
  rcases hz with hz | hz | hz
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; have := abs_le.1 (hX x hx); omega
  · have := mem_transposeL_bounds hY hlenY U z hz; omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; have := abs_le.1 (hV x hx); omega

theorem absLe_pStart_parts (hX : AbsLe X U) (hY : AbsLe Y U) (hV : AbsLe V U)
    (hlenY : Y.length = n * n) (ℓ : ℕ) :
    (∀ z ∈ instAC U X ℓ, 0 ≤ z ∧ z ≤ 3 * (U : ℤ)) ∧
      (∀ z ∈ instBC n U Y ℓ, 0 ≤ z ∧ z ≤ 3 * (U : ℤ)) ∧
      ∀ z ∈ (affL 1 (2 * U) V).map (prefQ ℓ), 0 ≤ z ∧ z ≤ 3 * (U : ℤ) := by
  have h : ∀ z ∈ (pStart n U X Y V).map (prefQ ℓ), 0 ≤ z ∧ z ≤ 3 * (U : ℤ) := by
    rintro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    have := pStart_range hX hY hV hlenY y hy
    exact ⟨prefQ_nonneg this.1 ℓ, (prefQ_le this.1 ℓ).trans this.2⟩
  simp only [pStart, List.map_append, List.mem_append] at h
  exact ⟨fun z hz => h z (Or.inl hz), fun z hz => h z (Or.inr (Or.inl hz)),
    fun z hz => h z (Or.inr (Or.inr hz))⟩

theorem absLe_inst (hX : AbsLe X U) (hY : AbsLe Y U) (hV : AbsLe V U) (hlenY : Y.length = n * n)
    (hU : 1 ≤ U) {ℓ : ℕ} {r : ℤ} (hr : 1 ≤ r ∧ r ≤ 3) :
    AbsLe (instAB U V ℓ r) ((9 * U : ℕ) : ℤ) ∧ AbsLe (instBC n U Y ℓ) ((9 * U : ℕ) : ℤ) ∧
      AbsLe (instAC U X ℓ) ((9 * U : ℕ) : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := absLe_pStart_parts hX hY hV hlenY ℓ
  push_cast
  refine ⟨fun z hz => ?_, fun z hz => abs_le.2 (by have := h2 z hz; omega),
    fun z hz => abs_le.2 (by have := h1 z hz; omega)⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; have := h3 y hy; exact abs_le.2 (by omega)

theorem pairFlags_iff (hX : AbsLe X U) (hY : AbsLe Y U) (hV : AbsLe V U)
    (hlX : X.length = n * n) (hlY : Y.length = n * n) (hlV : V.length = n * n) {q : ℕ}
    (hq : q < n * n) :
    (pairFlags n X Y V).getD q 0 = 1 ↔ ∃ c ∈ lemmaFInstances (aeLevels U),
      (aeFlags n (instAB U V c.1 c.2) (instBC n U Y c.1) (instAC U X c.1)).getD q 0 = 1 := by
  have hn : 0 < n := by rcases n with _ | n <;> simp_all
  have hi : q / n < n := (Nat.div_lt_iff_lt_mul hn).2 hq
  have hj : q % n < n := Nat.mod_lt q hn
  have hqe : q / n * n + q % n = q := Nat.div_add_mod' q n
  have hbN := lt_two_pow_aeLevels U
  have hb : (3 * U : ℤ) < 2 ^ aeLevels U := by exact_mod_cast hbN
  have hidx (a b : Fin n) : a * n + b < n * n := by nlinarith [a.2, b.2]
  have hmem (l : List ℤ) (hl : l.length = n * n) (a b : Fin n) : l.getD (a * n + b) 0 ∈ l :=
    List.getD_eq_getElem _ _ (hl ▸ hidx a b) ▸ List.getElem_mem _
  have key := exists_lt_iff_exists_exactTriangle (fun (i k : Fin n) => X.getD (i * n + k) 0)
    (fun k j => Y.getD (k * n + j) 0) (fun i j => V.getD (i * n + j) 0) (W := U) (b := aeLevels U)
    (fun i k => hX _ (hmem X hlX i k)) (fun k j => hY _ (hmem Y hlY k j)) (by omega)
    (fun i j => by have := abs_le.1 (hV _ (hmem V hlV i j)); omega) ⟨q / n, hi⟩ ⟨q % n, hj⟩
  simp only [hqe] at key
  have hrange (f : ℕ → ℤ) : ((List.range (n * n)).map f).getD q 0 = f q := by
    simp [List.getD_eq_getElem?_getD, hq]
  simp only [pairFlags, aeFlags, hrange, flag_eq_one_iff]
  rw [show (∃ k < n, X.getD (q / n * n + k) 0 + Y.getD (k * n + q % n) 0 < V.getD q 0) ↔
      ∃ k : Fin n, X.getD (q / n * n + k) 0 + Y.getD (k * n + q % n) 0 < V.getD q 0 from
    ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩, fun ⟨k, h⟩ => ⟨k, k.2, h⟩⟩, key]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  have hmap (l : List ℤ) (f : ℤ → ℤ) (idx : ℕ) (h : idx < n * n) (hl : l.length = n * n) :
      (l.map f).getD idx 0 = f (l.getD idx 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa [hl]), List.getD_eq_getElem _ _ (hl ▸ h), List.getElem_map]
  have hEq (k : Fin n) :
      etIK (fun i k => X.getD (i * n + k) 0) U c.1 ⟨q / n, hi⟩ k +
      etKJ (fun k j => Y.getD (k * n + j) 0) U c.1 k ⟨q % n, hj⟩ +
      etJI (fun i j => V.getD (i * n + j) 0) U c.1 c.2 ⟨q % n, hj⟩ ⟨q / n, hi⟩ =
      (instAB U V c.1 c.2).getD q 0 + (instBC n U Y c.1).getD (q % n * n + k) 0 +
      (instAC U X c.1).getD (q / n * n + k) 0 := by
    simp only [instAB, instBC, instAC, affL, etIK, etKJ, etJI]
    rw [hmap _ _ _ hq (by simp [hlV]), hmap _ _ _ hq (by simp [hlV]), hmap _ _ _ hq hlV,
      hmap _ _ _ (hidx ⟨q % n, hj⟩ k) (by simp), transposeL_getD _ _ hj k.2,
      hmap _ _ _ (hidx ⟨q / n, hi⟩ k) (by simp [hlX]), hmap _ _ _ (hidx ⟨q / n, hi⟩ k) hlX]
    simp only [prefQ, one_mul, hqe]; ring
  exact ⟨fun ⟨k, hk⟩ => ⟨k, k.2, hEq k ▸ hk⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, (hEq ⟨k, hk⟩).symm ▸ h⟩⟩

end Lists

noncomputable def orFlags (N : ℕ) (S : ℕ × ℤ → Prop) (hit : ℕ × ℤ → ℕ → Prop) : List ℤ :=
  (List.range N).map fun q => flag (∃ c, S c ∧ hit c q)

@[simp] theorem length_orFlags (N : ℕ) (S : ℕ × ℤ → Prop) (hit : ℕ × ℤ → ℕ → Prop) :
    (orFlags N S hit).length = N := by simp [orFlags]

theorem orFlags_congr {N : ℕ} {S S' : ℕ × ℤ → Prop} {hit : ℕ × ℤ → ℕ → Prop}
    (h : ∀ c, S c ↔ S' c) : orFlags N S hit = orFlags N S' hit :=
  List.map_congr_left fun _ _ => flag_congr (exists_congr fun c => and_congr_left fun _ => h c)

theorem orFlags_mem (N : ℕ) (S : ℕ × ℤ → Prop) (hit : ℕ × ℤ → ℕ → Prop) :
    ∀ z ∈ orFlags N S hit, z = 0 ∨ z = 1 := fun _ hz => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; unfold flag; split_ifs <;> simp

theorem orFlags_false (N : ℕ) (hit : ℕ × ℤ → ℕ → Prop) {l : List ℤ} (hl : l.length = N) :
    orFlags N (fun _ => False) hit = affL 0 0 l :=
  List.ext_getElem (by simp [hl]) fun _ _ _ => by simp [orFlags, affL, flag]

theorem orL_orFlags {N : ℕ} {S : ℕ × ℤ → Prop} {hit : ℕ × ℤ → ℕ → Prop} {c : ℕ × ℤ} {F : List ℤ}
    (hF : F.length = N) (hhit : ∀ q < N, hit c q ↔ F.getD q 0 = 1)
    (h01 : ∀ f ∈ F, f = 0 ∨ f = 1) :
    orL (orFlags N S hit) F = orFlags N (fun c' => S c' ∨ c' = c) hit := by
  refine List.ext_getElem (by simp [hF]) fun i _ h2 => ?_
  have hi : i < N := by simpa using h2
  have hc := hhit i hi; rw [List.getD_eq_getElem _ _ (hF ▸ hi)] at hc
  simp only [orL, orFlags, List.getElem_zipWith, List.getElem_map, List.getElem_range]
  rcases h01 _ (List.getElem_mem (hF ▸ hi)) with h | h
  · rw [h, flag_congr (show (∃ c', (S c' ∨ c' = c) ∧ hit c' i) ↔ ∃ c', S c' ∧ hit c' i from
      ⟨fun ⟨c', hc', hh⟩ => ⟨c', hc'.resolve_right fun he =>
        absurd (hc.1 (he ▸ hh)) (by rw [h]; decide), hh⟩,
      fun ⟨c', hc', hh⟩ => ⟨c', Or.inl hc', hh⟩⟩)]; ring
  · rw [h, flag_of (p := ∃ c', (S c' ∨ c' = c) ∧ hit c' i) ⟨c, Or.inr rfl, hc.2 h⟩]
    unfold flag; split_ifs <;> ring

def Above (ℓ b : ℕ) (c : ℕ × ℤ) : Prop := ℓ < c.1 ∧ c.1 ≤ b ∧ (c.2 = 2 ∨ c.2 = 3)

theorem above_step {ℓ b : ℕ} (h : ℓ + 1 ≤ b) (c : ℕ × ℤ) :
    ((Above (ℓ + 1) b c ∨ c = (ℓ + 1, 2)) ∨ c = (ℓ + 1, 3)) ↔ Above ℓ b c := by
  obtain ⟨l, r⟩ := c; simp only [Above, Prod.mk.injEq]; omega

theorem above_self (b : ℕ) (c : ℕ × ℤ) : ¬ Above b b c := fun h => by
  have := h.1; have := h.2.1; omega

theorem above_zero_iff (b : ℕ) (c : ℕ × ℤ) :
    (((Above 0 b c ∨ c = (0, 2)) ∨ c = (0, 3)) ∨ c = (0, 1)) ↔ c ∈ lemmaFInstances b := by
  obtain ⟨l, r⟩ := c
  simp only [Above, Prod.mk.injEq, lemmaFInstances, Finset.mem_insert, Finset.mem_product,
    Finset.mem_range, Finset.mem_singleton]
  omega

theorem orFlags_eq_pairFlags {n U : ℕ} {X Y V : List ℤ} (hX : AbsLe X U) (hY : AbsLe Y U)
    (hV : AbsLe V U) (hlX : X.length = n * n) (hlY : Y.length = n * n) (hlV : V.length = n * n) :
    orFlags (n * n) (fun c => c ∈ lemmaFInstances (aeLevels U))
      (fun c q => (aeFlags n (instAB U V c.1 c.2) (instBC n U Y c.1) (instAC U X c.1)).getD q 0 = 1)
      = pairFlags n X Y V := by
  refine List.ext_getElem (by simp [pairFlags]) fun q h1 _ => ?_
  have hq : q < n * n := by simpa using h1
  have h := pairFlags_iff hX hY hV hlX hlY hlV hq
  rw [List.getD_eq_getElem _ _ (by simp [pairFlags, hq])] at h
  simp only [orFlags, List.getElem_map, List.getElem_range]
  by_cases hp : (pairFlags n X Y V)[q] = 1
  · rw [hp, flag_of (h.1 hp)]
  · rw [flag_of_not fun hh => hp (h.2 hh)]
    have : (pairFlags n X Y V)[q] = 0 ∨ (pairFlags n X Y V)[q] = 1 := by
      simp only [pairFlags, List.getElem_map, List.getElem_range]; unfold flag; split_ifs <;> simp
    omega

end ImprovedExponents.AllEdges
