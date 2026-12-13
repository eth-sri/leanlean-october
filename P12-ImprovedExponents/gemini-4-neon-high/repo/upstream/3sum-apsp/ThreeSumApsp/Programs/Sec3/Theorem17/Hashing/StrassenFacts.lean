module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.RingOps
public import ThreeSumApsp.Spec.Sec3.Theorem17.Strassen

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

theorem length_vlinList (s : ℤ) {A B : List ℤ} {n : ℕ} (hA : A.length = n) (hB : B.length = n) :
    (vlinList s A B).length = n := by simp [vlinList, hA, hB]

theorem _root_.ThreeSumApsp.AbsLe.vlinList {s a b : ℤ} {A B : List ℤ} (hA : AbsLe A a) (hB : AbsLe B b)
    (hs : |s| ≤ 1) : AbsLe (vlinList s A B) (a + b) := fun _ hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 : i < A.length := by simp only [Sec3.vlinList, List.length_zipWith] at hi; omega
  have h2 : i < B.length := by simp only [Sec3.vlinList, List.length_zipWith] at hi; omega
  simp only [Sec3.vlinList, List.getElem_zipWith]
  exact (abs_add_le _ _).trans (add_le_add (hA.getElem h1)
    ((abs_mul s _).symm ▸ (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hB.getElem h2)))

theorem _root_.ThreeSumApsp.AbsLe.trans_le {l : List ℤ} {a b : ℤ} (h : AbsLe l a) (hab : a ≤ b) : AbsLe l b :=
  fun _ hx => (h _ hx).trans hab

theorem absLe_zeros (q : ℕ) : AbsLe (zeros q) 0 := fun _ hx => by
  simp only [zeros, List.mem_replicate] at hx; simp [hx.2]

theorem length_quarter {q t : ℕ} {l : List ℤ} (h : l.length = 4 * q) (ht : t < 4) : (quarter q t l).length = q := by
  have : t * q + q ≤ 4 * q := Nat.mul_add_le_mul ht le_rfl
  rw [quarter, List.length_take, List.length_drop, h]; omega

theorem _root_.ThreeSumApsp.AbsLe.quarter {q t : ℕ} {l : List ℤ} {a : ℤ} (h : AbsLe l a) : AbsLe (quarter q t l) a :=
  fun _ hx => h _ (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem _root_.Light.ArrayAt.quarter {μ : ℕ → ℤ} {a q t top : ℕ} {l : List ℤ} {U : ℤ}
    (h : ArrayAt μ a l (4 * q) U top) (ht : t < 4) : ArrayAt μ (a + t * q) (quarter q t l) q U top :=
  h.drop_take (Nat.mul_add_le_mul ht le_rfl)

theorem _root_.Light.ArrayAt.vlinList {μ μ' : ℕ → ℤ} {a dst n top top' : ℕ} {A B : List ℤ} {s U V W : ℤ}
    (hA : ArrayAt μ a A n U top) (lenB : B.length = n) (leB : AbsLe B V) (hs : |s| ≤ 1)
    (seg : Seg μ' dst (vlinList s A B)) (hW : U + V ≤ W := by light_arith) (below : dst + n ≤ top' := by light_arith) :
    ArrayAt μ' dst (vlinList s A B) n W top' :=
  ⟨length_vlinList s hA.len lenB, seg, (hA.bound.vlinList leB hs).trans_le hW, below⟩

theorem length_strassenList (p : ℕ) :
    ∀ (j : ℕ) (A B : List ℤ), A.length = 4 ^ j * p → B.length = 4 ^ j * p → (strassenList p j A B).length = 4 ^ j * p
  | 0, _, _, _, _ => by simp [strassenList, cconv]
  | j + 1, A, B, hA, hB => by
    have qa : ∀ t < 4, (quarter (4 ^ j * p) t A).length = 4 ^ j * p := fun _ ht => length_quarter (by rw [hA]; ring) ht
    have qb : ∀ t < 4, (quarter (4 ^ j * p) t B).length = 4 ^ j * p := fun _ ht => length_quarter (by rw [hB]; ring) ht
    have hs := length_strassenList p j
    have ha : ∀ X Y : List ℤ, X.length = 4 ^ j * p → Y.length = 4 ^ j * p → (vadd X Y).length = 4 ^ j * p := fun _ _ h1 h2 => by simp [vadd, h1, h2]
    have hb : ∀ X Y : List ℤ, X.length = 4 ^ j * p → Y.length = 4 ^ j * p → (vsub X Y).length = 4 ^ j * p := fun _ _ h1 h2 => by simp [vsub, h1, h2]
    simp only [strassenList, List.length_append]
    rw [ha, ha, ha, ha]; · ring
    all_goals repeat' first | apply ha | apply hb | apply hs | exact qa _ (by omega) | exact qb _ (by omega)

def phaseM (p j : ℕ) (sA : ℤ) (A1 A2 : List ℤ) (sB : ℤ) (B1 B2 : List ℤ) : List ℤ :=
  strassenList p j (vlinList sA A1 A2) (vlinList sB B1 B2)

def strassenBound (p j : ℕ) (α β : ℤ) : ℤ := 16 ^ j * (p * α * β)

theorem strassenBound_nonneg {p j : ℕ} {α β : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : 0 ≤ strassenBound p j α β := by
  unfold strassenBound; positivity

theorem strassenBound_succ (p j : ℕ) (α β : ℤ) : strassenBound p (j + 1) α β = 4 * strassenBound p j (2 * α) (2 * β) := by
  unfold strassenBound; ring

theorem strassenBound_one_one (p K : ℕ) : strassenBound p K 1 1 = ((16 ^ K * p : ℕ) : ℤ) := by
  unfold strassenBound; push_cast; ring

theorem le_strassenBound_left {p j : ℕ} {α β : ℤ} (hp : 1 ≤ p) (hα : 1 ≤ α) (hβ : 1 ≤ β) : α ≤ strassenBound p j α β := by
  have : (1 : ℤ) ≤ 16 ^ j := one_le_pow₀ (by norm_num); have : (1 : ℤ) ≤ p := by exact_mod_cast hp
  calc α = 1 * (1 * α * 1) := by ring
    _ ≤ 16 ^ j * (p * α * β) := by gcongr

theorem le_strassenBound_right {p j : ℕ} {α β : ℤ} (hp : 1 ≤ p) (hα : 1 ≤ α) (hβ : 1 ≤ β) : β ≤ strassenBound p j α β := by
  have : (1 : ℤ) ≤ 16 ^ j := one_le_pow₀ (by norm_num); have : (1 : ℤ) ≤ p := by exact_mod_cast hp
  calc β = 1 * (1 * 1 * β) := by ring
    _ ≤ 16 ^ j * (p * α * β) := by gcongr

theorem absLe_strassenList (p : ℕ) :
    ∀ (j : ℕ) (A B : List ℤ) (α β : ℤ), AbsLe A α → AbsLe B β → 0 ≤ α → 0 ≤ β →
      AbsLe (strassenList p j A B) (strassenBound p j α β)
  | 0, A, B, α, β, leA, leB, hα, hβ => fun _ hx => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    simp only [strassenBound, pow_zero, one_mul, mul_assoc]; exact abs_convPartialSum_le (p := p) leA leB hα hβ r p
  | j + 1, A, B, α, β, leA, leB, hα, hβ => by
    have ih := fun X Y hX hY => absLe_strassenList p j X Y (2 * α) (2 * β) hX hY (by omega) (by omega)
    have hadd : ∀ {X Y : List ℤ} {x y : ℤ}, AbsLe X x → AbsLe Y y → AbsLe (vadd X Y) (x + y) := fun hX hY => vlinList_one _ _ ▸ hX.vlinList hY (by simp)
    have hsub : ∀ {X Y : List ℤ} {x y : ℤ}, AbsLe X x → AbsLe Y y → AbsLe (vsub X Y) (x + y) := fun hX hY => vlinList_neg_one _ _ ▸ hX.vlinList hY (by simp)
    have qa : ∀ t, AbsLe (quarter (4 ^ j * p) t A) α := fun _ => leA.quarter
    have qb : ∀ t, AbsLe (quarter (4 ^ j * p) t B) β := fun _ => leB.quarter
    have m1 := ih _ _ ((hadd (qa 0) (qa 3)).trans_le (by omega)) ((hadd (qb 0) (qb 3)).trans_le (by omega))
    have m2 := ih _ _ ((hadd (qa 2) (qa 3)).trans_le (by omega)) ((qb 0).trans_le (by omega))
    have m3 := ih _ _ ((qa 0).trans_le (by omega)) ((hsub (qb 1) (qb 3)).trans_le (by omega))
    have m4 := ih _ _ ((qa 3).trans_le (by omega)) ((hsub (qb 2) (qb 0)).trans_le (by omega))
    have m5 := ih _ _ ((hadd (qa 0) (qa 1)).trans_le (by omega)) ((qb 3).trans_le (by omega))
    have m6 := ih _ _ ((hsub (qa 2) (qa 0)).trans_le (by omega)) ((hadd (qb 0) (qb 1)).trans_le (by omega))
    have m7 := ih _ _ ((hsub (qa 1) (qa 3)).trans_le (by omega)) ((hadd (qb 2) (qb 3)).trans_le (by omega))
    have hR := strassenBound_nonneg (p := p) (j := j) (by omega : 0 ≤ 2 * α) (by omega : 0 ≤ 2 * β)
    rw [strassenBound_succ]; intro x hx; simp only [strassenList, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact (hadd (hsub (hadd m1 m4) m5) m7).trans_le (by omega) x hx
    · exact (hadd m3 m5).trans_le (by omega) x hx
    · exact (hadd m2 m4).trans_le (by omega) x hx
    · exact (hadd (hadd (hsub m1 m2) m3) m6).trans_le (by omega) x hx

theorem strassenList_succ_eq_phases (p j : ℕ) (A B : List ℤ) (hA : A.length = 4 ^ (j + 1) * p)
    (hB : B.length = 4 ^ (j + 1) * p) :
    let q := 4 ^ j * p; let a := fun t => quarter q t A; let b := fun t => quarter q t B
    let m1 := phaseM p j 1 (a 0) (a 3) 1 (b 0) (b 3)
    let m2 := phaseM p j 1 (a 2) (a 3) 0 (b 0) (b 0)
    let m3 := phaseM p j 0 (a 0) (a 0) (-1) (b 1) (b 3)
    let m4 := phaseM p j 0 (a 3) (a 3) (-1) (b 2) (b 0)
    let m5 := phaseM p j 1 (a 0) (a 1) 0 (b 3) (b 3)
    let m6 := phaseM p j (-1) (a 2) (a 0) 1 (b 0) (b 1)
    let m7 := phaseM p j (-1) (a 1) (a 3) 1 (b 2) (b 3)
    strassenList p (j + 1) A B
      = vlinList 1 (vlinList 0 (vlinList (-1) (vlinList 1 (vlinList 1 (zeros q) m1) m4) m5) m6) m7
        ++ vlinList 1 (vlinList 1 (zeros q) m3) m5
        ++ vlinList 1 (vlinList 1 (zeros q) m2) m4
        ++ vlinList 0 (vlinList 1 (vlinList 1 (vlinList (-1) (vlinList 1 (zeros q) m1) m2) m3) m6) m7 := by
  intro q a b m1 m2 m3 m4 m5 m6 m7
  have hA' : A.length = 4 * q := by rw [hA]; ring
  have hB' : B.length = 4 * q := by rw [hB]; ring
  have hml : ∀ sA sB {t1 t2 t3 t4}, t1 < 4 → t2 < 4 → t3 < 4 → t4 < 4 →
      (phaseM p j sA (a t1) (a t2) sB (b t3) (b t4)).length = q := fun _ _ {_ _ _ _} h1 h2 h3 h4 =>
    length_strassenList p j _ _ (length_vlinList _ (length_quarter hA' h1) (length_quarter hA' h2))
      (length_vlinList _ (length_quarter hB' h3) (length_quarter hB' h4))
  have hv0 : ∀ {X Y : List ℤ}, X.length = Y.length → vlinList 0 X Y = X := fun h =>
    List.ext_getElem (by simp [vlinList, h]) fun _ _ _ => by simp [vlinList]
  have hvz : ∀ {X : List ℤ}, X.length = q → vlinList 1 (zeros q) X = X := fun h =>
    List.ext_getElem (by simp [vlinList, zeros, h]) fun _ _ _ => by simp [vlinList, zeros]
  have l1 := hml 1 1 (t1 := 0) (t2 := 3) (t3 := 0) (t4 := 3) (by omega) (by omega) (by omega) (by omega)
  have l2 := hml 1 0 (t1 := 2) (t2 := 3) (t3 := 0) (t4 := 0) (by omega) (by omega) (by omega) (by omega)
  have l3 := hml 0 (-1) (t1 := 0) (t2 := 0) (t3 := 1) (t4 := 3) (by omega) (by omega) (by omega) (by omega)
  have l4 := hml 0 (-1) (t1 := 3) (t2 := 3) (t3 := 2) (t4 := 0) (by omega) (by omega) (by omega) (by omega)
  have l5 := hml 1 0 (t1 := 0) (t2 := 1) (t3 := 3) (t4 := 3) (by omega) (by omega) (by omega) (by omega)
  have l6 := hml (-1) 1 (t1 := 2) (t2 := 0) (t3 := 0) (t4 := 1) (by omega) (by omega) (by omega) (by omega)
  have l7 := hml (-1) 1 (t1 := 1) (t2 := 3) (t3 := 2) (t4 := 3) (by omega) (by omega) (by omega) (by omega)
  rw [hvz l1, hvz l3, hvz l2, hv0 (by rw [length_vlinList _ (length_vlinList _ l1 l4) l5, l6]),
    hv0 (by rw [length_vlinList _ (length_vlinList _ (length_vlinList _ l1 l2) l3) l6, l7])]
  simp only [m2, m3, m4, m5, m6, m7, phaseM, vlinList_one, vlinList_neg_one, hv0 rfl]; rfl

end Light.Sec3
