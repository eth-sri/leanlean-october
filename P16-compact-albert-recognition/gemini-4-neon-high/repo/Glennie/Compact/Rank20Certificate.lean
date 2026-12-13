/- Shared division-free Gaussian determinant certificate, ring-valued Albert
   arithmetic `AlbR`, and `Z3 = Z[sqrt 3]`. -/
module

public import Glennie.Native
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.Zsqrtd.Basic

@[expose] public section

namespace Glennie.Compact.Rank20Certificate

set_option autoImplicit false

/-! ## Division-free Gaussian elimination determinant certificate -/

section Gauss
variable {K : Type*}

def matOfRows [Zero K] (n : ℕ) (rs : List (List K)) : Matrix (Fin n) (Fin n) K :=
  fun i j => (rs.getD i.1 []).getD j.1 0

def splitPivot [Zero K] [DecidableEq K] :
    List (List K) → Option (K × List K × List (List K))
  | [] => none
  | [] :: _ => none
  | (a :: as) :: rs =>
    if a ≠ 0 then some (a, as, rs)
    else (splitPivot rs).map fun (p, ps, rest) => (p, ps, (a :: as) :: rest)

def elimStep [Ring K] (p : K) (ps : List K) : List (List K) → List (List K)
  | [] => []
  | [] :: rs => [] :: elimStep p ps rs
  | (x :: xs) :: rs =>
    List.zipWith (fun a b => p * a - x * b) xs ps :: elimStep p ps rs

def gaussNonzero [Ring K] [DecidableEq K] : ℕ → List (List K) → Bool
  | 0, _ => true
  | n + 1, rs =>
    match splitPivot rs with
    | none => false
    | some (p, ps, rest) => gaussNonzero n (elimStep p ps rest)

private theorem splitPivot_spec [Zero K] [DecidableEq K] :
    ∀ {rs : List (List K)} {p ps rest}, splitPivot rs = some (p, ps, rest) →
      p ≠ 0 ∧ ((p :: ps) :: rest).length = rs.length ∧
      (∀ r ∈ (p :: ps) :: rest, r ∈ rs) ∧
      ∃ σ : Equiv.Perm (Fin rs.length), ∀ i : Fin rs.length,
        rs.getD i.1 [] = ((p :: ps) :: rest).getD (σ i).1 [] := by
  intro rs
  induction rs with
  | nil => simp [splitPivot]
  | cons r rs ih =>
    intro p ps rest h
    cases r with
    | nil => simp [splitPivot] at h
    | cons a as =>
      simp only [splitPivot] at h
      split_ifs at h with ha
      · cases h; exact ⟨ha, rfl, fun _ h => h, Equiv.refl _, fun _ => rfl⟩
      · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', ps', rest'⟩, hsp, hEq⟩
        cases hEq
        obtain ⟨hp, hlen, hmem, σ, hσ⟩ := ih hsp
        refine ⟨hp, by simpa using hlen, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_of_mem _ (hmem _ (by simp))
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp
            · exact List.mem_cons_of_mem _ (hmem _ (by simp [hx]))
        · have hpos : 0 < rs.length := by
            cases rs with | nil => simp [splitPivot] at hsp | cons _ _ => simp
          let lift : Equiv.Perm (Fin (rs.length + 1)) :=
            { toFun := Fin.cases 0 (fun j => (σ j).succ)
              invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
              left_inv := Fin.cases (by simp) (fun j => by simp)
              right_inv := Fin.cases (by simp) (fun j => by simp) }
          let sw : Equiv.Perm (Fin (rs.length + 1)) :=
            Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
          refine ⟨lift.trans sw, Fin.cases ?_ (fun j => ?_)⟩
          · change (a :: as) = ((p' :: ps') :: (a :: as) :: rest').getD (sw 0).1 []
            rw [show (0 : Fin (rs.length + 1)) = ⟨0, by omega⟩ from rfl,
              Equiv.swap_apply_left]; rfl
          · change rs.getD j.1 [] =
              ((p' :: ps') :: (a :: as) :: rest').getD (sw (σ j).succ).1 []
            rw [hσ j]
            cases hσj : (σ j).1 with
            | zero =>
              rw [show (σ j).succ = ⟨1, by omega⟩ from Fin.ext (by simp [hσj]),
                Equiv.swap_apply_right]; simp
            | succ k =>
              have hne0 : (σ j).succ ≠ ⟨0, by omega⟩ := Fin.succ_ne_zero _
              have hne1 : (σ j).succ ≠ ⟨1, by omega⟩ := fun h1 => by
                have := congrArg Fin.val h1; simp [hσj] at this
              rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; simp [hσj]

private theorem schur_det [CommRing K] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (M 0 0) ^ n * M.det = M 0 0 * (Matrix.of fun i j : Fin n =>
      M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ).det := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else 0)
    else if j = 0 then -M i 0 else if i = j then M 0 0 else 0
  have hL : L.det = (M 0 0) ^ n := by
    rw [Matrix.det_of_isLowerTriangular L]
    · rw [Fin.prod_univ_succ]; simp [L, Fin.succ_ne_zero]
    · intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := fun h0 => by subst h0; exact Nat.not_lt_zero i.1 hij
      simp [L, hne, hj0]
  have hLM : ∀ i j, (L * M) i j =
      if i = 0 then M 0 j else M 0 0 * M i j - M i 0 * M 0 j := by
    intro i j; simp only [Matrix.mul_apply, L, Matrix.of_apply]
    split_ifs with hi
    · subst hi; rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true })
    · rw [Fin.sum_univ_succ]; simp only [↓reduceIte, neg_mul]
      rw [Finset.sum_eq_single (i.pred hi)]
      · simp [hi, sub_eq_add_neg, add_comm]
      · intro k _ hk
        have hne : i ≠ k.succ := fun h => hk (by simp [h])
        simp [Fin.succ_ne_zero, hne]
      · simp
  rw [← hL, ← Matrix.det_mul, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, hLM, ↓reduceIte]
    congr 1; apply congrArg Matrix.det; ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_zero, hLM, Fin.succ_ne_zero]
  · intro i _ hi; simp [hLM, hi, mul_comm]
  · simp

private theorem elimStep_spec [Ring K] (p : K) (ps : List K) (n : ℕ)
    (hps : ps.length = n) (rest : List (List K)) (hrest : ∀ r ∈ rest, r.length = n + 1) :
    (elimStep p ps rest).length = rest.length ∧
    (∀ r ∈ elimStep p ps rest, r.length = n) ∧
    ∀ i j : Fin n, i.1 < rest.length →
      ((elimStep p ps rest).getD i.1 []).getD j.1 0 =
        p * (rest.getD i.1 []).getD (j.1 + 1) 0 -
          (rest.getD i.1 []).getD 0 0 * ps.getD j.1 0 := by
  induction rest with
  | nil => simp [elimStep]
  | cons r rs ih =>
    cases r with
    | nil => exact absurd (hrest [] (by simp)) (by simp)
    | cons x xs =>
      have hxs : xs.length = n := by simpa using hrest (x :: xs) (by simp)
      obtain ⟨hl, hr, hg⟩ := ih fun r hr => hrest r (by simp [hr])
      refine ⟨by simp [elimStep, hl], ?_, ?_⟩
      · intro r hr'; rcases List.mem_cons.mp hr' with rfl | hr'
        · simp [hxs, hps]
        · exact hr r hr'
      · intro i j hi
        cases hi0 : i.1 with
        | zero =>
          change (List.zipWith (fun a b => p * a - x * b) xs ps).getD j.1 0 =
            p * (x :: xs).getD (j.1 + 1) 0 - (x :: xs).getD 0 0 * ps.getD j.1 0
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero]
          have h1 : j.1 < (List.zipWith (fun a b => p * a - x * b) xs ps).length := by simp [hxs, hps]
          rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (by omega : j.1 < xs.length),
            List.getElem?_eq_getElem (by omega : j.1 < ps.length)]; simp
        | succ k =>
          change ((elimStep p ps rs).getD k []).getD j.1 0 =
            p * (rs.getD k []).getD (j.1 + 1) 0 - (rs.getD k []).getD 0 0 * ps.getD j.1 0
          exact hg ⟨k, by omega⟩ j (by simp [hi0] at hi; omega)

private theorem det_ne_zero_of_gauss [CommRing K] [IsDomain K] [DecidableEq K] :
    ∀ {n : ℕ} {rs : List (List K)}, rs.length = n → (∀ r ∈ rs, r.length = n) →
      gaussNonzero n rs = true → (matOfRows n rs).det ≠ 0 := by
  intro n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro rs hlen hrows hg
    simp only [gaussNonzero] at hg
    cases hsp : splitPivot rs with
    | none => simp [hsp] at hg
    | some val =>
      rcases val with ⟨p, ps, rest⟩
      simp only [hsp] at hg
      obtain ⟨hp, hlen', hmem, σ, hσ⟩ := splitPivot_spec hsp
      let e : Equiv.Perm (Fin (n + 1)) := (finCongr hlen.symm).trans (σ.trans (finCongr hlen))
      have hsub : matOfRows (n + 1) rs =
          (matOfRows (n + 1) ((p :: ps) :: rest)).submatrix e id := by
        ext i j; simp only [matOfRows, Matrix.submatrix_apply, id_eq]
        rw [show rs.getD i.1 [] = ((p :: ps) :: rest).getD (σ ⟨i.1, by omega⟩).1 [] from
          hσ ⟨i.1, by omega⟩]; rfl
      rw [hsub, Matrix.det_permute]
      refine mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]) ?_
      have hps_len : ps.length = n := by simpa using hrows (p :: ps) (hmem _ (by simp))
      have hrest_len : rest.length = n := by
        have : rest.length + 1 = n + 1 := by simpa [hlen] using hlen'
        omega
      obtain ⟨hel, her, heg⟩ := elimStep_spec p ps n hps_len rest fun r hr => hrows r (hmem r (by simp [hr]))
      have hdet_elim := ih (hel.trans hrest_len) her hg
      intro h0
      have hsc := schur_det (matOfRows (n + 1) ((p :: ps) :: rest))
      rw [h0, mul_zero] at hsc
      have heqM : (Matrix.of fun i j : Fin n =>
          matOfRows (n + 1) ((p :: ps) :: rest) 0 0 *
            matOfRows (n + 1) ((p :: ps) :: rest) i.succ j.succ -
          matOfRows (n + 1) ((p :: ps) :: rest) i.succ 0 *
            matOfRows (n + 1) ((p :: ps) :: rest) 0 j.succ) =
          matOfRows n (elimStep p ps rest) := by
        ext i j; simp only [Matrix.of_apply, matOfRows, Fin.val_succ, Fin.val_zero,
          List.getD_cons_zero, List.getD_cons_succ]; exact (heg i j (by omega)).symm
      rw [heqM] at hsc
      exact mul_ne_zero hp hdet_elim hsc.symm

theorem det_ne_zero_of_gauss_matrix [CommRing K] [IsDomain K] [DecidableEq K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K)
    (h : gaussNonzero n (List.ofFn fun i => List.ofFn fun j => M i j) = true) :
    M.det ≠ 0 := by
  rw [show M = matOfRows n (List.ofFn fun i => List.ofFn fun j => M i j) from by
    ext i j; simp [matOfRows]]
  exact det_ne_zero_of_gauss (by simp) (by simp) h

end Gauss

/-! ## Exact ring-valued Albert algebra `AlbR` -/

abbrev Q4 (R : Type*) := R × R × R × R
abbrev O8 (R : Type*) := Q4 R × Q4 R
abbrev AlbR (R : Type*) := R × R × R × O8 R × O8 R × O8 R

section AlbROps
variable {R : Type*} [CommRing R]

def qZero : Q4 R := (0, 0, 0, 0)
def qAdd (a b : Q4 R) : Q4 R := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def qSub (a b : Q4 R) : Q4 R := (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)
def qNeg (a : Q4 R) : Q4 R := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
def qSmul (c : R) (a : Q4 R) : Q4 R := (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2)
def qConj (a : Q4 R) : Q4 R := (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
def qMul (a b : Q4 R) : Q4 R :=
  (a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)
def qDot (a b : Q4 R) : R := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

def oZero : O8 R := (qZero, qZero)
def oAdd (x y : O8 R) : O8 R := (qAdd x.1 y.1, qAdd x.2 y.2)
def oSub (x y : O8 R) : O8 R := (qSub x.1 y.1, qSub x.2 y.2)
def oSmul (c : R) (x : O8 R) : O8 R := (qSmul c x.1, qSmul c x.2)
def oConj (x : O8 R) : O8 R := (qConj x.1, qNeg x.2)
def oMul (x y : O8 R) : O8 R :=
  (qSub (qMul x.1 y.1) (qMul (qConj y.2) x.2),
   qAdd (qMul y.2 x.1) (qMul x.2 (qConj y.1)))
def oDot (x y : O8 R) : R := qDot x.1 y.1 + qDot x.2 y.2

def aZero : AlbR R := (0, 0, 0, oZero, oZero, oZero)
def aAdd (x y : AlbR R) : AlbR R :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1,
   oAdd x.2.2.2.1 y.2.2.2.1, oAdd x.2.2.2.2.1 y.2.2.2.2.1, oAdd x.2.2.2.2.2 y.2.2.2.2.2)
def aSub (x y : AlbR R) : AlbR R :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1,
   oSub x.2.2.2.1 y.2.2.2.1, oSub x.2.2.2.2.1 y.2.2.2.2.1, oSub x.2.2.2.2.2 y.2.2.2.2.2)
def aTr (x : AlbR R) : R := x.1 + x.2.1 + x.2.2.1

/-- Unscaled Jordan product `2 * (x ∘ y)`. -/
def j2 (x y : AlbR R) : AlbR R :=
  (2 * (x.1 * y.1 + oDot x.2.2.2.1 y.2.2.2.1 + oDot x.2.2.2.2.1 y.2.2.2.2.1),
   2 * (x.2.1 * y.2.1 + oDot x.2.2.2.1 y.2.2.2.1 + oDot x.2.2.2.2.2 y.2.2.2.2.2),
   2 * (x.2.2.1 * y.2.2.1 + oDot x.2.2.2.2.1 y.2.2.2.2.1 + oDot x.2.2.2.2.2 y.2.2.2.2.2),
   oAdd (oAdd (oSmul (x.1 + x.2.1) y.2.2.2.1) (oSmul (y.1 + y.2.1) x.2.2.2.1))
        (oAdd (oMul x.2.2.2.2.1 (oConj y.2.2.2.2.2)) (oMul y.2.2.2.2.1 (oConj x.2.2.2.2.2))),
   oAdd (oAdd (oSmul (x.1 + x.2.2.1) y.2.2.2.2.1) (oSmul (y.1 + y.2.2.1) x.2.2.2.2.1))
        (oAdd (oMul x.2.2.2.1 y.2.2.2.2.2) (oMul y.2.2.2.1 x.2.2.2.2.2)),
   oAdd (oAdd (oSmul (x.2.1 + x.2.2.1) y.2.2.2.2.2) (oSmul (y.2.1 + y.2.2.1) x.2.2.2.2.2))
        (oAdd (oMul (oConj x.2.2.2.1) y.2.2.2.2.1) (oMul (oConj y.2.2.2.1) x.2.2.2.2.1)))

def coordsR (x : AlbR R) : Fin 27 → R :=
  let o1 := x.2.2.2.1; let o2 := x.2.2.2.2.1; let o3 := x.2.2.2.2.2
  ![x.1, x.2.1, x.2.2.1,
    o1.1.1, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2, o1.2.1, o1.2.2.1, o1.2.2.2.1, o1.2.2.2.2,
    o2.1.1, o2.1.2.1, o2.1.2.2.1, o2.1.2.2.2, o2.2.1, o2.2.2.1, o2.2.2.2.1, o2.2.2.2.2,
    o3.1.1, o3.1.2.1, o3.1.2.2.1, o3.1.2.2.2, o3.2.1, o3.2.2.1, o3.2.2.2.1, o3.2.2.2.2]

def liftQ (f : R →+* ℝ) (a : Q4 R) : Quaternion ℝ := ⟨f a.1, f a.2.1, f a.2.2.1, f a.2.2.2⟩
def liftO (f : R →+* ℝ) (x : O8 R) : Octonion := (liftQ f x.1, liftQ f x.2)
def liftA (f : R →+* ℝ) (x : AlbR R) : Albert :=
  ⟨f x.1, f x.2.1, f x.2.2.1, liftO f x.2.2.2.1, liftO f x.2.2.2.2.1, liftO f x.2.2.2.2.2⟩

theorem liftA_zero (f : R →+* ℝ) : liftA f aZero = 0 := by
  ext <;> simp [liftA, liftO, liftQ, aZero, oZero, qZero]

theorem liftA_add (f : R →+* ℝ) (x y : AlbR R) :
    liftA f (aAdd x y) = liftA f x + liftA f y := by
  ext <;> simp [liftA, liftO, liftQ, aAdd, oAdd, qAdd, map_add]

theorem liftA_sub (f : R →+* ℝ) (x y : AlbR R) :
    liftA f (aSub x y) = liftA f x - liftA f y := by
  ext <;> simp [liftA, liftO, liftQ, aSub, oSub, qSub, map_sub]

theorem liftA_tr (f : R →+* ℝ) (x : AlbR R) :
    trace (liftA f x) = f (aTr x) := by
  simp [trace, liftA, aTr, map_add]

private theorem liftQ_mul (f : R →+* ℝ) (a b : Q4 R) :
    liftQ f (qMul a b) = liftQ f a * liftQ f b := by
  ext <;> simp [liftQ, qMul, map_add, map_sub, map_mul] <;> ring

private theorem liftO_add (f : R →+* ℝ) (x y : O8 R) :
    liftO f (oAdd x y) = liftO f x + liftO f y := by
  ext <;> simp [liftO, liftQ, oAdd, qAdd, map_add]

private theorem liftO_smul (f : R →+* ℝ) (c : R) (x : O8 R) :
    liftO f (oSmul c x) = f c • liftO f x := by
  ext <;> simp [liftO, liftQ, oSmul, qSmul, map_mul]

private theorem liftO_conj (f : R →+* ℝ) (x : O8 R) :
    liftO f (oConj x) = octConj (liftO f x) := by
  ext <;> simp [liftO, liftQ, oConj, qConj, qNeg, octConj, map_neg]

private theorem liftO_mul (f : R →+* ℝ) (x y : O8 R) :
    liftO f (oMul x y) = octMul (liftO f x) (liftO f y) := by
  have hqS (a b : Q4 R) : liftQ f (qSub a b) = liftQ f a - liftQ f b := by
    ext <;> simp [liftQ, qSub, map_sub]
  have hqA (a b : Q4 R) : liftQ f (qAdd a b) = liftQ f a + liftQ f b := by
    ext <;> simp [liftQ, qAdd, map_add]
  have hqC (a : Q4 R) : liftQ f (qConj a) = star (liftQ f a) := by
    ext <;> simp [liftQ, qConj, map_neg]
  simp only [liftO, oMul, octMul, hqS, hqA, liftQ_mul, hqC]

private theorem liftO_dot (f : R →+* ℝ) (x y : O8 R) :
    f (oDot x y) = octDot (liftO f x) (liftO f y) := by
  simp [liftO, liftQ, oDot, qDot, octDot_coordinates, map_add, map_mul]; ring

theorem liftA_j2 (f : R →+* ℝ) (x y : AlbR R) :
    liftA f (j2 x y) = (2 : ℝ) • jordan (liftA f x) (liftA f y) := by
  apply Albert.ext
  · simp [liftA, j2, jordan_d0, liftO_dot, map_add, map_mul, map_ofNat]
  · simp [liftA, j2, jordan_d1, liftO_dot, map_add, map_mul, map_ofNat]
  · simp [liftA, j2, jordan_d2, liftO_dot, map_add, map_mul, map_ofNat]
  · simp only [liftA, j2, Albert.smul_o01, jordan_o01, liftO_add, liftO_smul, liftO_mul,
      liftO_conj, map_add, smul_smul]; norm_num; abel
  · simp only [liftA, j2, Albert.smul_o02, jordan_o02, liftO_add, liftO_smul, liftO_mul,
      map_add, smul_smul]; norm_num; abel
  · simp only [liftA, j2, Albert.smul_o12, jordan_o12, liftO_add, liftO_smul, liftO_mul,
      liftO_conj, map_add, smul_smul]; norm_num; abel

section MapA
variable {S : Type*} [CommRing S] (g : R →+* S)

def mapQ (a : Q4 R) : Q4 S := (g a.1, g a.2.1, g a.2.2.1, g a.2.2.2)
def mapO (x : O8 R) : O8 S := (mapQ g x.1, mapQ g x.2)
def mapA (x : AlbR R) : AlbR S :=
  (g x.1, g x.2.1, g x.2.2.1, mapO g x.2.2.2.1, mapO g x.2.2.2.2.1, mapO g x.2.2.2.2.2)

theorem mapA_sub (x y : AlbR R) : mapA g (aSub x y) = aSub (mapA g x) (mapA g y) := by
  simp [mapA, mapO, mapQ, aSub, oSub, qSub, map_sub]

theorem mapA_tr (x : AlbR R) : g (aTr x) = aTr (mapA g x) := by
  simp [mapA, aTr, map_add]

theorem mapA_j2 (x y : AlbR R) : mapA g (j2 x y) = j2 (mapA g x) (mapA g y) := by
  simp only [mapA, mapO, mapQ, j2, oAdd, oSub, oSmul, oMul, oConj, oDot,
    qAdd, qSub, qNeg, qSmul, qMul, qConj, qDot,
    map_add, map_sub, map_mul, map_neg, map_ofNat]

end MapA

end AlbROps

noncomputable def coord27 : Albert ≃ₗ[ℝ] (Fin 27 → ℝ) where
  toFun x :=
    ![x.d0, x.d1, x.d2,
      x.o01.1.re, x.o01.1.imI, x.o01.1.imJ, x.o01.1.imK,
      x.o01.2.re, x.o01.2.imI, x.o01.2.imJ, x.o01.2.imK,
      x.o02.1.re, x.o02.1.imI, x.o02.1.imJ, x.o02.1.imK,
      x.o02.2.re, x.o02.2.imI, x.o02.2.imJ, x.o02.2.imK,
      x.o12.1.re, x.o12.1.imI, x.o12.1.imJ, x.o12.1.imK,
      x.o12.2.re, x.o12.2.imI, x.o12.2.imJ, x.o12.2.imK]
  invFun c :=
    ⟨c 0, c 1, c 2,
     (⟨c 3, c 4, c 5, c 6⟩, ⟨c 7, c 8, c 9, c 10⟩),
     (⟨c 11, c 12, c 13, c 14⟩, ⟨c 15, c 16, c 17, c 18⟩),
     (⟨c 19, c 20, c 21, c 22⟩, ⟨c 23, c 24, c 25, c 26⟩)⟩
  left_inv x := by ext <;> rfl
  right_inv c := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by funext i; fin_cases i <;> rfl

theorem coord27_liftA {R : Type*} [CommRing R] (f : R →+* ℝ) (x : AlbR R) (i : Fin 27) :
    coord27 (liftA f x) i = f (coordsR x i) := by
  fin_cases i <;> rfl

/-! ## Z3 = Z[sqrt 3] -/

abbrev Z3 := ℤ√3

def liftZ3 {R : Type*} [CommRing R] (t : R) (ht : t * t = 3) : Z3 →+* R :=
  Zsqrtd.lift ⟨t, by simpa using ht⟩

noncomputable def liftR : Z3 →+* ℝ := liftZ3 (Real.sqrt 3) (Real.mul_self_sqrt (by norm_num))

theorem liftR_injective : Function.Injective liftR := by
  intro x y hxy
  change (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 3 = (y.re : ℝ) + (y.im : ℝ) * Real.sqrt 3 at hxy
  have h : (x.re : ℝ) - (y.re : ℝ) + ((x.im : ℝ) - (y.im : ℝ)) * Real.sqrt 3 = 0 := by linarith
  have him : x.im = y.im := by
    by_contra hne
    have hne' : ((x.im : ℝ) - (y.im : ℝ)) ≠ 0 := fun h0 =>
      hne (by exact_mod_cast sub_eq_zero.mp h0)
    have hq : Real.sqrt (3 : ℕ) = (((-(x.re - y.re) : ℚ) / (x.im - y.im : ℚ) : ℚ) : ℝ) := by
      push_cast; rw [eq_div_iff hne']; linarith
    have hirr : Irrational (Real.sqrt (3 : ℕ)) :=
      irrational_sqrt_natCast_iff.mpr fun ⟨k, hk⟩ => by
        rcases (by omega : k ≤ 1 ∨ 2 ≤ k) with _ | _ <;> nlinarith
    exact hirr.ne_rat _ hq
  have hre : x.re = y.re := by
    rw [him, sub_self, zero_mul, add_zero] at h
    exact_mod_cast sub_eq_zero.mp h
  exact Zsqrtd.ext hre him

end Glennie.Compact.Rank20Certificate
