import GS.F3
open Matrix
namespace GS
open UnitaryGeometry

theorem blk_diag {B : CMat 6} (h : Sp (·.1 / 2) B) {i j : Fin 3} (hij : i ≠ j) : blk (k := 3) (b := 2) B i j = 0 := by
  ext r s
  refine h _ _ ?_
  revert i j r s
  decide

/-- outer unitary block-diagonal factors do not change the sizes of the 2×2 block determinants -/
theorem det_outer {B B' C : CMat 6} (h : Sp (·.1 / 2) B) (h' : Sp (·.1 / 2) B') (u : B ∈ unitary _) (u' : B' ∈ unitary _) (i j : Fin 3) :
    ‖(blk (k := 3) (b := 2) (B * C * B') i j).det‖ = ‖(blk (k := 3) (b := 2) C i j).det‖ := by
  have hd {B : CMat 6} (h : Sp (·.1 / 2) B) (u : B ∈ unitary _) (i : Fin 3) : ‖(blk (k := 3) (b := 2) B i i).det‖ = 1 := by
    have h1 := (blk_mul (k := 3) (b := 2) B (star B) i i).symm.trans (congr(blk (k := 3) (b := 2) $((Unitary.mem_iff.1 u).2) i i).trans (blk_one ..))
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [blk_diag h hl.symm, zero_mul]) (by simp)] at h1
    have h2 : blk (k := 3) (b := 2) (star B) i i = star (blk (k := 3) (b := 2) B i i) := by ext; simp [blk]
    have h4 := congr(‖det $h1‖)
    rw [h2, star_eq_conjTranspose, det_mul, det_conjTranspose, norm_mul, norm_star] at h4
    simp at h4
    nlinarith [norm_nonneg (blk (k := 3) (b := 2) B i i).det]
  have : blk (k := 3) (b := 2) (B * C * B') i j = blk (k := 3) (b := 2) B i i * blk (k := 3) (b := 2) C i j * blk (k := 3) (b := 2) B' j j := by
    rw [blk_mul, Finset.sum_eq_single j (fun l _ hl => by rw [blk_diag h' hl, mul_zero]) (by simp), blk_mul, Finset.sum_eq_single i (fun l _ hl => by rw [blk_diag h hl.symm, zero_mul]) (by simp)]
  rw [this, det_mul, det_mul, norm_mul, norm_mul, hd h u, hd h' u', one_mul, mul_one]

/-- 2×2-block-diagonal integer matrix given by the rows of its blocks -/
def bz (v : Matrix (Fin 6) (Fin 2) ℤ) : Matrix (Fin 6) (Fin 6) ℤ := of fun i j => if i.1 / 2 = j.1 / 2 then v i ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩ else 0
def Pz : Matrix (Fin 6) (Fin 6) ℤ := of fun i j => if i = (![0, 3, 1, 4, 2, 5] : Fin 6 → Fin 6) j then 1 else 0
def M₄ := bz !![1, 0; 4, 3; 1, 0; -2, 3; 1, 0; 12, 7]
def M₃ := bz !![1, 1; 3, 1; 1, 1; 3, -1; 1, 1; 1, -3]
def M₂ := bz !![1, 1; 1, -3; 1, 1; 3, -1; 1, 1; 3, 1]
def M₁ := bz !![7, 0; -12, 1; 3, 0; 4, 1; 3, 0; -4, 1]
def Nz := M₄ * Pz * M₃ * Pz * M₂ * Pz * M₁
def dz : Fin 6 → ℤ := ![9, 27, 7, 14, 21, 42]
def kz : Fin 6 → ℤ := ![504, 1008, 3024, 1512, 7056, 21168]

theorem Nz_orth : Nz * diagonal dz * Nzᵀ = diagonal kz := by decide +kernel

theorem Nz_det : ∀ p ∈ [(0, 0, 27), (0, 2, 18), (1, 0, 27), (1, 1, 18), (2, 1, 27), (2, 2, (27 : ℤ))], let e (i : Fin 3) (r : Fin 2) : Fin 6 := finProdFinEquiv (i, r)
    let N r s := Nz (e p.1 r) (e p.2.1 s)
    (N 0 0 * N 1 1 - N 0 1 * N 1 0) ^ 2 * (dz (e p.2.1 0) * dz (e p.2.1 1)) * 128 = p.2.2 * (kz (e p.1 0) * kz (e p.1 1)) := by decide +kernel

noncomputable def Aq : Mat 6 := diagonal (fun i => (√(kz i))⁻¹) * Nz.map (Int.castRingHom ℝ) * diagonal fun j => √(dz j)

theorem dk_pos : (∀ i, 0 < dz i) ∧ ∀ i, 0 < kz i := by decide

theorem Aq_orth : Aq ∈ unitary (Mat 6) := by
  have h1 : Nz.map (Int.castRingHom ℝ) * diagonal (fun j => (dz j : ℝ)) * (Nz.map (Int.castRingHom ℝ))ᵀ = diagonal fun i => (kz i : ℝ) := by
    have := congr(($Nz_orth).map (Int.castRingHom ℝ))
    rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), diagonal_map (map_zero _), transpose_map] at this
    exact this
  have h2 i : (0 : ℝ) < kz i := by exact_mod_cast dk_pos.2 i
  have h3 i : √(dz i : ℝ) * √(dz i : ℝ) = dz i := Real.mul_self_sqrt (by exact_mod_cast (dk_pos.1 i).le)
  have h : Aq * star Aq = 1 := by
    have : Aq * star Aq = diagonal (fun i => (√(kz i))⁻¹) * (Nz.map (Int.castRingHom ℝ) * (diagonal (fun j => √(dz j)) * diagonal fun j => √(dz j)) * (Nz.map (Int.castRingHom ℝ))ᵀ) * diagonal fun i => (√(kz i))⁻¹ := by
      simp only [Aq, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [this, diagonal_mul_diagonal, funext h3, h1, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    have := Real.mul_self_sqrt (h2 i).le
    have := (Real.sqrt_pos.2 (h2 i)).ne'
    field_simp
    exact (Real.sq_sqrt (h2 i).le).symm
  exact Unitary.mem_iff.2 ⟨mul_eq_one_comm.1 h, h⟩

theorem Aq_mem : InA4 2 2 2 2 M4.P M4.P M4.P Aq := by
  have hP : M4.P = Pz.map (Int.castRingHom ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M4.P, Pz]
  have hb v : BlockDiagonal 2 ((bz v).map (Int.castRingHom ℝ)) := fun i j h => by simp [bz, h]
  refine ⟨M₁.map (Int.castRingHom ℝ) * diagonal fun j => √(dz j), M₂.map (Int.castRingHom ℝ), M₃.map (Int.castRingHom ℝ), diagonal (fun i => (√(kz i))⁻¹) * M₄.map (Int.castRingHom ℝ),
    fun i j h => ?_, hb _, hb _, fun i j h => ?_, ?_⟩
  · exact (mul_diagonal ..).trans (mul_eq_zero_of_left (hb _ i j h) _)
  · exact (diagonal_mul ..).trans (mul_eq_zero_of_right _ (hb _ i j h))
  · simp only [Aq, Nz, product4, hP, Matrix.map_mul, Matrix.mul_assoc]

theorem Aq_det : ∀ p ∈ [(0, 0, 27), (0, 2, 18), (1, 0, 27), (1, 1, 18), (2, 1, 27), (2, 2, (27 : ℤ))],
    ‖(blk (k := 3) (b := 2) (Aq.map Complex.ofReal : CMat 6) p.1 p.2.1).det‖ ^ 2 = p.2.2 / 128 := by
  intro p hp
  have h := Nz_det p hp
  dsimp only at h
  have h := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h
  have k i : (0 : ℝ) < kz i := by exact_mod_cast dk_pos.2 i
  have k' i : (0 : ℝ) < √(kz i) := Real.sqrt_pos.2 (k i)
  have hk i : √(kz i : ℝ) ^ 2 = kz i := Real.sq_sqrt (k i).le
  have hd i : √(dz i : ℝ) ^ 2 = dz i := Real.sq_sqrt (by exact_mod_cast (dk_pos.1 i).le)
  rw [det_fin_two]
  simp only [blk, of_apply, map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, Aq, mul_diagonal, diagonal_mul]
  simp only [eq_intCast]
  have := (k' (finProdFinEquiv (p.1, (0 : Fin 2)))).ne'
  have := (k' (finProdFinEquiv (p.1, (1 : Fin 2)))).ne'
  have a {r r' a b c d s s' : ℝ} (h : r ≠ 0) (h' : r' ≠ 0) : (r⁻¹ * a * s * (r'⁻¹ * b * s') - r⁻¹ * c * s' * (r'⁻¹ * d * s)) ^ 2 = (a * b - c * d) ^ 2 * (s ^ 2 * s' ^ 2) / (r ^ 2 * r' ^ 2) := by
    field_simp
  rw [a (k' _).ne' (k' _).ne', hd, hd, hk, hk, div_eq_div_iff (mul_pos (k _) (k _)).ne' (by norm_num)]
  exact h

theorem dets {P B₂ B₃ : CMat 6} (hP : P = fun i j => (M4.P i j : ℂ)) (s₂ : Sp (·.1 / 2) B₂) (s₃ : Sp (·.1 / 2) B₃) :
    let D i j := (blk (k := 3) (b := 2) (P * B₃ * P * B₂ * P) i j).det
    D 0 0 = -(B₃ 0 1 * B₂ 2 3 * (B₃ 2 3 * B₂ 1 0)) ∧ D 0 2 = B₃ 0 1 * B₂ 2 2 * (B₃ 2 2 * B₂ 4 5) ∧ D 1 0 = -(B₃ 4 4 * B₂ 3 3 * (B₃ 1 0 * B₂ 0 0)) ∧
      D 1 1 = -(B₃ 4 5 * B₂ 5 4 * (B₃ 1 0 * B₂ 0 1)) ∧ D 2 1 = B₃ 3 3 * B₂ 1 1 * (B₃ 5 5 * B₂ 5 4) ∧ D 2 2 = -(B₃ 3 2 * B₂ 4 5 * (B₃ 5 4 * B₂ 3 2)) := by
  intro D
  have h x y := congr($(core hP s₂ s₃) x y)
  have d i j : D i j = _ := det_fin_two _
  refine ⟨(d 0 0).trans ?_, (d 0 2).trans ?_, (d 1 0).trans ?_, (d 1 1).trans ?_, (d 2 1).trans ?_, (d 2 2).trans ?_⟩ <;>
    simp [blk, finProdFinEquiv, h]

theorem Aq_not {P : CMat 6} (hP : P = fun i j => (M4.P i j : ℂ)) : ¬CInA4Unitary 2 2 2 2 P P P (Aq.map Complex.ofReal) := by
  rintro ⟨B₁, B₂, B₃, B₄, s₁, s₂, s₃, s₄, u₁, u₂, u₃, u₄, h⟩
  have h : Aq.map Complex.ofReal = B₄ * (P * B₃ * P * B₂ * P) * B₁ := by
    rw [h, UnitaryGeometry.product4]; simp only [Matrix.mul_assoc]
  have e p (hp : p ∈ [(0, 0, 27), (0, 2, 18), (1, 0, 27), (1, 1, 18), (2, 1, 27), (2, 2, (27 : ℤ))]) : ‖(blk (k := 3) (b := 2) (P * B₃ * P * B₂ * P) p.1 p.2.1).det‖ ^ 2 = p.2.2 / 128 := by
    rw [← det_outer s₄ s₁ u₄ u₁, ← h]
    exact Aq_det p hp
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dets hP s₂ s₃
  obtain ⟨X, Y, Z, hX, hY, hZ, ⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3, y4⟩, z1, z2, z3, z4⟩ := sizes s₃ u₃
  obtain ⟨U, V, W, hU, hV, hW, ⟨p1, p2, p3, p4⟩, ⟨q1, q2, q3, q4⟩, r1, r2, r3, r4⟩ := sizes s₂ u₂
  have e1 := e (0, 0, 27) (by simp)
  have e2 := e (0, 2, 18) (by simp)
  have e3 := e (1, 0, 27) (by simp)
  have e4 := e (1, 1, 18) (by simp)
  have e5 := e (2, 1, 27) (by simp)
  have e6 := e (2, 2, 27) (by simp)
  dsimp only at e1 e2 e3 e4 e5 e6 d1 d2 d3 d4 d5 d6
  rw [d1] at e1; rw [d2] at e2; rw [d3] at e3; rw [d4] at e4; rw [d5] at e5; rw [d6] at e6
  simp only [norm_neg, norm_mul, mul_pow, x1, x2, x3, x4, y1, y2, y3, y4, z1, z2, z3, z4, p1, p2, p3, p4, q1, q2, q3, q4, r1, r2, r3, r4] at e1 e2 e3 e4 e5 e6
  push_cast at e1 e2 e3 e4 e5 e6
  exact no_table hX hY hV hW (Z := Z) (U := U) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem map4 (P A B C D : Mat 6) : (GS.product4 A P B P C P D).map Complex.ofReal = UnitaryGeometry.product4 (A.map Complex.ofReal) (P.map Complex.ofReal) (B.map Complex.ofReal) (P.map Complex.ofReal) (C.map Complex.ofReal) (P.map Complex.ofReal) (D.map Complex.ofReal) := by
  have h (A : Mat 6) : A.map Complex.ofReal = Complex.ofRealHom.mapMatrix A := rfl
  simp only [GS.product4, UnitaryGeometry.product4, h, map_mul]

theorem supp_map {B : Mat 6} (h : BlockDiagonal 2 B) : CBlockDiagonal 2 (B.map Complex.ofReal) := fun i j hij => by simp [h i j hij]

theorem four1 : ∃ A : Mat 6, InA4 2 2 2 2 M4.P M4.P M4.P A ∧ Orthogonal A ∧ ¬InA4Orth 2 2 2 2 M4.P M4.P M4.P A :=
  ⟨Aq, Aq_mem, Aq_orth, fun ⟨_, _, _, _, s₁, s₂, s₃, s₄, u₁, u₂, u₃, u₄, h⟩ =>
    Aq_not rfl ⟨_, _, _, _, supp_map s₁, supp_map s₂, supp_map s₃, supp_map s₄, unit_map.2 u₁, unit_map.2 u₂, unit_map.2 u₃, unit_map.2 u₄, h ▸ map4 ..⟩⟩

theorem four2 :     ∃ A : CMat 6, let P : CMat 6 := fun i j => (GS.M4.P i j : ℂ)
      CInA4 2 2 2 2 P P P A ∧ Unitary A ∧ ¬CInA4Unitary 2 2 2 2 P P P A :=
  let ⟨_, _, _, _, s₁, s₂, s₃, s₄, h⟩ := Aq_mem
  ⟨_, ⟨_, _, _, _, supp_map s₁, supp_map s₂, supp_map s₃, supp_map s₄, h ▸ map4 ..⟩, unit_map.2 Aq_orth, Aq_not rfl⟩
end GS
