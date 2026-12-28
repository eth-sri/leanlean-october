import GS.Refl
open Matrix NormedSpace Filter Topology
namespace GS
noncomputable section
variable {p : ℕ}
local notation "𝔸" => Matrix (Fin (p+3) × Fin 2) (Fin (p+3) × Fin 2) ℂ
local notation "𝔾" => Fin (p+2)
local notation "𝔽" => Fin (p+3)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- fixes the first block and the first component; cycles the other indices in the second component -/
def cy : Equiv.Perm (𝔽 × Fin 2) :=
  (Equiv.prodComm ..).trans ((Equiv.prodShear (Equiv.refl _) fun t => if t = 0 then 1 else (finSuccEquiv _).trans ((Equiv.optionCongr (finRotate (p+2))).trans (finSuccEquiv _).symm)).trans (Equiv.prodComm ..))

theorem cy1 (r) : cy (p := p) (0, r) = (0, r) := by fin_cases r <;> simp [cy]
theorem cy2 (i : 𝔾) : cy (i.succ, 0) = (i.succ, 0) ∧ cy (i.succ, 1) = ((i + 1).succ, 1) := by simp [cy]

def xP : 𝔸 := of fun a b => if a = cy b then 1 else 0

theorem xP_mul (M : 𝔸) (a b) : (star xP * M : 𝔸) a b = M (cy a) b ∧ (xP * M : 𝔸) (cy a) b = M a b ∧ (M * xP : 𝔸) a b = M a (cy b) := by
  simp [xP, mul_apply]

theorem xP_unit : xP (p := p) ∈ unitary _ := by
  have : star (xP (p := p)) * xP = 1 := by
    ext a b
    rw [(xP_mul ..).1]
    simp [xP, one_apply]
  exact Unitary.mem_iff.2 ⟨this, mul_eq_one_comm.1 this⟩

theorem xP_sp : Sp Prod.snd (xP (p := p)) := fun a ⟨j, s⟩ h => ite_eq_right (by
  rintro rfl
  refine h ?_
  refine Fin.cases ?_ (fun j => ?_) j <;> fin_cases s <;> simp [cy1, cy2])

section
variable {m a b : Matrix (Fin 2) (Fin 2) ℂ}

theorem fr1 (h : m * b = a * m) (ha : Rf a) (hb : Rf b) (h01 : m 0 1 = 0) (h10 : m 1 0 = 0) (hn : ‖m 0 0‖ ≠ ‖m 1 1‖) : a 0 1 = 0 ∧ b 0 1 = 0 := by
  have e1 := congr($h 0 1)
  have e2 := congr(star ($h 1 0))
  simp [mul_apply, h01, h10, ha.2.1, hb.2.1] at e1 e2
  have h3 : ((‖m 0 0‖ : ℂ) ^ 2 - ‖m 1 1‖ ^ 2) * b 0 1 = 0 := by
    rw [← Complex.conj_mul', ← Complex.conj_mul']
    linear_combination (starRingEnd ℂ) (m 0 0) * e1 - m 1 1 * e2
  have h4 := (mul_eq_zero.1 h3).resolve_left fun h => hn (by rw [sub_eq_zero] at h; norm_cast at h; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h)
  simp [h4] at e1 e2
  refine ⟨by_contra fun h => hn ?_, h4⟩
  simp_all

theorem fr3 (h : m * b = a * m) (hb : Rf b) (hb' : b 0 1 = 0) (hz : ∀ r, m r 0 + m r 1 = 0) : m = 0 := by
  have n : b 0 0 * b 0 0 = 1 := by simpa [hb'] using hb.2.2.2
  have key r : m r 0 = 0 := by
    have e0 := congr($h r 0)
    have e1 := congr($h r 1)
    simp [mul_apply, hb.1, hb.2.1, hb'] at e0 e1
    linear_combination -m r 0 * n + b 0 0 / 2 * (e0 + e1 + b 0 0 * hz r) + b 0 0 / 2 * (a r 0 * hz 0 + a r 1 * hz 1)
  ext r s
  fin_cases s
  · exact key r
  · simpa [key r] using hz r
end

def ρP : 𝔸 →ₗ[ℝ] (𝔾 → Fin 2 → ℂ) × (𝔾 → ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) × (Fin 2 → 𝔾 → 𝔾 → ℂ) :=
  let e a b : 𝔸 →ₗ[ℝ] ℂ := entryLinearMap ℝ ℂ (cy a) b
  let h a b := e a b - Complex.conjAe.toLinearMap ∘ₗ e b a
  (LinearMap.pi fun j => LinearMap.pi fun r => e (0, r) (j.succ, 0) + e (0, r) (j.succ, 1)).prod
    ((LinearMap.pi fun i => (e (i.succ, 0) (i.succ, 1)).prod (entryLinearMap ℝ ℂ (i.succ, 1) (i.succ, 0))).prod
      ((LinearMap.pi fun r => LinearMap.pi fun s => h (0, r) (0, s)).prod
        (LinearMap.pi fun t => LinearMap.pi fun i => LinearMap.pi fun j => h (i.succ, t) (j.succ, t))))

/-- elementary rotations -/
theorem el {κ : Type*} [Fintype κ] [DecidableEq κ] {a b : κ} (hab : a ≠ b) : ∃ E : ℝ → Matrix κ κ ℂ, Continuous E ∧ E 0 = 1 ∧ (∀ t, E t ∈ unitary _ ∧ ∀ i j, i ≠ j → ¬(i = a ∧ j = b) → ¬(i = b ∧ j = a) → E t i j = 0) ∧ ∀ᶠ t in 𝓝[≠] 0, E t b a ≠ 0 ∧ ∀ i, E t i i ≠ 0 := by
  let X : Matrix κ κ ℂ := single b a 1 - single a b 1
  have hX : star X = -X := by simp [X, star_eq_conjTranspose]
  have hs : Sp (fun x => if x = a ∨ x = b then none else some x) X := fun i j h => by
    simp only [X, Matrix.sub_apply, single_apply]
    grind
  have hc : Continuous fun t : ℝ => exp (t • X) := exp_facts.1.comp (by fun_prop)
  refine ⟨fun t => exp (t • X), hc, by simp, fun t => ⟨exp_unit (by simp [hX]), fun i j h1 h2 h3 => ?_⟩, ?_⟩
  · refine Sp.exp (f := fun x => if x = a ∨ x = b then none else some x) (fun i j h => by simp [hs i j h]) i j (by grind)
  · have e : HasFDerivAt exp (.id ℝ (Matrix κ κ ℂ)) ((0:ℝ) • X) := by rw [zero_smul]; exact exp_facts.2
    have := hasDerivAt_pi.1 (hasDerivAt_pi.1 (e.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id (0:ℝ)).smul_const X)) b) a
    refine (?_ : ∀ᶠ t in 𝓝[≠] (0:ℝ), exp (t • X) b a ≠ 0).and (nhdsWithin_le_nhds (eventually_all.2 fun i => ContinuousAt.eventually_ne ((hc.matrix_elem i i).continuousAt) (by simp)))
    simpa using this.eventually_ne (c := 0) (by change ((1:ℝ) • X) b a ≠ 0; simp [X, hab, hab.symm])


theorem h1P : ∀ᶠ M in 𝓝[Fam ℂ 𝔽 (Fin 2)] xP, ρP M = ρP xP → M = xP := by
  have e1 : ∀ᶠ M in 𝓝 (xP (p := p)), ∀ i : 𝔾, M (i.succ, 0) (i.succ, 0) ≠ 0 ∧ M ((i + 1).succ, 1) (i.succ, 1) ≠ 0 ∧ ‖M (i.succ, 0) (i.succ, 0)‖ ≠ ‖M (i.succ, 1) (i.succ, 1)‖ := by
    refine eventually_all.2 fun i => .and ?_ (.and ?_ ?_) <;> exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds (by simp [xP, cy2])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds (unit_near xP_unit)] with M hM e1 e2 h
  obtain ⟨uM, a, b, ha, hb, hab⟩ := fam_refl hM
  have z (j : 𝔾) r : M (0, r) (j.succ, 0) + M (0, r) (j.succ, 1) = 0 := by simpa [ρP, cy1, xP, cy2, (Fin.succ_ne_zero _).symm] using congr((($h).1) j r)
  have f (i : 𝔾) : M (i.succ, 0) (i.succ, 1) = 0 ∧ M (i.succ, 1) (i.succ, 0) = 0 := by simpa [ρP, xP, cy2] using congr((($h).2.1) i)
  have A i := fr1 (hab (Fin.succ i) i.succ) (ha _) (hb _) (f i).1 (f i).2 (e1 i).2.2
  have E (i j : 𝔾) r s := congr($(hab i.succ j.succ) r s)
  simp [mul_apply, (ha _).1, (ha _).2.1, (hb _).1, (hb _).2.1, A, Fin.forall_fin_two] at E
  have g1 (i : 𝔾) : b i.succ 0 0 = a i.succ 0 0 := mul_left_cancel₀ (e1 i).1 ((E i i).1.1.trans (mul_comm ..))
  have g2 (i : 𝔾) : a (i + 1).succ 0 0 = a i.succ 0 0 := (mul_left_cancel₀ (e1 i).2.1 ((E (i + 1) i).2.2.trans (mul_comm ..))).symm.trans (g1 i)
  have g3 (i : 𝔾) : a i.succ 0 0 = a 1 0 0 := i.induction rfl fun i h => (Fin.coeSucc_eq_succ (a := i) ▸ g2 i.castSucc).trans h
  have n : a 1 0 0 * a 1 0 0 = 1 := by simpa [show a 1 0 1 = 0 from (A 0).1] using (ha 1).2.2.2
  simp only [g1, g3] at E
  have B (i j : 𝔾) : M (i.succ, 0) (j.succ, 1) = 0 ∧ M (i.succ, 1) (j.succ, 0) = 0 :=
    ⟨by linear_combination -M (i.succ, 0) (j.succ, 1) * n - a 1 0 0 / 2 * (E i j).1.2, by linear_combination -M (i.succ, 1) (j.succ, 0) * n + a 1 0 0 / 2 * (E i j).2.1⟩
  have C j r s : M (0, r) (Fin.succ j, s) = 0 := congr($(fr3 (hab 0 (Fin.succ j)) (hb _) (A j).2 (z j)) r s)
  have D (i : 𝔾) r s : M (i.succ, r) (0, s) = 0 := unit_tri uM (a := fun x => if x.1 = 0 then 1 else 0) (fun ⟨i, r⟩ ⟨j, s⟩ h => by
    by_cases hi : i = 0
    · subst hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun e : j = 0 => by simp [e] at h)
      exact C j r s
    · exact absurd h (by dsimp only; rw [ite_eq_right hi]; split_ifs <;> simp)) _ _ (by simp)
  have g (x y) (hxy : x.1 = 0 ∧ y.1 = 0 ∨ x.2 = y.2 ∧ x.1 ≠ 0 ∧ y.1 ≠ 0) : M (cy x) y = (starRingEnd ℂ) (M (cy y) x) := by
    obtain ⟨i, r⟩ := x
    obtain ⟨j, s⟩ := y
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, hi, hj⟩
    · exact sub_eq_zero.1 (congr((($h).2.2.1) r s).trans (by simp [ρP, xP, eq_comm]))
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact sub_eq_zero.1 (congr((($h).2.2.2) r i j).trans (by simp [ρP, xP, eq_comm]))
  refine e2 uM ?_
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [star_apply, (xP_mul ..).1, (xP_mul ..).1]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact (g _ _ (by simp)).symm
  · fin_cases s <;> simp [cy1, cy2, C, D]
  · fin_cases r <;> simp [cy1, cy2, C, D]
  · by_cases hr : r = s
    · exact (g _ _ (by simp [hr])).symm
    · fin_cases r <;> fin_cases s <;> simp [cy2, B] at hr ⊢

theorem ent {u v w : 𝔸} (su : Sp Prod.fst u) (sv : Sp Prod.snd v) (sw : Sp Prod.fst w) (i r j s) : (u * v * w) (i, r) (j, s) = ∑ t, u (i, r) (i, t) * v (i, t) (j, t) * w (j, t) (j, s) := by
  have := congr($((bl_mul (A := u * v) i j).2 sw) r s)
  rw [(bl_mul i j).1 su, mul_apply] at this
  refine this.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [mul_apply, Finset.sum_eq_single t (fun t' _ h => by simp [sv (i, t') (j, t) h]) (by simp)]
  rfl

/-- labelling splitting the first block -/
def f0 (x : 𝔽 × Fin 2) : 𝔽 × Fin 2 := (x.1, if x.1 = 0 then x.2 else 0)

theorem cplx_sing' : ¬EuclideanAtSubset (Fam ℂ 𝔽 (Fin 2)) (xP (p := p)) := by
  intro hE
  let a : (𝔸 × 𝔸 × 𝔸) × (Fin 0 → ℝ) →ₗ[ℝ] 𝔸 := sk' f0 ∘ₗ .fst .. ∘ₗ .fst ..
  let b : (𝔸 × 𝔸 × 𝔸) × (Fin 0 → ℝ) →ₗ[ℝ] 𝔸 := sk' Prod.snd ∘ₗ .fst .. ∘ₗ .snd .. ∘ₗ .fst ..
  let c : (𝔸 × 𝔸 × 𝔸) × (Fin 0 → ℝ) →ₗ[ℝ] 𝔸 := sk' Prod.fst ∘ₗ .snd .. ∘ₗ .snd .. ∘ₗ .fst ..
  have cE (f : (𝔸 × 𝔸 × 𝔸) × (Fin 0 → ℝ) →ₗ[ℝ] 𝔸) : Continuous fun w => exp (f w) := exp_facts.1.comp f.continuous_of_finiteDimensional
  have s0 w : Sp Prod.fst (exp (a w)) := fun i j h => (sk'_mem f0 w.1.1).1.exp i j fun e => h congr(($e).1)
  have K := key (F := fun w => exp (a w) * xP * exp (b w) * exp (c w)) (dF xP a b c (.mulRight ℝ xP ∘ₗ a + .mulLeft ℝ xP ∘ₗ b + .mulLeft ℝ xP ∘ₗ c) fun w => rfl)
    ((((cE a).matrix_mul continuous_const).matrix_mul (cE b)).matrix_mul (cE c)) (by simp) (σ := id) continuous_id rfl (S := Fam ℂ 𝔽 (Fin 2))
    (fun w ν => ⟨_, _, _, (sk'_mem Prod.fst w.2.2).1.exp, xP_sp.mul (sk'_mem Prod.snd w.2.1).1.exp, s0 (w, ν), exp_unit (sk'_mem ..).2, mul_mem xP_unit (exp_unit (sk'_mem ..).2), exp_unit (sk'_mem ..).2, by simp only [mul_assoc]; rfl⟩)
    ρP (fun M => ?_) (fun ν => ?_) (P := fun _ => 0) continuous_const (.of_forall fun ν _ _ _ => Subsingleton.elim ..) (h1P.mono fun M h h' _ => h h') hE (U := {w | exp (c w) (1, 1) (1, 1) ≠ 0})
      (ContinuousAt.eventually_ne ((cE c).matrix_elem _ _).continuousAt (by simp))
  · obtain ⟨R, cR, R0, hR, eR⟩ := el (κ := 𝔽 × Fin 2) (a := (0, 0)) (b := (0, 1)) (by simp)
    obtain ⟨N, cN, N0, hN, eN⟩ := el (κ := 𝔽 × Fin 2) (a := (1, 0)) (b := (0, 0)) (by simp)
    have sR t : Sp Prod.fst (R t) := fun i j h => (hR t).2 i j (fun e => h congr(($e).1)) (by rintro ⟨rfl, rfl⟩; exact h rfl) (by rintro ⟨rfl, rfl⟩; exact h rfl)
    have sN t : Sp Prod.snd (N t) := fun i j h => (hN t).2 i j (fun e => h congr(($e).2)) (by rintro ⟨rfl, rfl⟩; exact h rfl) (by rintro ⟨rfl, rfl⟩; exact h rfl)
    have sR' t : Sp Prod.fst (star (R t)) := fun i j h => by simp [sR t j i h.symm]
    have hγ : Tendsto (fun t => R t * (xP * N t) * star (R t)) (𝓝[≠] 0) (𝓝[Fam ℂ 𝔽 (Fin 2)] xP) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp [R0, N0])).mono_left nhdsWithin_le_nhds, .of_forall fun t =>
        ⟨_, _, _, sR' t, xP_sp.mul (sN t), sR t, Unitary.star_mem (hR t).1, mul_mem xP_unit (hN t).1, (hR t).1, rfl⟩⟩
    obtain ⟨t, ⟨⟨w, ν, h0, h, -⟩, h1⟩, h2⟩ := (((hγ.eventually K).and eR).and eN).exists
    have e s : _ = _ := (ent (s0 (w, ν)) (xP_sp.mul (sk'_mem Prod.snd w.2.1).1.exp) (sk'_mem Prod.fst w.2.2).1.exp 0 1 1 s).symm.trans (.trans (by rw [← mul_assoc]; exact congr($h (0, 1) (1, s))) (ent (sR t) (xP_sp.mul (sN t)) (sR' t) 0 1 1 s))
    have x0 (N : 𝔸) r b : (xP (p := p) * N) (0, r) b = N (0, r) b := by
      simpa only [cy1] using (xP_mul N (0, r) b).2.1
    have z : exp (a (w, ν)) (0, 1) (0, 0) = 0 := (sk'_mem f0 w.1).1.exp _ _ (by simp [f0])
    have n := (hN t).2 (0, 1) (1, 1) (by simp) (by simp) (by simp)
    have r := (hR t).2 (1, 1) (1, 0) (by simp) (by simp) (by simp)
    have e0 := e 0
    have e1 := e 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two, z] at e0 e1
    simp [x0, n, r] at e0 e1
    rcases e1.resolve_right h0 with h3 | h3 <;> simp [h3, h1, h2] at e0
  · let Y₁ : 𝔸 := of fun a b => if a.2 = 1 ∧ b.2 = 0 then M a b else 0
    let Y₂ : 𝔸 := of fun a b => if a.1 = 0 then (if b.1 = 0 then 0 else M (0, a.2) (b.1, 0) + M (0, a.2) (b.1, 1)) else if b.1 = 0 then 0 else 1 / 2 * M (cy a) b
    let Y₃ : 𝔸 := of fun a b => if a.1 = 0 then 1 / 2 * M a b else if a.2 = 0 ∧ b.2 = 1 then M a b else 0
    refine ⟨(Y₁, Y₂, Y₃), ?_⟩
    change ρP (sk' f0 Y₁ * xP + xP * sk' Prod.snd Y₂ + xP * sk' Prod.fst Y₃) = _
    have hT a b : (sk' f0 Y₁ * xP + xP * sk' Prod.snd Y₂ + xP * sk' Prod.fst Y₃ : 𝔸) (cy a) b = sk' f0 Y₁ (cy a) (cy b) + sk' Prod.snd Y₂ a b + sk' Prod.fst Y₃ a b := by
      rw [Matrix.add_apply, Matrix.add_apply, (xP_mul ..).2.2, (xP_mul ..).2.1, (xP_mul ..).2.1]
    generalize (sk' f0 Y₁ * xP + xP * sk' Prod.snd Y₂ + xP * sk' Prod.fst Y₃ : 𝔸) = T at hT ⊢
    have t0 r b := hT (0, r) b
    have t1 i b := hT (Fin.succ i, 0) b
    have t2 i b := hT (Fin.succ i, 1) b
    simp only [cy1, cy2] at t0 t1 t2
    refine Prod.ext (funext₂ fun j t => ?_) (Prod.ext (funext fun i => Prod.ext ?_ ?_) (Prod.ext (funext₂ fun t s => ?_) (funext fun t => funext₂ fun i j => ?_)))
    · fin_cases t <;> simp [ρP, t0, cy1, cy2, sk', f0, Y₁, Y₂, Y₃, (Fin.succ_ne_zero _).symm]
    · simp [ρP, t1, cy2, sk', f0, Y₁, Y₂, Y₃]
    · simpa [ρP, cy2, sk', f0, Y₁, Y₂, Y₃] using t2 (i - 1) (i.succ, 0)
    · fin_cases t <;> fin_cases s <;> simp [ρP, t0, cy1, sk', f0, Y₁, Y₂, Y₃, map_ofNat] <;> ring
    · fin_cases t <;> simp [ρP, t1, t2, cy1, cy2, sk', f0, Y₁, Y₂, Y₃, map_ofNat] <;> ring
  · change ρP (exp (sk' _ 0) * _ * exp (sk' _ 0) * exp (sk' _ 0)) = _
    simp
end
end GS
