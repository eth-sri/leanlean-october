module

public import OAI.Combinatorics.EuclideanRamsey.Sufficiency

@[expose] public section

namespace OAI.EuclideanRamsey.Radian

noncomputable section
open scoped TensorProduct RealInnerProductSpace BigOperators
open Polynomial Finset Matrix LinearMap Submodule

def radianConfig (θ : ℝ) (k : Fin 9) : Space 2 :=
  WithLp.toLp 2 ![Real.cos ((k : ℕ) * θ), Real.sin ((k : ℕ) * θ)]

def rot {R : Type*} [CommRing R] (z : R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => let p := rot z n; ((1 - z ^ 2) * p.1 - 2 * z * p.2, 2 * z * p.1 + (1 - z ^ 2) * p.2)

def qv {R : Type*} [CommRing R] (z : R) (n : ℕ) : Fin 3 → R :=
  ![(1 + z ^ 2) ^ n, (rot z n).1, (rot z n).2]

def Ecl {R : Type*} [CommRing R] (z w : R) : Matrix (Fin 9) (Fin 9) R := fun k j =>
  let p := (finProdFinEquiv (m := 3) (n := 3)).symm j
  qv z k p.1 * qv w k p.2

lemma map_rot {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (z : R) (n : ℕ) :
    f (rot z n).1 = (rot (f z) n).1 ∧ f (rot z n).2 = (rot (f z) n).2 := by
  induction n with
  | zero => simp [rot]
  | succ _ ih => simp [rot, ih, map_ofNat]

lemma map_qv {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (z : R) (n : ℕ) (a : Fin 3) :
    f (qv z n a) = qv (f z) n a := by
  fin_cases a <;> simp [qv, map_rot]

lemma map_Ecl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z w : R) :
    f.mapMatrix (Ecl z w) = Ecl (f z) (f w) := by ext k j; simp [Ecl, map_qv]

def gj (M : List (List (ZMod 11))) : ℕ → List (List (ZMod 11))
  | 0 => M
  | n + 1 =>
    let M := gj M n
    let q := M.getD n []
    let p := q.map ((q.getD n 0)⁻¹ * ·)
    M.mapIdx fun r row => if r = n then p else row.zipWith (fun a b => a - row.getD n 0 * b) p

def EclInv : Matrix (Fin 9) (Fin 9) (ZMod 11) :=
  let G := gj (List.ofFn fun i : Fin 9 => List.ofFn (Ecl (1 : ZMod 11) 2 i) ++ List.ofFn ((1 : Matrix (Fin 9) (Fin 9) (ZMod 11)) i)) 9
  fun r c => (G.getD r.1 []).getD (c.1 + 9) 0

lemma hEclInv : EclInv * Ecl (1 : ZMod 11) 2 = 1 := by decide +kernel

lemma half_angle {θ : ℝ} (hc : Real.cos (θ / 2) ≠ 0) :
    (1 + Real.tan (θ / 2) ^ 2) * Real.cos θ = 1 - Real.tan (θ / 2) ^ 2 ∧
      (1 + Real.tan (θ / 2) ^ 2) * Real.sin θ = 2 * Real.tan (θ / 2) := by
  set x := θ / 2
  rw [show θ = 2 * x by ring, Real.cos_two_mul', Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  constructor <;> field_simp
  · linear_combination (Real.cos x ^ 2 - Real.sin x ^ 2) * Real.sin_sq_add_cos_sq x
  · linear_combination Real.sin x * Real.sin_sq_add_cos_sq x

lemma trig_rot {θ : ℝ} (hc : Real.cos (θ / 2) ≠ 0) (n : ℕ) :
    (1 + Real.tan (θ / 2) ^ 2) ^ n * Real.cos (n * θ) = (rot (Real.tan (θ / 2)) n).1 ∧
      (1 + Real.tan (θ / 2) ^ 2) ^ n * Real.sin (n * θ) = (rot (Real.tan (θ / 2)) n).2 := by
  let t := Real.tan (θ / 2)
  obtain ⟨h1, h2⟩ := half_angle hc
  induction n with
  | zero => simp [rot]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add]
    let c := (1 + t ^ 2) * Real.cos θ; let s := (1 + t ^ 2) * Real.sin θ
    simp only [rot]; constructor
    · linear_combination c * ih.1 + (rot t n).1 * h1 - s * ih.2 - (rot t n).2 * h2
    · linear_combination c * ih.2 + (rot t n).2 * h1 + s * ih.1 + (rot t n).1 * h2

lemma smul_tensor_inj (t : ℝ) (ht : Transcendental ℚ t)
    (d : ℚ[X] ⊗[ℚ] ℚ[X]) (x : ℝ ⊗[ℚ] ℝ) (hd : d ≠ 0)
    (hdx : Algebra.TensorProduct.map (aeval t) (aeval t) d * x = 0) : x = 0 := by
  let f : ℚ[X] →ₐ[ℚ] ℝ := aeval t
  have hf : Function.Injective f := fun q r h => sub_eq_zero.mp <| by_contra fun h0 =>
    ht ⟨q - r, h0, by simpa [f] using sub_eq_zero.mpr h⟩
  let _ : Algebra ℚ[X] ℝ := f.toAlgebra
  have _ : IsScalarTower ℚ ℚ[X] ℝ := IsScalarTower.of_algebraMap_eq fun q => by simp [f, RingHom.algebraMap_toAlgebra]
  have _ : Module.Flat ℚ[X] ℝ := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr <|
    Submodule.isTorsionFree_iff_torsion_eq_bot.mp ⟨fun _ ha _ _ hxy =>
      mul_left_cancel₀ ((map_ne_zero_iff f hf).mpr ha.ne_zero) hxy⟩
  have _ : IsDomain (ℚ[X] ⊗[ℚ] ℚ[X]) := (polyEquivTensor ℚ ℚ[X]).symm.toRingEquiv.isDomain_iff.mpr inferInstance
  let ι := IsScalarTower.toAlgHom ℚ ℚ[X] ℝ
  have hstep {B : Type} [CommRing B] [Algebra ℚ B] (p : ℚ[X] ⊗[ℚ] B) (hp : Function.Injective (p * ·)) :
      Function.Injective (Algebra.TensorProduct.map ι (AlgHom.id ℚ B) p * ·) := by
    let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℚ[X] ℚ[X] ℝ B
    have hact q y : Algebra.TensorProduct.map ι (AlgHom.id ℚ B) q * y = e ((LinearMap.mul ℚ[X] _ q).lTensor ℝ (e.symm y)) := by
      induction y using TensorProduct.inductionOn with
      | add _ _ hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]
      | tmul c b =>
        induction q using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
        | tmul => simp [e, ι, Algebra.smul_def, mul_comm]
    exact (funext (hact p)).symm ▸ e.injective.comp
      ((Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.mul ℚ[X] _ p) hp).comp e.symm.injective)
  have h1 := hstep d fun _ _ h => mul_left_cancel₀ hd h
  let sw₁ := Algebra.TensorProduct.comm ℚ ℝ ℚ[X]
  let p₁ := sw₁ (Algebra.TensorProduct.map ι (AlgHom.id ℚ ℚ[X]) d)
  have h2 := hstep p₁ fun _ _ h => sw₁.symm.injective (h1 (sw₁.injective (by simpa [p₁, map_mul] using h)))
  let sw₂ := Algebra.TensorProduct.comm ℚ ℝ ℝ
  have hsw q : sw₂ (Algebra.TensorProduct.map ι (AlgHom.id ℚ ℝ) (sw₁ (Algebra.TensorProduct.map ι (AlgHom.id ℚ ℚ[X]) q))) =
      Algebra.TensorProduct.map f f q := by
    induction q using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | tmul => simp [sw₁, sw₂, ι, f, RingHom.algebraMap_toAlgebra]
  apply sw₂.symm.injective; rw [map_zero]; apply h2; dsimp only; rw [mul_zero]; apply sw₂.injective; simpa [p₁, hsw d] using hdx

theorem radian_configuration (θ : ℝ) (ht : Transcendental ℚ (Real.tan (θ / 2))) :
    Function.Injective (radianConfig θ) ∧ (∀ k, dist (radianConfig θ k) 0 = 1) ∧
      ¬ Ramsey (radianConfig θ) := by
  let t := Real.tan (θ / 2)
  have hch : Real.cos (θ / 2) ≠ 0 := fun h => ht (by simp [Real.tan_eq_sin_div_cos, h, isAlgebraic_zero])
  have hinj : Function.Injective (radianConfig θ) := by
    have hne (d : Fin 9) : 0 < d.1 → (rot (2 : ℚ) d.1).2 ≠ 0 := by fin_cases d <;> norm_num [rot]
    intro i j hij; by_contra h
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm h) (by omega)
    let d : Fin 9 := ⟨j.1 - i.1, by omega⟩
    have hsin : Real.sin ((d : ℕ) * θ) = 0 := by
      have h0 := congrArg (· 0) hij; have h1 := congrArg (· 1) hij; simp [radianConfig] at h0 h1
      rw [show ((d : ℕ) : ℝ) * θ = (j : ℕ) * θ - (i : ℕ) * θ by simp [d, Nat.cast_sub hlt.le, sub_mul],
        Real.sin_sub, h0, h1]; ring
    have hrot := (trig_rot hch d.1).2; rw [hsin, mul_zero] at hrot
    exact ht ⟨(rot (X : ℚ[X]) d.1).2, fun hp => hne d (by simp [d]; omega) <| by
      simpa [hp] using (map_rot (aeval (2 : ℚ)) (X : ℚ[X]) d.1).2.symm,
      by simpa [hrot] using (map_rot (aeval t) (X : ℚ[X]) d.1).2⟩
  refine ⟨hinj, fun k => by rw [EuclideanSpace.dist_eq]; simp [radianConfig, Fin.sum_univ_two, sq_abs], fun hR => ?_⟩
  classical
  let a := radianConfig θ
  let aug i : Fin 3 → ℝ := ![1, a i 0, a i 1]
  let M : Matrix (Fin 3) (Fin 3) (ℝ ⊗[ℚ] ℝ) →ₗ[ℚ] (Fin 9 → ℝ ⊗[ℚ] ℝ) × ℝ :=
    { toFun := fun P => (fun i => ∑ α, ∑ β, (aug i α ⊗ₜ[ℚ] (1 : ℝ)) * P α β * ((1 : ℝ) ⊗ₜ[ℚ] aug i β),
        Algebra.TensorProduct.lmul' ℚ (P 1 1))
      map_add' := fun _ _ => Prod.ext (funext fun _ => by simp [mul_add, add_mul, sum_add_distrib]) (map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext (funext fun _ => by simp [smul_sum]) (by simp) }
  have hnoP : (range M).mkQ (0, 1) ≠ 0 := fun hz => by
    obtain ⟨P, hP'⟩ := (Quotient.mk_eq_zero _).mp hz
    have hP i := congrFun (congrArg Prod.fst hP') i
    have hM := congrArg Prod.snd hP'
    dsimp [M] at hP hM
    obtain ⟨EclTU, hEcl⟩ : ∃ E : Matrix (Fin 9) (Fin 9) (ℚ[X] ⊗[ℚ] ℚ[X]),
        E = Ecl (X ⊗ₜ[ℚ] (1 : ℚ[X])) ((1 : ℚ[X]) ⊗ₜ[ℚ] X) := ⟨_, rfl⟩
    have hdet : EclTU.det ≠ 0 := by
      rw [hEcl]; intro h0
      let ev : ℚ[X] ⊗[ℚ] ℚ[X] →ₐ[ℚ] ℚ := Algebra.TensorProduct.lift (aeval (1 : ℚ)) (aeval (2 : ℚ)) fun _ _ => Commute.all _ _
      have hev := congrArg ev.toRingHom h0
      rw [RingHom.map_det, map_Ecl, map_zero] at hev; simp [ev] at hev
      have hZ : (Ecl (1 : ℤ) 2).det = 0 := (map_eq_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mp <| by
        rw [RingHom.map_det, map_Ecl]; simpa using hev
      have h11 := congrArg (Int.castRingHom (ZMod 11)) hZ
      rw [RingHom.map_det, map_Ecl, map_zero, map_one, map_ofNat] at h11
      exact absurd (by simpa [det_mul, h11] using congrArg Matrix.det hEclInv : (0 : ZMod 11) = 1) (by decide)
    let e9 : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
    let evT := Algebra.TensorProduct.map (aeval (R := ℚ) t) (aeval (R := ℚ) t)
    have hmv k : ∑ j, (EclTU.map evT) k j * P (e9.symm j).1 (e9.symm j).2 = 0 := by
      let d := (1 + t ^ 2) ^ (k : ℕ)
      have hk := congrArg ((d ⊗ₜ[ℚ] d) * ·) (hP k); rw [mul_zero] at hk
      have haug m : d * aug k m = qv t k m := by fin_cases m <;> simp [qv, aug, d, a, radianConfig, t, trig_rot hch]
      rw [hEcl, show (Ecl _ _).map evT = Ecl (t ⊗ₜ[ℚ] (1 : ℝ)) ((1 : ℝ) ⊗ₜ[ℚ] t) by
        ext r c; simp [Ecl, map_qv evT, evT], ← e9.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]; rw [← hk]; simp only [mul_sum]
      refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
      simp only [Ecl, e9, Equiv.symm_apply_apply]
      rw [show qv (t ⊗ₜ[ℚ] (1 : ℝ)) k α = (d * aug k α) ⊗ₜ[ℚ] (1 : ℝ) from
          haug α ▸ (map_qv (Algebra.TensorProduct.includeLeft : ℝ →ₐ[ℚ] ℝ ⊗[ℚ] ℝ) t k α).symm,
        show qv ((1 : ℝ) ⊗ₜ[ℚ] t) k β = (1 : ℝ) ⊗ₜ[ℚ] (d * aug k β) from
          haug β ▸ (map_qv (Algebra.TensorProduct.includeRight : ℝ →ₐ[ℚ] ℝ ⊗[ℚ] ℝ) t k β).symm]
      simp only [mul_right_comm _ (P α β), ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hmul : evT EclTU.det * P 1 1 = 0 := by
      suffices ∀ {R S n : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
          (f : R →+* S) (M : Matrix n n R) (v : n → S),
          (∀ k, ∑ j, (M.map f) k j * v j = 0) → ∀ i, f M.det * v i = 0 by
        simpa only [Equiv.symm_apply_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this evT.toRingHom EclTU _ hmv (e9 (1, 1))
      intro R S n _ _ _ _ f M v hv i
      have h1' := congrArg (M.map f).adjugate.mulVec (funext hv : (M.map f).mulVec v = 0)
      rw [mulVec_mulVec, adjugate_mul, mulVec_zero, smul_mulVec, one_mulVec] at h1'
      simpa [RingHom.map_det] using congrFun h1' i
    rw [smul_tensor_inj t ht EclTU.det _ hdet hmul, map_zero] at hM; exact zero_ne_one hM
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hnoP
  let ℓ := (Algebra.linearMap ℚ ℝ).comp (φ.comp (range M).mkQ)
  have hℓ1 : ℓ (0, 1) = 1 := (congrArg (algebraMap ℚ ℝ) hφ).trans (map_one _)
  let f i x := ℓ (Pi.single i (x ⊗ₜ[ℚ] x), 0)
  let L := ℓ.comp (inr ℚ _ _)
  have heq (v : ℝ) (u : Fin 2 → ℝ) : (∑ i, f i (v + a i 0 * u 0 + a i 1 * u 1)) + L (u 0 * u 0) = 0 := by
    let w : Fin 3 → ℝ := ![v, u 0, u 1]; let W : Matrix (Fin 3) (Fin 3) (ℝ ⊗[ℚ] ℝ) := fun α β => w α ⊗ₜ[ℚ] w β
    have hM : M W = (fun i => (v + a i 0 * u 0 + a i 1 * u 1) ⊗ₜ[ℚ] (v + a i 0 * u 0 + a i 1 * u 1), u 0 * u 0) := by
      refine Prod.ext (funext fun i => ?_) (Algebra.TensorProduct.lmul'_apply_tmul _ _)
      dsimp only [M, W, LinearMap.coe_mk, AddHom.coe_mk]
      rw [show v + a i 0 * u 0 + a i 1 * u 1 = ∑ α, aug i α * w α by simp [aug, w, Fin.sum_univ_three], TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm]
    rw [← show ℓ (M W) = 0 by simp [ℓ, (Quotient.mk_eq_zero (range M)).mpr ⟨W, rfl⟩], hM]
    simp only [f, L, LinearMap.comp_apply, inr_apply, ← map_sum, ← map_add]
    congr 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  obtain ⟨D, _, hD'⟩ := hR (Fintype.card (Fin 9 → ZMod 19)) (by simp [ZMod.card])
  let H i (z : Space D) := ∑ j, f i (z j)
  obtain ⟨b, hb, k, hk⟩ := hD' fun z => Fintype.equivFin _ fun i => (⌊(19 : ℝ) / 2 * H i z⌋ : ZMod 19)
  let dx i := a i - a 0; let dy i := b i - b 0
  let u := dx 1; let v := dx 2; let Δ := u 0 * v 1 - u 1 * v 0
  have hΔ : Δ ≠ 0 := fun h0 => ht <| by
    have hΔ' : Δ = 2 * Real.sin θ * (1 - Real.cos θ) := by
      simp [Δ, u, v, dx, a, radianConfig, Real.cos_two_mul, Real.sin_two_mul]; ring
    obtain ⟨h1, h2⟩ := half_angle hch
    rw [show Real.tan (θ / 2) = 0 by rcases mul_eq_zero.mp (hΔ' ▸ h0) with h | h <;> nlinarith]; exact isAlgebraic_zero
  have hg i j : ⟪dy i, dy j⟫ = ⟪dx i, dx j⟫ := by
    simp only [dx, dy, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, ← dist_eq_norm]; rw [hb i 0, hb j 0, hb i j]
  have hnorm (c₀ c₁ c₂ : ℝ) (i : Fin 9) : ‖c₀ • dy 1 + c₁ • dy 2 + c₂ • dy i‖ ^ 2 = ‖c₀ • u + c₁ • v + c₂ • dx i‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, u, v, hg]
  let q₀ := (v 1 / Δ) • dy 1 + (-u 1 / Δ) • dy 2
  let q₁ := (-v 0 / Δ) • dy 1 + (u 0 / Δ) • dy 2
  let t₀ := b 0 - q₀
  have hq0 : ∑ j, q₀ j * q₀ j = 1 := by
    have h1 := hnorm (v 1 / Δ) (-u 1 / Δ) 0 0
    rw [zero_smul, add_zero, show (v 1 / Δ) • u + (-u 1 / Δ) • v = WithLp.toLp 2 ![1, 0] by
      ext j; fin_cases j <;> (simp; field_simp; dsimp [Δ]; ring),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
    simpa [q₀, pow_two, Fin.sum_univ_two] using h1
  have hQ i : b i = t₀ + a i 0 • q₀ + a i 1 • q₁ := by
    let c₀ := (dx i 0 * v 1 - dx i 1 * v 0) / Δ; let c₁ := (u 0 * dx i 1 - u 1 * dx i 0) / Δ
    have h1 : c₀ • dy 1 + c₁ • dy 2 = dy i := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (dy i), hnorm,
        show c₀ • u + c₁ • v + (-1 : ℝ) • dx i = 0 by ext j; fin_cases j <;> (simp [c₀, c₁]; field_simp; dsimp [Δ]; ring),
        norm_zero, zero_pow two_ne_zero]
    ext j; have := congrArg (· j) h1; simp [dy, dx, t₀, q₀, q₁, c₀, c₁, a, radianConfig] at this ⊢; linear_combination -this
  have hsum : ∑ i, H i (b i) = -1 := by
    simp only [H, hQ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [sum_comm]
    simp only [fun j => by simpa using eq_neg_of_add_eq_zero_left (heq (t₀ j) ![q₀ j, q₁ j]), sum_neg_distrib, ← map_sum, hq0]
    simp [L, hℓ1]
  have hH z : ∑ i, H i z = 0 := by
    simp only [H]; rw [sum_comm]; simp [show ∀ x, ∑ i, f i x = 0 from fun x => by simpa using heq x 0]
  let x i := (19 : ℝ) / 2 * H i (b i); let y i := (19 : ℝ) / 2 * H i (b 0)
  let A := ∑ i, ⌊x i⌋; let B := ∑ i, ⌊y i⌋
  have hAB : (A : ZMod 19) = (B : ZMod 19) := by
    simp only [A, B, Int.cast_sum]
    exact sum_congr rfl fun i _ => congrFun ((Fintype.equivFin _).injective ((hk i).trans (hk 0).symm)) i
  have hfb (g : Fin 9 → ℝ) : (∑ i, g i) - 9 < ((∑ i, ⌊g i⌋ : ℤ) : ℝ) ∧ ((∑ i, ⌊g i⌋ : ℤ) : ℝ) ≤ ∑ i, g i :=
    ⟨by have := sum_lt_sum_of_nonempty univ_nonempty fun i _ => Int.lt_floor_add_one (g i)
        simp [sum_add_distrib] at this; push_cast; linarith,
     by simpa using sum_le_sum (s := univ) fun i _ => Int.floor_le (g i)⟩
  have : ∑ i, x i = -19 / 2 := by simp [x, ← mul_sum, hsum]; ring
  have : ∑ i, y i = 0 := by simp [y, ← mul_sum, hH]
  obtain ⟨hxlo, hxhi⟩ := hfb x; obtain ⟨hylo, hyhi⟩ := hfb y
  exact not_le_of_gt (by exact_mod_cast (by linarith : (B : ℝ) - A < 19))
    (Int.le_of_dvd (by exact_mod_cast (by linarith : (0 : ℝ) < B - A)) ((ZMod.intCast_eq_intCast_iff_dvd_sub A B 19).mp hAB))

theorem radian_not_ramsey (θ : ℝ) (ht : Transcendental ℚ (Real.tan (θ / 2))) :
    ¬ Ramsey (radianConfig θ) := (radian_configuration θ ht).2.2

lemma algebraic_of_tan {θ : ℝ} (h : IsAlgebraic ℚ (Real.tan (θ / 2))) :
    IsAlgebraic ℚ (Real.cos θ) ∧ IsAlgebraic ℚ (Real.sin θ) := by
  let A := algebraicClosure ℚ ℝ; let t := Real.tan (θ / 2)
  by_cases hc : Real.cos (θ / 2) = 0
  · rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, Real.sin_two_mul, hc]
    exact ⟨mem_algebraicClosure_iff.mp (by norm_num), by simpa using isAlgebraic_zero⟩
  · have hA := mem_algebraicClosure_iff.mpr h
    obtain ⟨h1, h2⟩ := half_angle hc
    have hne : 1 + t ^ 2 ≠ 0 := by positivity
    have hd := A.add_mem A.one_mem (A.pow_mem hA 2)
    rw [← mem_algebraicClosure_iff, ← mem_algebraicClosure_iff,
      show Real.cos θ = (1 - t ^ 2) / (1 + t ^ 2) by rw [eq_div_iff hne, mul_comm, h1],
      show Real.sin θ = (2 * t) / (1 + t ^ 2) by rw [eq_div_iff hne, mul_comm, h2]]
    exact ⟨A.div_mem (A.sub_mem A.one_mem (A.pow_mem hA 2)) hd, A.div_mem (A.mul_mem (A.natCast_mem 2) hA) hd⟩

theorem radian_ramsey_iff (θ : ℝ) (hinj : Function.Injective (radianConfig θ)) :
    Ramsey (radianConfig θ) ↔ IsAlgebraic ℚ (Real.cos θ) ∧ IsAlgebraic ℚ (Real.sin θ) := by
  refine ⟨fun hR => by_contra fun hna => radian_not_ramsey θ (fun ht => hna (algebraic_of_tan ht)) hR,
    fun ⟨hc, hs⟩ => ?_⟩
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {Real.cos θ, Real.sin θ}
  have _ : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | rfl <;> exact IsAlgebraic.isIntegral ‹_›
  have hmem (n : ℕ) : Real.cos (n * θ) ∈ K ∧ Real.sin (n * θ) ∈ K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add]
      have hcK := IntermediateField.subset_adjoin ℚ {Real.cos θ, Real.sin θ} (by simp : Real.cos θ ∈ _)
      have hsK := IntermediateField.subset_adjoin ℚ {Real.cos θ, Real.sin θ} (by simp : Real.sin θ ∈ _)
      exact ⟨K.sub_mem (K.mul_mem ih.1 hcK) (K.mul_mem ih.2 hsK), K.add_mem (K.mul_mem ih.2 hcK) (K.mul_mem ih.1 hsK)⟩
  let m := Module.finrank ℚ K; let b := Module.finBasis ℚ K; let B := Algebra.traceForm ℚ K
  have hB := traceForm_nondegenerate ℚ K
  have hBs : B.IsSymm := ⟨fun _ _ => by simp [B, Algebra.traceForm_apply, mul_comm]⟩
  let b' := B.dualBasis hB b
  have hb_repr x p : b.repr x p = Algebra.trace ℚ K (x * b' p) := by
    rw [← LinearMap.BilinForm.dualBasis_dualBasis hB hBs b, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, mul_comm]
  let T : Matrix (Fin m) (Fin m) ℚ := fun p q => b.repr (b' p) q
  have hT_symm : T.IsSymm := by ext p q; change T q p = T p q; simp [T, hb_repr, mul_comm]
  have hT_sum : ∑ p, b p * b' p = 1 := sub_eq_zero.mp <| hB.1 _ fun y => by
    rw [Algebra.traceForm_apply, sub_mul, map_sub, one_mul, sum_mul, map_sum, sub_eq_zero,
      Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℚ b]
    simp only [Matrix.trace, diag_apply, LinearMap.toMatrix_apply]
    change _ = ∑ p, b.repr (y * b p) p
    exact sum_congr rfl fun p _ => by rw [hb_repr]; congr 1; ring
  let e : Fin 3 × Fin m ≃ Fin (3 * m) := finProdFinEquiv
  let w₀ j : ℝ := if (e.symm j).1 = 0 then (b (e.symm j).2 : ℝ) else 0
  let U : Matrix (Fin 2) (Fin (3 * m)) ℝ := fun α j => if (e.symm j).1 = α.succ then (b (e.symm j).2 : ℝ) else 0
  let sgn (o : Fin 3) : ℚ := if o = 0 then -1 else 1
  let C : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ := fun j l =>
    if (e.symm j).1 = (e.symm l).1 then sgn (e.symm j).1 * T (e.symm j).2 (e.symm l).2 else 0
  have hC : C.IsSymm := by
    ext j l; change C l j = C j l; dsimp [C]
    by_cases h : (e.symm l).1 = (e.symm j).1
    · rw [ite_eq_left h, ite_eq_left h.symm, h, hT_symm.apply]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hU : U * C.map (Rat.cast : ℚ → ℝ) * U.transpose = 1 := by
    ext α β
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply, ← e.sum_comp, Fintype.sum_prod_type]
    rw [sum_eq_single β.succ (fun o _ ho => by simp [U, ho]) (by simp)]
    conv_lhs => arg 2; ext x; rw [sum_eq_single α.succ (fun o _ ho => by simp [U, ho]) (by simp)]
    by_cases h : α = β
    · subst h; simp only [U, C, sgn, Equiv.symm_apply_apply, ite_true, Fin.succ_ne_zero, ite_false, one_mul]
      have hinner x : ∑ y : Fin m, (b y : ℝ) * (T y x : ℝ) = (b' x : ℝ) := by
        have hx := congrArg (algebraMap K ℝ) (b.sum_repr (b' x))
        simp only [map_sum, Algebra.smul_def, map_mul] at hx
        exact (sum_congr rfl fun y _ => by rw [mul_comm, hT_symm.apply x y]; rfl).trans hx
      simp_rw [hinner]
      rw [← map_one (algebraMap K ℝ), ← hT_sum, map_sum]; exact sum_congr rfl fun x _ => by rw [map_mul, mul_comm]; rfl
    · simp [C, Fin.succ_inj, h]
  let aK (i : Fin 9) : Fin 3 → K := ![1, ⟨Real.cos ((i : ℕ) * θ), (hmem i).1⟩, ⟨Real.sin ((i : ℕ) * θ), (hmem i).2⟩]
  let ψ (i : Fin 9) : RationalSpace (3 * m) →ₗ[ℚ] K := Fintype.linearCombination ℚ fun j => aK i (e.symm j).1 * b (e.symm j).2
  let φ i := (algebraMap K ℝ).toAddMonoidHom.comp ((ψ i).toAddMonoidHom.comp rationalize)
  have hφ i γ : φ i γ = ∑ j, (γ j : ℝ) * (w₀ j + ∑ α, radianConfig θ i α * U α j) := by
    simp only [φ, ψ, rationalize, Fintype.linearCombination_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      AddMonoidHom.coe_mk, map_sum, RingHom.toAddMonoidHom_eq_coe, Algebra.smul_def]
    refine sum_congr rfl fun j _ => ?_
    generalize h : (e.symm j).1 = o; fin_cases o <;> simp [aK, w₀, U, h, radianConfig, Fin.sum_univ_two]
  have hquot i (R : Type) [CommRing R] [Algebra ℚ R] (gi : RationalSpace (3 * m) →ₗ[ℚ] R)
      (hgi : ∀ γ ∈ (φ i).ker, gi (rationalize γ) = 0) :
      ∑ j, ∑ l, C j l • (gi (Pi.single j 1) * gi (Pi.single l 1)) = 0 := by
    have hker v (hv : ψ i v = 0) : gi v = 0 := by
      obtain ⟨M, z, hM, hz⟩ := integerize_finsupp (Finsupp.equivFunOnFinite.symm v)
      have hγv : rationalize (fun j => z j) = (M : ℚ) • v := funext hz
      have h0 := hgi _ (by change algebraMap K ℝ (ψ i (rationalize _)) = 0; rw [hγv, map_smul, hv, smul_zero, map_zero])
      rw [hγv, map_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hM.ne')
    let gK : K →ₗ[ℚ] R := b.constr ℚ fun p => gi (Pi.single (e (0, p)) 1)
    have hgi' j : gi (Pi.single j 1) = gK (aK i (e.symm j).1 * b (e.symm j).2) := sub_eq_zero.mp <| by
      rw [show gK (aK i (e.symm j).1 * b (e.symm j).2) =
          gi (∑ p, b.repr (aK i (e.symm j).1 * b (e.symm j).2) p • Pi.single (e (0, p)) 1) by
        simp [gK, Module.Basis.constr_apply_fintype, map_sum], ← map_sub]
      exact hker _ (by simp [ψ, map_sub, map_sum, map_smul, Fintype.linearCombination_apply, Pi.single_apply, aK, b.sum_repr])
    simp only [hgi', ← e.sum_comp, Fintype.sum_prod_type, C, Equiv.symm_apply_apply]
    have hinner α p : ∑ β : Fin 3, ∑ q : Fin m,
        (if α = β then sgn α * T p q else 0) • (gK (aK i α * b p) * gK (aK i β * b q)) =
        sgn α • (gK (aK i α * b p) * gK (aK i α * b' p)) := by
      rw [sum_eq_single α (fun β _ hβ => by simp [hβ.symm]) (by simp)]
      simp only [ite_true, mul_smul, ← mul_sum, ← map_smul, ← map_sum, ← smul_sum, ← mul_smul_comm]
      rw [show ∑ x, T p x • b x = b' p from b.sum_repr (b' p)]
    simp_rw [hinner]; simp only [Fin.sum_univ_three, sgn, ite_true, Fin.reduceEq, ite_false, one_smul]
    have hsq (x : K) : ∑ p, gK (x * b p) * gK (x * b' p) = ∑ p, gK (x ^ 2 * b p) * gK (b' p) := by
      conv_lhs => arg 2; ext p; rw [← b'.sum_repr (x * b' p)]
      simp only [map_sum, map_smul, mul_sum, mul_smul_comm]; rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      simp only [← smul_mul_assoc, ← map_smul]
      rw [← sum_mul, ← map_sum, show ∑ p, b'.repr (x * b' p) q • x * b p = x ^ 2 * b q by
        rw [sq, mul_assoc, ← b.sum_repr (x * b q), mul_sum]
        exact sum_congr rfl fun p _ => by
          rw [smul_mul_assoc, mul_smul_comm, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, hb_repr,
            show x * b' p * b q = x * b q * b' p by ring]]
    rw [hsq (aK i 1), hsq (aK i 2), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun p _ => ?_
    simp only [aK, Matrix.cons_val_zero, one_mul, neg_smul, one_smul]
    rw [add_assoc, ← add_mul, ← map_add, ← add_mul, show aK i 1 ^ 2 + aK i 2 ^ 2 = 1 from Subtype.ext (Real.cos_sq_add_sin_sq _),
      one_mul, neg_add_cancel]
  exact lattice_ramsey hC hU hφ hquot hinj

theorem radian_ramsey_iff_tan (θ : ℝ) (hinj : Function.Injective (radianConfig θ)) :
    Ramsey (radianConfig θ) ↔ IsAlgebraic ℚ (Real.tan (θ / 2)) :=
  ⟨fun hR => by_contra fun hna => radian_not_ramsey θ hna hR,
    fun h => (radian_ramsey_iff θ hinj).2 (algebraic_of_tan h)⟩

end

end OAI.EuclideanRamsey.Radian

namespace RadianRamsey
open OAI.EuclideanRamsey.Radian

lemma oai_ramsey_iff {s d : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin d)) :
    OAI.EuclideanRamsey.Ramsey a ↔
      ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
        ∀ χ : EuclideanSpace ℝ (Fin D) → Fin r, ∃ b : Fin s → EuclideanSpace ℝ (Fin D),
          Congruent a b ∧ ∃ k : Fin r, ∀ i, χ (b i) = k := by
  unfold OAI.EuclideanRamsey.Ramsey OAI.EuclideanRamsey.Congruent
  simp only [congruent_iff_dist_eq, eq_comm]

theorem radian_configuration_mathlib (θ : ℝ) (ht : Transcendental ℚ (Real.tan (θ / 2))) :
    let a : Fin 9 → EuclideanSpace ℝ (Fin 2) := fun k =>
      WithLp.toLp 2 ![Real.cos ((k : ℕ) * θ), Real.sin ((k : ℕ) * θ)]
    Function.Injective a ∧ (∀ k, a k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ (∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
        ∀ χ : EuclideanSpace ℝ (Fin D) → Fin r, ∃ b : Fin 9 → EuclideanSpace ℝ (Fin D),
          Congruent a b ∧ ∃ k : Fin r, ∀ i, χ (b i) = k) := by
  obtain ⟨h1, h2, h3⟩ := radian_configuration θ ht
  exact ⟨h1, fun k => Metric.mem_sphere.mpr (h2 k), fun h => h3 ((oai_ramsey_iff _).2 h)⟩

theorem radian_ramsey_iff_mathlib (θ : ℝ) :
    let a : Fin 9 → EuclideanSpace ℝ (Fin 2) := fun k =>
      WithLp.toLp 2 ![Real.cos ((k : ℕ) * θ), Real.sin ((k : ℕ) * θ)]
    Function.Injective a →
      ((∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
          ∀ χ : EuclideanSpace ℝ (Fin D) → Fin r, ∃ b : Fin 9 → EuclideanSpace ℝ (Fin D),
            Congruent a b ∧ ∃ k : Fin r, ∀ i, χ (b i) = k) ↔
        IsAlgebraic ℚ (Real.cos θ) ∧ IsAlgebraic ℚ (Real.sin θ)) :=
  fun hinj => (oai_ramsey_iff _).symm.trans (radian_ramsey_iff θ hinj)

theorem radian_ramsey_iff_tan_mathlib (θ : ℝ) :
    let a : Fin 9 → EuclideanSpace ℝ (Fin 2) := fun k =>
      WithLp.toLp 2 ![Real.cos ((k : ℕ) * θ), Real.sin ((k : ℕ) * θ)]
    Function.Injective a →
      ((∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
          ∀ χ : EuclideanSpace ℝ (Fin D) → Fin r, ∃ b : Fin 9 → EuclideanSpace ℝ (Fin D),
            Congruent a b ∧ ∃ k : Fin r, ∀ i, χ (b i) = k) ↔
        IsAlgebraic ℚ (Real.tan (θ / 2))) :=
  fun hinj => (oai_ramsey_iff _).symm.trans (radian_ramsey_iff_tan θ hinj)

end RadianRamsey
