module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Claim
public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.ChoosePrime
public import ThreeSumApsp.Programs.Sec3.Theorem17.Instances.Chunks
public import ThreeSumApsp.Programs.Sec3.Theorem17.Instances.WriteMatrices
public import ThreeSumApsp.Programs.Sec3.Theorem17.Parameters.Sizes
public import ThreeSumApsp.Util.Asymptotics.Scale

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

structure CostParams where
  (n D g U : ℕ)
  κ : ℝ

structure CostParams.Hyp (θ : CostParams) : Prop where
  hD16 : 16 ≤ θ.D
  hDn : θ.D ≤ θ.n
  hg : 1 ≤ θ.g
  hgD : (θ.g : ℝ) ≤ Real.sqrt θ.D
  hκ : 1 ≤ θ.κ
  hUn : (θ.U : ℝ) ≤ (θ.n : ℝ) ^ θ.κ

namespace CostParams.Hyp
variable {θ : CostParams} (h : θ.Hyp)
include h
theorem one_le_D_nat : 1 ≤ θ.D := le_trans (by norm_num) h.hD16
theorem sixteen_le_n : 16 ≤ θ.n := h.hD16.trans h.hDn
theorem one_le_n_nat : 1 ≤ θ.n := le_trans (by norm_num) h.sixteen_le_n
theorem one_le_n : (1 : ℝ) ≤ θ.n := Nat.one_le_cast.2 h.one_le_n_nat
theorem one_le_g : (1 : ℝ) ≤ θ.g := Nat.one_le_cast.2 h.hg
theorem g_pos : (0 : ℝ) < θ.g := zero_lt_one.trans_le h.one_le_g
theorem one_le_sqrt : 1 ≤ Real.sqrt θ.D := h.one_le_g.trans h.hgD
theorem sqrt_pos : 0 < Real.sqrt θ.D := zero_lt_one.trans_le h.one_le_sqrt
theorem one_le_log : 1 ≤ Real.log θ.n := Real.one_le_log_natCast_of_three_le (le_trans (by norm_num) h.sixteen_le_n)
theorem one_le_κ_mul_log : 1 ≤ θ.κ * Real.log θ.n := one_le_mul_of_one_le_of_one_le h.hκ h.one_le_log
theorem sqrt_mul_g_le : Real.sqrt θ.D * θ.g ≤ θ.n :=
  calc Real.sqrt θ.D * θ.g ≤ Real.sqrt θ.D * Real.sqrt θ.D := by gcongr; exact h.hgD
    _ = θ.D := Real.mul_self_sqrt θ.D.cast_nonneg
    _ ≤ θ.n := Nat.cast_le.2 h.hDn
theorem sqrt_le_n : Real.sqrt θ.D ≤ θ.n := (le_mul_of_one_le_right (Real.sqrt_nonneg _) h.one_le_g).trans h.sqrt_mul_g_le
end CostParams.Hyp

def Steps (t : CostParams → ℕ) (B : CostParams → ℝ) : Prop :=
  Dominated CostParams.Hyp (fun θ => (t θ : ℝ)) B

namespace Steps
variable {t t₁ t₂ m : CostParams → ℕ} {B B₁ B₂ : CostParams → ℝ}
theorem mono_left (h : Steps t₂ B) (hle : ∀ θ, θ.Hyp → t₁ θ ≤ t₂ θ) : Steps t₁ B :=
  Dominated.mono_left h fun θ hθ => Nat.cast_le.2 (hle θ hθ)
theorem mono_right (h : Steps t B₁) (hle : ∀ θ, θ.Hyp → B₁ θ ≤ B₂ θ) : Steps t B₂ := Dominated.mono_right h hle
protected theorem add (h₁ : Steps t₁ B) (h₂ : Steps t₂ B) : Steps (fun θ => t₁ θ + t₂ θ) B := by
  simpa only [Steps, Nat.cast_add] using Dominated.add h₁ h₂
protected theorem mul (h₁ : Steps t₁ B₁) (h₂ : Steps t₂ B₂) : Steps (fun θ => t₁ θ * t₂ θ) fun θ => B₁ θ * B₂ θ := by
  simpa only [Steps, Nat.cast_mul] using Dominated.mul h₁ h₂ (fun _ _ => Nat.cast_nonneg _) fun _ _ => Nat.cast_nonneg _
theorem const_mul {c : ℕ} (h : Steps t B) : Steps (fun θ => c * t θ) B := by
  simpa only [Steps, Nat.cast_mul] using Dominated.const_mul h c.cast_nonneg
protected theorem const {c : ℕ} (hB : ∀ θ, θ.Hyp → 1 ≤ B θ) : Steps (fun _ => c) B := Dominated.const _ hB
theorem mul_add (h₁ : Steps (fun θ => m θ * t₁ θ) B) (h₂ : Steps (fun θ => m θ * t₂ θ) B) :
    Steps (fun θ => m θ * (t₁ θ + t₂ θ)) B := (h₁.add h₂).mono_left fun _ _ => (Nat.mul_add _ _ _).le
end Steps

noncomputable def costScale : Scale CostParams (Fin 3) :=
  .ofBases CostParams.Hyp ![fun θ => θ.n, fun θ => Real.sqrt θ.D, fun θ => θ.κ * Real.log θ.n]
    fun i _ h => by fin_cases i; exacts [h.one_le_n, h.one_le_sqrt, h.one_le_κ_mul_log]

noncomputable abbrev mon (a b c : ℕ) : CostParams → ℝ := costScale.mon ![a, b, c]

theorem mon_eq (a b c : ℕ) (θ : CostParams) :
    mon a b c θ = (θ.n : ℝ) ^ a * Real.sqrt θ.D ^ b * (θ.κ * Real.log θ.n) ^ c := by
  simp [Scale.mon, costScale, Scale.ofBases, Fin.prod_univ_three]

abbrev StepsMon (t : CostParams → ℕ) (a b c : ℕ) : Prop := costScale.SoftO t ![a, b, c]

theorem steps_of_softO {t : CostParams → ℕ} {e : Fin 3 → ℕ} (h : costScale.SoftO t e) : Steps t (costScale.mon e) :=
  h.dominated fun _ _ => rfl

theorem steps_n : StepsMon (fun θ => θ.n) 1 0 0 := (Scale.SoftO.of_le_base 0 fun _ _ => le_rfl).mono (by decide)
theorem steps_sqrt : StepsMon (fun θ => Nat.sqrt θ.D) 0 1 0 :=
  (Scale.SoftO.of_le_base 1 fun _ _ => Real.nat_sqrt_le_real_sqrt).mono (by decide)
theorem steps_D : StepsMon (fun θ => θ.D) 0 2 0 := .of_dominated <| .of_le fun θ _ => by
  simp only [mon_eq, pow_zero, mul_one, one_mul, Real.sq_sqrt θ.D.cast_nonneg, le_refl]

private theorem steps_g : StepsMon (fun θ => θ.g) 0 1 0 :=
  (Scale.SoftO.of_le_base (s := costScale) 1 fun _ hθ => hθ.hgD).mono (by decide)

private theorem steps_two_pow_clog : StepsMon (fun θ => 2 ^ Nat.clog 2 θ.n) 1 0 0 :=
  (by growth [steps_n] : StepsMon (fun θ => 2 * θ.n) 1 0 0).of_le fun _ hθ => Nat.pow_clog_le_mul one_lt_two hθ.one_le_n_nat

private theorem steps_bitLen : StepsMon (fun θ => bitLen θ.U) 0 0 1 := by
  refine .of_dominated (Dominated.of_le_const_mul (C := 3) (by norm_num) fun θ hθ => ?_)
  simp only [mon_eq, pow_zero, one_mul, pow_one]
  have hΛ := hθ.one_le_κ_mul_log
  rcases Nat.eq_zero_or_pos θ.U with hU | hU
  · rw [hU, bitLen, Nat.size_zero, Nat.cast_zero]; linarith
  · have hlen : 1 ≤ bitLen θ.U := Nat.size_pos.2 hU
    have hlog := Real.log_le_log (by positivity)
      (le_trans (by exact_mod_cast Nat.lt_size.1 (Nat.sub_lt hlen one_pos) : (2 : ℝ) ^ (bitLen θ.U - 1) ≤ θ.U) hθ.hUn)
    rw [Real.log_pow, Real.log_rpow (zero_lt_one.trans_le hθ.one_le_n), Nat.cast_sub hlen, Nat.cast_one] at hlog
    have hhalf := mul_le_mul_of_nonneg_left Real.one_half_lt_log_two.le (sub_nonneg.2 (Nat.one_le_cast.2 hlen : (1 : ℝ) ≤ bitLen θ.U))
    linarith

private theorem steps_pieceSizeNat : StepsMon (fun θ => pieceSizeNat θ.D θ.g) 0 1 0 :=
  steps_sqrt.of_le fun _ hθ => (Nat.ceilDiv_le_iff hθ.hg).2 (Nat.le_mul_of_pos_right _ hθ.hg)

theorem cast_queryCapNat_le {θ : CostParams} (hθ : θ.Hyp) : (queryCapNat θ.n θ.D : ℝ) ≤ (θ.n : ℝ) ^ 2 / Real.sqrt θ.D := by
  rw [queryCapNat_eq θ.n hθ.one_le_D_nat]; exact Nat.floor_le (by positivity)

theorem steps_tBitLen : StepsMon (fun θ => tBitLen θ.U) 0 0 1 := by unfold tBitLen; growth [steps_bitLen]
theorem steps_tDblTable : StepsMon (fun θ => tDblTable (bitLen θ.U)) 0 0 1 := by unfold tDblTable; growth [steps_bitLen]
theorem steps_tResidues : StepsMon (fun θ => tResidues (θ.n * θ.n) (bitLen θ.U)) 2 0 1 := by
  unfold tResidues tResid; growth [steps_n, steps_bitLen]
theorem steps_tClasses : StepsMon (fun θ => tClasses θ.n (Nat.sqrt θ.D)) 2 1 0 := by unfold tClasses; growth [steps_n, steps_sqrt]
theorem steps_tChunks : StepsMon (fun θ => tChunks (Nat.sqrt θ.D) (4 * θ.n * θ.g)) 1 1 0 := by
  unfold tChunks; growth [steps_n, steps_sqrt, steps_g]
theorem steps_tWriteX : StepsMon (fun θ => tWriteX θ.n θ.D (pieceSizeNat θ.D θ.g)) 1 2 0 := by
  unfold tWriteX; growth [steps_n, steps_D, steps_pieceSizeNat]
theorem steps_tWriteY : StepsMon (fun θ => tWriteY θ.n θ.D (pieceSizeNat θ.D θ.g)) 1 2 0 := by
  unfold tWriteY; growth [steps_n, steps_D, steps_pieceSizeNat]
theorem steps_tQueryCapNat : StepsMon (fun θ => tQueryCapNat θ.n θ.D) 2 0 0 := by
  have hq : StepsMon (fun θ => queryCapNat θ.n θ.D) 2 0 0 := .of_dominated <| .of_le fun θ hθ =>
    (cast_queryCapNat_le hθ).trans (by simpa only [mon_eq, pow_zero, mul_one] using div_le_self (by positivity) hθ.one_le_sqrt)
  unfold tQueryCapNat; growth [hq]
theorem steps_tCeilDiv_piece : StepsMon (fun θ => tCeilDiv (Nat.sqrt θ.D) θ.g) 0 1 0 := by
  have hp : StepsMon (fun θ => Nat.sqrt θ.D ⌈/⌉ θ.g) 0 1 0 := steps_pieceSizeNat
  unfold tCeilDiv; growth [hp]
theorem steps_tCeilDiv_num : StepsMon (fun θ => tCeilDiv θ.n (pieceSizeNat θ.D θ.g)) 1 0 0 := by
  have hnum : StepsMon (fun θ => θ.n ⌈/⌉ pieceSizeNat θ.D θ.g) 1 0 0 := steps_n.of_le fun θ hθ => by
    have := hθ.hD16
    have hpiece : 0 < pieceSizeNat θ.D θ.g := (Nat.lt_ceilDiv_iff hθ.hg).2 (by rw [zero_mul]; exact Nat.sqrt_pos.2 (by omega))
    exact (Nat.ceilDiv_le_iff hpiece).2 (Nat.le_mul_of_pos_right _ hpiece)
  unfold tCeilDiv; growth [hnum]

private theorem rpow_three_half (D : ℕ) : (D : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt D ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul D.cast_nonneg]; norm_num

noncomputable def budget (θ : CostParams) : ℝ :=
  termScans θ.n θ.g θ.κ + termPrime strassen θ.n θ.D + termBuild θ.n θ.D θ.g

private theorem termScans_nonneg {θ : CostParams} (hθ : θ.Hyp) : 0 ≤ termScans θ.n θ.g θ.κ := by
  have := zero_le_one.trans hθ.hκ; unfold termScans; positivity

theorem budget_nonneg {θ : CostParams} (hθ : θ.Hyp) : 0 ≤ budget θ := by
  have := termScans_nonneg hθ; unfold budget termPrime strassen termBuild; positivity

theorem termScans_le_budget (θ : CostParams) : termScans θ.n θ.g θ.κ ≤ budget θ := by
  unfold budget termPrime strassen termBuild; linarith [show (0 : ℝ) ≤ (θ.n : ℝ) ^ Real.logb 2 7 * (θ.D : ℝ) ^ (3 / 2 : ℝ) by positivity, show (0 : ℝ) ≤ (θ.n : ℝ) ^ 2 * θ.D * θ.g by positivity]

theorem termBuild_le_budget {θ : CostParams} (hθ : θ.Hyp) : termBuild θ.n θ.D θ.g ≤ budget θ := by
  unfold budget; linarith [termScans_nonneg hθ, show 0 ≤ termPrime strassen θ.n θ.D by unfold termPrime strassen; positivity]

section within
variable {t : CostParams → ℕ} {e : Fin 3 → ℕ}
theorem _root_.ThreeSumApsp.Scale.SoftO.withinScans (h : costScale.SoftO t e) (he : ∀ i, e i ≤ ![2, 1, 1] i := by decide) :
    Steps t budget := (steps_of_softO (h.mono he)).mono_right fun θ hθ =>
  le_trans (by
    have := zero_le_one.trans hθ.hκ; rw [termScans, le_div_iff₀ hθ.g_pos]
    calc mon 2 1 1 θ * θ.g = (θ.n : ℝ) ^ 2 * θ.κ * Real.log θ.n * (Real.sqrt θ.D * θ.g) := by rw [mon_eq]; ring
      _ ≤ (θ.n : ℝ) ^ 2 * θ.κ * Real.log θ.n * θ.n := by gcongr; exact hθ.sqrt_mul_g_le
      _ = θ.κ * (θ.n : ℝ) ^ 3 * Real.log θ.n := by ring) (termScans_le_budget θ)

theorem _root_.ThreeSumApsp.Scale.SoftO.withinPrime (h : costScale.SoftO t e) (he : ∀ i, e i ≤ ![2, 3, 0] i := by decide) :
    Steps t budget := (steps_of_softO (h.mono he)).mono_right fun θ hθ => by
  have htwo : (2 : ℝ) ≤ Real.logb 2 7 := by rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  refine le_trans (b := termPrime strassen θ.n θ.D) ?_
    (by unfold budget; linarith [termScans_nonneg hθ, show 0 ≤ termBuild θ.n θ.D θ.g by unfold termBuild; positivity])
  change mon 2 3 0 θ ≤ _
  rw [termPrime, strassen, rpow_three_half, mon_eq, pow_zero, mul_one, ← Real.rpow_ofNat]; gcongr; exact hθ.one_le_n

theorem _root_.ThreeSumApsp.Scale.SoftO.withinBuild (h : costScale.SoftO t e) (he : ∀ i, e i ≤ ![2, 2, 0] i := by decide) :
    Steps t budget := (steps_of_softO (h.mono he)).mono_right fun θ hθ =>
  le_trans (by change mon 2 2 0 θ ≤ _; rw [termBuild, mon_eq, pow_zero, mul_one, Real.sq_sqrt θ.D.cast_nonneg]; exact le_mul_of_one_le_right (by positivity) hθ.one_le_g)
    (termBuild_le_budget hθ)
end within

private theorem steps_sqrt_mul_strSteps : Steps (fun θ => Nat.sqrt θ.D * strSteps (Nat.sqrt θ.D) (Nat.clog 2 θ.n)) budget := by
  have hrec : ∀ {a : ℕ → ℕ} {b c x : ℕ}, (∀ j, a (j + 1) = 7 * a j + b * (4 ^ j * x) + c) →
      ∀ j, a j + b * (4 ^ j * x) + c ≤ (a 0 + a 1) * 7 ^ j := fun {a b c x} h j => by
    induction j with
    | zero => rw [h 0]; omega
    | succ j ih => rw [h j, pow_succ 4, pow_succ 7]; linarith [Nat.zero_le (b * (4 ^ j * x)), Nat.zero_le c]
  have hbase : StepsMon (fun θ => strSteps (Nat.sqrt θ.D) 0 + strSteps (Nat.sqrt θ.D) 1) 0 2 0 := by
    simp only [strSteps]; growth [steps_sqrt]
  have h7 : Steps (fun θ => 7 ^ Nat.clog 2 θ.n) fun θ => (θ.n : ℝ) ^ Real.logb 2 7 :=
    Dominated.of_le_const_mul (C := 7) (by norm_num) fun _ hθ => by exact_mod_cast seven_pow_clog_le hθ.one_le_n_nat
  refine (((steps_of_softO steps_sqrt).mul ((steps_of_softO hbase).mul h7)).mono_left fun θ _ =>
    Nat.mul_le_mul_left _ (le_trans (by omega) (hrec (a := strSteps (Nat.sqrt θ.D)) (fun _ => rfl) _))).mono_right fun θ hθ => ?_
  have : (θ.n : ℝ) ^ Real.logb 2 7 * (θ.D : ℝ) ^ (3 / 2 : ℝ) ≤ budget θ := by
    unfold budget termPrime strassen termBuild; linarith [termScans_nonneg hθ, show (0 : ℝ) ≤ (θ.n : ℝ) ^ 2 * θ.D * θ.g by positivity]
  refine le_trans (le_of_eq ?_) this; simp only [rpow_three_half, mon_eq]; ring

theorem steps_chooseTime : Steps (fun θ => chooseTime θ.n θ.U θ.D) budget := by
  have hclog : StepsMon (fun θ => Nat.clog 2 θ.n) 1 0 0 := steps_two_pow_clog.of_le fun _ _ => Nat.lt_two_pow_self.le
  have hsz : StepsMon (fun θ => tSzTable (Nat.clog 2 θ.n)) 1 0 0 := by unfold tSzTable; growth [hclog]
  have hbz : StepsMon (fun θ => buildZTime θ.n (2 ^ Nat.clog 2 θ.n) (Nat.sqrt θ.D)) 2 1 0 := by
    unfold buildZTime; growth [steps_n, steps_sqrt, steps_two_pow_clog]
  have hcz : StepsMon (fun θ => countZeroTime θ.n) 2 0 0 := by unfold countZeroTime; growth [steps_n]
  have hpr : StepsMon (fun θ => tPrimes θ.D) 0 3 0 := by unfold tPrimes; growth [steps_sqrt]
  have hcnt : Steps (fun θ => Nat.sqrt θ.D * (countTime θ.n (Nat.sqrt θ.D) (bitLen θ.U) (Nat.clog 2 θ.n) + 50)) budget :=
    (steps_sqrt.mul steps_tDblTable).withinScans
    |>.mul_add (by growth [steps_sqrt, steps_tResidues] : StepsMon _ 2 1 1).withinScans
    |>.mul_add (by growth [steps_sqrt, steps_two_pow_clog] : StepsMon _ 1 1 0).withinScans
    |>.mul_add (steps_sqrt.mul hsz).withinScans
    |>.mul_add (by growth [steps_sqrt, hbz] : StepsMon _ 2 2 0).withinPrime
    |>.mul_add steps_sqrt_mul_strSteps
    |>.mul_add (steps_sqrt.mul hcz).withinScans
    |>.mul_add (steps_sqrt.mul (.const _)).withinScans
    |>.mul_add (steps_sqrt.mul (.const _)).withinScans
  exact hpr.withinPrime
    |>.add steps_tBitLen.withinScans
    |>.add ((Scale.SoftO.const _).mul hclog).withinScans
    |>.add hcnt
    |>.add (Scale.SoftO.const _).withinScans

end Light.Sec3
