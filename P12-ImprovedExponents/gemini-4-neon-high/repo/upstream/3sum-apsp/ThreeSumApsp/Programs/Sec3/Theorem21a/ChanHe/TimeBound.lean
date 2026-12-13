module

public import ThreeSumApsp.Lang.PolyBounded
public import ThreeSumApsp.Programs.LightModel
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Time
public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.Sizes

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

theorem polyNeed_chNeed (κ : ℕ) (r : ℕ → ℕ → Need) (hr : PolyNeed r) : PolyNeed (chNeed κ r) := by
  have hfuel : ∀ n, fuel n ≤ 3 * (n + 2) := fun n => by
    have : height n ≤ Nat.log 2 n + 2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have := Nat.log_le_self 2 n; unfold fuel; omega
  have hm : PolyBounded fun n U => mPar n (2 * max U (n ^ κ)) := by unfold mPar wPar Lam; growth_poly []
  unfold chNeed coreNeed coreCells nodesNeed modulusNeed wordNeed Lam
  poly_need [hr.word, hr.cells, hr.depth, hm, Scale.SoftO.of_forall_le hfuel]

theorem claim_CH20_Theorem_5_1_of_host (h : ∀ κ : ℕ, IsHost c3Task s3Task (chTime κ) (chNeed κ)) :
    Claim.CH20_Theorem_5_1 lightModel := by
  intro κ _
  have hκ : κ ≤ ⌈κ⌉₊ := Nat.le_ceil κ
  generalize ⌈κ⌉₊ = k at hκ
  have hnp : SoftOSqrtPow (fun n => #(Nat.primesLE (mPar n (2 * n ^ k)))) 1 :=
    (softO_mPar k).of_le fun _ _ => Nat.card_primesLE_le _
  have he : SoftOSqrtPow (fun n => tEmod (2 * n ^ k)) 0 := by unfold tEmod; growth_sqrt []
  have hr : SoftOSqrtPow (fun n => tResid n (2 * n ^ k)) 2 := by unfold tResid; growth_sqrt [he]
  have ht : SoftOSqrtPow (fun n => tTally n) 2 := by unfold tTally; growth_sqrt []
  have hc : SoftOSqrtPow (fun n => tColl n (2 * n ^ k)) 2 := by unfold tColl; growth_sqrt [hr, ht]
  have hh : SoftOSqrtPow (fun n => tHeavy n (2 * n ^ k)) 2 := by unfold tHeavy; growth_sqrt [hr, ht]
  have hs : SoftOSqrtPow (fun n => tSearch #(Nat.primesLE (mPar n (2 * n ^ k))) n n n (2 * n ^ k)) 3 := by
    unfold tSearch; growth_sqrt [hnp, hc]
  have hm : SoftOSqrtPow (fun n => tModulus #(Nat.primesLE (mPar n (2 * n ^ k))) n n n (2 * n ^ k)) 3 := by
    unfold tModulus; growth_sqrt [hs, hc]
  have ha : SoftOSqrtPow (fun n => tNodeArray (mPar n (2 * n ^ k)) n n n (2 * n ^ k)) 2 := by
    unfold tNodeArray; growth_sqrt [softO_mPar k, hr, ht]
  have hno : SoftOSqrtPow (fun n => nodeOwn n (2 * n ^ k) (mPar n (2 * n ^ k)) #(Nat.primesLE (mPar n (2 * n ^ k)))) 3 := by
    unfold nodeOwn; growth_sqrt [hm, ha, hh]
  have hcb : SoftOSqrtPow callsB 0 := by unfold callsB; growth_sqrt [Scale.SoftO.of_forall_le three_pow_fuel_le]
  have hsu : SoftOSqrtPow (fun n => tSetup n (2 * n ^ k)) 2 := by
    unfold tSetup tParams tPrep tLog2 tPrimes tSort tDistinct tBits
    growth_sqrt [softO_wPar k, softO_mPar k, softO_Lam k]
  have hown : SoftOSqrtPow (fun n => 20 * k + 40 + coreOwn n (2 * n ^ k)) 3 := by
    unfold coreOwn inputsB tPick tTwice tZeroThree; growth_sqrt [hsu, hno, hcb, softO_Lam k]
  have hcalls : SoftOSqrtPow (fun n => coreCalls n (2 * n ^ k)) 0 := by
    unfold coreCalls inputsB; growth_sqrt [hcb, softO_Lam k]
  refine ⟨fun n => ((20 * k + 40 + coreOwn n (2 * n ^ k) : ℕ) : ℝ), fun n => (coreCalls n (2 * n ^ k) : ℝ),
    fun n => ((60 * (2 * n ^ k) + 40 : ℕ) : ℝ), lenOf k, 160, k,
    hown.isPowPolylog (by norm_num), hcalls.isPowPolylog (by norm_num), isPowPolylog_lenOf k,
    fun n hn => ⟨one_le_lenOf k n, Nat.one_le_cast.2 (by omega), ?_⟩, ?_⟩
  · dsimp only; have : 1 ≤ n ^ k := Nat.one_le_pow _ _ hn
    rw [Real.rpow_natCast]; exact_mod_cast (show 60 * (2 * n ^ k) + 40 ≤ 160 * n ^ k by omega)
  · rintro T ⟨P, p, Tn, r, hr', hsol, hT⟩
    obtain ⟨R, p', hsol'⟩ := (h k).1 P p Tn r hsol
    refine ⟨timeUpTo (chTime k Tn), hsol'.solvedIn ((h k).2 r hr'), fun n hn => timeUpTo_le fun U hU => ?_⟩
    have hUk : U ≤ n ^ k := by
      have hle : (U : ℝ) ≤ (n : ℝ) ^ (k : ℝ) := (hU.trans_eq (max_eq_left (by positivity))).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hκ)
      rw [Real.rpow_natCast] at hle; exact_mod_cast hle
    have heq : chTime k Tn n U = (20 * k + 40 + coreOwn n (2 * n ^ k)) +
        coreCalls n (2 * n ^ k) * Tn (lenOf k n) (60 * (2 * n ^ k) + 40) := by
      simp only [chTime, coreTime, lenOf, max_eq_right hUk]; omega
    rw [heq]; push_cast; gcongr
    exact hT _ _ _ (one_le_lenOf k n) (by omega) (le_of_eq (by push_cast; rfl))

end Light.Sec3.ChanHe
