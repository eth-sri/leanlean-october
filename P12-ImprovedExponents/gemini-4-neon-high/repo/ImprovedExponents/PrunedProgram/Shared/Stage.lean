module

public import ThreeSumApsp.Programs.Sec2.Theorem5.SharedStage
public import ThreeSumApsp.Programs.Sec2.Theorem5.Encode.BandArray
public import ImprovedExponents.PrunedProgram.Encode.AllBands
public import ImprovedExponents.PrunedProgram.Shared.Contracts

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ImprovedExponents Shared

def sharedCP : Stmt :=
  sharedBands ;;
  .set AdrEncB (v AdrEncA +' v Bands *' v Leaves) ;;
  .set AdrArr (v AdrEncB +' v Bands *' v Leaves) ;;
  .set AdrZs (v AdrArr +' v Strings) ;;
  .set AdrEnd (v AdrZs +' v Strings) ;;
  .call Proc.encodeBandsP [v Levels, v Inner, v Rows, v Cols, v Root, v BlockRows, v Strings,
    v Leaves, v Bands, k 0, v AdrX, v Cols, k 1, v AdrMask, v AdrDig3, v AdrDig4, v AdrArr, v AdrZs,
    v AdrPhi, v AdrP7, v AdrP10, v AdrEncA] Void ;;
  .call Proc.encodeBandsP [v Levels, v Inner, v Rows, v Cols, v Root, v BlockRows, v Strings,
    v Leaves, v Bands, k 1, v AdrY, k 1, v Rows, v AdrMask, v AdrDig3, v AdrDig4, v AdrArr, v AdrZs,
    v AdrPsi, v AdrP7, v AdrP10, v AdrEncB] Void ;;
  storeLocals 0 [Levels, Inner, Rows, Cols, Outer, BlockRows, Subsets, Root, Table, Bands, Leaves,
    Strings, AdrX, AdrY, AdrP3, AdrP4, AdrP7, AdrP10, AdrPas, AdrPhi, AdrPsi, AdrMask, AdrBand,
    AdrBlock, AdrDig3, AdrDig4, AdrEncA, AdrEncB, AdrArr, AdrZs, AdrEnd]

def sharedPBody : Stmt := sharedA ;; sharedB ;; sharedCP

theorem sharedP_entry {lim : Limits} {P : Program} (std : Std lim)
    (hP : P[Proc.sharedP]? = some sharedPBody) (hPB : P[Proc.encodeBandsP]? = some encodeBandsPBody)
    (hBA : P[pBandArray]? = some bandArrayBody) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[Proc.encodeP]? = some (encodePBody pEncStep Proc.encodeP))
    {c : ℕ} (C : SharedCallees lim P c) (hcb : cBandArray + cEncP + 51 ≤ c)
    {c' : ℕ} (hc : 12 * c + 600 ≤ c') : SharedSpecP lim P c' := by
  have hBL := encodeBandsPL_entry std hPB hS hE (bandArrayL_entry std hBA) hcb
  have hBR := encodeBandsPR_entry std hPB hS hE (bandArrayR_entry std hBA) hcb
  intro p hmL aX aY b0 μ X Y V pre d hd
  have hplaces := p.places b0; have hw := std.space_le; have h100 := std.const_le
  have htime : sharedTimeA c p + (sharedTimeB c p +
      (2 * (c * (p.nB * (encWorkP p.L p.m + bandArrayShape p) + 1)) + 236))
      ≤ (12 * c + 600) * sharedShapeP p := by
    unfold sharedTimeA sharedTimeB sharedShapeP
    have hL : p.L + 1 ≤ (p.L + 1) ^ 2 := Nat.le_self_pow (by omega) _
    have hN : p.N + 1 ≤ (p.N + 1) * (p.Lo + 1) := Nat.le_mul_of_pos_right _ (by omega)
    generalize (p.L + 1) ^ 2 = s, Nat.sqrt p.K + 1 = q, (p.KK + 1) * (p.L + 1) = u,
      (p.N + 1) * (p.Lo + 1) = w, (p.D + 1) * (p.m + 1) = x,
      p.nB * (encWorkP p.L p.m + bandArrayShape p) = y at hL hN ⊢
    have hcL := Nat.mul_le_mul_left c hL; have hcN := Nat.mul_le_mul_left c hN
    have hc1 := Nat.mul_le_mul_left c (show 1 ≤ s by omega)
    have hy : c * (y + 1) = c * y + c := Nat.mul_succ c y
    have hr : (12 * c + 600) * (s + q + u + w + x + y) = 12 * (c * s) + 12 * (c * q) +
        12 * (c * u) + 12 * (c * w) + 12 * (c * x) + 12 * (c * y) + 600 * (s + q + u + w + x + y) := by ring
    omega
  refine .mono_const (.of_body hP (Ends.mono ?_ htime fun _ h => h)) hc
  rw [← frame_append_zeros [(p.L : ℤ), p.m, p.N, p.D, aX, aY, b0] 26]
  unfold sharedPBody
  light_piece (sharedA_spec std C hmL hd pre.space pre.ten μ) with ⟨locA, μA⟩ ⟨⟨rA, hlocA⟩, hA⟩
  obtain rfl : locA = _ := hlocA; dsimp only at hA
  light_piece (sharedB_spec std C hmL hd pre.space pre.ten μA rA) with ⟨locB, μB⟩ ⟨⟨rB, hlocB⟩, hB⟩
  obtain rfl : locB = _ := hlocB; dsimp only at hB
  have low : ∀ x < b0, μB x = μ x := fun x hx => by
    rw [hB.same x (Or.inl (by omega)), hA.same x (Or.inl (by omega))]
  have hVB' : 7 ^ (p.L + 1) * max V 0 ≤ lim.word := by
    rcases le_total V 0 with h | h
    · rw [max_eq_right h, mul_zero]; exact le_trans (by norm_num) std.const_le
    · rw [max_eq_left h]; exact pre.seven
  have tb : SharedTables p b0 μB := .of_parts hA hB
  have hsizes := p.sizes hmL; have hTw := Par.ten_T_le pre.ten
  have hsp := pre.space; have hXle := pre.belowX; have hYle := pre.belowY
  have hC : Ends lim P d sharedCP ⟨frame (sharedLocB p aX aY b0 rB), μB⟩
      (2 * (c * (p.nB * (encWorkP p.L p.m + bandArrayShape p) + 1)) + 236) fun σ' =>
      SharedReadyP p hmL aX aY b0 X Y σ'.mem ∧ SameOutside μB σ'.mem b0 (p.sharedEnd b0 - b0) := by
    unfold sharedCP
    refine Ends.next 13 ((sharedBands_spec std hmL hsp μB rB tb).mono le_rfl ?_); rintro _ rfl
    unfold sharedLocB
    light_set (p.aENCB b0 : ℕ); light_set (p.aARR b0 : ℕ)
    light_set (p.aZS b0 : ℕ); light_set (p.sharedEnd b0 : ℕ)
    have preA : BandsPre lim p μB (p.bandsArgs b0 (p.aPHI b0) (p.aENCA b0)) Spec.phiFlat (max V 0) :=
      tb.bandsPre hsp (le_max_right V 0) hVB' tb.phi (coef_le := by omega) (le_enc := le_rfl) (enc_le := by omega)
    light_call (hBL p hmL _ aX μB X (max V 0) preA (pre.matX.congr_below low hXle)
      (hXle.trans (show b0 ≤ p.aENCA b0 by omega))
      (fun i j => (pre.absX i j).trans (le_max_left _ _))) with rEncA μEncA ⟨sA, fEncA⟩
    have lowEncA : ∀ x < p.aENCA b0, μEncA x = μB x := fun x hx => fEncA x (Or.inl hx)
    have tbEncA : SharedTables p b0 μEncA := tb.congr fun x _ hx => lowEncA x hx
    have hYle' : aY + ThreeSumApsp.D p.m * p.N ≤ p.aENCA b0 := le_trans hYle (by omega)
    have preB : BandsPre lim p μEncA (p.bandsArgs b0 (p.aPSI b0) (p.aENCB b0)) Spec.psiFlat (max V 0) :=
      tbEncA.bandsPre hsp (le_max_right V 0) hVB' tbEncA.psi (coef_le := by omega)
        (le_enc := by omega) (enc_le := by omega)
    light_call (hBR p hmL _ aY μEncA Y (max V 0) preB ((pre.matY.congr_below low hYle).congr_below lowEncA hYle')
      (hYle.trans (show b0 ≤ p.aENCB b0 by omega))
      (fun i j => (pre.absY i j).trans (le_max_left _ _))) with rEncB μEncB ⟨sB, fEncB⟩
    refine (storeLocals_spec hw (base := b0) _ (by simp) _ 0 μEncB (by simp; omega)).mono
      (by simp; omega) ?_
    rintro ⟨_, μDir⟩ ⟨sdir, fDir⟩
    dsimp only [Par.bandsArgs] at fEncA fEncB sA sB ⊢
    have fDir' : SameOutside μEncB μDir b0 31 := by simpa using fDir
    have above : ∀ x, p.aP3 b0 ≤ x → μDir x = μEncB x := fun x hx => fDir' x (Or.inr (by omega))
    refine ⟨{ tb.congr fun x h1 h2 => by rw [above x h1, fEncB x (Or.inl (by omega)), fEncA x (Or.inl h2)] with
      dir := by simpa [SegN, dirList, Par.aDIR] using sdir
      encA := fun β hβ => (sA β hβ).congr fun i hi => by
        have := Nat.mul_add_lt_mul hβ (show i < p.T from hi)
        rw [above _ (by omega), fEncB _ (Or.inl (by omega))]
      encB := fun β hβ => (sB β hβ).congr fun i hi => above _ (by omega) },
      fun x hx => by rw [fDir' x (by omega), fEncB x (by omega), fEncA x (by omega)]⟩
  exact hC.mono (by omega) fun _ ⟨hR, hf⟩ =>
    ⟨hR, fun x hx => by rw [hf x hx, hB.same x (by omega), hA.same x (by omega)]⟩

end Light.Sec2
