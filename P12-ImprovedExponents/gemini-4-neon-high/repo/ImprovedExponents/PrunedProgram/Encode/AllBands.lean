module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Encode.AllBands
public import ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Contract
public import ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Meaning
public import ImprovedExponents.PrunedProgram.Encode.Recursion
public import ImprovedExponents.PrunedProgram.Procs
import all ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Contract
import all ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Meaning

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec ImprovedExponents

open private scrSize_le pow_of_seg from ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Contract
open private encIdx_eq_computeEncoding EncodePre.of_seg
  from ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Meaning

def encodeBandsPBody : Stmt :=
  .for Bands.BandNo (v Bands.NumBands) (
    .call pBandArray [v Bands.Levels, v Bands.Size, v Bands.Rows, v Bands.Cols, v Bands.NumBlocks,
      v Bands.Width, v Bands.Cells, v Bands.BandNo, v Bands.Side, v Bands.Source, v Bands.StepRow,
      v Bands.StepCol, v Bands.MaskTable, v Bands.Digits3, v Bands.Digits4, v Bands.Arr] Bands.Res ;;
    .call Proc.encodeP [v Bands.Levels, v Bands.Size, v Bands.Arr,
      v Bands.Enc +' v Bands.BandNo *' v Bands.Leaves, v Bands.Scratch, v Bands.Table, v Bands.Pow7,
      v Bands.Pow10] Bands.Res)

private theorem encodeP_entry {lim : Limits} {P : Program} {n Lmax j src dst scr tab p7 p10 d : ℕ}
    {μ : ℕ → ℤ} {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)
    {T : List ℤ} (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) (std : Std lim)
    (hS : P[pEncStep]? = some encStepBody)
    (hE : P[Proc.encodeP]? = some (encodePBody pEncStep Proc.encodeP))
    (hd : d + (n + 1) ≤ lim.depth) (hpl : EncodePlaces lim n Lmax src dst scr tab p7 p10 μ)
    (htab : Seg μ tab T) (A : (Fin n → α) → ℤ) (hsrc : Seg μ src (arrStr e A)) {V : ℤ}
    (hV : ∀ u, |A u| ≤ V) (hVB : 7 ^ (n + 1) * V ≤ lim.word) (hj : (j : ℤ) ≤ lim.word) :
    Meets lim P Proc.encodeP d [n, j, src, dst, scr, tab, p7, p10] μ (cEncP * encWorkP n j)
      fun _ μ' => SegOn j μ' dst (computeEncoding coef n A) ∧
        SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n) := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV fun _ => e.symm 0)
  have hVB' : ((7 ^ n : ℕ) : ℤ) * V ≤ lim.word := le_trans (by
    push_cast; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hV0) hVB
  have hscr := scrSize_le n
  have pre := EncodePre.of_seg (hpl.layout std) (length_arrStr e A) hsrc
    (fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact abs_le.1 (hV _))
    hT htab hc (pow_of_seg hpl.hp7 hpl.n_le) (pow_of_seg hpl.hp10 hpl.n_le) hVB'
  refine .of_body hE ((encodeP_spec hS hE (by omega) hj pre).mono le_rfl fun σ' h => ⟨fun τ hτ => ?_,
    h.2.mono fun x hx => by omega⟩)
  rw [h.1 τ hτ, encIdx_eq_computeEncoding e coef hcoef n A (fun i hi => getD_arrStr_of_lt e A hi)
    (codeT_lt τ)]; exact congrArg _ (decodeStr_codeStr termEquiv τ)

private theorem encodeBandsP_proc {lim : Limits} {P : Program} {p : Par} {x : BandsArgs}
    {coefs : List ℤ} {V : ℤ} {μ : ℕ → ℤ} (std : Std lim)
    (hP : P[Proc.encodeBandsP]? = some encodeBandsPBody)
    {d side aA sI sK cB cE : ℕ} {A : ℕ → List ℤ} {E : ℕ → Leaf p.L → ℤ}
    (pre : BandsPre lim p μ x coefs V) (hd : d < lim.depth)
    (HB : ∀ β < p.nB, ∀ μ' : ℕ → ℤ, Kept μ μ' x.enc →
      Meets lim P pBandArray (d + 1)
        [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, β, side, aA, sI, sK, x.mask, x.dig3, x.dig4, x.arr]
        μ' (cB * bandArrayShape p) fun _ μ'' =>
          Seg μ'' x.arr (A β) ∧ SameOutside μ' μ'' x.arr p.S7)
    (HE : ∀ β < p.nB, ∀ μ' : ℕ → ℤ, Kept μ μ' x.enc → Seg μ' x.arr (A β) →
      Meets lim P Proc.encodeP (d + 1)
        [p.L, p.m, x.arr, (x.enc + β * p.T : ℕ), x.zs, x.tab, x.p7, x.p10] μ'
        (cE * encWorkP p.L p.m) fun _ μ'' => SegOn p.m μ'' (x.enc + β * p.T) (E β) ∧
          SameOutside2 μ' μ'' (x.enc + β * p.T) (10 ^ p.L) x.zs (7 ^ p.L)) :
    Meets lim P Proc.encodeBandsP d (x.vals p side aA sI sK) μ
      ((cB + cE + 51) * (p.nB * (encWorkP p.L p.m + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, SegOn p.m μ' (x.enc + β * p.T) (E β)) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc) := by
  have htime : p.nB * (cB * bandArrayShape p + cE * encWorkP p.L p.m + 51) + 6
      ≤ (cB + cE + 51) * (p.nB * (encWorkP p.L p.m + bandArrayShape p) + 1) := by
    have hW : 1 ≤ encWorkP p.L p.m :=
      (Nat.one_le_pow _ _ (by norm_num)).trans (pow_seven_le_encWorkP p.L p.m)
    have hfifty : p.nB * 51 ≤ p.nB * (51 * encWorkP p.L p.m) := Nat.mul_le_mul_left _ (by omega)
    generalize encWorkP p.L p.m = W at hW hfifty ⊢; generalize bandArrayShape p = B at *
    have h1 : p.nB * (cB * B + cE * W + 51) + 6 = p.nB * (cB * B) + p.nB * (cE * W) + p.nB * 51 + 6 := by ring
    have h2 : (cB + cE + 51) * (p.nB * (W + B) + 1) = p.nB * (cB * B) + p.nB * (cE * W) + p.nB * (51 * W)
        + (p.nB * (cB * W) + p.nB * ((cE + 51) * B) + (cB + cE + 51)) := by ring
    omega
  refine .of_body hP (Ends.mono (T := p.nB * (cB * bandArrayShape p + cE * encWorkP p.L p.m + 51) + 6)
    ?_ htime fun _ h => h)
  light_facts pre std
  have hT : p.T = 10 ^ p.L := rfl; have hS7 : p.S7 = 7 ^ p.L := rfl
  have hnB : p.nB ≤ p.nB * p.T := Nat.le_mul_of_pos_right _ p.one_le_T
  refine Ends.forShape
    (fun β r μ' => ⟨frame [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, p.T, p.nB, side, aA, sI, sK,
      x.mask, x.dig3, x.dig4, x.arr, x.zs, x.tab, x.p7, x.p10, x.enc, β, r], μ'⟩)
    (fun β μ' => (∀ β' < β, SegOn p.m μ' (x.enc + β' * p.T) (E β')) ∧
      SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc))
    p.nB (cB * bandArrayShape p + cE * encWorkP p.L p.m + 43) 0
    ⟨fun _ h => absurd h (by omega), .refl⟩
    ?round (fun _ _ h => h) (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
  rintro β r μ' hβ ⟨hdone, same⟩
  have hβT : β * p.T + p.T ≤ p.nB * p.T := Nat.mul_add_le_mul hβ le_rfl
  light_call (HB β hβ μ' (by light_keep)) with r₁ μ₁ ⟨hA, same₁⟩
  light_call (HE β hβ μ₁ (by light_keep) hA) with r₂ μ₂ ⟨hEβ, same₂⟩
  refine ⟨r₂, μ₂, rfl, fun β' hβ' => ?_, by light_keep⟩
  rcases Nat.lt_or_ge β' β with h | h
  · have hβ'T : β' * p.T + p.T ≤ β * p.T := Nat.mul_add_le_mul h le_rfl
    exact (hdone β' h).keep
  · obtain rfl : β' = β := by omega
    exact hEβ

def EncodeBandsLSpecP (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (x : BandsArgs) (aX : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ) (V : ℤ),
    BandsPre lim p μ x Spec.phiFlat V → MatAt μ aX X → aX + p.N * p.D ≤ x.enc →
    (∀ i j, |X i j| ≤ V) →
    ∀ d, d + (p.L + 2) ≤ lim.depth → Meets lim P Proc.encodeBandsP d (x.vals p 0 aX p.D 1) μ
      (c * (p.nB * (encWorkP p.L p.m + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, SegOn p.m μ' (x.enc + β * p.T)
          (encodingL (bandArrayL (Spec.stdLayout hmL) X β))) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc)

theorem encodeBandsPL_entry {lim : Limits} {P : Program} (std : Std lim)
    (hP : P[Proc.encodeBandsP]? = some encodeBandsPBody)
    (hS : P[pEncStep]? = some encStepBody)
    (hE : P[Proc.encodeP]? = some (encodePBody pEncStep Proc.encodeP))
    {cB c : ℕ} (hB : BandArrayLSpec lim P cB) (hc : cB + cEncP + 51 ≤ c) :
    EncodeBandsLSpecP lim P c := by
  intro p hmL x aX μ X V pre hM hMle hV d hd; light_facts pre std
  refine .mono_const (encodeBandsP_proc std hP pre (by omega)
    (A := fun β => Spec.arrL (bandArrayL (Spec.stdLayout hmL) X β))
    (E := fun β => encodingL (bandArrayL (Spec.stdLayout hmL) X β))
    (fun β hβ μ' hlow => by
      simpa using hB p hmL β aX x.mask x.dig3 x.dig4 x.arr μ' X (by omega)
        (hM.congr_below hlow hMle) (by omega) ((pre.tables.congr_below hlow).mono (by omega)) hβ _ (by omega))
    fun β hβ μ' hlow hA => computeEncoding_phi _ ▸ encodeP_entry leftEquiv phi (by decide) (by decide)
      phiFlat_spec std hS hE (by omega) (pre.encodePlaces hβ hlow)
      (pre.coef.congr fun i hi => hlow _ (by have := Spec.length_phiFlat; omega))
      _ hA (abs_bandArrayL_le (Spec.stdLayout hmL) pre.V_nonneg hV β) pre.word (by omega)) hc

def EncodeBandsRSpecP (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (x : BandsArgs) (aY : ℕ) (μ : ℕ → ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ),
    BandsPre lim p μ x Spec.psiFlat V → MatAt μ aY Y → aY + p.D * p.N ≤ x.enc →
    (∀ i j, |Y i j| ≤ V) →
    ∀ d, d + (p.L + 2) ≤ lim.depth → Meets lim P Proc.encodeBandsP d (x.vals p 1 aY 1 p.N) μ
      (c * (p.nB * (encWorkP p.L p.m + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, SegOn p.m μ' (x.enc + β * p.T)
          (encodingR (bandArrayR (Spec.stdLayout hmL) Y β))) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc)

theorem encodeBandsPR_entry {lim : Limits} {P : Program} (std : Std lim)
    (hP : P[Proc.encodeBandsP]? = some encodeBandsPBody)
    (hS : P[pEncStep]? = some encStepBody)
    (hE : P[Proc.encodeP]? = some (encodePBody pEncStep Proc.encodeP))
    {cB c : ℕ} (hB : BandArrayRSpec lim P cB) (hc : cB + cEncP + 51 ≤ c) :
    EncodeBandsRSpecP lim P c := by
  intro p hmL x aY μ Y V pre hM hMle hV d hd; light_facts pre std
  refine .mono_const (encodeBandsP_proc std hP pre (by omega)
    (A := fun β => Spec.arrR (bandArrayR (Spec.stdLayout hmL) Y β))
    (E := fun β => encodingR (bandArrayR (Spec.stdLayout hmL) Y β))
    (fun β hβ μ' hlow => by
      simpa using hB p hmL β aY x.mask x.dig3 x.dig4 x.arr μ' Y (by omega)
        (hM.congr_below hlow hMle) (by omega) ((pre.tables.congr_below hlow).mono (by omega)) hβ _ (by omega))
    fun β hβ μ' hlow hA => computeEncoding_psi _ ▸ encodeP_entry rightEquiv psi (by decide) (by decide)
      psiFlat_spec std hS hE (by omega) (pre.encodePlaces hβ hlow)
      (pre.coef.congr fun i hi => hlow _ (by have := Spec.length_psiFlat; omega))
      _ hA (abs_bandArrayR_le (Spec.stdLayout hmL) pre.V_nonneg hV β) pre.word (by omega)) hc

end Light.Sec2
