module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts
public import ThreeSumApsp.Sec2.Theorem5.WordSize

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits}

namespace Bands

abbrev Levels : ℕ := 0
abbrev Size : ℕ := 1
abbrev Rows : ℕ := 2
abbrev Cols : ℕ := 3
abbrev NumBlocks : ℕ := 4
abbrev Width : ℕ := 5
abbrev Cells : ℕ := 6
abbrev Leaves : ℕ := 7
abbrev NumBands : ℕ := 8
abbrev Side : ℕ := 9
abbrev Source : ℕ := 10
abbrev StepRow : ℕ := 11
abbrev StepCol : ℕ := 12
abbrev MaskTable : ℕ := 13
abbrev Digits3 : ℕ := 14
abbrev Digits4 : ℕ := 15
abbrev Arr : ℕ := 16
abbrev Scratch : ℕ := 17
abbrev Table : ℕ := 18
abbrev Pow7 : ℕ := 19
abbrev Pow10 : ℕ := 20
abbrev Enc : ℕ := 21
abbrev BandNo : ℕ := 22
abbrev Res : ℕ := 23

end Bands

structure BandsArgs where
  (mask dig3 dig4 arr zs tab p7 p10 enc : ℕ)

@[simp] def BandsArgs.vals (x : BandsArgs) (p : Par) (side aA sI sK : ℕ) : List ℤ :=
  [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, p.T, p.nB, side, aA, sI, sK, x.mask, x.dig3, x.dig4,
    x.arr, x.zs, x.tab, x.p7, x.p10, x.enc]

structure BandsPre (lim : Limits) (p : Par) (μ : ℕ → ℤ) (x : BandsArgs) (coefs : List ℤ) (V : ℤ) :
    Prop where
  tables : BandTables p μ x.mask x.dig3 x.dig4 x.enc
  coef : Seg μ x.tab coefs
  coef_le : x.tab + 70 ≤ x.enc
  p7 : Seg μ x.p7 (powList 7 (p.L + 1))
  p7_le : x.p7 + (p.L + 1) ≤ x.enc
  p10 : Seg μ x.p10 (powList 10 (p.L + 1))
  p10_le : x.p10 + (p.L + 1) ≤ x.enc
  enc_le : x.enc + p.nB * p.T ≤ x.arr
  arr_le : x.arr + p.S7 ≤ x.zs
  zs_le : x.zs + p.S7 ≤ lim.space
  V_nonneg : 0 ≤ V
  word : 7 ^ (p.L + 1) * V ≤ lim.word

theorem BandTables.congr_below {p : Par} {μ μ' : ℕ → ℤ} {mask dig3 dig4 e : ℕ}
    (h : BandTables p μ mask dig3 dig4 e) (hlow : ∀ x < e, μ' x = μ x) :
    BandTables p μ' mask dig3 dig4 e where
  hmask := fun s hs => (h.hmask s hs).congr fun i hi => hlow _ (by
    have := Nat.mul_add_le_mul hs (le_refl p.L); have := h.mask_le; simp at hi; omega)
  hdig3 := fun I hI => (h.hdig3 I hI).congr fun i hi => hlow _ (by
    have := Nat.mul_add_le_mul hI (le_refl p.Lo); have := h.dig3_le; simp at hi; omega)
  hdig4 := fun x hx => (h.hdig4 x hx).congr fun i hi => hlow _ (by
    have := Nat.mul_add_le_mul hx (le_refl p.m); have := h.dig4_le; simp at hi; omega)
  mask_le := h.mask_le
  dig3_le := h.dig3_le
  dig4_le := h.dig4_le

theorem BandTables.mono {p : Par} {μ : ℕ → ℤ} {mask dig3 dig4 e e' : ℕ}
    (h : BandTables p μ mask dig3 dig4 e) (hle : e ≤ e') : BandTables p μ mask dig3 dig4 e' :=
  { h with mask_le := h.mask_le.trans hle, dig3_le := h.dig3_le.trans hle,
           dig4_le := h.dig4_le.trans hle }

theorem BandsPre.encodePlaces {p : Par} {x : BandsArgs} {coefs : List ℤ} {V : ℤ} {μ μ' : ℕ → ℤ}
    (pre : BandsPre lim p μ x coefs V) {β : ℕ} (hβ : β < p.nB) (hlow : ∀ b < x.enc, μ' b = μ b) :
    EncodePlaces lim p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 μ' := by
  light_facts pre
  exact
    { n_le := le_rfl
      hp7 := pre.p7.congr fun i hi => hlow _ (by simp at hi; omega)
      hp10 := pre.p10.congr fun i hi => hlow _ (by simp at hi; omega)
      tab_le := by omega, p7_le := by omega, p10_le := by omega
      dst_le := by
        have := Nat.mul_add_le_mul hβ (le_refl p.T)
        change x.enc + β * p.T + p.T ≤ x.arr; omega
      src_le := pre.arr_le, scr_le := pre.zs_le }

end Light.Sec2
