module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Setup
public import ThreeSumApsp.Programs.Sec4.Theorem30.Time

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

structure RatParams where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  m₀ : ℕ
  hb : 1 ≤ b
  hq : 1 ≤ q
  hc : 10 * b < a
  hp : 1 ≤ p
  hθ : 10 * p < 9 * q
  hm₀ : 1 ≤ m₀

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

def RatParams.L (G : RatParams) (m : ℕ) : ℕ := (G.a * m + G.b - 1) / G.b
def RatParams.t (G : RatParams) (m : ℕ) : ℕ := (G.p * m + G.q - 1) / G.q

theorem RatParams.ten_le_L (G : RatParams) (m : ℕ) : 10 * m ≤ G.L m := by
  rw [RatParams.L, Nat.le_div_iff_mul_le G.hb]; have : 10 * m * G.b ≤ G.a * m := by have := Nat.mul_le_mul_right m G.hc.le; linarith
  have := G.hb; omega

theorem RatParams.t_le (G : RatParams) (m : ℕ) : G.t m ≤ m := by
  rw [RatParams.t, Nat.div_le_iff_le_mul_add_pred G.hq]; have : G.p * m ≤ G.q * m := Nat.mul_le_mul_right m (by have := G.hθ; omega)
  have := G.hq; omega

theorem RatParams.am_le (G : RatParams) (m : ℕ) : G.a * m ≤ G.b * G.L m := by
  have hb := G.hb; have := Nat.div_add_mod (G.a * m + G.b - 1) G.b; have := Nat.mod_lt (G.a * m + G.b - 1) hb
  unfold RatParams.L; omega

theorem RatParams.pm_le (G : RatParams) (m : ℕ) : G.p * m ≤ G.q * m :=
  Nat.mul_le_mul_right _ (by have := G.hθ; omega)

def parOf (G : RatParams) (N D₀ : ℕ) : Sec2.Par := ⟨G.L (logFour D₀), logFour D₀, N⟩
def switchOf31 (G : RatParams) (D₀ : ℕ) : ℕ := G.t (logFour D₀)
abbrev RatParams.Hyp (G : RatParams) (N D₀ : ℕ) : Prop := Hyp30 (parOf G N D₀) (switchOf31 G D₀)
noncomputable abbrev RatParams.preCost (G : RatParams) (N D₀ : ℕ) : ℝ := cost8 (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) N
noncomputable abbrev RatParams.queryCost (G : RatParams) (D₀ : ℕ) : ℝ := costQuery (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀)
abbrev RatParams.blockEnd (G : RatParams) (N D₀ fr : ℕ) : ℕ := top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)
def structEnd (G : RatParams) (N D₀ fr : ℕ) : ℕ := if logFour D₀ < G.m₀ then fr + 3 else top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)

theorem structEnd_small (h : logFour D₀ < G.m₀) (N fr : ℕ) : structEnd G N D₀ fr = fr + 3 := if_pos h
theorem structEnd_large (h : G.m₀ ≤ logFour D₀) (N fr : ℕ) : structEnd G N D₀ fr = G.blockEnd N D₀ fr := if_neg (not_lt.2 h)
theorem add_three_le_blockAt (N D₀ fr : ℕ) : fr + 3 ≤ blockAt N D₀ fr := by unfold blockAt; omega
theorem RatParams.blockAt_lt_blockEnd (G : RatParams) (N D₀ fr : ℕ) : blockAt N D₀ fr < G.blockEnd N D₀ fr := base_lt_top _ _ _

theorem RatParams.scratch_in_block (G : RatParams) (N D₀ fr : ℕ) :
    blockAt N D₀ fr ≤ aWD (parOf G N D₀) (blockAt N D₀ fr) ∧
      aWD (parOf G N D₀) (blockAt N D₀ fr) + (3 * (parOf G N D₀).L + (parOf G N D₀).m) ≤ G.blockEnd N D₀ fr :=
  Sec4.scratch_in_block _ _ _

theorem add_three_le_structEnd (G : RatParams) (N D₀ fr : ℕ) : fr + 3 ≤ structEnd G N D₀ fr := by
  have := add_three_le_blockAt N D₀ fr; have := base_lt_top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)
  unfold structEnd; split_ifs <;> omega

theorem logFour_le_levels (G : RatParams) (N D₀ : ℕ) : (parOf G N D₀).m ≤ (parOf G N D₀).L := by
  have := G.ten_le_L (logFour D₀); change logFour D₀ ≤ G.L (logFour D₀); omega

structure Lim31 (lim : Limits) (G : RatParams) (N D₀ fr : ℕ) (U : ℤ) : Prop where
  std : Std lim
  space : structEnd G N D₀ fr ≤ lim.space
  pow : ((4 ^ logFour D₀ : ℕ) : ℤ) ≤ lim.word
  mword : ((G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q : ℕ) : ℤ) ≤ lim.word
  m0word : (G.m₀ : ℤ) ≤ lim.word
  ip : (D₀ : ℤ) * (U * U) ≤ lim.word
  large : G.m₀ ≤ logFour D₀ → Lim30 lim (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) U

theorem Lim31.wordL (h : Lim31 lim G N D₀ fr U) : ((G.a * logFour D₀ + G.b : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega : G.a * logFour D₀ + G.b ≤ _)) h.mword

theorem Lim31.wordT (h : Lim31 lim G N D₀ fr U) : ((G.p * logFour D₀ + G.q : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega : G.p * logFour D₀ + G.q ≤ _)) h.mword

structure Input31 (lim : Limits) (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (U : ℤ) : Prop where
  one_le_D : 1 ≤ D₀
  one_le_N : 1 ≤ N
  lim : Lim31 lim G N D₀ fr U
  absX : ∀ i j, |X i j| ≤ U
  absY : ∀ i j, |Y i j| ≤ U
  belowX : aX + N * D₀ ≤ fr
  belowY : aY + D₀ * N ≤ fr

theorem Input31.zero_le_U (h : Input31 lim G X Y aX aY fr U) : 0 ≤ U :=
  le_trans (abs_nonneg _) (h.absX ⟨0, h.one_le_N⟩ ⟨0, h.one_le_D⟩)

def tQuery31 (G : RatParams) (D₀ : ℕ) : ℕ :=
  (if logFour D₀ < G.m₀ then tIpAt D₀ else tQueryAt (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀)) + 20

def tCeilMul (a m : ℕ) : ℕ := 20 * (a * m) + 40

def CeilMulSpec (lim : Limits) (P : Program) (pn a b : ℕ) : Prop :=
  ∀ (m : ℕ) (μ : ℕ → ℤ), ((a * m + b : ℕ) : ℤ) ≤ lim.word → ∀ d, d ≤ lim.depth →
    Meets lim P pn d [m] μ (tCeilMul a m) fun r μ' => r = ((a * m + b - 1) / b : ℕ) ∧ μ' = μ

namespace Pre31
abbrev Size : ℕ := 0
abbrev Dim : ℕ := 1
abbrev MatX : ℕ := 2
abbrev MatY : ℕ := 3
abbrev Free : ℕ := 4
abbrev Log : ℕ := 5
abbrev Padded : ℕ := 6
abbrev Levels : ℕ := 7
abbrev Switch : ℕ := 8
abbrev PadX : ℕ := 9
abbrev PadY : ℕ := 10
abbrev Block : ℕ := 11
abbrev Res : ℕ := 12
abbrev Area : ℕ := 13
end Pre31

def prePad31 : Stmt :=
  .set 6 (M (v 4 +' k 2)) ;; .call Proc.levels31 [v 5] 7 ;; .call Proc.switch31 [v 5] 8 ;;
  .set 9 (v 4 +' k 3) ;; .set 13 (v 0 *' v 6) ;; .set 10 (v 9 +' v 13) ;; .set 11 (v 10 +' v 13) ;;
  .call Proc.padX [v 0, v 1, v 6, v 2, v 9] 12 ;; .call Proc.copy [v 3, v 10, v 1 *' v 0] 12 ;;
  .call Proc.fill [v 10 +' v 1 *' v 0, (v 6 -' v 1) *' v 0, k 0] 12

def tPre31 (c : ℕ) (G : RatParams) (N D₀ : ℕ) : ℕ :=
  tLog4 (logFour D₀) + 30 +
    if logFour D₀ < G.m₀ then 0 else
      tCeilMul G.a (logFour D₀) + tCeilMul G.p (logFour D₀) + tPadX N (D (logFour D₀))
        + tCopy (D₀ * N) + tFill ((D (logFour D₀) - D₀) * N) + tPreCore c (parOf G N D₀) (switchOf31 G D₀) + 120

end Light.Sec4
