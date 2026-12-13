module

public import ThreeSumApsp.Lang.Lib.Copy
public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace Proc
abbrev copy : ℕ := 58
abbrev fill : ℕ := 59
abbrev log4 : ℕ := 60
abbrev padX : ℕ := 62
abbrev ipAt : ℕ := 63
abbrev query31 : ℕ := 65
abbrev levels31 : ℕ := 72
abbrev switch31 : ℕ := 73
end Proc

def tCopy (n : ℕ) : ℕ := 16 * n + 6
def tFill (n : ℕ) : ℕ := 13 * n + 6
def tLog4 (m : ℕ) : ℕ := 20 * m + 20
def tPadX (N D' : ℕ) : ℕ := N * (16 * D' + 80) + 10
def tIpAt (D : ℕ) : ℕ := 40 * D + 20

def CopySpec (lim : Limits) (P : Program) : Prop :=
  ∀ (src dst n : ℕ) (μ : ℕ → ℤ), src + n ≤ lim.space → dst + n ≤ lim.space → n < lim.space →
      (src + n ≤ dst ∨ dst + n ≤ src) → ∀ d, d ≤ lim.depth →
    Meets lim P Proc.copy d [src, dst, n] μ (tCopy n) fun _ μ' =>
      (∀ i < n, μ' (dst + i) = μ (src + i)) ∧ SameOutside μ μ' dst n

def FillSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (dst n : ℕ) (x : ℤ) (μ : ℕ → ℤ), dst + n ≤ lim.space → n < lim.space → ∀ d, d ≤ lim.depth →
    Meets lim P Proc.fill d [dst, n, x] μ (tFill n) fun _ μ' =>
      (∀ i < n, μ' (dst + i) = x) ∧ SameOutside μ μ' dst n

def Log4Spec (lim : Limits) (P : Program) : Prop :=
  ∀ (D₀ a : ℕ) (μ : ℕ → ℤ), a < lim.space → ((4 ^ Nat.clog 4 D₀ : ℕ) : ℤ) ≤ lim.word →
      (Nat.clog 4 D₀ : ℤ) ≤ lim.word → ∀ d, d ≤ lim.depth →
    Meets lim P Proc.log4 d [D₀, a] μ (tLog4 (Nat.clog 4 D₀)) fun r μ' =>
      r = Nat.clog 4 D₀ ∧ μ' = Function.update μ a ((4 ^ Nat.clog 4 D₀ : ℕ) : ℤ)

def PadXSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (N D₀ D' aX aX' : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (μ : ℕ → ℤ), D₀ ≤ D' → 1 ≤ D' →
      MatAt μ aX X → aX + N * D₀ ≤ aX' → aX' + N * D' < lim.space → ∀ d, d + 1 ≤ lim.depth →
    Meets lim P Proc.padX d [N, D₀, D', aX, aX'] μ (tPadX N D') fun _ μ' =>
      MatAt μ' aX' (padInnerCols D' X) ∧ SameOutside μ μ' aX' (N * D')

def IpAtSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (N D₀ aX aY : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ) (I J : Fin N), 1 ≤ D₀ → MatAt μ aX X → MatAt μ aY Y → (∀ i j, |X i j| ≤ U) →
      (∀ i j, |Y i j| ≤ U) → aX + N * D₀ < lim.space → aY + D₀ * N < lim.space →
      (D₀ : ℤ) * (U * U) ≤ lim.word → ∀ d, d ≤ lim.depth →
    Meets lim P Proc.ipAt d [(I : ℕ), (J : ℕ), N, D₀, aX, aY] μ (tIpAt D₀) fun r μ' =>
      r = (X * Y) I J ∧ μ' = μ

theorem copy_ok {lim : Limits} {P : Program} (hP : P[Proc.copy]? = some copyBody) (hstd : Std lim) :
    CopySpec lim P := fun _ _ _ _ h1 h2 _ h4 _ _ => copy_meets hP hstd.space_le h1 h2 h4

theorem fill_ok {lim : Limits} {P : Program} (hP : P[Proc.fill]? = some fillBody) (hstd : Std lim) :
    FillSpec lim P := fun _ _ _ _ h1 _ _ _ =>
  (fill_meets hP hstd.space_le h1).mono le_rfl fun _ _ h => ⟨fun i hi => by have := h.1 i (by simpa using hi); simpa using this, h.2⟩

def log4Body : Stmt :=
  .set 2 (k 1) ;; .set 3 (k 0) ;;
  .while (v 2 <' v 0) (.set 2 (v 2 *' k 4) ;; .set 3 (v 3 +' k 1)) ;;
  .store (v 1) (v 2) ;; .set 0 (v 3)

theorem log4_meets {lim : Limits} {P : Program} (hP : P[Proc.log4]? = some log4Body) (hstd : Std lim) :
    Log4Spec lim P := by
  intro D₀ a μ ha hw hmw d _; refine ⟨log4Body, hP, ?_⟩
  have h100 := hstd.const_le
  obtain ⟨F, hF⟩ : ∃ F, F = 4 ^ Nat.clog 4 D₀ := ⟨_, rfl⟩
  have hge : D₀ ≤ F := hF ▸ Nat.le_pow_clog (by norm_num) D₀
  rw [← hF] at hw ⊢; unfold log4Body tLog4; light_set 1; light_set 0
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [D₀, a, ((4 ^ i : ℕ) : ℤ), i], μ⟩) (Nat.clog 4 D₀) rfl
    (fun i _ hi hσ => by
      subst hσ; have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
      have hpow : 4 ^ i * 4 ≤ F := by rw [hF, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hi
      rw [pow_succ]; generalize 4 ^ i = p at hlt hpow ⊢
      exact ⟨by light_side, by simp; omega, by light_side, by simp [update_frame_setLocal]⟩)
    (fun _ hσ => by
      subst hσ; rw [← hF]; refine ⟨by light_side, by simp; omega, ?_⟩
      light_store a F; light_set (Nat.clog 4 D₀ : ℤ); exact ⟨rfl, rfl⟩)
    (hT := le_rfl))

end Light.Sec4
