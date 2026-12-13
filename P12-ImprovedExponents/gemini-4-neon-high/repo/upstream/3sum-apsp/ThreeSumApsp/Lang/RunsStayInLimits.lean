module

public import ThreeSumApsp.Lang.Syntax
public import ThreeSumApsp.Util.List
public import Mathlib.Tactic.SplitIfs

public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

private theorem abs_update_le {f : ℕ → ℤ} {B v : ℤ} (hf : ∀ y, |f y| ≤ B) (hv : |v| ≤ B)
    (x y : ℕ) : |Function.update f x v y| ≤ B := by
  rw [Function.update_apply]; split_ifs; exacts [hv, hf y]

theorem Expr.abs_val_le {σ : State} (hσ : σ.Bounded lim) :
    ∀ e : Expr, e.Safe lim σ → |e.val σ| ≤ lim.word
  | .const n, h => by rwa [Expr.val, abs_of_nonneg (Int.natCast_nonneg n)]
  | .var x, _ => hσ.1 x
  | .op _ _ _, h => h.2.2
  | .load _, _ => hσ.2 _

theorem bounded_frame {args : List ℤ} {μ : ℕ → ℤ} (hargs : ∀ v ∈ args, |v| ≤ lim.word)
    (hμ : ∀ a, |μ a| ≤ lim.word) : State.Bounded lim ⟨frame args, μ⟩ :=
  ⟨ThreeSumApsp.AbsLe.abs_getD_le ((abs_nonneg _).trans (hμ 0)) hargs, hμ⟩

theorem bounded_callFrame {σ : State} (hσ : σ.Bounded lim) (args : List Expr)
    (ha : ∀ e ∈ args, e.Safe lim σ) : State.Bounded lim ⟨frame (args.map (·.val σ)), σ.mem⟩ :=
  bounded_frame (fun _ hv => let ⟨e, he, h⟩ := List.mem_map.1 hv; h ▸ Expr.abs_val_le hσ e (ha e he)) hσ.2

theorem Exec.bounded {s : Stmt} {σ σ' : State} {c : ℕ} (h : Exec lim P d s σ σ' c)
    (hσ : σ.Bounded lim) : σ'.Bounded lim := by
  induction h with
  | skip | whileFalse _ _ => exact hσ
  | set hs => exact ⟨abs_update_le hσ.1 (Expr.abs_val_le hσ _ hs) _, hσ.2⟩
  | store _ he _ => exact ⟨hσ.1, abs_update_le hσ.2 (Expr.abs_val_le hσ _ he) _⟩
  | seq _ _ ih₁ ih₂ | whileTrue _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hσ)
  | iteTrue _ _ _ ih | iteFalse _ _ _ ih => exact ih hσ
  | call ha _ _ _ ih => exact ⟨abs_update_le hσ.1 ((ih (bounded_callFrame hσ _ ha)).1 0) _, (ih (bounded_callFrame hσ _ ha)).2⟩

theorem Exec.mem_outside {s : Stmt} {σ σ' : State} {c : ℕ} (h : Exec lim P d s σ σ' c) (a : ℕ)
    (ha : lim.space ≤ a) : σ'.mem a = σ.mem a := by
  induction h with
  | skip | set _ | whileFalse _ _ => rfl
  | store _ _ haddr => obtain ⟨_, _⟩ := haddr; exact Function.update_of_ne (by omega) _ _
  | seq _ _ ih₁ ih₂ | whileTrue _ _ _ _ ih₁ ih₂ => rw [ih₂, ih₁]
  | iteTrue _ _ _ ih | iteFalse _ _ _ ih | call _ _ _ _ ih => exact ih

end Light
