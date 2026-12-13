module

public import ThreeSumApsp.Lang.Compiler.Cells

public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

variable {W F : ℕ}

private theorem _root_.Light.Expr.height_pos : ∀ e : Expr, 0 < e.height
  | .const _ | .var _ => by simp [Expr.height]
  | .op _ a _ => lt_of_lt_of_le a.height_pos (le_max_left _ _)
  | .load a => a.height_pos

private theorem straight_digitsCode (c : ℤ) : ∀ L : List ℕ, ∀ i ∈ digitsCode c L, Straight i
  | [] => by simp [digitsCode, Straight]
  | d :: L => by
    have := straight_digitsCode c L
    by_cases hd : d = 0 <;> simpa [digitsCode, hd, Straight, or_imp, forall_and] using this

private theorem effects_digitsCode {c : ℤ} (hc : cONE ≠ c) (L : List ℕ) (hL : ∀ d ∈ L, d < 2)
    (m : ℤ → BitVec W) (hone : m cONE = wd W 1) :
    effects (digitsCode c L) m c = wd W (Nat.ofDigits 2 L : ℕ) ∧
      AgreeOutside {c} m (effects (digitsCode c L) m) := by
  induction L with
  | nil =>
    rw [digitsCode, effects_cons, effects_nil,
      effect_sub c (wd_toInt (m c)).symm (wd_toInt (m c)).symm, sub_self]
    exact ⟨by simp, (AgreeOutside.refl {c} m).update rfl _⟩
  | cons d L ih =>
    obtain ⟨val, A⟩ := ih fun x hx => hL x (by simp [hx])
    rw [digitsCode, effects_append, effects_append, effects_cons, effects_nil, effect_add c val val]
    obtain rfl | rfl : d = 0 ∨ d = 1 := by have := hL d (by simp); omega
    · refine ⟨?_, A.update rfl _⟩
      rw [if_pos rfl, effects_nil, Function.update_self, Nat.ofDigits_cons]; congr 1; push_cast; ring
    · rw [if_neg one_ne_zero, effects_cons, effects_nil, effect_add c (Function.update_self _ _ _)
        ((Function.update_of_ne hc _ _).trans (A.read hc hone))]
      refine ⟨?_, (A.update rfl _).update rfl _⟩
      rw [Function.update_self, Nat.ofDigits_cons]; congr 1; push_cast; ring

theorem straight_compileExpr : ∀ (e : Expr) (k : ℕ), ∀ i ∈ compileExpr e k, Straight i
  | .const _, _ => straight_digitsCode _ _
  | .var _, _ => by simp [compileExpr, Straight]
  | .op o a b, k => List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨straight_compileExpr a k, straight_compileExpr b (k + 1)⟩, by cases o <;> simp [Op.instr, Straight]⟩
  | .load a, k => List.forall_mem_append.2 ⟨straight_compileExpr a k, by simp [Straight]⟩

variable {Z : Sizes W} {σ : State} {q : ℕ} {m : ℤ → BitVec W}

private theorem effects_compileExpr (I : Framed Z σ q m) (e : Expr) (k : ℕ) (hvars : e.vars ≤ Z.F)
    (hs : e.Safe Z.lim σ) (hT : k + e.height ≤ 2 * Z.F + 1) :
    effects (compileExpr e k) m (cT k) = wd W (e.val σ) ∧
      AgreeOutside (Temps k Z.F) m (effects (compileExpr e k) m) := by
  induction e generalizing k m with
  | const n =>
    obtain ⟨val, A⟩ := effects_digitsCode (c := cT k) (by cells) (Nat.digits 2 n)
      (fun _ hd => Nat.digits_lt_base (by norm_num) hd) m I.rel.one
    rw [Nat.ofDigits_digits] at val
    exact ⟨val, A.mono (Set.singleton_subset_iff.2 (by simp [Expr.height] at hT; cells))⟩
  | var x =>
    have hx : x < Z.F := hvars; have hN := Z.offsets_le; have hQ := I.high
    rw [compileExpr, effects_cons, effects_cons, effects_nil,
      effect_sub cADDR I.rel.fp (I.rel.pool (2 * x) (by omega)), cStack_sub,
      effect_load (cT k) (Function.update_self _ _ _) (Z.inRange_stack (by omega))]
    exact ⟨by rw [Function.update_self, Function.update_of_ne (by cells), I.rel.loc x hx, Expr.val],
      ((AgreeOutside.refl _ m).update (by cells) _).update (by simp [Expr.height] at hT; cells) _⟩
  | op o a b iha ihb =>
    have hha : a.height ≤ (Expr.op o a b).height := le_max_left _ _
    have hhb : b.height + 1 ≤ (Expr.op o a b).height := le_max_right _ _
    have hk : cT k ∈ Temps k Z.F := by have := a.height_pos; cells
    obtain ⟨hwa, hwb⟩ := max_le_iff.1 hvars; obtain ⟨hsa, hsb, -⟩ := hs
    obtain ⟨va, Aa⟩ := iha I k hwa hsa (by omega)
    obtain ⟨vb, Ab⟩ := ihb (I.same (Aa.mono temps_subset_scratch)) (k + 1) hwb hsb (by omega)
    let m₂ := effects (compileExpr b (k + 1)) (effects (compileExpr a k) m)
    have heff : effect (o.instr (cT k) (cT k) (cT (k + 1))) m₂ =
        Function.update m₂ (cT k) (wd W (o.eval (a.val σ) (b.val σ))) := by
      cases o; exacts [effect_add _ (Ab.read (by cells) va) vb,
        effect_sub _ (Ab.read (by cells) va) vb, effect_mul _ (Ab.read (by cells) va) vb]
    rw [compileExpr, effects_append, effects_append, effects_cons, effects_nil, heff]
    exact ⟨Function.update_self _ _ _, (Aa.trans (Ab.mono (by cells))).update hk _⟩
  | load a ih =>
    obtain ⟨hsa, haddr⟩ := hs
    obtain ⟨va, Aa⟩ := ih I k hvars hsa hT
    have hnonneg : 0 ≤ a.val σ := haddr.1
    rw [compileExpr, effects_append, effects_cons, effects_nil,
      effect_load (cT k) va (Z.inRange_addr haddr), Aa.cell (by cells), I.rel.read haddr]
    exact ⟨Function.update_self _ _ _, Aa.update (by have := a.height_pos; simp [Expr.height] at hT; cells) _⟩

theorem effects_compileExpr_of_width (I : Framed Z σ q m) (e : Expr) (k : ℕ) (hw : e.width ≤ Z.F)
    (hs : e.Safe Z.lim σ) (hk : k ≤ Z.F + 1) :
    effects (compileExpr e k) m (cT k) = wd W (e.val σ) ∧
      AgreeOutside (Temps k Z.F) m (effects (compileExpr e k) m) :=
  effects_compileExpr I e k (max_le_iff.1 hw).1 hs (by have := (max_le_iff.1 hw).2; omega)

end Light.Compiler
