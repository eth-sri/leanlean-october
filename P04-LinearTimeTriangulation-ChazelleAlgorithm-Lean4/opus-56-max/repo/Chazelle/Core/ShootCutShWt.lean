module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShK1R
public import Chazelle.Core.ShootCutGen
public import Chazelle.Core.ShootCutArc
public import Chazelle.Core.ShootCutValid

/-!
# WP-G, part 53: the length of a kind-1 piece

A kind-1 piece handed by the core covers `2^g` counted walk edges inside the subarc, so
`2^g` is at most the weight of the subarc, hence at most `γ` (`kind1_pw_le`).  This bounds the
size of the chain the ray-shooter queries.

* `KPath.mem`: every piece of a path of increasing unwrapped keys has unwrapped ends inside the
  range of the path.
-/

namespace Chazelle.Core

@[expose] public section

open Chazelle.Chain (sideInArc)

namespace ShootCut

variable {P : Polygon} {C : Chain} {m₀ m m' : ℕ → ℕ} {h γ A : ℕ} {s e : WPos} {ps : List Pc}
  {pc : Pc}

variable {M : Model} {Q : Polygon}

/-- **The unwrapped ends of a piece** of a path lie within the range of the path. -/
theorem KPath.mem {n : ℝ} : ∀ {V : ℝ} {ps : List Pc} {V' : ℝ}, KPath M Q n V ps V' →
    ∀ pc ∈ ps, ∃ U U₁ : ℝ, V ≤ U ∧ U < U₁ ∧ U₁ ≤ V' ∧ (∃ i : ℤ, U = M.key Q pc.s + i * n) ∧
      ∃ j : ℤ, U₁ = M.key Q pc.e + j * n
  | _, [], _, _, _, h => by grind
  | V, q :: qs, V', ⟨h1, V₁, h2, h3, h4⟩, pc, hpc => by
    rcases List.mem_cons.1 hpc with rfl | hpc
    · exact ⟨V, V₁, le_rfl, h2, h4.le, h1, h3⟩
    · obtain ⟨U⟩ := KPath.mem h4 pc hpc
      grind

section
variable (arc : ArcOK C P.sheared s e ps)
include arc

/-- **A kind-1 piece is no longer than the weight of the subarc.** -/
theorem kind1_pw_le
    (hs : 0 ≤ C.model.key P.sheared s ∧
      C.model.key P.sheared s < ((2 * C.m + 7 : ℕ)))
    (he : 0 ≤ C.model.key P.sheared e ∧
      C.model.key P.sheared e < ((2 * C.m + 7 : ℕ)))
 (hpc : pc ∈ ps) (hok : PcOK P C m₀ h γ pc) (hk : pc.kind = 1) :
    pc.pw ≤ C.model.arcWt (C.model.key P.sheared s)
      (C.model.key P.sheared e) := by
  obtain ⟨g, -, -, -, -, -, hpw, -, -, -, hs0, he0, h6, hee, hem, -⟩ :=
    hok.2.2.2.2.2.2 hk
  set_n
  set a := C.model.key P.sheared s with ha
  set b' := C.model.key P.sheared e with hb'
  set T := a + len n a b' with hT
  have hTA : T ≤ a + n := by grind [len]
  obtain ⟨U, U₁, hAU, hUU, hUT, ⟨i, hi⟩, ⟨j, hj⟩⟩ := KPath.mem arc.kp pc hpc
  have ke : C.model.key P.sheared pc.e = pc.s.edge + ((2 ^ g : ℕ)) := by
    rw [show pc.e = ⟨pc.e.edge, 0⟩ by rw [← he0], key_hgt0, hee]; grind
  rw [show C.model.key P.sheared pc.s = pc.s.edge by
      rw [show pc.s = ⟨pc.s.edge, 0⟩ by rw [← hs0]]; exact key_hgt0 _ _ _] at hi
  rw [ke] at hj
  replace hi : U = pc.s.edge + i * n := hi
  replace hj : U₁ = pc.s.edge + ((2 ^ g : ℕ)) + j * n := hj
  replace hAU : a ≤ U := hAU
  replace hUT : U₁ ≤ T := hUT
  set p₀ := pc.s.edge with hp₀
  have hpn : p₀ + ((2 ^ g : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (by omega)
  have hg0 : 0 < ((2 ^ g : ℕ) : ℝ) := by positivity
  -- the two unwrappings agree
  have hji : j = i := by
    have ec : ((j - i : ℤ)) = (j : ℝ) - i := by grind
    have b1 : j - i > -1 := by exact_mod_cast (show ((j - i : ℤ) : ℝ) > -1 by
                                   rw [ec]; by_contra hc; push Not at hc; nlinarith)
    have b2 : j - i < 1 := by exact_mod_cast (show ((j - i : ℤ) : ℝ) < 1 by
                                  rw [ec]; by_contra hc; push Not at hc; nlinarith)
    omega
  rw [hji] at hj
  -- the unwrapped start is a natural number
  have hi0 : 0 ≤ i := by
    have : (-1 : ℝ) < i := by
      by_contra hc; push Not at hc
      have : (i : ℝ) * n ≤ -n := by nlinarith
      grind
    have : (-1) < i := by exact_mod_cast this
    omega
  obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = i' := ⟨i.toNat, by omega⟩
  have hv : ((p₀ + i' * n : ℕ)) = U := by rw [hi]; push_cast; ring
  rw [hpw]
  obtain ⟨k⟩ := T_unw a b' n
  refine arcWt_ge C hs he ⟨0, by simp⟩ (by grind) hTA
    (v := p₀ + i' * n) ?_ ?_ (by grind) ?_
  · rw [Nat.add_mul_mod_self_right, auto Nat.mod_eq_of_lt]; omega
  · rw [Nat.add_mul_mod_self_right, auto Nat.mod_eq_of_lt]; omega
  grind

/-- **A kind-1 piece of a subarc of weight `≤ γ`** has at most `γ` edges. -/
theorem kind1_pw_le_γ
    (hsP : C.model.ProperPos P.sheared P.n s) (heP : C.model.ProperPos P.sheared P.n e)
    (hs1 : s.edge < 2 * C.m + 7) (he1 : e.edge < 2 * C.m + 7)
    (hwt : C.model.arcWt (C.model.key P.sheared s)
      (C.model.key P.sheared e) ≤ γ)
 (hpc : pc ∈ ps) (hok : PcOK P C m₀ h γ pc) (hk : pc.kind = 1) : pc.pw ≤ γ :=
  le_trans (kind1_pw_le arc (key_range hsP hs1) (key_range heP he1) hpc hok hk) hwt

end

/-- **The cost of a query** on a kind-1 piece: granularity `gg ≤ cutGran γ`, `M ≤ γ` edges. -/
theorem query_cost_le {κ gg M : ℕ} (hg : gg ≤ cutGran γ) (hM : M ≤ γ) :
    ⌈κ * (gg ^ ((1 : ℝ) / 3) * ((M : ℝ) + 1) ^ ((2 : ℝ) / 3) + 1)⌉₊ ≤
      κ * (rpowCeil (cutGran γ * (γ + 1) ^ 2) (1 / 3) + 1) := by
  have h1 : (gg * (M + 1) ^ 2) ^ ((1 : ℝ) / 3) ≤
      (((cutGran γ * (γ + 1) ^ 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    push_cast
    have b0 : (M : ℝ) ≤ γ := by exact_mod_cast hM
    exact mul_le_mul (by exact_mod_cast hg) (by apply pow_le_pow_left₀ (by positivity) (by linarith)) (by positivity) (by positivity)
  have h2 : (((cutGran γ * (γ + 1) ^ 2 : ℕ))) ^ ((1 : ℝ) / 3) ≤
      (rpowCeil (cutGran γ * (γ + 1) ^ 2) ((1 : ℝ) / 3) : ℝ) := Nat.le_ceil _
  rw [show gg ^ ((1 : ℝ) / 3) * (M + 1) ^ ((2 : ℝ) / 3) =
      (gg * ((M : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / 3) by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num]
  apply Nat.ceil_le.2
  push_cast
  exact auto mul_le_mul_of_nonneg_left _ (by positivity)

/-- **The query facts of a kind-1 piece**, read from the grade table in any memory `m'` agreeing
with `m` below the bound `A` of the table: its Lemma 3.6 structure, the chain of the structure
(whose point set is the piece), its granularity and its length. -/
theorem kind1_query {O : OracleIface}
 (hok : PcOK P C m h γ pc) (hk : pc.kind = 1)
    (hR : Robust A m fun m'' => GradeRaw O P m'' h A) (hm' : sameBelow A m' m) :
    pc.entry + 2 < A ∧ O.At P m' (m' (pc.entry + 2)) ∧
      (∃ Hs Cα, ChainDescAt m' (m' (m' (pc.entry + 2))) P.sheared Hs Cα ∧
        Cα.set = C.model.arcSet pc.s.edge ((pc.s.edge + pc.pw : ℕ))) ∧
      m' (m' (pc.entry + 2) + 2) ≤ cutGran γ ∧ m' (m' (m' (pc.entry + 2)) + 2) = pc.pw := by
  obtain ⟨-, Hs', Cα', -, hC', -, -, hset, -⟩ := kind1_facts hok hk hR hm' (le_refl A)
  obtain ⟨-, -, -, -, -, -, h1⟩ := hok
  obtain ⟨g, b, hg1, hgΛ, hb, hE, hpw, -, hbn, hgran, hs0, he0, -, hee, -⟩ := h1 hk
  obtain ⟨Hs, Cα, N, hC, -, -, -, -, -, hmC, -, -, hAt, hS0, -, hS2⟩ := (hR.transport hm').holds.2.2.2 g b (by
      have := (grade_low hR).1
      grind) hb
  obtain ⟨h2⟩ := auto grade_entry
  rw [show m' (m' (h + 2) + g) + 3 * b = pc.entry by
      grind [entryAddr]] at hC hAt hS0 hS2
  refine ⟨by omega, hAt, ⟨Hs', Cα', by rwa [hS0], ?_⟩,
    by omega, ?_⟩
  · rw [← hset, show pc.s = ⟨pc.s.edge, 0⟩ by rw [← hs0], show pc.e = ⟨pc.e.edge, 0⟩ by rw [← he0],
      key_hgt0, key_hgt0, hee, hpw]
  · rw [hS0, hC.2.2.2.1, show Cα.m = 2 ^ g by grind, hpw]
