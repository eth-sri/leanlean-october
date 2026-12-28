module

public import Chazelle.Core.RestoreNodeEndMath
public import Chazelle.Core.RestoreWitness

/-!
# WP-E, the search: a failed end test in offsets

`end_gend`: the test at the host position `E_M` of a node chord end strictly inside the stretch
(offset `d + t`), in the direction of the other end `O`, arrived at `F` and failed `CountOK`.
With `α = off n g kF`: `α ≥ 0`, an `α` in the open stretch is the offset of `O` (arrival), the
good vertex (offset `x`) satisfies `sideInArc (d + t) α x ↔ sE` (prune), and for every integer
offset `u < L` the host-key test `κ(u) ∈ (kE, kF)` is `sideInArc (d + t) α u` (rotation).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Visibility (rayPt)
open Chazelle.Geometry (lerp)
open WalkEmbed (off off_nonneg off_lt off_key off_key')

variable {a b σ T ai bi aj bj tO t L₀ tF tx' : ℝ} {u pO d pF x px' : ℕ} {R c ex : Set Point}

variable {M : Model} {Cα : Chain} {g g' L : ℕ}

/-- Rotation of a host-key interval test at an integer offset of the stretch. -/
theorem rot_u (hS : Stretch M Cα g g' L) (ha0 : 0 ≤ a) (han : a < M.W.n) (hb0 : 0 ≤ b)
    (hbn : b < M.W.n) (hu : u < L) :
    sideInArc a b (((g + u) % M.W.n : ℕ)) ↔
      sideInArc (off M.W.n g a) (off M.W.n g b) u := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hx0 : 0 ≤ (((g + u) % M.W.n : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [sideInArc_rot hg0 (by exact_mod_cast hS.hg) ha0 han hb0 hbn hx0 (by exact_mod_cast Nat.mod_lt _ (by have := hS.hg; omega))]
  have h := off_key (d := u) hS.hg (by have := hS.hLn; omega) le_rfl zero_lt_one
  grind

theorem ray_ne' {z : Point} (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T) : z ≠ rayPt z σ T := by
  intro h
  have := congrArg Prod.fst h
  rw [Chazelle.Visibility.rayPt_fst] at this
  rcases hσ with rfl | rfl <;> linarith

/-- **A failed end test, in offsets.** -/
theorem end_gend (hS : Stretch M Cα g g' L) (hGα : WalkAx Cα.model) (hM : WalkAx M)
    {S : Set (Set Point)} (hfin : S.Finite) (hne : S.Nonempty)
 (hAi : M.IsArc S R ai bi) (hAj : M.IsArc S R aj bj)
    (hij : ai ≠ aj)
    -- the node chord and its other end in the piece chain's walk
 (hc : c ∈ Cα.model.Adm)
    (hO : Cα.model.W.SideAttach c pO tO)
    -- the end, at offset `d + t` of the stretch
 (hd : d < L) (ht0 : 0 ≤ t) (ht1 : t < 1)
 (hσ : σ = 1 ∨ σ = -1) (hL₀ : 0 < L₀)
    (hceq : c = Chazelle.segment (M.W.sidePt ((g + d) % M.W.n) t)
      (rayPt (M.W.sidePt ((g + d) % M.W.n) t) σ L₀))
    (hoO : rayPt (M.W.sidePt ((g + d) % M.W.n) t) σ L₀ = Cα.model.W.sidePt pO tO)
    (hkopen : ∀ s ∈ Ioo (0 : ℝ) 1, lerp (M.W.sidePt ((g + d) % M.W.n) t)
      (rayPt (M.W.sidePt ((g + d) % M.W.n) t) σ L₀) s ∈ Cα.dom)
    (hsetD : ∀ x ∈ Cα.set, x ∉ M.D)
    -- the test
 (hT : 0 < T)
    (hdom : ∀ s, 0 < s → s < T → rayPt (M.W.sidePt ((g + d) % M.W.n) t) σ s ∈ M.D)
    (hfar : M.W.sidePt pF tF = rayPt (M.W.sidePt ((g + d) % M.W.n) t) σ T)
    (hea : chordOf (M.W.sidePt ((g + d) % M.W.n) t) σ T ∈ M.Adm)
    (hEA : M.W.SideAttach (chordOf (M.W.sidePt ((g + d) % M.W.n) t) σ T) ((g + d) % M.W.n) t)
    (hFA : M.W.SideAttach (chordOf (M.W.sidePt ((g + d) % M.W.n) t) σ T) pF tF)
    (hka : sideInArc ai bi (((g + d) % M.W.n : ℕ) + t))
    (hbad : ¬ CountOK M S R (((g + d) % M.W.n : ℕ) + t) (pF + tF))
    -- the good vertex at offset `x`
 (hex : ex ∈ M.Adm) (hx : x < L)
    (hX : M.W.SideAttach ex ((g + x) % M.W.n) 0) (hX' : M.W.SideAttach ex px' tx')
    (hXX' : M.W.sidePt ((g + x) % M.W.n) 0 ≠ M.W.sidePt px' tx')
    (hkx : ClosedArc ai bi (((g + x) % M.W.n : ℕ) + 0)) (hkx' : ClosedArc aj bj (px' + tx'))
    (hgood : CountOK M S R (((g + x) % M.W.n : ℕ) + 0) (px' + tx'))
    (hxa : (((g + x) % M.W.n : ℕ) : ℝ) + 0 ≠ ((g + d) % M.W.n : ℕ) + t)
    (hxa' : (((g + x) % M.W.n : ℕ) : ℝ) + 0 ≠ pF + tF) :
    0 ≤ off M.W.n g (pF + tF) ∧
      (0 < off M.W.n g (pF + tF) → off M.W.n g (pF + tF) < L →
        off M.W.n g (pF + tF) = off Cα.model.W.n g' (pO + tO)) ∧
      (sideInArc ((d : ℝ) + t) (off M.W.n g (pF + tF)) (x : ℝ) ↔
        (aj = ((g + d) % M.W.n : ℕ) + t ∨
          sideInArc ((((g + d) % M.W.n : ℕ) : ℝ) + t) (pF + tF) aj)) ∧
      ∀ u : ℕ, u < L →
        (sideInArc ((((g + d) % M.W.n : ℕ) : ℝ) + t) (pF + tF) (((g + u) % M.W.n : ℕ) : ℝ) ↔
          sideInArc ((d : ℝ) + t) (off M.W.n g (pF + tF)) (u : ℝ)) := by
  obtain ⟨h0, harr⟩ := arrival_off hS hGα hc hO (hS.memM hd ht0 ht1) hσ hL₀ hceq hoO hkopen hsetD hT hdom hfar hFA
  have hpr := prune_side hM hfin hne hAi hAj hij hea hEA hFA
    (by rw [hfar]; exact ray_ne' hσ hT) hka hex hX hX' hXX' hkx hkx' hgood hbad hxa hxa'
  obtain ⟨hkE0, hkEn⟩ := key_range hEA
  obtain ⟨hkF0, hkFn⟩ := key_range hFA
  refine ⟨h0, harr, ?_, fun u hu => ?_⟩
  · have hr := rot_u hS hkE0 hkEn hkF0 hkFn hx
    rw [endM_off hS hd ht0 ht1] at hr
    rw [← hr]
    rw [add_zero] at hpr
    exact hpr
  · have hr := rot_u hS hkE0 hkEn hkF0 hkFn hu
    rw [endM_off hS hd ht0 ht1] at hr
    exact hr
