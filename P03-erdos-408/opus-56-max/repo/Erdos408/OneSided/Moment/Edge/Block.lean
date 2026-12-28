module

public import Erdos408.OneSided.Model
public import Erdos408.OneSided.Moment.Edge.Lattice
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Field.ZMod

/-!
# Lattice blocks in the root box

PD §4, "The lattice box and the clean signed norm", at a real root. The positions `z` of the
root box have `τ(z) ∈ [1/16, 16]`.

* Cells: `rootCell H r z = ⌊(z₂/τ(z))/H⌋` with `H = d₀ Y`. Since
  `z'₂/τ(z') - z₂/τ(z) = det(z, z')/(τ(z) τ(z'))`, an edge only joins nearby cells.
* Line tuples: `lineKey D z = ([z]_p)_{p ∣ D}`. For primitive `z, z'` and squarefree `D`,
  `lineKey D z = lineKey D z'` if and only if `D ∣ det(z, z')` (`lineKey_eq_iff`).
* `kerLe_shiftKernel_of_box`: the kernel
  `[z good] [D ∣ det(z, z')] [cell z' = cell z + δ] e(ϑ det(z, z')/D)` is block diagonal in the
  line tuple and the cell. In a block with a good source `z₀`, the lattice coordinates of M5
  (`exists_lattice_box`) embed the block into a box `|m₁| ≤ A'`, `|m₂| ≤ B'`, and turn
  `det(z, z')/D` into the determinant of the coordinates. Hence the kernel has the norm of the
  determinant matrix `e(ϑ (m₁ m₂' - m₂ m₁'))` on such boxes.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Finset

/-- `det(z, z') = z₁ z'₂ - z₂ z'₁`. -/
def zdet (z z' : ℤ × ℤ)  := z.1 * z'.2 - z.2 * z'.1

/-- The ratio `τ(w_z)/τ(z)` tested at a position. -/
def posRatio (r) (z)  := tau r (complement z) / tau r z

/-- The pad part of test (i): `‖l D ρ‖ > Y^{-0.7}` for `1 ≤ l ≤ Y^{0.2}`. -/
def GoodPad (Y) (D : ℕ) (ρ)  :=
  ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) → Y ^ (-(7 / 10 : ℝ)) < circleDist (l * D * ρ)

/-- The cell index `⌊(z₂/τ(z))/H⌋`. -/
def rootCell (H r) (z)  := ⌊ z.2 / tau r z / H⌋

/-- The line tuple `([z]_p)_{p ∣ D}`. -/
def lineKey (D : ℕ) (z)  := fun p => if p ∈ D.primeFactors then lineOf p z else 0

/-- The box `|m₁| ≤ A`, `|m₂| ≤ B`. -/
def intBox (A B : ℕ)  := Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B

section
variable {U V u v r : ℝ}

/-! ### Geometry of the root box -/

/-- Positions of the root box with `U ≤ u ≤ 16U` have `τ(z) ∈ [1/16, 16]`. -/
theorem tau_mem_of_mem_rootPositions (hU : 0 < U) (hUu : U ≤ u)
    (hu : u ≤ 16 * U) {z } (hz : z ∈ rootPositions U V u v r) :
    1 / 16 ≤ tau r z ∧ tau r z ≤ 16 := by
  unfold rootPositions at hz
  rw [mem_filter] at hz
  obtain ⟨-, -, h1, h2, -⟩ := hz
  constructor
  · nlinarith
  nlinarith

/-- Positions of the root box are primitive. -/
theorem gcd_eq_one_of_mem_rootPositions {z }
    (hz : z ∈ rootPositions U V u v r) : Int.gcd z.1 z.2 = 1 := by
  unfold rootPositions at hz
  grind

end

/-- `z'₂/τ(z') - z₂/τ(z) = det(z, z')/(τ(z) τ(z'))`. -/
theorem div_tau_sub_div_tau (r) {z z' } (hz : tau r z ≠ 0) (hz' : tau r z' ≠ 0) :
    z'.2 / tau r z' - z.2 / tau r z = zdet z z' / (tau r z * tau r z') := by
  rw [div_sub_div _ _ hz' hz, mul_comm (tau r z') (tau r z)]
  congr 1
  unfold zdet tau
  push_cast
  ring

/-- With `det(z₀, w) = 1`, every `v` is `det(v, w) z₀ + det(z₀, v) w`. -/
theorem eq_zdet_smul_add {z₀ w } (h : zdet z₀ w = 1) (v) :
    v = (zdet v w * z₀.1 + zdet z₀ v * w.1, zdet v w * z₀.2 + zdet z₀ v * w.2) := by
  unfold zdet at *
  grind

/-! ### Line tuples -/

/-- For a prime `p` and primitive `z, z'`, `[z]_p = [z']_p` iff `p ∣ det(z, z')`. -/
theorem lineOf_eq_iff {p } (hp : p.Prime) {z z' } (hz : Int.gcd z.1 z.2 = 1)
    (hz' : Int.gcd z'.1 z'.2 = 1) : lineOf p z = lineOf p z' ↔ (p : ℤ) ∣ zdet z z' := by
  have hfact : Fact p.Prime := ⟨hp⟩
  -- a primitive vector is nonzero modulo `p`
  have hprim : ∀ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 → (w.1 : ZMod p) = 0 → (w.2 : ZMod p) ≠ 0 := by
    intro w hw h1 h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    have := Int.dvd_gcd h1 h2
    rw [hw] at this
    have hp1 := hp.one_lt
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos (by exact_mod_cast this)
    omega
  have hlt : ∀ w : ℤ × ℤ, (w.1 : ZMod p) ≠ 0 → lineOf p w < p := fun w hw => by
    simp only [lineOf, hw, ↓reduceIte]
    exact ZMod.val_lt _
  have heq : ∀ w : ℤ × ℤ, (w.1 : ZMod p) = 0 → lineOf p w = p := fun w hw => by
    simp only [lineOf, hw, ↓reduceIte]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [zdet, Int.cast_sub, Int.cast_mul]
  by_cases h1 : (z.1 : ZMod p) = 0 <;> by_cases h1' : (z'.1 : ZMod p) = 0
  · grind
  · grind
  · grind
  · simp only [lineOf, h1, h1', ↓reduceIte]
    constructor
    · intro h
      have h' := ZMod.val_injective p h
      grind
    grind

/-- For squarefree `D` and primitive `z, z'`, the line tuples agree iff `D ∣ det(z, z')`. -/
theorem lineKey_eq_iff {D } (hD : Squarefree D) {z z' } (hz : Int.gcd z.1 z.2 = 1)
    (hz' : Int.gcd z'.1 z'.2 = 1) : lineKey D z = lineKey D z' ↔ (D : ℤ) ∣ zdet z z' := by
  constructor
  · intro h
    -- every prime factor of `D` divides the determinant, and `D` is their product
    have := Finset.prod_primes_dvd (zdet z z').natAbs
      (fun p hpD => (Nat.prime_of_mem_primeFactors hpD).prime) (show ∀ p ∈ D.primeFactors, p ∣ (zdet z z').natAbs by
          intro p hpD
          have hl := congrFun h p
          simp only [lineKey, hpD, ↓reduceIte] at hl
          exact Int.ofNat_dvd_left.1 ((lineOf_eq_iff (Nat.prime_of_mem_primeFactors hpD) hz hz').1 hl))
    rw [Nat.prod_primeFactors_of_squarefree hD] at this
    exact Int.ofNat_dvd_left.2 this
  · intro h
    funext p
    unfold lineKey
    split_ifs with hpD
    · exact (lineOf_eq_iff (Nat.prime_of_mem_primeFactors hpD) hz hz').2
        ((Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hpD)).trans h)
    · rfl

/-! ### The block bound -/

/-- The lattice constant `c₀ = 256 · 2561` of a block. -/
def latConst : ℝ := 655616

section
variable {z₀ w : ℤ × ℤ} (h : zdet z₀ w = 1)
include h

/-- The Plücker identity `det(z, z') = det(z, w) det(z₀, z') - det(z₀, z) det(z', w)` when
`det(z₀, w) = 1`. -/
theorem zdet_eq_of_zdet_eq_one (z z') :
    zdet z z' = zdet z w * zdet z₀ z' - zdet z₀ z * zdet z' w := by
  unfold zdet at *
  grind

/-- A position is determined by `det(v, w)` and `det(z₀, v)` when `det(z₀, w) = 1`. -/
theorem eq_of_zdet_eq {v v' }
    (h₁ : zdet v w = zdet v' w) (h₂ : zdet z₀ v = zdet z₀ v') : v = v' := by
  calc v = _ :=
        eq_zdet_smul_add h v
    _ = _ := by
        grind
    _ = v' := (eq_zdet_smul_add h v').symm

end

open scoped Classical in
/-- The positions of a lattice block around `z₀`: the line tuple of `z₀`, in the cell of `z₀` or
in the cell shifted by `δ`. -/
def blockSet (U V u v r H : ℝ) (D : ℕ) (δ : ℤ) (z₀ : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (rootPositions U V u v r).filter fun y => lineKey D y = lineKey D z₀ ∧
    (rootCell H r y = rootCell H r z₀ ∨ rootCell H r y = rootCell H r z₀ + δ)

open scoped Classical in
/-- Membership in a lattice block. -/
theorem mem_blockSet {U V u v r H } {D } {δ } {z₀ y } :
    y ∈ blockSet U V u v r H D δ z₀ ↔ y ∈ rootPositions U V u v r ∧ lineKey D y = lineKey D z₀ ∧
      (rootCell H r y = rootCell H r z₀ ∨ rootCell H r y = rootCell H r z₀ + δ) := by
  unfold blockSet
  exact mem_filter

/-- `|⌊a⌋ - ⌊b⌋| ≤ n` gives `|a - b| < n + 1`. -/
private theorem abs_sub_lt_of_floor {a b : ℝ} {n } (h : |⌊a⌋ - ⌊b⌋| ≤ n) :
    |a - b| < n + 1 := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  have h' : |(⌊a⌋ - ⌊b⌋ : ℝ)| ≤ n := by exact_mod_cast h
  grind

open scoped Classical in
/-- **The lattice blocks** (PD `mem:lattice-shape` and the tensor step): for `|δ| ≤ 2560`, the
kernel `[z good] [D ∣ det(z, z')] [cell z' = cell z + δ] e(ϑ det(z, z')/D)` on the root box has
norm at most `n`, whenever the determinant matrix `e(ϑ (m₁ m₂' - m₂ m₁'))` has norm at most `n`
on every box with sides `A' B' ≤ 6 c₀² Y` and `A', B' ≤ Y^{0.9}`. -/
theorem kerLe_shiftKernel_of_box {Y d₀ U V u v r ϑ n : ℝ} {D : ℕ} {δ : ℤ} (hδ : |δ| ≤ 2560)
    (hY : 1 ≤ Y) (hYc : 8 * latConst ≤ Y ^ (1 / 10 : ℝ)) (hd₀ : 0 < d₀) (hD : d₀ ≤ D)
    (hDsq : Squarefree D) (hU : 0 < U) (hUu : U ≤ u) (hu : u ≤ 16 * U) (hn : 0 ≤ n)
    (hbox : ∀ A' B' : ℕ, (A' : ℝ) * B' ≤ 6 * latConst ^ 2 * Y → (A' : ℝ) ≤ Y ^ (9 / 10 : ℝ) →
      (B' : ℝ) ≤ Y ^ (9 / 10 : ℝ) →
      KerLe (intBox A' B') (intBox A' B') (fun m m' => ephase (ϑ * (m.1 * m'.2 - m.2 * m'.1))) n) :
    KerLe (rootPositions U V u v r) (rootPositions U V u v r)
      (fun z z' => if GoodPad Y D (posRatio r z) ∧ (D : ℤ) ∣ zdet z z' ∧
          rootCell (d₀ * Y) r z' = rootCell (d₀ * Y) r z + δ then
        ephase (ϑ * (zdet z z' / D : ℤ)) else 0) n := by
  set H := d₀ * Y with hH
  refine KerLe.block (fun z => (lineKey D z, rootCell H r z))
    (fun z' => (lineKey D z', rootCell H r z' - δ)) ?_ ?_
  · -- the kernel joins equal line tuples, and cells shifted by `δ`
    intro z hz z' hz' hne
    grind [lineKey_eq_iff, gcd_eq_one_of_mem_rootPositions]
  · rintro ⟨kk, c⟩
    by_cases hex : ∃ z₀ ∈ (rootPositions U V u v r).filter
        (fun z => (lineKey D z, rootCell H r z) = (kk, c)), GoodPad Y D (posRatio r z₀)
    · obtain ⟨z₀, hz₀, hg₀⟩ := hex
      rw [mem_filter, Prod.mk.injEq] at hz₀
      obtain ⟨A', B', emb, hAB, hA, hB, hinj, hmap, hdet⟩ :=
        show ∃ (A' B' : ℕ) (emb : ℤ × ℤ → ℤ × ℤ), (A' : ℝ) * B' ≤ 6 * latConst ^ 2 * Y ∧ (A' : ℝ) ≤ Y ^ (9 / 10 : ℝ) ∧ (B' : ℝ) ≤ Y ^ (9 / 10 : ℝ) ∧ Set.InjOn emb (blockSet U V u v r (d₀ * Y) D δ z₀) ∧ (∀ y ∈ blockSet U V u v r (d₀ * Y) D δ z₀, emb y ∈ intBox A' B') ∧ ∀ z ∈ blockSet U V u v r (d₀ * Y) D δ z₀, ∀ z' ∈ blockSet U V u v r (d₀ * Y) D δ z₀, zdet z z' = D * ((emb z).1 * (emb z').2 - (emb z).2 * (emb z').1) by
            have hz₀ := hz₀.1
            set H := d₀ * Y with hH
            have hH0 : 0 < H := by positivity
            have hD0 := hd₀.trans_le hD
            set w₀ := complement z₀ with hw₀
            have hdet1 : zdet z₀ w₀ = 1 := show zdet z₀ (complement z₀) = 1 by
                have h := Int.gcd_eq_gcd_ab z₀.1 z₀.2
                rw [gcd_eq_one_of_mem_rootPositions hz₀] at h
                simp only [zdet, complement]
                grind
            obtain ⟨hτ₀1, hτ₀2⟩ := tau_mem_of_mem_rootPositions hU hUu hu hz₀
            set τ₀ := tau r z₀ with hτ₀
            have hτ₀pos : 0 < τ₀ := by linarith
            set α := (D : ℝ) * posRatio r z₀ with hα
            obtain ⟨h₁, l₁, h₂, l₂, hdetL, A', B', hAB, hA, hB, hreg⟩ :=
              exists_lattice_box (c := latConst) hY (by norm_num [latConst]) hYc (show ∀ l : ℕ, 1 ≤ l → l ≤ Y ^ (1 / 5) → Y ^ (-(7 / 10)) < circleDist (l * α) from fun l hl hlY => by
                rw [hα, ← mul_assoc]
                exact hg₀ l hl hlY)
            set hc : ℤ × ℤ → ℤ := fun v => zdet v w₀ with hhc
            set lc : ℤ × ℤ → ℤ := fun v => zdet z₀ v / D with hlc
            refine ⟨A', B', fun v => (hc v * l₂ - lc v * h₂, h₁ * lc v - l₁ * hc v), hAB, hA, hB, ?_⟩
            set T := blockSet U V u v r (d₀ * Y) D δ z₀ with hT
            have hTdvd : ∀ v ∈ T, zdet z₀ v = D * lc v := by
              intro v hv
              rw [hT, mem_blockSet] at hv
              exact (Int.mul_ediv_cancel' ((lineKey_eq_iff hDsq (gcd_eq_one_of_mem_rootPositions hz₀)
                    (gcd_eq_one_of_mem_rootPositions hv.1)).1 hv.2.1.symm)).symm
            have hTh : ∀ v ∈ T, |(hc v) + lc v * α| ≤ latConst := by
              intro v hv
              rw [(show ∀ v ∈ T, hc v + lc v * α = tau r v / τ₀ by
                  intro v hv
                  have hv' := eq_zdet_smul_add hdet1 v
                  rw [hTdvd v hv] at hv'
                  have h1 : (v.1 : ℝ) = hc v * z₀.1 + D * lc v * w₀.1 := by
                    have := congrArg Prod.fst hv'
                    exact_mod_cast this
                  have h2 : (v.2 : ℝ) = hc v * z₀.2 + D * lc v * w₀.2 := by
                    have := congrArg Prod.snd hv'
                    exact_mod_cast this
                  have htv : tau r v = hc v * τ₀ + D * lc v * tau r w₀ := by
                    simp only [tau, hτ₀]
                    grind
                  rw [htv, hα, posRatio, ← hτ₀, ← hw₀]
                  field_simp) v hv]
              obtain ⟨hτ1, hτ2⟩ := tau_mem_of_mem_rootPositions hU hUu hu (mem_blockSet.1 hv).1
              rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < tau r v), abs_of_pos hτ₀pos,
                div_le_iff₀ hτ₀pos]
              unfold latConst
              nlinarith
            refine ⟨fun v hv v' hv' he => ?_, fun v hv => ?_, fun z hz z' hz' => ?_⟩
            · -- the coordinates determine the position
              simp only [Prod.mk.injEq] at he
              have e1 : hc v = hc v' := by
                grind
              grind [eq_of_zdet_eq]
            · -- the coordinates lie in the box
              obtain ⟨h1, h2⟩ := hreg _ _ ((show ∀ v ∈ T, |(lc v : ℝ)| ≤ latConst * Y by
                  intro v hv
                  have hv' := mem_blockSet.1 hv
                  obtain ⟨hτ1, hτ2⟩ := tau_mem_of_mem_rootPositions hU hUu hu hv'.1
                  have hτv : 0 < tau r v := by linarith
                  have hab := abs_sub_lt_of_floor (show |rootCell H r v - rootCell H r z₀| ≤ (2560 : ℤ) by
                      rcases hv'.2.2 with h | h
                      · grind
                      grind)
                  rw [← sub_div, abs_div, abs_of_pos hH0, div_lt_iff₀ hH0, div_tau_sub_div_tau r hτ₀pos.ne' hτv.ne', abs_div,
                    abs_of_pos (mul_pos hτ₀pos hτv), div_lt_iff₀ (mul_pos hτ₀pos hτv), show (zdet z₀ v : ℝ) = D * lc v by exact_mod_cast hTdvd v hv, abs_mul, abs_of_pos hD0] at hab
                  have : (D : ℝ) * |(lc v : ℝ)| ≤ D * (latConst * Y) := by
                    have h1 : (D : ℝ) * |(lc v : ℝ)| < ((2560 : ℤ) + 1) * H * 256 := by
                      have : ((2560 : ℤ) + 1) * H * (τ₀ * tau r v) ≤ ((2560 : ℤ) + 1) * H * 256 :=
                        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
                      linarith
                    have h2 : ((2560 : ℤ) + 1) * H * 256 ≤ D * (latConst * Y) := by
                      rw [hH]
                      unfold latConst
                      push_cast
                      nlinarith
                    linarith
                  exact le_of_mul_le_mul_left this hD0) v hv) (hTh v hv)
              exact mem_product.2 ⟨mem_Icc.2 (abs_le.1 h1), mem_Icc.2 (abs_le.1 h2)⟩
            grind [zdet_eq_of_zdet_eq_one]
      -- the source and target sets lie in the block of `z₀`
      have hsrc : (rootPositions U V u v r).filter
          (fun z => (lineKey D z, rootCell H r z) = (kk, c)) ⊆
          blockSet U V u v r (d₀ * Y) D δ z₀ := by
        grind [mem_blockSet]
      have htgt : (rootPositions U V u v r).filter
          (fun z' => (lineKey D z', rootCell H r z' - δ) = (kk, c)) ⊆
          blockSet U V u v r (d₀ * Y) D δ z₀ := by
        grind [mem_blockSet]
      refine (((hbox A' B' hAB hA hB).comp_embed (hinj.mono hsrc) (hinj.mono htgt)
                (fun z hz => hmap z (hsrc hz)) (fun z hz => hmap z (htgt hz))).mul_diag (φ := fun z => if GoodPad Y D (posRatio r z) then 1 else 0)
            (φ' := fun _ => 1) (fun z _ => by split_ifs <;> simp) (fun _ _ => by simp)).congr fun z hz z' hz' => ?_
      have hzb := hsrc hz
      have hzb' := htgt hz'
      rw [mem_filter, Prod.mk.injEq] at hz hz'
      simp only [show (D : ℤ) ∣ zdet z z' by grind [lineKey_eq_iff, gcd_eq_one_of_mem_rootPositions], show rootCell H r z' = rootCell H r z + δ by omega, and_true, mul_one]
      split_ifs with hg
      · rw [one_mul, show zdet z z' / D = (emb z).1 * (emb z').2 - (emb z).2 * (emb z').1 by
          rw [hdet z hzb z' hzb']
          exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (hd₀.trans_le hD).ne')]
        push_cast
        ring_nf
      simp
    · -- no good source: the block kernel vanishes
      push Not at hex
      refine ((kerLe_zero _ _).mono le_rfl hn).congr fun z hz z' _ => ?_
      grind
