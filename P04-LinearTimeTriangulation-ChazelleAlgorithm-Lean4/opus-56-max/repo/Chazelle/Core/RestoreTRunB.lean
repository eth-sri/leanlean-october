module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTShot
public import Chazelle.Core.RestoreTShotMath

/-!
# WP-E, the candidate test on the RAM: runs with the oracle bands

The run steps of the candidate test (`RS`) stay in the bands `dBands` of the restoration.  The
shot calls the shooter, which writes in the caller's oracle bands `Bo`; `RSB B` is `RS` with the
relative frame of an arbitrary band set `B` (in the test, `dBands ∪ Bo`).

* `RSB.of_RS`, `RSB.seq`, `RSB.ifT`, `RSB.ifF`, `RSB.skip`, `RSB.mono`: the combinators.
* `KeyG.mono`, `XG.mono`: the operation contracts allow a larger cost bound.
* `shot_rsb`: the shot of the test (`shotListG gKey xcR sh RS0`) as a run step: the wrapper's
  postcondition, and the band `bRestore` below the shot block unchanged.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs ShotList ShotListG

variable {B Bs Bo : Finset ℕ} {s t e sh : Stmt} {K K' a b R : ℕ} {Q Q' E : Config → Prop}
  {M : Model} {kc xc : ℕ → ℕ → ℕ → ℕ → Stmt} {Bk Bx : ℕ → Bool}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **A run step in the bands `B`.** -/
def RSB (B : Finset ℕ) (P : Polygon) (W : ℕ) (c₀ : Config) (s : Stmt) (c : Config) (K : ℕ)
    (Q : Config → Prop) : Prop :=
  ∃ c' k, Exec P W s c c' k ∧ k ≤ K ∧ TInv W c₀ c' ∧ RF B (c₀.nreg ALLOC) c c' k ∧ Q c'

theorem RSB.of_RS (hB : dBands ⊆ B)
    (h : RS P W c₀ s c K Q) : RSB B P W c₀ s c K Q := by
  obtain_c_2
  grind [RSB, RF]

theorem RSB.mono
    (h : RSB B P W c₀ s c K Q) (hK : K ≤ K') (hQ : ∀ c', Q c' → Q' c') : RSB B P W c₀ s c K' Q' := by
  grind [RSB]

theorem RSB.seq {B : Finset ℕ} {s t : Stmt} {K₁ K₂ : ℕ} {Q₁ Q₂ : Config → Prop}
    (h₁ : RSB B P W c₀ s c K₁ Q₁)
    (h₂ : ∀ c₁, TInv W c₀ c₁ → c₁.nreg ALLOC ≤ c.nreg ALLOC + K₁ → Q₁ c₁ →
      RSB B P W c₀ t c₁ K₂ Q₂) : RSB B P W c₀ (.seq s t) c (K₁ + K₂) Q₂ := by
  obtain_c₁_2

theorem RSB.ifT
    (ht : c.nreg a < c.nreg b) (h : RSB B P W c₀ t c K Q) :
    RSB B P W c₀ (.ifLtN a b t e) c (K + 2) Q := by
  obtain_c_2
  exact_c_9

theorem RSB.ifF
    (ht : ¬ c.nreg a < c.nreg b) (h : RSB B P W c₀ e c K Q) :
    RSB B P W c₀ (.ifLtN a b t e) c (K + 2) Q := by
  obtain_c_2
  exact_c_10

theorem RSB.skip {B : Finset ℕ} {K : ℕ} {Q : Config → Prop} (hI : TInv W c₀ c) (hq : Q c) :
    RSB B P W c₀ .skip c K Q :=
  ⟨c, 0, .skip hI.hw, by omega, hI, RF.refl c 0, hq⟩

/-! ## Larger cost bounds -/

theorem KeyG.mono
    (h : KeyG P W M R E kc Bk K) (hK : K ≤ K') :
    KeyG P W M R E kc Bk K' := by
  intro a b d e ha hb hd he c hw hctx hx hxe hx0 hy hye hy0 hroom
  obtain ⟨c'⟩ := auto h a b d e ha hb hd he c
  grind

theorem XG.mono {Y : ℝ → Prop}
 (h : XG P W M R E Y xc Bx K)
    (hK : K ≤ K') : XG P W M R E Y xc Bx K' := by
  intro a b d e ha hb hd he c hw hctx hp1 he1 hp2 he2 hyy hY hroom
  obtain ⟨c'⟩ := auto h a b d e ha hb hd he c
  grind

/-! ## The shot -/

/-- The cost bound of the operations of the test's shot. -/
def shK : ℕ := 34000

attribute [grind =] shK

/-- **The shot of the candidate test** as a run step: the wrapper's postcondition; the band
`bRestore` below the shot block is unchanged. -/
theorem shot_rsb {N : NF} {X : MemCtx} {Ok : Polygon → Model → Prop}
 {F : ℕ → ℕ} (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
    (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ Bo) (hXl : X.CapLocal) (hB8 : bRestore ∉ Bo)
    (hBo : oracleBands ⊆ Bo) (hpre : ShotPreG X Ok RS0 P W M (TInv W c₀) (YR M) c)
    (hroom : c.nreg ALLOC + shotCostG (F (c.nreg 84007)) shK (c.nreg 84002) ≤ W) :
    RSB (dBands ∪ Bo) P W c₀ (shotListG gKey xcR sh RS0) c
      (shotCostG (F (c.nreg 84007)) shK (c.nreg 84002))
      (fun c' => ShotPost RS0 P c c' ∧ agreesOn q c' c, 80000 ≤ q → q < 84000) := by
  obtain ⟨c', k, ex, hk, hpost, fT⟩ := shotListG_execR hsh hBs hXl regsOK_RS0 (by rw [auto band8]; omega) hBo
    (stable_tinv hB8) (KeyG.mono (gKey_keyG hE) (by grind)) opW_BgK
    (XG.mono (xcR_xG hE) (by grind)) opW_BxR c hI.hw hpre hroom
  obtain ⟨r₁, rr₁, m₁, rm₁, o₁, a₁, b₁⟩ := fT
  have keep : agreesOn q c' c, 80000 ≤ q → q < 84000 := fun q h1 h2 =>
    r₁ q (by rw [auto band8]; omega) (by unfold ALLOC; omega) (by unfold RS0; omega)
  have hb8 : bRestore ∈ dBands := by decide
  have hblk : ∀ r, (RS0 ≤ r ∧ r < RS0 + 300) → bandOf r ∈ dBands ∪ Bo := by
    intro r h
    unfold RS0 at h
    refine Finset.mem_union_left _ ?_
    rw [auto band8]
    omega
  refine ⟨c', k, ex, hk, by
      refine ⟨ex.wb_right, fun q h1 h2 => by rwd [keep]; exact hI.hin q h1 h2,
        le_trans hI.hA a₁, fun a ha => by rw [m₁ a (by have := hI.hA; omega)]; exact hI.hm a ha,
        by rwd [keep]; exact hI.h20,
        by rwd [keep]; exact hI.h21,
        by rwd [keep]; exact hI.h22,
        by rwd [keep]; exact hI.h23⟩, ⟨fun r hr ha => r₁ r (fun h => hr (Finset.mem_union_right _ h)) ha
    fun h => hr (hblk r h),
    fun r hr => rr₁ r (fun h => hr (Finset.mem_union_right _ h)) fun h => hr (hblk r h),
    fun a ha => m₁ a (by have := hI.hA; omega), fun a ha => rm₁ a (by have := hI.hA; omega),
    o₁, a₁, b₁⟩, hpost, keep⟩
