module

public import Chazelle.Auto
public import Chazelle.Core.RestoreDrvRound
public import Chazelle.Core.OutputWalk

/-!
# WP-E, part 12: the oracle costs are positive in the context of `RestoreSpec`

`oracle_pos`: from a configuration satisfying the precondition of `RestoreSpec`, the shooter and
the cutter can be run (virtually) on the subarc of the first walk edge, with the walk vertex `2`
as origin (not on that edge), so `1 ≤ F γ` and `1 ≤ G γ` (`shooter_cost_pos`,
`cutter_cost_pos`).  Also `one_le_gamma`: a semigranularity bound of a good model is positive.
-/

namespace Chazelle.Core.Restore

open Machine Programs
open Chazelle.Chain (sideInArc)
open Chazelle.Geometry (lerp)

@[expose] public section

variable {Q P : Polygon} {γ W b MD g : ℕ} {c : Config}

variable {M : Model}

/-- **A good model has a counted walk edge.** -/
theorem exists_counted (hG : M.GoodModel) : ∃ p, p < M.W.n ∧ M.counted p := by
  rcases hG with ⟨C, -, rfl⟩ | ⟨Q, hQ, rfl⟩
  · refine ⟨6, ?_, ?_⟩
    · show 6 < (C.sideWalk C.sideBeta).n
      rw [C.sideWalk_n]; omega
    · show 6 ≤ 6 ∧ 6 < 2 * C.m + 6
      have := C.one_le; omega
  · refine ⟨0, ?_, trivial⟩
    show 0 < Q.interiorWalk.n
    rw [OutWalk.walk_n]; have := Jordan.simple_three_le hQ; omega

/-- **A semigranularity bound of a chord family of a good model is positive.** -/
theorem one_le_gamma (hG : M.GoodModel) {S : Set (Set Point)}
    (hS : M.ChordFamily Q S) (h : M.Semigranular S γ) : 1 ≤ γ := by
  have hM := walkAx_of_goodModel hG
  obtain ⟨p₀, hp₀, hc₀⟩ := exists_counted hG
  by_contra hγ
  have hγ0 : γ = 0 := by omega
  subst hγ0
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hD : M.D ∈ M.regions ∅ := by
      show M.D ∈ Chazelle.Chain.regionsIn M.D ∅
      rw [Chazelle.Chain.regionsIn_empty hM.preconn hM.nonempty]; rfl
    have h1 := h M.D hD
    rw [Gran.weight_empty hM hD] at h1
    have : 1 ≤ M.size := by
      unfold Model.size
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [Set.ncard_eq_zero (hs := auto (Set.finite_lt_nat M.W.n).subset)] at h0
      exact auto (Set.eq_empty_iff_forall_notMem.1 h0) p₀
    omega
  · exact auto hM.not_semigranular_zero hS.2.1 hS.1

theorem key00 (Q : Polygon) : M.key Q ⟨0, 0⟩ = 0 := by simp [Model.key, Model.param]

theorem key10 (Q : Polygon) : M.key Q ⟨1, 0⟩ = 1 := by simp [Model.key, Model.param]

/-- The subarc from key `0` to key `1` meets at most one counted edge. -/
theorem arcWt01 (Q : Polygon) : M.arcWt (M.key Q ⟨0, 0⟩) (M.key Q ⟨1, 0⟩) ≤ 1 := by
  rw [key00, key10]
  calc _ ≤ ({0} : Set ℕ).ncard := by
        refine Set.ncard_le_ncard ?_ (Set.finite_singleton 0)
        rintro p ⟨-, -, t, ht0, ht1, hin⟩
        simp only [sideInArc, zero_lt_one, ite_true] at hin
        have : (p : ℝ) < 1 := by grind
        have : p < 1 := by exact_mod_cast this
        grind
    _ = 1 := Set.ncard_singleton 0

theorem properPos0 (Q : Polygon) (n : ℕ) (e : ℕ) : M.ProperPos Q n ⟨e, 0⟩ :=
  ⟨by simp [Model.param], by simp [Model.param], by simp⟩

/-- The points of the subarc from key `0` to key `1` lie on the segment of the first walk edge. -/
theorem arcSet01_sub {x : Point} (hn : 2 ≤ M.W.n)
    (hx : x ∈ M.arcSet 0 1) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = lerp (M.W.vtx 0) (M.W.vtx 1) s := by
  obtain ⟨p, t, hp, ht0, ht1, hk, rfl⟩ := hx
  have hwb : ∀ q, q + 1 < M.W.n → M.wb q = M.W.vtx (q + 1) := fun q hq => by
    show M.W.vtx ((q + 1) % M.W.n) = _; rw [Nat.mod_eq_of_lt hq]
  have hkey : p + t ≤ 1 := by
    grind [sideInArc]
  have hp1 : p ≤ 1 := by
    have : (p : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  rcases Nat.lt_or_ge p 1 with h0 | h1
  · grind [Model.wa]
  · have : p = 1 := by omega
    subst this
    grind [Model.wa]

/-- **The walk vertex `2` is not on the first walk edge** of a good model. -/
theorem vtx2_not_mem (hG : M.GoodModel) (Q : Polygon) :
    M.pos Q ⟨2, 0⟩ ∉ M.arcSet (M.key Q ⟨0, 0⟩) (M.key Q ⟨1, 0⟩) := by
  rw [key00, key10, show M.pos Q ⟨2, 0⟩ = M.W.vtx 2 by
      simp [Model.pos, Model.param, Geometry.lerp, Model.wa]]
  intro hx
  rcases hG with ⟨C, -, rfl⟩ | ⟨Q', hQ', rfl⟩
  · obtain ⟨s, hs0, hs1, he⟩ := arcSet01_sub (by grind [Polygon.n, Chain.sideWalk, Chain.model]) hx
    have e0 : C.model.W.vtx 0 = C.slitTop := rfl
    have e1 : C.model.W.vtx 1 = (-C.radius, C.radius) := rfl
    rw [show C.model.W.vtx 2 = (-C.radius, -C.radius) from rfl, e0, e1] at he
    have hy := congrArg Prod.snd he
    simp only [Geometry.lerp_snd, Chain.slitTop, sub_self, mul_zero, add_zero] at hy
    have := C.radius_pos
    linarith
  · have hsimp := (FactsInterior.interiorWalk_spec hQ').1
    have hn3 := Jordan.simple_three_le hsimp
    obtain ⟨s, hs0, hs1, he⟩ := arcSet01_sub (by grind [Polygon.interiorModel]) hx
    set W := Q'.interiorWalk with hWd
    have hv : ∀ q, q < W.n → W.sidePt q 0 = W.vtx q := fun q _ => by
      grind [Polygon.sidePt]
    rcases hs1.lt_or_eq with hs1 | rfl
    · have := auto FactsInterior.pos_unique hsimp (p := 2) (p' := 0)
        _ _ le_rfl _ hs0 hs1
        (by rwd [hv, ← show ∀ s : ℝ, lerp (W.vtx 0) (W.vtx 1) s = W.sidePt 0 s from fun s => by
                unfold Polygon.sidePt; rwd [Nat.mod_eq_of_lt]]; exact he)
      omega
    · have := auto FactsInterior.pos_unique hsimp (p := 2) (p' := 1)
        _ _ le_rfl _ le_rfl _
        (by grind [Polygon.interiorModel])
      omega

/-- The configuration `c` with the inputs of an oracle query in band `b`: model `MD`, subarc
`⟨0,0⟩ … ⟨1,0⟩`, origin the walk vertex `2`, weight bound `γ`, context `g`. -/
def setQ (c : Config) (b MD γ g : ℕ) : Config :=
  { c with nreg := fun r =>
      if r = bandReg b 0 then MD else if r = bandReg b 3 then 1 else
      if r = bandReg b 5 then 2 else if r = bandReg b 6 then 2 else
      if r = bandReg b 9 then γ else if r = bandReg b 13 then g else
      if bandReg b 0 ≤ r ∧ r ≤ bandReg b 13 then 0 else c.nreg r }

theorem setQ_wb (hw : WordsBounded W c) (h2 : 2 ≤ W)
    (hMD : MD ≤ W) (hγ : γ ≤ W) (hg : g ≤ W) : WordsBounded W (setQ c b MD γ g) := by
  refine ⟨fun r => ?_, hw.2⟩
  simp only [setQ]
  split_ifs <;> first | assumption | omega | exact hw.1 r

theorem setQ_alloc (c : Config) (hb : 1 ≤ b) :
    (setQ c b MD γ g).nreg ALLOC = c.nreg ALLOC := by
  grind [setQ]

/-- **The oracle costs are positive** in the context of `RestoreSpec`. -/
theorem oracle_pos {sh cu : Stmt} {Bs Bc : Finset ℕ} {F G H : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh : ShooterOK sh Bs F X Ok) (hcu : CutterOK cu Bc G H X Ok)
 (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hWh : hostWords P.n ≤ W) (hX : X.holds P c.nmem g (c.nreg ALLOC))
    (hcap : γ ≤ X.cap P c.nmem g) (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem MD)
    (hreg : c.nmem MD = 0 → ∀ H C, ChainDescAt c.nmem (MD + 1) P.sheared H C →
      HostRegular P.sheared.n H)
    (hMD : ModelDescAt c.nmem MD P.sheared M) (hGM : M.GoodModel) (hOk : Ok P M) (hγ : 1 ≤ γ)
    (hMDW : MD ≤ W) (hγW : γ ≤ W) (hgW : g ≤ W) : 1 ≤ F γ ∧ 1 ≤ G γ := by
  have hn2 : 2 < M.W.n := by
    rcases hGM with ⟨C, -, rfl⟩ | ⟨Q, hQ, rfl⟩
    · show 2 < (C.sideWalk C.sideBeta).n; rw [C.sideWalk_n]; omega
    · show 2 < Q.interiorWalk.n
      rw [OutWalk.walk_n]; have := Jordan.simple_three_le hQ; omega
  constructor
  · set cS := setQ c bShoot MD γ g with hcS
    have r0 : rd cS bShoot 0 = MD := by grind [rd, setQ]
    have r1 : rd cS bShoot 1 = 0 := by grind [rd, setQ]
    have r2 : rd cS bShoot 2 = 0 := by simp [hcS, rd, setQ, bandReg, bShoot]
    have r3 : rd cS bShoot 3 = 1 := by simp [hcS, rd, setQ, bandReg, bShoot]
    have r4 : rd cS bShoot 4 = 0 := by simp [hcS, rd, setQ, bandReg, bShoot]
    have r9 : rd cS bShoot 9 = γ := by simp [hcS, rd, setQ, bandReg, bShoot]
    have r13 : rd cS bShoot 13 = g := by simp [hcS, rd, setQ, bandReg, bShoot]
    have hwS : WordsBounded (W + F γ) cS :=
      auto Machine.WordsBounded.mono (auto setQ_wb)
    have hA : cS.nreg ALLOC = c.nreg ALLOC := auto setQ_alloc c
    have hWA := hw.1 ALLOC
    have := auto shooter_cost_pos hsh hwS ⟨hG, by omega,
      by exact hX, by exact hcap,
      by exact hwf, by exact hreg, M, by exact hMD, hOk,
      by grind [properPos0], by grind [properPos0],
      by omega, by omega, Or.inl r2, Or.inl r4,
      by grind [arcWt01],
      .walk ⟨2, 0⟩, ⟨hn2, Nat.zero_le _⟩, ⟨by grind [setQ], by grind [setQ],
         by grind [setQ]⟩, by grind,
      by grind [Origin.eval, vtx2_not_mem]⟩
    grind
  · set cC := setQ c bCut MD γ g with hcC
    have r0 : rd cC bCut 0 = MD := by grind [rd, setQ]
    have r1 : rd cC bCut 1 = 0 := by grind [rd, setQ]
    have r2 : rd cC bCut 2 = 0 := by simp [hcC, rd, setQ, bandReg, bCut]
    have r3 : rd cC bCut 3 = 1 := by simp [hcC, rd, setQ, bandReg, bCut]
    have r4 : rd cC bCut 4 = 0 := by simp [hcC, rd, setQ, bandReg, bCut]
    have r9 : rd cC bCut 9 = γ := by simp [hcC, rd, setQ, bandReg, bCut]
    have r13 : rd cC bCut 13 = g := by simp [hcC, rd, setQ, bandReg, bCut]
    have hwC : WordsBounded (W + G γ) cC :=
      auto Machine.WordsBounded.mono (auto setQ_wb)
    have hA : cC.nreg ALLOC = c.nreg ALLOC := auto setQ_alloc c
    have hWA := hw.1 ALLOC
    have := auto cutter_cost_pos hcu hwC ⟨hG, by omega,
      by exact hX, by exact hcap,
      by exact hwf, M, by exact hMD, hOk,
      by grind [properPos0], by grind [properPos0],
      by omega, by omega, Or.inl r2, Or.inl r4,
      by grind [arcWt01]⟩
    grind
