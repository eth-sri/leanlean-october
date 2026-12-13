module

public import ThreeSumApsp.Programs.Sec4.Theorem30.Program
public import ThreeSumApsp.Programs.Sec4.Theorem30.Preprocessing
public import ImprovedExponents.PrunedProgram.Pre.Defs
public import ImprovedExponents.PrunedProgram.Tiles.FillList
public import ImprovedExponents.PrunedProgram.Tiles.Tile
public import ImprovedExponents.PrunedProgram.Tiles.AllTiles

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ImprovedExponents PreCore

def preCorePBody : Stmt :=
  .call Proc.sharedP [v Levels, v Inner, v Size, v Width, v MatX, v MatY, v Base] Void ;;
  .store (v Base +' k Dir.switch) (v Switch) ;;
  preCoreAddr ;; preCoreFinish

theorem preCoreP_of_base58 {lim : Limits} {P R : Program} {c : ℕ} (hP : P = base58 ++ R)
    (hpre : P[Proc.preCoreP]? = some preCorePBody) (hsh : Sec2.SharedSpecP lim P c) :
    PreCoreSpecP lim P c := by
  intro p t hmL aX aY b0 X Y U μ ht hlim hX hY hMX hMY haX haY d hd
  have h40 : Has40 P := hP ▸ has40_base58 R
  have S := specs40 h40 hlim.std
  have hAll : AllTilesSpecP lim P := allTilesP_spec (h40 11 (by omega))
    (tileP_spec (h40 10 (by omega)) S.newRoot
      (fillListP_meets (h40 9 (by omega)) S.nineFirst S.nineNext S.starFirst S.horner S.insert S.sumTen))
  refine ⟨preCorePBody, hpre, ?_⟩
  light_facts hlim hlim.std
  have hend : p.sharedEnd b0 = aWD p b0 := rfl; have hT : 10 ^ p.L = p.T := rfl
  obtain ⟨⟩ := areas p t b0
  unfold tPreCoreP
  light_call (hsh p hmL aX aY b0 μ X Y U
    { space := by omega, matX := hMX, matY := hMY, belowX := haX, belowY := haY, absX := hX
      absY := hY, seven := hlim.enc, ten := hlim.pow }) with r μ₁ ⟨hSR₁, same₁⟩
  light_store (b0 + 31) t
  have hSR₂ : Sec2.SharedReadyP p hmL aX aY b0 X Y (Function.update μ₁ (b0 + 31) t) :=
    hSR₁.of_agree fun b _ hb => Function.update_of_ne hb ..
  have haddr : Ends lim P d preCoreAddr ⟨frame (preShared p t aX aY b0 r), Function.update μ₁ (b0 + 31) t⟩ 38
      (· = ⟨frame (preLocals p t aX aY b0 r), Function.update μ₁ (b0 + 31) t⟩) := by
    have dir := hSR₂.dirCells; unfold preLocals preShared
    have hsq : ((p.nB * p.nB : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : p.nB * p.nB ≤ lim.space)
    have htr : ((aROOTS p b0 + p.nB * p.nB : ℕ) : ℤ) = aTR p b0 := by
      exact_mod_cast (by omega : aROOTS p b0 + p.nB * p.nB = aTR p b0)
    have hsq0 : (0 : ℤ) ≤ (p.nB : ℤ) * p.nB := by positivity
    push_cast at hsq htr
    light_set (aWD p b0 : ℕ) using dir.sharedEnd; light_set (p.nB : ℕ) using dir.bands
    light_set (aCUR p b0 : ℕ); light_set (aBOX p b0 : ℕ); light_set (aFP p b0 : ℕ)
    light_set (aROOTS p b0 : ℕ); light_set (p.m - t : ℕ); light_set (aTR p b0 : ℕ); rfl
  light_piece haddr with _ rfl
  have hfin : Ends lim P d preCoreFinish ⟨frame (preLocals p t aX aY b0 r), Function.update μ₁ (b0 + 31) t⟩
      (tAllTiles p.L p.m t p.nB + 28) fun σ' =>
      DSReadyP p t hmL aX aY b0 X Y σ'.mem ∧
        SameOutside (Function.update μ₁ (b0 + 31) t) σ'.mem (aCUR p b0) (top p t b0 - aCUR p b0) := by
    unfold preLocals preShared
    light_store (aTR p b0) 0; light_store (aFP p b0) 1
    set μ₂ := Function.update μ₁ (b0 + 31) t
    have hTM := trieMem_start p t b0 μ₂
    have same : SameOutside μ₂ (Function.update (Function.update μ₂ (aTR p b0) 0) (aFP p b0) 1)
        (aCUR p b0) (top p t b0 - aCUR p b0) := (SameOutside.refl.update (by omega) 0).update (by omega) 1
    generalize Function.update (Function.update μ₂ (aTR p b0) 0) (aFP p b0) 1 = μ₃ at *
    have hSR₃ := hSR₂.of_agree fun b hb _ => same b (Or.inl (by omega))
    have dir := hSR₃.dirCells
    obtain ⟨U', hU0, hX', hY', hvalue⟩ : ∃ U' : ℤ, 0 ≤ U' ∧ (∀ i j, |X i j| ≤ U') ∧
        (∀ i j, |Y i j| ≤ U') ∧ 10 ^ p.m * ((7 ^ p.L * U') * (7 ^ p.L * U')) ≤ lim.word := by
      rcases le_or_gt 0 U with h0 | h0
      · exact ⟨U, h0, hX, hY, hlim.value⟩
      · exact ⟨0, le_rfl, fun i j => absurd ((abs_nonneg _).trans (hX i j)) (not_le.mpr h0),
          fun i j => absurd ((abs_nonneg _).trans (hY i j)) (not_le.mpr h0), by simpa using le_trans (by norm_num) hlim.std.const_le⟩
    have hallPre : AllTilesPreP lim μ₃ (allArgs p t hmL b0 X Y) :=
      { std := hlim.std, t_le := ht, m_le := hmL
        value_le := ⟨7 ^ p.L * U', 7 ^ p.L * U',
          fun β τ => (abs_enc_le hmL X Y U' hU0 hX' hY' β β).1 τ,
          fun β τ => (abs_enc_le hmL X Y U' hU0 hX' hY' β β).2 τ, hvalue⟩
        pow_le := hlim.pow_le, cap_ge := le_rfl, order := by simp only [allArgs]; rw [hT]; omega
        segA := fun β hβ => hSR₃.encA β hβ, segB := fun β hβ => hSR₃.encB β hβ, trie := hTM }
    light_call (hAll _ μ₃ hallPre) using allArgs, dir.encA, dir.encB, dir.leaves, Sec2.Par.T with r' μ₄ ⟨hTM₂, hroots, same₂⟩
    have same' : SameOutside μ₂ μ₄ (aCUR p b0) (top p t b0 - aCUR p b0) :=
      same.then same₂ fun b hb => ⟨hb, by change b < aCUR p b0 ∨ aTR p b0 + trieCap p t ≤ b; omega⟩
    exact ⟨⟨hSR₂.of_agree fun b hb _ => same' b (Or.inl (by omega)),
      (same' _ (Or.inl (by omega))).trans (Function.update_self ..), hroots, hTM₂.seg⟩, same'⟩
  refine hfin.mono (by simp; omega) fun _ ⟨hDS, same₂⟩ => ⟨hDS, fun b hb => ?_⟩
  rw [same₂ b (by omega), Function.update_of_ne (by omega), same₁ b (by omega)]

end Light.Sec4
