module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.AllTiles
public import ImprovedExponents.PrunedProgram.Tiles.Contracts
import all ThreeSumApsp.Programs.Sec4.Theorem30.AllTiles

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec AllTiles

open private length_roots_triesBefore tries_tileArgs time_le
  from ThreeSumApsp.Programs.Sec4.Theorem30.AllTiles

theorem allTilesP_spec {lim : Limits} {P : Program} (hP : P[Proc.allTiles]? = some allTilesBody)
    (hTile : TileSpecP lim P) : AllTilesSpecP lim P := by
  intro x μ C d hd
  refine ⟨allTilesBody, hP, ?_⟩
  light_facts C C.std
  have htime := time_le x.nB (tTile x.L x.m x.t)
  unfold tAllTiles
  light_set (0 : ℕ); light_set (0 : ℕ); light_set (x.aR : ℕ)
  light_set (x.aENCA : ℕ); light_set (x.aENCB : ℕ); light_set 0
  refine Ends.whileConst (fun β => Inv μ x β 0) x.nB (x.nB * (tTile x.L x.m x.t + 27) + 16) ?start
    ?round ?done (by simp; omega)
  case start =>
    exact ⟨0, μ, by simp, by rw [triesBefore, tilesBefore_zero]; exact C.trie,
      by rw [triesBefore, tilesBefore_zero]; simp [allTries, SegN, Seg], .refl⟩
  case round =>
    rintro β σ hβ hI
    obtain ⟨void, μ', rfl, M₀⟩ := hI
    refine ⟨by simp, by simpa using hβ, ?_⟩
    refine Ends.next _ (Ends.whileConst (Inv μ x β) x.nB (tTile x.L x.m x.t + 23) ⟨void, μ', rfl, M₀⟩
      ?inRound ?inDone le_rfl) (by simp; ring_nf; omega)
    case inRound =>
      rintro β' _ hβ' ⟨void₁, μ₁, rfl, M⟩
      refine ⟨by simp, by simpa using hβ', ?_⟩
      have hi := Nat.mul_add_lt_mul hβ hβ'
      have hrow := Nat.mul_add_le_mul hβ (le_refl (10 ^ x.L))
      have hcol := Nat.mul_add_le_mul hβ' (le_refl (10 ^ x.L))
      have hlenR := length_roots_triesBefore x β β'
      have hlenT := length_allTries_le x.L x.m x.t (tilesBefore x.nB x.encA x.encB β β')
      rw [length_tilesBefore] at hlenT
      have hroom := Nat.mul_add_le_mul hi (le_refl (11 * (1 + x.L * (boxes x.L x.m x.t).card)))
      have hctx : TileCtx lim x.L x.m x.t (x.encA β) (x.encB β') (x.aENCA + β * 10 ^ x.L)
          (x.aENCB + β' * 10 ^ x.L) x.tr x.cap x.fp x.cur x.box := by
        have horder := C.order; obtain ⟨A, B, hA, hB, hAB⟩ := C.value_le
        generalize β * 10 ^ x.L = a at *; generalize β' * 10 ^ x.L = b at *
        generalize x.nB * 10 ^ x.L = z at *; generalize x.nB * x.nB = q at *
        exact ⟨C.std, C.t_le, C.m_le, ⟨A, B, hA β, hB β', hAB⟩, C.pow_le, by light_order⟩
      have hpre : TilePreP lim μ₁ (tileArgs x β β') :=
        { ctx := hctx, rep := allTries_rep x.L x.m x.t _, trie := M.trie, roots := M.roots
          segA := (C.segA β hβ).keep (by light_keep [M.same])
          segB := (C.segB β' hβ').keep (by light_keep [M.same])
          room := by simp only [tileArgs, triesBefore]; omega
          rootsPlace := by simp only [tileArgs, TileArgs.cells]; omega }
      have hmeets : Meets lim P Proc.tile (d + 1) [(x.aENCA + β * 10 ^ x.L : ℕ),
          (x.aENCB + β' * 10 ^ x.L : ℕ), (x.aR + (β * x.nB + β') : ℕ), x.tr, x.fp, x.cur, x.box,
          x.L, (x.m - x.t : ℕ)] μ₁ (tTile x.L x.m x.t) fun _ μ₂ => Mem μ μ₂ x β (β' + 1) := by
        rw [← hlenR]
        refine (hTile _ μ₁ hpre _ (by omega)).mono le_rfl fun _ μ₂ ⟨htrie, hroots, same⟩ =>
          ⟨tries_tileArgs x β β' ▸ htrie, tries_tileArgs x β β' ▸ hroots, M.same.then same fun c hc =>
            ⟨hc, by have hc' : c < x.cur ∨ x.tr + x.cap ≤ c := hc; simp only [TileArgs.Kept, tileArgs, Outside]; omega⟩⟩
      light_call hmeets with void' μ₂ M₂
      have hptr : x.aR + (β * x.nB + (β' + 1)) = x.aR + (β * x.nB + β') + 1 := by ring
      have hcol' : x.aENCB + (β' + 1) * 10 ^ x.L = x.aENCB + β' * 10 ^ x.L + 10 ^ x.L := by ring
      have hbands : x.nB ≤ x.nB * 10 ^ x.L := Nat.le_mul_of_pos_right _ (by positivity)
      unfold AllTiles.Inv; rw [hptr, hcol']
      generalize β * x.nB + β' = ptr at *; generalize x.aENCA + β * 10 ^ x.L = row at *
      generalize β' * 10 ^ x.L = off at *; generalize x.nB * 10 ^ x.L = all at *
      generalize 10 ^ x.L = leaves at *
      light_set (x.aR + ptr + 1 : ℕ); light_set (x.aENCB + off + leaves : ℕ); light_set (β' + 1 : ℕ)
      exact ⟨void', μ₂, rfl, M₂⟩
    case inDone =>
      rintro _ ⟨void₁, μ₁, rfl, M⟩
      refine ⟨by simp, by simp, ?_⟩
      have hptr : x.aR + ((β + 1) * x.nB + 0) = x.aR + (β * x.nB + x.nB) := by ring
      have hrow : x.aENCA + (β + 1) * 10 ^ x.L = x.aENCA + β * 10 ^ x.L + 10 ^ x.L := by ring
      have hcol : x.aENCB + 0 * 10 ^ x.L = x.aENCB := by ring
      have hrowS := Nat.mul_add_le_mul hβ (le_refl (10 ^ x.L))
      have hbands : x.nB ≤ x.nB * 10 ^ x.L := Nat.le_mul_of_pos_right _ (by positivity)
      have hbefore : triesBefore x β x.nB = triesBefore x (β + 1) 0 := by
        rw [triesBefore, tilesBefore_row, triesBefore]
      have M' : Mem μ μ₁ x (β + 1) 0 := ⟨hbefore ▸ M.trie, hbefore ▸ M.roots, M.same⟩
      unfold AllTiles.Inv; rw [hptr, hrow, hcol]
      generalize x.aR + (β * x.nB + x.nB) = ptr at *; generalize β * 10 ^ x.L = off at *
      generalize x.nB * 10 ^ x.L = all at *; generalize 10 ^ x.L = leaves at *
      light_set (x.aENCA + off + leaves : ℕ); light_set (β + 1 : ℕ)
      light_set (0 : ℕ); light_set (x.aENCB : ℕ)
      exact ⟨void₁, μ₁, rfl, M'⟩
  case done =>
    rintro _ ⟨_, _, rfl, M⟩
    have hall : triesBefore x x.nB 0 = x.tries := by rw [triesBefore, tilesBefore_all, AllTilesArgs.tries]
    exact ⟨by simp, by simp, hall ▸ M.trie, hall ▸ M.roots, M.same⟩

end Light.Sec4
