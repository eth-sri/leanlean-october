module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseMathHostMir
public import Chazelle.Core.DownPhaseMathRot
public import Chazelle.Core.DownPhaseMathHostList

/-!
# Down phase, math (H-R1): the extraction facts for rotated and reversed host polygons

* `extractOK_of_model`: `ExtractOK` depends on the chain only through its model;
* `extractOK_rot` (counterclockwise): a chain from index `0` of the host polygon rotated by `i0`,
  where the host key before `i0` is a chord gap, satisfies `ExtractOK`;
* `extractOK_rev` (clockwise): the same for the reversed rotated host polygon, through the mirror
  (`Mir.extractOK_of_mir`, `hk_mir`, `chordGap_mir`).
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set DownHost Mir

variable {x K a i k g i0 : ℕ} {C C' : Chain}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

section
variable (hK : 0 < K)
include hK

/-- `x mod K` for `x < 3 K`. -/
theorem mod3_cases (hx : x < 3 * K) :
    x % K < K ∧ (x % K = x ∨ x % K + K = x ∨ x % K + 2 * K = x) := by
  refine ⟨Nat.mod_lt _ hK, ?_⟩
  by_cases h1 : x < K
  · exact Or.inl (Nat.mod_eq_of_lt h1)
  · by_cases h2 : x < 2 * K
    · right; left
      rw_auto_2
    · right; right
      rw [auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_sub_mod,
        auto Nat.mod_eq_of_lt]; omega

theorem idx_I1 (ha : a ≤ K) (hi : i < K) (hk : k < K) :
    (a + K - 1 - ((a + K - i) % K + k) % K) % K = (i + (K - 1 - k)) % K := by
  have e1 := mod3_cases hK (show a + K - i < 3 * K by omega)
  generalize (a + K - i) % K = s at e1 ⊢
  have e2 := mod3_cases hK (show s + k < 3 * K by omega)
  generalize (s + k) % K = u at e2 ⊢
  have e3 := mod3_cases hK (show a + K - 1 - u < 3 * K by omega)
  have e4 := mod3_cases hK (show i + (K - 1 - k) < 3 * K by omega)
  grind

end

set_option hygiene false

local macro "have_e1_2" : tactic => `(tactic| (
    have e1 := mod3_cases hK (show a + K - i < 3 * K by omega)
    generalize (a + K - i) % K = s at e1 ⊢
    have e2 := mod3_cases hK (show s + K - 1 < 3 * K by omega)
    generalize (s + K - 1) % K = u at e2 ⊢))

section
variable (hK : 0 < K) (ha : a ≤ K) (hi : i < K) (hg : g < K) (hgi : (g + 1) % K = i)
include hK ha hi hg hgi

theorem idx_I2 :
    (a + K - 1 - ((a + K - i) % K + K - 1) % K) % K = (g + 1) % K := by
  have e0 := mod3_cases hK (show g + 1 < 3 * K by omega)
  rw [hgi] at e0 ⊢
  have_e1_2
  have e3 := mod3_cases hK (show a + K - 1 - u < 3 * K by omega)
  grind

theorem idx_I3 :
    (a + K - 1 - (((a + K - i) % K + K - 1) % K + 1) % K) % K = g := by
  have e0 := mod3_cases hK (show g + 1 < 3 * K by omega)
  have_e1_2
  have e3 := mod3_cases hK (show u + 1 < 3 * K by omega)
  generalize (u + 1) % K = u' at e3 ⊢
  have e4 := mod3_cases hK (show a + K - 1 - u' < 3 * K by omega)
  grind

end

/-- **`ExtractOK` depends on the chain only through its model.** -/
theorem extractOK_of_model (h : C.model = C'.model)
    (hE : DownDrv.ExtractOK Q S R C') : DownDrv.ExtractOK Q S R C := by
  obtain ⟨h1⟩ := hE
  refine_script_2
  all_goals grind

section
variable (X : Extract.Ctx Q S R) (hg : g < nk Q.interiorModel S R)
  (hgc : ChordGap Q.interiorModel S R g)
  (hgi : (g + 1) % nk Q.interiorModel S R = i0 % nk Q.interiorModel S R)
include X hg hgc hgi

/-- **Counterclockwise extraction** for a chain from index `0` of the host polygon rotated by `i0`,
the host key before `i0` being a chord gap. -/
theorem extractOK_rot
    (hP : C.P = (Q.hostPoly S R).rotate i0) (hs : C.s = 0) (hm : C.m + 1 = C.P.n) :
    DownDrv.ExtractOK Q S R C := by
  have h3 := X.three
  set K := nk Q.interiorModel S R with hK
  have hPn : C.P.n = K := by rw [hP, Existence.n_rotate, hostPoly_n]
  refine extractOK_of_model (C' := hostChain Q S R g h3) ?_ (auto DownDrv.extractOK_host)
  refine chainModel_congr ?_ (fun k => ?_) ?_
  · rw [hostChain_m]; omega
  · show C.P.vtx ((C.s + k) % C.P.n) = (Q.hostPoly S R).vtx (((g + 1) % K + k) % (Q.hostPoly S R).n)
    rw [hs, zero_add, hPn, hostPoly_n, hP, Existence.vtx_rotate _ _ (by rw [hostPoly_n]; exact auto Nat.mod_lt),
      hostPoly_n, hgi, Nat.add_mod_mod, Nat.mod_add_mod]
  · rw [hP, coordBound_rotate]
    rfl

/-- **Clockwise extraction** for a chain from index `0` of the reversed rotated host polygon
(`C.P.vtx k = hostPoly.vtx (i0 + (K - 1 - k))`), through the mirror. -/
theorem extractOK_rev
    (hPn : C.P.n = nk Q.interiorModel S R)
    (hPv : ∀ k, k < nk Q.interiorModel S R → C.P.vtx k =
      (Q.hostPoly S R).vtx ((i0 + (nk Q.interiorModel S R - 1 - k)) % nk Q.interiorModel S R))
    (hPs : C.P.Simple) (hs : C.s = 0) (hm : C.m + 1 = C.P.n) :
    DownDrv.ExtractOK Q S R C := by
  have h3 := X.three
  set K := nk Q.interiorModel S R with hK
  have hK0 : 0 < K := by omega
  obtain ⟨a, hnk'0, haK0, hk'0⟩ := hk_mir X.hQ X.hFam X.hne X.hR
  set K' := nk Q.mir.interiorModel (mirF S) (mir '' R) with hK'
  have hnk' : K' = K := hnk'0
  set i₀ := i0 % K with hi₀
  have hi₀K : i₀ < K := Nat.mod_lt _ hK0
  set s' := (a + K - i₀) % K with hs'
  set g' := (s' + K - 1) % K with hg'
  have hg'K : g' < K := Nat.mod_lt _ hK0
  have X' := DownDrv.ctx_mir X
  have hPm : C.mir.P = (Q.mir.hostPoly (mirF S) (mir '' R)).rotate s' := by
    apply poly_eq_of_vtx
    · rw [chainMir_P, mir_n, Existence.n_rotate, hostPoly_n, hPn, ← hK', hnk']
    · intro k hk
      rw [chainMir_P, mir_n, hPn] at hk
      rw [chainMir_P, mir_vtx, hPv k hk,
        Existence.vtx_rotate _ _ (by rw [hostPoly_n, ← hK', hnk']; omega),
        hostPoly_n, ← hK', hnk', (show ∀ j, j < K → (Q.mir.hostPoly (mirF S) (mir '' R)).vtx j =
      mir ((Q.hostPoly S R).vtx ((a + K - 1 - j) % K)) by
          intro j hj
          have hσ : (a + K - 1 - j) % K < K := Nat.mod_lt _ hK0
          have hb := hostKeys_bounds (hk_mem (walkAx_interiorModel X.hQ) X.hFam.2.1 X.hFam.1 hσ)
          obtain ⟨r0, rn⟩ := rk_bounds (modelMir_interior X.hQ).walk.c_lt hb.1 hb.2
          rwd [hostPoly_vtx, hk'0 j hj, hostPt_mir X.hQ r0 rn,
            rk_rk (modelMir_interior X.hQ).walk.c_lt hb.1 hb.2, hostPoly_vtx hσ]) _ (Nat.mod_lt _ hK0), show (a + K - 1 - (s' + k) % K) % K = (i₀ + (K - 1 - k)) % K by
          exact auto idx_I1, show (i0 + (K - 1 - k)) % K = (i₀ + (K - 1 - k)) % K by grind]
  -- the chord gap of the mirrored region
  have hg'K' : g' < nk Q.mir.interiorModel (mirF S) (mir '' R) := by
    omega
  -- extraction for the mirrored chain
  refine DownDrv.extractOK_of_mir X.hQ hPs (extractOK_of_model ?_ (DownDrv.extractOK_host X' hg'K' (by
        apply chordGap_mir X.hQ hgc
        · have e : (a + K - 1 - g') % K = (g + 1) % K := by
            exact auto idx_I2
          grind
        · show hk Q.mir.interiorModel (mirF S) (mir '' R) ((g' + 1) % K') = _
          rw [hnk', hk'0 _ (Nat.mod_lt _ hK0), show (a + K - 1 - (g' + 1) % K) % K = g by
              exact auto idx_I3])))
  refine chainModel_congr ?_ (fun k => ?_) ?_
  · rw [chainMir_m, hostChain_m, ← hK', hnk']; omega
  · show C.mir.P.vtx ((C.mir.s + k) % C.mir.P.n) =
      (Q.mir.hostPoly (mirF S) (mir '' R)).vtx
        (((g' + 1) % K' + k) % (Q.mir.hostPoly (mirF S) (mir '' R)).n)
    rw [show C.mir.s = 0 from hs, zero_add, hPm, Existence.n_rotate, hostPoly_n, ← hK', hnk',
      Existence.vtx_rotate _ _ (by rw [hostPoly_n, ← hK', hnk']; exact Nat.mod_lt _ hK0), hostPoly_n,
      ← hK', hnk', show (g' + 1) % K = s' by
        rw [hg', Nat.mod_add_mod, show s' + K - 1 + 1 = s' + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (Nat.mod_lt _ hK0)], Nat.add_mod_mod]
  · rw [hPm, coordBound_rotate]
    rfl
