module

public import ThreeSumApsp.Lang.PolyBounded
public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Text

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

theorem hostNeed_poly {Dfun Gfun wD wG : ℕ → ℕ} {need : List ℕ → Need}
    (hD : PolyBounded fun n _ => Dfun n) (hG : PolyBounded fun n _ => Gfun (Dfun n))
    (hwD : PolyBounded fun n _ => wD n) (hwG : PolyBounded fun n _ => wG (Dfun n))
    (h : PolyNeedN need) :
    PolyNeed (hostNeed Dfun Gfun wD wG need) := by
  have hbl : PolyBounded fun _ U => bitLen U := PolyBounded.snd.of_le fun _ _ => Nat.size_le.2 Nat.lt_two_pow_self
  have h2bl : PolyBounded fun _ U => 2 ^ (bitLen U + 1) :=
    (by growth_poly [] : PolyBounded fun _ U => 4 * U + 2).of_le fun _ U => by
      rcases Nat.eq_zero_or_pos U with rfl | hU
      · simp [bitLen]
      · have hlen : 0 < U.size := Nat.size_pos.2 hU
        have hpow : 2 ^ (U.size - 1) ≤ U := Nat.lt_size.1 (by omega)
        unfold bitLen; rw [show U.size + 1 = U.size - 1 + 2 by omega, pow_add]; omega
  have h2c : PolyBounded fun n _ => 2 ^ Nat.clog 2 n :=
    (by growth_poly [] : PolyBounded fun n _ => 2 * n + 1).of_le fun n _ => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have := Nat.pow_clog_le_mul Nat.one_lt_two hn; omega
  have hcl : PolyBounded fun n _ => Nat.clog 2 n := h2c.of_le fun _ _ => Nat.lt_two_pow_self.le
  have hpc : ∀ c, PolyBounded fun n _ => (2 ^ c) ^ Nat.clog 2 n := fun c =>
    (by growth_poly [h2c] : PolyBounded fun n _ => (2 ^ Nat.clog 2 n) ^ c).of_le fun _ _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  have hqc : PolyBounded fun n _ => queryCapNat n (Dfun n) :=
    (by growth_poly [] : PolyBounded fun n _ => n ^ 2).of_le fun n _ => by
      unfold queryCapNat
      calc Nat.sqrt (n ^ 4 / Dfun n) ≤ Nat.sqrt (n ^ 4) := Nat.sqrt_le_sqrt (Nat.div_le_self _ _)
        _ = n ^ 2 := by rw [show n ^ 4 = n ^ 2 * n ^ 2 by ring]; exact Nat.sqrt_eq _
  have hsup : ∀ {f : List ℕ → ℕ} {s k : ℕ}, (∀ ps, f ps ≤ polyBound s k ps) →
      PolyBounded fun n _ => (Finset.range (queryCapNat n (Dfun n) + 1)).sup fun w => f [n, Dfun n, w] := fun hf =>
    (by growth_poly [hD, hqc] : PolyBounded fun n _ => 2 ^ _ * ((n + 1) * ((Dfun n + 1) * (queryCapNat n (Dfun n) + 1))) ^ _).of_le fun _ _ =>
      Finset.sup_le fun w hw => (hf _).trans (by
        have : w ≤ queryCapNat _ (Dfun _) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hw)
        simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; gcongr)
  obtain ⟨s, k, hle⟩ := h
  have hw : PolyBounded fun n U => hostWord (wD n) (wG (Dfun n)) n U (Dfun n) (Gfun (Dfun n)) := by
    have h16 : PolyBounded fun n _ => 16 ^ Nat.clog 2 n := hpc 4
    unfold hostWord pieceSizeNat; growth_poly [hwD, hwG, hD, hG, h2bl, h16, Scale.SoftO.ceilDiv]
  have hcc : PolyBounded fun n U => chooseCells n U (Dfun n) := by
    have h4 : PolyBounded fun n _ => 4 ^ Nat.clog 2 n := hpc 2
    unfold chooseCells countCells; growth_poly [hD, hbl, h2c, hcl, h4, Scale.SoftO.of_forall_le₂ strScr_le]
  have hhl : PolyBounded fun n U => hostLayout n U (Dfun n) := by unfold hostLayout; growth_poly [hD, hbl, hqc]
  unfold hostNeed hostNeedAt supNeed
  poly_need [hw, hcc, hhl, hcl, hsup fun ps => (hle ps).1, hsup fun ps => (hle ps).2.1, hsup fun ps => (hle ps).2.2]

end Light.Sec3
