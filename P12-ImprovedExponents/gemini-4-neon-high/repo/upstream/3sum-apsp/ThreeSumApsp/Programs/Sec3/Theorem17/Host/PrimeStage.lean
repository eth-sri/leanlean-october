module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Need

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

theorem et17Addr_spec {μ : ℕ → ℤ} (x : TriInst) (X : HostData) {fr : ℕ} {g s : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (htop : aFr X x.U fr ≤ lim.space) :
    Ends lim P d et17Addr
      ⟨frame [(X.n : ℤ), (x.U : ℤ), (x.ab : ℤ), (x.bc : ℤ), (x.ac : ℤ), (fr : ℤ), (X.D : ℤ), g, s,
        (X.p : ℤ), (X.cap : ℤ), (X.q : ℤ), (X.h : ℤ), ((bitLen x.U : ℕ) : ℤ), 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], μ⟩
      et17Addr.blockCost fun σ' => σ' = ⟨frame (Et17.locals x X fr g s 0 0), μ⟩ := by
  have := host_places X x.U fr
  have : (0 : ℤ) ≤ (X.n : ℤ) * X.n := by positivity
  have : (0 : ℤ) ≤ (X.n : ℤ) * X.D := by positivity
  unfold et17Addr
  light_set (X.n * X.n : ℕ); light_set (X.n * X.D : ℕ); light_set (X.n * X.n + X.p : ℕ)
  light_set (aRab X x.U fr); light_set (aRbc X x.U fr); light_set (aRac X x.U fr)
  light_set (aCls X x.U fr); light_set (aCur X x.U fr); light_set (aQi X x.U fr)
  light_set (aQj X x.U fr); light_set (aCr X x.U fr); light_set (aCl X x.U fr)
  light_set (aCw X x.U fr); light_set (aX X x.U fr); light_set (aY X x.U fr)
  light_set (aOut X x.U fr); light_set (aFr X x.U fr); rfl

structure SizesReady (lim : Limits) (d : ℕ) (x : TriInst) (fr D g : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_g : 1 ≤ g
  one_le_piece : 1 ≤ pieceSizeNat D g
  depth : d < lim.depth
  top : aFr (hostData x D g) x.U fr ≤ lim.space
  wordCap : ((4 * x.n ^ 4 + D + 2 : ℕ) : ℤ) ≤ lim.word
  wordPiece : ((Nat.sqrt D + g + 1 : ℕ) : ℤ) ≤ lim.word
  wordPieces : ((x.n + pieceSizeNat D g + 1 : ℕ) : ℤ) ≤ lim.word
  wordBits : ((2 * x.U + 2 : ℕ) : ℤ) ≤ lim.word

theorem sizesReady_of {need : List ℕ → Need} {x : TriInst} {fr D g a b : ℕ}
    (hbig : BigCase x.n D g) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    SizesReady lim d x fr D g := by
  have hD16 := hbig.sixteen_le; have hg1 := hbig.one_le_g
  have : 4 ≤ Nat.sqrt D := Nat.le_sqrt.2 (by omega)
  have hdepth := hok.depth; have hcells := hok.cells; have := aFr_le (x := x) (g := g) hD16 fr
  simp only [hostNeedAt] at hdepth hcells
  exact ⟨by omega, hg1, (Nat.lt_ceilDiv_iff hg1).2 (by omega), by omega, by omega,
    le_word_of_le_hostWord hok, le_word_of_le_hostWord hok, le_word_of_le_hostWord hok, le_word_of_le_hostWord hok⟩

end Light.Sec3
