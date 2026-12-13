module

public import ThreeSumApsp.Programs.Sec2.Theorem5.CellDependencies
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def aWD (p : Sec2.Par) (b0 : ℕ) : ℕ := p.sharedEnd b0
def aCUR (p : Sec2.Par) (b0 : ℕ) : ℕ := aWD p b0 + p.L
def aBOX (p : Sec2.Par) (b0 : ℕ) : ℕ := aCUR p b0 + p.L
def aSS (p : Sec2.Par) (b0 : ℕ) : ℕ := aBOX p b0 + p.L
def aFP (p : Sec2.Par) (b0 : ℕ) : ℕ := aSS p b0 + p.m
def aROOTS (p : Sec2.Par) (b0 : ℕ) : ℕ := aFP p b0 + 1
def aTR (p : Sec2.Par) (b0 : ℕ) : ℕ := aROOTS p b0 + p.nB * p.nB
def trieCap (p : Sec2.Par) (t : ℕ) : ℕ := 1 + p.nB * p.nB * (11 * (1 + p.L * (boxes p.L p.m t).card))
def top (p : Sec2.Par) (t b0 : ℕ) : ℕ := aTR p b0 + trieCap p t + 1

structure Areas (p : Sec2.Par) (t b0 : ℕ) : Prop where
  dir : b0 + 32 ≤ p.aMASK b0
  mask : p.aMASK b0 + p.KK * p.L = p.aBAND b0
  band : p.aBAND b0 + p.N = p.aBLOCK b0
  block : p.aBLOCK b0 + p.N = p.aDIG3 b0
  dig3 : p.aDIG3 b0 + p.N * p.Lo ≤ p.aENCA b0
  enca : p.aENCA b0 + p.nB * p.T = p.aENCB b0
  encb : p.aENCB b0 + p.nB * p.T ≤ aWD p b0
  cur : aCUR p b0 = aWD p b0 + p.L
  box : aBOX p b0 = aWD p b0 + 2 * p.L
  ss : aSS p b0 = aWD p b0 + 3 * p.L
  fp : aFP p b0 = aWD p b0 + 3 * p.L + p.m
  roots : aROOTS p b0 = aWD p b0 + 3 * p.L + p.m + 1
  tr : aTR p b0 = aROOTS p b0 + p.nB * p.nB
  top : top p t b0 = aTR p b0 + trieCap p t + 1

theorem areas (p : Sec2.Par) (t b0 : ℕ) : Areas p t b0 := by
  have := p.places b0; constructor <;> (try dsimp only [aTR, aROOTS, aFP, aSS, aBOX, aCUR, aWD, top]) <;> omega

theorem wd_ge (p : Sec2.Par) (b0 : ℕ) : b0 + 32 ≤ aWD p b0 := by obtain ⟨⟩ := areas p 0 b0; omega
theorem base_le_sharedEnd (p : Sec2.Par) (b0 : ℕ) : b0 ≤ p.sharedEnd b0 := (Nat.le_add_right b0 32).trans (wd_ge p b0)
theorem base_add_lt_top (p : Sec2.Par) (t b0 : ℕ) : b0 + 32 < top p t b0 := by obtain ⟨⟩ := areas p t b0; omega
theorem base_lt_top (p : Sec2.Par) (t b0 : ℕ) : b0 < top p t b0 := (Nat.le_add_right b0 32).trans_lt (base_add_lt_top p t b0)
theorem scratch_in_block (p : Sec2.Par) (t b0 : ℕ) :
    b0 ≤ aWD p b0 ∧ aWD p b0 + (3 * p.L + p.m) ≤ top p t b0 := by obtain ⟨⟩ := areas p t b0; omega

namespace Dir
abbrev levels : ℕ := 0
abbrev inner : ℕ := 1
abbrev outer : ℕ := 4
abbrev blocks : ℕ := 7
abbrev bands : ℕ := 9
abbrev leaves : ℕ := 10
abbrev mask : ℕ := 21
abbrev band : ℕ := 22
abbrev block : ℕ := 23
abbrev digits : ℕ := 24
abbrev encA : ℕ := 26
abbrev encB : ℕ := 27
abbrev sharedEnd : ℕ := 30
abbrev switch : ℕ := 31
end Dir

def encRow (p : Sec2.Par) (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (β : ℕ) : Leaf p.L → ℤ :=
  encodingL (bandArrayL (stdLayout hmL) X β)

def encCol (p : Sec2.Par) (hmL : p.m ≤ p.L) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (β : ℕ) : Leaf p.L → ℤ :=
  encodingR (bandArrayR (stdLayout hmL) Y β)

def dsTries (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) : TrieStore :=
  allTries p.L p.m t (tileList p.nB (encRow p hmL X) (encCol p hmL Y))

structure DSReady (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (μ : ℕ → ℤ) : Prop where
  shared : Sec2.SharedReady p hmL aX aY b0 X Y μ
  cellT : μ (b0 + 31) = t
  roots : SegN μ (aROOTS p b0) (dsTries p t hmL X Y).roots
  trie : Seg μ (aTR p b0) (dsTries p t hmL X Y).cells

structure Lim30 (lim : Limits) (p : Sec2.Par) (t b0 : ℕ) (U : ℤ) : Prop where
  std : Std lim
  space : top p t b0 ≤ lim.space
  value : 10 ^ p.m * ((7 ^ p.L * U) * (7 ^ p.L * U)) ≤ lim.word
  enc : 7 ^ (p.L + 1) * U ≤ lim.word
  pow : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word

abbrev Proc.queryAt : ℕ := 55
def tQueryAt (L m t : ℕ) : ℕ := tOutDigits L + tQueryCore L m t + 400
def tPreCore (c : ℕ) (p : Sec2.Par) (t : ℕ) : ℕ := c * Sec2.sharedShape p + tAllTiles p.L p.m t p.nB + 300

end Light.Sec4
