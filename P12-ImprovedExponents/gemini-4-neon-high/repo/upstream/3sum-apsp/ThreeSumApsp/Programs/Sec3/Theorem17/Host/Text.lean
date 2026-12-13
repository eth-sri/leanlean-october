module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.ChoosePrime
public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Loop
public import ThreeSumApsp.Programs.Sec3.Theorem17.Instances.Chunks
public import ThreeSumApsp.Programs.Sec3.Theorem17.Parameters.Sizes
public import ThreeSumApsp.Programs.Sec3.Theorem17.Witnesses.BruteForce

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

structure Et17Nums : Type where
  (pD pG pSqrt pBrute pScan pChoose pCap pCeil pBitLen pDbl pResid pResidues pClasses pChunks
    pLoop pS pWriteX pWriteY pScanPairs : ℕ)
  ch : ChNums

namespace Et17
abbrev Size : ℕ := 0
abbrev Bound : ℕ := 1
abbrev AdrAB : ℕ := 2
abbrev AdrBC : ℕ := 3
abbrev AdrAC : ℕ := 4
abbrev Free : ℕ := 5
abbrev ParD : ℕ := 6
abbrev ParG : ℕ := 7
abbrev RootD : ℕ := 8
abbrev ThePrime : ℕ := 9
abbrev Cap : ℕ := 10
abbrev PieceLen : ℕ := 11
abbrev NumPieces : ℕ := 12
abbrev Bits : ℕ := 13
abbrev SizeSq : ℕ := 14
abbrev ResAB : ℕ := 16
abbrev ResBC : ℕ := 17
abbrev ResAC : ℕ := 18
abbrev Cls : ℕ := 19
abbrev Cur : ℕ := 20
abbrev Rows : ℕ := 21
abbrev Cols : ℕ := 22
abbrev TabR : ℕ := 23
abbrev TabL : ℕ := 24
abbrev TabW : ℕ := 25
abbrev MatX : ℕ := 26
abbrev MatY : ℕ := 27
abbrev AdrOut : ℕ := 28
abbrev SolverFree : ℕ := 29
abbrev Room : ℕ := 30
abbrev NumChunks : ℕ := 31
abbrev NumInst : ℕ := 32
abbrev Small : ℕ := 33
abbrev Area : ℕ := 34
end Et17

open Et17 in
def et17Params (ν : Et17Nums) : Stmt :=
  .call ν.pD [v Size] ParD ;; .call ν.pG [v ParD] ParG ;; .call ν.pSqrt [v ParD] RootD ;;
  .ite (v ParD <' k 16) (.set Small (k 1)) (.set Small (v Small)) ;;
  .ite (v Size <' v ParD) (.set Small (k 1)) (.set Small (v Small)) ;;
  .ite (v ParG <' k 1) (.set Small (k 1)) (.set Small (v Small)) ;;
  .ite (v RootD <' v ParG) (.set Small (k 1)) (.set Small (v Small)) ;; .skip

open Et17 in
def et17Addr : Stmt :=
  .set SizeSq (v Size *' v Size) ;; .set Area (v Size *' v ParD) ;; .set Room (v SizeSq +' v ThePrime) ;;
  .set ResAB (v Free +' (v Bits +' k 1)) ;; .set ResBC (v ResAB +' v SizeSq) ;; .set ResAC (v ResBC +' v SizeSq) ;;
  .set Cls (v ResAC +' v SizeSq) ;; .set Cur (v Cls +' (v ThePrime +' k 1)) ;; .set Rows (v Cur +' v ThePrime) ;;
  .set Cols (v Rows +' v SizeSq) ;; .set TabR (v Cols +' v SizeSq) ;; .set TabL (v TabR +' v Room) ;;
  .set TabW (v TabL +' v Room) ;; .set MatX (v TabW +' v Room) ;; .set MatY (v MatX +' v Area) ;;
  .set AdrOut (v MatY +' v Area) ;; .set SolverFree (v AdrOut +' v Cap) ;; .skip

def SmallCase (n D g : ℕ) : Prop := D < 16 ∨ n < D ∨ g < 1 ∨ Nat.sqrt D < g
instance (n D g : ℕ) : Decidable (SmallCase n D g) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def supTime (Tn : List ℕ → ℕ) (n D cap : ℕ) : ℕ := (Finset.range (cap + 1)).sup fun w => Tn [n, D, w]

def supNeed (need : List ℕ → Need) (n D cap : ℕ) : Need :=
  ⟨(Finset.range (cap + 1)).sup fun w => (need [n, D, w]).word,
   (Finset.range (cap + 1)).sup fun w => (need [n, D, w]).cells,
   (Finset.range (cap + 1)).sup fun w => (need [n, D, w]).depth⟩

noncomputable def falsePositiveBound (n U D : ℕ) : ℕ :=
  ⌊Hashing.falsePositiveConst * (kappaOf n U * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D)⌋₊

def hostSetup (tD tG : ℕ → ℕ) (n D : ℕ) : ℕ := tD n + tG D + (18 * Nat.sqrt D + 12) + 60

noncomputable def hostLoopBound (Tn : List ℕ → ℕ) (n U D g : ℕ) : ℕ :=
  4 * n * g * (tWrites n D (pieceSizeNat D g) + supTime Tn n D (queryCapNat n D) + tAnswers (queryCapNat n D)) +
    tScanCall (pieceSizeNat D g) * (falsePositiveBound n U D + 1) + 14

noncomputable def hostMain (Tn : List ℕ → ℕ) (n U D g : ℕ) : ℕ :=
  chooseTime n U D + tQueryCapNat n D + tCeilDiv (Nat.sqrt D) g + tCeilDiv n (pieceSizeNat D g) +
    tBitLen U + tDblTable (bitLen U) + 3 * tResidues (n * n) (bitLen U) + tClasses n (Nat.sqrt D) +
    tChunks (Nat.sqrt D) (4 * n * g) + hostLoopBound Tn n U D g + 300

noncomputable def hostTime (Dfun Gfun tD tG : ℕ → ℕ) (Tn : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  hostSetup tD tG n (Dfun n) +
    if SmallCase n (Dfun n) (Gfun (Dfun n)) then tBrute n + 20 else hostMain Tn n U (Dfun n) (Gfun (Dfun n))

def hostLayout (n U D : ℕ) : ℕ :=
  (bitLen U + 1) + 3 * (n * n) + (Nat.sqrt D + 1) + Nat.sqrt D + 2 * (n * n) +
    3 * (n * n + Nat.sqrt D) + 2 * (n * D) + queryCapNat n D

def hostWord (a b n U D g : ℕ) : ℕ :=
  a + b + (4 * D + 4) + (3 * U + 1) + (2 * U + 2) + (2 * n + 1) + Nat.sqrt D * 2 ^ (bitLen U + 1) +
    4 * (16 ^ Nat.clog 2 n * Nat.sqrt D) + n * n * (16 ^ Nat.clog 2 n * Nat.sqrt D) +
    (4 * n ^ 4 + D + 2) + (Nat.sqrt D + g + 1) + (n + pieceSizeNat D g + 1) + 4 * n * g + 100

def hostNeedAt (a b : ℕ) (need : List ℕ → Need) (n U D g : ℕ) : Need :=
  ⟨hostWord a b n U D g + (supNeed need n D (queryCapNat n D)).word,
   chooseCells n U D + hostLayout n U D + (supNeed need n D (queryCapNat n D)).cells + 2,
   2 * Nat.clog 2 n + 8 + (supNeed need n D (queryCapNat n D)).depth⟩

def hostNeed (Dfun Gfun wD wG : ℕ → ℕ) (need : List ℕ → Need) (n U : ℕ) : Need :=
  hostNeedAt (wD n) (wG (Dfun n)) need n U (Dfun n) (Gfun (Dfun n))

def ParamProc (P : Program) (p : ℕ) (f t w : ℕ → ℕ) : Prop :=
  ∀ (lim : Limits) (d x : ℕ) (μ : ℕ → ℤ), 1 ≤ x → (lim.space : ℤ) ≤ lim.word →
    ((w x : ℕ) : ℤ) ≤ lim.word → d + 4 ≤ lim.depth →
    Meets lim P p (d + 1) [(x : ℤ)] μ (t x) fun r μ' => r = (f x : ℕ) ∧ μ' = μ

structure Et17Ctx (P₀ R : Program) (ν : Et17Nums) (Tn : List ℕ → ℕ) (need : List ℕ → Need)
    (Dfun Gfun tD tG wD wG : ℕ → ℕ) : Prop where
  loop : HostCtx P₀ R ν.pS ν.pWriteX ν.pWriteY ν.pScanPairs ν.pScan Tn need
  hSqrt : (P₀ ++ R)[ν.pSqrt]? = some sqrtBody
  hChoose : (P₀ ++ R)[ν.pChoose]? = some (choosePrimeBody ν.ch)
  ch : ChCtx (P₀ ++ R) ν.ch
  hCap : (P₀ ++ R)[ν.pCap]? = some queryCapNatBody
  hCeil : (P₀ ++ R)[ν.pCeil]? = some ceilDivBody
  hBitLen : (P₀ ++ R)[ν.pBitLen]? = some bitLenBody
  hDbl : (P₀ ++ R)[ν.pDbl]? = some dblTableBody
  hResid : (P₀ ++ R)[ν.pResid]? = some residBody
  hResidues : (P₀ ++ R)[ν.pResidues]? = some (residuesBody ν.pResid)
  hClasses : (P₀ ++ R)[ν.pClasses]? = some classesBody
  hChunks : (P₀ ++ R)[ν.pChunks]? = some chunksBody
  dProc : ParamProc (P₀ ++ R) ν.pD Dfun tD wD
  gProc : ParamProc (P₀ ++ R) ν.pG Gfun tG wG
  D_pos : ∀ n, 1 ≤ n → 1 ≤ Dfun n

def hostData (x : TriInst) (D g : ℕ) : HostData :=
  ⟨x.n, D, chosenPrime x.n D x.AB x.BC x.AC, pieceSizeNat D g, queryCapNat x.n D, x.AB, x.BC, x.AC⟩

def aRab (_X : HostData) (U fr : ℕ) : ℕ := fr + (bitLen U + 1)
def aRbc (X : HostData) (U fr : ℕ) : ℕ := aRab X U fr + X.n * X.n
def aRac (X : HostData) (U fr : ℕ) : ℕ := aRbc X U fr + X.n * X.n
def aCls (X : HostData) (U fr : ℕ) : ℕ := aRac X U fr + X.n * X.n
def aCur (X : HostData) (U fr : ℕ) : ℕ := aCls X U fr + (X.p + 1)
def aQi (X : HostData) (U fr : ℕ) : ℕ := aCur X U fr + X.p
def aQj (X : HostData) (U fr : ℕ) : ℕ := aQi X U fr + X.n * X.n
def aCr (X : HostData) (U fr : ℕ) : ℕ := aQj X U fr + X.n * X.n
def aCl (X : HostData) (U fr : ℕ) : ℕ := aCr X U fr + (X.n * X.n + X.p)
def aCw (X : HostData) (U fr : ℕ) : ℕ := aCl X U fr + (X.n * X.n + X.p)
def aX (X : HostData) (U fr : ℕ) : ℕ := aCw X U fr + (X.n * X.n + X.p)
def aY (X : HostData) (U fr : ℕ) : ℕ := aX X U fr + X.n * X.D
def aOut (X : HostData) (U fr : ℕ) : ℕ := aY X U fr + X.n * X.D
def aFr (X : HostData) (U fr : ℕ) : ℕ := aOut X U fr + X.cap

theorem host_places (X : HostData) (U fr : ℕ) :
    aRab X U fr = fr + (bitLen U + 1) ∧ aRbc X U fr = aRab X U fr + X.n * X.n ∧
      aRac X U fr = aRbc X U fr + X.n * X.n ∧ aCls X U fr = aRac X U fr + X.n * X.n ∧
      aCur X U fr = aCls X U fr + (X.p + 1) ∧ aQi X U fr = aCur X U fr + X.p ∧
      aQj X U fr = aQi X U fr + X.n * X.n ∧ aCr X U fr = aQj X U fr + X.n * X.n ∧
      aCl X U fr = aCr X U fr + (X.n * X.n + X.p) ∧ aCw X U fr = aCl X U fr + (X.n * X.n + X.p) ∧
      aX X U fr = aCw X U fr + (X.n * X.n + X.p) ∧ aY X U fr = aX X U fr + X.n * X.D ∧
      aOut X U fr = aY X U fr + X.n * X.D ∧ aFr X U fr = aOut X U fr + X.cap :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def hostAddr (x : TriInst) (X : HostData) (fr : ℕ) : HostAddr :=
  ⟨x.ab, x.bc, x.ac, aRac X x.U fr, aRbc X x.U fr, aQi X x.U fr, aQj X x.U fr, aCr X x.U fr,
    aCl X x.U fr, aCw X x.U fr, aX X x.U fr, aY X x.U fr, aOut X x.U fr, aFr X x.U fr⟩

def et17Loc0 (x : TriInst) (fr : ℕ) : List ℤ :=
  [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def et17LocA (x : TriInst) (fr D g : ℕ) : List ℤ :=
  [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, D, g, (Nat.sqrt D : ℕ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    if SmallCase x.n D g then 1 else 0, 0]

abbrev Et17.locals (x : TriInst) (X : HostData) (fr : ℕ) (g s nch res : ℤ) : List ℤ :=
  [(X.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, X.D, g, s, X.p, X.cap, X.q, X.h, (bitLen x.U : ℕ), (X.n * X.n : ℕ), 0] ++
  [(aRab X x.U fr : ℤ), aRbc X x.U fr, aRac X x.U fr, aCls X x.U fr, aCur X x.U fr,
    aQi X x.U fr, aQj X x.U fr, aCr X x.U fr, aCl X x.U fr, aCw X x.U fr,
    aX X x.U fr, aY X x.U fr, aOut X x.U fr, aFr X x.U fr, (X.n * X.n + X.p : ℕ),
    nch, 0, res, (X.n * X.D : ℕ)]

end Light.Sec3
