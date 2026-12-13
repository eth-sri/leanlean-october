module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.InstanceCount
public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Text

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

theorem not_smallCase_iff {n D g : ℕ} : ¬ SmallCase n D g ↔ BigCase n D g := by
  unfold SmallCase; exact ⟨fun h => ⟨by omega, by omega, by omega, by omega⟩, fun ⟨_, _, _, _⟩ => by omega⟩

theorem hostData_p_le (x : TriInst) {D : ℕ} (g : ℕ) (hD : 16 ≤ D) : (hostData x D g).p ≤ Nat.sqrt D :=
  chosenPrime_le_sqrt x.AB x.BC x.AC hD

theorem two_le_hostData_p (x : TriInst) {D : ℕ} (g : ℕ) (hD : 16 ≤ D) : 2 ≤ (hostData x D g).p :=
  two_le_chosenPrime x.AB x.BC x.AC hD

theorem hostData_m_le {x : TriInst} {D g : ℕ} (h : BigCase x.n D g) : (hostData x D g).m ≤ 4 * x.n * g :=
  HostData.m_le h (chosenPrime_mem x.AB x.BC x.AC h.sixteen_le)

theorem hostData_valid {x : TriInst} {μ : ℕ → ℤ} {fr D g : ℕ} (hpre : x.Pre μ fr) (h : BigCase x.n D g) :
    (hostData x D g).Valid :=
  HostData.valid_of_params h (chosenPrime_mem x.AB x.BC x.AC h.sixteen_le) hpre.lenAB hpre.lenBC hpre.lenAC

theorem aFr_le {x : TriInst} {D g : ℕ} (hD : 16 ≤ D) (fr : ℕ) :
    aFr (hostData x D g) x.U fr ≤ fr + hostLayout x.n x.U D := by
  have hp := chosenPrime_le_sqrt (n := x.n) x.AB x.BC x.AC hD
  simp only [aFr, aOut, aY, aX, aCw, aCl, aCr, aQj, aQi, aCur, aCls, aRac, aRbc, aRab, hostLayout, hostData]
  omega

theorem le_word_of_le_hostWord {lim : Limits} {d a b : ℕ} {need : List ℕ → Need} {n U fr D g : ℕ}
    (hok : (hostNeedAt a b need n U D g).Ok lim fr d) {z : ℕ}
    (hz : z ≤ hostWord a b n U D g := by unfold hostWord; omega) : ((z : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast hz.trans (Nat.le_add_right _ _)) hok.word

theorem choosePre_of_ok {lim : Limits} {d a b : ℕ} {need : List ℕ → Need} {x : TriInst} {μ : ℕ → ℤ}
    {fr D g : ℕ} (hpre : x.Pre μ fr) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    ChoosePrimePre lim (d + 1) μ x D fr :=
  { space_le := hok.space, inst := hpre, cells := by have := hok.cells; dsimp [hostNeedAt] at this; omega
    wordD := le_word_of_le_hostWord hok, wordU := le_word_of_le_hostWord hok, wordN := le_word_of_le_hostWord hok
    wordDbl := le_word_of_le_hostWord hok, wordStr := le_word_of_le_hostWord hok, wordSum := le_word_of_le_hostWord hok
    depth := by have := hok.depth; dsimp [hostNeedAt] at this; omega }

end Light.Sec3
