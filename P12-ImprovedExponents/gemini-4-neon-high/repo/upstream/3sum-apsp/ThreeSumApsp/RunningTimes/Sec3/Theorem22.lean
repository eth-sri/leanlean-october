module

public import ThreeSumApsp.Machine.PolylogIsLittleO
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Program
public import ThreeSumApsp.Programs.Sec3.Theorem21a.Convolution.TimeBound
public import ThreeSumApsp.Programs.Sec3.Theorem21b.Apsp.TimeBound
public import ThreeSumApsp.Programs.Sec3.Theorem21b.MinPlus.TimeBound
public import ThreeSumApsp.RunningTimes.FromClaims.Bounds
public import ThreeSumApsp.RunningTimes.Sec3.Theorem19
public import ThreeSumApsp.RunningTimes.Sec3.Theorem22.ApspLayout
public import ThreeSumApsp.RunningTimes.Sec3.Theorem22.MinPlusLayout
public import ThreeSumApsp.RunningTimes.Sec3.Theorem22.ThreeSumLayout
public import ThreeSumApsp.TimeClaims.Sec3.Theorem21_22
public import ThreeSumApsp.Util.Asymptotics.LogU

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

theorem claim_theorem_21a : Claim.Theorem_21a lightModel :=
  Theorem21a.of_CH20_VW13 _ ChanHe.claim_CH20_Theorem_5_1 claim_VW13_Theorem_4_3

theorem threeSum_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) {a : ℝ} (ha : 2 - δ / 2 < a) :
    SolvedInTime EndStatement.ThreeSum a 0 :=
  FromClaims.solvedInTime_of_claim realized_threeSum
    ((threeSum_of_uniform_theorem_21a _ e hδ hu claim_theorem_21a).mono
      fun _ hf => hf.upperBigOPow ha)

end Light.Sec3
