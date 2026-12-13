module

public import ThreeSumApsp.Programs.Sec2.Theorem5.AllInstances.BruteForce
public import ThreeSumApsp.Programs.Sec2.Theorem5.Program

@[expose] public section

namespace Light.Sec2

def programThin : Program := program5 ++ [.skip, thinBruteBody, .skip]

end Light.Sec2
