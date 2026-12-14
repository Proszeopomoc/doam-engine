import OAI.NumberTheory.EffectiveVojta.Problem

/-! Alternative finite payload over Q (not a proof of Encoded).
One A2 patch; standard O(1,1) heights; homogeneous contact at all primes. -/
namespace DOAMRationalVojtaInput
open OAI.NumberTheory.EffectiveVojta

def Kcode : Coeff := [(0,1),(1,1)]
def onePoly : Poly := [([],[(1,1)])]
def tPoly : Poly := [([0],[(1,1)])]
def sPoly : Poly := [([1],[(1,1)])]
def tsPoly : Poly := [([0,1],[(1,1)])]
def affinePlane : EqPatch := (2,[])
def segre : Recipe := [(0,[],[],[onePoly,tPoly,sPoly,tsPoly])]
def trivial : Recipe := [(0,[],[],[onePoly])]
def height : HeightCode := (segre,trivial)
-- (z0^2+z1^2+z2^2+z3^2)*(38*z0-z1+z2-30*z3).
def boundary : Poly :=
  ([0,1,2,3] : List Nat).flatMap fun j =>
    [([j,j,0],[(38,1)]),([j,j,1],[(-1,1)]),
     ([j,j,2],[(1,1)]),([j,j,3],[(-30,1)])]
def contact : ContactCode := ([],true,[(segre,[boundary])])
def packet : Packet := (height,height,contact)
def input : Input := ((Kcode,[(affinePlane,packet)]),(1,(1,2)))
def prescribedConstant : Int := 64

end DOAMRationalVojtaInput
