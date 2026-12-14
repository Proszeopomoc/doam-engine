import OAI.NumberTheory.EffectiveVojta.Problem

/-! Candidate finite payload for X=P1 x P1, one affine chart A2.
This is NOT a proof of Problem.Encoded or correctness of a cut.
All points of the actual orbit lie in this chart. -/
namespace DOAMToricVojtaInput
open OAI.NumberTheory.EffectiveVojta

def Kcode : Coeff := [(1,1),(0,1),(1,1)]
def onePoly : Poly := [([],[(1,1)])]
def xPoly : Poly := [([0],[(1,1)])]
def yPoly : Poly := [([1],[(1,1)])]
def xyPoly : Poly := [([0,1],[(1,1)])]
def affinePlane : EqPatch := (2,[])
-- Segre coordinates ordered [1,x,y,xy].
def segre : Recipe := [(0,[],[],[onePoly,xPoly,yPoly,xyPoly])]
def trivial : Recipe := [(0,[],[],[onePoly])]
-- Candidate for both O(1,1) height presentations.
def height : HeightCode := (segre,trivial)
-- On the Segre surface z0*z3*(z3+z1+z2+68*z0)=0.
-- Each monomial is homogeneous of degree 3 in the FOUR coordinates.
def boundary : Poly :=
  [([0,3,3],[(1,1)]),([0,3,1],[(1,1)]),
   ([0,3,2],[(1,1)]),([0,3,0],[(68,1)])]
def guards : List Coeff := [[(2,1)],[(5,1)],[(13,1)],[(17,1)],[(67,1)]]
def contact : ContactCode := (guards,true,[(segre,[boundary])])
def packet : Packet := (height,height,contact)
def input : Input := ((Kcode,[(affinePlane,packet)]),(1,(1,2)))
-- Negative control: misses (-2,-2) and 46 other tested points for C=-1.
def trialCut : Cut :=
  (0,[([0,0,1,1],[(1,1)]),([0,0,1],[(69,1)]),
      ([0,0],[(68,1)]),([0,1,1],[(69,1)]),
      ([0,1],[(4761,1)]),([0],[(4692,1)]),
      ([1,1],[(68,1)]),([1],[(4692,1)]),([],[(4624,1)])])

end DOAMToricVojtaInput
