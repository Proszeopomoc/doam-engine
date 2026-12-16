namespace DOAMFinalThree
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def mul (m : Int) (a b : Int × Int) : Int × Int :=
  ((a.1*b.1-a.2*b.2)%m,(a.1*b.2+a.2*b.1)%m)

def power (m : Int) (a : Int × Int) (n : Nat) : Nat → Int × Int
  | 0 => (1,0)
  | fuel+1 => if n=0 then (1,0) else
      let b := power m a (n/2) fuel
      let c := mul m b b
      if n%2=0 then c else mul m c a

def readout (m : Int) (j : Nat) : Int :=
  let n := 4+48*j
  let x := power m (8,1) n 2048
  let y := power m (-4,7) n 2048
  ((n:Int)+68*x.1+8*y.1-2*y.2)%m


theorem phase_42_137363 : (630899531250280531926511:Nat)%137363^2=0 ∧ (630899531250280531926511:Nat)%137363^3≠0 ∧ (1143588681929538818961974:Nat)%137363^3=0 ∧ (107731:Nat)+18766+10866=1*137363 ∧ readout (137363^3) 630899531250280531926511=0 ∧ readout (137363^2) 1143588681929538818961974=0 ∧ readout (137363^3) 1143588681929538818961974≠0 := by decide

theorem phase_43_137587 : (587255198344042822530950:Nat)%137587^2=0 ∧ (587255198344042822530950:Nat)%137587^3≠0 ∧ (722980947168108573692420:Nat)%137587^3=0 ∧ (99452:Nat)+56891+118831=2*137587 ∧ readout (137587^3) 587255198344042822530950=0 ∧ readout (137587^2) 722980947168108573692420=0 ∧ readout (137587^3) 722980947168108573692420≠0 := by decide

theorem phase_44_139747 : (1078620654765438869323626:Nat)%139747^2=0 ∧ (1078620654765438869323626:Nat)%139747^3≠0 ∧ (1396986450080279620861728:Nat)%139747^3=0 ∧ (464:Nat)+122382+16901=1*139747 ∧ readout (139747^3) 1078620654765438869323626=0 ∧ readout (139747^2) 1396986450080279620861728=0 ∧ readout (139747^3) 1396986450080279620861728≠0 := by decide

#print axioms phase_42_137363
#print axioms phase_43_137587
#print axioms phase_44_139747
end DOAMFinalThree
