import unittest,random
from dataclasses import replace
from doam import *
class EngineTest(unittest.TestCase):
    def test_examples(self):
        self.assertEqual([value(EQ13,n) for n in range(6)],[12,49,374,6003,21520,150773])
        self.assertEqual([value(HARD,n) for n in range(4)],[76,499,4134,37393])
    def test_solve_verify(self):
        r=discover(EQ13)
        self.assertEqual(r["status"],"CERTIFIED_BY_CRITERION")
        c=dict(r["certificate"]);c["primes"]=tuple(c["primes"])
        self.assertEqual(verify(EQ13,Certificate(**c))["status"],r["status"])
    def test_original_certificate(self):
        c=Certificate(24,64,528,(23,),fingerprint(EQ13))
        self.assertEqual(verify(EQ13,c)["status"],"CERTIFIED_BY_CRITERION")
    def test_tampering(self):
        c=Certificate(24,64,528,(23,),fingerprint(EQ13))
        for bad in (replace(c,primes=(21,)),replace(c,primes=()),replace(c,period=24),replace(c,sequence_sha256="x")):
            self.assertEqual(verify(EQ13,bad)["status"],"UNKNOWN")
        self.assertEqual(verify(HARD,c)["status"],"UNKNOWN")
    def test_zero(self):
        t=(((1,0),(2,1)),((-1,0),(3,2)))
        self.assertEqual(discover(t)["index"],0)
        self.assertEqual(discover(t)["status"],"ZERO")
    def test_hard(self):
        self.assertEqual(discover(HARD)["status"],"UNKNOWN")
    def test_lifting(self):
        for k in range(6):
            for m in (12,36,60,84):
                n=23**k*m
                self.assertEqual(check_at(EQ13,n,23)["residue"],n%(23**(k+1)))
    def test_split_inert_anchor_property(self):
        rng=random.Random(42);checked=0
        for p in (3,5,7,13,17,19,23,29,31,37,41,43):
            for _ in range(35):
                z=(rng.randrange(1,10),rng.randrange(1,10));w=(rng.randrange(1,10),rng.randrange(1,10))
                if norm(z)%p==0 or norm(w)%p==0:continue
                t=(((rng.choice([-2,-1,1,2]),0),z),((rng.choice([-2,-1,1,2]),0),w))
                mask=cancellation_mask(t,p);D=len(mask)
                for r in (r for r,a in enumerate(mask) if a):
                    for k in (0,1,3):
                        n=p**k*(1+((r*pow(p**k,-1,D)-1)%D))
                        if n//p**k%p==0:n+=p**k*D
                        self.assertEqual(value(t,n,p**(k+1)),n%p**(k+1));checked+=1
        self.assertGreater(checked,0)
    def test_batch(self):
        seqs=[EQ13,HARD,(((1,0),(8,1)),((-1,0),(-4,7)))]
        a=discover_many(seqs);b=[discover(t) for t in seqs]
        self.assertEqual(a,b)
    def test_modular_power(self):
        rng=random.Random(2)
        for _ in range(100):
            z=(rng.randrange(-9,10),rng.randrange(-9,10));n=rng.randrange(50);M=rng.randrange(2,100)
            self.assertEqual(powg(z,n,M),tuple(x%M for x in powg(z,n)))
    def test_validation(self):
        for t in ([],[[[True,0],[1,1]]],[[[1,2,3],[1,1]]]):
            with self.assertRaises(ValueError):discover(t)
        with self.assertRaises(ValueError):discover(EQ13,prime_limit=999)
        with self.assertRaises(ValueError):value(EQ13,-1)
if __name__=="__main__":unittest.main(verbosity=2)
