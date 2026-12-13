import unittest
from doam import *
from recurrence import *
from extended import *
from geometry import hard_geometry,hard_square_sieve
C=(-4225,8970,-5267,532,-19,10)
U=(12,49,374,6003,21520,150773)
class TestV11(unittest.TestCase):
    def test_import_eq13(self):
        t=decompose(C,U)
        self.assertIsNotNone(t)
        self.assertEqual([value(t,n) for n in range(24)],[value(EQ13,n) for n in range(24)])
        self.assertEqual(solve_recurrence(C,U)["status"],"CERTIFIED_BY_CRITERION")
    def test_import_hard(self):
        u=tuple(value(HARD,n) for n in range(6))
        t=decompose(C,u)
        self.assertIsNotNone(t)
        self.assertEqual([value(t,n) for n in range(24)],[value(HARD,n) for n in range(24)])
    def test_import_reject(self):
        self.assertIsNone(decompose(C,tuple(x+1 for x in U)))
        self.assertIsNone(decompose(C,U,root_bound=2))
    def test_generic_cycle(self):
        r=solve_recurrence((3,),(1,))
        self.assertEqual(r["status"],"CERTIFIED_BY_MODULAR_CYCLE")
        self.assertEqual(verify_modular((3,),(1,),r["certificate"])["status"],r["status"])
        self.assertEqual(verify_modular((3,),(2,),r["certificate"])["status"],"UNKNOWN")
    def test_generic_zero(self):
        self.assertEqual(solve_recurrence((0,),(1,))["index"],1)
    def test_multi(self):
        r=extend(EQ13)
        self.assertEqual(r["status"],"CERTIFIED_BY_CRITERION")
        a=extend_many([EQ13,HARD])
        self.assertEqual(a[0]["status"],r["status"])
        self.assertEqual(a[1]["status"],"UNKNOWN")
    def test_geometry(self):
        for k in range(20):
            self.assertEqual(hard_geometry(k)["exact_value"],value(HARD,2*k))
            self.assertEqual(hard_geometry(k,17)["value_mod"],value(HARD,2*k,17))
        r=hard_square_sieve((5,7,8,11,13,16,17,19))
        self.assertTrue(all(x["survivors"]<=x["tested"] for x in r["rows"]))
    def test_modular_cycle_tamper(self):
        r=solve_recurrence((3,),(1,))["certificate"]
        self.assertEqual(verify_modular((3,),(1,),dict(r,modulus=3))["status"],"UNKNOWN")
if __name__=="__main__":unittest.main(verbosity=2)
