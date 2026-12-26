from certo import NonnegSpec
from fractions import Fraction
from z3 import Real

def spec():
    x = Real("x")
    # x=1/p, R=p^2, s=(p^2+1)(p+1). Retain an explicit positive margin.
    margin = 1 - 2*x - 3*x**2 - 2*x**3 - 4*x**4
    return NonnegSpec(poly=margin-Fraction(17,64),box={"x":(0,Fraction(1,4))},
                      title="Twice x^4 times W(R+1)-s-R is at least 17/64")

