from certo import NonnegSpec
from z3 import Real

def spec():
    x = Real("x")
    return NonnegSpec(poly=1+7*x-(1+x)**3,box={"x":(0,1)},
                      title="Cubic estimate for the offset x=t/R")

