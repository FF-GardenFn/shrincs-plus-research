"""Run the accepted calibration before doing ANY candidate calculation.
python3 work/kill_test.py [--exact] [--search]
"""
import argparse
import calibrate
import line_model as lm
import line_physical
from line_upper import bound

def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--exact',action='store_true',help='print rational probability endpoints')
    ap.add_argument('--search',action='store_true',help='also run the finite neighbourhood')
    opt=ap.parse_args()
    try:
        calibrate.run()
    except (AssertionError, ArithmeticError) as e:
        raise SystemExit('NOT REPRODUCED') from e
    lo,g=lm.run()
    line_physical.checks()
    direct,deep=bound()
    hi=direct+deep
    assert lm.ALLOW < g*lo <= g*hi
    print('upper components',lm.bits(direct),lm.bits(deep))
    print('upper conditional',lm.bits(hi),'raw',lm.bits(g*hi),'margin',lm.bits(lm.ALLOW/(g*hi)))
    if opt.exact:
        for name,x in [('lower',lo),('upper',hi),('allowance',lm.ALLOW)]:
            print(name,'exact',x)
    if opt.search:
        from route_search import search
        search()

if __name__=='__main__':run()
