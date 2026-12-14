"""Exact rational checks for the inverted-ordering SO(10) corollary.

Use only the original charged table and the quark inequalities of Appendix A.
The lepton bound is checked separately by mass_bounds.py. All masses in eV.
"""
from fractions import Fraction as f
import json
import signal


def check(ok):
    if not ok:
        raise ArithmeticError('failed inequality')


def main():
    yu,yc,yt,yd,ys,yb,ye,ym,ytau = map(f,
        '2.54e-6 .00137 .428 6.56e-6 .000124 .0057 .00000270341 .000570705 .009702'.split())
    # CKM phase range from both definitions, with sqrt(10) < 3.17.
    d = f('3.17')
    check(d*d>10 and 59<f('69.16')-d*f('3.09')<f('69.16')+d*f('3.09')<80)
    check(f(59)*f('3.142')/180 < f('1.207')-d*f('.054'))
    check(f('1.207')+d*f('.054') < f(80)*f('3.141')/180)
    a = f(59)*f('3.141')/180
    check(1-a*a/2+a**4/24<f('.52'))
    omega = yd/(ys+yd)
    check(f('.0502')<omega<f('.0503'))
    check(yb/ys+yb/yd<916)
    check(f('.051')**2<f('.00261') and f('.0047')**2<f('.000023'))
    check(f('.0519')<f('.228')**2 and f('.0519')-omega<f('.0017'))
    check(omega-f('.0498')<f('.0017') and f('.0519')+omega<1)
    mix = 916*(f('.00261')*f('.0017')+max(f('.000023'),
               2*f('.228')*f('.051')*f('.0047')*f('.52')))
    check(mix<f('.057'))
    other = f('.057')+f('.00001')+f('.016')
    check(f('.923')<f('.997')-other and 1+other<f('1.074'))
    check(f('.015')/f('.70')+f('.00077')/f('.70')**2<=f('.023'))
    check(f('.923')-f('.023')>=f('.90') and f('1.074')+f('.023')<f('1.10'))
    check(f('.20')*yt>=f('.0856'))
    check(f('.00546')*ytau/(f('.15625')*yb)<f('.060'))
    check((yc-yu)/yt<f('.004') and (ys-yd)/yb<f('.021'))
    check((ytau-ym-ye)/yb>f('1.60'))
    check(1-f('.128')<f('.9')*f('.979')/f('1.004'))
    check(f('1.10')*f('1.021')/f('.996')<1+f('.128'))
    gap = f('.90')*f('1.60')/f('1.004')-f('.060')-f('.128')
    check(gap>0 and f('.128')/gap<f('.103'))
    check(f('.0856')*f('.94')/(4*(1+f('.103')*f('1.06')))>f('.018'))
    check(4*f('.06')/f('.94')+12*f('.103')<f('1.5'))
    solar,atmos = f('.000079'),f('.002570')
    m2 = f('.018')*(12-f('2.25')*f('1.7'))
    check(m2>f('.147'))
    check(f('.147')**2-solar>f('.146')**2)
    check(f('.147')**2-atmos>f('.137')**2)
    check(f('.147')+f('.146')+f('.137')>=f('.430'))
    check(f('.056')**2-solar>f('.055')**2)
    check(f('.056')**2-atmos>f('.023')**2)
    check(f('.056')+f('.055')+f('.023')>f('.133'))
    check(f('.056')/f('.018')<f('3.12'))
    return dict(control=True,quark_mix_upper=str(mix),h_upper=str(f('.128')/gap),
                m2_program_lower_eV=str(m2),sum_program_lower_eV='0.430',
                mL_minus_2p25_mR_upper_if_sum_below_0p133_eV='3.12')


if __name__=='__main__':
    signal.alarm(10)
    print(json.dumps(main(),indent=2))
