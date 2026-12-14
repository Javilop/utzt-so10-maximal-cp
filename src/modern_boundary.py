"""Charged inputs at 2e16 GeV for a separate, fixed-scale stability check.

The central values below are treated as inputs. No parameter of the UTZT
fit is adjusted here. This is SM evolution without intermediate thresholds.
No neutrino data enter. The two-loop option keeps the scalar quartic at one
loop, since it first affects the Yukawa beta functions at two loops.
"""
import json
import signal
import numpy as np
from scipy.integrate import solve_ivp

# Low boundary in the tadpole-free pure MS scheme (SMDR 1.3, PDG 2026).
# See README for the extraction inputs. V = lambda * (H^dagger H)^2 + ...
MZ = 91.1879
HIGH = 2.e16
INPUT = {
    'yu': 0.00000703626905223406,
    'yc': 0.003553453763470834,
    'yt': 0.9684148754617997,
    'yd': 0.00001538126247800314,
    'ys': 0.000304025794066556,
    'yb': 0.0163100437945459,
    'ye': 0.00000277705950954645,
    'ymu': 0.00058502522673586,
    'ytau': 0.0099374243759546,
    'g3': 1.2123342792933587,
    'g': 0.6509990388860898,
    'gp': 0.3572391095151721,
    'lambda': 0.1396164294869693,
}
ORDER = ('yu','yc','yt','yd','ys','yb','ye','ymu','ytau')
# UTfit Summer 2026 full fit. Three sines and the CKM phase in radians.
CKM = np.array([.2252,.04138,.00369,1.142])
WIDTH = np.array([.0007,.00034,.00007,.020])
A_SM = np.array([41/10,-19/6,-7.])
B_SM = np.array([[199/50,27/10,44/5],[9/10,35/6,12.],[11/10,9/2,-26.]])
K16 = 16 * np.pi**2
ID3 = np.eye(3)
C_Y_TO_G = np.array([[17/10, 1/2, 3/2], [3/2, 3/2, 1/2], [2, 2, 0]])
C_G_TO_Y = np.array([[17/20, 9/4, 8], [1/4, 9/4, 8], [9/4, 9/4, 0]])


def beta_y(y, g2, lam, order):
    # Right-handed rows and left-handed columns, as in Luo and Xiao, Eq. (1).
    hu, hd, he = y.conj().transpose(0, 2, 1) @ y
    tr = np.trace([hu, hd, he], axis1=1, axis2=2).real
    y2 = tr @ np.array([3., 3., 1.])
    gauge = C_G_TO_Y @ g2
    one = (1.5*np.array([hu-hd, hd-hu, he]) + (y2-gauge)[:, None, None]*ID3)
    if order == "one":
        return (y @ one)/K16
    g1, gw, gs = g2  # g_i squared with GUT hypercharge normalization
    if order != "two":
        raise ValueError(f"Unknown Yukawa order: {order}")
    u2, d2, e2 = hu@hu, hd@hd, he@he
    ud, du = hu@hd, hd@hu
    h4 = np.trace(3*(u2+d2)+e2).real
    chi4 = 9/4*(h4-np.trace(ud+du).real/3)
    y4 = gauge[:2]@tr[:2] + 3/4*(g1+gw)*tr[2]
    l = 2*lam  # V = lam (φ†φ)^2 = (l/2)(φ†φ)^2
    common = -chi4 + 1.5*l*l + 2.5*y4
    # Three families, Eqs. (6), (7) and (8).
    common_q = -23/4*gw**2 + 9*gw*gs - 108*gs**2
    esc_u = common + common_q + (9/200+29/15)*g1**2 - 9/20*g1*gw + 19/15*g1*gs
    esc_d = common + common_q - (29/200+1/15)*g1**2 - 27/20*g1*gw + 31/15*g1*gs
    esc_e = common + (51/200+33/5)*g1**2 + 27/20*g1*gw - 23/4*gw**2
    up = (1.5*u2 - ud - du/4 + 11/4*d2 + y2*(5/4*hd-9/4*hu)
          + (223/80*g1 + 135/16*gw + 16*gs-6*l)*hu
          - (43/80*g1 - 9/16*gw + 16*gs)*hd + esc_u*ID3)
    down = (1.5*d2 - du - ud/4 + 11/4*u2 + y2*(5/4*hu-9/4*hd)
            + (187/80*g1 + 135/16*gw + 16*gs-6*l)*hd
            - (79/80*g1 - 9/16*gw + 16*gs)*hu + esc_d*ID3)
    lepton = 1.5*e2 + (-9/4*y2-6*l+387/80*g1+135/16*gw)*he + esc_e*ID3
    return (y @ one)/K16 + (y @ np.array([up, down, lepton]))/K16**2


def beta_g_lambda(y, g, lam, order):
    h = y.conj().transpose(0, 2, 1) @ y
    tr = np.trace(h, axis1=1, axis2=2).real
    y2 = tr @ [3., 3., 1.]
    h4 = np.trace(h@h, axis1=1, axis2=2).real @ [3., 3., 1.]
    g2 = g*g
    gp, gw = (3/5)*g2[0], g2[1]
    dg = A_SM*g**3/K16
    if order == "two":
        dg += g**3*(B_SM@g2-C_Y_TO_G@tr)/K16**2
    dl = (24*lam*lam + (4*y2-3*(3*gw+gp))*lam + 3/8*(2*gw**2+(gw+gp)**2) - 2*h4)/K16
    return dg, dl


def control_top():
    # Check against the single top Yukawa limit.
    v, g1, gw, gs, lam = 0.82, 0.29, 0.37, 1.04, 0.13
    y = np.zeros((3, 3, 3), dtype=complex)
    y[0, 2, 2] = v
    g2 = np.array([g1, gw, gs])
    measured = (beta_y(y, g2, lam, "two")-beta_y(y, g2, lam, "one"))[0, 2, 2]*K16**2/v
    expected = (-12*v**4 + (393/80*g1 + 225/16*gw + 36*gs-12*lam)*v**2 + 6*lam**2
            + 1187/600*g1**2-9/20*g1*gw+19/15*g1*gs-23/4*gw**2+9*gw*gs-108*gs**2)
    np.testing.assert_allclose(measured, expected, rtol=2e-13, atol=2e-13)
    return float(measured.real)


def start(y,ckm,g,lam):
    a,b,c,d = ckm
    A,B,C = np.sqrt(1.-ckm[:3]**2)
    u = np.exp(1j*d)
    v = np.array([[A*C,a*C,c/u],
                  [-a*B-A*b*c*u,A*B-a*b*c*u,b*C],
                  [a*b-A*B*c*u,-A*b-a*B*c*u,B*C]])
    np.testing.assert_allclose(v.conj().T@v, ID3, rtol=0., atol=1e-14)
    U,D,E = [np.diag(s) for s in np.asarray(y).reshape(3,3)]
    matrices = np.array([U,D@v.conj().T,E])
    return np.r_[g,lam,matrices.ravel()]


def read(z):
    y = z[4:].reshape(3,3,3)
    # Right singular vectors of Y are the left-handed mass states.
    sv = [np.linalg.svd(m) for m in y]
    ys = np.concatenate([s[1][::-1] for s in sv])
    v = sv[0][2][::-1] @ sv[1][2][::-1].conj().T
    c = abs(v[0,2])
    C = np.sqrt(1-c*c)
    a,b = abs(v[0,1])/C, abs(v[1,2])/C
    A,B = np.sqrt(1-a*a), np.sqrt(1-b*b)
    den = a*b*c*A*B
    cosd = (abs(v[1,0])**2 - (a*B)**2 - (A*b*c)**2)/(2*den)
    sind = (v[0,0]*v[1,1]*np.conj(v[0,1]*v[1,0])).imag/(C**2*den)
    np.testing.assert_allclose(sind*sind+cosd*cosd, 1., atol=2.e-8, rtol=0.)
    values = np.r_[ys,np.arcsin([a,b,c]),np.arctan2(sind,cosd),z[:3].real]
    if not (np.all(np.isfinite(values)) and np.all(values > 0)):
        raise ArithmeticError('positive spectra and first-quadrant phase required')
    return values


def evolve(z,lo,hi,order,tol=2.e-11):
    def beta(t,z):
        y = z[4:].reshape(3,3,3)
        g,lam = z[:3].real,z[3].real
        dg,dl = beta_g_lambda(y,g,lam,order)
        return np.r_[dg,dl,beta_y(y,g*g,lam,order).ravel()]
    sol = solve_ivp(beta, (np.log(lo),np.log(hi)), z, method='DOP853',
                    rtol=tol,atol=tol*1.e-5)
    if not sol.success or not np.all(np.isfinite(sol.y)):
        raise ArithmeticError(sol.message)
    return sol.y[:,-1]


def comparisons():
    # Antusch, Hinze and Saad (2510.01312v2), Eqs. (2.4-5) and Table 2.
    # This checks the one-loop calculation at 1e16 GeV.
    ckm = np.array([.2251,.04193,.00370,1.139])
    z = start([7.04e-6,.00356,.967,1.54e-5,.000306,.01630,2.77713e-6,.000585042,.0099378],
              ckm,[.461228,.65096,1.2123],.55853/4)
    ahs = read(evolve(z,91.1880,1.e16,'one'))
    expect = np.array([2.87e-6,.00145,.4454,6.5e-6,.000129,.00606,
                       2.6935e-6,.00056745,.009639,.22708,.04743,.00419,1.139,
                       .575240,.52296,.5310])
    diff = np.log(ahs/expect)
    # Huang and Zhou (2009.04851v2), full SM, Tables 2,3,5,6.
    # Fixed mass conversion used in these tables. Keep the CKM data above.
    hz_y = np.array([.00123,.620,168.26,.00267,.05316,2.839,.00048307,.101766,1.72856])
    low = start(hz_y*np.sqrt(2)/246.,ckm,[np.sqrt(5/3)*.357254,.65100,1.2104],.13947)
    hz = read(evolve(low,91.1876,1.e12,'two'))
    hz_ref = np.array([.00056,.283,85.07,.00124,.02476,1.194,.00048388,.101936,1.73194])
    diff2 = np.log(hz[:9]*246/np.sqrt(2)/hz_ref)
    if not (max(abs(diff)) < .01 and max(abs(diff2)) < .01):
        raise ArithmeticError('published control differs by over one percent in log')
    return dict(ahs_log=diff.tolist(),hz_log=diff2.tolist(),top=control_top())


def reference(order):
    y = [INPUT[k] for k in ORDER]
    g = [np.sqrt(5/3)*INPUT['gp'],INPUT['g'],INPUT['g3']]
    def initial(ckm):
        return start(y,ckm,g,INPUT['lambda'])
    z = initial(CKM)
    np.testing.assert_allclose(read(z), np.r_[y,np.arcsin(CKM[:3]),CKM[3],g],
                               atol=1.e-13,rtol=3.e-9)
    end = evolve(z,MZ,HIGH,order)
    back = evolve(end,HIGH,MZ,order)
    result = read(end)
    dback = max(abs(np.log(read(back)/read(z))))
    dtol = max(abs(np.log(read(evolve(z,MZ,HIGH,order,1.e-9))/result)))
    if max(dback,dtol) > 2.e-7:
        raise ArithmeticError('round trip or precision check failed')
    # Width convention for the sensitivity exercise only. Keep the low
    # spectra and gauge inputs fixed. No covariance information assumed.
    def angles(a):
        return read(evolve(initial(a),MZ,HIGH,order))[9:13]
    columns = np.array([(angles(CKM+e)-angles(CKM-e))/2 for e in np.diag(WIDTH)]).T
    return dict(y=dict(zip(ORDER,result[:9].tolist())),ckm_rad=result[9:13].tolist(),
                marginal_rad=np.linalg.norm(columns,axis=1).tolist(),
                columns=columns.tolist(),gauge=result[13:].tolist(),
                round_trip=float(dback),tolerance=float(dtol))


if __name__ == '__main__':
    signal.alarm(60)
    print(json.dumps(dict(comparisons=comparisons(),scale_GeV=HIGH,
                          one=reference('one'),two=reference('two'),control=True),
                     indent=2,allow_nan=False))
