"""Figure 1. Read the JSON output of certificate.py. Optional second
argument is the output PDF path. Uses sided errors from Eqs. (20)-(22).
No import from the original scan, or from the interval evaluator.
"""
from pathlib import Path
import json
import os
import signal
import sys
import tempfile


def check(ok):
    if not ok:
        raise ValueError('check certificate, widths, pulls and destination')


def mid(pair):
    a,b = map(float,pair)
    check(a<=b and b-a<1.e-12)
    return (a+b)/2


def main():
    check(len(sys.argv) in (2,3))
    src = json.loads(Path(sys.argv[1]).read_bytes())
    dest = Path(sys.argv[2]) if len(sys.argv)==3 else Path(__file__).with_name('pulls.pdf')
    check(src['control'] is True and dest.suffix=='.pdf' and not dest.exists())
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    labels = [r'$\theta_{12}^q$',r'$\theta_{23}^q$',r'$\theta_{13}^q$',r'$\delta_q$',
              r'$s_{12}^2$',r'$s_{23}^2$',r'$s_{13}^2$',r'$\Delta m^2_{21}$',r'$\Delta m^2_{31}$']
    centre = [13.028,2.783,.2408,69.16,.3036,.470,.02249,7.388e-5,2.509e-3]
    below = [.034,.034,.0074,3.09,.0064,.014,.00057,7.8e-7,2.5e-5]
    above = [.034,.034,.0074,3.09,.0064,.017,.00057,7.8e-7,2.7e-5]
    blue,red,ink = '#005b8f','#b53e0b','#1a2636'
    plt.rcParams.update({'font.family':'STIXGeneral','mathtext.fontset':'stix',
                         'font.size':10,'pdf.fonttype':42,'axes.linewidth':.6,
                         'axes.edgecolor':ink,'text.color':ink,'axes.labelcolor':ink,
                         'xtick.color':ink,'ytick.color':ink})
    fig,ax = plt.subplots(figsize=(6.55,2.86))
    fig.subplots_adjust(left=.095,right=.986,bottom=.152,top=.825)
    ax.spines[['top','right']].set_visible(False)
    ax.tick_params(direction='out',length=3,width=.6,pad=3)
    ax.set(xlim=(-.48,8.48),ylim=(-1.12,2.35),xticks=range(9),xticklabels=labels,
           yticks=[-1,0,1,2],ylabel='Signed pull')
    ax.axhline(0,color=ink,lw=.7)
    ax.axvline(3.5,color='#8492a1',lw=.65,ls=(0,(3,3)))
    ax.set_axisbelow(True)
    ax.grid(axis='y',color='#d8dfe6',linewidth=.45)
    out = {}
    for key,phase,colour,mark,off in [('A',90,blue,'o',-.097),('B',270,red,'D',.097)]:
        row = src[key]
        crossing = row['crossing']
        obs = row['ckm']+[crossing[k] for k in ('s12','s23','s13','d21','d31')]
        check(len(obs)==9 and mid(crossing['J'])*(180-phase)>0)
        val = [mid(pair)-target for pair,target in zip(obs,centre)]
        pull = [x/(dn if x<0 else up) for x,dn,up in zip(val,below,above)]
        total = sum(v*v for v in pull)
        check(abs(total-mid(crossing['chi2']))<1.e-9)
        check(min(pull)>-1.11 and max(pull)<2.33)
        if key=='B':
            check(pull[3]>2 and total-4<.22)
        xs = [i+off for i in range(9)]
        ax.vlines(xs,0,pull,color=colour,lw=1.1,zorder=2)
        ax.plot(xs,pull,ls='none',marker=mark,mec=colour,mew=1.1,
                mfc='white' if key=='A' else colour,ms=5,zorder=3,
                label=key+fr'  ($\delta_\ell={phase}^\circ$)')
        out[key]=dict(pulls=pull,total=total,quark_phase=pull[3]**2,
                      other_eight=total-pull[3]**2)
    ax.legend(ncol=2,loc='lower center',bbox_to_anchor=(.50,1.02),frameon=False,
              handlelength=1.35,handletextpad=.45,columnspacing=2,borderaxespad=0)
    with dest.open('xb') as f:
        fig.savefig(f,format='pdf',metadata={'Title':'Pulls at the two phase crossings',
                                             'CreationDate':None,'ModDate':None})
    plt.close(fig)
    print(json.dumps(dict(control=True,matplotlib=matplotlib.__version__,**out)))


if __name__=='__main__':
    signal.alarm(180)
    with tempfile.TemporaryDirectory() as cache:
        os.environ.setdefault('MPLCONFIGDIR', cache)
        main()
