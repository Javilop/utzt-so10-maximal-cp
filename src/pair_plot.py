"""Plot the distinct lepton predictions of a certified pair.
Run pair_plot.py results/equal.json work/pair.pdf. No optimizer or import
from the fitting code. Float values here are for plotting only.
"""
import json
import math
import os
from pathlib import Path
import signal
import sys
import tempfile


def check(ok):
    if not ok:
        raise ValueError('check paired certificate, mixing identities and destination')


def mid(iv, width=1.e-12):
    a,b = map(float,iv)
    check(0<=b-a<=width)
    return (a+b)/2


def main():
    check(len(sys.argv)==3)
    src = json.loads(Path(sys.argv[1]).read_bytes())
    dest = Path(sys.argv[2])
    check(src['control'] is True and not src['errors'] and len(src['results'])==2)
    check(dest.suffix=='.pdf' and not dest.exists())
    p,q = (float(src['fixed'][k]) for k in ('s13','s12'))
    check(0<p<1 and 0<q<1)
    out = []
    for row,sign in zip(src['results'],(1,-1)):
        m = row['prediction']
        check(sign*math.sin(mid(row['box']['alpha']))>0 and m['code_interior'])
        check(max(mid(m[k]) for k in ('chi_sided','chi_code','chi_narrow'))<4)
        delta = mid(m['delta_deg'],2.1e-5)
        r = mid(m['s23'])
        check(0<r<1)
        x,y = math.cos(math.radians(delta)),math.sin(math.radians(delta))
        K = 2*math.sqrt(p*q*(1-q)*r*(1-r))
        check(abs(0.5*(1-p)*K*y-mid(m['J']))<1.e-8)
        f1 = q*(1-r)+(1-q)*r*p+K*x
        f2 = (1-q)*(1-r)+q*r*p-K*x
        f3 = r*(1-p)
        check(min(f1,f2,f3)>0 and max(f1,f2,f3)<.5 and abs(f1+f2+f3-1)<1.e-14)
        out.append(dict(id=row['id'],sign=sign,phase=delta,x=x,y=y,mu=[f1,f2,f3]))
    u,v = out
    check(u['x']<0<v['x'] and min(u['y'],v['y'])>0)
    check(abs(u['mu'][2]-v['mu'][2])<1.e-13 and v['mu'][0]-u['mu'][0]>.06)

    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.lines import Line2D
    blue,red,ink = '#005b8f','#b53e0b','#1a2636'
    plt.rcParams.update({'font.family':'STIXGeneral','mathtext.fontset':'stix',
                         'font.size':10,'pdf.fonttype':42,'axes.linewidth':.6,
                         'axes.edgecolor':ink,'text.color':ink,'axes.labelcolor':ink,
                         'xtick.color':ink,'ytick.color':ink})
    fig,(a,b) = plt.subplots(1,2,figsize=(6.55,2.50),gridspec_kw={'width_ratios':[1.04,1]})
    fig.subplots_adjust(left=.085,right=.973,bottom=.206,top=.794,wspace=.31)
    for ax in (a,b):
        ax.spines[['top','right']].set_visible(False)
        ax.tick_params(direction='out',length=3,width=.6,pad=3)
    a.set(xlim=(-1.05,1.05),ylim=(0,1.12),xticks=[-1,-.5,0,.5,1],
          yticks=[0,.5,1],xlabel=r'$\cos\delta_\ell$',ylabel=r'$\sin\delta_\ell$')
    a.set_aspect('equal')
    arc = [math.radians(i/4) for i in range(721)]
    a.plot([math.cos(t) for t in arc],[math.sin(t) for t in arc],lw=.85,color='#8492a1')
    a.axvline(0,color='#8492a1',lw=.65,ls=(0,(3,3)))
    b.set(xlim=(0,.50),ylim=(.42,3.58),xticks=[0,.1,.2,.3,.4,.5],yticks=[1,2,3],
          yticklabels=[r'$\nu_1$',r'$\nu_2$',r'$\nu_3$'],xlabel=r'$|U_{\mu i}|^2$')
    b.invert_yaxis()
    b.grid(axis='x',color='#d8dfe6',linewidth=.45)
    for i,(l,h) in enumerate(zip(u['mu'],v['mu'])):
        b.plot([l,h],[i+1,i+1],color='#8492a1',lw=.9,zorder=2)
    legends = []
    for row,col,marker,size,label in [(u,blue,'o',8,r'$\sin\phi_1>0$'),(v,red,'D',4.3,r'$\sin\phi_1<0$')]:
        style = dict(marker=marker,ms=size,mew=1.1,mec=col,mfc='white' if col==blue else col,
                     ls='none',zorder=3 if col==blue else 4)
        a.plot([0,row['x']],[0,row['y']],color=col,lw=.9)
        a.plot(row['x'],row['y'],**style)
        b.plot(row['mu'],[1,2,3],**style)
        legends.append(Line2D([],[],**style,label=label+fr'   ($\delta_\ell={row["phase"]:.1f}^\circ$)'))
    fig.legend(handles=legends,loc='upper center',frameon=False,ncol=2,
               handlelength=1,handletextpad=.5,columnspacing=2,borderaxespad=.3)
    with dest.open('xb') as f:
        fig.savefig(f,format='pdf',metadata={'Title':'Different lepton predictions for identical fit inputs',
                                             'CreationDate':None,'ModDate':None})
    plt.close(fig)
    print(json.dumps(dict(control=True,matplotlib=matplotlib.__version__,branches=out),indent=1))


if __name__=='__main__':
    signal.alarm(180)
    with tempfile.TemporaryDirectory() as cache:
        os.environ.setdefault('MPLCONFIGDIR', cache)
        main()
