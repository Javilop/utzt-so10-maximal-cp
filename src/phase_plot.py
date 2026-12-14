"""Figure 2. Run with the extracted upstream root and an output PDF path,
or with no arguments in the review tree. No upstream code is imported.
"""
from pathlib import Path
from hashlib import sha256
import io
import json
import os
import signal
import sys
import tempfile
import zipfile

REV = '5895de5e1a34de49df43df7e4ccbb7198ef87c29'
SOURCE = 'Data/optimized_good_mm.dat'
HASH = '77c58b8ef2eb1d827a6bb4e0985cdf1d686c69baf7db7c05e75850268358f525'


def check(ok):
    if not ok:
        raise ValueError('check data, columns and destination')


def main():
    here = Path(__file__).resolve().parent
    if len(sys.argv)==3:
        raw = (Path(sys.argv[1])/SOURCE).read_bytes()
        dest = Path(sys.argv[2])
    else:
        check(len(sys.argv)==1)
        with zipfile.ZipFile(here.parents[1]/'common/biblioteca/original/UTZT_SO10_5895de5e.zip') as archive:
            raw = archive.read('UTZT_SO10-'+REV+'/'+SOURCE)
        dest = here/'phase_scan.pdf'
    check(dest.suffix=='.pdf' and not dest.exists() and sha256(raw).hexdigest()==HASH)
    import numpy as np
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.lines import Line2D
    arr = np.loadtxt(io.BytesIO(raw),skiprows=1)
    check(arr.shape==(21135,22))
    y,x = arr[:,0],arr[:,17]
    cut = y<4
    check(cut.sum()==4992 and np.all((x>=0)&(x<=360)&(y>=0)&(y<10)))
    check(not np.any(cut&(x>=85)&(x<=95)))
    # The ordinate uses the code-input statistic for both the scan and
    # the crossings, rounded to six decimal places for the latter.
    blue,red,ink = '#005b8f','#b53e0b','#1a2636'
    plt.rcParams.update({'font.family':'STIXGeneral','mathtext.fontset':'stix',
                         'font.size':10,'pdf.fonttype':42,'axes.linewidth':.6,
                         'axes.edgecolor':ink,'text.color':ink,'axes.labelcolor':ink,
                         'xtick.color':ink,'ytick.color':ink})
    fig,ax = plt.subplots(figsize=(6.55,3.06))
    fig.subplots_adjust(left=.085,right=.974,bottom=.18,top=.845)
    ax.spines[['top','right']].set_visible(False)
    ax.tick_params(direction='out',length=3,width=.6,pad=3)
    ax.set(xlim=(0,360),ylim=(0,10.05),xticks=range(0,361,45),yticks=range(0,11,2),
           xlabel=r'$\delta_\ell$ (degrees)',ylabel=r'$\chi^2$ (code inputs)')
    ax.set_axisbelow(True)
    ax.grid(axis='y',color='#d8dfe6',linewidth=.45)
    for mask,colour,size,alpha in ((~cut,'#6b798a',3,.38),(cut,blue,4,.65)):
        ax.scatter(x[mask],y[mask],s=size,c=colour,edgecolors='none',alpha=alpha,
                   rasterized=True,zorder=2)
    ax.axhline(4,ls=(0,(4,3)),color=ink,lw=.85,zorder=3)
    for a,b in ((54,80),(142,218)):
        ax.plot([a,b],[4,4],lw=3.0,color=ink,solid_capstyle='butt',zorder=4)
    for phase,score,title,offset in ((90,.729703,'A',(9,5)),(270,4.187691,'B',(12,12))):
        ax.plot(phase,score,'D',ms=6.9,mfc=red,mec='white',mew=.85,zorder=5)
        ax.annotate(title,xy=(phase,score),xytext=offset,textcoords='offset points',
                    fontsize=11,color=red,fontweight='bold',ha='left',va='center',
                    bbox=dict(fc='white',ec='none',pad=.65,alpha=.94),zorder=6)
    marks = [Line2D([],[],c=col,marker='o',ms=4,ls='none') for col in (blue,'#6b798a')]
    marks += [Line2D([],[],c=ink,lw=3),Line2D([],[],c=red,marker='D',ms=5,ls='none')]
    ax.legend(marks,[r'$\chi^2<4$',r'$4\leq\chi^2<10$','Reported intervals','Crossings'],
              ncol=4,loc='lower center',bbox_to_anchor=(.50,1.02),frameon=False,
              handlelength=1.5,handletextpad=.45,columnspacing=1.4,borderaxespad=0)
    with dest.open('xb') as f:
        fig.savefig(f,format='pdf',dpi=420,
                    metadata={'Title':'Leptonic phase and nine-input statistic',
                              'CreationDate':None,'ModDate':None})
    plt.close(fig)
    print(json.dumps(dict(control=True,rows=len(x),strict=int(cut.sum()),source=HASH,
                          sha256=sha256(dest.read_bytes()).hexdigest(),
                          matplotlib=matplotlib.__version__,numpy=np.__version__)))


if __name__=='__main__':
    signal.alarm(180)
    with tempfile.TemporaryDirectory() as cache:
        os.environ.setdefault('MPLCONFIGDIR', cache)
        main()
