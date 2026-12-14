"""Prepare pinned upstream inputs for the numerical checks. Offline by default.

Use a new private destination outside the tracked material. The upstream Python
file is treated as data here. This helper never imports it or runs a scan.
"""
import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

REPO = Path(__file__).resolve().parents[1]
REV = '5895de5e1a34de49df43df7e4ccbb7198ef87c29'
URL = 'https://codeload.github.com/YeLingZhou/UTZT_SO10/zip/'+REV
UPSTREAM = {
    'Code/so10_scan.py':'fb5a2afa5d418aa84ff5fe598fa4bbdfa1a291563569a55713c5926bb21a32fd',
    'Data/optimized_good_mm.dat':'77c58b8ef2eb1d827a6bb4e0985cdf1d686c69baf7db7c05e75850268358f525',
    'Data/optimized_good_mp.dat':'762d87bc65e880a92e995fe25c1ba795ca3cebdbc0094933c1d1cfae5cbd742f',
}
LOCAL = {
    'src/perfil_de_fase_y_mbb_v2.py':'4bb228ecb904339e14e8cc11977e50cfa0e1a71adddfc92e4b266b22b12fd89c',
    'data/testigos.json':'6401a4d42ab7653e7226686d15f4996839164b918f3168d02aab78713b002a40',
}
LIMIT = 64*1024*1024


def checked(blob, expected):
    if not blob or len(blob)>LIMIT or sha256(blob).hexdigest()!=expected:
        raise ValueError('input size or SHA-256 mismatch')
    return blob


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--archive',type=Path,help='local ZIP of the pinned commit')
    source.add_argument('--download',action='store_true',help='fetch the pinned ZIP from GitHub')
    parser.add_argument('destination',type=Path,help='fresh directory with an existing parent')
    opt = parser.parse_args()
    target = opt.destination
    if target.resolve().is_relative_to(REPO):
        parser.error('the reference directory must be outside this repository')
    if target.exists() or target.is_symlink() or not target.parent.is_dir():
        raise FileExistsError('choose a new destination with an existing parent')
    if opt.download:
        with urlopen(URL,timeout=45) as stream:
            raw = stream.read(LIMIT+1)
    else:
        with opt.archive.open('rb') as stream:
            raw = stream.read(LIMIT+1)
    if len(raw)>LIMIT:
        raise ValueError('archive too large')
    inputs = {}
    with ZipFile(BytesIO(raw)) as z:
        for name,digest in UPSTREAM.items():
            entry = 'UTZT_SO10-'+REV+'/'+name
            if z.namelist().count(entry)!=1 or z.getinfo(entry).file_size>LIMIT:
                raise ValueError('unexpected member')
            inputs['upstream/'+name] = checked(z.read(entry),digest)
    # Mirror the relative input layout used by the unmodified profile program.
    inputs['common/biblioteca/original/UTZT_SO10_5895de5e.zip'] = raw
    inputs['Astra/UTZT_20261214/referencia/so10_scan.py'] = inputs['upstream/Code/so10_scan.py']
    for src,rel in [('src/perfil_de_fase_y_mbb_v2.py','Claude/nota_UTZT_20261214/perfil_de_fase_y_mbb_v2.py'),
                    ('data/testigos.json','Astra/UTZT_20261214/revision_01/testigos.json')]:
        inputs[rel] = checked((REPO/src).read_bytes(),LOCAL[src])
    target.mkdir(mode=0o700)
    for name,blob in inputs.items():
        dest = target/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open('xb') as f:
            f.write(blob)
    print(json.dumps(dict(revision=REV,files={k:sha256(v).hexdigest() for k,v in inputs.items()}),indent=2))


if __name__=='__main__':
    main()
