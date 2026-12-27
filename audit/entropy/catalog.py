"""Parse the data directly. No Python/C/C++ from either upstream project runs."""
from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import json

from rigor import F, partition

SZ = 'd63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c'
DATA = '55b1591e269064c0e63cb673a94f0169607c2a97a4d171d7197d65ea3c7431f9'
SHIFTED = '2432e3ddc10ef112d659fc137d542c382a36bd48bf531df576ea5e4f66288e6e'
T = 10**11
P, S = F('.4042'), F('.5958')
B = F('.765')


def check_data(folder):
    entries = sorted((p.relative_to(folder).as_posix(), sha256(p.read_bytes()).hexdigest())
                     for p in folder.rglob('*') if p.is_file())
    manifest = ''.join(f'{h}  {name}\n' for name, h in entries)
    assert len(entries) == 407 and sha256(manifest.encode()).hexdigest() == DATA
    print('Dumitru v2 data files', len(entries), 'digest', DATA)


def overlap(rows, marked):
    lower = min(0, min(min(row[-4:]) for row in rows))
    upper = max(0, max(max(row[-4:]) for row in rows))
    if not marked:
        assert lower == upper == 0
    assert -lower * upper < 10**14
    return 10**14 + lower * upper


@dataclass
class Strip:
    name: str
    bounds: tuple
    grid: list
    templates: list
    marked: bool
    margin: int


def table(content, key, marked, parts=None):
    """One table, possibly supplying multiple strips with different shifts."""
    lines = iter(content.splitlines())

    def read(count):
        v = list(map(int, next(lines).split()))
        assert len(v) == count
        return v

    n, size, k = read(3)
    assert n > 1 and size == n*(n-1)//2 and k >= 1
    assert read(2) == [B*T, S*T]
    grid = read(n)
    assert grid[0] == 0 and grid[-1] == T and grid == sorted(set(grid))
    source = [read(4) + read(4) + read(4) for _ in range(size)]
    result = []
    for index in range(k):
        a, b, _ = read(3)
        assert a < b
        read(4)
        for _ in range(3):
            read(n)
        shifts = read(size)
        rows = [[w + d for w in v[:4]] + v[4:] for v, d in zip(source, shifts)]
        tag, mesh = f'{key}-{index}', grid
        if parts is not None:
            # A signed selector uses -1-index for an arm swap.
            mesh = sorted(grid + [(x+y)//2 for x, y in zip(grid, grid[1:])])
            assert len(set(mesh)) == len(mesh)
            selected = []
            for code in parts.pop((key, index)):
                row = rows[code if code >= 0 else -code-1]
                if code < 0:
                    row = [row[i] for i in (0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11)]
                selected.append(row)
            rows = selected
            assert len(rows) == len(mesh)*(len(mesh)-1)//2
            tag = key + (chr(97 + index) if k > 1 else '') + '-0'
        result.append(Strip(tag, (F(a,T), F(b,T)), mesh, rows, marked,
                            overlap(rows, marked)))
    assert next(lines, None) is None
    return result


def check_shifted(strips):
    """Tie every row used here to the input of the MPFR pair replay."""
    h = sha256(b'303\n')
    total = 0
    for name, obj in sorted(strips.items(),
                            key=lambda z: z[0].rsplit('-',1)[0]+'.txt'):
        n = len(obj.templates)
        total += n*(n+1)//2
        stem, suffix = name.rsplit('-', 1)
        h.update(f'{stem}.{suffix} {n}\n'.encode())
        for row in obj.templates:
            h.update((' '.join(map(str,row))+'\n').encode())
    assert len(strips) == 303 and total == 420490010
    assert h.hexdigest() == SHIFTED, h.hexdigest()
    print('Inherited ten-atom inputs', total, 'unordered pairs, digest', SHIFTED)


@dataclass
class Task:
    name: str
    bounds: tuple
    strip: Strip
    witness: Path
    alpha: F


def inputs(folder, archive):
    check_data(folder)
    blob = archive.read_bytes()
    assert sha256(blob).hexdigest() == SZ
    with ZipFile(BytesIO(blob)) as z:
        def data(name):
            return z.read('certificate/data/' + name)
        spec = json.loads(data('strips.json'))
        Y = [F(t,T) for t in json.loads(data('dm42a255.json'))['grid']]
        sheets = data('mix4042.zip')
    splits = {}
    for line in (folder / 'refinements.txt').read_text().splitlines():
        a, b, index, *codes = line.split()
        splits[(a+'-'+b, int(index))] = list(map(int, codes))
    assert len(splits) == 5
    split_keys = {key for key, _ in splits}
    first = {}
    with ZipFile(BytesIO(sheets)) as z:
        assert len(set(z.namelist())) == len(z.namelist()) == 100
        for filename in sorted(z.namelist()):
            key = filename.removesuffix('.txt')
            label, short = key.split('-')
            meta = spec[label][short]
            assert meta['s'] == S*T
            mark = meta.get('gamma',0) == 13626373627
            pieces = table(z.read(filename), key, mark, splits if key in split_keys else None)
            assert len(pieces) == len(meta['rows'])
            for obj, row in zip(pieces, meta['rows']):
                assert obj.bounds == (F(row['lo'],T), F(row['hi'],T))
                assert obj.name not in first
                first[obj.name] = obj
    assert not splits
    check_shifted(first)
    # A direct partition test is useful even when the set of table names agrees.
    expected = {'plain': ('.49','.70'), 'M': ('.12','.58')}
    expected.update({f'R{i}': ('.58','.70') for i in range(1,8)})
    for label, ends in expected.items():
        partition([o.bounds for o in first.values() if o.name.split('-')[0] == label],
                  *map(F, ends))
    plain = []
    prices = json.loads((folder/'plain.json').read_text())
    for key, x in prices.items():
        obj = first['plain-'+key+'-0']
        (row,) = spec['plain'][key]['rows']
        tilt, base = F(row['tilt'],T), F(x['base'],T)
        assert tilt >= 0 and not obj.marked
        plain.append((obj, tilt, base, x['v']))
    partition([obj.bounds for obj, *_ in plain], F('.49'), F('.70'))
    extra = {}
    by_file = {}
    for p in sorted([*folder.glob('m*/lib/*_sheet.txt'),
                     *folder.glob('templates/*_sheet.txt')]):
        owner = p.name.removesuffix('_sheet.txt')
        marked = owner == 'high' or (owner.startswith('M-') and first[owner].marked)
        buf = p.read_bytes()
        digest = sha256(buf).hexdigest()
        if digest not in extra:
            (extra[digest],) = table(buf, owner, marked)
        assert extra[digest].marked == marked
        by_file[p] = extra[digest]
    replay = Path(__file__).resolve().parents[2]/'finite'/'dumitru-replay.txt'
    log = replay.read_text()
    assert len(extra) == 32
    for i, (pin, obj) in enumerate(sorted(extra.items())):
        num = len(set(map(tuple,obj.templates)))
        assert f'library{i:03} {pin} ' in log
        assert f'STRIP library{i:03} {num} {num*(num+1)//2} ' in log
    margin = min(obj.margin for obj in [*first.values(),*extra.values()])
    print('Additional libraries', len(extra), 'minimum 1 - a_minus*a_plus',
          f'{margin}/10^14')
    jobs, parts = [], defaultdict(list)
    for witness in sorted(folder.glob('m*/mproof/*.info')):
        name = witness.stem
        parent = name.split('~')[0]
        owner, alpha, l, r, _ = witness.read_text().split()
        if owner == 'orig':
            obj = first[parent]
        else:
            path = witness.parents[1]/'lib' if owner.startswith('M-') else folder/'templates'
            obj = by_file[path/(owner+'_sheet.txt')]
        ends = F(l), F(r)
        parts[parent].append(ends)
        jobs.append(Task(name, ends, obj, witness.with_suffix(''), F(alpha)))
    assert set(parts) == {key for key in first if key.startswith('M-')}
    for parent, bounds in parts.items():
        partition(bounds, *first[parent].bounds)
    assert len(jobs) == 79 and len(parts) == 77
    other = set()
    for witness in sorted(folder.glob('clock*/batch/*')):
        name = witness.name
        obj = first[name]
        l, r = obj.bounds
        assert obj.marked and name not in other
        other.add(name)
        if not name.startswith('R1-'):
            r = min(r,F('.675'))
        assert l < r
        jobs.append(Task(name,(l,r),obj,witness,F('.18')))
    assert other == {key for key in first if key.startswith('R')}
    assert len(jobs) == len({job.name for job in jobs}) == 290
    for label, (l,r) in expected.items():
        if label == 'plain':
            continue
        pieces = [job.bounds for job in jobs if job.name.split('-')[0]==label]
        partition(pieces, F(l), F(r) if label in ('M','R1') else F('.675'))
    return Y, plain, jobs
