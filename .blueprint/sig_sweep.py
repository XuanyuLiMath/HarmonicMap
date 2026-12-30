"""Statement sweep in one pass, same rules as sigSweep.sh: every declaration header in HarmonicMap/ is compared
with a base commit. Prints changed and removed headers (and new public ones with --new). For a `def`, `abbrev`,
`structure` or `class` the whole text is compared, so a change in the body of a definition is seen too.
Usage: python .blueprint/sig_sweep.py <base> [--new]"""
import io, os, re, subprocess, sys
import tarfile
HEAD = re.compile(r'^(?:@\[[^\]]*\] *)?((?:(?:private|protected|noncomputable|nonrec|partial) +)*)'
                  r'(theorem|lemma|def|instance|abbrev|structure|class|axiom|opaque) +([^\s:({\[]+)?')
TOP = re.compile(r'^(?:@\[|/--|/-!|end\b|namespace\b|section\b|open\b|local\b|variable\b|(?:private|protected|noncomputable|nonrec|partial|theorem|lemma|def|instance|abbrev|structure|class|axiom|opaque|public)\b)')
def decls(text):
    out, lines, i = {}, text.replace('\r', '').split('\n'), 0
    while i < len(lines):
        m = HEAD.match(lines[i])
        if not m: i += 1; continue
        j = i + 1
        while j < len(lines) and not TOP.match(lines[j]): j += 1
        body = '\n'.join(lines[i:j])
        if m[2] in ('theorem', 'lemma', 'instance', 'opaque'): body = body.split(':=', 1)[0]
        out[m[3] or 'anon'] = ('private' if 'private' in m[1] else 'public', ' '.join(body.split())); i = j
    return out
base = sys.argv[1]
tar = tarfile.open(fileobj=io.BytesIO(subprocess.run(['git', 'archive', base, 'HarmonicMap'], capture_output=True, check=True).stdout))
old = {m.name: tar.extractfile(m).read().decode('utf-8') for m in tar if m.name.endswith('.lean')}
new = {}
for d, _, fs in os.walk('HarmonicMap'):
    for f in fs:
        if f.endswith('.lean'):
            p = os.path.join(d, f).replace('\\', '/'); new[p] = io.open(p, encoding='utf-8').read()
for p in sorted(set(old) | set(new)):
    a, b = decls(old.get(p, '')), decls(new.get(p, ''))
    for k in a:
        if k not in b: print(f'{p}: REMOVED {k}')
        elif a[k] != b[k]: print(f'{p}: CHANGED {k}')
    if '--new' in sys.argv:
        for k in b:
            if k not in a and b[k][0] == 'public': print(f'{p}: NEW PUBLIC {k}')
