#!/usr/bin/env python3
"""Offline file and packaging checks. Does not run Lean or validate the full metadata schema."""
from pathlib import Path
from hashlib import sha256
import argparse
import csv
import json
import re

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--submission', action='store_true',
                    help='also check the Apache licence and submission metadata')
parser.add_argument('--manuscript', type=Path, metavar='FILE.tex',
                    help='compare the exact LaTeX source before public software links were added')
args = parser.parse_args()
def require(cond, why):
    if not cond:
        raise SystemExit('Check failed — ' + why)
def read(name):
    return (root/name).read_text(encoding='utf-8')
paths = set()
for line in read('SHA256SUMS').splitlines():
    h, rel = line.split('  ', 1)
    f = root / rel
    require(not Path(rel).is_absolute() and '..' not in Path(rel).parts, rel)
    require(f.is_file() and not f.is_symlink() and sha256(f.read_bytes()).hexdigest() == h, rel)
    require(rel not in paths, 'duplicate checksum for ' + rel)
    paths.add(rel)
require({'README.md', 'LICENSE', 'CITATION.cff', 'CONCORDANCE.md', 'formalization.yaml',
         'lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'comparator.json',
         'evidence/build.tsv', 'evidence/axioms.log'} <= paths, 'missing checksum')
lean = {f.relative_to(root).as_posix() for f in root.rglob('*.lean')
        if not {'.lake', '.git'}.intersection(f.relative_to(root).parts)}
require(len(lean) == 101 and {n for n in paths if n.endswith('.lean')} == lean, 'Lean source inventory')
build = list(csv.DictReader(read('evidence/build.tsv').splitlines(), delimiter='\t'))
require(len(build) == len(lean) and {row['source'] for row in build} == lean, 'build coverage')
for row in build:
    name = row['source']
    require(row['typechecked'] == 'yes' and row['warnings'] == ('3' if name == 'Challenge.lean' else '0')
            and sha256((root/name).read_bytes()).hexdigest() == row['source_sha256'],
            'recorded build of ' + name)
for name in sorted(lean):
    s = read(name)
    require(s.startswith('module\n') and len(s.splitlines()) <= 10000, name)
    if name != 'Challenge.lean':
        require(not re.search(r'\b(axiom|sorry|sorryAx|admit|native_decide|ofReduceBool)\b', s), name)
challenge, solution = read('Challenge.lean'), read('Solution.lean')
require(len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 102400, 'Challenge size')
require(challenge.count('by sorry') == 3, 'expected three statement placeholders in Challenge')
imports = re.findall(r'^(?:public )?import (.+)$', challenge, re.M)
require(imports and all(m.startswith('Mathlib.') for m in imports), 'Challenge imports')
for name in sorted(lean - {'Challenge.lean'}):
    require(not re.search(r'^(?:public )?import Challenge\b', read(name), re.M), 'imports Challenge in ' + name)
def definitions(src):
    return src[src.index('noncomputable section'):src.index('theorem theorem11')].split('\nopen Hyponormal\n')[0].strip()
require(definitions(challenge) == definitions(solution), 'statement definitions')
names = ['Review.theorem11', 'Review.theorem12', 'Review.theorem21']
for name in names:
    start = 'theorem ' + name.split('.')[1] + ' '
    def signature(source):
        return source.split(start)[1].split(':= by')[0].strip()
    require(signature(challenge) == signature(solution), name)
cfg = json.loads(read('comparator.json'))
require(cfg['challenge_module'] == 'Challenge' and cfg['solution_module'] == 'Solution'
        and cfg['theorem_names'] == names, 'Comparator targets')
require(set(cfg['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}, 'axiom list')
deps = json.loads(read('lake-manifest.json'))['packages']
require(len(deps) == 9 and all(re.fullmatch('[0-9a-f]{40}', p['rev']) for p in deps), 'dependency pins')
require(read('lean-toolchain').strip() == 'leanprover/lean4:v4.37.1', 'toolchain')
for name in names:
    require("'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
            in read('evidence/axioms.log'), 'recorded axiom list for ' + name)
print('OK — checksums, 101 Lean files matching build records, three matching statement signatures and nine dependency pins.')
doc = read('formalization.yaml')
digest = re.search(r'(?m)^    id: "SHA-256:([0-9a-f]{64})"$', doc)
require(digest and ('`' + digest[1] + '`') in read('README.md'), 'manuscript source identifier')
if args.submission:
    accepted_names = {'license', 'licence', 'copying', 'unlicense', 'ofl'}
    licences = {f.name for f in root.iterdir() if f.stem.lower() in accepted_names
                and f.suffix.lower() in {'', '.md', '.txt', '.markdown'}}
    require(licences == {'LICENSE'}, 'single root LICENSE')
    require(sha256((root/'LICENSE').read_bytes()).hexdigest() ==
            'cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30',
            'complete Apache 2.0 text')
    require('  license: "Apache-2.0"' in doc and 'license: "Apache-2.0"' in read('CITATION.cff'),
            'Apache-2.0 in formalization.yaml and CITATION.cff')
    require(not re.search(r'__[A-Z_]+__', doc) and all(x in doc for x in names)
            and 'responsible_maintainers: ["' in doc and 'version: "v0.4"' in doc,
            'submission metadata')
    print('OK — Apache-2.0 licence and identifiers, metadata and recorded axiom lists.')
if args.manuscript:
    require(args.manuscript.is_file(), 'missing LaTeX source')
    require(sha256(args.manuscript.read_bytes()).hexdigest() == digest[1],
            'expected the exact manuscript source before the addition of links')
    print('OK — LaTeX source matches the recorded manuscript digest.')
print('These offline checks read prior records. They do not run Lean or Comparator.')
