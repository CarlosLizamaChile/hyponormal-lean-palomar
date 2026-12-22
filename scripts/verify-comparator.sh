#!/usr/bin/env bash
# Run from a clean Linux checkout of the committed project on a host with bubblewrap.
# The checked-in comparator.json always remains free of locally supplied commands.
set -euo pipefail
[[ -f comparator.json && -f lake-manifest.json ]] || { echo 'Run from the repository root.' >&2; exit 1; }
command -v bwrap >/dev/null || { echo 'Install bubblewrap on Linux.' >&2;exit 1; }
toolbin="$(lean --print-prefix)/bin"
cfg="$(mktemp)"
trap 'rm -f "$cfg"' EXIT
python3 - "$toolbin" > "$cfg" <<'PY'
from pathlib import Path
import json,sys
bin_dir=Path(sys.argv[1])
data=json.loads(Path("comparator.json").read_text())
if "external_kernels" in data:raise SystemExit('The submitted comparator.json must not specify external kernels.')
data.pop('enable_nanoda',None)
data['external_kernels']={'nanoda':[str(bin_dir/'nanoda_bin')], 'con-ron':[str(bin_dir/'con-ron')]}
print(json.dumps(data))
PY
lake comparator --config="$cfg" --json
