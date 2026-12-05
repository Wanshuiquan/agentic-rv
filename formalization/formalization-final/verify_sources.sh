#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check SOURCE-MANIFEST.sha256
if find . -path './.lake' -prune -o \( -name '*.olean' -o -name '*.ilean' -o -name '*.c' \) -print -quit | grep -q .; then
  echo 'generated Lean artifacts are present' >&2
  exit 1
fi
if find . -path './.lake' -prune -o -path './Attempts*' -print -quit | grep -q .; then
  echo 'excluded Attempts tree is present' >&2
  exit 1
fi
echo 'source manifest verified'
