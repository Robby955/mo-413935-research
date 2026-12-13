#!/bin/sh
# Replay each compiled module separately with its imported declarations.
set -eu
cd "$(dirname "$0")"
lake build Upper
lake env sh -ec '
  for source in Frame.lean Upper/*.lean UpperBound.lean; do
    module=$(printf "%s" "$source" | sed "s/\.lean$//; s|/|.|g")
    leanchecker -v "$module"
  done
'
