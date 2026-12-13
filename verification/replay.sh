#!/bin/sh
# Replay each compiled module separately with its imported declarations.
set -eu
cd "$(dirname "$0")"
lake build Upper
# This file contains only imports and axiom reports. Replay the actual proofs
# one module at a time, avoiding a leanchecker crash on the combined imports.
lake env lean Separation.lean
lake env sh -ec '
  for source in Frame.lean Upper/*.lean UpperBound.lean Separation/*.lean StrictUpper.lean CrossBridge.lean CrossMargin.lean Channel.lean FrameGrid.lean EntropyCost.lean Paired.lean Widths.lean Terminal.lean; do
    module=$(printf "%s" "$source" | sed "s/\.lean$//; s|/|.|g")
    leanchecker -v "$module"
  done
'
