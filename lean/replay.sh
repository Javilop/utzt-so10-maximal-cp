#!/bin/sh
# Run with "lake env sh replay.sh" after "lake build" from the lean directory.
# Give each module its own process to keep the checker memory footprint bounded.
set -eu
for file in UTZT/*.lean
do
    base=${file##*/}
    leanchecker --verbose "UTZT.${base%.lean}"
done
