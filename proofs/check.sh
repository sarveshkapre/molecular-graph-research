#!/bin/sh
# Run from anywhere. No network, package resolution, Lake or Mathlib required.
set -eu
umask 077
cd "$(dirname "$0")/.."
if [ "$#" -eq 0 ]; then
  set -- Pyrene Networks Bridge Scores Blocks Twigs Rewire Unordered Invert Binwise Optimal Iso Rings Grid Metric Edges Flow Ports Transfer Realize Factorial Stencil Sharp Lattice Recovery Signed Divide Threshold SourceBlocks Exchange Cages Induce Catalog Forest $(cat proofs/census-order.txt) Small Bare Route Tube Parallel Power Beam Shoulders Lens Motion Lamp Amplify Leaves Packet Parity Mass Bundle Reversal Lane Gate Program Compact Aggregate Efficient Rate Pigeon Remap Orders Polynomial Dyadic Pulse Rigidity Dichotomy Minima Abacus Digit Slim Fast Scale ChSpace ChRotate ChBounds ChTail ChDetect ChOrders ChGraph Perfect OpenPath Restricted Naph Fire Vanish PowerLaw Span Cover Trade Bars Sites Projector Orbitals Response Saturate Swap Circulation Rounded Hodge Sectors LocalRoutes Tile Identify Precursors Honey Four Stretch Comparison Review $(cat proofs/extensions.txt)
fi
mkdir -p "${BUILD_DIR:-.scratch/build}"
out=$(cd "${BUILD_DIR:-.scratch/build}" && pwd)
export LEAN_PATH="$out"
cd proofs
lean --version
for file in "$@"; do
  echo "checking $file"
  lean -j1 -DwarningAsError=true -Dpp.fullNames=true -o "$out/$file.olean" "$file.lean"
done
if [ "${REPLAY:-1}" = 1 ]; then
  leanchecker -v "$@"
fi
