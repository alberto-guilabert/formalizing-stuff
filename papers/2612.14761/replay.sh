#!/bin/sh
# Run from the repository root with lake env sh papers/2612.14761/replay.sh.
# Limit concurrent imports to bound peak memory during kernel replay.
set -eu
export LEAN_NUM_THREADS=1
exec leanchecker --verbose FormalizingStuff
