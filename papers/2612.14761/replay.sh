#!/bin/sh
# Run from the repository root with lake env sh papers/2612.14761/replay.sh.
# Invoke the same replayFromImports used by leanchecker in a fresh process
# for each module. This bounds peak memory and avoids repeated directory
# scans of all dependencies. Module names come from the project sources.
set -eu
for file in FormalizingStuff/Basic.lean FormalizingStuff/CaldeiraLeggettGravity/*.lean FormalizingStuff.lean
do
  module=$(printf '%s' "${file%.lean}" | tr / .)
  case "$module" in *[!A-Za-z0-9_.]*) exit 1 ;; esac
  printf 'Replaying %s\n' "$module"
  printf 'import LeanChecker\n#eval replayFromImports `%s\n' "$module" | lean --stdin
done
printf 'Kernel replay passed.\n'
