#!/bin/bash
# kb-dir.sh: print the directory of the KB dump that Clyc loads.
# CLYC_KB names it when set. Otherwise it is kb/units/5022/ in this
# repository, unpacked on first use from the archives kb/opencyc-4.0-kb-*.tar.xz
# (the 65 files of the OpenCyc 4.0 release's server/cyc/run/units/5022/,
# 607 MB unpacked; a few seconds, once).
if [ -n "$CLYC_KB" ]; then echo "$CLYC_KB"; exit 0; fi
kb=$(cd "$(dirname "$0")/../kb" && pwd) || exit 1
dir=$kb/units/5022
if [ ! -f "$dir/.complete" ]; then
  (
    flock 9
    if [ ! -f "$dir/.complete" ]; then
      echo "Unpacking the OpenCyc 4.0 KB into $dir ..." >&2
      for archive in "$kb"/opencyc-4.0-kb-*.tar.xz; do
        tar -C "$kb" -xJf "$archive" || exit 1
      done
      touch "$dir/.complete"
    fi
  ) 9> "$kb/.unpack.lock" || { echo "kb-dir.sh: could not unpack the KB" >&2; exit 1; }
fi
echo "$dir/"
