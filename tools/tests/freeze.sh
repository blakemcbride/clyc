# freeze.sh: sourced by all.sh and run-all.sh. Builds the Clyc image once and
# sets CLYC_FROZEN_CORE, so that every test of the run starts from that image:
# no rebuild for each test, and edits made to the source while the run goes on
# do not reach it. The image is removed when the script ends.
if [ -z "$CLYC_FROZEN_CORE" ]; then
  frozen=$(mktemp /tmp/clyc.frozen.XXXXXX.core)
  /home/blake/Backup/Cyc/clyc/tools/build-core.sh "$frozen" > "$frozen.log" 2>&1 || { tail -20 "$frozen.log"; echo "FREEZE: build failed"; exit 1; }
  export CLYC_FROZEN_CORE="$frozen"
  trap 'rm -f "${frozen:?}" "${frozen:?}.log"' EXIT
  echo "FROZEN image built at commit $(cd /home/blake/Backup/Cyc/clyc && git rev-parse --short HEAD)$(cd /home/blake/Backup/Cyc/clyc && git diff --quiet || echo ' plus uncommitted changes')"
fi
