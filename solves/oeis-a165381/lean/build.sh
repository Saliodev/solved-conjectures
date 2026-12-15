#!/bin/bash
# usage: build.sh Module  -- copies sources into ~/leanproofs/Leanproofs/A165381 and builds
mkdir -p ~/leanproofs/Leanproofs/A165381
cp ./*.lean ~/leanproofs/Leanproofs/A165381/; rm -f ~/leanproofs/Leanproofs/A165381/Gen.lean
# watchdog: kill lean processes above 5.5 GB RSS
( while true; do for p in $(pgrep -f 'bin/lean '); do r=$(awk '/VmRSS/{print $2}' /proc/$p/status 2>/dev/null); if [ -n "$r" ] && [ "$r" -gt 5500000 ]; then echo "WATCHDOG killed $p rss=$r" >> /tmp/watchdog.log; kill -9 $p; fi; done; sleep 2; done ) &
WD=$!
cd ~/leanproofs && { time ~/.elan/bin/lake build Leanproofs.A165381.$1 ; } > /tmp/a165381_$1.log 2>&1
kill $WD
grep -v "^trace\|LEAN_PATH\|module system" /tmp/a165381_$1.log | grep -A12 "error:" | head -${2:-150}
grep -A3 "info:" /tmp/a165381_$1.log | head -40
grep "Built\|real\|user" /tmp/a165381_$1.log | tail -8
tail -2 /tmp/watchdog.log 2>/dev/null
