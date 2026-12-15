#!/bin/bash
# usage: chk.sh File  -- elaborates one file with lake env lean (dependencies must be built)
cp ./$1.lean ~/leanproofs/Leanproofs/A165374/$1.lean
cd ~/leanproofs && { time ~/.elan/bin/lake env lean Leanproofs/A165374/$1.lean ; } > /tmp/chk_$1.log 2>&1
grep -v "module system" /tmp/chk_$1.log | grep -A14 "error" | head -${2:-150}
grep "real" /tmp/chk_$1.log
