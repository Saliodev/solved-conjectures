set -e
mkdir -p ~/leanproofs/Leanproofs/A111773
cp ./Main.lean ~/leanproofs/Leanproofs/A111773/Main.lean
cd ~/leanproofs
timeout 1500 ~/.elan/bin/lake build Leanproofs.A111773.Main 2>&1 | grep -v '^✔\|^⣿\|^info: \[' | head -120
