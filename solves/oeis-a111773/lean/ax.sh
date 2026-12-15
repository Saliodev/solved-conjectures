cp ./Axioms.lean ~/leanproofs/Leanproofs/A111773/Axioms.lean
cd ~/leanproofs
~/.elan/bin/lake env lean Leanproofs/A111773/Axioms.lean
grep -c sorry Leanproofs/A111773/Main.lean; grep -c native_decide Leanproofs/A111773/Main.lean
