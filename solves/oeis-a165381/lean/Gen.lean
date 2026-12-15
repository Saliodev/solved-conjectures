import Leanproofs.A165381.CheckDefs

/-! Generator of the literal tables `Data1.lean`, `Data2.lean` (run with `lake env lean`). -/

namespace A165381

def encVec (v : Vec) : String :=
  "[" ++ ",\n  ".intercalate (v.map fun e => s!"en {e.key} {e.cnt}") ++ "]"

def okKeys (v : Vec) : Bool := v.all (fun e => e.key == code e.st && mkc e.key == e.st)

def pr (name : String) (v : Vec) : String :=
  (if okKeys v then "" else "BADKEYS\n") ++ s!"def {name} : Vec :=\n  {encVec v}\n\n"

def hdr (imp : String) (rows : String) : String :=
  s!"import {imp}\n\n/-! # A165381: literal state vectors ({rows}), printed by `Gen.lean` -/\n\n" ++
  "set_option linter.style.longLine false\n\nnamespace A165381\n\n"

#eval show IO Unit from do
  let dir := "./"
  let mut s1 := hdr "Leanproofs.A165381.CheckDefs" "rows 0-4"
  let mut s2 := hdr "Leanproofs.A165381.Check1" "rows 5-9"
  let mut w := dpS first v0
  let mut info := ""
  for k in List.range 10 do
    let t := pr s!"W{k}l" w
    if k ≤ 4 then s1 := s1 ++ t else s2 := s2 ++ t
    info := info ++ s!"W{k}: {w.length}, suffix total {total (dpS suf w)}\n"
    if k < 9 then
      let mut m := w
      for p in List.range 3 do
        m := adv (allC, p) m
        let t := pr s!"M{k}_{p}l" m
        if k < 4 then s1 := s1 ++ t else s2 := s2 ++ t
      w := adv (allC, 3) m
  IO.FS.writeFile (dir ++ "Data1.lean") (s1 ++ "end A165381\n")
  IO.FS.writeFile (dir ++ "Data2.lean") (s2 ++ "end A165381\n")
  IO.println info

end A165381
