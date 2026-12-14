import Leanproofs.A165393.CheckDefs
namespace A165393
def encVec (v : Vec) : String :=
  "[" ++ ",\n  ".intercalate (v.map fun e => s!"en {e.key} {e.cnt}") ++ "]"
def okKeys (v : Vec) : Bool := v.all (fun e => e.key == code e.st && mkc e.key == e.st)
def pr (name : String) (v : Vec) : IO Unit := do
  if !(okKeys v) then IO.println "BADKEYS"
  IO.println s!"def {name} : Vec :=\n  {encVec v}\n"
#eval do
  for k in List.range 13 do
    pr s!"W{k}l" (W k)
  for k in List.range 12 do
    let a := adv (allC, false) (W k)
    pr s!"M{k}al" a
    pr s!"M{k}bl" (adv (allC, true) a)
  for k in [7, 8, 9, 10, 11] do
    let a := dpS sufA (W k)
    let b := dpS sufB a
    let c := dpS sufC b
    pr s!"S{k}al" a
    pr s!"S{k}bl" b
    pr s!"S{k}cl" c
    IO.println s!"-- total {k} = {total (dpS sufD c)}  sizes {a.length} {b.length} {c.length}"
end A165393
