import Search.Quad

/-! Emit terminal column indices for the branch with one four-point line.
This is an execution of the search, separate from checking its output. -/
open Orchard.Gaps.Words

open Orchard.Gaps.Words.Quad

def emit (dir : System.FilePath) (d j : ℕ) (first : Bool) : IO Unit := do
  let results := words 9 d j
  let name := if first then "left" else "right"
  IO.println s!"{name} {results.length}"
  IO.FS.withFile (dir / (name ++ ".txt")) .write fun f => do
    for (_,r) in results do
      f.putStrLn (toString ((if first then left r else right r) / 2))

def main (args : List String) : IO Unit := do
  match args with
  | [dir] =>
    IO.FS.createDirAll dir
    emit dir 4 1 true
    emit dir 5 0 false
  | _ => throw (IO.userError "Supply the directory to use for the two outputs.")
