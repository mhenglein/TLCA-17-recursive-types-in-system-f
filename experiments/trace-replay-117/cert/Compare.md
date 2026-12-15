# cert/Compare.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Chains
open Cut17 F17
-- Prefix tokens: -1 is all, -2 is arrow. Remaining tokens are de Bruijn indices.
partial def parse : List String → Option (Ty × List String)
 | [] => none
 | "-1"::xs => do
    let (b,ys) ← parse xs
    return (.all b,ys)
 | "-2"::xs => do
    let (a,ys) ← parse xs
    let (b,zs) ← parse ys
    return (.arr a b,zs)
 | s::xs => do return (.var (← s.toNat?),xs)
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (ty, []) := parse (line.trimAscii.toString.splitOn " ") | throw (IO.userError "parse")
    let w := (paths ty).foldl (fun u v => if u ≤ v then v else u) []
    IO.println (String.intercalate " " (w.map toString))

````
