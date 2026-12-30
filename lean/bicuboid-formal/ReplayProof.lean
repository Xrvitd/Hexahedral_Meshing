import Lean
import Lean.Replay

/- Read a topological sequence of original local modules from standard input.
   A fresh environment starts with the pinned external imports alone.
   Replay each local declaration through Lean's kernel, without elaborating
   the original proofs or invoking local tactics again. -/
open Lean

def main (args : List String) : IO Unit := do
  let [importsFile] := args | throw (IO.userError "Provide the external import list")
  let external := (← IO.FS.readFile importsFile).trim.splitOn "\n"
  let imports := external.toArray.map fun name => ({ module := name.toName } : Import)
  let mut env ← importModules imports {} (trustLevel := 0) (loadExts := false)
  unless env.header.trustLevel == 0 do throw (IO.userError "unexpected trust level")
  IO.println s!"EXTERNAL {imports.size} imports, trust level {env.header.trustLevel}"
  let input ← IO.getStdin
  let mut names : NameSet := {}
  let mut count := 0
  let mut total := 0
  let mut prior : NameSet := {}
  let mut copies := 0
  let mut theorems := 0
  let mut helpers := 0
  let begin ← IO.monoMsNow
  repeat
    let line := (← input.getLine).trim
    if line.isEmpty || line == "END" then break
    let m := line.toName
    if names.contains m then throw (IO.userError s!"repeated module {line}")
    names := names.insert m
    let file ← findOLean m
    let (data, _) ← readModuleData file
    if data.isModule then throw (IO.userError s!"unsupported module mode {line}")
    let mut entries : Std.HashMap Name ConstantInfo := {}
    let mut skipped : Array Name := #[]
    for c in data.constants do
      if let .axiomInfo _ := c then throw (IO.userError s!"local axiom {c.name}")
      if c.isUnsafe || c.isPartial then
        let .str _ "_unsafe_rec" := c.name | throw (IO.userError s!"invalid helper {c.name}")
        skipped := skipped.push c.name
        helpers := helpers + 1
        continue
      if entries.contains c.name then throw (IO.userError s!"duplicate in {line}: {c.name}")
      if let some d := env.checked.get.find? c.name then
        -- Sibling modules can each emit exactly the same equation theorem.
        -- Accept an existing local theorem only when its proof and statement match.
        unless prior.contains c.name do throw (IO.userError s!"preloaded declaration {c.name}")
        let .thmInfo a := c | throw (IO.userError s!"non-theorem duplicate {c.name}")
        let .thmInfo b := d | throw (IO.userError s!"changed theorem kind {c.name}")
        unless a.levelParams == b.levelParams && a.type == b.type &&
               a.value == b.value && a.all == b.all do
          throw (IO.userError s!"changed duplicate theorem {c.name}")
        IO.println s!"IDENTICAL {line} {c.name}"
        copies := copies + 1
        continue
      if let .thmInfo _ := c then theorems := theorems + 1
      entries := entries.insert c.name c
    let t ← IO.monoMsNow
    env ← Lean.Environment.replay entries env
    for (n,c) in entries do
      let some actual := env.checked.get.find? n |
        throw (IO.userError s!"missing replayed declaration {n}")
      prior := prior.insert n
      unless actual.type == c.type do throw (IO.userError s!"changed declaration type {n}")
    for helper in skipped do
      if env.contains helper then throw (IO.userError s!"unexpected helper {helper}")
    count := count + 1
    total := total + entries.size
    let stop ← IO.monoMsNow
    IO.println s!"CHECKED {line} {entries.size} declarations {stop-t} ms"
    (← IO.getStdout).flush
  let endTime ← IO.monoMsNow
  IO.println s!"TOTAL {count} modules, {total} local declarations, {theorems} theorem declarations, {copies} identical theorem copies, {helpers} omitted compiler helpers, {endTime-begin} ms"
