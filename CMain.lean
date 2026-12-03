import PEG.Extension.AnsiC

open PEG.Extension.AnsiC

/-- Parse one or more files, reporting leftover input rather than accepting a prefix. -/
def main (args : List String) : IO UInt32 := do
  let entry :: files := args | do
    IO.eprintln "usage: ansiC ENTRY FILE..."
    return 2
  if files.isEmpty then
    IO.eprintln "usage: ansiC ENTRY FILE..."
    return 2
  let mut code : UInt32 := 0
  for path in files do
    let input ← IO.FS.readFile path
    match recognize (.mkSimple entry) input with
    | .hit _ [] _ _ => IO.println s!"pass {path}"
    | .hit matched rest _ _ =>
      let line := 1 + matched.count '\n'
      IO.eprintln s!"{path}:{line}: unconsumed input near {repr (String.ofList (rest.take 80))}"
      code := 1
    | .fail =>
      IO.eprintln s!"{path}: {entry} failed"
      code := 1
  return code
