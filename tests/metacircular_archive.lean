import PEG.Extension.Metacircular

/-- Read the actual Lean string literal so escapes and multiline input are
identical to the archived demo, without importing its obsolete toolchain. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the path to the archive's EPEG/C-Lean.lean")
  let source ← IO.FS.readFile path
  let [_, decl] := source.splitOn "def C_in_Lean := " | throw (IO.userError "missing C_in_Lean")
  let [quoted, _] := decl.splitOn "\n#eval " | throw (IO.userError "unexpected fixture layout")
  let some input := Lean.Syntax.decodeStrLit quoted.trimAscii.toString
    | throw (IO.userError "invalid Lean string literal")
  for (program, expected) in [(input, true), (input ++ "@", false)] do
    match PEG.Extension.Metacircular.accepts 3000 program with
    | none => throw (IO.userError "metaparser reached its depth limit")
    | some actual => unless actual == expected do
      throw (IO.userError s!"whole-input recognition returned {actual}, expected {expected}")
  IO.println "Passed the archived C_in_Lean input and rejected its trailing-junk variant."
