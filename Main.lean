import PEG

def main : IO Unit := do
  let accepted := PEG.Extension.Production.check PEG.Extension.CoqNotation.grammar
  IO.println s!"Canonical Coq Notation grammar passes the termination check: {accepted}"
