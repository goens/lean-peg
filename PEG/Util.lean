def List.removePrefix [DecidableEq α] (x pre : List α) : List α :=
  match pre, x with
    | [], [] => []
    | p::ps, x::xs => if p = x then removePrefix xs ps else x::xs
    | _, _ => x

-- Could be a nice exam question!
theorem List.removePrefix_correct [DecidableEq α] {x pre : List α} :
   pre <+: x → pre ++ (x.removePrefix pre) = x := by
     intro hprefix
     induction x generalizing pre
     case nil => simp [List.prefix_nil] at hprefix; simp [removePrefix, hprefix]
     case cons hd tl ih =>
       cases pre
       case nil => simp [removePrefix]
       case cons hd' tl' =>
         simp at hprefix
         obtain ⟨rfl, hprefix⟩ := hprefix
         simp [removePrefix]
         exact ih hprefix
