import Papers

/-! Independent inventory of the declarations actually loaded from all project modules.
    Axiom closures are obtained from Lean, including for internal helper constants. -/
open Lean Elab Command

private def isOurs (n : Name) : Bool :=
  [`PL01, `Family, `Papers].any (·.isPrefixOf n)

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "postulate"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let localName := fun n => match env.getModuleIdxFor? n with
    | some idx => isOurs modules[idx.toNat]!
    | none => false
  for m in modules, data in env.header.moduleData do
    unless isOurs m do continue
    IO.println s!"MODULE\t{m}\t{data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      let publicName := !name.isInternal && !name.isImplementationDetail && !isPrivateName name
      let mut statement := ""
      let mut line := 0
      if publicName then
        if let some rng ← findDeclarationRanges? name then
          line := rng.selectionRange.pos.line
        if info.isTheorem then
          statement ← liftTermElabM do
            let fmt ← Meta.ppExpr info.type
            pure (fmt.pretty 115)
      let refs := info.type.getUsedConstants ++ ((info.value? true).map Expr.getUsedConstants).getD #[]
      let item := Json.mkObj [
        ("module", toJson m.toString), ("name", toJson name.toString), ("type", toJson (kind info)),
        ("public", toJson publicName), ("line", toJson line), ("statement", toJson statement),
        ("axioms", toJson (axs.map Name.toString)), ("references", toJson
          ((refs.filter localName).toList.eraseDups.toArray.map Name.toString))]
      IO.println ("DECL\t" ++ item.compress)
