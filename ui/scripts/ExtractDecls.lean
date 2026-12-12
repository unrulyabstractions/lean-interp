import Lean

/-!
# Extract the project's declarations as JSON

Run from the repository root, after `lake build`:

    lake env lean --run ui/scripts/ExtractDecls.lean ui/data/raw_decls.json

We import the whole library `LeanInterp` and keep every user-facing declaration whose module
lies under `LeanInterp`. For each we record its kind, docstring, module, line range and the
project declarations its type and proof use. Auxiliary constants (matchers, `proof_n`, equation
lemmas and so on) are not kept; their dependencies flow through to the declaration that uses them.
-/

open Lean

/-- The module that defines `n`, if any. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?

/-- Is `n` defined in a module of this project? -/
def inProject (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => (`LeanInterp).isPrefixOf m
  | none => false

/-- The source range of `n`, from the declaration-range extension. -/
def rangeOf (env : Environment) (n : Name) : Option DeclarationRanges :=
  declRangeExt.find? (level := .server) env n <|> declRangeExt.find? (level := .exported) env n

/-- A user-facing declaration: written in the source, not generated. -/
def isUserFacing (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n &&
    !Meta.isMatcherCore env n && (rangeOf env n).isSome &&
    !(n matches .str _ "inj" | .str _ "injEq" | .str _ "sizeOf_spec" | .str _ "eq_def") &&
    !(match n with | .str _ s => s.startsWith "eq_" && (s.drop 3).all Char.isDigit | _ => false) &&
    !(match env.find? n with | some (.recInfo _) | some (.quotInfo _) => true | _ => false)

/-- The kind of a declaration, as shown in the UI. -/
def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "constructor"
  | .inductInfo _ =>
    if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo _ =>
    if Meta.isInstanceCore env n then "instance"
    else if (env.getProjectionFnInfo? n).isSome then "field"
    else if getReducibilityStatusCore env n matches .reducible then "abbrev"
    else "def"
  | _ => "other"

/-- The display name: private names lose their `_private` prefix. -/
def displayName (n : Name) : Name := privateToUserName n

/-- The project declarations that `n` uses, seen through auxiliary constants. -/
partial def projectDeps (env : Environment) (keep : NameSet) (n : Name)
    (memo : IO.Ref (Std.HashMap Name NameSet)) (visiting : NameSet := {}) : IO NameSet := do
  if let some s := (← memo.get)[n]? then return s
  let some ci := env.find? n | return {}
  let mut out : NameSet := {}
  for c in ci.getUsedConstantsAsSet do
    if c == n || visiting.contains c || !inProject env c then continue
    if keep.contains c then
      out := out.insert c
    else
      for d in ← projectDeps env keep c memo (visiting.insert n) do
        if d != n then out := out.insert d
  -- Aux constants named `n.proof_1`, `n.match_1` and so on that `ci` does not mention directly
  -- are reached through `getUsedConstantsAsSet`, so nothing more is needed here.
  memo.modify (·.insert n out)
  return out

def main (args : List String) : IO UInt32 := do
  let out := args.headD "ui/data/raw_decls.json"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanInterp }] {}
  let mut keep : NameSet := {}
  for (n, _) in env.constants.toList do
    if inProject env n && isUserFacing env n then keep := keep.insert n
  let memo ← IO.mkRef ({} : Std.HashMap Name NameSet)
  let mut decls : Array Json := #[]
  for n in keep.toList do
    let some ci := env.find? n | continue
    let some r := rangeOf env n | continue
    let deps ← projectDeps env keep n memo
    let doc ← findDocString? env n
    decls := decls.push <| Json.mkObj [
      ("name", toJson (displayName n).toString),
      ("private", toJson (isPrivateName n)),
      ("kind", toJson (kindOf env n ci)),
      ("module", toJson ((moduleOf env n).getD .anonymous).toString),
      ("line", toJson r.range.pos.line),
      ("endLine", toJson r.range.endPos.line),
      ("doc", toJson (doc.getD "")),
      ("deps", toJson (deps.toList.map (fun d => (displayName d).toString)))]
  IO.FS.writeFile out (Json.compress (Json.mkObj [("decls", Json.arr decls)]))
  IO.println s!"wrote {decls.size} declarations to {out}"
  return 0
