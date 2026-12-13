import Lean.Meta.AppBuilder
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def loadFrom (path : String) (module : Name) : IO Environment := do
  initSearchPath (← findSysroot) ((path.splitOn ":").map System.FilePath.mk)
  importModules #[{ module }] {} (loadExts := false)

private def provider (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  return (← env.header.modules[index]?).module

private def sameKind (first second : ConstantInfo) : Bool :=
  match first, second with
  | .axiomInfo a, .axiomInfo b => a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b => a.safety == b.safety
  | .thmInfo _, .thmInfo _ => true
  | .opaqueInfo a, .opaqueInfo b => a.isUnsafe == b.isUnsafe
  | .quotInfo a, .quotInfo b =>
    match a.kind, b.kind with
    | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
    | _, _ => false
  | .ctorInfo a, .ctorInfo b =>
    a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
      a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .inductInfo a, .inductInfo b =>
    a.ctors == b.ctors && a.all == b.all && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.numNested == b.numNested &&
      a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .recInfo a, .recInfo b =>
    a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k &&
      a.isUnsafe == b.isUnsafe && a.rules.length == b.rules.length &&
      (a.rules.zip b.rules).all (fun (x, y) => x.ctor == y.ctor && x.nfields == y.nfields && x.rhs.eqv y.rhs)
  | _, _ => false

private def nestedDeclarations (info : ConstantInfo) : List Name :=
  match info with
  | .inductInfo val => val.all ++ val.ctors
  | .ctorInfo val => [val.induct]
  | .recInfo val =>
    val.all ++ (val.rules.flatMap fun rule => rule.ctor :: rule.rhs.getUsedConstants.toList)
  | _ => []

private partial def compareClosure (pinned candidate : Environment) (name : Name) :
    StateT NameSet IO Unit := do
  if (← get).contains name then return
  modify (·.insert name)
  let some old := pinned.find? name | throw (IO.userError s!"Pinned declaration is missing: {name}")
  let some new := candidate.find? name | throw (IO.userError s!"Candidate declaration is missing: {name}")
  unless provider pinned name == provider candidate name do
    throw (IO.userError s!"Provider differs: {name}")
  unless old.levelParams == new.levelParams && old.type.eqv new.type && sameKind old new do
    throw (IO.userError s!"Declaration differs: {name}")
  let follow := compareClosure pinned candidate
  old.type.getUsedConstants.forM follow
  (nestedDeclarations old).forM follow
  match old.value? true, new.value? true with
  | some a, some b =>
    unless a.eqv b do throw (IO.userError s!"Declaration body differs: {name}")
    a.getUsedConstants.forM follow
  | none, none => pure ()
  | _, _ => throw (IO.userError s!"Declaration body is missing: {name}")

/-- Compare the candidate against requirements from a separately built, reviewed object path. -/
def main (args : List String) : IO Unit := do
  let [pinnedPath, candidatePath, requirementsModule, proofModule, requirements, proof] := args
    | throw (IO.userError "usage: AuditPinned PINNED_PATH CANDIDATE_PATH REQUIREMENTS_MODULE PROOF_MODULE REQUIREMENTS THEOREM")
  let pinned ← loadFrom pinnedPath requirementsModule.toName
  let candidate ← loadFrom candidatePath proofModule.toName
  let requirements := requirements.toName
  let proof := proof.toName
  let equal := `Crypto.Baseline.Stateless.Equal
  unless provider pinned requirements == some requirementsModule.toName &&
      provider candidate proof == some proofModule.toName do
    throw (IO.userError "Unexpected requirements or proof provider")
  let (_, closure) ← (do
    compareClosure pinned candidate equal
    compareClosure pinned candidate requirements : StateT NameSet IO Unit).run {}
  let some (.thmInfo declaration) := candidate.find? proof
    | throw (IO.userError "Missing candidate theorem")
  let typeMatches ← (do
    let expected ← mkAppM equal #[mkConst requirements]
    withTransparency .all <| isDefEq declaration.type expected : MetaM Bool).toIO
      { fileName := "AuditPinned", fileMap := default } { env := candidate }
  unless typeMatches.1 do throw (IO.userError "Candidate theorem type differs from the pinned expected type")
  let (_, axiomClosure) := ((CollectAxioms.collect proof).run candidate).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless (axiomClosure.axioms.filter fun name => !allowed.contains name).isEmpty do
    throw (IO.userError s!"Candidate uses forbidden axioms: {axiomClosure.axioms}")
  IO.println s!"PINNED TYPE PASS {proof}, {closure.toList.length} semantic declarations"
  IO.println s!"AXIOMS PASS {proof}, {axiomClosure.axioms}"
