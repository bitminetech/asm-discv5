import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def loadAt (path : String) (modules : List Name) : IO Environment := do
  initSearchPath (← findSysroot) ((path.splitOn ":").map System.FilePath.mk)
  importModules (modules.map fun module => { module }).toArray {} (loadExts := false)

private def origin (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!

private def byteOrderName (name : Name) : Name :=
  if (`EthLib.Base.ByteOrder).isPrefixOf name then translate name
  else if (`_private.EthLib.Base.ByteOrder).isPrefixOf name then translate name
  else name
where
  translate : Name → Name
    | .anonymous => .anonymous
    | .str parent segment => .str (translate parent)
        (if segment == "EthLib" then "EthLibPacket" else segment)
    | .num parent index => .num (translate parent) index

private def scalarName (name : Name) : Name :=
  if (`EthLib.Base.ByteOrder.ofBE).isPrefixOf name then byteOrderName name
  else name

private partial def byteOrderExpr (translate : Name → Name) (expression : Expr) : Expr :=
  expression.replace fun part =>
    match part with
    | .const name levels =>
      let target := translate name
      if target == name then none else some (.const target levels)
    | .proj name index term =>
      let target := translate name
      if target == name then none else some (.proj target index (byteOrderExpr translate term))
    | .lit (.strVal message) =>
      let target := if translate `EthLib.Base.ByteOrder == `EthLib.Base.ByteOrder then
        message.replace "EthLib.Base.ByteOrder.ofBE" "EthLibPacket.Base.ByteOrder.ofBE"
      else message.replace "EthLib.Base.ByteOrder" "EthLibPacket.Base.ByteOrder"
      if target == message then none else some (.lit (.strVal target))
    | _ => none

private def verify (ordinary : Environment) (theoremNames : List Name) : MetaM Unit := do
  let mixed ← getEnv
  for root in theoremNames do
    let (_, closure) := ((CollectAxioms.collect root).run ordinary).run {}
    unless closure.visited.contains root do throwError "missing ordinary theorem {root}"
    unless closure.axioms.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
      throwError "forbidden axioms in ordinary theorem {root}"
    let byteOrder := #[`ARM64.discv5_load_be.equal, `X86_64.discv5_load_be.equal,
      `RISCV64.discv5_load_be.equal,
      `Discv5.LoadBE.X86_64.completed_trace, `ARM64.discv5_item_uint.equal,
      `X86_64.discv5_item_uint.equal, `RISCV64.discv5_item_uint.equal,
      `ARM64.discv5_log_distance.equal, `X86_64.discv5_log_distance.equal, `RISCV64.discv5_log_distance.equal,
      `ARM64.discv5_lookup_distances.equal, `X86_64.discv5_lookup_distances.equal,
      `RISCV64.discv5_lookup_distances.equal, `ARM64.discv5_candidate_insert.equal,
      `X86_64.discv5_candidate_insert.equal, `RISCV64.discv5_candidate_insert.equal].contains root
    -- RequestMessage uses the same pinned Scalar reader as MsgFinish.
    -- Translate only ofBE. Encoding (toBE) must still agree literally.
    let scalar := #[`Discv5.MsgFinish.ethlib_message_body, `Discv5.RequestMessage.typed_reference,
      `ARM64.discv5_request_message.equal, `X86_64.discv5_request_message.equal,
      `RISCV64.discv5_request_message.equal].contains root
    let translateName := if byteOrder then byteOrderName else if scalar then scalarName else id
    let translateExpr := if byteOrder || scalar then byteOrderExpr translateName else id
    for name in closure.visited.toList do
      let some before := ordinary.find? name | throwError "no ordinary declaration {name}"
      let translated := translateName name
      let some after := mixed.find? translated | throwError "no mixed declaration {translated}"
      let translateOrigin := if translated == name then id else byteOrderName
      unless (origin ordinary name).map translateOrigin == origin mixed translated do
        throwError "provider differs for {name}"
      unless before.levelParams == after.levelParams do throwError "levels differ for {name}"
      unless (translateExpr before.type).eqv after.type do throwError "type differs for {name}"
      match before.value? true, after.value? true with
      | some old, some new =>
        unless (translateExpr old).eqv new do throwError "value differs for {name}"
      | none, none => pure ()
      | _, _ => throwError "declaration kind differs for {name}"
    IO.println s!"EXACT CONSUMER CLOSURE PASS {root} {closure.visited.toList.length}"

def main (args : List String) : IO Unit := do
  let ordinary :: mixed :: isa :: flags := args | throw (IO.userError "expected ordinary path, mixed path and ISA")
  let receiving := flags.head? == some "--on-nodes"
  let flags := if receiving then flags.drop 1 else flags
  let pong := flags.head? == some "--on-pong"
  let flags := if pong then flags.drop 1 else flags
  let requestHeader := pong || receiving
  let findNode := flags.head? == some "--on-findnode"
  let flags := if findNode then flags.drop 1 else flags
  let requestEnd := flags.head? == some "--request-end"
  let flags := if requestEnd then flags.drop 1 else flags
  let start := flags.head? == some "--lookup-start"
  let flags := if start then flags.drop 1 else flags
  let lookup := flags.head? == some "--lookup"
  let flags := if lookup then flags.drop 1 else flags
  let requests := flags.head? == some "--requests"
  let flags := if requests then flags.drop 1 else flags
  let nodes := flags == ["--nodes", "--ping"] || flags == ["--nodes", "--talk"]
  let flags := if nodes then flags.drop 1 else flags
  let ping := flags == ["--ping"]
  let talk := flags == ["--talk"] || ping
  let reply := flags == ["--reply"] || talk
  let message := flags == ["--send-message"] || reply
  let encoder := flags == ["--packet-encode"] || message
  let loadBE := flags == ["--load-be"]
  unless (!requestHeader || requestEnd) && (!findNode || nodes) && (!(start || requestEnd) || lookup) && (!lookup || requests) && (!requests || message) && (flags.isEmpty || loadBE || encoder) do
    throw (IO.userError "unexpected CTR ordinary callee selection")
  let (suffix, namespaceName) ← match isa with
    | "arm64" => pure ("ARM64", "ARM64")
    | "x86_64" => pure ("X86_64", "X86_64")
    | "riscv64" => if encoder then pure ("RISCV64", "RISCV64") else
        throw (IO.userError "expected RISC-V encoder selection")
    | _ => throw (IO.userError s!"unknown CTR consumer ISA {isa}")
  let modules := (if message then ["Copy", "StoreBE", "SessionFind", "ByteEqual", "SendPacket", "Action", "Zero"]
    else if encoder then ["Copy", "StoreBE"] else ["Copy", "SendPacket", "Action", "Zero"]).map
    (fun name => s!"Equal.Discv5{name}{suffix}".toName)
  let roots := (if message then ["copy", "store_be", "session_find", "equal", "send_packet", "action", "zero"]
    else if encoder then ["copy", "store_be"] else ["copy", "send_packet", "action", "zero"]).map
    (fun name => s!"{namespaceName}.discv5_{name}.equal".toName)
  let modules := modules ++ (if !requestHeader then [] else [s!"Equal.Discv5RequestMatch{suffix}".toName])
  let roots := roots ++ (if !requestHeader then [] else [s!"{namespaceName}.discv5_request_match.equal".toName])
  let modules := modules ++ (if !findNode then [] else [s!"Equal.Discv5LogDistance{suffix}".toName])
  let roots := roots ++ (if !findNode then [] else [s!"{namespaceName}.discv5_log_distance.equal".toName])
  let modules := modules ++ (if !requestEnd then [] else
    ["NodeFind", "NodeRemove", "CandidateFind"].map (fun n => s!"Equal.Discv5{n}{suffix}".toName))
  let roots := roots ++ (if !requestEnd then [] else
    ["node_find", "node_remove", "candidate_find"].map (fun n => s!"{namespaceName}.discv5_{n}.equal".toName))
  let modules := modules ++ (if !start then [] else [s!"Equal.Discv5CandidateInsert{suffix}".toName])
  let roots := roots ++ (if !start then [] else [s!"{namespaceName}.discv5_candidate_insert.equal".toName])
  let modules := modules ++ (if !lookup then [] else
    ["LookupDistances", "EmitDone"].map (fun n => s!"Equal.Discv5{n}{suffix}".toName))
  let roots := roots ++ (if !lookup then [] else
    ["lookup_distances", "emit_done"].map (fun n => s!"{namespaceName}.discv5_{n}.equal".toName))
  let modules := modules ++ (if !requests then [] else
    [s!"Equal.Discv5RequestMessage{suffix}".toName, `Proofs.Discv5RequestMessageEthLib])
  let roots := roots ++ (if !requests then [] else
    [s!"{namespaceName}.discv5_request_message.equal".toName, `Discv5.RequestMessage.typed_reference])
  let modules := modules ++ (if !reply then [] else
    [s!"Equal.Discv5MsgFinish{suffix}".toName, s!"Equal.Discv5RLPHeader{suffix}".toName,
     `Proofs.Discv5MsgFinishEthLibMessage])
  let roots := roots ++ (if !reply then [] else
    [s!"{namespaceName}.discv5_msg_finish.equal".toName,
     s!"{namespaceName}.discv5_rlp_header.equal".toName, `Discv5.MsgFinish.ethlib_message_body])
  let modules := modules ++ (if !talk then [] else
    [s!"Equal.Discv5ReqidOut{suffix}".toName, s!"Equal.Discv5RLPBytes{suffix}".toName,
     `Proofs.Discv5RLPBytesEthLib])
  let roots := roots ++ (if !talk then [] else
    [s!"{namespaceName}.discv5_reqid_out.equal".toName,
     s!"{namespaceName}.discv5_rlp_bytes.equal".toName, `Discv5.RLPBytes.ethlib_equivalent])
  let modules := modules ++ (if !(ping || findNode || requestHeader) then [] else
    ["MsgField", "ItemUInt"].map (fun n => s!"Equal.Discv5{n}{suffix}".toName))
  let roots := roots ++ (if !(ping || findNode || requestHeader) then [] else
    ["msg_field", "item_uint"].map (fun n => s!"{namespaceName}.discv5_{n}.equal".toName))
  let modules := modules ++ (if ping || nodes then [s!"Equal.Discv5RLPUInt{suffix}".toName] else [])
  let roots := roots ++ (if ping || nodes then [s!"{namespaceName}.discv5_rlp_uint.equal".toName] else [])
  let modules := modules ++ (if !nodes then [] else
    [s!"Equal.Discv5ResultRecord{suffix}".toName, `Proofs.Discv5RLPUIntEthLib])
  let roots := roots ++ (if !nodes then [] else
    [s!"{namespaceName}.discv5_result_record.equal".toName, `Discv5.RLPUInt.encode_scalar_ethlib])
  let modules := modules ++ (if !(loadBE || requestHeader) then [] else [s!"Equal.Discv5LoadBE{suffix}".toName])
  let roots := roots ++ (if !(loadBE || requestHeader) then [] else [s!"{namespaceName}.discv5_load_be.equal".toName])
  let roots := roots ++ (if (loadBE || requestHeader) && isa == "x86_64" then [`Discv5.LoadBE.X86_64.completed_trace] else [])
  let a ← loadAt ordinary modules
  let b ← loadAt mixed modules
  let _ ← (verify a roots).toIO
    { fileName := "<ordinary callee closure>", fileMap := default } { env := b }
