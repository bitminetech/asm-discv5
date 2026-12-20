import Reference.Discv5Init
import Reference.Discv5RecordChange
import Reference.Discv5IDVerify
import Reference.Discv5IDSign
import Reference.Discv5DeriveKeys

open Discv5.IDVerify

private structure Cursor where
  bytes : ByteArray
  offset : Nat := 0

private def take (cursor : Cursor) (n : Nat) : Except String (Vector UInt8 n × Cursor) :=
  let stop := cursor.offset + n
  if fit : stop ≤ cursor.bytes.size then
    let field := cursor.bytes.extract cursor.offset stop
    have size : field.size = n := by
      rw [ByteArray.size_extract, Nat.min_eq_left fit]
      exact Nat.add_sub_cancel_left _ _
    .ok (⟨field.data, size⟩, {cursor with offset := stop})
  else
    .error s!"truncated vector field at byte {cursor.offset}"

private def number (cursor : Cursor) : Except String (Nat × Cursor) := do
  let (field, next) ← take cursor 8
  let value := field.toList.foldr (fun byte rest => byte.toNat + 256 * rest) 0
  return (value, next)

private def name (cursor : Cursor) : Except String (String × Cursor) := do
  let (length, cursor) ← number cursor
  let (bytes, cursor) ← take cursor length
  let some name := String.fromUTF8? ⟨bytes.toArray⟩ | throw "invalid UTF-8 case name"
  return (name, cursor)

private def verify (label : String) (cursor : Cursor) : Except String Cursor := do
  let (key, cursor) ← take cursor 40
  let (challenge, cursor) ← take cursor 64
  let (ephemeral, cursor) ← take cursor 40
  let (destination, cursor) ← take cursor 32
  let (signature, cursor) ← take cursor 64
  let (wantStatus, cursor) ← number cursor
  let (wantValid, cursor) ← number cursor
  let header := Vector.replicate 96 (0 : UInt8) ++ signature ++ ephemeral.take 33 ++ Vector.replicate 871 (0 : UInt8)
  let result := reference ⟨key.take 33, challenge.take 63, header, destination⟩
  unless status result == wantStatus do
    throw s!"{label}: status {status result}, expected {wantStatus}"
  match result with
  | .invalidKey => pure ()
  | .checked valid =>
    let actual := if valid then 1 else 0
    unless actual == wantValid do
      throw s!"{label}: valid {actual}, expected {wantValid}"
  return cursor

private def deriveSession (label : String) (cursor : Cursor) : Except String Cursor := do
  let (scalar, cursor) ← take cursor 32
  let (peer, cursor) ← take cursor 40
  let (challenge, cursor) ← take cursor 64
  let (initiator, cursor) ← take cursor 32
  let (recipient, cursor) ← take cursor 32
  let (wantStatus, cursor) ← number cursor
  let (wantKeys, cursor) ← take cursor 32
  let result := Discv5.DeriveKeys.reference
    ⟨scalar, peer.take 33, challenge.take 63, initiator, recipient⟩
  let actual := Discv5.DeriveKeys.status result
  unless actual == wantStatus do
    throw s!"{label}: status {actual}, expected {wantStatus}"
  if let some keys := result then
    unless (Discv5.DeriveKeys.encode keys).data == wantKeys.toArray do
      throw s!"{label}: derived session keys differ"
  return cursor

private def checkSignature (label : String) (cursor : Cursor) : Except String Cursor := do
  let (key, cursor) ← take cursor 32
  let (challenge, cursor) ← take cursor 64
  let (ephemeral, cursor) ← take cursor 40
  let (destination, cursor) ← take cursor 32
  let (wantStatus, cursor) ← number cursor
  let (wantBytes, cursor) ← take cursor 64
  let input : Discv5.IDSign.Input := ⟨key, challenge.take 63, ephemeral.take 33, destination⟩
  match Discv5.IDSign.reference input with
  | .error .zeroPrivateKey | .error .scalarOutOfRange =>
    unless wantStatus == 2 do throw s!"{label}: expected an invalid signing key"
  | .error .noNonce =>
    unless wantStatus == 22 do throw s!"{label}: unexpected nonce exhaustion"
  | .error .unrecoverableNonce =>
    unless wantStatus == 23 do throw s!"{label}: unexpected unrecoverable nonce"
  | .error _ => throw s!"{label}: unexpected identity signing error"
  | .ok signature =>
    unless wantStatus == 0 && signature.data == wantBytes.toArray do
      throw s!"{label}: ID signature differs"
  return cursor

private def runCases (bytes : ByteArray) : Except String (Nat × Nat × Nat) := do
  let (magic, cursor) ← take ⟨bytes, 0⟩ 8
  unless (⟨magic.toArray⟩ : ByteArray) == "DISCV5V1".toUTF8 do
    throw "invalid handshake vector header"
  let (count, cursor) ← number cursor
  let mut cursor := cursor
  let mut checked := 0
  let mut derived := 0
  let mut signed := 0
  for _ in [:count] do
    let (kind, next) ← number cursor
    let (label, body) ← name next
    match kind with
    | 4 =>
      cursor ← deriveSession label body
      derived := derived + 1
    | 5 =>
      cursor ← checkSignature label body
      signed := signed + 1
    | 6 =>
      cursor ← verify label body
      checked := checked + 1
    | _ => throw s!"{label}: unexpected handshake case kind {kind}"
  unless cursor.offset == bytes.size do
    throw "bytes remain after the last handshake vector"
  unless checked > 0 do
    throw "no identity verification vectors"
  unless derived > 0 do
    throw "no key derivation vectors"
  unless signed > 0 do
    throw "no identity signing vectors"
  return (checked, derived, signed)

namespace Records
open EthLibIdentity.Cryptography.Secp256k1
open Discv5.RecordBuild
open Discv5.EntrySet (Entry)

private def blob (c : Cursor) : Except String (ByteArray × Cursor) := do
  let (n,c) ← number c
  let (bytes,c) ← take c n
  return (⟨bytes.toArray⟩,c)

private def endpoint (port family : Nat) (addr : Vector UInt8 16) : List Entry :=
  match family with
  | 4 => Discv5.SetEndpoint.ipv4Entries (addr.take 4) (UInt16.ofNat port)
  | 6 => Discv5.SetEndpoint.ipv6Entries addr (UInt16.ofNat port)
  | _ => []

private def config (c : Cursor) : Except String (Discv5.Init.Config × Cursor) := do
  let (key,c) ← take c 32
  let (seq,c) ← number c
  let (port,c) ← number c
  let (family,c) ← number c
  let (addr,c) ← take c 16
  unless port < 65536 && (family == 0 || family == 4 || family == 6) do
    throw "bad record config"
  let entropy := Vector.ofFn fun i : Fin 32 => UInt8.ofNat (i.val * 7 + 1)
  let cfg : Discv5.Init.Config :=
    ⟨key,UInt64.ofNat seq,entropy,1000,UInt16.ofNat port,UInt64.ofNat family,addr,0,0,0,0,0⟩
  return (cfg,c)

private def initCase (label : String) (c : Cursor) : Except String Cursor := do
  let (cfg,c) ← config c
  let (status,c) ← number c
  let (expected,c) ← blob c
  let (actual,node) := Discv5.Init.reference cfg
  unless actual == status do throw s!"{label}: init status differs"
  match node with
  | none =>
    unless status != 0 && expected.size == 0 do throw s!"{label}: unexpected empty node"
  | some st =>
    unless status == 0 && expected == st.wire && st.record.seq == cfg.seq &&
        st.privateKey == cfg.key && st.publicKey.size == 33 && st.now == 1000 &&
        st.nextPing == 2000 && st.bucketLimit == 0 && st.tableLimit == 0 &&
        st.subnet4 == 0 && st.subnet6 == 0 && st.limitLan == 0 do
      throw s!"{label}: initial node differs"
  return c

private def writes (event : ByteArray) : Except String (Option (List Entry)) := do
  let (size,c) ← number ⟨event,0⟩
  let (kind,c) ← number c
  unless size == event.size do throw "invalid record-event fixture size"
  match kind with
  | 4 =>
    let (port,c) ← number c
    let (family,c) ← number c
    let (addr,_) ← take c 16
    if size != 48 || port ≥ 65536 || (family != 4 && family != 6) then return none
    return some (endpoint port family addr)
  | 5 =>
    let (n,c) ← number c
    let (key,c) ← take c 16
    let (m,c) ← number c
    if n == 0 || n > 16 || m > 64 || size != (48 + m + 7) / 8 * 8 then return none
    let (value,_) ← take c m
    let bytes := key.toList.take n
    if Discv5.OwnedKey.ownedKeys.contains (bytes.map UInt8.toBitVec) then return none
    return some [⟨bytes,value.toList⟩]
  | _ => throw "unexpected event in record fixture"

private def steps (label : String) (c : Cursor) : Except String (Nat × Cursor) := do
  let (cfg,c) ← config c
  let some d := cfg.scalar | throw s!"{label}: invalid step key"
  let start := cfg.record d
  let (n,c) ← number c
  let mut current := start
  let mut cursor := c
  for i in [:n] do
    let (event,c) ← blob cursor
    let (status,c) ← number c
    let (record,c) ← blob c
    cursor := c
    match ← writes event with
    | none =>
      unless status == 3 && record.size == 0 do throw s!"{label}/{i}: invalid-event result differs"
    | some entries =>
      let (after,out) := Discv5.RecordChange.reference current d entries 0
      unless status == 0 do throw s!"{label}/{i}: change status differs"
      match out with
      | none =>
        -- The fixtures exercise table and size rejections with valid signing keys.
        let .ok (_,none) := change current d entries | throw s!"{label}/{i}: unexpected signing failure"
        unless record.size == 0 && after.seq == current.seq && after.entries == current.entries do
          throw s!"{label}/{i}: rejected change did not roll back"
      | some emitted =>
        let n := (24 + record.size + 7) / 8 * 8
        let r := emitted.reservation
        unless record.size > 0 && record.size ≤ 300 && record == emitted.encoding &&
            r.kind == 5 && r.offset == 24 && r.length == n && r.usedAfter == n &&
            after.seq == current.seq + 1 do throw s!"{label}/{i}: changed ENR action differs"
      current := after
  return (n,cursor)

/-- Only the local record cases supply signed ENR expectations. Check the
    framing of all other step cases so no later record case is skipped. -/
private def skipStep (kind : Nat) (c : Cursor) : Except String Cursor := do
  match kind with
  | 2 => return (← take c 96).2
  | 3 => return (← take c 32).2
  | 4 => return (← take c 64).2
  | 5 =>
    let (n,c) ← number (← take c 112).2
    let mut cursor := c
    for _ in [:n] do
      let (_,c) ← blob (← take cursor 32).2
      cursor := (← take c 8).2
    let (count,c) ← number cursor
    return (← take c (80 * count)).2
  | _ => throw s!"unknown step kind {kind}"

def check (bytes : ByteArray) (kind : Nat) : Except String Nat := do
  let (magic,c) ← take ⟨bytes,0⟩ 8
  unless (⟨magic.toArray⟩ : ByteArray) == "DISCV5V1".toUTF8 do throw "invalid record fixture header"
  let (n,c) ← number c
  let mut cursor := c
  let mut total := 0
  for _ in [:n] do
    let (tag,c) ← number cursor
    let (label,c) ← name c
    unless tag == kind do throw s!"{label}: unexpected record fixture kind {tag}"
    if tag == 7 then
      cursor ← initCase label c
      total := total + 1
    else
      let (sub,c) ← number c
      if sub == 1 then
        let (count,stop) ← steps label c
        cursor := stop
        total := total + count
      else cursor ← skipStep sub c
  unless cursor.offset == bytes.size && total > 0 do throw "incomplete record fixtures"
  return total

end Records

def main (args : List String) : IO UInt32 := do
  let [path,initPath,stepPath] := args | throw (IO.userError "usage: lean --run IDVerifyVectors.lean HANDSHAKE_BIN INIT_BIN STEP_BIN")
  match runCases (← IO.FS.readBinFile path) with
  | .ok (checked, derived, signed) =>
    IO.println s!"PASS Lean discv5_id_sign reference: {signed} vectors"
    IO.println s!"PASS Lean discv5_id_verify: {checked} vectors"
    IO.println s!"PASS Lean discv5_derive_keys: {derived} vectors"
    for (file,kind) in [(initPath,7),(stepPath,8)] do
      match Records.check (← IO.FS.readBinFile file) kind with
      | .ok count => IO.println s!"PASS Lean ENR reference: {count} checks from {file}"
      | .error message => throw (IO.userError message)
    return 0
  | .error message => throw (IO.userError message)
