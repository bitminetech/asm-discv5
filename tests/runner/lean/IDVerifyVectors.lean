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
  unless wantStatus == 0 do
    throw s!"{label}: expected a successful signing vector"
  let input : Discv5.IDSign.Input := ⟨key, challenge.take 63, ephemeral.take 33, destination⟩
  match Discv5.IDSign.reference input with
  | .error _ => throw s!"{label}: pinned identity signer rejected a valid input"
  | .ok signature =>
    unless signature.data == wantBytes.toArray do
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

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "usage: lean --run IDVerifyVectors.lean HANDSHAKE_BIN")
  match runCases (← IO.FS.readBinFile path) with
  | .ok (checked, derived, signed) =>
    IO.println s!"PASS Lean discv5_id_sign reference: {signed} vectors"
    IO.println s!"PASS Lean discv5_id_verify: {checked} vectors"
    IO.println s!"PASS Lean discv5_derive_keys: {derived} vectors"
    return 0
  | .error message => throw (IO.userError message)
