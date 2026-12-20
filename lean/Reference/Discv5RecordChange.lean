import ImportedProofs.Secp256k1Sign.Changes
import Reference.Discv5EmitRecord

namespace Discv5.RecordChange

open Discv5.RecordBuild (Input change)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

/-- A step has reserved room for a complete RECORD. The caller retains its
    previous actions and owns the new action only when signing succeeds. -/
def action (used : Nat) (bs : ByteArray) : EmitRecord.Record :=
  let len := EmitRecord.length bs.size
  ⟨⟨Action.bufferHeader + used, len, used + len, EmitRecord.kind⟩, bs⟩

/-- An unavailable signature is a rejected local change. There is no status
    to propagate to the enclosing step. -/
def reference (x : Input) (key : Fn) (writes : List EntrySet.Entry) (used : Nat) :
    Input × Option EmitRecord.Record :=
  match change x key writes with
  | .ok (updated, some bs) => (updated, some (action used bs))
  | _ => (x, none)

end Discv5.RecordChange
