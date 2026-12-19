import Reference.Discv5EntrySet
import Reference.Discv5RLPBytes
import Reference.Discv5RLPUInt

namespace Discv5.RecordBuild

open EthLib.Networking.Enr
open EthLib.Serialization.Rlp
open Discv5.EntrySet (Entry capacity)

abbrev Bytes := List (BitVec 8)

def pack (bs : Bytes) : ByteArray := ⟨(bs.map UInt8.ofBitVec).toArray⟩

structure Input where
  seq : UInt64
  entries : List Entry

def Input.Valid (x : Input) : Prop :=
  x.entries.length ≤ capacity ∧ ∀ entry ∈ x.entries, entry.Valid

def Input.record (x : Input) (signature : ByteArray) : Enr :=
  ⟨signature,x.seq,x.entries.map Entry.enrPair⟩

def field (xs : List UInt8) : Bytes := RLPBytes.reference (xs.map UInt8.toBitVec)

def fields (xs : List Entry) : Bytes :=
  xs.flatMap fun e => field e.key ++ field e.value

def payload (x : Input) := RLPUInt.reference x.seq.toBitVec ++ fields x.entries

def wrap (xs : Bytes) := RLPHeader.reference (BitVec.ofNat 64 xs.length) 0xc0#64 ++ xs

def content (x : Input) := wrap (payload x)

def signed (x : Input) (sig : Bytes) := wrap (RLPBytes.reference sig ++ payload x)

end Discv5.RecordBuild
