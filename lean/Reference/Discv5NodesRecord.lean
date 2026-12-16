import Reference.Discv5OnAddNode
import Reference.Discv5CandidateInsert
import Reference.Discv5EmitFound

namespace Discv5.NodesRecord

open EthLib.Serialization.Rlp (Item encode)
open Discv5.LogDistance (NodeId)
open Discv5.ENRDecode (CheckedRecord)
open Discv5.OnAddNode (Decompress Verify fields routed selected)

structure Request where
  responder : NodeId
  distances : List Nat

structure Lookup where
  target : NodeId
  found : BitVec 64
  active : List CandidateInsert.Candidate

structure Input where
  table : NodeAdd.Table
  request : Request
  lookup : Option Lookup
  capacity : Nat
  used : Nat

structure Result where
  routing : NodeAdd.Decision
  lookup : Option Lookup
  action : Option EmitFound.Record

def ignored (i : Input) : Result := ⟨.omit, i.lookup, none⟩

/-- Record items are lists. The wire includes their original RLP prefix. -/
def recordWire : Item → Option ByteArray
  | .bytes _ => none
  | .list items => (encode (.list items)).toOption

def requested (request : Request) (id : NodeId) : Bool :=
  request.distances.contains (LogDistance.reference request.responder id)

def admitted (i : Input) (id : NodeId) (ep : BitVec 64 × ENREndpoint.Endpoint) : Bool :=
  ep.1 != 0 && decide (1024 < ep.2.port.toNat) && requested i.request id && id != i.table.localId

def endpointBytes (ep : ENREndpoint.Endpoint) : List (BitVec 8) :=
  [ep.port,ep.family,ep.low,ep.high].flatMap fun word =>
    (List.range 8).map (Action.littleByte word)

/-- The seven alignment bytes between the compressed key and the endpoint
are private. The reference uses zeros as the canonical representation. -/
def candidate (record : NodeAdd.CheckedRecord) (ep : ENREndpoint.Endpoint) : CandidateInsert.Node :=
  ⟨record.id, record.publicKey.toArray.toList.map UInt8.toBitVec ++
    List.replicate 7 0 ++ endpointBytes ep⟩

/-- A record not in the active lookup increments the discovery count even
when it lies beyond the closest sixteen or no action reservation fits. -/
def accepted (i : Input) (record : NodeAdd.CheckedRecord) (ep : ENREndpoint.Endpoint) : Result :=
  let routing := NodeAdd.reference i.table record
  let node := candidate record ep
  match i.lookup with
  | none => ⟨routing,none,none⟩
  | some lookup =>
    if CandidateInsert.alreadyKnown node lookup.active then ⟨routing,some lookup,none⟩
    else
      let updated := CandidateInsert.reference i.table.localId lookup.target node lookup.active
      let action := EmitFound.reference i.capacity i.used (NodeAdd.idBytes record.id) record.enr
      ⟨routing, some { lookup with found := lookup.found + 1, active := updated.2 }, action⟩

def checked (i : Input) (wire : ByteArray) (r : CheckedRecord) : Result :=
  if size : r.publicKey.size = 33 then
    let record := routed wire r size
    let ep := ENREndpoint.reference (fields r)
    if admitted i record.id ep then accepted i record ep.2 else ignored i
  else ignored i

def reference (decompress : Decompress) (verify : Verify) (i : Input) (item : Item) : Result :=
  match recordWire item with
  | none => ignored i
  | some wire =>
    match selected decompress verify wire with
    | none => ignored i
    | some r => checked i wire r

end Discv5.NodesRecord
