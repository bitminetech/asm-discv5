import Equal.Discv5OnNodesX86_64

namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open Bucket.X86_64 (read_write_word)
open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : Cpu}
variable {auth : MsgFinish.X86_64.Authority}
variable {d : SendMessage.Input}
variable {c : Driver l i d code initial}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) : Prop where
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  retire : Space l d (reserve l code)
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true
  guard : ∀ op s, Reached c op s → Guard initial s
  totalField_host : ∀ s, Reached c .totalField s →
    Inv l i d code initial .totalField s →
    FieldMapping auth (msg_fieldCall initial.rip s) i.query code
  totalItem_host : ∀ s, Reached c .totalItem s →
    Inv l i d code initial .totalItem s →
    ItemUInt.X86_64.NodesMapping (itemAuthority auth) (item_uintCall initial.rip s) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv l i d code initial .loadId s →
    LoadBE.X86_64.NodesHost (loadGrant auth) (load_beCall initial.rip s) code
  identify_host : ∀ s, Reached c .identify s →
    Inv l i d code initial .identify s →
    RequestMatch.X86_64.NodesHost code (matchGrant auth) (request_matchCall initial.rip s)
  recordsField_host : ∀ s, Reached c .recordsField s →
    Inv l i d code initial .recordsField s →
    FieldMapping auth (msg_field_2Call initial.rip s) i.query code
  visit_access : ∀ j x s, Reached c (.visit j x) s →
    Inv l i d code initial (.visit j x) s →
    Nonempty (RecordAccess l code (nodes_recordCall initial.rip s))
  visit_host : ∀ j x s, Reached c (.visit j x) s →
    Inv l i d code initial (.visit j x) s →
    ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.X86_64.VisitHost (visitLayout l i j x) (nodes_recordCall initial.rip s) c.image parsed)
  retire_host : ∀ s, Reached c .retire s →
    Inv l i d code initial .retire s →
    RequestEnd.X86_64.PongHost auth (c.retire s (request_endCall initial.rip s))
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

theorem message_entry (host : MessageHost auth c)
    (origin : Start l i d code initial)
    (rows : InputRows l i initial) :
    Boundary auth c := by
  exact ⟨⟨origin,rows,host.guard,host.totalField_host,host.totalItem_host,host.loadId_host,host.identify_host,host.recordsField_host,host.visit_access,host.visit_host,host.retire_host⟩,host.fetch,host.data⟩

end Discv5.OnNodes.X86_64
