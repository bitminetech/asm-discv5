import Equal.Discv5OnNodesARM64

namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (continuation)
open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)
open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : State}
variable {d : SendMessage.Input}
variable {c : Driver l i d code initial}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (c : Driver l i d code initial) : Prop where
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  retire : Space l d (reserve l code)
  guard : ∀ op s, Reached c op s → Guard initial s
  leave_read : ∀ s, Reached c (.body .leave) s →
    Inv l i d code initial .leave s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  idSize_read : ∀ s, Reached c (.body .idSize) s →
    Inv l i d code initial .idSize s →
    s.mem.canRead (l.scratch.base+72#64) 8 = true
  badId_read : ∀ s, Reached c (.body .idSize) s →
    Inv l i d code initial .idSize s →
    s.mem.canRead (l.scratch.base+72#64) 8 = true
  totalField_host : ∀ s, Reached c .totalField s →
    Inv l i d code initial .totalField s →
    FieldMapping (msg_fieldCall initial.pc s) i.query code
  totalItem_host : ∀ s, Reached c .totalItem s →
    Inv l i d code initial .totalItem s →
    ItemUInt.ARM64.NodesMapping (item_uintCall initial.pc s) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv l i d code initial .loadId s →
    LoadBE.ARM64.NodesHost (load_beCall initial.pc s) code
  identify_host : ∀ s, Reached c .identify s →
    Inv l i d code initial .identify s →
    RequestMatch.ARM64.NodesHost code (request_matchCall initial.pc s)
  recordsField_host : ∀ s, Reached c .recordsField s →
    Inv l i d code initial .recordsField s →
    FieldMapping (msg_field_2Call initial.pc s) i.query code
  kind_read : ∀ s, Reached c (.body .kind) s →
    Inv l i d code initial .kind s →
    s.mem.canRead (field l i.query 2) 8 = true
  notList_read : ∀ s, Reached c (.body .kind) s →
    Inv l i d code initial .kind s →
    s.mem.canRead (field l i.query 2) 8 = true
  select_read : ∀ s, Reached c (.body .select) s →
    Inv l i d code initial .select s →
    s.mem.canRead (requestPtr l i + 126#64) 1 = true
  activate_indexRead : ∀ s, Reached c (.body .activate) s →
    Inv l i d code initial .activate s →
    s.mem.canRead (requestPtr l i + 127#64) 1 = true
  activate_stateRead : ∀ s, Reached c (.body .activate) s →
    Inv l i d code initial .activate s →
    s.mem.canRead (l.scratch.base + 8#64) 8 = true
  activate_flagRead : ∀ s, Reached c (.body .activate) s →
    Inv l i d code initial .activate s →
    s.mem.canRead ((lookupArea l (rowIndex i)).base + 32#64) 8 = true
  prepare_read : ∀ s, Reached c (.body .prepare) s →
    Inv l i d code initial .prepare s →
    s.mem.canRead (OnPong.header l+8#64) 8 = true
  prepare_readCount : ∀ s, Reached c (.body .prepare) s →
    Inv l i d code initial .prepare s →
    s.mem.canRead (field l i.query 2+24#64) 8 = true
  advance_read : ∀ j x s, Reached c (.body (.advance j)) s →
    Inv l i d code initial (.advance j x) s →
    s.mem.canRead ((OnPong.location l i.query j)+24#64) 8 = true
  visit_access : ∀ j x s, Reached c (.visit j x) s →
    Inv l i d code initial (.visit j x) s →
    RecordAccess l code (nodes_recordCall initial.pc s)
  visit_host : ∀ j x s, Reached c (.visit j x) s →
    Inv l i d code initial (.visit j x) s →
    ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.ARM64.VisitHost (visitLayout l i j x) (nodes_recordCall initial.pc s) c.image parsed)
  known_read : ∀ s, Reached c (.body .known) s →
    Inv l i d code initial .known s →
    s.mem.canRead (requestPtr l i + 138#64) 1 = true
  hasTotal_read : ∀ s, Reached c (.body .known) s →
    Inv l i d code initial .known s →
    s.mem.canRead (requestPtr l i + 138#64) 1 = true
  setLimit_write : ∀ s, Reached c (.body .setLimit) s →
    Inv l i d code initial .setLimit s →
    s.mem.canWrite (requestPtr l i+138#64) 1 = true
  increase_read : ∀ s, Reached c (.body .increase) s →
    Inv l i d code initial .increase s →
    s.mem.canRead (requestPtr l i + 137#64) 1 = true
  increase_write : ∀ s, Reached c (.body .increase) s →
    Inv l i d code initial .increase s →
    s.mem.canWrite (requestPtr l i + 137#64) 1 = true
  retire_host : ∀ s, Reached c .retire s →
    Inv l i d code initial .retire s →
    RequestEnd.ARM64.PongHost (c.retire s (request_endCall initial.pc s))
  extend_read : ∀ s, Reached c (.body .extend) s →
    Inv l i d code initial .extend s →
    s.mem.canRead (l.scratch.base+24#64) 8 = true
  extend_write : ∀ s, Reached c (.body .extend) s →
    Inv l i d code initial .extend s →
    s.mem.canWrite (requestPtr l i + 128#64) 8 = true
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

theorem message_entry (host : MessageHost c)
    (origin : Start l i d code initial)
    (rows : InputRows l i initial) :
    Boundary c := by
  exact ⟨⟨origin,rows,host.guard,host.leave_read,host.idSize_read,host.badId_read,host.totalField_host,host.totalItem_host,host.loadId_host,host.identify_host,host.recordsField_host,host.kind_read,host.notList_read,host.select_read,host.activate_indexRead,host.activate_stateRead,host.activate_flagRead,host.prepare_read,host.prepare_readCount,host.advance_read,host.visit_access,host.visit_host,host.known_read,host.hasTotal_read,host.setLimit_write,host.increase_read,host.increase_write,host.retire_host,host.extend_read,host.extend_write⟩,host.fetch,host.data⟩

end Discv5.OnNodes.ARM64
