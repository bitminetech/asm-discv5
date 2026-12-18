import Equal.Discv5OnNodesRISCV64

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)
open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)
open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : Machine}
variable {p : Placement} {base : Address}
variable {d : SendMessage.Input}
variable {c : Driver p base l i d code initial}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (c : Driver p base l i d code initial) : Prop where
  image : ∀ q, (callerCode base).Contains q → code q
  envelope : Bounds l code
  retire : Space l d (reserve l code)
  linear : RequestDispatch.RISCV64.Linear p l (reserve l code)
  scratchAligned : l.scratch.base.toNat % 8 = 0
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  guard : ∀ op s, Reached c op s → Guard p base initial s
  region : Guard p base initial (pushState p initial base 13)
  leave_platform : ∀ s, Reached c (.body .leave) s →
    Inv p base l i d code initial .leave s →
    ExitPlatform p initial s base
  idSize_read : ∀ s, Reached c (.body .idSize) s →
    Inv p base l i d code initial .idSize s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+72#64)
  badId_read : ∀ s, Reached c (.body .idSize) s →
    Inv p base l i d code initial .idSize s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+72#64)
  totalField_host : ∀ s, Reached c .totalField s →
    Inv p base l i d code initial .totalField s →
    FieldMapping p (msg_fieldCall s base) i.query code
  totalItem_host : ∀ s, Reached c .totalItem s →
    Inv p base l i d code initial .totalItem s →
    ItemUInt.RISCV64.NodesMapping (copyPlacement p) (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv p base l i d code initial .loadId s →
    LoadBE.RISCV64.NodesHost (view p (load_beCall s base l.scratch.base)) (load_beCall s base l.scratch.base) (childPC base .load_be) code
  identify_host : ∀ s, Reached c .identify s →
    Inv p base l i d code initial .identify s →
    RequestMatch.RISCV64.NodesHost code p (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match)
  recordsField_host : ∀ s, Reached c .recordsField s →
    Inv p base l i d code initial .recordsField s →
    FieldMapping p (msg_field_2Call s base l.scratch.base) i.query code
  kind_read : ∀ s, Reached c (.body .kind) s →
    Inv p base l i d code initial .kind s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((field l i.query 2)+0#64)
  notList_read : ∀ s, Reached c (.body .kind) s →
    Inv p base l i d code initial .kind s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((field l i.query 2)+0#64)
  select_read : ∀ s, Reached c (.body .select) s →
    Inv p base l i d code initial .select s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 126#64)
  activate_indexRead : ∀ s, Reached c (.body .activate) s →
    Inv p base l i d code initial .activate s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i+127#64)
  activate_stateRead : ∀ s, Reached c (.body .activate) s →
    Inv p base l i d code initial .activate s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+8#64)
  activate_flagRead : ∀ s, Reached c (.body .activate) s →
    Inv p base l i d code initial .activate s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t
      ((lookupArea l (rowIndex i)).base+32#64)
  prepare_read : ∀ s, Reached c (.body .prepare) s →
    Inv p base l i d code initial .prepare s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (OnPong.header l+8#64)
  prepare_readCount : ∀ s, Reached c (.body .prepare) s →
    Inv p base l i d code initial .prepare s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (field l i.query 2+24#64)
  advance_read : ∀ j x s, Reached c (.body (.advance j)) s →
    Inv p base l i d code initial (.advance j x) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((OnPong.location l i.query j)+24#64)
  visit_access : ∀ j x s, Reached c (.visit j x) s →
    Inv p base l i d code initial (.visit j x) s →
    RecordAccess l code p (childPC base .nodes_record) (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i))
  visit_host : ∀ j x s, Reached c (.visit j x) s →
    Inv p base l i d code initial (.visit j x) s →
    ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.RISCV64.VisitHost (visitLayout l i j x) p (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) (childPC base .nodes_record) c.image parsed)
  known_read : ∀ s, Reached c (.body .known) s →
    Inv p base l i d code initial .known s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 138#64)
  hasTotal_read : ∀ s, Reached c (.body .known) s →
    Inv p base l i d code initial .known s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 138#64)
  setLimit_write : ∀ s, Reached c (.body .setLimit) s →
    Inv p base l i d code initial .setLimit s →
    ∀ t, Kept s t → t.mem = s.mem → ENREndpoint.RISCV64.OrdinaryWrite
      (put t .nextPC (fallPC base 101)) (requestPtr l i + 138#64) (p.physical (requestPtr l i + 138#64)) 1
  increase_read : ∀ s, Reached c (.body .increase) s →
    Inv p base l i d code initial .increase s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 137#64)
  increase_write : ∀ s, Reached c (.body .increase) s →
    Inv p base l i d code initial .increase s →
    ∀ t, Kept s t → t.mem = s.mem → ENREndpoint.RISCV64.OrdinaryWrite
      (put t .nextPC (fallPC base 104)) (requestPtr l i + 137#64) (p.physical (requestPtr l i + 137#64)) 1
  increase_after : ∀ s, Reached c (.body .increase) s →
    Inv p base l i d code initial .increase s →
    Guard p base initial (incremented p base l i s)
  retire_host : ∀ s, Reached c .retire s →
    Inv p base l i d code initial .retire s →
    RequestEnd.RISCV64.PongHost (c.retire s (request_endCall s base l.scratch.base (record l (indexOf i)).base))
  extend_read : ∀ s, Reached c (.body .extend) s →
    Inv p base l i d code initial .extend s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+24#64)
  extend_write : ∀ s, Reached c (.body .extend) s →
    Inv p base l i d code initial .extend s →
    ∀ t, Kept s t → t.mem = s.mem → Bucket.RISCV64.OrdinaryWordWrite
      (put t .nextPC (fallPC base 113)) (requestPtr l i + 128#64) (p.physical (requestPtr l i + 128#64))
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

theorem message_entry (host : MessageHost c)
    (origin : Start p base l i d code initial)
    (rows : InputRows l i p initial) :
    Boundary c := by
  exact ⟨⟨origin,rows,host.guard,host.region,host.leave_platform,host.idSize_read,host.badId_read,host.totalField_host,host.totalItem_host,host.loadId_host,host.identify_host,host.recordsField_host,host.kind_read,host.notList_read,host.select_read,host.activate_indexRead,host.activate_stateRead,host.activate_flagRead,host.prepare_read,host.prepare_readCount,host.advance_read,host.visit_access,host.visit_host,host.known_read,host.hasTotal_read,host.setLimit_write,host.increase_read,host.increase_write,host.increase_after,host.retire_host,host.extend_read,host.extend_write⟩,host.fetch,host.data⟩

end Discv5.OnNodes.RISCV64
