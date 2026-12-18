import Equal.Discv5OnPongRISCV64

namespace Discv5.OnPong.RISCV64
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
  dispatch : Space (sendLayout l) d (borrow l code)
  linear : RequestDispatch.RISCV64.Linear p l (reserve l code)
  sendLinear : RequestDispatch.RISCV64.Linear p (sendLayout l) (borrow l code)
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
  ipKind_read : ∀ s, Reached c (.body .ipKind) s →
    Inv p base l i d code initial .ipKind s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+0#64)
  notBytes_read : ∀ s, Reached c (.body .ipKind) s →
    Inv p base l i d code initial .ipKind s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+0#64)
  four_read : ∀ s, Reached c (.body .four) s →
    Inv p base l i d code initial .four s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+16#64)
  notFour_read : ∀ s, Reached c (.body .four) s →
    Inv p base l i d code initial .four s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+16#64)
  compare_read : ∀ s, Reached c (.body .compare) s →
    Inv p base l i d code initial .compare s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((member l (peerOf i))+112#64)
  stale_read : ∀ s, Reached c (.body .compare) s →
    Inv p base l i d code initial .compare s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((member l (peerOf i))+112#64)
  writePort_mapping : ∀ s, Reached c (.body .writePort) s →
    Inv p base l i d code initial .writePort s →
    Contiguous p (baseAt l d 16)
  writePort_write : ∀ s, Reached c (.body .writePort) s →
    Inv p base l i d code initial .writePort s →
    ∀ t, Kept s t → t.mem = s.mem → Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put t .nextPC (fallPC base 64)) (baseAt l d 16) (p.physical (baseAt l d 16))
  version_mapping : ∀ s, Reached c (.body .version) s →
    Inv p base l i d code initial .version s →
    Contiguous p (baseAt l d 24)
  version_write : ∀ s, Reached c (.body .version) s →
    Inv p base l i d code initial .version s →
    ∀ t, Kept s t → t.mem = s.mem → Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put t .nextPC (fallPC base 69)) (baseAt l d 24) (p.physical (baseAt l d 24))
  payload_read : ∀ s, Reached c (.body .payload) s →
    Inv p base l i d code initial .payload s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+8#64)
  seqField_host : ∀ s, Reached c .seqField s →
    Inv p base l i d code initial .seqField s →
    FieldMapping p (msg_fieldCall s base) i.query code
  seqItem_host : ∀ s, Reached c .seqItem s →
    Inv p base l i d code initial .seqItem s →
    ItemUInt.RISCV64.PongMapping (copyPlacement p) (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv p base l i d code initial .loadId s →
    LoadBE.RISCV64.PongHost (view p (load_beCall s base l.scratch.base)) (load_beCall s base l.scratch.base) (childPC base .load_be) code
  identify_host : ∀ s, Reached c .identify s →
    Inv p base l i d code initial .identify s →
    RequestMatch.RISCV64.PongHost code p (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match)
  ipField_host : ∀ s, Reached c .ipField s →
    Inv p base l i d code initial .ipField s →
    FieldMapping p (msg_field_4Call s base l.scratch.base) i.query code
  portField_host : ∀ s, Reached c .portField s →
    Inv p base l i d code initial .portField s →
    FieldMapping p (msg_field_5Call s base l.scratch.base) i.query code
  portItem_host : ∀ s, Reached c .portItem s →
    Inv p base l i d code initial .portItem s →
    ItemUInt.RISCV64.PongMapping (copyPlacement p) (item_uint_6Call s base (field l i.query 3) l.scratch.base) (childPC base .item_uint) code
  reserve_host : ∀ s, Reached c .reserve s →
    Inv p base l i d code initial .reserve s →
    Action.RISCV64.PongHost code p (actionCall s base l.scratch.base) (childPC base .action)
  copyIP_host : ∀ s, Reached c .copyIP s →
    Inv p base l i d code initial .copyIP s →
    CopyMapping p (childPC base .copy) (copyCall s base (BitVec.ofNat 64 (octets i))) code
  copyId_host : ∀ s, Reached c .copyId s →
    Inv p base l i d code initial .copyId s →
    CopyMapping p (childPC base .copy) (copy_9Call s base (slot l d).base l.scratch.base) code
  retire_host : ∀ s, Reached c .retire s →
    Inv p base l i d code initial .retire s →
    RequestEnd.RISCV64.PongHost (c.retire (request_endCall s base l.scratch.base (record l (indexOf i)).base))
  request_host : ∀ s, Reached c .request s →
    Inv p base l i d code initial .request s →
    RequestStart.RISCV64.LookupHost (c.request (request_startCall s base l.scratch.base (member l (peerOf i))))
  find_host : ∀ s, Reached c .find s →
    Inv p base l i d code initial .find s →
    NodeFind.RISCV64.RequestEndHost code p (node_findCall s base l.scratch.base (record l (indexOf i)).base) (childPC base .node_find)
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

theorem message_entry (host : MessageHost c)
    (origin : Start p base l i d code initial) :
    Boundary c := by
  exact ⟨⟨origin,host.guard,host.region,host.leave_platform,host.idSize_read,host.badId_read,host.ipKind_read,host.notBytes_read,host.four_read,host.notFour_read,host.compare_read,host.stale_read,host.writePort_mapping,host.writePort_write,host.version_mapping,host.version_write,host.payload_read,host.seqField_host,host.seqItem_host,host.loadId_host,host.identify_host,host.ipField_host,host.portField_host,host.portItem_host,host.reserve_host,host.copyIP_host,host.copyId_host,host.retire_host,host.request_host,host.find_host⟩,host.fetch,host.data⟩

end Discv5.OnPong.RISCV64
