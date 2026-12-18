import Equal.Discv5OnPongARM64

namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (continuation)
open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)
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
  dispatch : Space (sendLayout l) d (borrow l code)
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
  ipKind_read : ∀ s, Reached c (.body .ipKind) s →
    Inv l i d code initial .ipKind s →
    s.mem.canRead (ipRoot l i.query) 8 = true
  notBytes_read : ∀ s, Reached c (.body .ipKind) s →
    Inv l i d code initial .ipKind s →
    s.mem.canRead (ipRoot l i.query) 8 = true
  four_read : ∀ s, Reached c (.body .four) s →
    Inv l i d code initial .four s →
    s.mem.canRead ((ipRoot l i.query)+16#64) 8 = true
  notFour_read : ∀ s, Reached c (.body .four) s →
    Inv l i d code initial .four s →
    s.mem.canRead ((ipRoot l i.query)+16#64) 8 = true
  compare_read : ∀ s, Reached c (.body .compare) s →
    Inv l i d code initial .compare s →
    s.mem.canRead ((member l (peerOf i))+112#64) 8 = true
  stale_read : ∀ s, Reached c (.body .compare) s →
    Inv l i d code initial .compare s →
    s.mem.canRead ((member l (peerOf i))+112#64) 8 = true
  writePort_write : ∀ s, Reached c (.body .writePort) s →
    Inv l i d code initial .writePort s →
    s.mem.canWrite (baseAt l d 16) 8 = true
  version_write : ∀ s, Reached c (.body .version) s →
    Inv l i d code initial .version s →
    s.mem.canWrite (baseAt l d 24) 8 = true
  payload_read : ∀ s, Reached c (.body .payload) s →
    Inv l i d code initial .payload s →
    s.mem.canRead ((ipRoot l i.query)+8#64) 8 = true
  seqField_host : ∀ s, Reached c .seqField s →
    Inv l i d code initial .seqField s →
    FieldMapping (msg_fieldCall initial.pc s) i.query code
  seqItem_host : ∀ s, Reached c .seqItem s →
    Inv l i d code initial .seqItem s →
    ItemUInt.ARM64.PongMapping (item_uintCall initial.pc s) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv l i d code initial .loadId s →
    LoadBE.ARM64.PongHost (load_beCall initial.pc s) code
  identify_host : ∀ s, Reached c .identify s →
    Inv l i d code initial .identify s →
    RequestMatch.ARM64.PongHost code (request_matchCall initial.pc s)
  ipField_host : ∀ s, Reached c .ipField s →
    Inv l i d code initial .ipField s →
    FieldMapping (msg_field_4Call initial.pc s) i.query code
  portField_host : ∀ s, Reached c .portField s →
    Inv l i d code initial .portField s →
    FieldMapping (msg_field_5Call initial.pc s) i.query code
  portItem_host : ∀ s, Reached c .portItem s →
    Inv l i d code initial .portItem s →
    ItemUInt.ARM64.PongMapping (item_uint_6Call initial.pc s) code
  reserve_host : ∀ s, Reached c .reserve s →
    Inv l i d code initial .reserve s →
    Action.ARM64.PongHost code (actionCall initial.pc s)
  copyIP_host : ∀ s, Reached c .copyIP s →
    Inv l i d code initial .copyIP s →
    CopyMapping (copyCall initial.pc s) code
  copyId_host : ∀ s, Reached c .copyId s →
    Inv l i d code initial .copyId s →
    CopyMapping (copy_9Call initial.pc s) code
  retire_host : ∀ s, Reached c .retire s →
    Inv l i d code initial .retire s →
    RequestEnd.ARM64.PongHost (c.retire (request_endCall initial.pc s))
  request_host : ∀ s, Reached c .request s →
    Inv l i d code initial .request s →
    RequestStart.ARM64.LookupHost (c.request (request_startCall initial.pc s))
  find_host : ∀ s, Reached c .find s →
    Inv l i d code initial .find s →
    NodeFind.ARM64.RequestEndHost code (node_findCall initial.pc s)
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

theorem message_entry (host : MessageHost c)
    (origin : Start l i d code initial) :
    Boundary c := by
  exact ⟨⟨origin,host.guard,host.leave_read,host.idSize_read,host.badId_read,host.ipKind_read,host.notBytes_read,host.four_read,host.notFour_read,host.compare_read,host.stale_read,host.writePort_write,host.version_write,host.payload_read,host.seqField_host,host.seqItem_host,host.loadId_host,host.identify_host,host.ipField_host,host.portField_host,host.portItem_host,host.reserve_host,host.copyIP_host,host.copyId_host,host.retire_host,host.request_host,host.find_host⟩,host.fetch,host.data⟩

end Discv5.OnPong.ARM64
