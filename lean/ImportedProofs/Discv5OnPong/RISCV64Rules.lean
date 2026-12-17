import ImportedProofs.Discv5OnPong.RISCV64Ends
import ImportedProofs.Discv5OnPong.RISCV64Tests
import ImportedProofs.Discv5OnPong.RISCV64SaveArgs
import ImportedProofs.Discv5OnPong.RISCV64Header
import ImportedProofs.Discv5OnPong.RISCV64Sizes
import ImportedProofs.Discv5OnPong.RISCV64Limits
import ImportedProofs.Discv5OnPong.RISCV64Store
import ImportedProofs.Discv5OnPong.RISCV64Protocol
import ImportedProofs.Discv5OnPong.RISCV64Source
import ImportedProofs.Discv5OnPong.RISCV64First
import ImportedProofs.Discv5OnPong.RISCV64Second
import ImportedProofs.Discv5OnPong.RISCV64Reservation
import ImportedProofs.Discv5OnPong.RISCV64Transfers
import ImportedProofs.Discv5OnPong.RISCV64Retire
import ImportedProofs.Discv5OnPong.RISCV64Search
noncomputable section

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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

structure Entry (c : Driver p base l i d code initial) : Prop where
  origin : Start p base l i d code initial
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

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i d) (route i d) initial (Inv p base l i d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o h.region
  | leave =>
    exact leave_rule o w (h.leave_platform _ before w)
  | seqTest ok =>
    exact seqTest_rule o ok w (h.guard _ _ before)
  | invalidSeq bad =>
    exact invalidSeq_rule o bad w (h.guard _ _ before)
  | matchTest ok =>
    exact matchTest_rule o ok w (h.guard _ _ before)
  | noRequest bad =>
    exact noRequest_rule o bad w (h.guard _ _ before)
  | ipTest ok =>
    exact ipTest_rule o ok w (h.guard _ _ before)
  | noAddress bad =>
    exact noAddress_rule o bad w (h.guard _ _ before)
  | portTest ok =>
    exact portTest_rule o ok w (h.guard _ _ before)
  | invalidPort bad =>
    exact invalidPort_rule o bad w (h.guard _ _ before)
  | room ok =>
    exact room_rule o ok w (h.guard _ _ before)
  | full bad =>
    exact full_rule o bad w (h.guard _ _ before)
  | findTest ok =>
    exact findTest_rule o ok w (h.guard _ _ before)
  | noPeer bad =>
    exact noPeer_rule o bad w (h.guard _ _ before)
  | saveSeq =>
    exact saveSeq_rule o w (h.guard _ _ before)
  | saveRequest =>
    exact saveRequest_rule o w (h.guard _ _ before)
  | idSize ok =>
    exact idSize_rule o ok w (h.guard _ _ before) (h.idSize_read _ before w)
  | badId bad =>
    exact badId_rule o bad w (h.guard _ _ before) (h.badId_read _ before w)
  | ipKind ok =>
    exact ipKind_rule o ok w (h.guard _ _ before) (h.ipKind_read _ before w)
  | notBytes bad =>
    exact notBytes_rule o bad w (h.guard _ _ before) (h.notBytes_read _ before w)
  | four ok =>
    exact four_rule o ok w (h.guard _ _ before) (h.four_read _ before w)
  | notFour bad =>
    exact notFour_rule o bad w (h.guard _ _ before) (h.notFour_read _ before w)
  | sixteen ok =>
    exact sixteen_rule o ok w (h.guard _ _ before)
  | wrongWidth bad =>
    exact wrongWidth_rule o bad w (h.guard _ _ before)
  | portBound ok =>
    exact portBound_rule o ok w (h.guard _ _ before)
  | outOfRange bad =>
    exact outOfRange_rule o bad w (h.guard _ _ before)
  | compare ok =>
    exact compare_rule o ok w (h.guard _ _ before) (h.compare_read _ before w)
  | stale bad =>
    exact stale_rule o bad w (h.guard _ _ before) (h.stale_read _ before w)
  | writePort =>
    exact writePort_rule o w (h.guard _ _ before) (h.writePort_mapping _ before w) (h.writePort_write _ before w)
  | version =>
    exact version_rule o w (h.guard _ _ before) (h.version_mapping _ before w) (h.version_write _ before w)
  | payload =>
    exact payload_rule o w (h.guard _ _ before) (h.payload_read _ before w)
  | seqField =>
    exact seqField_rule o w (h.guard _ _ before) (h.seqField_host _ before w)
  | seqItem =>
    exact seqItem_rule o w (h.guard _ _ before) (h.seqItem_host _ before w)
  | loadId =>
    exact loadId_rule o w (h.guard _ _ before) (h.loadId_host _ before w)
  | identify =>
    exact identify_rule o w (h.guard _ _ before) (h.identify_host _ before w)
  | ipField =>
    exact ipField_rule o w (h.guard _ _ before) (h.ipField_host _ before w)
  | portField =>
    exact portField_rule o w (h.guard _ _ before) (h.portField_host _ before w)
  | portItem =>
    exact portItem_rule o w (h.guard _ _ before) (h.portItem_host _ before w)
  | reserve =>
    exact reserve_rule o w (h.guard _ _ before) (h.reserve_host _ before w)
  | copyIP =>
    exact copyIP_rule o w (h.guard _ _ before) (h.copyIP_host _ before w)
  | copyId =>
    exact copyId_rule o w (h.guard _ _ before) (h.copyId_host _ before w)
  | retire =>
    exact retire_rule o w (h.guard _ _ before) (h.retire_host _ before w)
  | request =>
    exact request_rule o w (h.guard _ _ before) (h.request_host _ before w)
  | find =>
    exact find_rule o w (h.guard _ _ before) (h.find_host _ before w)

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i d) initial es t ∧
      Returned initial t ∧ Result l i d code (ramView p initial) (ramView p t) :=
  h.rules.complete (program_path i d) rfl

end Discv5.OnPong.RISCV64
