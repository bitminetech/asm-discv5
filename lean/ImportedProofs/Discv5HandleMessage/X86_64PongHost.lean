import Equal.Discv5OnPongX86_64

namespace Discv5.OnPong.X86_64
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
  dispatch : Space (sendLayout l) d (borrow l code)
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true
  guard : ∀ op s, Reached c op s → Guard initial s
  seqField_host : ∀ s, Reached c .seqField s →
    Inv l i d code initial .seqField s →
    FieldMapping auth (msg_fieldCall initial.rip s) i.query code
  seqItem_host : ∀ s, Reached c .seqItem s →
    Inv l i d code initial .seqItem s →
    ItemUInt.X86_64.PongMapping (itemAuthority auth) (item_uintCall initial.rip s) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv l i d code initial .loadId s →
    LoadBE.X86_64.PongHost (loadGrant auth) (load_beCall initial.rip s) code
  identify_host : ∀ s, Reached c .identify s →
    Inv l i d code initial .identify s →
    RequestMatch.X86_64.PongHost code (matchGrant auth) (request_matchCall initial.rip s)
  ipField_host : ∀ s, Reached c .ipField s →
    Inv l i d code initial .ipField s →
    FieldMapping auth (msg_field_4Call initial.rip s) i.query code
  portField_host : ∀ s, Reached c .portField s →
    Inv l i d code initial .portField s →
    FieldMapping auth (msg_field_5Call initial.rip s) i.query code
  portItem_host : ∀ s, Reached c .portItem s →
    Inv l i d code initial .portItem s →
    ItemUInt.X86_64.PongMapping (itemAuthority auth) (item_uint_6Call initial.rip s) code
  reserve_host : ∀ s, Reached c .reserve s →
    Inv l i d code initial .reserve s →
    Action.X86_64.PongHost code (actionGrant auth) (actionCall initial.rip (takePortState initial.rip (top l) (portOf i) s))
  copyIP_host : ∀ s, Reached c .copyIP s →
    Inv l i d code initial .copyIP s →
    CopyMapping (copyGrant auth) (copyCall initial.rip s) code
  copyId_host : ∀ s, Reached c .copyId s →
    Inv l i d code initial .copyId s →
    CopyMapping (copyGrant auth) (copy_9Call initial.rip s) code
  retire_host : ∀ s, Reached c .retire s →
    Inv l i d code initial .retire s →
    RequestEnd.X86_64.PongHost auth (c.retire (request_endCall initial.rip s))
  request_host : ∀ s, Reached c .request s →
    Inv l i d code initial .request s →
    RequestStart.X86_64.LookupHost auth (c.request (request_startCall initial.rip s))
  find_host : ∀ s, Reached c .find s →
    Inv l i d code initial .find s →
    NodeFind.X86_64.RequestEndHost code (RequestEnd.X86_64.findGrant auth) (node_findCall initial.rip s)
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

theorem message_entry (host : MessageHost auth c)
    (origin : Start l i d code initial) :
    Boundary auth c := by
  exact ⟨⟨origin,host.guard,host.seqField_host,host.seqItem_host,host.loadId_host,host.identify_host,host.ipField_host,host.portField_host,host.portItem_host,host.reserve_host,host.copyIP_host,host.copyId_host,host.retire_host,host.request_host,host.find_host⟩,host.fetch,host.data⟩

end Discv5.OnPong.X86_64
