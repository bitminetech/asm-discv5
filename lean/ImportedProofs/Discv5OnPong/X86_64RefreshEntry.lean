import ImportedProofs.Discv5OnPong.X86_64EndEntry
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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {u : Cpu} {auth : MsgFinish.X86_64.Authority} {k : Nat} {seq : Word}
variable {c : RequestStart.X86_64.Driver (sendLayout l) (after i d) (ask l k) (borrow l code) u}

theorem refresh_entry (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .request_start) (sitePC initial.rip 94))
    (arg : RefreshArgs l k u)
    (h : Closed l i d j (byteView initial.mem) (byteView s.mem))
    (ok : accept i = some (seq,j)) (update : refresh i seq j = some k)
    (host : RequestStart.X86_64.LookupHost auth c) :
    RequestStart.X86_64.Boundary auth c := by
  apply host.boundary
  obtain ⟨low,_,_⟩ := call.bounds o
  have apart : (RequestStart.X86_64.stack u).Disjoint (RequestStart.X86_64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : RequestStart.X86_64.SaveEntry u := {
    running := call.live
    ownImage := host.ownImage
    codeValid := host.codeValid
    stackLower := by omega
    stackSeparate := apart
    returnOutside := host.returnOutside }
  exact {
    entry := ready
    arch := o.arch
    sp := call.send_stack o
    work := arg.first
    image := host.image
    peer := arg.second
    kind := arg.third
    count := arg.fourth
    dist := arg.fifth
    data := (h.keep call.setup.same).start o.before o.dispatch ok update
    direction := call.direction
    child := host.child
    valid := host.valid
    back := host.back }

theorem refresh_post {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .request_start) (sitePC initial.rip 94))
    (h : Closed l i d j (byteView initial.mem) (byteView s.mem))
    (ok : accept i = some (seq,j)) (update : refresh i seq j = some k)
    (env : RequestStart.X86_64.Boundary auth c)
    (run : RequestStart.X86_64.Execution c ys t) :
    Pinned l code initial (sitePC initial.rip 94) t ∧
    Result l i d code (byteView initial.mem) (byteView t.mem) := by
  have checked := (X86_64.discv5_request_start.equal.reference
    (sendLayout l) (after i d) (ask l k) (borrow l code) u auth c env ys t run).1
  have ret := checked.abi
  have saved : Returned u t := ⟨ret.pc,ret.sp,ret.running,ret.saved,ret.fixed⟩
  exact ⟨call.resume saved (checked.text env.env.origin),
    refreshed o.before (h.keep call.setup.same) ok update checked.effect⟩

end Discv5.OnPong.X86_64
