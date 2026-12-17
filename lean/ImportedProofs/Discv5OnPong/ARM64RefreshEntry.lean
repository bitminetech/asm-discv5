import ImportedProofs.Discv5OnPong.ARM64EndEntry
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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {u : State} {k : Nat} {seq : Word}
variable {c : RequestStart.ARM64.Driver (sendLayout l) (after i d) (ask l k) (borrow l code) u}

theorem refresh_entry (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_start) (sitePC initial.pc 92))
    (arg : RefreshArgs l k u)
    (h : Closed l i d j initial.mem s.mem)
    (ok : accept i = some (seq,j)) (update : refresh i seq j = some k)
    (host : RequestStart.ARM64.LookupHost c) :
    RequestStart.ARM64.Boundary c := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : (stack u).Disjoint (RequestStart.ARM64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : RequestStart.ARM64.SaveEntry u := {
    running := call.live
    callerImage := host.callerImage
    callerCodeValid := host.callerCodeValid
    stackLower := by omega
    stackAligned := alignment
    stackWrite := host.stackWrite
    stackSeparate := apart
    continuationSeparate := host.continuationSeparate }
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
    read := host.read }

theorem refresh_post {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_start) (sitePC initial.pc 92))
    (h : Closed l i d j initial.mem s.mem)
    (ok : accept i = some (seq,j)) (update : refresh i seq j = some k)
    (env : RequestStart.ARM64.Boundary c)
    (run : RequestStart.ARM64.Execution c ys t) :
    Pinned l code initial (sitePC initial.pc 92) t ∧
    Result l i d code initial.mem t.mem := by
  have checked := (ARM64.discv5_request_start.equal.reference
    (sendLayout l) (after i d) (ask l k) (borrow l code) u c env ys t run).1
  have ret := checked.abi
  have saved : Returned u t := ⟨ret.pc,ret.sp,ret.running,ret.saved,ret.fixed⟩
  exact ⟨call.resume saved (checked.text env.env.origin),
    refreshed o.before (h.keep call.setup.same) ok update checked.effect⟩

end Discv5.OnPong.ARM64
