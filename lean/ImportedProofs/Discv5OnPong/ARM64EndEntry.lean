import ImportedProofs.Discv5OnPong.ARM64ChildStack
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

variable {u : State}
variable {c : RequestEnd.ARM64.Driver l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u}

theorem end_entry (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc 78))
    (arg : EndArgs l j u)
    (h : Publication l i d initial.mem s.mem) (matchId : matched i = some j)
    (host : RequestEnd.ARM64.PongHost c) :
    RequestEnd.ARM64.Boundary c := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : (stack u).Disjoint (RequestEnd.ARM64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : RequestEnd.ARM64.SaveEntry u := {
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
    sp := call.outer_base o
    work := arg.first
    image := host.image
    envelope := o.envelope.child
    req := arg.second
    ok := arg.third
    before := (h.keep o.before.valid call.setup.same).next o.before o.retire matchId }

theorem end_post {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc 78))
    (h : Publication l i d initial.mem s.mem)
    (env : RequestEnd.ARM64.Boundary c)
    (run : RequestEnd.ARM64.Execution c ys t) :
    Pinned l code initial (sitePC initial.pc 78) t ∧
    Closed l i d j initial.mem t.mem := by
  have checked := ARM64.discv5_request_end.equal
  have result := (checked.reference
    l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u c env ys t run).1
  have ret := checked.abi
    l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u c env ys t run
  have save := (checked.concurrency
    l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u c env ys t run).text
  exact ⟨call.resume ret save,⟨u.mem,h.keep o.before.valid call.setup.same,retired result⟩⟩

end Discv5.OnPong.ARM64
