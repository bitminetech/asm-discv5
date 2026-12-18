import ImportedProofs.Discv5Timers.ARM64Bounds
import ImportedProofs.Discv5Timers.ARM64RetireHost
import ImportedProofs.Discv5Timers.ARM64RetireCall

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

theorem retire_entry (r : Fin 32) (o : Start l i b allocated code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc (position (.nextRequest r.val))))
    (arg : RetireArgs l i r u)
    (due : (i.request r.val).expired i.now)
    (data : Readable l code b i allocated u.mem (.retire r.val))
    (host : RequestEnd.ARM64.TimerHost (c.retire r u)) :
    RequestEnd.ARM64.Boundary (c.retire r u) := by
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
  obtain ⟨req,ok,_,pre⟩ := (data r rfl).dispatch due
  exact {
    entry := ready
    arch := o.arch
    sp := call.outer_base o
    work := arg.first
    image := host.image
    envelope := o.envelope.child
    req := arg.second.trans req.symm
    ok := arg.third.trans ok.symm
    before := ⟨r,pre⟩ }

end Discv5.Timers.ARM64
