import ImportedProofs.Discv5Timers.ARM64Bounds
import ImportedProofs.Discv5Timers.ARM64RefreshHost
import ImportedProofs.Discv5Timers.ARM64RefreshCall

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

theorem start_entry (o : Start l i b allocated code initial)
    (call : Handoff l code initial s u (childPC initial.pc .lookup_start) (sitePC initial.pc (position .lookups)))
    (arg : RefreshArgs l u)
    (data : Readable l code b i allocated u.mem .start)
    (host : LookupStart.ARM64.TimerHost (c.start u)) :
    LookupStart.ARM64.Boundary (c.start u) := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : (stack u).Disjoint (LookupStart.ARM64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : LookupStart.ARM64.SaveEntry u := {
    running := call.live
    callerImage := host.callerImage
    callerCodeValid := host.callerCodeValid
    stackLower := by omega
    stackAligned := alignment
    stackWrite := host.stackWrite
    stackSeparate := apart
    continuationSeparate := host.continuationSeparate }
  obtain ⟨source,pre⟩ := Refresh.dispatch data
  have addr : LookupStart.ARM64.source u = l.state+72#64 := arg.second
  exact {
    entry := ready
    arch := o.arch
    sp := call.outer_base o
    work := arg.first
    image := host.image
    envelope := o.envelope.child
    input := by rw [addr]; exact source
    before := by rw [addr]; exact pre
    cap := rfl
    used := rfl
    read := host.read }

end Discv5.Timers.ARM64
