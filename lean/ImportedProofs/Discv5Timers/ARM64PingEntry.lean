import ImportedProofs.Discv5Timers.ARM64Bounds
import ImportedProofs.Discv5Timers.ARM64PingCall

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

theorem ping_entry (j : Nat) (o : Start l i b allocated code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_start) (sitePC initial.pc (position (.allocation j))))
    (arg : PingArgs l j u)
    (hit : oldest i NodeFind.slotCount = some j)
    (data : Readable l code b i allocated u.mem (.ping j))
    (host : RequestStart.ARM64.LookupHost (c.ping j u)) :
    RequestStart.ARM64.Boundary (c.ping j u) := by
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
  have pre := (Ping.dispatch data hit).1
  exact {
    entry := ready
    arch := o.arch
    sp := call.ping_base o
    work := arg.first
    image := host.image
    peer := arg.second
    kind := arg.third
    count := arg.fourth
    dist := arg.fifth
    data := pre
    read := host.read }

end Discv5.Timers.ARM64
