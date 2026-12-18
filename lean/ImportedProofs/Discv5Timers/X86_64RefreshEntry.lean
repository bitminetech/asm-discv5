import ImportedProofs.Discv5Timers.X86_64Bounds
import ImportedProofs.Discv5Timers.X86_64RefreshHost
import ImportedProofs.Discv5Timers.X86_64RefreshCall

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



theorem start_entry (o : Start l i b allocated code initial)
    (call : Handoff l code initial s u (childPC initial.rip .lookup_start) (sitePC initial.rip (position .lookups)))
    (arg : RefreshArgs l u)
    (data : Readable l code b i allocated (byteView u.mem) .start)
    (host : LookupStart.X86_64.TimerHost auth (c.start u)) :
    LookupStart.X86_64.Boundary auth (c.start u) := by
  apply host.boundary
  obtain ⟨low,_,_⟩ := call.bounds o
  have apart : (LookupStart.X86_64.stack u).Disjoint (LookupStart.X86_64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : LookupStart.X86_64.SaveEntry u := {
    running := call.live
    ownImage := host.ownImage
    codeValid := host.codeValid
    stackLower := by omega
    stackSeparate := apart
    returnOutside := host.returnOutside }
  obtain ⟨source,pre⟩ := Refresh.dispatch data
  have addr : LookupStart.X86_64.source u = l.state+72#64 := arg.second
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
    direction := call.direction
    child := host.child
    valid := host.valid
    back := host.back }

end Discv5.Timers.X86_64
