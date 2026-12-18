import ImportedProofs.Discv5Timers.ARM64Bounds
import ImportedProofs.Discv5Timers.ARM64AdvanceCall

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

theorem advance_entry (k : Fin 4) (o : Start l i b allocated code initial)
    (call : Handoff l code initial s u (childPC initial.pc .lookup_advance) (sitePC initial.pc (position (.nextLookup k.val))))
    (arg : AdvanceArgs l k u)
    (data : Readable l code b i allocated u.mem (.advance k.val))
    (host : LookupAdvance.ARM64.SeedHost (c.advance k u)) :
    LookupAdvance.ARM64.Boundary (c.advance k u) := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : (stack u).Disjoint (LookupAdvance.ARM64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : LookupAdvance.ARM64.SaveEntry u := {
    running := call.live
    callerImage := host.callerImage
    callerCodeValid := host.callerCodeValid
    stackLower := by omega
    stackAligned := alignment
    stackWrite := host.stackWrite
    stackSeparate := apart
    continuationSeparate := host.continuationSeparate }
  obtain ⟨loc,valid,state,flag,live,cap,used⟩ := (data k rfl).dispatch
  have peer : u.readReg64 (.gpr 1) = (LookupAdvance.lookupArea (advanceLayout l) (b.advanceAt l u.mem k).lookup).base := by
    rw [loc,← lookup_base]
    exact arg.second
  exact {
    entry := ready
    arch := o.arch
    sp := call.advance_base o
    work := arg.first
    image := host.image
    peer := peer
    envelope := o.envelope.advance
    validInput := valid
    state := state
    flag := flag
    live := live
    cap := cap
    used := used
    read := host.read }

end Discv5.Timers.ARM64
