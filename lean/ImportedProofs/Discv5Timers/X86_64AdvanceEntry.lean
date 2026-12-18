import ImportedProofs.Discv5Timers.X86_64Bounds
import ImportedProofs.Discv5Timers.X86_64AdvanceCall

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



theorem advance_entry (k : Fin 4) (o : Start l i b allocated code initial)
    (call : Handoff l code initial s u (childPC initial.rip .lookup_advance) (sitePC initial.rip (position (.nextLookup k.val))))
    (arg : AdvanceArgs l k u)
    (data : Readable l code b i allocated (byteView u.mem) (.advance k.val))
    (host : LookupAdvance.X86_64.SeedHost auth (c.advance k u)) :
    LookupAdvance.X86_64.Boundary auth (c.advance k u) := by
  apply host.boundary
  obtain ⟨low,_,_⟩ := call.bounds o
  have apart : (LookupAdvance.X86_64.stack u).Disjoint (LookupAdvance.X86_64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.advance.separate q (host.image q hit) (call.advance_inside o memberQ)
  have ready : LookupAdvance.X86_64.SaveEntry u := {
    running := call.live
    ownImage := host.ownImage
    codeValid := host.codeValid
    stackLower := by omega
    stackSeparate := apart
    returnOutside := host.returnOutside }
  obtain ⟨loc,valid,state,flag,live,cap,used⟩ := (data k rfl).dispatch
  have peer : u.regs.rsi = (LookupAdvance.lookupArea (advanceLayout l) (b.advanceAt l (byteView u.mem) k).lookup).base := by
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
    direction := call.direction
    child := host.child
    valid := host.valid
    back := host.back }

end Discv5.Timers.X86_64
