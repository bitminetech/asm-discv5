import ImportedProofs.Discv5Timers.X86_64RefreshEntry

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



theorem start_step (o : Start l i b allocated code initial)
    (h : Pinned l i code initial .start s) (args : Args l i allocated s .start)
    (ready : Available l code b i allocated .start (byteView s.mem))
    (host : LookupStart.X86_64.TimerHost auth (c.start (lookup_startCall initial.rip s))) :
    Pass auth c .start s (some .lookups) := by
  let u := lookup_startCall initial.rip s
  obtain ⟨path,call,arg⟩ := start_handoff o h
  have data := ready (byteView u.mem) call.setup.same
  have env : LookupStart.X86_64.Boundary auth (c.start u) :=
    start_entry o call arg data host
  have checked := X86_64.discv5_lookup_start.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ auth (c.start u) env).1
  refine ⟨⟨_,t,.start path rfl run⟩,?_⟩
  intro event v other
  cases other with
  | body inside _ _ => exact False.elim inside
  | start alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ auth (c.start u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ auth (c.start u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ auth (c.start u) env _ _ child).text
    obtain ⟨pins,_⟩ := Handoff.resume (next := .lookups) o h call ret save
    exact ⟨⟨.start h args rfl data env child,⟨_,call.setup.same,.refresh result⟩⟩,
      pins,trivial⟩

end Discv5.Timers.X86_64
