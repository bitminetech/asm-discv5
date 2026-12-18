import ImportedProofs.Discv5Timers.X86_64RetireEntry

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



theorem retire_step (r : Fin 32) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.retire r.val) s) (args : Args l i allocated s (.retire r.val))
    (due : (i.request r.val).expired i.now)
    (ready : Available l code b i allocated (.retire r.val) (byteView s.mem))
    (host : RequestEnd.X86_64.TimerHost auth (c.retire r (request_endCall initial.rip s))) :
    Pass auth c (.retire r.val) s (some (.nextRequest r.val)) := by
  let u := request_endCall initial.rip s
  obtain ⟨path,call,arg⟩ := retire_handoff r o h args
  have data := ready (byteView u.mem) call.setup.same
  have env : RequestEnd.X86_64.Boundary auth (c.retire r u) :=
    retire_entry r o call arg due data host
  have checked := X86_64.discv5_request_end.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ auth (c.retire r u) env).1
  refine ⟨⟨_,t,.retire r path rfl run⟩,?_⟩
  intro event v other
  generalize e : r.val = w at other
  cases other with
  | body inside _ _ => exact False.elim inside
  | retire otherIdx alt count child =>
    have eq : r = otherIdx := Fin.ext e
    subst otherIdx
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ auth (c.retire r u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ auth (c.retire r u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ auth (c.retire r u) env _ _ child).text
    obtain ⟨pins,kept⟩ := Handoff.resume (next := (.nextRequest r.val)) o h call ret save
    exact ⟨⟨.retire r h args rfl data env child,retire_effect call.setup.same (data r rfl) due result⟩,
      pins,kept.slot.trans args.1.1,kept.count.trans args.1.2⟩

end Discv5.Timers.X86_64
