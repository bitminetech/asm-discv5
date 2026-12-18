import ImportedProofs.Discv5Timers.ARM64RetireEntry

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

theorem retire_step (r : Fin 32) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.retire r.val) s) (args : Args l i allocated s (.retire r.val))
    (due : (i.request r.val).expired i.now)
    (ready : Available l code b i allocated (.retire r.val) s.mem)
    (host : RequestEnd.ARM64.TimerHost (c.retire r (request_endCall initial.pc s)))
    (exec : ∀ ys t, RequestEnd.ARM64.Execution (c.retire r (request_endCall initial.pc s)) ys t →
      ∀ z : Site, t.mem.canExec (sitePC initial.pc z) 4 = true) :
    Pass c (.retire r.val) s (some (.nextRequest r.val)) := by
  let u := request_endCall initial.pc s
  obtain ⟨path,call,arg⟩ := retire_handoff r o h args
  have data := ready u.mem call.setup.same
  have env : RequestEnd.ARM64.Boundary (c.retire r u) :=
    retire_entry r o call arg due data host
  have checked := ARM64.discv5_request_end.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ (c.retire r u) env).1
  refine ⟨⟨_,t,.retire r path rfl run⟩,?_⟩
  intro event v other
  generalize e : r.val = w at other
  cases other with
  | body inside _ _ => exact False.elim inside
  | retire otherIdx alt count child =>
    have eq : r = otherIdx := Fin.ext e
    subst otherIdx
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ (c.retire r u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ (c.retire r u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ (c.retire r u) env _ _ child).text
    obtain ⟨pins,kept⟩ := Handoff.resume (next := (.nextRequest r.val)) o h call ret save (exec _ _ child)
    exact ⟨⟨.retire r h args rfl data env child,retire_effect call.setup.same (data r rfl) due result⟩,
      pins,kept.slot.trans args.1.1,kept.count.trans args.1.2⟩

end Discv5.Timers.ARM64
